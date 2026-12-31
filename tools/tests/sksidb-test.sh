#!/bin/bash
# sksidb-test.sh [sqlite] [postgresql] [mysql] [mariadb]: the database drivers
# of the :sksi extension (larkc-cycl/clyc-sksi-db.lisp, clyc-sksi-mysql.lisp).
# With no argument, every kind this machine can serve:
#   sqlite      a file made by Python's sqlite3
#   postgresql  a server of its own, made with initdb in a temporary directory
#               on 127.0.0.1:54329, with users that sign in by SCRAM-SHA-256,
#               MD5, a plain password and none
#   mysql       the docker image mysql:8.4 on 127.0.0.1:33069 (signing in by
#               caching_sha2_password, the full form and then the short one)
#   mariadb     the docker image mariadb:11.8 on 127.0.0.1:33070
#               (mysql_native_password)
#   sparql      a SPARQL endpoint (gen/sparql-server.py: Python's rdflib
#               behind HTTP) on 127.0.0.1:38931, and by HTTPS on 38932
# It is this script that starts the servers; Clyc starts no program. Every
# server is stopped at the end, by its own data directory or container name.
# gen/mksksidb.py writes the table, the forms and the answer each question
# must have, worked out there from the rows. Prints the lines that differ
# and SKSIDB n of m (kinds tested).
T=$(cd "$(dirname "$0")" && pwd); W=$(mktemp -d /tmp/clyc-sksidb.XXXXXX)
want="$*"; [ -z "$want" ] && want="sqlite postgresql mysql mariadb sparql"
kinds=""; PGPORT=54329; MYPORT=33069; MAPORT=33070; SPPORT=38931; SPSPORT=38932; sppid=""; MYNAME=clyc-sksidb-mysql-$$; MANAME=clyc-sksidb-mariadb-$$
python3 -I "$T/gen/mksksidb.py" $W > /dev/null || exit 1     # the table, to load the servers with
cleanup() {
  [ -n "$sppid" ] && kill "$sppid" 2> /dev/null
  [ -d "$W/pg" ] && pg_ctl -D "$W/pg" -m immediate stop > /dev/null 2>&1
  docker stop -t 2 "$MYNAME" > /dev/null 2>&1; docker stop -t 2 "$MANAME" > /dev/null 2>&1
  rm -rf "${W:?}"
}
trap cleanup EXIT
# a certificate authority and a server certificate for localhost and
# 127.0.0.1 (not 127.0.0.2), and a second authority that signed nothing
if command -v openssl > /dev/null; then
  openssl req -x509 -newkey rsa:2048 -nodes -keyout $W/ca.key -out $W/ca.crt -subj "/CN=Clyc Test CA" -days 2 > /dev/null 2>&1
  openssl req -x509 -newkey rsa:2048 -nodes -keyout $W/other.key -out $W/other.crt -subj "/CN=Another CA" -days 2 > /dev/null 2>&1
  openssl req -newkey rsa:2048 -nodes -keyout $W/server.key -out $W/server.csr -subj "/CN=localhost" > /dev/null 2>&1
  printf 'subjectAltName=DNS:localhost,IP:127.0.0.1\n' > $W/san.cnf
  openssl x509 -req -in $W/server.csr -CA $W/ca.crt -CAkey $W/ca.key -CAcreateserial -out $W/server.crt -days 2 -extfile $W/san.cnf > /dev/null 2>&1
  chmod 600 $W/server.key
fi
for k in $want; do
  case $k in
    sqlite) kinds="$kinds sqlite" ;;
    sparql)
      python3 -c "import rdflib" 2> /dev/null || { echo "SKSIDB skipped: sparql (Python has no rdflib; pip install --user rdflib)"; continue; }
      if [ -s $W/server.crt ]; then python3 "$T/gen/sparql-server.py" $W/people.nt $SPPORT $SPSPORT $W/server.crt $W/server.key > $W/sparql.out 2>&1 & sppid=$!; spextra=":$SPSPORT:$W/ca.crt"
      else python3 "$T/gen/sparql-server.py" $W/people.nt $SPPORT > $W/sparql.out 2>&1 & sppid=$!; spextra=""; fi
      for i in $(seq 1 60); do grep -q ready $W/sparql.out 2> /dev/null && break; sleep 0.5; done
      grep -q ready $W/sparql.out || { echo "SKSIDB skipped: sparql (the endpoint did not start)"; tail -2 $W/sparql.out; continue; }
      kinds="$kinds sparql:$SPPORT$spextra" ;;
    postgresql)
      command -v initdb > /dev/null || { echo "SKSIDB skipped: postgresql (no initdb)"; continue; }
      echo "postgres" > $W/pw
      initdb -D $W/pg -U postgres --pwfile=$W/pw -A scram-sha-256 -E UTF8 --no-sync > $W/initdb.log 2>&1 || { echo "SKSIDB skipped: postgresql (initdb failed)"; continue; }
      printf '%s\n' 'local all all trust' 'host all clyctrust 127.0.0.0/8 trust' 'host all clycmd5 127.0.0.0/8 md5' 'host all clycplain 127.0.0.0/8 password' 'host all all 127.0.0.0/8 scram-sha-256' > $W/pg/pg_hba.conf
      tlsopts=""; pgcerts=""
      [ -s $W/server.crt ] && { tlsopts="-c ssl=on -c ssl_cert_file=$W/server.crt -c ssl_key_file=$W/server.key"; pgcerts=":$W/ca.crt:$W/other.crt"; }
      pg_ctl -D $W/pg -l $W/pg.log -w -t 60 -o "-p $PGPORT -c listen_addresses=127.0.0.1,127.0.0.2 -c unix_socket_directories=$W -c fsync=off -c md5_password_warnings=off $tlsopts" start > /dev/null 2>&1 || { echo "SKSIDB skipped: postgresql (did not start)"; tail -3 $W/pg.log; continue; }
      PS="psql -q -h $W -p $PGPORT -U postgres -v ON_ERROR_STOP=1"
      $PS -d postgres -c "CREATE DATABASE clyctest ENCODING 'UTF8' TEMPLATE template0" > $W/load.log 2>&1
      $PS -d clyctest -f $W/people.sql >> $W/load.log 2>&1
      $PS -d clyctest >> $W/load.log 2>&1 <<SQL
CREATE ROLE clycscram LOGIN PASSWORD 'secret-scram';
CREATE ROLE clycplain LOGIN PASSWORD 'secret-plain';
CREATE ROLE clyctrust LOGIN;
SET password_encryption = 'md5';
CREATE ROLE clycmd5 LOGIN PASSWORD 'secret-md5';
GRANT SELECT ON people, empty_table, cities, births, big TO clycscram, clycplain, clyctrust, clycmd5;
SQL
      [ $? -eq 0 ] || { echo "SKSIDB skipped: postgresql (loading failed)"; tail -3 $W/load.log; continue; }
      kinds="$kinds postgresql:$PGPORT$pgcerts" ;;
    mysql|mariadb)
      command -v docker > /dev/null || { echo "SKSIDB skipped: $k (no docker)"; continue; }
      if [ $k = mysql ]; then name=$MYNAME; port=$MYPORT; image=mysql:8.4; client=mysql; else name=$MANAME; port=$MAPORT; image=mariadb:11.8; client=mariadb; fi
      docker image inspect $image > /dev/null 2>&1 || { echo "SKSIDB skipped: $k (no image $image; docker pull $image)"; continue; }
      docker run -d --rm --name $name -p 127.0.0.1:$port:3306 -e MYSQL_ROOT_PASSWORD=rootpw -e MARIADB_ROOT_PASSWORD=rootpw -e MYSQL_DATABASE=clyctest -e MARIADB_DATABASE=clyctest $image --character-set-server=utf8mb4 > /dev/null 2>&1 || { echo "SKSIDB skipped: $k (the container did not start)"; continue; }
      ok=""
      for i in $(seq 1 90); do
        docker exec $name $client -uroot -prootpw -h127.0.0.1 -e "SELECT 1" clyctest > /dev/null 2>&1 && { ok=1; break; }
        sleep 1
      done
      [ -n "$ok" ] || { echo "SKSIDB skipped: $k (the server did not come up in 90 s)"; continue; }
      { echo "SET sql_mode = 'ANSI_QUOTES,NO_BACKSLASH_ESCAPES'; SET NAMES utf8mb4;"; cat $W/people.sql
        echo "CREATE USER 'clyc'@'%' IDENTIFIED BY 'secret-my'; GRANT SELECT, DELETE ON clyctest.* TO 'clyc'@'%';"
        echo "CREATE USER 'clyc2'@'%' IDENTIFIED BY 'secret-my2'; GRANT SELECT ON clyctest.* TO 'clyc2'@'%';"; } |
        docker exec -i $name $client -uroot -prootpw -h127.0.0.1 --default-character-set=utf8mb4 clyctest > $W/$k.log 2>&1 || { echo "SKSIDB skipped: $k (loading failed)"; tail -3 $W/$k.log; continue; }
      myca=""; docker exec $name cat /var/lib/mysql/ca.pem > $W/$k-ca.pem 2> /dev/null && [ -s $W/$k-ca.pem ] && myca=":$W/$k-ca.pem"
      kinds="$kinds $k:$port$myca" ;;
  esac
done
rm -f $W/people.db
python3 -I "$T/gen/mksksidb.py" $W $kinds > /dev/null || exit 1
CLYC_EXTENSIONS=sksi "$T/../run-forms.sh" $W/sksidb.lisp 900 2>&1 | grep -a '^SK ' > $W/got
python3 -I - $W/sksidb.expected $W/got "$kinds" <<'PY'
import sys
exp=[l.rstrip('\n') for l in open(sys.argv[1], encoding='utf-8')]; got={}; extra=[]
for l in open(sys.argv[2], encoding='utf-8', errors='replace'):
    p=l.rstrip('\n').split(' ',2)
    if len(p)>=2 and p[1]=='assert-failed': extra.append(l.rstrip()); continue
    if len(p)>=2: got[p[1]]=p[2] if len(p)>2 else ''
ok=0
for l in exp:
    p=l.split(' ',2); want=p[2] if len(p)>2 else ''
    if got.get(p[1])==want: ok+=1
    else: print('SKSIDB differs: %s wanted %s got %s'%(p[1], want[:120], str(got.get(p[1]))[:200]))
for l in extra: print('SKSIDB', l[:200])
print('SKSIDB %d of %d (%s)'%(ok,len(exp),' '.join(k.split(':')[0] for k in sys.argv[3].split()) or 'no database'))
PY
