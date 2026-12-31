# mksksidb.py DIR DRIVER[:PORT] ...: for sksidb-test.sh. Writes into DIR
#   people.sql        the table as standard SQL (CREATE TABLE and INSERTs)
#   sksidb.lisp       forms that describe the table to Clyc, attach it through
#                     each driver named (sqlite, postgresql, mysql, mariadb)
#                     and ask the same questions of each
#   sksidb.expected   the answer each question must have, worked out here
#                     from the rows and not by Clyc
# The SQLite file DIR/people.db is made here too.
import sys, random, os, sqlite3, hashlib, hmac
d = sys.argv[1]; drivers = sys.argv[2:]
random.seed(20261231)
codes = ['AUS', 'DAL', 'HOU', 'SAT', 'ELP']
first = 'Ann Bob Cal Dee Eve Fay Gus Hal Ivy Jon'.split()
special = {40: 'Doe, Jane "JD"', 41: "x' OR '1'='1", 42: 'back\\slash', 43: 'Zo\u00eb \u00dcn\u00efcode \u65e5\u672c', 44: '100%_like', 45: "it's; DROP TABLE people; --"}
people = []
for i in range(1, 121):
    name = special.get(i, '%s Lee%d' % (random.choice(first), i))
    age = random.randint(18, 80)
    city = None if i % 10 == 0 else random.choice(codes)
    salary = random.choice([30000.0, 45000.5, 62000.0, 90000.0])
    people.append((i, name, age, city, salary))
def q(v): return 'NULL' if v is None else ("'%s'" % v.replace("'", "''") if isinstance(v, str) else repr(v))
with open(os.path.join(d, 'people.sql'), 'w', encoding='utf-8') as f:
    f.write('CREATE TABLE people (id integer NOT NULL PRIMARY KEY, name varchar(200) NOT NULL, age integer, city varchar(10), salary double precision);\n')
    for p in people: f.write('INSERT INTO people (id, name, age, city, salary) VALUES (%s);\n' % ', '.join(q(v) for v in p))
    f.write('CREATE TABLE empty_table (a integer);\n')
db = sqlite3.connect(os.path.join(d, 'people.db'))
db.executescript(open(os.path.join(d, 'people.sql'), encoding='utf-8').read()); db.commit(); db.close()

terms = [('mt', 'ClycDbContentMt'), ('qmt', 'ClycDbQueryMt'), ('pks', 'ClycDbPeopleKS'), ('pps', 'ClycDbPeoplePS'), ('pls', 'ClycDbPeopleLS'),
         ('person', 'ClycDbPerson'), ('city', 'ClycDbCity'), ('pfn', 'ClycDbPersonFn'), ('cfn', 'ClycDbCityFn'),
         ('age', 'clycDbAge'), ('name', 'clycDbName'), ('lives', 'clycDbLivesIn'), ('next', 'clycDbAgeNextYear'), ('salary', 'clycDbSalary'), ('fav', 'clycDbFavourite')]
L = ['(in-package :clyc)',
     '(setf *print-pretty* nil *print-circle* nil *read-default-float-format* (quote double-float))',
     '(set-clyc-extensions (list :sksi))',
     ' '.join('(defvar *%s* nil)' % v for v, _ in terms)]
for v, n in terms: L.append('(setf *%s* (cyc-create-new-ephemeral "%s"))' % (v, n))
UV = '#$UniversalVocabularyMt'
def A(s, mt=UV): L.append('(unless (cyc-assert %s %s) (format t "~&SK assert-failed ~s~%%" (quote %s)))' % (s, mt, s))
def lv(col, n): return '(list #$TheLogicalFieldValueFn *pls* %s %d)' % (col, n)
def pv(name): return '(list #$ThePhysicalFieldValueFn *pps* "%s")' % name
for m in ('mt', 'qmt'):
    A('(list #$isa *%s* #$Microtheory)' % m); A('(list #$genlMt *%s* #$BaseKB)' % m)
A('(list #$genlMt *qmt* *mt*)'); A('(list #$isa *mt* #$SKSIContentMicrotheory)')
for c in ('person', 'city'):
    A('(list #$isa *%s* #$Collection)' % c); A('(list #$genls *%s* #$Individual)' % c)
for fn, col in (('pfn', 'person'), ('cfn', 'city')):
    A('(list #$isa *%s* #$UnaryFunction)' % fn); A('(list #$isa *%s* #$UnreifiableFunction)' % fn)
    A('(list #$arity *%s* 1)' % fn); A('(list #$arg1Isa *%s* #$Thing)' % fn); A('(list #$resultIsa *%s* *%s*)' % (fn, col))
for p in ('age', 'name', 'lives', 'next', 'salary'):
    A('(list #$isa *%s* #$BinaryPredicate)' % p); A('(list #$arity *%s* 2)' % p)
A('(list #$isa *fav* #$UnaryPredicate)'); A('(list #$arity *fav* 1)')
A('(list #$isa *pks* #$StructuredKnowledgeSource)'); A('(list #$isa *pps* #$PhysicalSchema)'); A('(list #$isa *pls* #$LogicalSchema)')
A('(list #$physicalSchemaSourceMap *pps* *pks*)'); A('(list #$logicalSchemaSourceMap *pls* *pks*)'); A('(list #$contentMt *pks* *mt*)')
def dec(col, n, expr): A('(list #$fieldDecoding *pls* %s *pps* %s)' % (lv(col, n), expr))
def mean(sent): A('(list #$meaningSentenceOfSchema *pls* %s)' % sent)
P = lv('*person*', 1)
dec('*person*', 1, '(list *pfn* %s)' % pv('id')); dec('#$Integer', 1, pv('age')); dec('#$CharacterString', 1, pv('name'))
dec('*city*', 1, '(list *cfn* %s)' % pv('city')); dec('#$Integer', 2, '(list #$PlusFn %s 1)' % pv('age')); dec('#$Integer', 3, pv('salary'))
mean('(list *age* %s %s)' % (P, lv('#$Integer', 1))); mean('(list *name* %s %s)' % (P, lv('#$CharacterString', 1)))
mean('(list *lives* %s %s)' % (P, lv('*city*', 1))); mean('(list *next* %s %s)' % (P, lv('#$Integer', 2))); mean('(list *salary* %s %s)' % (P, lv('#$Integer', 3)))
A('(list *fav* (list *cfn* "AUS"))', '*mt*'); A('(list *fav* (list *cfn* "ELP"))', '*mt*')
exp = []
def out(tag, form, value):
    L.append('(format t "~&SK %s ~a~%%" (handler-case (let ((v %s)) (if (stringp v) v (prin1-to-string v))) (error (e) (list :error (remove #\\Newline (princ-to-string e))))))' % (tag, form))
    exp.append('SK %s %s' % (tag, value))
def n(qq, mt='*qmt*'): return '(length (new-cyc-query %s %s))' % (qq, mt)
def ids(qq, var='?P', mt='*qmt*'):
    return '(format nil "~{~a~^,~}" (sort (mapcar (lambda (b) (second (cdr (assoc (quote %s) b)))) (new-cyc-query %s %s)) (function <)))' % (var, qq, mt)
def idl(xs): return ','.join(str(x) for x in sorted(xs)) if xs else ''
def ls(s): return '"%s"' % s.replace('\\', '\\\\').replace('"', '\\"')
def hexof(form): return '(sksi-hex %s)' % form
# the digests the sign-in of the servers rests on, against Python's
msg = bytes(range(256)) * 5
def octs(b): return '(coerce (list %s) (quote (simple-array (unsigned-byte 8) (*))))' % ' '.join(str(x) for x in b)
out('sha256-abc', hexof('(sksi-sha256 (sksi-octets "abc"))'), hashlib.sha256(b'abc').hexdigest())
out('sha256-empty', hexof('(sksi-sha256 (sksi-octets))'), hashlib.sha256(b'').hexdigest())
out('sha256-long', hexof('(sksi-sha256 %s)' % octs(msg[:119])), hashlib.sha256(msg[:119]).hexdigest())
out('sha256-blocks', hexof('(sksi-sha256 %s)' % octs(msg[:128])), hashlib.sha256(msg[:128]).hexdigest())
out('sha1-abc', hexof('(sksi-sha1 (sksi-octets "abc"))'), hashlib.sha1(b'abc').hexdigest())
out('sha1-long', hexof('(sksi-sha1 %s)' % octs(msg[:183])), hashlib.sha1(msg[:183]).hexdigest())
out('hmac', hexof('(sksi-hmac-sha256 (sksi-octets "Jefe") (sksi-octets "what do ya want for nothing?"))'), hmac.new(b'Jefe', b'what do ya want for nothing?', 'sha256').hexdigest())
out('hmac-long-key', hexof('(sksi-hmac-sha256 %s (sksi-octets "x"))' % octs(msg[:100])), hmac.new(msg[:100], b'x', 'sha256').hexdigest())
out('pbkdf2', hexof('(sksi-pbkdf2-sha256 (sksi-octets "password") (sksi-octets "salt") 4096)'), hashlib.pbkdf2_hmac('sha256', b'password', b'salt', 4096).hex())
out('base64', '(list (sksi-base64-encode (sksi-octets "a")) (sksi-base64-encode (sksi-octets "ab")) (sksi-base64-encode (sksi-octets "abc")) (sksi-utf8-string (sksi-base64-decode "Y2x5Yw==")))', '("YQ==" "YWI=" "YWJj" "clyc")')
out('expt-mod', '(sksi-expt-mod 123456789 65537 1000000007)', pow(123456789, 65537, 1000000007))
A30 = people[4][2]; a30 = [p[0] for p in people if p[2] == A30]
def questions(t):
    out(t + '-columns', '(fourth (find *pks* (sksi-sources) :key (function first)))', '("id" "name" "age" "city" "salary")')
    out(t + '-age-all', n('(list *age* (quote ?P) (quote ?A))'), len(people))
    out(t + '-age-of-17', '(new-cyc-query (list *age* (list *pfn* 17) (quote ?A)) *qmt*)', '(((?A . %d)))' % people[16][2])
    out(t + '-age-is', ids('(list *age* (quote ?P) %d)' % A30), idl(a30))
    out(t + '-age-is-float', ids('(list *age* (quote ?P) %d.0d0)' % A30), '')   # numbers meet as CycL terms do: 44.0 is not 44
    out(t + '-age-true', n('(list *age* (list *pfn* 17) %d)' % people[16][2]), 1)
    out(t + '-age-false', n('(list *age* (list *pfn* 17) %d)' % (people[16][2] + 1)), 0)
    out(t + '-age-nobody', n('(list *age* (list *pfn* 9999) (quote ?A))'), 0)
    for i in sorted(special):
        out(t + '-name-%d' % i, ids('(list *name* (quote ?P) %s)' % ls(special[i])), str(i))
    out(t + '-name-of-43', '(equal (new-cyc-query (list *name* (list *pfn* 43) (quote ?N)) *qmt*) (list (list (cons (quote ?N) %s))))' % ls(special[43]), 'T')
    out(t + '-name-nobody', n('(list *name* (quote ?P) "x\' OR \'1\'=\'1\' --")'), 0)
    out(t + '-word-for-a-number', n('(list *age* (quote ?P) "abc")'), 0)
    out(t + '-number-for-a-word', n('(list *name* (quote ?P) 5)'), 0)
    out(t + '-term-for-a-number', n('(list *age* (quote ?P) #$Dog)'), 0)
    out(t + '-lives-all', n('(list *lives* (quote ?P) (quote ?C))'), len([p for p in people if p[3]]))
    out(t + '-lives-aus', ids('(list *lives* (quote ?P) (list *cfn* "AUS"))'), idl([p[0] for p in people if p[3] == 'AUS']))
    out(t + '-null-says-nothing', n('(list *lives* (list *pfn* 10) (quote ?C))'), 0)
    out(t + '-salary-decimal', ids('(list *salary* (quote ?P) 45000.5d0)'), idl([p[0] for p in people if p[4] == 45000.5]))
    out(t + '-salary-whole', ids('(list *salary* (quote ?P) 90000)'), idl([p[0] for p in people if p[4] == 90000]))
    out(t + '-next-year', ids('(list *next* (quote ?P) %d)' % (A30 + 1)), idl(a30))
    out(t + '-join-kb', n('(list #$and (list *fav* (quote ?C)) (list *lives* (quote ?P) (quote ?C)) (list *age* (quote ?P) (quote ?A)))'), len([p for p in people if p[3] in ('AUS', 'ELP')]))
    out(t + '-older', ids('(list #$and (list *age* (quote ?P) (quote ?A)) (list #$greaterThan (quote ?A) 70))'), idl([p[0] for p in people if p[2] > 70]))
    out(t + '-queryable', n('(list #$sksiSourceQueryable *pks*)'), 1)
    out(t + '-many-single-rows', '(loop for i from 1 to 120 count (= 1 (length (new-cyc-query (list *age* (list *pfn* i) (quote ?A)) *qmt*))))', 120)
    out(t + '-password-not-shown', '(list (search "secret" (prin1-to-string (sksi-sources))) (search "secret" (browser-sksi-sources-page)) (and (search "people" (browser-sksi-sources-page)) t))', '(NIL NIL T)')
    out(t + '-after-reconnect', '(progn (sksi-db-close (sksi-find-source *pks*)) %s)' % n('(list *age* (list *pfn* 17) (quote ?A))'), 1)
    out(t + '-too-many-rows', '(let ((*sksi-max-rows* 50)) (list %s %s))' % (n('(list *age* (quote ?P) (quote ?A))'), n('(list *age* (list *pfn* 17) (quote ?A))')), '(0 1)')
def reg(extra): return '(sksi-register-source *pks* :driver %s)' % extra
def refused(tag, extra): out(tag, '(handler-case (progn %s :accepted) (error () :refused))' % reg(extra), ':REFUSED')
for spec in drivers:
    parts = spec.split(':'); kind = parts[0]; port = parts[1] if len(parts) > 1 else ''
    if kind == 'sqlite':
        f = os.path.join(d, 'people.db')
        L.append(reg(':sqlite :file "%s" :table "people"' % f)); L.append('(sksi-activate-source *pks*)')
        questions('sqlite')
        refused('sqlite-no-table', ':sqlite :file "%s" :table "nothere"' % f)
        refused('sqlite-no-file', ':sqlite :file "%s" :table "people"' % os.path.join(d, 'nothere.db'))
        refused('sqlite-table-name-is-not-sql', ':sqlite :file "%s" :table "people; DROP TABLE people"' % f)
        out('sqlite-empty-table', '(progn %s (sksi-activate-source *pks*) %s)' % (reg(':sqlite :file "%s" :table "empty_table" :columns (list "id" "name" "age" "city" "salary")' % f), n('(list *age* (quote ?P) (quote ?A))')), 0)
    elif kind == 'postgresql':
        base = ':postgresql :host "127.0.0.1" :port %s :database "clyctest" :table "people"' % port
        for user, pw in (('clycscram', 'secret-scram'), ('clycmd5', 'secret-md5'), ('clycplain', 'secret-plain'), ('clyctrust', None)):
            L.append(reg(base + ' :user "%s"%s' % (user, (' :password "%s"' % pw) if pw else ''))); L.append('(sksi-activate-source *pks*)')
            if user == 'clycscram': questions('postgresql')
            else: out('postgresql-as-' + user, n('(list *age* (quote ?P) (quote ?A))'), len(people))
        refused('postgresql-wrong-password', base + ' :user "clycscram" :password "wrong"')
        refused('postgresql-wrong-password-md5', base + ' :user "clycmd5" :password "wrong"')
        refused('postgresql-no-password', base + ' :user "clycscram"')
        refused('postgresql-no-table', base.replace('"people"', '"nothere"') + ' :user "clyctrust"')
        refused('postgresql-no-database', base.replace('"clyctest"', '"nothere"') + ' :user "clyctrust"')
        refused('postgresql-nobody-listens', base.replace(':port %s' % port, ':port 1') + ' :user "clyctrust"')
        out('postgresql-schema-and-table', '(progn %s (sksi-activate-source *pks*) %s)' % (reg(base.replace('"people"', '"public.people"') + ' :user "clyctrust"'), n('(list *age* (quote ?P) (quote ?A))')), len(people))
        if len(parts) > 3:
            ca, other = parts[2], parts[3]
            def tls(tag, extra, want, host='localhost'):
                form = reg(base.replace('"127.0.0.1"', '"%s"' % host) + ' :user "clycscram" :password "secret-scram" ' + extra)
                if want is None: out(tag, '(handler-case (progn %s :accepted) (error () :refused))' % form, ':REFUSED')
                else: out(tag, '(progn %s (sksi-activate-source *pks*) %s)' % (form, n('(list *age* (quote ?P) (quote ?A))')), want)
            tls('postgresql-tls-checked', ':tls t :tls-ca-file "%s"' % ca, len(people))
            out('postgresql-tls-is-on', '(sksi-pg-query (sksi-source-handle (sksi-find-source *pks*)) "SELECT ssl FROM pg_stat_ssl WHERE pid = pg_backend_pid()" nil)', '(("t"))')
            out('postgresql-tls-described', '(and (search "encrypted, the certificate checked" (browser-sksi-sources-page)) t)', 'T')
            out('postgresql-tls-single-rows', '(loop for i from 1 to 120 count (= 1 (length (new-cyc-query (list *age* (list *pfn* i) (quote ?A)) *qmt*))))', 120)
            tls('postgresql-tls-by-address', ':tls t :tls-ca-file "%s"' % ca, len(people), '127.0.0.1')
            tls('postgresql-tls-unknown-authority', ':tls t', None)
            tls('postgresql-tls-other-authority', ':tls t :tls-ca-file "%s"' % other, None)
            tls('postgresql-tls-other-name', ':tls t :tls-ca-file "%s"' % ca, None, '127.0.0.2')
            tls('postgresql-tls-other-name-not-checked', ':tls :no-verify', len(people), '127.0.0.2')
            tls('postgresql-tls-not-checked', ':tls :no-verify', len(people))
            tls('postgresql-tls-bad-option', ':tls :maybe', None)
            out('postgresql-plain-is-not-tls', '(progn %s (sksi-pg-query (sksi-source-handle (sksi-find-source *pks*)) "SELECT ssl FROM pg_stat_ssl WHERE pid = pg_backend_pid()" nil))' % reg(base + ' :user "clyctrust"'), '(("f"))')
        L.append(reg(base + ' :user "clyctrust"')); L.append('(sksi-activate-source *pks*)')
        out('postgresql-read-only', '(handler-case (progn (sksi-pg-simple (sksi-source-handle (sksi-find-source *pks*)) "DELETE FROM people") :deleted) (error () :refused))', ':REFUSED')
        out('postgresql-still-there', n('(list *age* (quote ?P) (quote ?A))'), len(people))
    elif kind in ('mysql', 'mariadb'):
        base = ':mysql :host "127.0.0.1" :port %s :database "clyctest" :table "people" :user "clyc"' % port
        L.append(reg(base + ' :password "secret-my"')); L.append('(sksi-activate-source *pks*)')
        questions(kind)
        out(kind + '-signs-in-again', '(progn %s (sksi-activate-source *pks*) %s)' % (reg(base + ' :password "secret-my"'), n('(list *age* (quote ?P) (quote ?A))')), len(people))
        refused(kind + '-wrong-password', base + ' :password "wrong"')
        refused(kind + '-no-table', base.replace('"people"', '"nothere"') + ' :password "secret-my"')
        out(kind + '-tls-not-checked', '(progn %s (sksi-activate-source *pks*) %s)' % (reg(base + ' :password "secret-my" :tls :no-verify'), n('(list *age* (quote ?P) (quote ?A))')), len(people))
        out(kind + '-tls-is-on', '(let ((r (sksi-mysql-query (sksi-source-handle (sksi-find-source *pks*)) "SHOW SESSION STATUS LIKE \'Ssl_cipher\'"))) (and (stringp (second (first r))) (plusp (length (second (first r))))))', 'T')
        out(kind + '-tls-single-rows', '(loop for i from 1 to 120 count (= 1 (length (new-cyc-query (list *age* (list *pfn* i) (quote ?A)) *qmt*))))', 120)
        out(kind + '-tls-first-sign-in', '(progn %s (sksi-activate-source *pks*) %s)' % (reg(base.replace('"clyc"', '"clyc2"') + ' :password "secret-my2" :tls :no-verify'), n('(list *age* (quote ?P) (quote ?A))')), len(people))
        refused(kind + '-tls-unknown-authority', base + ' :password "secret-my" :tls t')
        if len(parts) > 2:
            refused(kind + '-tls-certificate-for-another-name', base + ' :password "secret-my" :tls t :tls-ca-file "%s"' % parts[2])
        L.append(reg(base + ' :password "secret-my"')); L.append('(sksi-activate-source *pks*)')
        out(kind + '-one-statement', '(handler-case (progn (sksi-mysql-query (sksi-source-handle (sksi-find-source *pks*)) "SELECT 1; SELECT 2") :ran) (error () :refused))', ':REFUSED')
        out(kind + '-read-only', '(handler-case (progn (sksi-mysql-query (sksi-source-handle (sksi-find-source *pks*)) "DELETE FROM people") :deleted) (error () :refused))', ':REFUSED')
        out(kind + '-still-there', n('(list *age* (quote ?P) (quote ?A))'), len(people))
out('before-save', '(progn (sksi-before-save-world) (let ((s (sksi-find-source *pks*))) (list (getf (sksi-source-spec s) :password) (sksi-source-handle s) (sksi-source-active? s))))', '(NIL NIL NIL)')
open(os.path.join(d, 'sksidb.lisp'), 'w', encoding='utf-8').write('\n'.join(L) + '\n')
open(os.path.join(d, 'sksidb.expected'), 'w', encoding='utf-8').write('\n'.join(exp) + '\n')
print(len(exp))
