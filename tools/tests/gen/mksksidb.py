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
cities = [('AUS', 'Austin', 961855), ('DAL', 'Dallas', 1304379), ('HOU', 'Houston', 2304580), ('SAT', 'San Antonio', 1434625), ('ELP', 'El Paso', 678815), ('NYC', 'New York', 8336817)]
months = 'January February March April May June July August September October November December'.split()
births = [(i, '%04d-%02d-%02d' % (1950 + (i * 7) % 60, 1 + (i * 5) % 12, 1 + (i * 11) % 28), '%04d-%02d-%02d %02d:%02d:%02d' % (2020 + i % 5, 1 + i % 12, 1 + i % 28, i % 24, (i * 7) % 60, (i * 13) % 60)) for i in range(1, 31)]
births[4] = (5, '1969-07-20', births[4][2]); births[9] = (10, None, births[9][2]); births[19] = (20, '1969-07-20', None)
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
    # a table of 162,000 rows, made in the store from the people (180 x 180 x 5)
    f.write('CREATE TABLE big AS SELECT (c.k * 1000000 + a.id * 1000 + b.id) AS id, b.age AS v FROM people a, people b, (SELECT 1 AS k UNION ALL SELECT 2 UNION ALL SELECT 3 UNION ALL SELECT 4 UNION ALL SELECT 5) c;\n')
    f.write('CREATE TABLE births (id integer NOT NULL PRIMARY KEY, born date, seen timestamp NULL);\n')
    for b in births: f.write('INSERT INTO births (id, born, seen) VALUES (%d, %s, %s);\n' % (b[0], ("'%s'" % b[1]) if b[1] else 'NULL', ("'%s'" % b[2]) if b[2] else 'NULL'))
    f.write('CREATE TABLE cities (code varchar(10) NOT NULL PRIMARY KEY, cityname varchar(100), population integer);\n')
    for c in cities: f.write('INSERT INTO cities (code, cityname, population) VALUES (%s);\n' % ', '.join(q(v) for v in c))
# the same people as CSV, for the web-source checks (served by gen/sparql-server.py)
import csv
with open(os.path.join(d, 'people.csv'), 'w', encoding='utf-8', newline='') as f:
    w = csv.writer(f); w.writerow(['id', 'name', 'age', 'city', 'salary'])
    for p in people: w.writerow([p[0], p[1], p[2], p[3] or '', p[4]])
# the same people as RDF, for the SPARQL endpoint
def ntlit(v): return '"%s"' % v.replace('\\', '\\\\').replace('"', '\\"')
with open(os.path.join(d, 'people.nt'), 'w', encoding='utf-8') as f:
    X = 'http://www.w3.org/2001/XMLSchema#'
    for i, name, age, city, salary in people:
        S = '<http://ex.org/person/%d>' % i
        f.write('%s <http://ex.org/name> %s%s .\n' % (S, ntlit(name), '@en' if i % 3 == 0 else ''))
        f.write('%s <http://ex.org/age> "%d"^^<%sinteger> .\n' % (S, age, X))
        f.write('%s <http://ex.org/salary> "%s"^^<%sdouble> .\n' % (S, repr(salary), X))
        if city: f.write('%s <http://ex.org/livesIn> <http://ex.org/city/%s> .\n' % (S, city))
        if i % 20 == 0: f.write('%s <http://ex.org/livesIn> "somewhere" .\n' % S)
db = sqlite3.connect(os.path.join(d, 'people.db'))
db.executescript(open(os.path.join(d, 'people.sql'), encoding='utf-8').read()); db.commit(); db.close()

terms = [('mt', 'ClycDbContentMt'), ('qmt', 'ClycDbQueryMt'), ('pks', 'ClycDbPeopleKS'), ('pps', 'ClycDbPeoplePS'), ('pls', 'ClycDbPeopleLS'),
         ('person', 'ClycDbPerson'), ('city', 'ClycDbCity'), ('pfn', 'ClycDbPersonFn'), ('cfn', 'ClycDbCityFn'),
         ('dks', 'ClycDbWholeKS'), ('kks', 'ClycDbTableKS'), ('kps', 'ClycDbTablePS'), ('fks', 'ClycDbFileKS'), ('fps', 'ClycDbFilePS'),
         ('cks', 'ClycDbCitiesKS'), ('cps', 'ClycDbCitiesPS'), ('cls', 'ClycDbCitiesLS'), ('cname', 'clycDbCityName'), ('pop', 'clycDbPopulation'),
         ('bks', 'ClycDbBirthsKS'), ('bps', 'ClycDbBirthsPS'), ('bls', 'ClycDbBirthsLS'), ('born', 'clycDbBorn'), ('seen', 'clycDbSeen'),
         ('bigv', 'clycDbBigValue'),
         ('sks', 'ClycDbRdfKS'), ('sps', 'ClycDbRdfPS'), ('sls', 'ClycDbRdfLS'), ('rage', 'clycDbRdfAge'), ('rname', 'clycDbRdfName'), ('rlives', 'clycDbRdfLivesIn'), ('rsalary', 'clycDbRdfSalary'),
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
for p in ('bigv', 'born', 'seen', 'cname', 'pop', 'age', 'name', 'lives', 'next', 'salary', 'rage', 'rname', 'rlives', 'rsalary'):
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
# a table with a date and a timestamp column
A('(list #$isa *bks* #$StructuredKnowledgeSource)'); A('(list #$isa *bps* #$PhysicalSchema)'); A('(list #$isa *bls* #$LogicalSchema)')
A('(list #$physicalSchemaSourceMap *bps* *bks*)'); A('(list #$logicalSchemaSourceMap *bls* *bks*)'); A('(list #$contentMt *bks* *mt*)')
def blv(col, n_): return '(list #$TheLogicalFieldValueFn *bls* %s %d)' % (col, n_)
def bpv(name): return '(list #$ThePhysicalFieldValueFn *bps* "%s")' % name
for col in ('born', 'seen'):
    A('(list #$physicalFields *bps* (list #$PhysicalFieldFn *bps* "%s"))' % col); A('(list #$indexicalForPhysicalField (list #$PhysicalFieldFn *bps* "%s") %s)' % (col, bpv(col)))
A('(list #$fieldDecoding *bls* %s *bps* (list *pfn* %s))' % (blv('*person*', 1), bpv('id')))
A('(list #$fieldDecoding *bls* %s *bps* (list #$SKSIDateDecodeFn %s "YYYY-MM-DD"))' % (blv('#$Date', 1), bpv('born')))
A('(list #$fieldDecoding *bls* %s *bps* (list #$SKSIDateDecodeFn %s "YYYY-MM-DD HH:MM:SS"))' % (blv('#$Date', 2), bpv('seen')))
A('(list #$fieldEncoding *bps* %s *bls* (list #$DateEncodeStringFn "YYYY-MM-DD" %s))' % (bpv('born'), blv('#$Date', 1)))
A('(list #$meaningSentenceOfSchema *bls* (list *born* %s %s))' % (blv('*person*', 1), blv('#$Date', 1)))
A('(list #$meaningSentenceOfSchema *bls* (list *seen* %s %s))' % (blv('*person*', 1), blv('#$Date', 2)))
def dayterm(text):
    y, m, dd = text.split('-'); return '(#$DayFn %d (#$MonthFn #$%s (#$YearFn %d)))' % (int(dd), months[int(m) - 1], int(y))
def secterm(text):
    day, clock = text.split(' '); h, mi, se = clock.split(':')
    return '(#$SecondFn %d (#$MinuteFn %d (#$HourFn %d %s)))' % (int(se), int(mi), int(h), dayterm(day))
# a second table of the same database
A('(list #$isa *cks* #$StructuredKnowledgeSource)'); A('(list #$isa *cps* #$PhysicalSchema)'); A('(list #$isa *cls* #$LogicalSchema)')
A('(list #$physicalSchemaSourceMap *cps* *cks*)'); A('(list #$logicalSchemaSourceMap *cls* *cks*)'); A('(list #$contentMt *cks* *mt*)')
def clv(col, n_): return '(list #$TheLogicalFieldValueFn *cls* %s %d)' % (col, n_)
def cpv(name): return '(list #$ThePhysicalFieldValueFn *cps* "%s")' % name
for col, n_, e in (('*city*', 1, '(list *cfn* %s)' % cpv('code')), ('#$CharacterString', 1, cpv('cityname')), ('#$Integer', 1, cpv('population'))):
    A('(list #$fieldDecoding *cls* %s *cps* %s)' % (clv(col, n_), e))
A('(list #$meaningSentenceOfSchema *cls* (list *cname* %s %s))' % (clv('*city*', 1), clv('#$CharacterString', 1)))
A('(list #$meaningSentenceOfSchema *cls* (list *pop* %s %s))' % (clv('*city*', 1), clv('#$Integer', 1)))
# the endpoint's triples: a predicate of the store is a predicate here when the column p says so
A('(list #$isa *sks* #$StructuredKnowledgeSource)'); A('(list #$isa *sps* #$PhysicalSchema)'); A('(list #$isa *sls* #$LogicalSchema)')
A('(list #$physicalSchemaSourceMap *sps* *sks*)'); A('(list #$logicalSchemaSourceMap *sls* *sks*)'); A('(list #$contentMt *sks* *mt*)')
def slv(col, n): return '(list #$TheLogicalFieldValueFn *sls* %s %d)' % (col, n)
def spv(name): return '(list #$ThePhysicalFieldValueFn *sps* "%s")' % name
for col, n_, e in (('*person*', 1, '(list *pfn* %s)' % spv('s')), ('*city*', 1, '(list *cfn* %s)' % spv('o')), ('#$Thing', 1, spv('o')), ('#$CharacterString', 1, spv('p')), ('#$CharacterString', 2, spv('otype'))):
    A('(list #$fieldDecoding *sls* %s *sps* %s)' % (slv(col, n_), e))
def smean(pred, iri, obj, kind):
    A('(list #$conditionalMeaningSentenceOfSchema (list #$TheSet *sls*) (list #$and (list #$equals %s "http://ex.org/%s") (list #$equals %s "%s")) *sls* (list *%s* %s %s))' % (slv('#$CharacterString', 1), iri, slv('#$CharacterString', 2), kind, pred, slv('*person*', 1), obj))
smean('rage', 'age', slv('#$Thing', 1), 'literal'); smean('rname', 'name', slv('#$Thing', 1), 'literal')
smean('rsalary', 'salary', slv('#$Thing', 1), 'literal'); smean('rlives', 'livesIn', slv('*city*', 1), 'iri')
A('(list *fav* (list *cfn* "http://ex.org/city/AUS"))', '*mt*')
# count the statements the conjunction module sends
L.append('(defvar *sk-statements* 0)')
L.append('(sb-int:encapsulate (quote sksi-db-run-statement) (quote count) (lambda (f source statement) (incf *sk-statements*) (funcall f source statement)))')
L.append('(sb-int:encapsulate (quote sksi-sparql-join-rows) (quote count) (lambda (f plan) (incf *sk-statements*) (funcall f plan)))')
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
def questions(t, how):
    # the cities table of the same database, as a source of its own
    L.append('(sksi-register-source *cks* :driver %s)' % how.replace('"people"', '"cities"')); L.append('(sksi-activate-source *cks*)')
    # a great table: described in one call, and every row fetched in a time that is not quadratic
    BIG = len(people) * len(people) * 5
    L.append('(sksi-map-table "ClycDbBigKS" :key "id" :columns (list (list "v" *bigv*)) :content-mt *mt*)')
    L.append('(sksi-register-source "ClycDbBigKS" :driver %s)' % how.replace('"people"', '"big"')); L.append('(sksi-activate-source "ClycDbBigKS")')
    def bigrec(i): return '(list #$SourceSchemaObjectFn (find-constant "ClycDbBigKS") (find-constant "ClycDbBigKS-LS") %d)' % i
    out(t + '-big-one', '(new-cyc-query (list *bigv* %s (quote ?V)) *qmt*)' % bigrec(3000000 + 17 * 1000 + 5), '(((?V . %d)))' % people[4][2])
    out(t + '-big-fetch', '(let* ((start (get-internal-real-time)) (rows (let ((*sksi-row-cache-seconds* 0)) (sksi-db-fetch (sksi-find-source (find-constant "ClycDbBigKS")) nil)))) (list (length rows) (< (/ (- (get-internal-real-time) start) internal-time-units-per-second) 8)))', '(%d T)' % BIG)
    out(t + '-big-all', '(let* ((start (get-internal-real-time)) (answers (new-cyc-query (list *bigv* (quote ?X) (quote ?V)) *qmt*))) (list (length answers) (< (/ (- (get-internal-real-time) start) internal-time-units-per-second) 40)))', '(%d T)' % BIG)
    out(t + '-big-statement', '(let* ((start (get-internal-real-time)) (answers (new-cyc-query (list #$and (list *bigv* (quote ?X) (quote ?V)) (list #$greaterThan (quote ?V) 70)) *qmt*))) (list (length answers) (< (/ (- (get-internal-real-time) start) internal-time-units-per-second) 40)))', '(%d T)' % (len([p for p in people if p[2] > 70]) * len(people) * 5))
    L.append('(sksi-unregister-source "ClycDbBigKS")')
    # date and timestamp columns, as each store gives them
    L.append('(sksi-register-source *bks* :driver %s)' % how.replace('"people"', '"births"')); L.append('(sksi-activate-source *bks*)')
    out(t + '-date-all', '(list %s %s)' % (n('(list *born* (quote ?P) (quote ?D))'), n('(list *seen* (quote ?P) (quote ?D))')), '(%d %d)' % (len([b for b in births if b[1]]), len([b for b in births if b[2]])))
    out(t + '-date-of-3', '(new-cyc-query (list *born* (list *pfn* 3) (quote ?D)) *qmt*)', '(((?D %s)))' % dayterm(births[2][1])[1:-1])
    out(t + '-date-by-day', ids('(list *born* (quote ?P) (list #$DayFn 20 (list #$MonthFn #$July (list #$YearFn 1969))))'), '5,20')
    out(t + '-date-null', n('(list *born* (list *pfn* 10) (quote ?D))'), 0)
    out(t + '-timestamp-of-3', '(new-cyc-query (list *seen* (list *pfn* 3) (quote ?D)) *qmt*)', '(((?D %s)))' % secterm(births[2][2])[1:-1])
    L.append('(sksi-unregister-source *bks*)')
    big = [c[0] for c in cities if c[2] > 1000000]
    QT = '(list #$and (list *lives* (quote ?P) (quote ?C)) (list *pop* (quote ?C) (quote ?S)) (list #$greaterThan (quote ?S) 1000000))'
    out(t + '-two-tables', ids(QT), idl([p[0] for p in people if p[3] in big]))
    out(t + '-two-tables-one-statement', '(let ((*sk-statements* 0)) %s *sk-statements*)' % n(QT), 1)
    out(t + '-two-tables-three', '(new-cyc-query (list #$and (list *lives* (list *pfn* 17) (quote ?C)) (list *cname* (quote ?C) (quote ?N)) (list *pop* (quote ?C) (quote ?S))) *qmt*)', '(((?C #$ClycDbCityFn "%s") (?N . "%s") (?S . %d)))' % [c for c in cities if c[0] == people[16][3]][0] if people[16][3] else 'NIL')
    out(t + '-two-tables-by-name', ids('(list #$and (list *cname* (quote ?C) "Dallas") (list *lives* (quote ?P) (quote ?C)) (list *age* (quote ?P) (quote ?A)) (list #$lessThan (quote ?A) 50))'), idl([p[0] for p in people if p[3] == 'DAL' and p[2] < 50]))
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
    # whole conjunctions as one statement
    Q1 = '(list #$and (list *age* (quote ?P) (quote ?A)) (list #$greaterThan (quote ?A) 70))'
    out(t + '-stmt-compare', ids(Q1), idl([p[0] for p in people if p[2] > 70]))
    out(t + '-stmt-compare-used', '(let ((*sk-statements* 0)) %s *sk-statements*)' % ids(Q1), 1)
    out(t + '-stmt-two-literals', ids('(list #$and (list *age* (quote ?P) (quote ?A)) (list *name* (quote ?P) (quote ?N)) (list #$lessThanOrEqualTo (quote ?A) 30))'), idl([p[0] for p in people if p[2] <= 30]))
    out(t + '-stmt-self-join', '(length (new-cyc-query (list #$and (list *age* (quote ?P) (quote ?A)) (list *age* (quote ?Q) (quote ?B)) (list *lives* (quote ?P) (quote ?C)) (list *lives* (quote ?Q) (quote ?C)) (list #$greaterThan (quote ?A) (quote ?B)) (list #$greaterThan (quote ?B) 74)) *qmt*))', len([1 for p in people for q in people if p[3] and p[3] == q[3] and p[2] > q[2] > 74]))
    out(t + '-stmt-bound', ids('(list #$and (list *lives* (quote ?P) (list *cfn* "AUS")) (list *age* (quote ?P) (quote ?A)) (list #$lessThan (quote ?A) 40))'), idl([p[0] for p in people if p[3] == 'AUS' and p[2] < 40]))
    out(t + '-stmt-salary', ids('(list #$and (list *salary* (quote ?P) (quote ?S)) (list #$greaterThanOrEqualTo (quote ?S) 45000.5d0) (list #$lessThan (quote ?S) 90000))'), idl([p[0] for p in people if 45000.5 <= p[4] < 90000]))
    out(t + '-stmt-equal-numbers', n('(list #$and (list *age* (quote ?P) (quote ?A)) (list *salary* (quote ?P) (quote ?S)) (list #$numericallyEquals (quote ?A) (quote ?S)))'), 0)
    out(t + '-stmt-word-compared', n('(list #$and (list *name* (quote ?P) (quote ?N)) (list #$greaterThan (quote ?N) 5))'), 0)
    out(t + '-stmt-none', n('(list #$and (list *age* (quote ?P) (quote ?A)) (list #$greaterThan (quote ?A) 500))'), 0)
    # comparisons checked on the rows the statement returns (the source-only predicates, text)
    QE = '(list #$and (list *name* (quote ?P) (quote ?N)) (list *age* (quote ?P) (quote ?A)) (list #$sksiEquals (quote ?A) %d))' % A30
    out(t + '-cmp-equals', ids(QE), idl(a30))
    out(t + '-cmp-equals-used', '(let ((*sk-statements* 0)) %s *sk-statements*)' % ids(QE), 1)
    out(t + '-cmp-any', n('(list #$and (list *age* (quote ?P) (quote ?A)) (list *lives* (quote ?P) (quote ?C)) (list #$sksiEqualsAny (quote ?A) (list #$TheSet 30 40 50 60)))'), len([p for p in people if p[2] in (30, 40, 50, 60) and p[3]]))
    out(t + '-cmp-different', n('(list #$and (list *age* (quote ?P) (quote ?A)) (list *lives* (quote ?P) (quote ?C)) (list #$sksiDifferent (quote ?C) (list *cfn* "AUS")) (list #$greaterThan (quote ?A) 60))'), len([p for p in people if p[2] > 60 and p[3] and p[3] != 'AUS']))
    out(t + '-cmp-substring', n('(list #$and (list *name* (quote ?P) (quote ?N)) (list *age* (quote ?P) (quote ?A)) (list #$substring "Lee1" (quote ?N)))'), len([p for p in people if 'Lee1' in p[1]]))
    out(t + '-cmp-prefix-ci', n('(list #$and (list *name* (quote ?P) (quote ?N)) (list *age* (quote ?P) (quote ?A)) (list #$greaterThan (quote ?A) 40) (list #$substring-CaseInsensitive "LEE" (quote ?N)))'), len([p for p in people if p[2] > 40 and 'lee' in p[1].lower()]))
    # (a literal of the KB first: what is left of the conjunction for each of its answers goes as a statement)
    out(t + '-stmt-with-a-kb-literal', n('(list #$and (list *fav* (quote ?C)) (list *lives* (quote ?P) (quote ?C)) (list *age* (quote ?P) (quote ?A)) (list #$greaterThan (quote ?A) 40))'), len([p for p in people if p[3] in ('AUS', 'ELP') and p[2] > 40]))
    out(t + '-stmt-not-through-a-function', '(let ((*sk-statements* 0)) (list %s *sk-statements*))' % n('(list #$and (list *next* (quote ?P) (quote ?A)) (list #$greaterThan (quote ?A) 70))'), '(%d 0)' % len([p for p in people if p[2] + 1 > 70]))
    out(t + '-stmt-off-with-the-group', '(progn (set-clyc-extensions nil) (prog1 %s (set-clyc-extensions (list :sksi))))' % n(Q1), 0)
    # the KB's own switches: no conjunction for this source, and its row count as the cost of the whole table
    L.append('(cyc-assert (list #$sksDoesNotAllowConjunctiveRemoval *pks*) #$UniversalVocabularyMt)')
    out(t + '-stmt-forbidden-by-the-kb', '(let ((*sk-statements* 0)) (list %s *sk-statements*))' % ids(Q1), '(%s 0)' % ('"%s"' % idl([p[0] for p in people if p[2] > 70])))
    L.append('(cyc-unassert (list #$sksDoesNotAllowConjunctiveRemoval *pks*) #$UniversalVocabularyMt)')
    out(t + '-stmt-allowed-again', '(let ((*sk-statements* 0)) %s *sk-statements*)' % ids(Q1), 1)
    out(t + '-cost-counted', '(list (removal-clyc-sksi-pos-cost (list *age* (quote ?P) (quote ?A))) (removal-clyc-sksi-pos-cost (list *pop* (quote ?C) (quote ?S))))', '(%d %d)' % (len(people), len(cities)))
    out(t + '-cost-count-kept', '(let ((n 0)) (sb-int:encapsulate (quote sksi-db-run-statement-1) (quote n) (lambda (f source statement) (incf n) (funcall f source statement))) (removal-clyc-sksi-pos-cost (list *age* (quote ?P) (quote ?A))) (sb-int:unencapsulate (quote sksi-db-run-statement-1) (quote n)) n)', 0)
    out(t + '-cost-ceiling', '(let ((*sksi-cost-ceiling* 50)) (removal-clyc-sksi-pos-cost (list *age* (quote ?P) (quote ?A))))', 50)
    L.append('(cyc-assert (list #$rowCount-SKS *pks* 5000000) #$UniversalVocabularyMt)')
    out(t + '-cost-a-great-table-is-still-asked', '(list (removal-clyc-sksi-pos-cost (list *age* (quote ?P) (quote ?A))) %s)' % n('(list *age* (quote ?P) (quote ?A))'), '(19999 %d)' % len(people))
    L.append('(cyc-unassert (list #$rowCount-SKS *pks* 5000000) #$UniversalVocabularyMt)')
    L.append('(cyc-assert (list #$rowCount-SKS *pks* 7) #$UniversalVocabularyMt)')
    out(t + '-cost-row-count', '(list (removal-clyc-sksi-pos-cost (list *age* (quote ?P) (quote ?A))) (removal-clyc-sksi-pos-cost (list *age* (list *pfn* 3) (quote ?A))))', '(7 10)')
    L.append('(cyc-unassert (list #$rowCount-SKS *pks* 7) #$UniversalVocabularyMt)')
    # one connection, several threads at once (the API servers answer clients in threads)
    out(t + '-threads', '(let* ((source (sksi-find-source *pks*)) (ages (make-array %d)) (threads (loop for k from 0 below 6 collect (let ((k k)) (bt:make-thread (lambda () (let ((*sksi-row-cache-seconds* 0)) (loop for i from (1+ k) to %d by 6 do (let ((rows (sksi-source-matching-rows source (list (cons "id" i))))) (setf (aref ages (1- i)) (and (= 1 (length rows)) (cdr (assoc "age" (first rows) :test (function string=)))))))) t)))))) (mapc (function bt:join-thread) threads) (equal (coerce ages (quote list)) (list %s)))' % (len(people), len(people), ' '.join(str(p[2]) for p in people)), 'T')
    out(t + '-threads-statements', '(let* ((source (sksi-find-source *pks*)) (threads (loop for k from 0 below 4 collect (bt:make-thread (lambda () (loop repeat 15 always (= %d (first (first (sksi-db-run-statement-1 source (list (format nil "SELECT count(*) FROM ~a" (sksi-join-table-name source))))))))))))) (every (function bt:join-thread) threads))' % len(people), 'T')
    # values a store may refuse: nothing comes back, nothing is signalled, and the connection goes on
    hostile = ['(list *age* (quote ?P) %d)' % (10 ** 30), '(list *age* (quote ?P) "not a number")', '(list *age* (quote ?P) 2.5d0)', '(list *age* (quote ?P) -1)',
               '(list *name* (quote ?P) (make-string 5000 :initial-element #\\a))', '(list *name* (quote ?P) (coerce (list #\\a (code-char 0) #\\b) (quote string)))',
               '(list *name* (quote ?P) (coerce (list (code-char 233) (code-char 8364) (code-char 128512) #\\\' #\\" #\\\\ #\\; #\\-  #\\-) (quote string)))', '(list *name* (quote ?P) 44)',
               '(list *lives* (quote ?P) (list *cfn* 5))', '(list *lives* (quote ?P) (list *cfn* (list *cfn* "AUS")))', '(list *salary* (quote ?P) 1d300)', '(list *salary* (quote ?P) "x")',
               '(list *age* (list *pfn* %d) (quote ?A))' % (10 ** 30), '(list *age* (list *pfn* "x") (quote ?A))', '(list *age* (list *pfn* 2.5d0) (quote ?A))',
               '(list #$and (list *age* (quote ?P) (quote ?A)) (list #$greaterThan (quote ?A) %d))' % (10 ** 30), '(list #$and (list *age* (quote ?P) (quote ?A)) (list #$lessThan (quote ?A) -1d300))']
    out(t + '-hostile', '(let ((*inference-debug?* t)) (list %s))' % ' '.join('(handler-case (length (new-cyc-query %s *qmt*)) (error () :error))' % h for h in hostile), '(%s)' % ' '.join('0' for h in hostile))
    out(t + '-hostile-then-well', n('(list *age* (quote ?P) (quote ?A))'), len(people))
    out(t + '-queryable', n('(list #$sksiSourceQueryable *pks*)'), 1)
    out(t + '-many-single-rows', '(let ((*sksi-row-cache-seconds* 0)) (loop for i from 1 to 120 count (= 1 (length (new-cyc-query (list *age* (list *pfn* i) (quote ?A)) *qmt*)))))', 120)
    out(t + '-join-in-the-store', n('(list #$and (list *age* (quote ?P) (quote ?A)) (list *lives* (quote ?P) (quote ?C)) (list *name* (quote ?P) (quote ?N)))'), len([p for p in people if p[3]]))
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
        questions('sqlite', ':sqlite :file "%s" :table "people"' % f)
        A('(list #$isa *fks* #$StructuredKnowledgeSource)'); A('(list #$isa *fps* #$PhysicalSchema)'); A('(list #$physicalSchemaSourceMap *fps* *fks*)')
        A('(list #$filenameForSKS *fks* "%s")' % f); A('(list #$schemaName-SKS *fps* "people")')
        out('kb-file-spec', '(sksi-kb-connection-spec *fks*)', '(:DRIVER :SQLITE :TABLE "people" :FILE "%s")' % f)
        out('kb-file-unconfirmed', '(handler-case (progn (sksi-register-source-from-kb *fks*) :accepted) (error () :refused))', ':REFUSED')
        out('kb-file-register', '(progn (sksi-register-source-from-kb *fks* :confirm-file "%s") (fourth (find *fks* (sksi-sources) :key (function first))))' % f, '("id" "name" "age" "city" "salary")')
        out('kb-nothing-said', '(list (sksi-kb-connection-spec *pks*) (handler-case (progn (sksi-register-source-from-kb *pks* :confirm-host "127.0.0.1") :accepted) (error () :refused)))', '(NIL :REFUSED)')
        L.append('(sksi-unregister-source *fks*)')
        refused('sqlite-no-table', ':sqlite :file "%s" :table "nothere"' % f)
        refused('sqlite-no-file', ':sqlite :file "%s" :table "people"' % os.path.join(d, 'nothere.db'))
        refused('sqlite-table-name-is-not-sql', ':sqlite :file "%s" :table "people; DROP TABLE people"' % f)
        out('sqlite-empty-table', '(progn %s (sksi-activate-source *pks*) %s)' % (reg(':sqlite :file "%s" :table "empty_table" :columns (list "id" "name" "age" "city" "salary")' % f), n('(list *age* (quote ?P) (quote ?A))')), 0)
    elif kind == 'postgresql':
        base = ':postgresql :host "127.0.0.1" :port %s :database "clyctest" :table "people"' % port
        for user, pw in (('clycscram', 'secret-scram'), ('clycmd5', 'secret-md5'), ('clycplain', 'secret-plain'), ('clyctrust', None)):
            L.append(reg(base + ' :user "%s"%s' % (user, (' :password "%s"' % pw) if pw else ''))); L.append('(sksi-activate-source *pks*)')
            if user == 'clycscram': questions('postgresql', base + ' :user "clycscram" :password "secret-scram"')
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
        # the place of the source described in the KB: a database and a table that is a part of it
        for k in ('dks', 'kks'): A('(list #$isa *%s* #$StructuredKnowledgeSource)' % k)
        A('(list #$isa *kps* #$PhysicalSchema)'); A('(list #$physicalSchemaSourceMap *kps* *kks*)')
        A('(list #$subKS-Direct *dks* *kks*)'); A('(list #$sqlProgramForSKS *dks* #$PostgreSQL)')
        A('(list #$serverOfSKS *dks* "127.0.0.1")')
        A('(list #$userNameForSKS *dks* "clycscram")'); A('(list #$passwordForSKS *dks* "not the password")')
        A('(list #$structuredKnowledgeSourceName *dks* "clyctest")'); A('(list #$structuredKnowledgeSourceName *kks* "people")')
        out('kb-spec', '(sksi-kb-connection-spec *kks*)', '(:DRIVER :POSTGRESQL :HOST "127.0.0.1" :USER "clycscram" :DATABASE "clyctest" :TABLE "people")')
        def fromkb(tag, extra, want):
            out(tag, '(handler-case (progn (sksi-register-source-from-kb *kks* :port %s %s) (fourth (find *kks* (sksi-sources) :key (function first)))) (error () :refused))' % (port, extra), want)
        s_marker = None
        fromkb('kb-register-unconfirmed', ':password "secret-scram"', ':REFUSED')
        fromkb('kb-register-another-host', ':password "secret-scram" :confirm-host "localhost"', ':REFUSED')
        fromkb('kb-register-kb-password-not-used', ':confirm-host "127.0.0.1"', ':REFUSED')
        fromkb('kb-register', ':password "secret-scram" :confirm-host "127.0.0.1"', '("id" "name" "age" "city" "salary")')
        out('kb-reify', '(sksi-reify-physical-schema *kks* :mt *mt*)', 15)
        out('kb-reify-again', '(sksi-reify-physical-schema *kks* :mt *mt*)', 0)
        out('kb-fields', '(list %s (new-cyc-query (list #$fieldName (list #$PhysicalFieldFn *kps* "age") (quote ?N)) *qmt*) %s)' % (n('(list #$physicalFields *kps* (quote ?F))'), n('(list #$indexicalForPhysicalField (quote ?F) (list #$ThePhysicalFieldValueFn *kps* "city"))')), '(5 (((?N . "age"))) 1)')
        out('postgresql-read-only', '(handler-case (progn (sksi-pg-simple (sksi-source-handle (sksi-find-source *pks*)) "DELETE FROM people") :deleted) (error () :refused))', ':REFUSED')
        out('postgresql-still-there', n('(list *age* (quote ?P) (quote ?A))'), len(people))
    elif kind == 'sparql':
        url = 'http://127.0.0.1:%s' % port
        def sreg(extra): return '(sksi-register-source *sks* :driver :sparql %s)' % extra
        def srefused(tag, extra): out(tag, '(handler-case (progn %s :accepted) (error () :refused))' % sreg(extra), ':REFUSED')
        def per(i): return '(list *pfn* "http://ex.org/person/%d")' % i
        def squestions(t):
            out(t + '-age-all', n('(list *rage* (quote ?P) (quote ?A))'), len(people))
            out(t + '-age-of-17', '(new-cyc-query (list *rage* %s (quote ?A)) *qmt*)' % per(17), '(((?A . %d)))' % people[16][2])
            out(t + '-age-is', n('(list *rage* (quote ?P) %d)' % A30), len(a30))
            out(t + '-age-true', n('(list *rage* %s %d)' % (per(17), people[16][2])), 1)
            out(t + '-age-false', n('(list *rage* %s %d)' % (per(17), people[16][2] + 1)), 0)
            out(t + '-nobody', n('(list *rage* %s (quote ?A))' % per(9999)), 0)
            out(t + '-no-iri', n('(list *rage* (list *pfn* "not an <iri>") (quote ?A))'), 0)
            for i in sorted(special):
                out(t + '-name-%d' % i, '(new-cyc-query (list *rname* (quote ?P) %s) *qmt*)' % ls(special[i]), '(((?P #$ClycDbPersonFn "http://ex.org/person/%d")))' % i)
            out(t + '-name-of-43', '(equal (new-cyc-query (list *rname* %s (quote ?N)) *qmt*) (list (list (cons (quote ?N) %s))))' % (per(43), ls(special[43])), 'T')
            out(t + '-lives-all', n('(list *rlives* (quote ?P) (quote ?C))'), len([p for p in people if p[3]]))
            out(t + '-lives-aus', n('(list *rlives* (quote ?P) (list *cfn* "http://ex.org/city/AUS"))'), len([p for p in people if p[3] == 'AUS']))
            out(t + '-a-literal-is-no-city', n('(list *rlives* (quote ?P) (list *cfn* "somewhere"))'), 0)
            out(t + '-salary-decimal', n('(list *rsalary* (quote ?P) 45000.5d0)'), len([p for p in people if p[4] == 45000.5]))
            out(t + '-salary-whole', n('(list *rsalary* (quote ?P) 90000)'), len([p for p in people if p[4] == 90000]))
            out(t + '-join-kb', n('(list #$and (list *fav* (quote ?C)) (list *rlives* (quote ?P) (quote ?C)) (list *rage* (quote ?P) (quote ?A)))'), len([p for p in people if p[3] == 'AUS']))
            # a conjunction as one query of several triple patterns
            QS = '(list #$and (list *rage* (quote ?P) (quote ?A)) (list *rlives* (quote ?P) (quote ?C)) (list #$greaterThan (quote ?A) 70))'
            out(t + '-patterns', n(QS), len([p for p in people if p[3] and p[2] > 70]))
            out(t + '-patterns-one-query', '(let ((*sk-statements* 0)) %s *sk-statements*)' % n(QS), 1)
            out(t + '-patterns-compare', n('(list #$and (list *rage* (quote ?P) (quote ?A)) (list #$lessThanOrEqualTo (quote ?A) 30))'), len([p for p in people if p[2] <= 30]))
            out(t + '-patterns-three', '(new-cyc-query (list #$and (list *rname* (quote ?P) %s) (list *rage* (quote ?P) (quote ?A)) (list *rsalary* (quote ?P) (quote ?S))) *qmt*)' % ls(special[41]), '(((?P #$ClycDbPersonFn "http://ex.org/person/41") (?A . %d) (?S . %s)))' % (people[40][2], repr(people[40][4]) if people[40][4] != int(people[40][4]) else int(people[40][4])))
            out(t + '-patterns-same-city', n('(list #$and (list *rlives* %s (quote ?C)) (list *rlives* (quote ?Q) (quote ?C)) (list *rage* (quote ?Q) (quote ?B)) (list #$greaterThan (quote ?B) 60))' % per(17)), len([q_ for q_ in people if people[16][3] and q_[3] == people[16][3] and q_[2] > 60]))
            out(t + '-patterns-none', n('(list #$and (list *rage* (quote ?P) (quote ?A)) (list #$greaterThan (quote ?A) 500))'), 0)
            shostile = ['(list *rage* (quote ?P) %d)' % (10 ** 30), '(list *rage* (quote ?P) "not a number")', '(list *rage* (quote ?P) -2.5d0)', '(list *rage* (quote ?P) 1d300)',
                        '(list *rname* (quote ?P) (make-string 5000 :initial-element #\\a))', '(list *rname* (quote ?P) (coerce (list #\\a (code-char 0) #\\b (code-char 10) (code-char 13) (code-char 9)) (quote string)))',
                        '(list *rname* (quote ?P) (coerce (list (code-char 233) (code-char 8364) (code-char 128512) #\\\' #\\" #\\\\ #\\} #\\{ #\\> #\\<) (quote string)))', '(list *rname* (quote ?P) 44)',
                        '(list *rlives* (quote ?P) (list *cfn* "http://ex.org/city/AUS> . ?s ?p ?o . <http://x"))', '(list *rlives* (quote ?P) (list *cfn* "_:b1"))', '(list *rlives* (quote ?P) (list *cfn* ""))',
                        '(list *rage* (list *pfn* "http://ex.org/person/1 }") (quote ?A))', '(list *rage* (list *pfn* 7) (quote ?A))', '(list *rage* (list *pfn* "urn:x:\\\\") (quote ?A))',
                        '(list #$and (list *rage* (quote ?P) (quote ?A)) (list #$greaterThan (quote ?A) %d))' % (10 ** 30), '(list #$and (list *rage* (quote ?P) (quote ?A)) (list #$lessThan (quote ?A) -1d300))']
            out(t + '-hostile', '(let ((*inference-debug?* t)) (list %s))' % ' '.join('(handler-case (length (new-cyc-query %s *qmt*)) (error () :error))' % h for h in shostile), '(%s)' % ' '.join('0' for h in shostile))
            out(t + '-hostile-then-well', n('(list *rage* (quote ?P) (quote ?A))'), len(people))
            out(t + '-queryable', n('(list #$sksiSourceQueryable *sks*)'), 1)
        L.append(sreg(':url "%s/sparql"' % url)); L.append('(sksi-activate-source *sks*)')
        squestions('sparql')
        # a file on a web server as a source: the same schema as the databases (*pks*), and the triples (*sks*)
        def wreg(k, extra): return '(sksi-register-source *%s* :driver %s)' % (k, extra)
        def wrefused(tag, k, extra): out(tag, '(handler-case (progn %s :accepted) (error () :refused))' % wreg(k, extra), ':REFUSED')
        L.append(wreg('pks', ':csv :url "%s/people.csv"' % url)); L.append('(sksi-activate-source *pks*)')
        out('web-csv-age-all', n('(list *age* (quote ?P) (quote ?A))'), len(people))
        out('web-csv-age-is', ids('(list *age* (quote ?P) %d)' % A30), idl(a30))
        out('web-csv-lives-aus', ids('(list *lives* (quote ?P) (list *cfn* "AUS"))'), idl([p[0] for p in people if p[3] == 'AUS']))
        for i in sorted(special):
            out('web-csv-name-%d' % i, ids('(list *name* (quote ?P) %s)' % ls(special[i])), str(i))
        out('web-csv-join', ids('(list #$and (list *age* (quote ?P) (quote ?A)) (list *lives* (quote ?P) (quote ?C)) (list #$greaterThan (quote ?A) 70))'), idl([p[0] for p in people if p[3] and p[2] > 70]))
        out('web-csv-described', '(and (search "the file http://127.0.0.1:%s/people.csv" (browser-sksi-sources-page)) t)' % port, 'T')
        out('web-csv-listed', '(let ((e (find *pks* (sksi-sources) :key (function first)))) (list (second e) (fourth e) (fifth e)))', '(:CSV ("id" "name" "age" "city" "salary") %d)' % len(people))
        out('web-csv-accessible', n('(list #$sksiSourceAccessible *pks*)'), 1)
        out('web-csv-kept', '(let ((before (sksi-source-file-date (sksi-find-source *pks*)))) %s (eql before (sksi-source-file-date (sksi-find-source *pks*))))' % n('(list *age* (quote ?P) (quote ?A))'), 'T')
        out('web-csv-fetched-again', '(let ((*sksi-web-refresh-seconds* -1)) %s)' % n('(list *age* (quote ?P) (quote ?A))'), len(people))
        out('web-csv-refresh', '(sksi-refresh-source *pks*)', len(people))
        out('web-csv-chunked', '(progn %s (sksi-activate-source *pks*) %s)' % (wreg('pks', ':csv :url "%s/chunked.csv"' % url), n('(list *age* (quote ?P) (quote ?A))')), len(people))
        out('web-csv-signed-in', '(progn %s (sksi-activate-source *pks*) %s)' % (wreg('pks', ':csv :url "%s/auth/people.csv?key=hidden" :user "clyc" :password "secret-sp"' % url), n('(list *age* (quote ?P) (quote ?A))')), len(people))
        out('web-csv-nothing-shown', '(let ((text (concatenate (quote string) (prin1-to-string (sksi-sources)) (browser-sksi-sources-page)))) (list (search "secret" text) (search "hidden" text)))', '(NIL NIL)')
        wrefused('web-csv-wrong-password', 'pks', ':csv :url "%s/auth/people.csv" :user "clyc" :password "wrong"' % url)
        wrefused('web-csv-no-password', 'pks', ':csv :url "%s/auth/people.csv"' % url)
        wrefused('web-csv-redirect-not-followed', 'pks', ':csv :url "%s/redirect.csv"' % url)
        wrefused('web-csv-not-there', 'pks', ':csv :url "%s/nothing.csv"' % url)
        wrefused('web-csv-bad-rows', 'pks', ':csv :url "%s/bad.csv"' % url)
        wrefused('web-csv-no-server', 'pks', ':csv :url "http://127.0.0.1:1/people.csv"')
        wrefused('web-csv-ftp', 'pks', ':csv :url "ftp://127.0.0.1/people.csv"')
        wrefused('web-csv-file-address', 'pks', ':csv :url "file:///etc/passwd"')
        wrefused('web-csv-file-and-url', 'pks', ':csv :url "%s/people.csv" :file "/etc/hostname"' % url)
        out('web-csv-still-the-last-good', n('(list *age* (quote ?P) (quote ?A))'), len(people))
        out('web-nt-age-all', '(progn %s (sksi-activate-source *sks*) %s)' % (wreg('sks', ':ntriples :url "%s/people.nt"' % url), n('(list *rage* (quote ?P) (quote ?A))')), len(people))
        out('web-nt-age-of-17', '(new-cyc-query (list *rage* %s (quote ?A)) *qmt*)' % per(17), '(((?A . %d)))' % people[16][2])
        https = (parts[2], parts[3]) if len(parts) > 3 else None
        if https:
            out('web-https-checked', '(progn %s (sksi-activate-source *pks*) %s)' % (wreg('pks', ':csv :url "https://localhost:%s/people.csv" :tls-ca-file "%s"' % (https[0], https[1])), n('(list *age* (quote ?P) (quote ?A))')), len(people))
            wrefused('web-https-unknown-authority', 'pks', ':csv :url "https://localhost:%s/people.csv"' % https[0])
            out('web-https-unchecked', '(progn %s (sksi-activate-source *pks*) %s)' % (wreg('pks', ':csv :url "https://127.0.0.1:%s/people.csv" :tls :no-verify' % https[0]), n('(list *age* (quote ?P) (quote ?A))')), len(people))
        L.append(sreg(':url "%s/sparql"' % url)); L.append('(sksi-activate-source *sks*)')
        out('sparql-described', '(and (search "the SPARQL endpoint http://127.0.0.1" (browser-sksi-sources-page)) t)', 'T')
        out('sparql-chunked', '(progn %s (sksi-activate-source *sks*) %s)' % (sreg(':url "%s/chunked"' % url), n('(list *rage* (quote ?P) (quote ?A))')), len(people))
        out('sparql-signed-in', '(progn %s (sksi-activate-source *sks*) %s)' % (sreg(':url "%s/auth" :user "clyc" :password "secret-sp"' % url), n('(list *rage* (quote ?P) (quote ?A))')), len(people))
        out('sparql-password-not-shown', '(list (search "secret" (prin1-to-string (sksi-sources))) (search "secret" (browser-sksi-sources-page)))', '(NIL NIL)')
        srefused('sparql-wrong-password', ':url "%s/auth" :user "clyc" :password "wrong"' % url)
        srefused('sparql-no-password', ':url "%s/auth"' % url)
        srefused('sparql-error', ':url "%s/error"' % url)
        srefused('sparql-redirect-not-followed', ':url "%s/redirect"' % url)
        srefused('sparql-nobody-listens', ':url "http://127.0.0.1:1/sparql"')
        srefused('sparql-not-http', ':url "ftp://127.0.0.1/sparql"')
        srefused('sparql-user-in-address', ':url "http://clyc:secret-sp@127.0.0.1:%s/auth"' % port)
        srefused('sparql-tls-on-http', ':url "%s/sparql" :tls t' % url)
        if len(parts) > 3:
            hs = 'https://localhost:%s/sparql' % parts[2]
            L.append(sreg(':url "%s" :tls-ca-file "%s"' % (hs, parts[3]))); L.append('(sksi-activate-source *sks*)')
            squestions('sparql-https')
            out('sparql-https-described', '(and (search "encrypted, the certificate checked" (browser-sksi-sources-page)) t)', 'T')
            srefused('sparql-https-unknown-authority', ':url "%s"' % hs)
            out('sparql-https-not-checked', '(progn %s (sksi-activate-source *sks*) %s)' % (sreg(':url "%s" :tls :no-verify' % hs), n('(list *rage* (quote ?P) (quote ?A))')), len(people))
            srefused('sparql-https-plain-server', ':url "https://127.0.0.1:%s/sparql" :tls :no-verify' % port)
        out('sparql-query-text', '(sksi-sparql-query (list (cons "p" "http://ex.org/age") (cons "otype" "literal") (cons "o" 44)))', 'SELECT ?s ?p ?o WHERE { VALUES ?p { <http://ex.org/age> } ?s ?p ?o . FILTER(?o = 44) } LIMIT 200001')
        out('sparql-query-text-string', '(sksi-sparql-query (list (cons "s" "http://ex.org/a") (cons "o" "a \\"b\\" \\\\ c")) "http://ex.org/g" 5)', 'SELECT ?s ?p ?o FROM <http://ex.org/g> WHERE { VALUES ?s { <http://ex.org/a> } ?s ?p ?o . FILTER(str(?o) = "a \\"b\\" \\\\ c") } LIMIT 5')
        out('sparql-query-text-none', '(list (sksi-sparql-query (list (cons "p" "no iri"))) (sksi-sparql-query (list (cons "s" "a:b> } DROP ALL #"))) (sksi-sparql-query (list (cons "otype" "other"))))', '(:NONE :NONE :NONE)')
        out('json', r'''(let ((r (sksi-json-parse "{\"a\": [1, -2.5, 1e3, true, false, null, \"x\\n\\u00e9\\ud83d\\ude00\"], \"b\": {}}"))) (list (equalp (subseq (cdr (first r)) 0 6) (vector 1 -2.5d0 1000 :true :false :null)) (string= (aref (cdr (first r)) 6) (format nil "x~a~a~a" (code-char 10) (code-char 233) (code-char 128512))) (car (second r)) (cdr (second r))))''', '(T T "b" NIL)')
        for name, text in (('open', '{\\"a\\": '), ('trailing', '[1] 2'), ('word', 'nul'), ('lisp', '#.(print 1)'), ('half', '\\"\\\\ud83d\\"'), ('deep', '[' * 100)):
            out('json-refuses-' + name, '(handler-case (sksi-json-parse "%s") (error () :refused))' % text, ':REFUSED')
    elif kind in ('mysql', 'mariadb'):
        base = ':mysql :host "127.0.0.1" :port %s :database "clyctest" :table "people" :user "clyc"' % port
        L.append(reg(base + ' :password "secret-my"')); L.append('(sksi-activate-source *pks*)')
        questions(kind, base + ' :password "secret-my"')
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
for k in ('kks', 'fks', 'cks'): L.append('(ignore-errors (sksi-unregister-source *%s*))' % k)
out('before-save', '(progn (sksi-before-save-world) (list (length *sksi-sources*) (loop for s in *sksi-sources* always (and (null (getf (sksi-source-spec s) :password)) (null (sksi-source-handle s)) (not (sksi-source-active? s))))))', '(%d T)' % ((1 if drivers else 0) + (1 if [k for k in drivers if k.startswith('sparql')] else 0)))
open(os.path.join(d, 'sksidb.lisp'), 'w', encoding='utf-8').write('\n'.join(L) + '\n')
open(os.path.join(d, 'sksidb.expected'), 'w', encoding='utf-8').write('\n'.join(exp) + '\n')
print(len(exp))
