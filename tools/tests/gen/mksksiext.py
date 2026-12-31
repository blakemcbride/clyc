# mksksiext.py DIR: write into DIR two CSV tables (people.csv, cities.csv), the
# forms that describe them to Clyc in the KB's SKSI vocabulary and attach
# them (sksiext.lisp), and the answers every question must have, reckoned
# here from the tables and not by Clyc (sksiext.expected). Used by
# sksiext-test.sh.
import sys, random, csv, os
d = sys.argv[1]
random.seed(20261231)
codes = ['AUS', 'DAL', 'HOU', 'SAT', 'ELP', 'NYC', 'CHI']
cities = [('AUS', 'Austin', 961855), ('DAL', 'Dallas', 1304379), ('HOU', 'Houston', 2304580),
          ('SAT', 'San Antonio', 1434625), ('ELP', 'El Paso', 678815), ('NYC', 'New York', 8336817),
          ('CHI', 'Chicago', 2665039), ('LAX', 'Los Angeles', 3898747)]
first = 'Ann Bob Cal Dee Eve Fay Gus Hal Ivy Jon Kim Lee Max Ned Ola Pam'.split()
people = []
for i in range(1, 181):
    name = '%s %s%d' % (random.choice(first), random.choice(['Smith', 'Jones', "O'Hara", 'Lee']), i)
    if i == 40: name = 'Doe, Jane "JD"'          # a comma and quotes in a field
    if i == 41: name = '00123'                   # digits kept as a string by the quotes
    age = random.randint(18, 80)
    city = random.choice(codes) if i % 15 else ''  # some have no city
    salary = random.choice([30000, 45000.5, 62000, 90000, 120000.25, 250000])
    people.append((i, name, age, city, salary))
with open(os.path.join(d, 'people.csv'), 'w', newline='') as f:
    w = csv.writer(f, quoting=csv.QUOTE_MINIMAL)
    w.writerow(['id', 'name', 'age', 'city', 'salary'])
    for p in people:
        f.write('%d,"%s",%d,%s,%s\r\n' % (p[0], p[1].replace('"', '""'), p[2], p[3], repr(p[4]) if isinstance(p[4], float) else p[4]))
with open(os.path.join(d, 'cities.csv'), 'w') as f:
    f.write('code,cityname,population\n')
    for c in cities: f.write('%s,%s,%d\n' % c)

terms = [('imt', 'ClycSkImportMt'), ('mt', 'ClycSkContentMt'), ('qmt', 'ClycSkQueryMt'), ('other', 'ClycSkOtherMt'),
         ('pks', 'ClycSkPeopleKS'), ('pps', 'ClycSkPeoplePS'), ('pls', 'ClycSkPeopleLS'),
         ('cks', 'ClycSkCitiesKS'), ('cps', 'ClycSkCitiesPS'), ('cls', 'ClycSkCitiesLS'),
         ('mks', 'ClycSkMemoryKS'), ('mps', 'ClycSkMemoryPS'), ('mls', 'ClycSkMemoryLS'),
         ('person', 'ClycSkPerson'), ('city', 'ClycSkCity'),
         ('pfn', 'ClycSkPersonFn'), ('cfn', 'ClycSkCityFn'), ('money', 'ClycSkMoneyFn'),
         ('age', 'clycSkAge'), ('name', 'clycSkName'), ('lives', 'clycSkLivesIn'), ('next', 'clycSkAgeNextYear'),
         ('salary', 'clycSkSalary'), ('cname', 'clycSkCityName'), ('pop', 'clycSkPopulation'),
         ('fav', 'clycSkFavourite'), ('tag', 'clycSkTag'), ('rfn', 'ClycSkRegionFn'), ('home', 'clycSkHome'),
         ('tks', 'ClycSkTriplesKS'), ('tps', 'ClycSkTriplesPS'), ('tls', 'ClycSkTriplesLS'),
         ('nks', 'ClycSkRdfKS'), ('nps', 'ClycSkRdfPS'), ('nls', 'ClycSkRdfLS'), ('nborn', 'clycSkRdfBornIn'),
         ('gks', 'ClycSkGradeKS'), ('gps', 'ClycSkGradePS'), ('gls', 'ClycSkGradeLS'), ('gmap', 'ClycSkGradeMapping'), ('smap', 'ClycSkLevelMapping'),
         ('mname', 'clycSkMappedName'), ('mpop', 'clycSkMappedPopulation'), ('mcol', 'ClycSkMappedPlace'), ('mname2', 'clycSkMappedName2'), ('mhome', 'clycSkMappedHome'),
         ('gof', 'clycSkRecordOf'), ('gobj', 'ClycSkGradeRecord'), ('grade', 'clycSkGrade'), ('level', 'clycSkLevel'), ('gcol', 'ClycSkGradeType'), ('ga', 'ClycSkGradeGood'), ('gb', 'ClycSkGradeFair'), ('gc', 'ClycSkGradePoor'), ('gd', 'ClycSkGradeUnused'),
         ('born', 'clycSkBornIn'), ('knows', 'clycSkKnows'), ('favborn', 'clycSkBornInFavourite')]
L = ['(in-package :clyc)',
     '(setf *print-pretty* nil *print-circle* nil *read-default-float-format* (quote double-float))',
     '(set-clyc-extensions (list :sksi))',
     ' '.join('(defvar *%s* nil)' % v for v, _ in terms)]
for v, n in terms: L.append('(setf *%s* (cyc-create-new-ephemeral "%s"))' % (v, n))
UV = '#$UniversalVocabularyMt'
def A(s, mt=UV): L.append('(unless (cyc-assert %s %s) (format t "~&SK assert-failed ~s~%%" (quote %s)))' % (s, mt, s))
def lv(ls, col, n): return '(list #$TheLogicalFieldValueFn *%s* %s %d)' % (ls, col, n)
def pv(ps, name): return '(list #$ThePhysicalFieldValueFn *%s* "%s")' % (ps, name)
for m in ('imt', 'mt', 'qmt', 'other'):
    A('(list #$isa *%s* #$Microtheory)' % m); A('(list #$genlMt *%s* #$BaseKB)' % m)
A('(list #$genlMt *qmt* *mt*)')
A('(list #$isa *mt* #$SKSIContentMicrotheory)')
for c in ('person', 'city'):
    A('(list #$isa *%s* #$Collection)' % c); A('(list #$genls *%s* #$Individual)' % c)
for fn, col in (('pfn', 'person'), ('cfn', 'city'), ('money', None)):
    A('(list #$isa *%s* #$UnaryFunction)' % fn); A('(list #$isa *%s* #$UnreifiableFunction)' % fn)
    A('(list #$arity *%s* 1)' % fn); A('(list #$arg1Isa *%s* #$Thing)' % fn)
    A('(list #$resultIsa *%s* %s)' % (fn, '*%s*' % col if col else '#$Individual'))
A('(list #$isa *rfn* #$UnaryFunction)'); A('(list #$isa *rfn* #$ReifiableFunction)'); A('(list #$arity *rfn* 1)')
A('(list #$arg1Isa *rfn* #$Thing)'); A('(list #$resultIsa *rfn* *city*)')
for p in ('mname', 'mpop', 'mname2', 'mhome', 'gof', 'grade', 'level', 'age', 'name', 'lives', 'next', 'salary', 'cname', 'pop', 'tag', 'home', 'born', 'knows', 'favborn', 'nborn'):
    A('(list #$isa *%s* #$BinaryPredicate)' % p); A('(list #$arity *%s* 2)' % p)
A('(list #$isa *fav* #$UnaryPredicate)'); A('(list #$arity *fav* 1)')
for ks, ps, ls in (('gks', 'gps', 'gls'), ('pks', 'pps', 'pls'), ('cks', 'cps', 'cls'), ('mks', 'mps', 'mls'), ('tks', 'tps', 'tls'), ('nks', 'nps', 'nls')):
    A('(list #$isa *%s* #$StructuredKnowledgeSource)' % ks)
    A('(list #$isa *%s* #$PhysicalSchema)' % ps); A('(list #$isa *%s* #$LogicalSchema)' % ls)
    A('(list #$physicalSchemaSourceMap *%s* *%s*)' % (ps, ks))
    A('(list #$logicalSchemaSourceMap *%s* *%s*)' % (ls, ks))
    A('(list #$logicalPhysicalSchemaMap *%s* *%s*)' % (ls, ps))
    A('(list #$contentMt *%s* *mt*)' % ks)
def dec(ls, ps, col, n, expr): A('(list #$fieldDecoding *%s* %s *%s* %s)' % (ls, lv(ls, col, n), ps, expr))
def mean(ls, sent): A('(list #$meaningSentenceOfSchema *%s* %s)' % (ls, sent))
P = lv('pls', '*person*', 1)
dec('pls', 'pps', '*person*', 1, '(list *pfn* %s)' % pv('pps', 'id'))
dec('pls', 'pps', '#$Integer', 1, pv('pps', 'age'))
dec('pls', 'pps', '#$CharacterString', 1, pv('pps', 'name'))
dec('pls', 'pps', '*city*', 1, '(list *cfn* %s)' % pv('pps', 'city'))
dec('pls', 'pps', '#$Integer', 2, '(list #$PlusFn %s 1)' % pv('pps', 'age'))
dec('pls', 'pps', '#$Individual', 1, '(list *money* %s)' % pv('pps', 'salary'))
mean('pls', '(list *age* %s %s)' % (P, lv('pls', '#$Integer', 1)))
mean('pls', '(list *name* %s %s)' % (P, lv('pls', '#$CharacterString', 1)))
mean('pls', '(list *lives* %s %s)' % (P, lv('pls', '*city*', 1)))
mean('pls', '(list *next* %s %s)' % (P, lv('pls', '#$Integer', 2)))
mean('pls', '(list *salary* %s %s)' % (P, lv('pls', '#$Individual', 1)))
mean('pls', '(list #$isa %s *person*)' % P)
dec('pls', 'pps', '*city*', 2, '(list *rfn* %s)' % pv('pps', 'city'))
mean('pls', '(list *home* %s %s)' % (P, lv('pls', '*city*', 2)))
C = lv('cls', '*city*', 1)
dec('cls', 'cps', '*city*', 1, '(list *cfn* %s)' % pv('cps', 'code'))
dec('cls', 'cps', '#$CharacterString', 1, pv('cps', 'cityname'))
dec('cls', 'cps', '#$Integer', 1, pv('cps', 'population'))
mean('cls', '(list *cname* %s %s)' % (C, lv('cls', '#$CharacterString', 1)))
mean('cls', '(list *pop* %s %s)' % (C, lv('cls', '#$Integer', 1)))
dec('mls', 'mps', '#$Integer', 1, pv('mps', 'k'))
dec('mls', 'mps', '#$CharacterString', 1, pv('mps', 'v'))
mean('mls', '(list *tag* %s %s)' % (lv('mls', '#$Integer', 1), lv('mls', '#$CharacterString', 1)))
A('(list *fav* (list *cfn* "AUS"))', '*mt*'); A('(list *fav* (list *cfn* "NYC"))', '*mt*')
# a table of triples: what a row means depends on its middle column
triples = []
for i in range(400):
    k = random.choice(['born', 'knows', 'likes'])
    triples.append((random.randint(1, 60), k, random.choice(codes) if k == 'born' else random.randint(1, 60)))
with open(os.path.join(d, 'triples.csv'), 'w') as f:
    f.write('s,p,o\n')
    for t in triples: f.write('%d,%s,%s\n' % t)
TP, TP2, TC, TS = lv('tls', '*person*', 1), lv('tls', '*person*', 2), lv('tls', '*city*', 1), lv('tls', '#$CharacterString', 1)
dec('tls', 'tps', '*person*', 1, '(list *pfn* %s)' % pv('tps', 's'))
dec('tls', 'tps', '*person*', 2, '(list *pfn* %s)' % pv('tps', 'o'))
dec('tls', 'tps', '*city*', 1, '(list *cfn* %s)' % pv('tps', 'o'))
dec('tls', 'tps', '#$CharacterString', 1, pv('tps', 'p'))
def cmean(cond, sent): A('(list #$conditionalMeaningSentenceOfSchema (list #$TheSet *tls*) %s *tls* %s)' % (cond, sent))
cmean('(list #$equals %s "born")' % TS, '(list *born* %s %s)' % (TP, TC))
cmean('(list #$equals "knows" %s)' % TS, '(list *knows* %s %s)' % (TP, TP2))
cmean('(list #$and (list #$equals %s "born") (list *fav* %s))' % (TS, TC), '(list *favborn* %s %s)' % (TP, TC))
# the same triples as RDF (N-Triples), with lines that are hard to read
with open(os.path.join(d, 'triples.nt'), 'w', encoding='utf-8') as f:
    f.write('# a comment\n\n')
    for i, t in enumerate(triples):
        obj = ('"%s"' % t[2]) if t[1] == 'born' else ('<http://ex.org/person/%d>' % t[2])
        if i % 7 == 0 and t[1] == 'born': obj += '@en'
        f.write('<http://ex.org/person/%d> <http://ex.org/%s> %s .%s\n' % (t[0], t[1], obj, '\r' if i % 5 == 0 else ''))
    f.write('_:b1 <http://ex.org/age> "42"^^<http://www.w3.org/2001/XMLSchema#integer> . # trailing comment\n')
    f.write('<http://ex.org/x> <http://ex.org/note> "a \\"quoted\\" tab\\there \\u00e9 \\\\" .\n')
    f.write('<http://ex.org/x> <http://ex.org/sameAs> _:b2.\n')
NP, NC, NS, NK = lv('nls', '*person*', 1), lv('nls', '*city*', 1), lv('nls', '#$CharacterString', 1), lv('nls', '#$CharacterString', 2)
dec('nls', 'nps', '*person*', 1, '(list *pfn* %s)' % pv('nps', 's'))
dec('nls', 'nps', '*city*', 1, '(list *cfn* %s)' % pv('nps', 'o'))
dec('nls', 'nps', '#$CharacterString', 1, pv('nps', 'p'))
dec('nls', 'nps', '#$CharacterString', 2, pv('nps', 'otype'))
A('(list #$conditionalMeaningSentenceOfSchema (list #$TheSet *nls*) (list #$and (list #$equals %s "http://ex.org/born") (list #$equals %s "literal")) *nls* (list *nborn* %s %s))' % (NS, NK, NP, NC))
L.append('(sksi-register-source *nks* :driver :ntriples :file "%s")' % os.path.join(d, 'triples.nt'))
L.append('(sksi-register-source *tks* :driver :csv :file "%s")' % os.path.join(d, 'triples.csv'))
L.append('(sksi-register-source *pks* :driver :csv :file "%s")' % os.path.join(d, 'people.csv'))
L.append('(sksi-register-source *cks* :driver :csv :file "%s")' % os.path.join(d, 'cities.csv'))
L.append('(sksi-register-source *mks* :driver :memory :columns (list "k" "v") :rows (list (list 1 "one") (list 2 "two")))')
# a table with coded columns: a letter that denotes a term, a number that denotes a word
grades = [(i, random.choice('ABCX'), random.choice([1, 2, 3])) for i in range(1, 41)]
A('(list #$isa *gcol* #$Collection)')
for g in ('ga', 'gb', 'gc', 'gd'): A('(list #$isa *%s* *gcol*)' % g)
for m in ('gmap', 'smap'): A('(list #$isa *%s* #$ReifiedMapping)' % m)
for code, g in (('A', 'ga'), ('B', 'gb'), ('C', 'gc')): A('(list #$codeMapping *gmap* "%s" *%s*)' % (code, g))
for code, w in ((1, 'low'), (2, 'middle'), (3, 'high')): A('(list #$codeMapping *smap* %d "%s")' % (code, w))
A('(list #$usesMapping (list #$PhysicalFieldFn *gps* "grade") *gmap*)'); A('(list #$usesMapping (list #$PhysicalFieldFn *gps* "level") *smap*)')
GP = lv('gls', '*person*', 1)
dec('gls', 'gps', '*person*', 1, '(list *pfn* %s)' % pv('gps', 'id'))
dec('gls', 'gps', '*gcol*', 1, pv('gps', 'grade'))
dec('gls', 'gps', '#$CharacterString', 1, pv('gps', 'level'))
mean('gls', '(list *grade* %s %s)' % (GP, lv('gls', '*gcol*', 1)))
# the schema defines objects: the rows themselves, as (#$SourceSchemaObjectFn KS LS id)
A('(list #$isa *gls* #$ObjectDefiningSchema)'); A('(list #$isa *gobj* #$Collection)'); A('(list #$schemaIsa *gls* *gobj*)')
dec('gls', 'gps', '#$Thing', 1, '(list #$SourceSchemaObjectFn *gks* *gls* %s)' % pv('gps', 'id'))
mean('gls', '(list *gof* %s %s)' % (lv('gls', '#$Thing', 1), GP))
mean('gls', '(list *level* %s %s)' % (GP, lv('gls', '#$CharacterString', 1)))
L.append('(sksi-register-source *gks* :driver :memory :columns (list "id" "grade" "level") :rows (list %s))' % ' '.join('(list %d "%s" %d)' % g for g in grades))
L.append('(sksi-activate-source *gks*)')
exp = []
def out(tag, form, value):
    L.append('(format t "~&SK %s ~a~%%" (handler-case (let ((v %s)) (if (stringp v) v (prin1-to-string v))) (error (e) (list :error (remove #\\Newline (princ-to-string e))))))' % (tag, form))
    exp.append('SK %s %s' % (tag, value))
def n(q, mt='*qmt*', props=''): return '(length (new-cyc-query %s %s%s))' % (q, mt, (' (quote %s)' % props) if props else '')
def ids(q, var='?P', mt='*qmt*'):
    return ('(format nil "~{~a~^,~}" (sort (mapcar (lambda (b) (second (cdr (assoc (quote %s) b)))) (new-cyc-query %s %s)) (function <)))' % (var, q, mt))
def idl(xs): return ','.join(str(x) for x in sorted(xs)) if xs else ''
ALL = '(:productivity-limit :positive-infinity)'
out('before-activation', n('(list *age* (quote ?P) (quote ?A))'), 0)
for k in ('pks', 'cks', 'mks', 'tks', 'nks'): L.append('(sksi-activate-source *%s*)' % k)
out('sources', '(length (sksi-sources))', 6)
out('rows', '(sort (mapcar (function fifth) (sksi-sources)) (function <))', '(2 %d %d %d %d %d)' % (len(cities), len(grades), len(people), len(triples), len(triples) + 3))
out('age-all', n('(list *age* (quote ?P) (quote ?A))'), len(people))
out('age-of-17', '(new-cyc-query (list *age* (list *pfn* 17) (quote ?A)) *qmt*)', '(((?A . %d)))' % people[16][2])
a30 = [p[0] for p in people if p[2] == people[4][2]]
out('age-is', ids('(list *age* (quote ?P) %d)' % people[4][2]), idl(a30))
out('age-true', n('(list *age* (list *pfn* 17) %d)' % people[16][2]), 1)
out('age-false', n('(list *age* (list *pfn* 17) %d)' % (people[16][2] + 1)), 0)
out('age-nobody', n('(list *age* (list *pfn* 9999) (quote ?A))'), 0)
out('name-comma', ids('(list *name* (quote ?P) "Doe, Jane \\"JD\\"")'), '40')
out('name-digits', ids('(list *name* (quote ?P) "00123")'), '41')
out('name-of-3', '(new-cyc-query (list *name* (list *pfn* 3) (quote ?N)) *qmt*)', '(((?N . "%s")))' % people[2][1])
out('lives-all', n('(list *lives* (quote ?P) (quote ?C))'), len([p for p in people if p[3]]))
out('lives-aus', ids('(list *lives* (quote ?P) (list *cfn* "AUS"))'), idl([p[0] for p in people if p[3] == 'AUS']))
out('lives-of-15', n('(list *lives* (list *pfn* 15) (quote ?C))'), 0)
out('join-city-name', ids('(list #$and (list *lives* (quote ?P) (quote ?C)) (list *cname* (quote ?C) "Dallas"))'), idl([p[0] for p in people if p[3] == 'DAL']))
out('join-three', n('(list #$and (list *fav* (quote ?C)) (list *lives* (quote ?P) (quote ?C)) (list *age* (quote ?P) (quote ?A)))'), len([p for p in people if p[3] in ('AUS', 'NYC')]))
out('older-than-60', ids('(list #$and (list *age* (quote ?P) (quote ?A)) (list #$greaterThan (quote ?A) 60))'), idl([p[0] for p in people if p[2] > 60]))
out('next-year', ids('(list *next* (quote ?P) %d)' % (people[4][2] + 1)), idl(a30))
out('next-of-17', '(new-cyc-query (list *next* (list *pfn* 17) (quote ?A)) *qmt*)', '(((?A . %d)))' % (people[16][2] + 1))
# code mappings
out('code-all', n('(list *grade* (quote ?P) (quote ?G))'), len([g for g in grades if g[1] != 'X']))
out('code-good', ids('(list *grade* (quote ?P) *ga*)'), idl([g[0] for g in grades if g[1] == 'A']))
out('code-of-5', '(equal (new-cyc-query (list *grade* (list *pfn* 5) (quote ?G)) *qmt*) %s)' % ('(list (list (cons (quote ?G) *%s*)))' % {'A': 'ga', 'B': 'gb', 'C': 'gc'}[grades[4][1]] if grades[4][1] != 'X' else 'nil'), 'T')
out('code-no-such-code', n('(list *grade* (quote ?P) *gd*)'), 0)
out('code-not-the-letter', n('(list *grade* (quote ?P) "A")'), 0)
out('code-number-to-word', ids('(list *level* (quote ?P) "high")'), idl([g[0] for g in grades if g[2] == 3]))
out('code-not-the-number', n('(list *level* (quote ?P) 3)'), 0)
out('code-join', ids('(list #$and (list *grade* (quote ?P) *ga*) (list *level* (quote ?P) "low"))'), idl([g[0] for g in grades if g[1] == 'A' and g[2] == 1]))
out('code-constraint', '(let ((m (find *grade* (sksi-source-description *gks*) :key (lambda (m) (first (first m)))))) (list (sksi-column-constraints (list *grade* (quote ?P) *gb*) (first m) (second m)) (sksi-column-constraints (list *grade* (quote ?P) *gd*) (first m) (second m))))', '((("grade" . "B")) :FAIL)')
# objects of an object-defining schema
def rec(i): return '(list #$SourceSchemaObjectFn *gks* *gls* %d)' % i
out('object-of-5', '(equal (new-cyc-query (list *gof* (quote ?O) (list *pfn* 5)) *qmt*) (list (list (cons (quote ?O) %s))))' % rec(5), 'T')
out('object-7-is-of', ids('(list *gof* %s (quote ?P))' % rec(7)), '7')
out('object-read-backwards', '(let ((m (find *gof* (sksi-source-description *gks*) :key (lambda (m) (first (first m)))))) (sksi-column-constraints (list *gof* %s (quote ?P)) (first m) (second m)))' % rec(7), '(("id" . 7))')
out('object-isa-all', n('(list #$isa (quote ?O) *gobj*)'), len(grades))
out('object-isa-one', '(list %s %s)' % (n('(list #$isa %s *gobj*)' % rec(7)), n('(list #$isa %s *gobj*)' % rec(999))), '(1 0)')
out('object-join', ids('(list #$and (list #$isa (quote ?O) *gobj*) (list *gof* (quote ?O) (quote ?P)) (list *grade* (quote ?P) *ga*))'), idl([g[0] for g in grades if g[1] == 'A']))
# a schema said to be complete as a whole
out('object-schema-not-yet', n('(list #$not (list *level* (list *pfn* 5) "%s"))' % {1: 'high', 2: 'high', 3: 'low'}[grades[4][2]]), 0)
A('(list #$completeObjectSchema *gls*)')
out('object-schema-complete', '(list %s %s)' % (n('(list #$not (list *level* (list *pfn* 5) "%s"))' % {1: 'high', 2: 'high', 3: 'low'}[grades[4][2]]), n('(list #$not (list *level* (list *pfn* 5) "%s"))' % {1: 'low', 2: 'middle', 3: 'high'}[grades[4][2]])), '(1 0)')
# a field encoding: the column from the logical value, so that an argument
# whose decoding is evaluated still narrows what is fetched
out('encoding-none-yet', '(let ((m (find *next* (sksi-source-description *pks*) :key (lambda (m) (first (first m)))))) (sksi-column-constraints (list *next* (quote ?P) %d) (first m) (second m)))' % (people[4][2] + 1), 'NIL')
A('(list #$fieldEncoding *pps* %s *pls* (list #$DifferenceFn %s 1))' % (pv('pps', 'age'), lv('pls', '#$Integer', 2)))
out('encoding-narrows', '(let ((m (find *next* (sksi-source-description *pks*) :key (lambda (m) (first (first m)))))) (sksi-column-constraints (list *next* (quote ?P) %d) (first m) (second m)))' % (people[4][2] + 1), '(("age" . %d))' % people[4][2])
out('encoding-same-answers', ids('(list *next* (quote ?P) %d)' % (people[4][2] + 1)), idl(a30))
out('encoding-open-question', n('(list *next* (quote ?P) (quote ?A))'), len(people))
out('encoding-other-predicate', ids('(list *age* (quote ?P) %d)' % people[4][2]), idl(a30))
out('encoding-nothing', n('(list *next* (quote ?P) 500)'), 0)
out('salary-90000', ids('(list *salary* (quote ?P) (list *money* 90000))'), idl([p[0] for p in people if p[4] == 90000]))
out('salary-decimal', ids('(list *salary* (quote ?P) (list *money* 45000.5d0))'), idl([p[0] for p in people if p[4] == 45000.5]))
out('rich', ids('(list #$and (list *salary* (quote ?P) (list *money* (quote ?S))) (list #$greaterThan (quote ?S) 100000))'), idl([p[0] for p in people if p[4] > 100000]))
out('isa-person', n('(list #$isa (quote ?P) *person*)'), len(people))
out('isa-ids', ids('(list #$and (list #$isa (quote ?P) *person*) (list *age* (quote ?P) %d))' % people[4][2]), idl(a30))
big = [c for c in cities if c[2] > 2000000]
out('big-cities', n('(list #$and (list *pop* (quote ?C) (quote ?N)) (list #$greaterThan (quote ?N) 2000000))'), len(big))
out('in-big-cities', n('(list #$and (list *pop* (quote ?C) (quote ?N)) (list #$greaterThan (quote ?N) 2000000) (list *lives* (quote ?P) (quote ?C)))'), len([p for p in people if p[3] in [c[0] for c in big]]))
out('city-no-people', n('(list *lives* (quote ?P) (list *cfn* "LAX"))'), 0)
out('pop-of-lax', '(new-cyc-query (list *pop* (list *cfn* "LAX") (quote ?N)) *qmt*)', '(((?N . 3898747)))')
A('(list *cname* (list *cfn* "KBO") "Only In The KB")', '*mt*')
out('kb-and-source', n('(list *cname* (quote ?C) (quote ?N))'), len(cities) + 1)
out('source-only', n('(list #$sksiSentence (list *cname* (quote ?C) (quote ?N)))'), len(cities))
out('source-only-kb-fact', n('(list #$sksiSentence (list *cname* (list *cfn* "KBO") (quote ?N)))'), 0)
out('source-only-one', '(new-cyc-query (list #$sksiSentence (list *cname* (list *cfn* "ELP") (quote ?N))) *qmt*)', '(((?N . "El Paso")))')
# a function term the KB has stored (a NART) and the same term made from a row
A('(list *fav* (list *rfn* "DAL"))', '*mt*')
dal = [p[0] for p in people if p[3] == 'DAL']
out('nart-is-stored', '(and (nart-p (find-nart (list *rfn* "DAL"))) t)', 'T')
out('nart-join', ids('(list #$and (list *fav* (quote ?C)) (list *home* (quote ?P) (quote ?C)))'), idl(dal))
out('nart-bound', ids('(list *home* (quote ?P) (list *rfn* "DAL"))'), idl(dal))
out('nart-answer', '(new-cyc-query (list *home* (list *pfn* %d) (quote ?C)) *qmt*)' % dal[0], '(((?C #$ClycSkRegionFn "DAL")))')
born = set((t[0], t[2]) for t in triples if t[1] == 'born'); knows = set((t[0], t[2]) for t in triples if t[1] == 'knows')
out('cond-born', n('(list *born* (quote ?P) (quote ?C))'), len(born))
out('cond-born-of-7', n('(list *born* (list *pfn* 7) (quote ?C))'), len([b for b in born if b[0] == 7]))
out('cond-born-in-aus', ids('(list *born* (quote ?P) (list *cfn* "AUS"))'), idl(set(b[0] for b in born if b[1] == 'AUS')))
out('cond-knows', n('(list *knows* (quote ?P) (quote ?Q))'), len(knows))
out('cond-knows-5', ids('(list *knows* (quote ?P) (list *pfn* 5))'), idl(set(k[0] for k in knows if k[1] == 5)))
out('cond-not-the-other-kind', n('(list *knows* (quote ?P) (list *pfn* "AUS"))'), 0)
out('cond-asked-of-the-kb', n('(list *favborn* (quote ?P) (quote ?C))'), len([b for b in born if b[1] in ('AUS', 'NYC')]))
out('cond-join', ids('(list #$and (list *born* (quote ?P) (quote ?C)) (list *cname* (quote ?C) "Austin"))'), idl(set(b[0] for b in born if b[1] == 'AUS')))
out('cond-two-tables', ids('(list #$and (list *born* (quote ?P) (quote ?C)) (list *lives* (quote ?P) (quote ?C)))'), idl(set(b[0] for b in born if b[0] <= len(people) and people[b[0] - 1][3] == b[1])))
out('cond-fixes-the-column', '(sksi-condition-constraints (third (find *born* (sksi-source-description *tks*) :key (function caar))) (second (first (sksi-source-description *tks*))))', '(("p" . "born"))')
out('rdf-born', n('(list *nborn* (quote ?P) (quote ?C))'), len(born))
out('rdf-born-of-7', n('(list *nborn* (list *pfn* "http://ex.org/person/7") (quote ?C))'), len([b for b in born if b[0] == 7]))
out('rdf-join', n('(list #$and (list *nborn* (quote ?P) (quote ?C)) (list *cname* (quote ?C) "Austin"))'), len([b for b in born if b[1] == 'AUS']))
out('rdf-typed-number', '(sksi-parse-ntriples-line "_:b1 <http://ex.org/age> \\"42\\"^^<http://www.w3.org/2001/XMLSchema#integer> . # c")', '("_:b1" "http://ex.org/age" 42 "literal")')
out('rdf-typed-not-a-number', '(sksi-parse-ntriples-line "<a:b> <a:c> \\"42\\"^^<http://ex.org/code> .")', '("a:b" "a:c" "42" "literal")')
out('rdf-escapes', '(equal (sksi-parse-ntriples-line "<a:b> <a:c> \\"a \\\\\\"q\\\\\\" \\\\t \\\\u00e9 \\\\\\\\\\" .") (list "a:b" "a:c" (format nil "a \\"q\\" ~a ~a \\\\" (code-char 9) (code-char 233)) "literal"))', 'T')
out('rdf-bnode-object', '(sksi-parse-ntriples-line "<a:b> <a:c> _:b2.")', '("a:b" "a:c" "_:b2" "bnode")')
out('rdf-comment', '(list (sksi-parse-ntriples-line "  # only a comment") (sksi-parse-ntriples-line ""))', '(NIL NIL)')
for name, line in (('no-dot', '<a:b> <a:c> <a:d>'), ('literal-subject', '\\"x\\" <a:c> <a:d> .'), ('bnode-predicate', '<a:b> _:p <a:d> .'), ('open-string', '<a:b> <a:c> \\"x .'), ('bad-escape', '<a:b> <a:c> \\"\\\\q\\" .'), ('space-in-iri', '<a b> <a:c> <a:d> .'), ('extra', '<a:b> <a:c> <a:d> . <a:e>'), ('two-terms', '<a:b> <a:c> .'), ('lisp', '#.(print 1)')):
    out('rdf-refuses-' + name, '(handler-case (sksi-parse-ntriples-line "%s") (error () :refused))' % line, 'NIL' if name == 'lisp' else ':REFUSED')
# asking one source, the KB alone, and what a source does not say
out('src-one-source', n('(list #$sourceSentence *cks* (list *cname* (quote ?C) (quote ?N)))'), len(cities))
out('src-another-source', n('(list #$sourceSentence *pks* (list *cname* (quote ?C) (quote ?N)))'), 0)
out('src-the-kb', '(new-cyc-query (list #$sourceSentence #$TheCurrentCycKB (list *cname* (quote ?C) (quote ?N))) *qmt*)', '(((?C #$ClycSkCityFn "KBO") (?N . "Only In The KB")))')
out('kb-sentence-leaves-sources-out', n('(list #$kbSentence (list *cname* (quote ?C) (quote ?N)))'), 1)
out('src-join', ids('(list #$and (list #$sourceSentence *pks* (list *lives* (quote ?P) (quote ?C))) (list #$sourceSentence *cks* (list *cname* (quote ?C) "Dallas")))'), idl([p[0] for p in people if p[3] == 'DAL']))
out('unknown-not-in-the-table', n('(list #$sksiUnknownSentence (list #$thereExists (quote ?N) (list *cname* (list *cfn* "KBO") (quote ?N))))'), 1)
out('unknown-in-the-table', n('(list #$sksiUnknownSentence (list #$thereExists (quote ?N) (list *cname* (list *cfn* "ELP") (quote ?N))))'), 0)
out('unknown-wrong-value', n('(list #$sksiUnknownSentence (list *cname* (list *cfn* "ELP") "Dallas"))'), 1)
out('unknown-no-source-says-such', n('(list #$sksiUnknownSentence (list *fav* (list *cfn* "ELP")))'), 0)
out('unknown-join', ids('(list #$and (list *age* (quote ?P) (quote ?A)) (list #$sksiUnknownSentence (list #$thereExists (quote ?C) (list *lives* (quote ?P) (quote ?C)))))'), idl([p[0] for p in people if not p[3]]))
out('src-unknown', '(list %s %s)' % (n('(list #$sourceUnknownSentence *cks* (list #$thereExists (quote ?N) (list *cname* (list *cfn* "KBO") (quote ?N))))'), n('(list #$sourceUnknownSentence *pks* (list #$thereExists (quote ?N) (list *cname* (list *cfn* "ELP") (quote ?N))))')), '(1 0)')
# a source that knows the whole of a predicate
out('not-without-completeness', n('(list #$not (list *pop* (list *cfn* "ELP") 5))'), 0)
A('(list #$schemaCompleteExtentKnown *cls* *pop*)')
out('not-with-completeness', n('(list #$not (list *pop* (list *cfn* "ELP") 5))'), 1)
out('not-what-the-source-says', n('(list #$not (list *pop* (list *cfn* "ELP") 678815))'), 0)
out('not-the-other-predicate', n('(list #$not (list *cname* (list *cfn* "ELP") "Dallas"))'), 0)
A('(list #$contentSentenceOfSchema *cls* (list #$completeExtentEnumerable *cname*))')
out('not-by-content-sentence', '(list %s %s %s)' % (n('(list #$not (list *cname* (list *cfn* "ELP") "Dallas"))'), n('(list #$not (list *cname* (list *cfn* "ELP") "El Paso"))'), n('(list #$not (list *cname* (list *cfn* "KBO") "Only In The KB"))')), '(1 0 0)')
out('not-join', n('(list #$and (list *cname* (quote ?C) (quote ?N)) (list #$not (list *pop* (quote ?C) 678815)))'), len(cities) - 1 + 1)
out('memory', n('(list *tag* (quote ?K) (quote ?V))'), 2)
out('memory-one', '(new-cyc-query (list *tag* 2 (quote ?V)) *qmt*)', '(((?V . "two")))')
L.append('(sksi-register-source *mks* :driver :memory :columns (list "k" "v") :rows (list (list 1 "one") (list 2 "two") (list 3 "three")))')
out('memory-not-active-again', n('(list *tag* (quote ?K) (quote ?V))'), 0)
L.append('(sksi-activate-source *mks*)')
out('memory-three', n('(list *tag* (quote ?K) (quote ?V))'), 3)
# a predicate the KB calls SKSI-only: the KB's own facts of it are not read
L.append('(cyc-assert (list *tag* 99 "in the kb") *mt*)')
out('only-not-yet', n('(list *tag* (quote ?K) (quote ?V))'), 4)
L.append('(defvar *sk-fav-before* %s)' % n('(list *fav* (quote ?C))'))
L.append('(cyc-assert (list #$isa *tag* #$SKSIOnlyPredicate) #$UniversalVocabularyMt)')
out('only', '(list %s %s %s)' % (n('(list *tag* (quote ?K) (quote ?V))'), n('(list *tag* 99 (quote ?V))'), n('(list *tag* 2 (quote ?V))')), '(3 0 1)')
out('only-other-predicates', '(list (plusp *sk-fav-before*) (= *sk-fav-before* %s))' % n('(list *fav* (quote ?C))'), '(T T)')
out('only-group-off', '(progn (set-clyc-extensions nil) (prog1 %s (set-clyc-extensions (list :sksi))))' % n('(list *tag* (quote ?K) (quote ?V))'), 1)
L.append('(cyc-unassert (list #$isa *tag* #$SKSIOnlyPredicate) #$UniversalVocabularyMt)')
L.append('(cyc-unassert (list *tag* 99 "in the kb") *mt*)')
out('only-undone', n('(list *tag* (quote ?K) (quote ?V))'), 3)
out('content-mt-itself', n('(list *age* (quote ?P) (quote ?A))', '*mt*'), len(people))
out('unseen-from-another-mt', n('(list *age* (quote ?P) (quote ?A))', '*other*'), 0)
out('unseen-from-basekb', n('(list *age* (quote ?P) (quote ?A))', '#$BaseKB'), 0)
out('every-mt', n('(list *age* (quote ?P) (quote ?A))', '#$EverythingPSC'), len(people))
L.append('(sksi-deactivate-source *pks*)')
out('deactivated', n('(list *age* (quote ?P) (quote ?A))'), 0)
out('cities-still', n('(list *cname* (quote ?C) (quote ?N))'), len(cities) + 1)
L.append('(sksi-activate-source *pks*)')
out('reactivated', n('(list *age* (quote ?P) (quote ?A))'), len(people))
out('browser-page', '(let ((page (browser-sksi-sources-page))) (list (and (search "ClycSkPeopleKS" page) t) (and (search "<td>180</td>" page) t) (and (search "people.csv" page) t) (and (search "a table in memory" page) t) (and (search "clycSkCityName" page) (search "El Paso" page) t)))', '(T T T T T)')
out('one-of-many', '(let ((start (get-internal-real-time))) (sksi-register-source *mks* :driver :memory :columns (list "k" "v") :rows (loop for i from 1 to 100000 collect (list i (format nil "v~d" i)))) (sksi-activate-source *mks*) (list (loop for i from 1 to 2000 count (equal (new-cyc-query (list *tag* (* i 37) (quote ?V)) *qmt*) (list (list (cons (quote ?V) (format nil "v~d" (* i 37))))))) (< (- (get-internal-real-time) start) (* 120 internal-time-units-per-second))))', '(2000 T)')
# a source asked through a function, which records what it was asked for
L.append('(defvar *sk-rows* (nth-value 1 (sksi-read-csv "%s")))' % os.path.join(d, 'people.csv'))
L.append('(defvar *sk-asked* nil)')
L.append('(defun sk-fetch (constraints) (push constraints *sk-asked*) (remove-if-not (lambda (row) (every (lambda (c) (equal (nth (position (car c) (list "id" "name" "age" "city" "salary") :test (function string=)) row) (cdr c))) constraints)) *sk-rows*))')
L.append('(sksi-register-source *pks* :driver :function :columns (list "id" "name" "age" "city" "salary") :fetch (quote sk-fetch))')
L.append('(sksi-activate-source *pks*)')
out('fn-age-of-17', '(new-cyc-query (list *age* (list *pfn* 17) (quote ?A)) *qmt*)', '(((?A . %d)))' % people[16][2])
out('fn-asked-for-one-row', '(and (member (list (cons "id" 17)) *sk-asked* :test (function equal)) (notany (function null) *sk-asked*))', 'T')
L.append('(setf *sk-asked* nil)')
out('fn-asked-once', '(progn (new-cyc-query (list *age* (list *pfn* 23) (quote ?A)) *qmt*) (length *sk-asked*))', 1)
out('fn-age-is', ids('(list *age* (quote ?P) %d)' % people[4][2]), idl(a30))
out('fn-join', ids('(list #$and (list *lives* (quote ?P) (quote ?C)) (list *cname* (quote ?C) "Dallas"))'), idl([p[0] for p in people if p[3] == 'DAL']))
out('fn-all', n('(list *age* (quote ?P) (quote ?A))'), len(people))
L.append('(sksi-register-source *pks* :driver :function :columns (list "id" "name" "age" "city" "salary") :fetch (quote sk-fetch))')
L.append('(sksi-activate-source *pks*)')
L.append('(setf *sk-asked* nil)')
out('fn-join-is-one-fetch', '(list %s (length *sk-asked*))' % n('(list #$and (list *age* (quote ?P) (quote ?A)) (list *lives* (quote ?P) (quote ?C)) (list *name* (quote ?P) (quote ?N)))'), '(%d 1)' % len([p for p in people if p[3]]))
L.append('(setf *sk-asked* nil)')
out('fn-join-without-the-cache', '(let ((*sksi-row-cache-seconds* 0)) (list %s (> (length *sk-asked*) 1)))' % n('(list #$and (list *age* (quote ?P) (quote ?A)) (list *lives* (quote ?P) (quote ?C)))'), '(%d T)' % len([p for p in people if p[3]]))
out('fn-cache-keeps-the-row-limit', '(let ((*sksi-max-rows* 50)) (list %s %s))' % (n('(list *age* (quote ?P) (quote ?A))'), n('(list *age* (list *pfn* 17) (quote ?A))')), '(180 1)')
L.append('(sksi-register-source *pks* :driver :function :columns (list "id" "name") :fetch (lambda (c) (declare (ignore c)) (list (list 1 "a" "too long"))))')
L.append('(sksi-activate-source *pks*)')
out('fn-bad-rows', n('(list *name* (quote ?P) (quote ?N))'), 0)
out('fn-refused', '(handler-case (sksi-register-source *pks* :driver :function :columns (list "id")) (error () :refused))', ':REFUSED')
L.append('(sksi-register-source *pks* :driver :csv :file "%s")' % os.path.join(d, 'people.csv'))
L.append('(sksi-activate-source *pks*)')
# a table described in one call
A('(list #$isa *mcol* #$Collection)')
CSVC = os.path.join(d, 'cities.csv'); CSVP = os.path.join(d, 'people.csv')
out('map-table', '(multiple-value-bind (ks ps ls) (sksi-map-table "ClycSkMappedKS" :key "code" :columns (list (list "cityname" *mname*) (list "population" *mpop*)) :collection *mcol* :content-mt *mt*) (mapcar (function constant-name) (list ks ps ls)))', '("ClycSkMappedKS" "ClycSkMappedKS-PS" "ClycSkMappedKS-LS")')
L.append('(sksi-register-source "ClycSkMappedKS" :driver :csv :file "%s")' % CSVC); L.append('(sksi-activate-source "ClycSkMappedKS")')
def mrec(code): return '(list #$SourceSchemaObjectFn (find-constant "ClycSkMappedKS") (find-constant "ClycSkMappedKS-LS") "%s")' % code
out('map-by-name', '(equal (new-cyc-query (list *mname* (quote ?C) "Dallas") *qmt*) (list (list (cons (quote ?C) %s))))' % mrec('DAL'), 'T')
out('map-population', '(new-cyc-query (list *mpop* %s (quote ?N)) *qmt*)' % mrec('ELP'), '(((?N . 678815)))')
out('map-all', '(list %s %s)' % (n('(list *mpop* (quote ?C) (quote ?N))'), n('(list #$isa (quote ?C) *mcol*)')), '(%d %d)' % (len(cities), len(cities)))
out('map-join', n('(list #$and (list #$isa (quote ?C) *mcol*) (list *mname* (quote ?C) (quote ?N)) (list *mpop* (quote ?C) (quote ?S)) (list #$greaterThan (quote ?S) 1000000))'), len([c for c in cities if c[2] > 1000000]))
out('map-again', '(progn (sksi-map-table "ClycSkMappedKS" :key "code" :columns (list (list "cityname" *mname*) (list "population" *mpop*)) :collection *mcol* :content-mt *mt*) %s)' % n('(list *mpop* (quote ?C) (quote ?N))'), len(cities))
out('map-with-functions', '(progn (sksi-map-table "ClycSkMapped2KS" :key "id" :object-function *pfn* :columns (list (list "name" *mname2*) (list "city" *mhome* *cfn*)) :content-mt *mt*) (sksi-register-source "ClycSkMapped2KS" :driver :csv :file "%s") (sksi-activate-source "ClycSkMapped2KS") (list %s (new-cyc-query (list *mhome* (list *pfn* 3) (quote ?C)) *qmt*) %s))' % (CSVP, n('(list *mname2* (quote ?P) (quote ?N))'), n('(list *mhome* (quote ?P) (list *cfn* "AUS"))')), '(%d %s %d)' % (len(people), ('(((?C #$ClycSkCityFn "%s")))' % people[2][3]) if people[2][3] else 'NIL', len([p for p in people if p[3] == 'AUS'])))
# a column wrapped in a function of the KB whose argument is typed (refused unless the physical fields are described first)
out('map-typed-function', '(progn (sksi-map-table "ClycSkMapped5KS" :key "id" :columns (list (list "name" #$nameString) (list "age" #$age #$YearsDuration)) :collection #$Person :content-mt *mt*) (sksi-register-source "ClycSkMapped5KS" :driver :csv :file "%s") (sksi-activate-source "ClycSkMapped5KS") (list (sksi-source-problems "ClycSkMapped5KS") %s (new-cyc-query (list #$age (list #$SourceSchemaObjectFn (find-constant "ClycSkMapped5KS") (find-constant "ClycSkMapped5KS-LS") 17) (quote ?A)) *qmt*) %s (prog1 %s (sksi-unregister-source "ClycSkMapped5KS"))))' % (CSVP, n('(list #$age (quote ?P) (list #$YearsDuration %d))' % people[4][2]), n('(list #$and (list #$nameString (quote ?P) (quote ?N)) (list #$age (quote ?P) (list #$YearsDuration (quote ?A))) (list #$greaterThan (quote ?A) 60))'), n('(list #$isa (quote ?P) #$Person)', '*qmt*', '(:max-number 500)')), '(NIL %d (((?A #$YearsDuration %d))) %d %d)' % (len(a30), people[16][2], len([p for p in people if p[2] > 60]), len(people)))
out('map-refuses', '(list (handler-case (sksi-map-table "ClycSkMapped3KS" :columns nil) (error () :refused)) (handler-case (sksi-map-table "ClycSkMapped3KS" :key "id" :columns (list (list "name" "not a predicate"))) (error () :refused)) (find-constant "ClycSkMapped3KS-PS"))', '(:REFUSED :REFUSED NIL)')
out('problems-none', '(sksi-source-problems "ClycSkMappedKS")', 'NIL')
out('problems-column', '(progn (sksi-map-table "ClycSkMapped4KS" :key "code" :columns (list (list "name" *mname2*))) (sksi-register-source "ClycSkMapped4KS" :driver :csv :file "%s") (let ((p (sksi-source-problems "ClycSkMapped4KS"))) (list (length p) (and (search "#$contentMt" (first p)) t) (and (search "the column \\"name\\"" (second p)) t) (and (search ";; SKSI: The description" (with-output-to-string (*error-output*) (sksi-activate-source "ClycSkMapped4KS"))) t))))' % CSVC, '(2 T T T)')
out('problems-unregistered', '(length (sksi-source-problems *mcol*))', 1)
L.append('(sksi-unregister-source "ClycSkMapped4KS")')
L.append('(sksi-unregister-source "ClycSkMappedKS")'); L.append('(sksi-unregister-source "ClycSkMapped2KS")')
# a copy of a source's rows as assertions
born_rows = set((t[0], t[2]) for t in triples if t[1] == 'born')
out('import-sentences', '(list (length (sksi-source-sentences *cks*)) (length (sksi-source-sentences *cks* :predicates (list *pop*))) (length (sksi-source-sentences *tks* :predicates (list *born*))))', '(%d %d %d)' % (2 * len(cities), len(cities), len(born_rows)))
out('import-nothing-yet', n('(list *pop* (quote ?C) (quote ?N))', '*imt*'), 0)
out('import', '(multiple-value-list (sksi-import-source *cks* *imt*))', '(%d NIL)' % (2 * len(cities)))
L.append('(sksi-deactivate-source *cks*)')
out('import-stays', '(list %s (new-cyc-query (list *pop* (list *cfn* "ELP") (quote ?N)) *imt*) %s)' % (n('(list *pop* (quote ?C) (quote ?N))', '*imt*'), n('(list *pop* (quote ?C) (quote ?N))')), '(%d (((?N . 678815))) 0)' % len(cities))
out('import-again', '(list (multiple-value-list (sksi-import-source *cks* *imt* :predicates (list *pop*))) %s)' % n('(list *pop* (quote ?C) (quote ?N))', '*imt*'), '((%d NIL) %d)' % (len(cities), len(cities)))
out('import-conditional', '(list (sksi-import-source *tks* *imt* :predicates (list *born* *favborn*)) %s %s)' % (n('(list *born* (quote ?P) (quote ?C))', '*imt*'), n('(list *favborn* (quote ?P) (quote ?C))', '*imt*')), '(%d %d %d)' % (len(born_rows) + len([r for r in born_rows if r[1] in ('AUS', 'NYC')]), len(born_rows), len([r for r in born_rows if r[1] in ('AUS', 'NYC')])))
out('import-unregistered', '(handler-case (sksi-import-source *mcol* *imt*) (error () :refused))', ':REFUSED')
L.append('(sksi-activate-source *cks*)')
# SQL text: exact strings, and statements the checker runs in SQLite
out('sql-text', '(sksi-sql-select "people" (list "id" "age") (list (cons "age" 44) (cons "name" "Bob O\'Hara3")))', 'SELECT "id", "age" FROM "people" WHERE "age" = 44 AND "name" = \'Bob O\'\'Hara3\'')
out('sql-no-where', '(sksi-sql-select "people" (list "id") nil)', 'SELECT "id" FROM "people"')
out('sql-odd-names', '(sksi-sql-select "we\\"ird; DROP" (list "a b") (list (cons "x\'y" "1; DROP TABLE t")))', 'SELECT "a b" FROM "we""ird; DROP" WHERE "x\'y" = \'1; DROP TABLE t\'')
out('sql-parameters', '(multiple-value-list (sksi-sql-select "people" (list "id") (list (cons "age" 44) (cons "name" "x")) :parameters? t))', '("SELECT \\"id\\" FROM \\"people\\" WHERE \\"age\\" = ? AND \\"name\\" = ?" (44 "x"))')
out('sql-refuses-a-term', '(handler-case (sksi-sql-select "people" (list "id") (list (cons "age" (list 1 2)))) (error () :refused))', ':REFUSED')
out('sql-refuses-a-term-as-parameter', '(handler-case (sksi-sql-select "people" (list "id") (list (cons "age" #$Dog)) :parameters? t) (error () :refused))', ':REFUSED')
import json
json.dump([list(p) for p in people], open(os.path.join(d, 'people.json'), 'w'))
def sql(cons):
    want = len([p for p in people if all(p[['id', 'name', 'age', 'city', 'salary'].index(c)] == v for c, v in cons)])
    def lit(v): return ('"%s"' % v.replace('\\', '\\\\').replace('"', '\\"')) if isinstance(v, str) else (repr(v) + 'd0' if isinstance(v, float) else str(v))
    L.append('(format t "~&SKSQL %d ~a~%%" (sksi-sql-select "people" (list "id" "name") (list %s)))' % (want, ' '.join('(cons "%s" %s)' % (c, lit(v)) for c, v in cons)))
sql([('age', people[4][2])]); sql([('name', people[2][1])]); sql([('name', 'Doe, Jane "JD"')]); sql([('name', '00123')])
sql([('salary', 45000.5)]); sql([('salary', 90000)]); sql([('city', 'AUS'), ('age', people[4][2])]); sql([('city', '')]); sql([]); sql([('name', "x' OR '1'='1")])
for pred, want in (('sksiSourceRegistered', 1), ('sksiSourceActivated', 1), ('sksiSourceAccessible', 1), ('sksiSourceQueryable', 1)):
    out('status-' + pred, n('(list #$%s *cks*)' % pred), want)
L.append('(sksi-deactivate-source *cks*)')
out('status-deactivated', '(list %s %s %s %s)' % (n('(list #$sksiSourceRegistered *cks*)'), n('(list #$sksiSourceActivated *cks*)'), n('(list #$sksiSourceQueryable *cks*)'), n('(list #$not (list #$sksiSourceQueryable *cks*))')), '(1 0 0 1)')
L.append('(sksi-activate-source *cks*)')
L.append('(sksi-unregister-source *mks*)')
out('status-unregistered', '(list %s %s)' % (n('(list #$sksiSourceRegistered *mks*)'), n('(list #$not (list #$sksiSourceRegistered *mks*))')), '(0 1)')
out('registered-list', '(= (length (sksi-sources)) %s)' % n('(list #$sksRegistered (quote ?K))'), 'T')
out('registered-one', '(list %s %s)' % (n('(list #$sksRegistered *cks*)'), n('(list #$sksRegistered *mcol*)')), '(1 0)')
out('registered-and-active', '(= (count-if (function third) (sksi-sources)) %s)' % n('(list #$and (list #$sksRegistered (quote ?K)) (list #$sksiSourceActivated (quote ?K)))'), 'T')
out('registered-group-off', '(progn (set-clyc-extensions nil) (prog1 %s (set-clyc-extensions (list :sksi))))' % n('(list #$sksRegistered (quote ?K))'), 0)
L.append('(set-clyc-extensions nil)')
out('status-extension-off', '(list %s %s)' % (n('(list #$sksiSourceRegistered *cks*)'), n('(list #$not (list #$sksiSourceRegistered *cks*))')), '(0 0)')
out('extension-off', n('(list *age* (quote ?P) (quote ?A))'), 0)
L.append('(set-clyc-extensions (list :sksi))')
out('extension-on-again', n('(list *age* (quote ?P) (quote ?A))'), len(people))
L.append('(cyc-unassert (list #$contentMt *pks* *mt*) #$UniversalVocabularyMt)')
out('no-content-mt', n('(list *age* (quote ?P) (quote ?A))'), 0)
out('why', '(let ((s (first (new-cyc-query (list *age* (list *pfn* 17) (quote ?A)) *mt* (quote (:return :supports))))))  (if s (length s) 0))', 0)
open(os.path.join(d, 'sksiext.lisp'), 'w').write('\n'.join(L) + '\n')
open(os.path.join(d, 'sksiext.expected'), 'w').write('\n'.join(exp) + '\n')
print(len(exp))
