# mksweep-typed.py SEED [CALLS-PER-FUNCTION [PART-SIZE]]: every API function
# that Clyc defines and that is registered with an argument list, called with
# arguments of the registered types, drawn by type and by argument name (a
# `pred` is a predicate, a `col` a collection, an `assertion` a real assertion
# of the KB found by its sentence). Functions that change the KB, write, ask
# long questions or answer at random are left out. Writes
# tsSEEDa-forms.txt, tsSEEDb-forms.txt ... for apiport-test.sh, PART-SIZE
# calls each (the server stops answering in a long run of calls).
# ALL-NOT-SPECS and INSTANCE-SIBLINGS are left out: the answer is tens of
# thousands of terms, which Clyc's API prints whole (the server's printer
# cuts at 100).
# PREFIX (default ts) names the files; with SIGS=gen/api-lambda-lists.txt
# and PREFIX=tu the functions with no registered argument list are swept,
# by the argument names of Clyc's own definitions.
# The signatures are read from SIGS (name|arglist|arg-types, one a line,
# written from (cyc-api-functions)). [Clyc] 2027-01-01.
import sys,random,re,os
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
SIGS=os.environ.get('SIGS',T+'gen/api-signatures.txt')
seed=int(sys.argv[1]); per=int(sys.argv[2]) if len(sys.argv)>2 else 4; part=int(sys.argv[3]) if len(sys.argv)>3 else 350
rnd=random.Random(seed)
SKIP=re.compile(r'^(all-not-specs|instance-siblings|argn-genl-of|argn-isa-of|hl-assert|hl-unassert|put-api|get-api-user|release-|acquire-|cyc-api-remote|gather-mt-index|gather-index|gather-term-assertions|all-term-assertions|gather-other-index|kb-|fi-|ke-|tms-|cyc-(assert|unassert|kill|create|rename|merge|recreate|edit|add|remove|tms|rewrite|find-or-create|query|continue|load|save)|create-|rename-|kill-|remove-|delete-|add-|set-|clear-|reset-|initialize-|rebuild-|load-|save-|write-|dump-|print-|run-|halt|abort|destroy-|free-|new-|make-|assert|unassert|define|register|deregister|note-|mark-|swap-|random-|sample-|gentemp|uniquify|with-|do-|map-|find-or-create|open-|close-|read-|exit|quit|enable-|disable-|start-|stop-|restart-|process-|sleep|get-universal|the-date|the-second|.*-random|.*query|.*ask|.*prove|.*justif|.*transcript|.*-file|.*password|.*cyclist|.*image|.*agenda|unintern|intern|.*-now$|merge|.*-guardian|gc|room|cyc-home|.*hostname|.*machine|.*-stream|.*filename|.*directory|.*pathname|.*-socket|.*tcp|.*-port|.*server)')
PREDS=['#$likesAsFriend','#$biologicalMother','#$hates','#$loves','#$owns','#$genlInverse']
COLS=['#$Dog','#$Cat','#$Planet','#$CanisGenus','#$DomesticCat','#$TerrestrialPlanet','#$Carnivore']
INDS=['#$PlanetMars','#$PlanetEarth','#$CityOfAustinTX','#$AbrahamLincoln']
MTS=['#$BaseKB','#$UniversalVocabularyMt','#$EnglishMt','#$UniverseDataMt','#$InferencePSC','#$EverythingPSC']
FNS=['#$JuvenileFn','#$PlusFn','#$FruitFn','#$GroupFn']
SENTS=["'(#$genls #$Dog #$Animal)","'(#$isa #$PlanetMars #$Planet)","'(#$isa ?X #$Dog)","'(#$and (#$isa ?X #$Dog) (#$likesAsFriend ?X ?Y))","'(#$implies (#$isa ?X #$Dog) (#$isa ?X #$Animal))","'(#$not (#$isa #$Dog #$Cat))","'(#$likesAsFriend #$AbrahamLincoln ?W)"]
ASRTS=[l.strip() for l in open(os.environ.get('ASRTS',T+'gen/api-assertions.txt')) if l.strip()]
def by_name(n):
    n=n.lower()
    if 'pred' in n or n in ('relation','rel','reln'): return rnd.choice(PREDS)
    if n.startswith('col') or 'genl' in n or 'spec' in n or n in ('c','c1','c2','class','type'): return rnd.choice(COLS)
    if 'mt' in n: return rnd.choice(MTS)
    if 'func' in n or n in ('fn','functor'): return rnd.choice(FNS)
    if 'sentence' in n or 'formula' in n or n in ('cycl','expression','el','query'): return rnd.choice(SENTS)
    if 'assertion' in n or n in ('rule','gaf','as'): return rnd.choice(ASRTS)
    if 'string' in n or 'name' in n or n in ('prefix','str'): return rnd.choice(['"Dog"','"dog"','"Do"','"PlanetM"','""','"zzqq"'])
    if n in ('n','num','number','argnum','arg','index','position','k','depth','limit','start','end','count','index-arg','gather-arg') or 'argnum' in n or n.endswith('-arg'): return rnd.choice(['0','1','2','3'])
    if n=='tv': return 'nil'   # (a keyword there, :true or :true-def, finds nothing on the server and is an error in Clyc)
    if n=='truth': return rnd.choice([':true',':false'])
    if 'sense' in n: return rnd.choice([':pos',':neg'])
    if n.endswith('?') or n.endswith('-p'): return rnd.choice(['t','nil'])
    if n in ('candidates','nodes','terms','cols','forts'): return lst(n)
    if 'naut' in n or 'nat' in n: return "'(#$JuvenileFn #$Dog)"
    if n in ('object','obj','x','thing','value','v','item','elem','arg1','arg2') or n.startswith('object'): return rnd.choice(INDS+COLS+PREDS[:2]+SENTS[:3]+['5','-2','3.5','"Dog"','"abc"',':kw','nil',"'(1 2 3)","'foo","'?X","'(#$JuvenileFn #$Dog)",'t'])
    if n in ('ins','instance','individual'): return rnd.choice(INDS+COLS)
    if n in ('list','lst','l','items','objects','seq','sequence') : return rnd.choice(["'(1 2 3)",'nil',"'(a b)",lst('cols')])
    if n in ('symbol','sym','var','variable'): return rnd.choice(["'foo","'?X",':kw'])
    if n in ('char','character'): return rnd.choice(['#\\a','#\\Space','#\\5'])
    if n in ('universal-time','date','time','seconds','secs','int','integer','num1','num2','i','j','m'): return rnd.choice(['0','1','5','20120101','3600'])
    return rnd.choice(COLS+INDS+PREDS[:3])
def lst(n):
    n=n.lower()
    k=rnd.choice([0,1,2,2,3])
    if 'mt' in n: items=rnd.sample(MTS,k)
    elif 'pred' in n: items=rnd.sample(PREDS,k)
    elif 'col' in n or 'genl' in n or 'spec' in n: items=rnd.sample(COLS,k)
    elif 'string' in n or 'name' in n: items=rnd.sample(['"Dog"','"dog"','"Cat"'],min(k,3))
    elif 'num' in n or 'int' in n: items=rnd.sample(['1','2','3','5'],k)
    else: items=rnd.sample(COLS+INDS,k)
    return '(list %s)'%' '.join(items) if items else 'nil'
def by_type(n,t):
    if t in ('fort-p','el-fort-p','indexed-term-p','hl-term-p','gt-term-p','constant-p'): return by_name(n) if not any(x in n.lower() for x in ('sentence','formula','assertion','string','name')) else rnd.choice(COLS)
    if t=='listp': return lst(n)
    if t in ('integerp','fixnump','non-negative-integer-p','positive-integer-p'): return rnd.choice(['1','2','3'] if t=='positive-integer-p' else ['0','1','2','3'])
    if t=='assertion-p': return rnd.choice(ASRTS)
    if t in ('truth-p',): return rnd.choice([':true',':false'])
    if t=='stringp' or t=='valid-constant-name-p': return rnd.choice(['"Dog"','"dog"','"Do"','"PlanetM"','"zzqq"'])
    if t in ('hlmt-p','possibly-mt-p'): return rnd.choice(MTS)
    if t=='booleanp': return rnd.choice(['t','nil'])
    if t in ('possibly-sentence-p','el-formula-p','possibly-cycl-sentence-p'): return rnd.choice(SENTS)
    if t=='sense-p': return rnd.choice([':pos',':neg'])
    if t=='nart-p': return "(find-nart '(#$JuvenileFn #$Dog))"
    if t=='symbolp': return "'foo"
    if t=='predicate-in-any-mt?': return rnd.choice(PREDS)
    if t=='list-of-collections-p': return lst('cols')
    if t=='consp': return rnd.choice(SENTS)
    if t=='characterp': return '#\\a'
    if t=='direction-p': return rnd.choice([':forward',':backward'])
    if t=='el-strength-p': return rnd.choice([':default',':monotonic'])
    return None   # a type with no generator: the function is left out
def parse(s):
    # a flat reader for the arglist: names, &optional, (name default)
    toks=re.findall(r'\(|\)|[^\s()]+',s); out=[]; opt=False; i=0; depth=0
    if not toks or toks[0]!='(': return []
    i=1
    while i<len(toks)-1:
        t=toks[i]
        if t=='&optional': opt=True; i+=1; continue
        if t in ('&rest','&key','&body'): return None
        if t=='(':
            name=toks[i+1]; d=1; i+=1
            while d and i<len(toks)-1:
                i+=1
                if toks[i]=='(': d+=1
                elif toks[i]==')': d-=1
            out.append((name,opt)); i+=1; continue
        out.append((t,opt)); i+=1
    return out
def types(s):
    return dict(re.findall(r'\(([^\s()]+) ([^\s()]+)\)',s))
forms=[]; left=0
for line in open(SIGS):
    line=line.rstrip('\n')
    if line.count('|')<2: continue
    name,arglist,argtypes=line.split('|',2)
    if SKIP.match(name): left+=1; continue
    args=parse(arglist)
    if args is None: left+=1; continue
    ty=types(argtypes)
    for _ in range(per):
        vals=[]; ok=True
        for n,opt in args:
            if opt and rnd.random()<0.55: break
            v=by_type(n,ty[n]) if n in ty else by_name(n)
            if v is None: ok=False; break
            vals.append(v)
        if not ok: break
        f='(%s%s)'%(name,''.join(' '+v for v in vals))
        if f not in forms: forms.append(f)
names=[]
for k in range(0,len(forms),part):
    nm='%s%d%s'%(os.environ.get('PREFIX','ts'),seed,'abcdefghijklmnop'[k//part]); names.append(nm)
    open(T+nm+'-forms.txt','w').write('\n'.join(forms[k:k+part])+'\n')
print(len(forms),'calls;',left,'functions left out;',' '.join(names))
