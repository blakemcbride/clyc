#!/usr/bin/env python3
# cfasl-shape.py FILE [COMMON-SYMBOLS-FILE]: reads a CFASL file of a KB dump
# and prints, for each object at the top level (the first 40), its shape:
# which kind of table (hashtable 18, set 60, dictionary 61, keyhash 68) with
# which test holds what, to a depth of five, and a count of every opcode in
# the file. Used to compare a dump written by Clyc with one written by Cyc,
# since Clyc reads all four kinds of table into one and must write back the
# kind that Cyc expects. COMMON-SYMBOLS-FILE is the dump's special.cfasl.
import sys, collections
sys.setrecursionlimit(100000)
data=open(sys.argv[1],'rb').read(); pos=0
counts=collections.Counter()
NAMES={18:'hashtable',60:'set',61:'dictionary',68:'keyhash',13:'list',17:'dotted',14:'vector',30:'constant',31:'nart',33:'assertion',36:'deduction',37:'kb-hl-support',38:'clause-struc',40:'variable',15:'string',53:'ustring',10:'keyword',11:'symbol',12:'nil',50:'common',8:'float',9:'float',25:'guid',43:'guid',69:'fvref',90:'dlink',91:'ulink',94:'hl-start',95:'hl-end',99:'fort-id-index',96:'tva-cache',16:'char',52:'uchar',23:'int',24:'int',26:'bytes',51:'ext',63:'cache',62:'bag'}
common=None
class Sym(str): pass
def byte():
    global pos; b=data[pos]; pos+=1; return b
def obj(depth=0):
    """Returns (shape, value-if-simple)."""
    global pos
    op=byte(); counts[op]+=1
    if op>=128: return ('int',op-128)
    if op<=7:
        n=op//2+1; v=int.from_bytes(data[pos:pos+n],'little'); pos+=n
        return ('int',-v if op&1 else v)
    if op in (23,24):
        n=obj()[1]; v=0
        for i in range(n): v|=obj()[1]<<(8*i)
        return ('int',v)
    if op in (8,9): obj(); obj(); return ('float',None)
    if op==10: return ('keyword',obj()[1])
    if op==11:
        s,v=obj()
        if s=='string' or s=='ustring': return ('symbol',v)
        n=obj(); return ('symbol',n[1])
    if op==12: return ('nil',None)
    if op==50:
        i=obj()[1]; return ('symbol',common[i] if common and i<len(common) else 'common%d'%i)
    if op in (13,17):
        n=obj()[1]; shapes=[obj(depth+1)[0] for i in range(n)]
        if op==17: shapes.append('. '+str(obj(depth+1)[0]))
        return ('(%s%s)'%(' '.join(str(s) for s in shapes[:4]),' ..%d'%n if n>4 else ''),None)
    if op==14:
        n=obj()[1]; shapes=[obj(depth+1)[0] for i in range(n)]
        return ('#(%s%s)'%(' '.join(str(s) for s in shapes[:3]),' ..%d'%n if n>3 else ''),None)
    if op==15:
        n=obj()[1]; s=data[pos:pos+n].decode('latin-1'); pos+=n; return ('string',s)
    if op==53 or op==52:
        n=obj()[1]; s=data[pos:pos+n].decode('utf-8','replace'); pos+=n; return ('ustring' if op==53 else 'uchar',s)
    if op==16: byte(); return ('char',None)
    if op==26:
        n=obj()[1]; pos+=n; return ('bytes',None)
    if op==25: obj(); return ('guid',None)
    if op==43: pos+=16; return ('guid',None)
    if op in (30,31,33,36,37,38,40,69): obj(); return (NAMES[op],None)
    if op==51: return obj(depth)
    if op in (94,95): obj(); return (NAMES[op],None)
    if op==90: a=obj(depth+1)[0]; b=obj(depth+1)[0]; return ('dlink[%s|%s]'%(a,b),None)
    if op==91: a=obj(depth+1)[0]; return ('ulink[%s]'%a,None)
    if op==99:
        n=obj()[1]; first=None
        for i in range(n):
            obj(); v=obj(depth+1)[0]
            if first is None: first=v
        return ('fort-id-index{%d: %s}'%(n,first),None)
    if op in (18,61):
        test=obj()[1]; n=obj()[1]; ks=collections.Counter(); vs=collections.Counter()
        for i in range(n):
            k=obj(depth+1)[0]; v=obj(depth+1)[0]
            if depth<5: ks[str(k)[:60]]+=1; vs[str(v)[:300]]+=1
        return ('%s/%s{%s -> %s}'%(NAMES[op],test,'|'.join(k for k,c in ks.most_common(2)),' | '.join(v for v,c in vs.most_common(2))) if depth<5 else NAMES[op],None)
    if op in (60,68):
        test=obj()[1]; n=obj()[1]; ks=collections.Counter()
        for i in range(n):
            k=obj(depth+1)[0]
            if depth<5: ks[str(k)[:60]]+=1
        return ('%s/%s{%s}'%(NAMES[op],test,'|'.join(k for k,c in ks.most_common(2))) if depth<5 else NAMES[op],None)
    raise ValueError('opcode %d at byte %d'%(op,pos-1))
if len(sys.argv)>2:
    save=(data,pos); data=open(sys.argv[2],'rb').read(); pos=0
    obj()  # the heading
    op=byte(); n=obj()[1]; common=[obj()[1] for i in range(n)]
    data,pos=save; counts.clear()
shapes=collections.Counter(); order=[]; n=0
try:
    while pos<len(data):
        s=str(obj()[0]); n+=1
        if n<=40: print('%3d %s'%(n,s[:900]))
        else:
            if s not in shapes: order.append(s)
            shapes[s]+=1
except Exception as e:
    print('STOPPED:',e)
if shapes:
    print('... and %d more objects, the commonest shapes:'%sum(shapes.values()))
    for s,c in shapes.most_common(8): print('%9d %s'%(c,s[:300]))
print('opcodes:',' '.join('%s(%d)=%d'%(NAMES.get(k,'int' if k<8 or k>127 else '?'),k,v) for k,v in sorted(counts.items()) if 7<k<128))
