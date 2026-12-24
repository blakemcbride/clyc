src=open('mkliftscen.py').read()
exec(src.split("QS=[")[0].replace("name='liftscen'","name='zzlift'"))
def R(q,mt,props=''): return '(multiple-value-list (new-cyc-query %s %s%s))'%(S(q),emit(mt),' (quote %s)'%props if props else '')
for q in ('(#$ist ?M (clean s1))','(#$ist ?M (tainted s2))','(#$and (#$ist ?M (clean ?S)) (#$ist ?K (tainted ?S)))'):
    step('p',R(q,E),R(q,E,D1))
steps.append('(setf *inference-debug?* t)')
step('d',R('(#$ist ?M (clean s1))',E,D1))
tail=open('mkfamscen-tail.py').read()
T='/home/blake/Backup/Cyc/clyc/tools/tests/gen/'
exec(tail)
