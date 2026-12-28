# rewriteOf propagation: what is carried over, in which order, and what goes when a fact or the rewriteOf is removed
def qs(*l): return [Q(q) for q in l]
def pairs(): return '(clet ((r nil)) (cdolist (x (list *a* *b* *c* *d* *f* *g* *h* *i* *j*)) (cdolist (y (list *a* *b* *c* *d* *f* *g* *h* *i* *j*)) (pwhen (find-assertion-cycl (list *r* x y) *m*) (cpush (list x y) r)))) (nreverse r))'
def us(): return '(clet ((r nil)) (cdolist (x (list *a* *b* *c* *d* *f* *g* *h* *i* *j*)) (pwhen (find-assertion-cycl (list *u* x) *m*) (cpush x r)) (pwhen (find-assertion-cycl (list #$isa x *k*) *m*) (cpush (list x) r))) (nreverse r))'
step('setup',A('(#$isa r3 #$TernaryPredicate)',UV),A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa r #$BinaryPredicate)',UV),A('(#$isa u #$UnaryPredicate)',UV),A('(#$isa k #$Collection)',UV))
step('one',A('(r g d)'),A('(#$rewriteOf d g)'),*qs('(r d d)','(r d g)','(r g g)','(r ?X ?Y)'),pairs())
step('two',A('(#$rewriteOf c d)'),*qs('(r c c)','(r g c)','(r d c)','(r c d)','(r c g)','(r ?X ?Y)'),pairs())
step('add',A('(r g h)'),*qs('(r d h)','(r c h)','(r ?X ?Y)'),pairs())
step('add2',A('(r h g)'),*qs('(r h d)','(r h c)','(r ?X ?Y)'),pairs())
step('un',U('(r g h)'),*qs('(r d h)','(r c h)','(r ?X ?Y)'),pairs())
step('self',A('(r f f)'),A('(#$rewriteOf b f)'),*qs('(r b b)','(r b f)','(r f b)','(r ?X ?Y)'),pairs())
step('unary',A('(u g)'),A('(#$isa g k)'),*qs('(u d)','(u c)','(#$isa d k)','(#$isa c k)'),us())
step('after',A('(#$rewriteOf j i)'),A('(#$rewriteOf i a)'),A('(r a h)'),A('(u a)'),*qs('(r i h)','(r j h)','(u i)','(u j)'),pairs(),us())
step('neg',A('(#$not (u f))'),A('(#$not (r g a))'),*qs('(#$not (u b))','(#$not (r d a))','(#$not (u ?X))','(#$not (r ?X ?Y))'))
step('unrw',U('(#$rewriteOf d g)'),*qs('(r d d)','(r c c)','(r g c)','(r h d)','(r h c)','(u d)','(u c)','(r ?X ?Y)'),pairs(),us())
step('eq',A('(#$equals j h)'),A('(u h)'),A('(r3 a h g)'),A('(r3 h a g)'),A('(r3 a g h)'),*qs('(r a j)','(r j g)','(u j)','(r i j)','(r3 a j g)','(r3 j a g)','(r3 a g j)','(r ?X j)','(r j ?X)','(#$equals j ?X)'),pairs(),us())
step('eq2',A('(#$rewriteOf b h)'),*qs('(r a b)','(r b g)','(u b)','(r3 a b g)','(r3 b a g)','(r3 a g b)','(r a f)','(r3 a f g)','(r3 a g f)','(#$equals f ?X)','(#$different a b)','(#$different a g)'),pairs(),us())
