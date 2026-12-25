#!/bin/bash
# run-all.sh: every Clyc test that has a saved reference, one line each.
# Takes about ten minutes; each test rebuilds Clyc and loads the KB.
# The expected results are in clyc/docs/using-clyc.md, "Checking Clyc against
# the server".
T=$(cd "$(dirname "$0")" && pwd)
for n in basic ruleq forall quoted fcp notadm typing fnvar equals negisa sentarg reflexive disjoint wide wide2 collfns pairs pairs2 tvap ternary negs wrules prules setfns timepreds timepreds2 evaluate evaluate2 evaluate3 evaluate4 defns modules lookup rules1 rules2 joins triples mtrules negjoins exjoins metapreds evalpreds istopen modex modex2 tvaopen fortdefn negeval notgenls notgenlpreds notexists nearrev; do
  printf '%-10s %s\n' "$n" "$("$T/answers-test.sh" $n | tail -1)"
done
printf '%-10s %s\n' api "$("$T/forms-test.sh" api | tail -1)"
printf '%-10s %s\n' api2 "$("$T/forms-test.sh" api2 | tail -1)"
printf '%-10s %s\n' api3 "$("$T/forms-test.sh" api3 | tail -1)"
printf '%-10s %s\n' api4 "$("$T/forms-test.sh" api4 | tail -1)"
printf '%-10s %s\n' api5 "$("$T/forms-test.sh" api5 | tail -1)"
printf '%-10s %s\n' mts "$("$T/forms-test.sh" mts | tail -1)"
printf '%-10s %s\n' timemt "$("$T/forms-test.sh" timemt | tail -1)"
printf '%-10s %s\n' mtunion "$("$T/forms-test.sh" mtunion | tail -1)"
printf '%-10s %s\n' qprops "$("$T/forms-test.sh" qprops | tail -1)"
printf '%-10s %s\n' inbase "$("$T/forms-test.sh" inbase | tail -1)"
printf '%-10s %s\n' inbase2 "$("$T/forms-test.sh" inbase2 | tail -1)"
printf '%-10s %s\n' inbio "$("$T/forms-test.sh" inbio | tail -1)"
printf '%-10s %s\n' inbase3 "$("$T/forms-test.sh" inbase3 | tail -1)"
printf '%-10s %s\n' api6 "$("$T/forms-test.sh" api6 | tail -1)"
for n in assert nart hooks preds terms forward forward2 chains edit rulekinds skolems directives badasserts transkinds fwdkinds relfam commkinds metafam negfam posfam mtfam fnfam tmsfam rulefam typefam typefam2 typefam3 colfam qfam apifam tvafam strfam killfam sdcfam quotfam kernfam timefam asrtfam metamt namefam storfam argfam setfam eqfam hierfam hookfam exfam ctlfam strenfam contrafam inhfam symfam fwdfam famscen geoscen defscen bigscen taxscen orgscen shopscen calscen viewscen partscen accscen zooscen fwdscen tripscen crsscen synscen seqscen edscen numscen liftscen excscen strscen datescen argscen; do
  printf '%-10s %s\n' "$n" "$("$T/steps-test.sh" $n | tail -1)"
done
printf '%-10s %s\n' paraphrase "$("$T/../run-forms.sh" "$T/paraphrase-clyc.lisp" 300 300 | grep '^SAME')"
printf '%-10s %s\n' macros "$("$T/../run-forms.sh" "$T/macros-clyc.lisp" 300 300 | grep '^SAME')"
printf '%-10s %s of 28 checks ok\n' browser "$("$T/browser-test.sh" | grep -c '^ok')"
