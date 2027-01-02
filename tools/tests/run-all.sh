#!/bin/bash
# run-all.sh [GROUP ...]: the Clyc tests that have a saved reference, one line
# each.  With no argument every group runs.  Groups:
#   quick    a few tests of each kind (about 3 minutes); also in their own groups
#   answers  the query sets (answers-test.sh)
#   forms    the API form sets (forms-test.sh)
#   steps    the step tests on families of small changes
#   scen     the scenario tests (*scen)
#   apiport  the FI, KE and scenario tests asked through the API port (apiport-test.sh)
#   misc     paraphrase, macros, browser
# Run the group a change touches after each fix; the whole set, with the
# self-checks (gen/all.sh), only after a batch of fixes.
# The expected results are in clyc/docs/using-clyc.md, "Checking Clyc against
# the server".
T=$(cd "$(dirname "$0")" && pwd)
. "$T/freeze.sh"
want() { [ -z "$groups" ] || case " $groups " in *" $1 "*) return 0;; *) return 1;; esac; }
groups="$*"
# The lines of each test that differ (S server, C Clyc, cut to 2,000
# characters) are kept in $CLYC_DIFF_DIR/NAME.diff, default
# /tmp/clyc-diffs.$USER, from the latest run of that test: the output of a run
# has only the counts, and without the lines it could not be told later which
# line of a test had changed (2026-12-26).
D=${CLYC_DIFF_DIR:-/tmp/clyc-diffs.$USER}; mkdir -p "$D"
one() { out=$("$T/$1" $2); printf '%s\n' "$out" | cut -c1-2000 > "$D/$2.diff"; printf '%-10s %s\n' "$2" "$(printf '%s\n' "$out" | tail -1)"; }
ans() { for n in "$@"; do one answers-test.sh $n; done; }
frm() { for n in "$@"; do one forms-test.sh $n; done; }
stp() { for n in "$@"; do one steps-test.sh $n; done; }
acn() { for n in "$@"; do one assertcount-test.sh $n; done; }
kcn() { for n in "$@"; do one killcount-test.sh $n; done; }
cfn() { for n in "$@"; do one countforms-test.sh $n; done; }
apt() { for n in "$@"; do APIPORT_DRAIN=0.4 one apiport-test.sh $n; done; }
if [ -n "$groups" ] && want quick; then
  ans basic rules1 joins modules evaluate
  frm api mts
  stp assert forward edit tmsfam famscen bigscen excscen
fi
want answers && ans srcsent bigjoin bigjoin2 timerel basic ruleq forall quoted fcp notadm typing fnvar equals negisa sentarg reflexive disjoint wide wide2 collfns pairs pairs2 tvap ternary negs wrules prules setfns timepreds timepreds2 evaluate evaluate2 evaluate3 evaluate4 defns modules lookup rules1 rules2 joins triples mtrules negjoins exjoins metapreds evalpreds istopen modex modex2 tvaopen fortdefn negeval notgenls notgenlpreds notexists nearrev modinc rmsp rmsp2 rmsp3 samp sampnat sampneg sampneg2 d1neg d1neg2 sampnegnat sampr sampand sampand2 sampandn sampandn2 sampmtb sampmtc sampnegmtb conrel sampri istopen modjoin conjmod conjmod2 dupfn openpair openpair2 sampand3 modjoin2 metajoin evalpreds2 tqx tqn tqh evalfns3 modjoin3 modnegjoin modjoind1 incmod negex posex durfam timepreds3 assertdate valpreds idfam revfam nofacts1 nofacts2 nofacts3 unary tern1 tern2 tern3 cntfam emptyset quat1 quat2 substfam binpos1 binpos2 binneg1 binneg2 cntset2 ruled1 asrtneg asrtpos denfam moreneg exactfam binadm1 binadm2 admgenl binarg1 binarg2 binarg3 teradm fnisa1 fngenls1 termq1 termq2 termq3 ruled1b reflfam reqpred ctagfam bestfam evalfn2 amsfam reqinv colq1 colq2 colq3 defnsweep1 defnsweep2 defnsweep3
want forms && frm gap15 gap16 gap3 gap4 gap5 gap6 gap7 gap8 gap9 gap10 gap11 gap12 gap13 agentq genname whyg whyisa whydj denots denots2 api api2 api3 contq contq2 contq3 contq4 contq5 propthin askfam askfam2 pdepth metrics apithin1 regex2 kapthin sublforms sublib1 admcol admcol2 admcol3 admcol4 admcol5 rule1cnt rule1cnt2 rule1cnt3 rule1cnt4 rule2cnt reflq closed1 istcnt quantcnt litcnt nartarg gpcnt terncnt widecnt join1cnt metacnt codecnt eqcnt negcnt nbfcnt numcnt setcnt strcnt lstcnt datecnt mathcnt fncnt wffcnt logcnt djcnt listcnt mtcnt natcnt api4 api5 mts timemt mtunion qprops qprops2 inbase inbase2 inbio inbase3 api6 depspec depspec2 client evalfn eqcarry elpreds gap2 sampacc sampacc2 sampacc3 sampacc4 sampas sampas2 sampid sampczer czerfam sampsup sampsup2 sampsup3 supfam rulesup rulesup2 supd1 andsup negsup andnsup and2sup askczer subcol unitbase sentsup wffbin1 wffbin2 wffbin3 wffmore1 wffmore2 wffdefn mtsweep1 mtsweep2 mtsweep3 qtype defnfns defnall apipred apifort apipair apigt apilist colwt apiform apistr apiobj defnsrv openwff fwdcode hlpred crel crel2 reflarg tvainv sentarg1 sentarg2 argsome admfn admfn2 natfn dayfn fpv fpv2 czernart itd2 itd3 openwff2 tall gap14 postops postops2 qprops3 bookkeep unifeval apizero1 apizero2 evalall apizero3 diffuna illops illops2 illops3 illq apiill1 apiill2 apiill3 apiill4 notspecs apigood3 apimembers apisums fiapi hlmod evdirect utildirect infobj apinew1 fistamp arityopt roundnth macrouse apivars sublpos sublsem sublsem2 printobj sublfmt
want steps && stp assert nart hooks preds terms forward forward2 chains edit rulekinds skolems directives badasserts transkinds fwdkinds relfam commkinds metafam negfam posfam mtfam fnfam tmsfam rulefam typefam typefam2 typefam3 colfam qfam apifam tvafam strfam killfam sdcfam quotfam kernfam timefam asrtfam metamt namefam storfam argfam setfam eqfam hierfam hookfam exfam ctlfam strenfam contrafam inhfam symfam fwdfam rwfam fwdnegfam fifam edfam2 bkscen varadm hookfam3 cachefam cachefam2 argufam expfam lamfam macfam2 onfam suppfam isabc rulesel transgate isaneg mtrule mtspec hlrules scopefam wffcons wffcons2 fwdhl selfinv fwdsent sentneg fwdmods rwmods fwdtime fwdtime2 isttime timevis mtforms mtforms2 mtforms3 fnargs simpcnf pragfam excshapes distfam iargrule iargrule2 qshapes fcpfam toufwd toures fwdatoms toumt consfam cardfam cntset djinst hookfam4 hookfam5
want steps && acn asrtsweep1 asrtsweep2 asrtsweep3 hookfam2 hookfam3 evalasrt isasweep1 isasweep2 isasweep3 genlsweep1 asrtsweep4 asrtsweep5 asrtsweep6 asrtsweep7 asrtsweep8 asrtsweep9 asrtsweep10 asrtsweep11 asrtsweep12 asrtsweep13 asrtsweep14 asrtmore1 asrtmore2 asrtmore3 asrtmore4
want steps && kcn killsweep1 killsweep2 killfam
want steps && cfn unasrt1 unasrt2 unrule1 unrule2 hooksweep asrtsbhl1 asrtsbhl2 mergesweep1 editsweep1 fwdrule1 fwdisa genlcyc fwdisa2 nearsib gpmt fwdrule2 genlcyc2 fwdcode2 fwdcode3 fwdcode4 fwdcode6 fwdcode7 fwdcode8 fwdcode9 fwdcode10 rtgenlarg fwdjoin1 fwdjoin2 fwdtern1 rga rga2 rga3 sibg rga4 circ svfn fnmt2 fnmt3 mergesweep2 mergesweep3 restr killsweep5 recreatesweep1 rmallsweep1 reconsweep1 killsweep6 editsweep3 editsweep2 decon unassertsweep3 argsweep1 argsweep2 reassertsweep1 assertsweep1 assertsweep2 rulesweep1 nartkill1 nartsweep1 ms8 nartsweep2 renamesweep1 objt rulesweep2 nartmerge1 nartmerge2 strarg nartsweep3 fnargsweep1 mtkill1 negsweep1 objt2
want scen && stp schoolscen schooljoin zoojoin shopjoin dishjoin cupscen cupjoin cupcount dishscen netscen famscen geoscen defscen bigscen taxscen orgscen shopscen calscen viewscen partscen accscen zooscen fwdscen tripscen crsscen synscen seqscen edscen numscen liftscen excscen strscen datescen argscen listscen macscen retscen aggscen colscen hypscen eqscen typscen funscen unitscen timescen negscen propscen abdscen ctlscen declscen hookscen iargscen relqscen metascen nargscen qdefscen compscen frulescen commscen rmacscen prunescen fiscen skfn elrt elrt2 elrt3 rkq rkq2 rkqf rkqf2 idxcnt kq kq2 elist elist2 aq kk elrt4 rkqt rkqt2 elcnf cyclic tms1 tms2 tms3 tms4 tms5 tms6 tmx1 tmx2 tmx3 tmx4 tmx5 tmx6 tmd1 tmd2 tmd3 tmd4 tmd5 tmd6 tme1 tme2 tme3 tme4 tme5 tme6 tme7 tme8 tmc tmc2 tmb1 tmb2 tmb3 tmb4 tmb5 tmb6 tmb7 tmb8 tmb9 tmb10 tmb11 tmb12 tmr tmq1 tmq2 tmq3 tmq4 tmq5 tmq6 tmq7 tmq8 tmy1 tmy2 tmy3 tmy4 tmy5 tmy6 tmy7 tmy8 tmm1 tmm2 tmm3 tmm4 tmm5 tmm6 tmm7 tmm8 tmt1 tmt2 tmt3 tmt4 tmt5 tmt6 tmt7 tmt8 tmz1 tmz2 tmz4 tmz5 tmz6 tmz8 tmk1 tmk2 tmk3 tmk4 tmk5 tmk6 tmk7 tmk8 tmg1 tmg2 tmg3 tmg4 tmg5 tmg6 tmg7 tmg8 tmp1 tmp2 tmp3 tmp4 tmp5 tmp6 tmp7 tmp8 tma1 tma2 tma3 tma4 tma5 tma6 tma7 tma8 tmf1 tmf2 tmf3 tmf4 tmf5 tmf6 tmf7 tmf8 tmv1 tmv2 tmv3 tmv4 tmv5 tmv6 tmv7 tmv8 tmn1 tmn2 tmn3 tmn4 tmn5 tmn6 tmn7 tmn8 tml1 tml2 tml3 tml4 tml5 tml6 tml7 tml8 tmu1 tmu2 tmu3 tmu4 tmu5 tmu6 tmu7 tmu8 tmh1 tmh2 tmh3 tmh4 tmh5 tmh6 tmh7 tmh8 tmw1 tmw2 tmw3 tmw4 tmw5 tmw6 tmw7 tmw8 tmi1 tmi2 tmi3 tmi4 tmi5 tmi6 tmi7 tmi8 tmj1 tmj2 tmj3 tmj4 tmj5 tmj6 tmj7 tmj8 tmo1 tmo2 tmo3 tmo4 tmo5 tmo6 tmo7 tmo8 tna1 tna2 tna3 tna4 tna5 tna6 tna7 tna8 tnd1 tnd2 tnd3 tnd4 tnd5 tnd6 tne1 tne2 tne3 tne4 tne5 tne6 tnf1 tnf2 tnf3 tnf4 tnf5 tnf6 tng1 tng2 tng3 tng4 tnh1 tnh2 tnh3 tnh4 tnh5 tnh6 tni1 tni2 tni3 tni4 tnj1 tnj2 tnj3 tnj4 tnk1 tnk2 tnk3 tnk4 tnb1 tnb2 tnb3 tnb4 tnb5 tnb6 tnb7 tnb8 rwscen rwscen2 tnc1 tnc2 tnc3 tnc4 tnc5 tnc6 tnc7 tnc8 sefneg admneg sefnat refltype sampedit sampedit2 sampassert sampassert2 sampassert3 sampcount sampcount2 sampcount3 sampcount4 sampcount5 sampassert4 sampkill sampkill2 sampkill3 samprule samprule3 sampcount6 fwdgenl fwdnat fwdgenls sampnart fwdtyp sampnart2 sampnartw sampnartw2 sampisa sampgenls sampgenlmt sampgenlpreds sampmerge sampmerge2 sampkillnart sampnartfact sampmergep qargfam bexfam evdate qualtime qualspace qualcompass colfnscen isabcscen libscen projscen tok1 tok2 tok3 tok4 tok5 tok6 tol1 tol2 tol3 tol4 tol5 tol6 tom1 tom2 tom3 tom4 tom6 top1 top2 top3 top4 top5 top6 toq1 toq2 toq3 toq4 toq5 toq6 tor1 tor2 tor3 tor4 tor5 tor6 tos1 tos2 tos3 tos4 tos5 tos6 tot1 tot2 tot3 tot4 tot5 tou1 tou2 tou3 tou4 tou5 tou6 tou7 tou8 tou9 tov1 tov2 tov3 tov4 tov5 tov6 tov7 tov8 tow1 tow2 tow3 tow4 tow5 tow6 tox1 tox2 tox3 tox4 tox5 tox6 toy1 toy2 toy3 toy4 toy5 toy6 toy7 toy8 toz1 toz2 toz3 toz4 tpa1 tpa2 tpa3 tpa4 tpa5 tpa6 tpb1 tpb2 tpb3 tpb4 tpb5 tpb6 tpc1 tpc2 tpc3 tpc4 tpc5 tpc6 clinscen shipscen uniscen skscen skprops clinprops uniprops clindeep unideep clinfwd unifwd skfwd clinmeta unimeta delscen fz1 fz2 fz3 fz4 fz5 fz6 fz7 fz8 fz9 fz14 fz34 fz44 gz2 gz3 gz5 gz16 hz1 hz2 hz3 hz4 iz1 iz13 iz32 jz1 jz2 jz3 kz1 kz22 kz26 symnotisa fnres fnnest nestres lz1 lz6 lz8 lz16 lz26 lz40 converse neggenl mz2 mz14 mz27 mz29 nz1 nz2 nz3 oz1 oz9 oz15 pz1 pz4 pz5 pz6 pz8 symindex qz1 qz7 qz14 rz1 rz2 rz3 rz4 rz5 rz7 rz8 sz1 sz3 sz4 tz6 tz12 tz17 uz6 uz7 uz19 vz4 vz10 vz13 wz1 wz6 wz9 xz4 xz9 xz14 bz1 bz5 bz6
# both systems asked through the text API port (notes/server-probing.md, last section)
want apiport && apt fiprove fiport fiport2 keport typeport typeport2 sdcport sdcport2 illask propport nartport mtport ruleport justport tmsport misc1port apisweep1 apisweep1n apisweep2 apisweep2n apisweep3 apisweep3n hollow real1 real2 real3 genfmt formfn yz1 yz2 ts2a ts2b ts2c ts2d ts3a ts3b ts3c ts3d tu3a tu3b tu3c
if want misc; then
  printf '%-10s %s\n' javacancel "$("$T/java-cancel-test.sh" 2>&1 | tail -1)"
  printf '%-10s %s\n' paraphrase "$("$T/../run-forms.sh" "$T/paraphrase-clyc.lisp" 300 300 | grep '^SAME')"
  printf '%-10s %s\n' cyclops "$("$T/../run-forms.sh" "$T/cyclops-clyc.lisp" 300 300 | grep '^CYCLOPS')"
  printf '%-10s %s\n' macros "$("$T/../run-forms.sh" "$T/macros-clyc.lisp" 300 300 | grep '^SAME')"
  printf '%-10s %s of 51 checks ok\n' browser "$("$T/browser-test.sh" | grep -c '^ok')"
  printf '%-10s %s of 205 checks ok\n' browsertools "$("$T/browser-tools-test.sh" | grep -c '^ok')"
  printf '%-10s %s\n' browsertoolsill "$("$T/browser-tools-ill-test.sh" 2>&1 | grep -a '^BROWSERTOOLSILL' | tail -1 | cut -c1-200)"
  printf '%-10s %s\n' browserindex "$("$T/browser-index-test.sh" 2>&1 | grep -a '^BROWSERINDEX' | tail -1 | cut -c1-200)"
  printf '%-10s %s\n' browserlq "$("$T/browser-lq-test.sh" 2>&1 | grep -a '^BROWSERLQ [0-9]' | tail -1 | cut -c1-200)"
  # Clyc's extensions (no server: each has its own check)
  printf '%-10s %s\n' unitext "$("$T/unitext-test.sh" | tr '\n' ' ')"
  printf '%-10s %s\n' evdateext "$("$T/evdateext-test.sh" | tr '\n' ' ')"
  printf '%-10s %s\n' qualnet "$("$T/qualnet-test.sh" | tail -1)"
  printf '%-10s %s\n' qualtimeext "$("$T/qualtimeext-test.sh" | tr '\n' ' ')"
  printf '%-10s %s\n' qualspaceext "$("$T/qualspaceext-test.sh" | tr '\n' ' ')"
  printf '%-10s %s\n' qualcompassext "$("$T/qualcompassext-test.sh" | tr '\n' ' ')"
  printf '%-10s %s\n' compassext "$("$T/compassext-test.sh" | tail -1)"
  printf '%-10s %s\n' qualopen "$("$T/qualopen-test.sh" | tail -1)"
  printf '%-10s %s\n' planrows "$("$T/planrows-test.sh" | tail -1)"
  printf '%-10s %s\n' sksiext "$("$T/sksiext-test.sh" | tail -1)"
  printf '%-10s %s\n' sksidb "$("$T/sksidb-test.sh" 2>&1 | tail -1)"
  printf '%-10s %s\n' sbhlcache "$("$T/sbhl-cache-test.sh" 2>&1 | tail -1)"
  # what a KB dump carries (no server; dumpserver-test.sh, which starts the server, is run by hand)
  printf '%-10s %s\n' dumpkb "$("$T/dumpkb-test.sh" | tr '\n' ' ')"
  printf '%-10s %s\n' journalops "$("$T/journal-ops-test.sh" | tr '\n' ' ')"
  printf '%-10s %s\n' journalbad "$("$T/journal-bad-test.sh" | tr '\n' ' ')"
  "$T/caches-after-ops-test.sh"
  printf '%-10s %s\n' apijournal "$("$T/api-journal-test.sh" | grep -a APIJOURNAL | tr '\n' ' ')"
  printf '%-10s %s\n' errkind "$("$T/api-errkind-sweep.sh" | tail -3 | tr '\n' ' ')"
  printf '%-10s %s\n' apiill "$("$T/api-ill-requests-test.sh" 2>&1 | grep -a APIILL | tr '\n' ' ')"
  printf '%-10s %s\n' apipar "$("$T/api-parallel-test.sh" 2>&1 | grep -a APIPARALLEL | tr '\n' ' ')"
  printf '%-10s %s\n' biginput "$("$T/big-input-test.sh" 2>&1 | tr '\n' ' ')"
  printf '%-10s %s\n' browserill "$("$T/browser-ill-test.sh" 2>&1 | grep -a BROWSERILL | cut -c1-200 | tr '\n' ' ')"
  printf '%-10s %s\n' cfaslfuzz "$("$T/cfasl-fuzz-test.sh" 2>&1 | grep -a CFASLFUZZ | cut -c1-200 | tr '\n' ' ')"
  printf '%-10s %s\n' textfuzz "$("$T/api-text-fuzz-test.sh" 2>&1 | grep -a TEXTFUZZ | cut -c1-200 | tr '\n' ' ')"
  printf '%-10s %s\n' dumpdamaged "$("$T/dump-damaged-test.sh" 2>&1 | cut -c1-200 | tr '\n' ' ')"
  printf '%-10s %s\n' worlddamaged "$("$T/world-damaged-test.sh" 2>&1 | cut -c1-200 | tr '\n' ' ')"
  printf '%-10s %s\n' arity "$("$T/arity-test.sh" 2>&1 | tail -3 | cut -c1-200 | tr '\n' ' ')"
  for c in sbhlcache sbhlgraph somewhere atcache kbcaches; do printf '%-10s %s\n' $c "$("$T/$c-test.sh" | tr '\n' ' ')"; done
  printf '%-10s %s\n' javaquery "$("$T/java-query-test.sh" | tail -1)"
  printf '%-10s %s\n' javaaccess "$("$T/java-access-test.sh" | tail -1)"
  printf '%-10s %s\n' javaaccess2 "$("$T/java-access2-test.sh" | tail -1)"
  printf '%-10s %s\n' javaunit "$("$T/java-unit-test.sh" clyc 60 | tail -1)"
  printf '%-10s %s\n' javaunit2 "$("$T/java-unit2-test.sh" | tail -1)"
  printf '%-10s %s\n' javaexamples "$("$T/java-examples-test.sh" | tail -1)"
fi
