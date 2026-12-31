import org.opencyc.api.*;
import org.opencyc.cycobject.*;
import org.opencyc.inference.*;
import java.util.*;
// What the OpenCyc Java client sends that the OpenCyc 4.0 server does not
// define (the library was written for full Cyc): cancelling and aborting a
// running request (terminate-active-task-process), and the calls of
// CycAccess and CycFormulaSentence that use arg3-isa, unify-el-possible,
// do-gaf-arg-index-naut, canonicalize-el-sentence, fold-equals,
// el-lenient-wff-assertible? and destroy-inference-and-problem-store.
public class JavaCancelTest {
  // a question with no answer that is worked on until its time is up
  static final String LONG = "(new-cyc-query '(#$and (#$isa ?X #$Collection) (#$isa ?Y #$Collection) (#$disjointWith ?X ?Y) (#$genls ?X ?Y)) #$EverythingPSC '(:max-time 60 :max-transformation-depth 1 :productivity-limit :positive-infinity))";
  static String end(final CycAccess c, final boolean abort, String tag) throws Exception {
    final String[] status = { "none" };
    final long[] at = { 0 };
    DefaultSubLWorker w = new DefaultSubLWorker(LONG, c, false, 120000);
    w.addListener(new SubLWorkerListener() {
      public void notifySubLWorkerStarted(SubLWorkerEvent e) {}
      public void notifySubLWorkerDataAvailable(SubLWorkerEvent e) { status[0] = "data"; }
      public void notifySubLWorkerTerminated(SubLWorkerEvent e) { status[0] = String.valueOf(e.getStatus()); at[0] = System.currentTimeMillis(); }
    });
    w.start();
    Thread.sleep(2500);
    long t0 = System.currentTimeMillis();
    if (abort) w.abort(); else w.cancel();
    for (int i = 0; i < 150 && at[0] == 0; i++) Thread.sleep(100);
    boolean quick = at[0] != 0 && (at[0] - t0) < 10000;
    // the next request is answered: the ended one no longer holds the server
    long t1 = System.currentTimeMillis();
    Object next = c.converseObject("(+ 1 2)");
    boolean free = (System.currentTimeMillis() - t1) < 10000;
    return tag + " " + status[0] + " ended-in-time=" + quick + " next=" + next + " server-free=" + free;
  }
  public static void main(String[] a) throws Exception {
    CycAccess c = new CycAccess("127.0.0.1", Integer.parseInt(a[0]));
    try { System.out.println(end(c, false, "K1")); } catch (Exception e) { System.out.println("K1 error: " + e); }
    try { System.out.println(end(c, true, "K2")); } catch (Exception e) { System.out.println("K2 error: " + e); }
    try { System.out.println("K3 " + c.converseObject("(length (new-cyc-query '(#$isa ?X #$Planet) #$EverythingPSC))")); } catch (Exception e) { System.out.println("K3 error: " + e); }
    try { System.out.println("K4 " + c.getArg3Isas(c.getKnownConstantByName("transitiveViaArg")) + " " + c.getArg4Isas(c.getKnownConstantByName("isa"))); } catch (Exception e) { System.out.println("K4 error: " + e); }
    try { System.out.println("K5 " + c.getGafsForNaut(c.makeCycList("(#$JuvenileFn #$Dog)"), c.getKnownConstantByName("genls")).size()); } catch (Exception e) { System.out.println("K5 error: " + e); }
    try {
      CycFormulaSentence s = new CycFormulaSentence(c.makeCycList("(#$and (#$isa ?X #$Dog) (#$equals ?X #$Muffet))"));
      System.out.println("K6 " + s.getEqualsFoldedSentence(c, c.makeELMt("BaseKB")));
    } catch (Exception e) { System.out.println("K6 error: " + e); }
    try {
      CycFormulaSentence s = new CycFormulaSentence(c.makeCycList("(#$or (#$isa ?Y #$Dog) (#$not (#$isa ?Y #$Cat)))"));
      System.out.println("K7 " + s.getCanonicalElSentence(c, c.makeELMt("BaseKB"), Boolean.FALSE) + " " + s.getCanonicalElSentence(c, c.makeELMt("BaseKB"), Boolean.TRUE));
    } catch (Exception e) { System.out.println("K7 error: " + e); }
    try {
      CycFormulaSentence good = new CycFormulaSentence(c.makeCycList("(#$isa #$Dog #$Collection)"));
      CycFormulaSentence bad = new CycFormulaSentence(c.makeCycList("(#$genls #$isa #$Dog)"));
      System.out.println("K8 " + good.hasWffConstraintViolations(c, c.makeELMt("BaseKB")) + " " + bad.hasWffConstraintViolations(c, c.makeELMt("BaseKB")));
    } catch (Exception e) { System.out.println("K8 error: " + e); }
    // (CycAccess.getBackchainImplicationRules gives the macro its arguments by place; the server's
    // takes them by key, as Clyc's does, and refuses the request. The same request with keys:)
    try {
      System.out.println("K9 " + c.converseObject("(clet (rules formula) (with-all-mts (do-predicate-rule-index (rule #$genls :sense :pos :direction :backward) (csetq formula (assertion-el-formula rule)) (pwhen (cand (eq (first formula) #$implies) (unify-el-possible '(#$genls ?A ?B) (third formula))) (cpush formula rules)))) (length rules))"));
    } catch (Exception e) { System.out.println("K9 error: " + e); }
    try {
      DefaultInferenceWorkerSynch w = new DefaultInferenceWorkerSynch("(#$isa ?X #$Planet)", c.makeELMt("UniverseDataMt"), null, c, 30000);
      int n = w.performSynchronousInference().size();
      w.getInferenceIdentifier().close();
      System.out.println("K10 " + (n > 0) + " closed " + c.converseObject("(+ 2 2)"));
    } catch (Exception e) { System.out.println("K10 error: " + e); }
    c.close();
  }
}
