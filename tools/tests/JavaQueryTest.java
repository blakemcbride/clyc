import org.opencyc.api.*;
import org.opencyc.cycobject.*;
import org.opencyc.inference.*;
import java.util.*;
// The OpenCyc Java client's query worker (CycAccess.executeQuery and
// DefaultInferenceWorkerSynch), which asks through
// open-cyc-start-continuable-query and gets its answers as partial results.
public class JavaQueryTest {
  static String sorted(List l) { List<String> s = new ArrayList<String>(); for (Object o : l) s.add(String.valueOf(o)); Collections.sort(s); return s.toString(); }
  static void ask(CycAccess c, String tag, String q, String mt, InferenceParameters p) {
    try {
      DefaultInferenceWorkerSynch w = new DefaultInferenceWorkerSynch(q, c.makeELMt(mt), p, c, 30000);
      List a = w.performSynchronousInference();
      System.out.println(tag + " " + a.size() + " " + sorted(a) + " " + w.getInferenceStatus() + " " + w.getSuspendReason());
    } catch (Exception e) { System.out.println(tag + " error: " + e.getClass().getSimpleName()); if (System.getenv("JQ_DEBUG") != null) { Throwable t = e; while (t != null) { System.out.println("  cause " + t); t = t.getCause(); } } }
  }
  public static void main(String[] a) throws Exception {
    CycAccess c = new CycAccess("127.0.0.1", Integer.parseInt(a[0]));
    ask(c, "Q1", "(#$isa ?X #$GasGiant)", "UniverseDataMt", null);
    ask(c, "Q2", "(#$isa #$PlanetMars #$Planet)", "UniverseDataMt", null);
    ask(c, "Q3", "(#$isa #$PlanetMars #$GasGiant)", "UniverseDataMt", null);
    DefaultInferenceParameters p = new DefaultInferenceParameters(c);
    p.put(new CycSymbol(":MAX-NUMBER"), Integer.valueOf(2));
    ask(c, "Q4", "(#$isa ?X #$Planet)", "UniverseDataMt", p);
    DefaultInferenceParameters p2 = new DefaultInferenceParameters(c);
    p2.put(new CycSymbol(":MAX-TRANSFORMATION-DEPTH"), Integer.valueOf(0));
    ask(c, "Q5", "(#$and (#$isa ?X #$GasGiant) (#$isa ?X ?C) (#$genls ?C #$Planet))", "UniverseDataMt", p2);
    try {
      InferenceResultSet rs = c.executeQuery("(#$isa ?X #$GasGiant)", "UniverseDataMt", null, 30000);
      List<String> s = new ArrayList<String>();
      while (rs.next()) s.add(String.valueOf(rs.getObject("?X")));
      Collections.sort(s);
      System.out.println("Q6 " + s);
    } catch (Exception e) { System.out.println("Q6 error: " + e.getClass().getSimpleName() + " " + e.getMessage()); }
    try { System.out.println("Q7 " + c.isQueryTrue(c.makeCycList("(#$isa #$PlanetMars #$Planet)"), c.makeELMt("UniverseDataMt"))); } catch (Exception e) { System.out.println("Q7 error: " + e.getClass().getSimpleName()); }
    System.out.println("Q8 " + c.converseObject("(+ 1 2)"));
    c.close();
  }
}
