import junit.framework.*;
import java.util.*;
// Runs the test methods of the OpenCyc Java client's own org.opencyc.api.UnitTest
// one at a time, each with a time limit, and prints one line for each:
// U name OK | FAIL message | ERROR message | TIMEOUT. Arguments: host, base
// port, seconds for each test, then the test names (none: the whole suite).
public class JavaUnitRunner {
  static final String[] ALL = {"testMakeValidConstantName", "testCycAccessInitialization", "testBinaryCycConnection1", "testBinaryCycConnection2",
    "testBinaryCycAccess1", "testBinaryCycAccess2", "testBinaryCycAccess3", "testBinaryCycAccess4", "testBinaryCycAccess5", "testBinaryCycAccess6",
    "testBinaryCycAccess7", "testBinaryCycAccess8", "testBinaryCycAccess9", "testBinaryCycAccess10", "testBinaryCycAccess12", "testBinaryCycAccess13",
    "testGetGafs", "testGetCycImage", "testGetELCycTerm", "testBinaryCycAccess14", "testBinaryCycAccess15", "testBinaryCycAccess16",
    "testAssertWithTranscriptAndBookkeeping", "testBigCycList", "testGetArg2", "testUnicodeCFASL", "testHLIDGeneration", "testHLIDRoundTripConversion",
    "testCycLeaseManager", "testInferenceProblemStoreReuse", "testInvalidTerms", "testCycSymbolLocaleIndependence"};
  static String one(Throwable t) {
    String s = String.valueOf(t).replace('\n', ' ');
    StackTraceElement at = null;
    for (StackTraceElement e : t.getStackTrace()) if (e.getClassName().equals("org.opencyc.api.UnitTest")) { at = e; break; }
    if (s.length() > 300) s = s.substring(0, 300);
    return s + (at == null ? "" : " [UnitTest.java:" + at.getLineNumber() + "]");
  }
  public static void main(String[] a) throws Exception {
    org.opencyc.api.UnitTest.testHostName = a[0];
    org.opencyc.api.UnitTest.testBasePort = Integer.parseInt(a[1]);
    final int secs = Integer.parseInt(a[2]);
    String[] names = a.length > 3 ? Arrays.copyOfRange(a, 3, a.length) : ALL;
    java.io.PrintStream out = System.out;
    int ok = 0;
    for (final String name : names) {
      final TestResult r = new TestResult();
      System.setOut(new java.io.PrintStream(new java.io.ByteArrayOutputStream()));
      Thread t = new Thread() { public void run() { new org.opencyc.api.UnitTest(name).run(r); } };
      t.setDaemon(true); t.start(); t.join(secs * 1000L);
      System.setOut(out);
      if (t.isAlive()) { out.println("U " + name + " TIMEOUT"); continue; }
      if (r.wasSuccessful()) { ok++; out.println("U " + name + " OK"); continue; }
      for (Enumeration<TestFailure> e = r.failures(); e.hasMoreElements();) out.println("U " + name + " FAIL " + one(e.nextElement().thrownException()));
      for (Enumeration<TestFailure> e = r.errors(); e.hasMoreElements();) out.println("U " + name + " ERROR " + one(e.nextElement().thrownException()));
    }
    out.println("UNIT " + ok + " of " + names.length);
    System.exit(0);
  }
}
