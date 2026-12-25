import org.opencyc.api.*;
import org.opencyc.cycobject.*;
import java.lang.reflect.*;
import java.util.*;
// A second batch of CycAccess methods of the OpenCyc Java client, one line each: the
// method is found by name and arguments, the result is printed (a collection
// sorted), an exception as its class name. Run against the OpenCyc server and
// against Clyc; the lines are compared (java-access-test.sh).
public class JavaAccessTest2 {
  static CycAccess c; static int n = 0;
  static boolean fits(Class<?> p, Object a) {
    if (a == null) return !p.isPrimitive();
    if (p.isPrimitive()) return (p == int.class && a instanceof Integer) || (p == boolean.class && a instanceof Boolean) || (p == long.class && a instanceof Long);
    return p.isInstance(a);
  }
  static String show(Object r) {
    String s;
    if (r instanceof Collection) { List<String> l = new ArrayList<String>(); for (Object o : (Collection) r) l.add(String.valueOf(o)); Collections.sort(l); s = l.size() + " " + l; }
    else if (r instanceof Object[]) s = Arrays.toString((Object[]) r);
    else s = String.valueOf(r);
    s = s.replace('\n', ' ');
    return s.length() > 400 ? s.substring(0, 400) : s;
  }
  static void t(String name, Object... args) {
    n++;
    String tag = "B" + n + " " + name;
    for (Method m : CycAccess.class.getMethods()) {
      if (!m.getName().equals(name) || m.getParameterTypes().length != args.length) continue;
      boolean ok = true; Class<?>[] ps = m.getParameterTypes();
      for (int i = 0; i < ps.length; i++) if (!fits(ps[i], args[i])) { ok = false; break; }
      if (!ok) continue;
      try { System.out.println(tag + " " + show(m.invoke(c, args))); }
      catch (InvocationTargetException e) { System.out.println(tag + " error: " + e.getCause().getClass().getSimpleName()); }
      catch (Exception e) { System.out.println(tag + " error: " + e.getClass().getSimpleName()); }
      return;
    }
    System.out.println(tag + " no such method");
  }
  public static void main(String[] a) throws Exception {
    c = new CycAccess("127.0.0.1", Integer.parseInt(a[0]));
    CycConstant dog = c.getKnownConstantByName("Dog"), animal = c.getKnownConstantByName("Animal"), planet = c.getKnownConstantByName("Planet"),
      mars = c.getKnownConstantByName("PlanetMars"), isa = c.getKnownConstantByName("isa"), genls = c.getKnownConstantByName("genls"),
      baseKb = c.getKnownConstantByName("BaseKB"), udm = c.getKnownConstantByName("UniverseDataMt"), gas = c.getKnownConstantByName("GasGiant"),
      likes = c.getKnownConstantByName("likesAsFriend"), terr = c.getKnownConstantByName("TerritoryFn"), thing = c.getKnownConstantByName("Thing"),
      coll = c.getKnownConstantByName("Collection"), indiv = c.getKnownConstantByName("Individual");
    ELMt mt = c.makeELMt("UniverseDataMt"), inf = c.makeELMt("InferencePSC");
    c.setCyclist("CycAdministrator");
    t("predicateRelates", isa, mars, planet); t("predicateRelates", isa, mars, dog); t("predicateRelates", genls, gas, planet);
    t("getCyclist"); t("makeCycNaut", "(#$TerritoryFn #$France)"); t("getGafsForNaut", c.makeCycList("(#$TerritoryFn #$France)"), isa);
    t("getGafsForPredicates", mars, new ArrayList(Arrays.asList(isa)), mt); t("getGafsForPredicates", mars, new ArrayList(Arrays.asList(isa, genls)), inf);
    CycList<CycVariable> vars = new CycList<CycVariable>(); vars.add(new CycVariable("?X")); vars.add(new CycVariable("?C"));
    t("queryVariables", vars, c.makeCycList("(#$and (#$isa ?X #$GasGiant) (#$isa ?X ?C) (#$genls ?C #$Planet))"), mt, null);
    t("askWithVariables", c.makeCycList("(#$and (#$isa ?X #$GasGiant) (#$isa ?X ?C) (#$genls ?C #$Planet))"), new ArrayList(Arrays.asList(new CycVariable("?X"), new CycVariable("?C"))), mt);
    t("askCycQuery", c.makeCycList("(#$isa ?X #$GasGiant)"), mt, Integer.valueOf(0), null, null, null);
    t("getBackchainImplicationRules", likes, c.makeCycList("(#$likesAsFriend ?X ?Y)"), mt); t("getWhyGenlParaphrase", gas, planet); t("getWhyIsaParaphrase", mars, planet);
    t("queriesEqualAtEL", c.makeCycList("(#$isa ?X #$Dog)"), c.makeCycList("(#$isa ?Y #$Dog)")); t("isGafValidAssertion", c.makeCycList("(#$isa #$PlanetMars #$Planet)"), mt); t("isGafValidAssertion", c.makeCycList("(#$isa #$PlanetMars #$Dog)"), mt);
    t("getMWSDenotsOfString", c.makeCycList("(\"planet\" \"mars\")")); t("getSynonymousExternalConcepts", "WordNet-1997Version", "BaseKB");
    // changes
    t("makeUniqueCycConstant", "ClycJbU"); t("makeCycConstant", "ClycJbCol"); t("makeCycConstant", "ClycJbCol2"); t("makeCycConstant", "ClycJbT"); t("makeCycConstant", "clycJbPred"); t("makeCycConstant", "clycJbPred2"); t("makeCycConstant", "ClycJbFn"); t("makeCycConstant", "ClycJbMt");
    CycConstant col = c.getConstantByName("ClycJbCol"), col2 = c.getConstantByName("ClycJbCol2"), tt = c.getConstantByName("ClycJbT"), pred = c.getConstantByName("clycJbPred"), pred2 = c.getConstantByName("clycJbPred2"), fn = c.getConstantByName("ClycJbFn"), jmt = c.getConstantByName("ClycJbMt");
    if (col != null && col2 != null && tt != null && pred != null && pred2 != null && fn != null && jmt != null) {
      t("assertIsaCollection", col); t("assertIsaCollection", col2); t("isCollection", col); t("assertGenls", col2, col, udm); t("assertIsaBinaryPredicate", pred); t("assertIsaBinaryPredicate", pred2); t("isBinaryPredicate", pred);
      t("assertGenlPreds", "clycJbPred2", "clycJbPred"); t("getGenlPreds", pred2); t("assertArgIsa", pred, Integer.valueOf(1), col); t("assertArgIsa", pred, Integer.valueOf(2), col); t("getArg1Isas", pred); t("getArg2Isas", pred);
      t("assertArg1Genl", pred2, col); t("getArgNGenls", pred2, Integer.valueOf(1)); t("assertArg1FormatSingleEntry", pred); t("getArg1Formats", pred);
      t("assertIsa", tt, col2, udm); t("assertQuotedIsa", tt, col, udm); t("isQuotedIsa", tt, col); t("isa", tt, col, mt); t("assertConceptuallyRelated", tt, col, udm);
      t("assertHLGaf", c.makeCycList("(#$clycJbPred #$ClycJbT #$ClycJbT)"), udm, new CycSymbol(":DEFAULT")); t("getGafs", tt, pred, mt); t("predicateRelates", pred, tt, tt);
      t("assertIsa", fn, c.getKnownConstantByName("UnaryFunction"), baseKb); t("assertResultIsa", fn, col); t("assertResultGenl", fn, col); t("getResultIsas", fn);
      t("assertIsa", jmt, c.getKnownConstantByName("Microtheory"), baseKb); t("assertGenlMt", "ClycJbMt", "BaseKB"); t("isGenlMtOf", baseKb, jmt); t("assertGaf", c.makeCycList("(#$isa #$ClycJbT #$ClycJbCol)"), jmt); t("getAllAssertionsInMt", jmt);
      t("assertTermDependsOn", tt, col, udm); t("assertDefiningMt", col2, jmt); t("unassertMatchingAssertionsWithoutTranscript", isa, tt, jmt); t("getAllAssertionsInMt", jmt);
      t("assertGaf", c.makeCycList("(#$isa #$ClycJbT #$ClycJbCol)"), jmt); t("unassertMtContentsWithoutTranscript", jmt); t("getAllAssertionsInMt", jmt);
      t("assertSentence", "(#$isa #$ClycJbT #$Individual)", mt, Boolean.TRUE, Boolean.FALSE); t("isa", tt, indiv, mt); t("ensureWffConstraints", "ClycJbT", "Individual", null);
      t("createCollectorMt", "ClycJbCollectorMt", "a collector", new ArrayList(Arrays.asList(baseKb))); t("createKbSubsetCollection", "ClycJbSubset", "a subset"); t("createIndivDenotingUnaryFunction", "ClycJbIndFn", "a function", "BaseKB", "ClycJbCol", "ClycJbCol");
      t("getArity", c.getConstantByName("ClycJbIndFn")); t("getResultIsas", c.getConstantByName("ClycJbIndFn")); t("createMicrotheorySystem", "ClycJbSys", "a system", new ArrayList(Arrays.asList(baseKb)));
    }
    for (String nm : new String[] {"ClycJbU", "ClycJbT", "ClycJbCol2", "ClycJbCol", "clycJbPred2", "clycJbPred", "ClycJbFn", "ClycJbMt", "ClycJbCollectorMt", "ClycJbSubset", "ClycJbIndFn", "ClycJbSysMt", "ClycJbSysVocabMt", "ClycJbSysDataMt"}) { CycConstant k = c.getConstantByName(nm); if (k != null) t("kill", k); else System.out.println("B- absent " + nm); }
    c.close();
  }
}
