import org.opencyc.api.*;
import org.opencyc.cycobject.*;
import java.lang.reflect.*;
import java.util.*;
// Many CycAccess methods of the OpenCyc Java client, one line each: the
// method is found by name and arguments, the result is printed (a collection
// sorted), an exception as its class name. Run against the OpenCyc server and
// against Clyc; the lines are compared (java-access-test.sh).
public class JavaAccessTest {
  static CycAccess c; static int n = 0;
  static boolean fits(Class<?> p, Object a) {
    if (a == null) return !p.isPrimitive();
    if (p.isPrimitive()) return (p == int.class && a instanceof Integer) || (p == boolean.class && a instanceof Boolean) || (p == long.class && a instanceof Long);
    return p.isInstance(a);
  }
  static String show(Object r) {
    String s;
    if (r instanceof Collection) { List<String> l = new ArrayList<String>(); for (Object o : (Collection) r) l.add(String.valueOf(o)); Collections.sort(l); s = l.size() + " " + l; }
    else s = String.valueOf(r);
    s = s.replace('\n', ' ');
    return s.length() > 400 ? s.substring(0, 400) : s;
  }
  static void t(String name, Object... args) {
    n++;
    String tag = "A" + n + " " + name;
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
      likes = c.getKnownConstantByName("likesAsFriend"), plus = c.getKnownConstantByName("PlusFn"), terr = c.getKnownConstantByName("TerritoryFn"),
      thing = c.getKnownConstantByName("Thing"), coll = c.getKnownConstantByName("Collection"), plant = c.getKnownConstantByName("Plant");
    ELMt mt = c.makeELMt("UniverseDataMt"), inf = c.makeELMt("InferencePSC");
    t("getComment", mars); t("getComment", dog, inf); t("getIsas", mars); t("getIsas", mars, mt); t("getGenls", gas); t("getGenls", gas, mt); t("getMinGenls", dog); t("getMinGenls", gas, mt);
    t("getSpecs", planet); t("getSpecs", planet, mt); t("getMaxSpecs", planet); t("getGenlSiblings", gas); t("getSiblings", gas); t("getSpecSiblings", gas);
    t("getAllGenls", gas); t("getAllGenls", gas, mt); t("getAllSpecs", planet); t("getAllSpecs", planet, mt); t("getAllGenlsWrt", gas, thing); t("getAllDependentSpecs", planet);
    t("getMinIsas", mars); t("getMinIsas", mars, mt); t("getInstances", gas); t("getInstances", gas, mt); t("getInstanceSiblings", mars); t("getAllIsa", mars); t("getAllIsa", mars, mt);
    t("getAllInstances", planet); t("getAllInstances", planet, mt); t("getAllQuotedInstances", planet, mt); t("isa", mars, planet); t("isa", mars, planet, mt); t("isa", mars, "Planet"); t("isa", mars, dog);
    t("isQuotedIsa", mars, planet); t("isSpecOf", dog, animal); t("isSpecOf", dog, animal, mt); t("isGenlOf", animal, dog); t("isGenlOf", dog, animal); t("isGenlPredOf", isa, genls); t("isGenlInverseOf", isa, genls);
    t("isGenlMtOf", baseKb, udm); t("isGenlMtOf", udm, baseKb); t("areTacitCoextensional", dog, animal); t("areAssertedCoextensional", dog, animal); t("areIntersecting", dog, animal); t("areHierarchical", dog, animal);
    t("areDisjoint", dog, plant); t("areDisjoint", dog, animal); t("areDisjoint", dog, plant, mt); t("getLocalDisjointWith", dog); t("getDisjointWiths", animal); t("getCoExtensionals", dog);
    t("getWhyGenl", gas, planet); t("getWhyIsa", mars, planet); t("getWhyCollectionsIntersect", dog, animal); t("getCollectionLeaves", planet); t("getMinCol", Arrays.asList(dog, animal));
    t("getMaxCols", Arrays.asList(dog, animal, planet)); t("getMinCols", Arrays.asList(dog, animal, planet));
    t("getGenlPreds", likes); t("getAllGenlPreds", likes); t("getAllSpecPreds", likes); t("getAllSpecInverses", likes); t("getAllSpecMts", udm);
    t("getArg1Isas", likes); t("getArg2Isas", likes); t("getArg1Isas", likes, mt); t("getArg3Isas", likes); t("getArgNIsas", likes, Integer.valueOf(1)); t("getResultIsas", terr); t("getArgNGenls", isa, Integer.valueOf(2));
    t("getArg1Formats", isa); t("getArg2Formats", isa); t("getArity", likes); t("getArity", plus); t("getArity", terr);
    t("isMicrotheory", udm); t("isMicrotheory", dog); t("isCollection", dog); t("isCollection", mars); t("isIndividual", mars); t("isIndividual", dog); t("isFunction", terr); t("isFunction", dog);
    t("isEvaluatablePredicate", c.getKnownConstantByName("greaterThan")); t("isEvaluatablePredicate", likes); t("isPredicate", likes); t("isPredicate", dog); t("isUnaryPredicate", likes); t("isBinaryPredicate", likes);
    t("isValidConstantName", "ClycJaOk"); t("isValidConstantName", "Clyc Ja Bad"); t("isConstantNameAvailable", "Dog"); t("isConstantNameAvailable", "ClycJaFree"); t("isQuotedCollection", dog);
    t("getConstantByName", "Dog"); t("getConstantByName", "ClycJaNope"); t("getKnownFortByName", "Dog"); t("getConstantName", dog.getGuid()); t("getConstantGuid", "Dog"); t("getConstantByGuid", dog.getGuid()); t("getKnownConstantByGuid", dog.getGuid());
    t("findConstantsForNames", Arrays.asList("Dog", "ClycJaNope", "PlanetMars")); t("find", "Dog"); t("find", "ClycJaNope");
    t("getGeneratedPhrase", mars); t("getImpreciseGeneratedPhrase", dog); t("getParaphrase", c.makeCycList("(#$isa #$PlanetMars #$Planet)")); t("getNameStrings", mars, inf);
    t("isWellFormedFormula", c.makeCycList("(#$isa #$PlanetMars #$Planet)")); t("isWellFormedFormula", c.makeCycList("(#$isa #$PlanetMars)")); t("isFormulaWellFormed", c.makeCycList("(#$isa #$PlanetMars #$Planet)"), mt);
    t("isFormulaWellFormed", c.makeCycList("(#$genls #$PlanetMars #$Planet)"), mt); t("isCycLNonAtomicReifableTerm", c.makeCycList("(#$TerritoryFn #$France)")); t("isCycLNonAtomicUnreifableTerm", c.makeCycList("(#$PlusFn 1 2)"));
    t("isGround", c.makeCycList("(#$isa #$PlanetMars ?X)")); t("isGround", c.makeCycList("(#$isa #$PlanetMars #$Planet)"));
    t("countAllInstances", planet, mt); t("isQueryTrue", c.makeCycList("(#$isa #$PlanetMars #$Planet)"), mt); t("isQueryTrue", c.makeCycList("(#$isa #$PlanetMars #$Dog)"), mt);
    t("queryVariable", new CycVariable("?X"), c.makeCycList("(#$isa ?X #$GasGiant)"), mt, null); t("askWithVariable", c.makeCycList("(#$isa ?X #$GasGiant)"), new CycVariable("?X"), mt);
    t("askNewCycQuery", c.makeCycList("(#$isa ?X #$GasGiant)"), mt, null); t("isBackchainRequired", likes, mt); t("isBackchainEncouraged", likes, mt); t("isBackchainDiscouraged", likes, mt); t("isBackchainForbidden", likes, mt);
    t("isIrreflexivePredicate", likes, mt); t("isIrreflexivePredicate", c.getKnownConstantByName("genlMt"), mt); t("getBackchainRules", likes, mt); t("getForwardChainRules", likes, mt); t("hasSomePredicateUsingTerm", isa, mars, Integer.valueOf(1), mt);
    t("countUsingBestIndex", c.makeCycList("(#$isa #$PlanetMars #$Planet)"), mt); t("getArg2", isa, mars, mt); t("getArg2s", isa, mars, mt); t("getArg1s", isa, gas, mt); t("getArg1", isa, gas, mt);
    t("getApplicableBinaryPredicates", new CycList(Arrays.asList(mars, planet)), mt); t("getGafs", mars, isa, mt); t("getGafs", mars, isa); t("getPredicateValueTuplesInMt", mars, isa, Integer.valueOf(1), new CycList(Arrays.asList(Integer.valueOf(2))), mt);
    t("getHLCycTerm", "'(#$TerritoryFn #$France)"); t("getELCycTerm", "'(#$TerritoryFn #$France)"); t("canonicalizeHLMT", udm); t("getKePurpose"); t("isOpenCyc"); t("getSymbolValue", new CycSymbol("*cyc-revision-string*")); t("hasValidLease");
    t("getSimplifiedSentence", c.makeCycSentence("(#$and (#$isa #$PlanetMars #$Planet) (#$isa #$PlanetMars #$Planet))")); t("equalsEL", c.makeCycList("(#$isa ?X #$Dog)"), c.makeCycList("(#$isa ?Y #$Dog)"));
    t("isFunctionBound", "new-cyc-query"); t("isFunctionBound", "clyc-no-such-function"); t("getDenotsOfString", "Mars"); t("constantNameCaseCollision", "dog"); t("getExternalIDString", dog);
    // changes, on new terms
    c.setCyclist("CycAdministrator");
    t("makeCycConstant", "ClycJaT1"); CycConstant t1 = c.getConstantByName("ClycJaT1"); t("findOrCreate", "ClycJaT2"); CycConstant t2 = c.getConstantByName("ClycJaT2");
    t("createCollection", "ClycJaCol", "a test collection", udm, coll, thing); CycConstant col = c.getConstantByName("ClycJaCol");
    if (t1 != null && col != null) {
      t("assertIsa", t1, col, udm); t("isa", t1, col, mt); t("assertGenls", col, planet, udm); t("isa", t1, planet, mt); t("assertComment", t1, "a test term", udm); t("getComment", t1, mt);
      t("assertGaf", c.makeCycList("(#$isa #$ClycJaT2 #$ClycJaCol)"), udm); t("getAllInstances", col, mt); t("unassertGaf", c.makeCycList("(#$isa #$ClycJaT2 #$ClycJaCol)"), udm); t("getAllInstances", col, mt);
      t("assertWithTranscript", "(#$isa #$ClycJaT2 #$Planet)", udm); t("isa", t2, planet, mt); t("assertNameString", t1, "test thing one", inf); t("createIndividual", "ClycJaInd", "an individual", udm, col);
      t("createBinaryPredicate", "clycJaPred", null, "a test predicate", col, col, null, null, likes, null, null); t("getArg1Isas", c.getConstantByName("clycJaPred")); t("getAllInstances", col, mt);
      t("createMicrotheory", "ClycJaMt", "a test mt", c.getKnownConstantByName("Microtheory"), new ArrayList(Arrays.asList(baseKb))); t("isMicrotheory", c.getConstantByName("ClycJaMt"));
    }
    for (String nm : new String[] {"ClycJaT1", "ClycJaT2", "ClycJaCol", "ClycJaInd", "clycJaPred", "ClycJaMt"}) { CycConstant k = c.getConstantByName(nm); if (k != null) t("kill", k); }
    t("getConstantByName", "ClycJaT1");
    c.close();
  }
}
