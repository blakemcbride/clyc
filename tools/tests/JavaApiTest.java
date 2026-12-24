import org.opencyc.api.*;
import org.opencyc.cycobject.*;
public class JavaApiTest {
  public static void main(String[] a) throws Exception {
    CycAccess c = new CycAccess("127.0.0.1", Integer.parseInt(a[0]));
    System.out.println("R1 " + c.converseObject("(+ 1 2)"));
    System.out.println("R2 " + c.converseObject("(constant-count)"));
    System.out.println("R3 " + c.converseObject("(isa? #$PlanetMars #$Planet #$EverythingPSC)"));
    CycConstant dog = c.getKnownConstantByName("Dog");
    System.out.println("R4 " + dog + " " + c.isa(dog, c.getKnownConstantByName("Collection")));
    System.out.println("R5 " + c.converseList("(new-cyc-query '(#$isa ?X #$GasGiant) #$EverythingPSC)"));
    System.out.println("R6 " + c.converseList("(all-genls #$GasGiant #$EverythingPSC)").size());
    System.out.println("R7 " + c.converseObject("(find-nart '(#$TerritoryFn #$CityOfParisFrance))"));
    System.out.println("R8 " + c.converseObject("(cyc-create-new-ephemeral \"ClycJavaTest\")"));
    System.out.println("R9 " + c.converseObject("(cyc-assert '(#$isa #$ClycJavaTest #$Planet) #$UniverseDataMt)"));
    System.out.println("R10 " + c.converseList("(new-cyc-query '(#$isa ?X #$Planet) #$EverythingPSC)").size());
    System.out.println("R11 " + c.converseObject("(cyc-kill #$ClycJavaTest)"));
    try { System.out.println("R12 " + c.converseObject("(car 5)")); } catch (Exception e) { System.out.println("R12 error: " + e.getMessage()); }
    System.out.println("R13 " + c.converseObject("(length \"na\u00efve \u03bb\")"));
    System.out.println("R14 " + c.converseObject("(string-upcase \"caf\u00e9 \u03bb\")"));
    System.out.println("R15 " + c.converseObject("(char \"abc\" 1)"));
    c.close();
  }
}
