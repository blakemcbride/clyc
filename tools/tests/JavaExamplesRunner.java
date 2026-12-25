import java.lang.reflect.*;
import org.opencyc.api.*;
// Runs the example methods of the OpenCyc Java client's org.opencyc.api.APIExamples
// against a Cyc API on 127.0.0.1. As shipped that class never connects (its
// field "access" stays null), so this sets the field first. Arguments: host,
// base port. Every line the examples print is printed with "E " before it,
// then "X name OK" or "X name ERROR message" for each example.
public class JavaExamplesRunner {
  public static void main(String[] a) throws Exception {
    CycAccess access = new CycAccess(a[0], Integer.parseInt(a[1]));
    Field f = APIExamples.class.getDeclaredField("access");
    f.setAccessible(true);
    f.set(null, access);
    String[] names = {"helloWorldExample", "exampleContantsManipulations", "exampleNartManipulations", "exampleAssertionManipulations",
      "exampleSynchronousQueries", "exampleAsynchronousQueries", "exampleInferenceParameters", "exampleGenericLispAPI"};
    java.io.PrintStream out = System.out;
    for (String name : names) {
      java.io.ByteArrayOutputStream buffer = new java.io.ByteArrayOutputStream();
      System.setOut(new java.io.PrintStream(buffer)); System.setErr(new java.io.PrintStream(buffer));
      String status = "OK";
      try { APIExamples.class.getMethod(name).invoke(null); }
      catch (InvocationTargetException e) { status = "ERROR " + String.valueOf(e.getCause()).replace('\n', ' '); }
      System.setOut(out);
      for (String line : buffer.toString().split("\n")) if (line.length() > 0 && !line.startsWith("\tat ")) out.println("E " + line);
      out.println("X " + name + " " + status);
    }
    System.exit(0);
  }
}
