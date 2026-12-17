// The check's implementation of `Console` (notebook: targets/java): it records each
// call as the reference does, Console.print((x = 0, y = 0)).
package agent;

import generated.*;

final class ConsoleImpl implements Console {
  @Override
  public void print(java.lang.Object value) {
    java.lang.System.out.println("Console.print(" + Show.show(value) + ")");
  }
}
