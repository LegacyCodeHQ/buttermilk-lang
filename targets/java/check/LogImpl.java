// The check's implementation of `Log` (notebook: targets/java): it records each call
// as the reference does, Log.write(warn, 12).
package agent;

import generated.*;

final class LogImpl implements Log {
  @Override
  public void write(Level level, java.lang.Object size) {
    java.lang.System.out.println("Log.write(" + Show.show(level) + ", " + Show.show(size) + ")");
  }

  @Override
  public void flush() {
    java.lang.System.out.println("Log.flush()");
  }
}
