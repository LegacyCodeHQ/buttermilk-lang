// The check's implementation of `Log` (notebook: targets/typescript): it records each
// call as the reference does, Log.write(warn, 12).
import { $show, type Level, type Log } from "../generated/buttermilk.ts";

export class LogImpl implements Log {
  write(level: Level, size: unknown): void {
    console.log(`Log.write(${$show(level)}, ${$show(size)})`);
  }

  flush(): void {
    console.log("Log.flush()");
  }
}
