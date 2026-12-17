// The check's implementation of `Console` (notebook: targets/typescript): it records
// each call as the reference does, Console.print((x = 0, y = 0)).
import { $show, type Console } from "../generated/buttermilk.ts";

export class ConsoleImpl implements Console {
  print(value: unknown): void {
    console.log(`Console.print(${$show(value)})`);
  }
}
