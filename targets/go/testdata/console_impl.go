// The check's implementation of Console (notebook: targets/go): it records each
// call as the reference does, Console.print((x = 0, y = 0)).
package main

import (
	"fmt"

	"check/generated"
)

type ConsoleImpl struct{}

func (ConsoleImpl) Print(value any) { fmt.Println("Console.print(" + generated.Show(value) + ")") }
