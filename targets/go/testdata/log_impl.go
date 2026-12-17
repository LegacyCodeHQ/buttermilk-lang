// The check's implementation of Log (notebook: targets/go): it records each call as
// the reference does, Log.write(warn, 12).
package main

import (
	"fmt"

	"check/generated"
)

type LogImpl struct{}

func (LogImpl) Write(level generated.Level, size any) {
	fmt.Println("Log.write(" + generated.Show(level) + ", " + generated.Show(size) + ")")
}

func (LogImpl) Flush() { fmt.Println("Log.flush()") }
