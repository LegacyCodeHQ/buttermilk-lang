// The check's implementation of Log (notebook: targets/go): it records each call as
// the reference does, Log.write(warn, 12).
package main

import "fmt"

type LogImpl struct{}

func (LogImpl) Write(level Level, size any) {
	fmt.Println("Log.write(" + show(level) + ", " + show(size) + ")")
}

func (LogImpl) Flush() { fmt.Println("Log.flush()") }
