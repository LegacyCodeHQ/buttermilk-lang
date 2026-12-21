package main

import (
	"os"
	"path/filepath"
	"testing"
)

func TestCheckFunction(t *testing.T) {
	const expected = "func Select(left Count, right Count) Result {\nif left < right { return Yes{} }\nreturn No{}\n}"
	for _, tt := range []struct {
		name, source string
		ok           bool
	}{
		{"formatting", "func Select( left Count, right Count ) Result {\n// The guard.\nif left<right {\nreturn Yes{}\n}\nreturn No{} }", true},
		{"swapped operands", "func Select(left Count, right Count) Result {\nif right < left { return Yes{} }\nreturn No{} }", false},
		{"wrong return", "func Select(left Count, right Count) Result {\nif left < right { return No{} }\nreturn No{} }", false},
		{"only in a comment", "/*\n" + expected + "\n*/", false},
	} {
		t.Run(tt.name, func(t *testing.T) {
			dir := t.TempDir()
			if err := os.WriteFile(filepath.Join(dir, "example.go"), []byte("package generated\n"+tt.source), 0o644); err != nil {
				t.Fatal(err)
			}
			err := check(dir, []reference{{File: "example.go", Name: "Select", Source: expected}})
			if (err == nil) != tt.ok {
				t.Fatalf("check returned %v; want success %t", err, tt.ok)
			}
		})
	}
}

func TestCheckMethodUsesDeclaredReceiver(t *testing.T) {
	const expected = "func (timestamp UnixSeconds) UtcDay() int { return 1 }"
	const other = "func (timestamp OtherTime) UtcDay() int { return 1 }"
	path := filepath.Join(t.TempDir(), "example.go")
	ref := reference{File: filepath.Base(path), Name: "UtcDay", Receiver: "UnixSeconds", Source: expected}
	if err := os.WriteFile(path, []byte("package generated\n"+other+"\n"+expected), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := check(filepath.Dir(path), []reference{ref}); err != nil {
		t.Fatalf("check could not find the method on its receiver: %v", err)
	}
	if err := os.WriteFile(path, []byte("package generated\n"+other), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := check(filepath.Dir(path), []reference{ref}); err == nil {
		t.Fatal("check accepted a method on a different receiver")
	}
}
