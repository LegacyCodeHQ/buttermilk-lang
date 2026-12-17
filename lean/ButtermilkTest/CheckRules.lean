import Buttermilk
import ButtermilkTest.Rules

/-!
# Checking types with parts, choices and values

T2, T5–T11 and V1–V5 (notebook: reference/types and reference/values). The parser
does not read this syntax yet, so each case is written as the AST it would give.
-/

namespace ButtermilkTest.CheckRules

open Buttermilk

def at₀ : Position := ⟨1, 1⟩
def n (text : String) : Name := ⟨text, at₀⟩

def ty (name : String) (body : TypeBody) : Decl := .type { name := n name, body }
def stored (representation : String) : TypeBody := .stored (n representation)
def partList (parts : List (String × String)) : List PartDecl :=
  parts.map fun (name, type) => { name := n name, type := n type }
def withParts (parts : List (String × String)) : TypeBody := .parts (partList parts)
def withChoices (choices : List (String × List (String × String))) : TypeBody :=
  .choices (choices.map fun (tag, parts) => { tag := n tag, parts := partList parts })

def val (name type : String) (value : Value) : Decl :=
  .value { name := n name, type := n type, value }
def num (text : String) : Value := .number text at₀
def fields (fs : List (String × Value)) : Value :=
  .parts (fs.map fun (name, value) => (n name, value)) at₀
def tag (name : String) (fs : List (String × Value) := []) : Value :=
  .tag (n name) (fs.map fun (part, value) => (n part, value))

/-- The IDs of the errors the checker gives, in order. -/
def ids (decls : List Decl) : List ErrorId := (ruleErrors { decls }).map (·.id)

def meters : Decl := ty "Meters" (stored "int")
def point : Decl := ty "Point" (withParts [("x", "Meters"), ("y", "Meters")])
def shape : Decl := ty "Shape" (withChoices [("circle", [("radius", "Meters")]), ("square", [("side", "Meters")])])
def light : Decl := ty "Light" (withChoices [("on", []), ("off", [])])
def path : Decl := ty "Path" (withChoices [("step", [("distance", "Meters"), ("rest", "Path")]), ("end", [])])

-- A valid file: parts, choices, a recursive type that ends, and values of each.
#guard ids [meters, point, shape, light, path,
  val "origin" "Point" (fields [("x", num "0"), ("y", num "0")]),
  val "s" "Shape" (tag "circle" [("radius", num "5")]),
  val "l" "Light" (tag "on"),
  val "walk" "Path" (tag "step" [("distance", num "3"), ("rest", tag "end")])] == []

-- Declarations may come in any order.
#guard ids [val "origin" "Point" (fields [("x", num "0"), ("y", num "0")]), point, meters] == []

-- T2: a part whose type is a primitive.
#guard ids [ty "Point" (withParts [("x", "int")])] == [.T2]
-- T10: a part whose type is not declared.
#guard ids [ty "Point" (withParts [("x", "Kelvin")])] == [.T10]
-- T5: two parts with the same name.
#guard ids [meters, ty "Point" (withParts [("x", "Meters"), ("x", "Meters")])] == [.T5]
-- T6: a part name starting uppercase.
#guard ids [meters, ty "Point" (withParts [("X", "Meters")])] == [.T6]

-- T7: a tag starting uppercase.
#guard ids [ty "Light" (withChoices [("On", []), ("off", [])])] == [.T7]
-- T8: two choices with the same tag.
#guard ids [ty "Light" (withChoices [("on", []), ("on", [])])] == [.T8]
-- T11: a type with one choice.
#guard ids [meters, ty "Shape" (withChoices [("circle", [("radius", "Meters")])])] == [.T11]

-- T9: types with no value that can be written, directly or through each other.
#guard ids [ty "Node" (withParts [("next", "Node")])] == [.T9]
#guard ids [ty "Loop" (withChoices [("left", [("next", "Loop")]), ("right", [("next", "Loop")])])] == [.T9]
#guard ids [ty "A" (withParts [("b", "B")]), ty "B" (withParts [("a", "A")])] == [.T9, .T9]
-- A type whose part has no value cannot be written either.
#guard ids [ty "Node" (withParts [("next", "Node")]), ty "Box" (withParts [("node", "Node")])] == [.T9, .T9]

-- V1: a value name starting uppercase.
#guard ids [meters, val "Room" "Meters" (num "25")] == [.V1]
-- V2: two values with the same name.
#guard ids [meters, val "room" "Meters" (num "25"), val "room" "Meters" (num "30")] == [.V2]
-- V4: a value whose type is not declared.
#guard ids [val "room" "Kelvin" (num "25")] == [.V4]
-- T2: a value whose type is a primitive.
#guard ids [val "room" "int" (num "25")] == [.T2]

-- V3: parts missing, out of order, or not declared.
#guard ids [meters, point, val "p" "Point" (fields [("x", num "0")])] == [.V3]
#guard ids [meters, point, val "p" "Point" (fields [("y", num "0"), ("x", num "3")])] == [.V3]
#guard ids [meters, point, val "p" "Point" (fields [("x", num "0"), ("y", num "0"), ("z", num "1")])] == [.V3]
-- V3: a tag fs without its parts, or with parts it does not have.
#guard ids [meters, shape, val "s" "Shape" (tag "circle")] == [.V3]
#guard ids [light, val "l" "Light" (tag "on" [("x", num "1")])] == [.V3]

-- V5: a number out of range, or not a number.
#guard ids [meters, val "room" "Meters" (num "2147483648")] == [.V5]
#guard ids [meters, val "room" "Meters" (num "2147483647")] == []
#guard ids [meters, val "room" "Meters" (num "-2147483648")] == []
#guard ids [meters, val "room" "Meters" (num "-2147483649")] == [.V5]
-- V5: the wrong shape.
#guard ids [meters, point, val "p" "Point" (num "3")] == [.V5]
#guard ids [meters, val "room" "Meters" (fields [("x", num "3")])] == [.V5]
#guard ids [meters, point, val "p" "Point" (tag "on")] == [.V5]
-- V5: a tag the type does not have.
#guard ids [light, val "l" "Light" (tag "dim")] == [.V5]
-- V5: inside parts, at any depth.
#guard ids [meters, point, val "p" "Point" (fields [("x", num "0"), ("y", num "2147483648")])] == [.V5]
#guard ids [meters, path,
  val "walk" "Path" (tag "step" [("distance", num "3"), ("rest", tag "dim")])] == [.V5]

-- The order within a type: what it is stored as, then its name, then a repeat.
#guard ids [meters, ty "point" (withParts [("X", "Meters")]), ty "point" (withParts [("x", "Meters")])] ==
  [.T6, .T3, .T3, .T4]
-- The order within a value: its value, then its name, then a repeat.
#guard ids [meters, val "Room" "Meters" (num "2147483648"), val "Room" "Meters" (num "1")] ==
  [.V5, .V1, .V1, .V2]

end ButtermilkTest.CheckRules
