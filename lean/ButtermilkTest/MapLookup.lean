import ButtermilkText.Command

namespace ButtermilkTest.MapLookup

open Buttermilk ButtermilkText

private def source := include_str "../../targets/conformance/examples/map_lookup.bm"

private def checked (text : String) := checkCommand "map_lookup.bm" text

#guard (checked source).exit == 0
#guard (checked (source.replace "key = \"sleep\"" "key = \"breath\"")).stderr.startsWith "error[L11]"
#guard (checked (source.replace "op EditionId: ==" "")).stderr.startsWith "error[O4]"
#guard (checked (source.replace "map<EditionId, Download>" "list<Download>")).exit != 0
#guard (checked (source ++ r#"
entry fn scan(index: DownloadIndex): DownloadLookup {
  return for item in index with found = noLocalCopy {
    found
  }
}
"#)).exit != 0

#guard match parseProgram source with
  | .ok file =>
    (IR.runTestsIR (IR.lowerSource "map_lookup.bm" file)).map (fun (_, trace) => trace.bind List.getLast?) ==
      [some "  returns noLocalCopy", some "  returns noLocalCopy",
       some "  returns localCopy(download = (job = \"first\"))",
       some "  returns localCopy(download = (job = \"first\"))"]
  | .error _ => false

private def addition := include_str "../../targets/conformance/examples/map_add_item.bm"

#guard (checked addition).exit == 0
#guard (checked (addition.replace "addItem(index, edition, (job = job))" "addItem(index, edition, edition)")).exit != 0
#guard (checked (addition.replace "import std.maps { addItem, getItem }"
  "import std.maps { getItem }\nimport std.sets { addItem }")).stderr.startsWith "error[F5]"

#guard match parseProgram addition with
  | .ok file =>
    (IR.runTestsIR (IR.lowerSource "map_add_item.bm" file)).map (fun (_, trace) => trace.bind List.getLast?) ==
      [some "  returns queued(index = [(key = \"breath\", value = (job = \"first\"))])",
       some "  returns found(download = (job = \"first\"))",
       some "  returns alreadyTracked",
       some "  returns found(download = (job = \"first\"))"]
  | .error _ => false

end ButtermilkTest.MapLookup
