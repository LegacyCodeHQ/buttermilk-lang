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

private def replacement := include_str "../../targets/conformance/examples/map_replace_item.bm"

#guard (checked replacement).exit == 0
#guard (checked (replacement.replace "replaceItem(index, edition" "replaceItem(index, \"another\"")).stderr.startsWith "error[F5]"
private def differentReceiver := replacement
  |>.replace "current: JobId, next: JobId): Change" "current: JobId, next: JobId, other: DownloadIndex): Change"
  |>.replace "replaceItem(index, edition" "replaceItem(other, edition"
  |>.replace "index.changeJob(edition, current, next)" "index.changeJob(edition, current, next, index)"

#guard (checked differentReceiver).stderr.startsWith "error[F5]"

#guard (checked (replacement.replace "    noMatch => missing"
  "    noMatch => replaced(downloads = replaceItem(index, edition, (job = next)))")).stderr.startsWith "error[F5]"
#guard (checked (replacement ++ r#"
entry fn unchecked(index: DownloadIndex, edition: EditionId, job: JobId): DownloadIndex {
  return replaceItem(index, edition, (job = job))
}
"#)).stderr.startsWith "error[F5]"

#guard match parseProgram replacement with
  | .ok file =>
    (IR.runTestsIR (IR.lowerSource "map_replace_item.bm" file)).map (fun (_, trace) => trace.bind List.getLast?) ==
      [some "  returns found(download = (job = \"new\"))",
       some "  returns found(download = (job = \"other\"))",
       some "  returns found(download = (job = \"current\"))",
       some "  returns absent"]
  | .error _ => false

private def deletion := include_str "../../targets/conformance/examples/map_remove_item.bm"

#guard (checked deletion).exit == 0
#guard (checked (deletion.replace "removeItem(index, edition)" "removeItem(index, \"sleep\")")).stderr.startsWith "error[F5]"
#guard (checked (deletion.replace "noMatch => missing"
  "noMatch => deleted(downloads = removeItem(index, edition), job = \"old\")")).stderr.startsWith "error[F5]"
private def deletionFromOtherMap := deletion
  |>.replace "delete(edition: EditionId): Deletion" "delete(edition: EditionId, other: DownloadIndex): Deletion"
  |>.replace "removeItem(index, edition)" "removeItem(other, edition)"
  |>.replace "index.delete(edition)" "index.delete(edition, index)"

#guard (checked deletionFromOtherMap).stderr.startsWith "error[F5]"

#guard (checked (deletion ++ r#"
entry fn unchecked(index: DownloadIndex, edition: EditionId): DownloadIndex {
  return removeItem(index, edition)
}
"#)).stderr.startsWith "error[F5]"

#guard match parseProgram deletion with
  | .ok file =>
    (IR.runTestsIR (IR.lowerSource "map_remove_item.bm" file)).map (fun (_, trace) => trace.bind List.getLast?) ==
      [some "  returns deleted(downloads = [], job = \"old\")",
       some "  returns deleted(downloads = [(key = \"sleep\", value = (job = \"current\"))], job = \"old\")",
       some "  returns missing"]
  | .error _ => false

end ButtermilkTest.MapLookup
