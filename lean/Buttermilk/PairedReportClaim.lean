import Buttermilk.KeyedReplay
import Buttermilk.SuffixReport
import Buttermilk.RankedRecordDrain

/-! Prove the exact waiting-list remainder from the ordered report of a
certified transfer fold. -/

namespace Buttermilk.Verification.PairedReportClaim

open RelationalGuards (Path pathOf)
open RankedRecordDrain (Env reads readArgs readArgs_sound)
open ProjectedValue (site copiedPath)

private theorem readsBound {env : Env} :
    ∀ {paths : List Path} {args : List Result}, reads paths env = some args →
    ∀ path ∈ paths, (env.lookup path.root).isSome = true := by
  intro paths
  induction paths with
  | nil => simp
  | cons head tail ih =>
    intro args found path member
    simp only [reads] at found
    obtain ⟨value, headRead, remaining⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨values, tailRead, _⟩ := Option.map_eq_some_iff.mp remaining
    rcases List.mem_cons.mp member with rfl | member
    · obtain ⟨base, bound, _⟩ := Option.bind_eq_some_iff.mp headRead
      simp [bound]
    · exact ih tailRead path member

private structure Call (file : File) (type : String) (value : Value) where
  fn : FnDecl
  paths : List Path
  observes : ∀ {env result}, (∀ path ∈ paths, (env.lookup path.root).isSome = true) →
    SourceEvaluates file true env value type result →
    ∃ args, reads paths env = some args ∧
      SourceEvaluatesBody file true (bindParams fn.params args) fn.steps fn.returnValue fn.result.text result

private theorem Call.invoke {file : File} {type : String} {value : Value} (called : Call file type value)
    {env : Env} {args : List Result} {result : Result}
    (bound : reads called.paths env = some args)
    (run : SourceEvaluates file true env value type result) :
    SourceEvaluatesBody file true (bindParams called.fn.params args)
      called.fn.steps called.fn.returnValue called.fn.result.text result := by
  obtain ⟨actual, values, invoked⟩ := called.observes (readsBound bound) run
  rw [bound, Option.some.injEq] at values
  exact values ▸ invoked

private def call (file : File) (type : String) : (value : Value) → Option (Call file type value)
  | .call name written => do
    let found ← (file.fnNamed? name.text).attach
    let paths ← written.mapM pathOf
    if ok : readArgs file (found.val.params.map (·.type.text)) written paths = true then
      some ⟨found.val, paths, fun bound run => by
        cases run with
        | call named args body =>
          rw [found.property] at named
          cases named
          exact ⟨_, readArgs_sound ok bound args, body⟩⟩
    else none
  | _ => none

private def PromotionSound (file : File) (fn : FnDecl) (before : List String)
    (waiting report : List Name) (key : Name) (confirmedIn : List String) : Prop :=
  ∀ {calendar context result : Result} {initial : TransferFrame.Lanes},
    ListOK file → NoStoredDefinedOps file →
    calendar.project (Path.mk "" before).names = some (.list initial.waiting) →
    calendar.project (Path.mk "" confirmedIn).names = some (.list initial.confirmed) →
    SourceEvaluatesBody file true (bindParams fn.params [calendar, context]) fn.steps fn.returnValue fn.result.text result →
    ∃ ids, result.project report = some (.list ids) ∧
      result.project waiting = some (.list (TransferFrame.removeReported key initial.waiting ids))

private theorem promotion_sound {file : File} {fn : FnDecl} {before : List String}
    {waiting report : List Name} {key : Name} {calendarParam contextParam : ParamDecl}
    {drained ty : Name} {drainExpr : Value} {reportSite : ProjectedValue.Site}
    {transfer : RankedRecordDrain.TransferPlan} {rankOut : List String}
    {drainCall : Call file ty.text drainExpr} {reportCall : Call file reportSite.type reportSite.value}
    {claim : Claim} {source : Path}
    (params : fn.params = [calendarParam, contextParam])
    (steps : fn.steps = [.bind drained ty drainExpr])
    (separate : calendarParam.name.text ≠ contextParam.name.text)
    (fresh : drained.text ≠ calendarParam.name.text)
    (drainPaths : drainCall.paths = [⟨calendarParam.name.text, []⟩, ⟨contextParam.name.text, []⟩])
    (inputPath : source.parts = before)
    (sourceRoot : drainCall.fn.params.head?.map (·.name.text) = some source.root)
    (checked : RankedRecordDrain.proves_transfer_frame file drainCall.fn claim transfer = true)
    (paths : RankedRecordDrain.transferPaths file drainCall.fn claim = some (source, rankOut))
    (waitingCopied : copiedPath file fn.result.text fn.returnValue waiting = some ⟨drained.text, rankOut⟩)
    (reportLocated : site file report fn.result.text fn.returnValue = some reportSite)
    (reportDirect : reportSite.remaining = [])
    (reportPaths : reportCall.paths =
      [⟨calendarParam.name.text, transfer.originalConfirmed⟩, ⟨drained.text, transfer.confirmed⟩])
    (reports : SuffixReport.checks file reportCall.fn key = true)
    (sameKey : transfer.key = key) :
    PromotionSound file fn before waiting report key transfer.originalConfirmed := by
  intro calendar context result initial listOK nsd oldWaiting oldConfirmed run
  have initialEnv : bindParams fn.params [calendar, context] =
      [(calendarParam.name.text, calendar), (contextParam.name.text, context)] := by simp [params, bindParams]
  rw [steps, initialEnv] at run
  cases run with
  | bind performs finish =>
    rename_i drainedValue
    have drainArgs : reads drainCall.paths [(calendarParam.name.text, calendar), (contextParam.name.text, context)] =
        some [calendar, context] := by
      simp [drainPaths, reads, Path.read, Path.names, Result.project, List.lookup_cons,
        beq_eq_false_iff_ne.mpr separate.symm]
    have drainedRun := drainCall.invoke drainArgs performs
    have drainInput (parts : List String) (rows : List Result)
        (found : calendar.project (Path.mk "" parts).names = some (.list rows)) :
        (Path.mk source.root parts).read (bindParams drainCall.fn.params [calendar, context]) = some (.list rows) := by
      -- The input ranking path always comes from the first parameter of the drain.
      cases params : drainCall.fn.params with
      | nil => simp [params] at sourceRoot
      | cons first rest =>
        simp only [params, List.head?_cons, Option.map_some, Option.some.injEq] at sourceRoot
        simpa [Path.read, params, sourceRoot, bindParams, Path.names] using found
    have waitingRead : source.read (bindParams drainCall.fn.params [calendar, context]) = some (.list initial.waiting) := by
      have same : Path.mk source.root before = source := by cases source; simp_all
      rw [← same]
      exact drainInput before initial.waiting oldWaiting
    obtain ⟨final, entries, afterConfirmed, afterWaiting, frame⟩ :=
      RankedRecordDrain.proves_transfer_frame_at listOK nsd rfl checked paths waitingRead
        (drainInput transfer.originalConfirmed initial.confirmed oldConfirmed) drainedRun
    cases finish with
    | ret returned =>
      have copied := ProjectedValue.copiedPath_sound waitingCopied (by simp) returned
      obtain ⟨reportValue, produced, projected⟩ := ProjectedValue.site_sound reportLocated returned
      have reportArgs : reads reportCall.paths
          ((drained.text, drainedValue) :: (calendarParam.name.text, calendar) :: (contextParam.name.text, context) :: []) =
          some [.list initial.confirmed, .list final.confirmed] := by
        rw [reportPaths]
        simp only [Path.names] at oldConfirmed afterConfirmed
        simp only [reads, Path.read, Path.names, List.lookup_cons, beq_eq_false_iff_ne.mpr fresh.symm,
          beq_self_eq_true, Option.bind_some, oldConfirmed, afterConfirmed, Option.map_some]
      obtain ⟨ids, reportOut, exactIds⟩ := SuffixReport.checks_sound reports nsd (reportCall.invoke reportArgs produced)
      have finalQueue := frame.waiting_from_report (by simpa [sameKey] using exactIds)
      refine ⟨ids, by simpa [reportDirect, Result.project, reportOut] using projected, ?_⟩
      rw [copied, ← sameKey, ← finalQueue]
      simpa [Path.read, Path.names, List.lookup_cons] using afterWaiting

private def promotion (file : File) (fn : FnDecl) (before : List String)
    (waiting report : List Name) (key : Name) :
    Option { confirmedIn : List String // PromotionSound file fn before waiting report key confirmedIn } :=
  match params : fn.params, steps : fn.steps with
  | [calendar, context], [.bind drained ty drainExpr] => do
    let drainCall ← call file ty.text drainExpr
    let reportSite ← (site file report fn.result.text fn.returnValue).attach
    let reportCall ← call file reportSite.val.type reportSite.val.value
    let [confirmedIn, confirmedOut] := reportCall.paths | none
    let transfer : RankedRecordDrain.TransferPlan := ⟨confirmedOut.parts, key, confirmedIn.parts⟩
    let claim ← drainCall.fn.claims.find? fun claim => RankedRecordDrain.proves_transfer_frame file drainCall.fn claim transfer
    let (source, rankOut) ← RankedRecordDrain.transferPaths file drainCall.fn claim
    if ok : calendar.name.text ≠ context.name.text ∧ drained.text ≠ calendar.name.text ∧
        drainCall.paths = [⟨calendar.name.text, []⟩, ⟨context.name.text, []⟩] ∧ source.parts = before ∧
        drainCall.fn.params.head?.map (·.name.text) = some source.root ∧
        RankedRecordDrain.proves_transfer_frame file drainCall.fn claim transfer = true ∧
        RankedRecordDrain.transferPaths file drainCall.fn claim = some (source, rankOut) ∧
        copiedPath file fn.result.text fn.returnValue waiting = some ⟨drained.text, rankOut⟩ ∧
        reportSite.val.remaining = [] ∧ reportCall.paths =
          [⟨calendar.name.text, transfer.originalConfirmed⟩, ⟨drained.text, transfer.confirmed⟩] ∧
        SuffixReport.checks file reportCall.fn key = true then
      let ⟨separate, fresh, args, input, root, proved, paths, copied, direct, reads, suffix⟩ := ok
      some ⟨transfer.originalConfirmed, promotion_sound params steps separate fresh args input root proved paths copied
        reportSite.property direct reads suffix rfl⟩
    else none
  | _, _ => none

private def PreparationSound (file : File) (fn : FnDecl) (waiting confirmed : List String) : Prop :=
  ∀ {calendar needle result : Result} {initial : TransferFrame.Lanes},
    calendar.project (Path.mk "" waiting).names = some (.list initial.waiting) →
    calendar.project (Path.mk "" confirmed).names = some (.list initial.confirmed) →
    SourceEvaluatesBody file true (bindParams fn.params [calendar, needle]) fn.steps fn.returnValue fn.result.text result →
    ∃ rows, result.project (Path.mk "" waiting).names = some (.list initial.waiting) ∧
      result.project (Path.mk "" confirmed).names = some (.list rows)

private theorem preparation_sound {file : File} {fn : FnDecl} {waiting confirmed : List String}
    {calendarParam needleParam : ParamDecl} {target : ProjectedValue.Site}
    {field : Name} {effect : KeyedListEdit.Effect}
    (params : fn.params = [calendarParam, needleParam]) (empty : fn.steps = [])
    (apart : calendarParam.name.text ≠ needleParam.name.text)
    (copies : copiedPath file fn.result.text fn.returnValue (Path.mk "" waiting).names =
      some ⟨calendarParam.name.text, waiting⟩)
    (visible : site file (Path.mk "" confirmed).names fn.result.text fn.returnValue = some target)
    (direct : target.remaining = [])
    (edits : effect.Exact file field target.value target.type)
    (erase : effect.erased = true)
    (input : effect.input = ⟨calendarParam.name.text, confirmed⟩)
    (needle : effect.key = ⟨needleParam.name.text, []⟩) :
    PreparationSound file fn waiting confirmed := by
  intro calendar id result initial oldWaiting oldConfirmed run
  rw [empty, params] at run
  cases run with
  | ret returned =>
    have copied := ProjectedValue.copiedPath_sound copies (by simp [bindParams]) returned
    obtain ⟨confirmedAfter, evaluated, read⟩ := ProjectedValue.site_sound visible returned
    have changed := edits _ _ initial.confirmed
      (by simp [needle, bindParams, List.lookup_cons, beq_eq_false_iff_ne.mpr apart.symm])
      (by simpa [input, Path.read, Path.names, bindParams] using oldConfirmed) evaluated
    simp only [erase, ↓reduceIte] at changed
    obtain ⟨_, _, exactQueue⟩ := changed
    refine ⟨_, ?_, by simpa [direct, Result.project, exactQueue] using read⟩
    simp only [Path.read, bindParams, List.lookup_cons, beq_self_eq_true, Option.bind_some] at copied
    exact copied.trans oldWaiting

private def preparation (file : File) (fn : FnDecl) (waiting confirmed : List String) (field : Name) :
    Option { _marker : Unit // PreparationSound file fn waiting confirmed } :=
  match params : fn.params, empty : fn.steps with
  | [calendar, needle], [] => do
    let target ← (site file (Path.mk "" confirmed).names fn.result.text fn.returnValue).attach
    let erase ← KeyedListEdit.certifyExact file field target.val.type target.val.value
    if ok : calendar.name.text ≠ needle.name.text ∧
        copiedPath file fn.result.text fn.returnValue (Path.mk "" waiting).names =
          some ⟨calendar.name.text, waiting⟩ ∧ target.val.remaining = [] ∧ erase.val.erased = true ∧
        erase.val.input = ⟨calendar.name.text, confirmed⟩ ∧ erase.val.key = ⟨needle.name.text, []⟩ then
      let ⟨apart, copied, direct, erased, source, key⟩ := ok
      some ⟨(), preparation_sound params empty apart copied target.property direct erase.property erased source key⟩
    else none
  | _, _ => none

private theorem listShape {file : File} {type element : String} {r : Result}
    (listed : file.listItem? type = some element) (shape : HasShape file r type) :
    ∃ xs, r = .list xs := by
  obtain ⟨decl, item, nonEmpty, named, body, same⟩ := File.listItem_some listed
  cases shape with
  | list => exact ⟨_, rfl⟩
  | range found _ _ _ => cases decl; simp_all [File.rangeItem?]
  | number found declared _ | decimal found declared _ | text found declared _ | parts found declared _ | tag found declared _ _ =>
    rw [named] at found
    cases found
    simp [body] at declared

private def listAt (file : File) (type : String) (parts : List String) : Bool :=
  (followParts file type (Path.mk "" parts).names).any (fun ty => (file.listItem? ty).isSome)

private theorem readsList {file : File} {type : String} {parts : List String} {r : Result}
    (listOK : ListOK file) (checked : listAt file type parts = true) (shape : HasShape file r type) :
    ∃ rows, r.project (Path.mk "" parts).names = some (.list rows) := by
  obtain ⟨ty, found, listed⟩ := (Option.any_eq_true ..).mp checked
  obtain ⟨value, projected, shaped⟩ := project_shape file listOK _ r type ty shape found
  obtain ⟨item, itemType⟩ := Option.isSome_iff_exists.mp listed
  obtain ⟨rows, rfl⟩ := listShape itemType shaped
  exact ⟨rows, projected⟩

private theorem twoRead {paths : List Path} {env : Env} {first second : Path}
    {args : List Result} {input : Result}
    (position : paths = [first, second]) (read : first.read env = some input)
    (observed : reads paths env = some args) : ∃ v, args = [input, v] := by
  rw [position] at observed
  cases found : second.read env with
  | none => simp [reads, read, found] at observed
  | some value =>
    simp [reads, read, found] at observed
    exact ⟨value, observed.symm⟩

private def Sound (file : File) (fn : FnDecl) (claim : Claim) : Prop :=
  ∀ {args result}, ListOK file → NoStoredDefinedOps file → ShapeArgs file args fn.params →
    (conditionValue file (("result", result) :: bindParams fn.params args) claim.holds).isSome = true →
    SourceEvaluatesBody file true (bindParams fn.params args) fn.steps fn.returnValue fn.result.text result →
    claim.each = none ∧ expressionTrue file (("result", result) :: bindParams fn.params args) claim = true

/-- Once the report and waiting output have been identified, the claim's
replay must read the same original queue and the same returned report. -/
private theorem replay_equality {file : File} {inputs : Env} {result : Result}
    {root helper key : Name} {waiting : List Name} {rhs : List Value} {queuePath reportPath : Path}
    {queue ids : List Result} {replay : Call file "" (.call helper rhs)}
    (rootName : root.text = "result")
    (waitingOut : result.project waiting = some (.list (TransferFrame.removeReported key queue ids)))
    (queueRead : queuePath.read (("result", result) :: inputs) = some (.list queue))
    (reportRead : reportPath.read (("result", result) :: inputs) = some (.list ids))
    (replayReads : replay.paths = [queuePath, reportPath])
    (checked : KeyedReplay.checks file replay.fn key = true)
    (answered : (conditionValue file (("result", result) :: inputs)
      (.compare (.path root waiting) .eq (.call helper rhs))).isSome = true) :
    conditionValue file (("result", result) :: inputs)
      (.compare (.path root waiting) .eq (.call helper rhs)) = some true := by
  let env := ("result", result) :: inputs
  have leftValue : claimValue file env (.path root waiting) =
      some (.other (.list (TransferFrame.removeReported key queue ids))) := by
    simp [env, claimValue, rootName, waitingOut, ClaimValue.ofResult]
  change (conditionValue file env (.compare (.path root waiting) .eq (.call helper rhs))).isSome = true at answered
  change conditionValue file env (.compare (.path root waiting) .eq (.call helper rhs)) = some true
  cases answer : evalSourceValue file true claimFuel env (.call helper rhs) "" with
  | none => simp [conditionValue, leftValue, claimValue, answer] at answered
  | some output =>
    have readReplay : reads replay.paths env = some [.list queue, .list ids] := by
      simp [env, replayReads, reads, queueRead, reportRead]
    have replayed := replay.invoke readReplay (evalSourceValue_sound file true claimFuel env _ _ _ answer)
    have exactOutput := KeyedReplay.checks_sound checked replayed
    simp [conditionValue, leftValue, claimValue, answer, exactOutput, ClaimValue.ofResult, compareClaim]

private theorem cancel_sound {file : File} {fn : FnDecl} {claim : Claim}
    {waiting report : List Name} {before confirmed : List String} {key : Name}
    {calendarParam contextParam : ParamDecl} {remaining ty : Name} {prepareExpr : Value}
    {prep : Call file ty.text prepareExpr} {promote : Call file fn.result.text fn.returnValue}
    {replayName : Name} {rhs : List Value}
    {replay : Call file "" (.call replayName rhs)} {needle item : Path}
    (params : fn.params = [calendarParam, contextParam])
    (steps : fn.steps = [.bind remaining ty prepareExpr])
    (each : claim.each = none) (given : claim.given = none)
    (holds : ∃ root, root.text = "result" ∧ claim.holds = .compare (.path root waiting) .eq (.call replayName rhs))
    (apart : calendarParam.name.text ≠ contextParam.name.text)
    (remainingFresh : remaining.text ≠ contextParam.name.text)
    (notResult : calendarParam.name.text ≠ "result")
    (prepareReads : prep.paths = [⟨calendarParam.name.text, []⟩, needle])
    (needleRoot : needle.root = contextParam.name.text)
    (promoteReads : promote.paths = [⟨remaining.text, []⟩, item])
    (itemRoot : item.root = contextParam.name.text)
    (replayReads : replay.paths = [⟨calendarParam.name.text, before⟩, ⟨"result", report.map Name.text⟩])
    (waitingList : listAt file calendarParam.type.text before = true)
    (confirmedList : listAt file calendarParam.type.text confirmed = true)
    (prepareChecked : PreparationSound file prep.fn before confirmed)
    (promoteChecked : PromotionSound file promote.fn before waiting report key confirmed)
    (replayChecked : KeyedReplay.checks file replay.fn key = true) :
    Sound file fn claim := by
  intro args result listOK nsd shapes answered run
  rw [params] at shapes
  cases shapes with
  | cons calendarShape rest =>
    cases rest with
    | cons contextShape done =>
      cases done
      rename_i calendar cancelled
      let inputs := [(calendarParam.name.text, calendar), (contextParam.name.text, cancelled)]
      have inputEnv : bindParams fn.params [calendar, cancelled] = inputs := by simp [params, bindParams, inputs]
      obtain ⟨oldWaiting, readWaiting⟩ := readsList listOK waitingList calendarShape
      obtain ⟨oldConfirmed, readConfirmed⟩ := readsList listOK confirmedList calendarShape
      let initial : TransferFrame.Lanes := ⟨oldConfirmed, oldWaiting⟩
      rw [inputEnv, steps] at run
      cases run with
      | bind preparing returning =>
        rename_i preparedCalendar
        obtain ⟨prepareArgs, argsRead, prepared⟩ := prep.observes (fun path member => by
          rw [prepareReads] at member
          rcases List.mem_cons.mp member with rfl | member
          · simp [inputs]
          · simp only [List.mem_singleton] at member
            subst path
            simp [needleRoot, inputs, List.lookup_cons, beq_eq_false_iff_ne.mpr apart.symm]) preparing
        have oldPath : (Path.mk calendarParam.name.text []).read inputs = some calendar := by
          simp [inputs, Path.read, Path.names, Result.project]
        obtain ⟨keyValue, rfl⟩ := twoRead prepareReads oldPath argsRead
        obtain ⟨kept, preparedWaiting, preparedConfirmed⟩ :=
          prepareChecked (initial := initial) readWaiting readConfirmed prepared
        cases returning with
        | ret promoted =>
          obtain ⟨promoteArgs, promoteRead, executed⟩ := promote.observes (fun path member => by
            rw [promoteReads] at member
            rcases List.mem_cons.mp member with rfl | member
            · simp
            · simp only [List.mem_singleton] at member
              subst path
              simp [itemRoot, inputs, List.lookup_cons, beq_eq_false_iff_ne.mpr apart.symm,
                beq_eq_false_iff_ne.mpr remainingFresh.symm]) promoted
          have remainingPath : (Path.mk remaining.text []).read ((remaining.text, preparedCalendar) :: inputs) =
              some preparedCalendar := by
            simp [Path.read, Path.names, Result.project]
          obtain ⟨context, rfl⟩ := twoRead promoteReads remainingPath promoteRead
          obtain ⟨reported, reportedAt, exactWaiting⟩ :=
            promoteChecked (initial := ⟨kept, oldWaiting⟩) listOK nsd preparedWaiting preparedConfirmed executed
          obtain ⟨root, resultName, comparison⟩ := holds
          let env := ("result", result) :: inputs

          have inputQueue : (Path.mk calendarParam.name.text before).read env = some (.list oldWaiting) := by
            simpa [env, inputs, Path.read, Path.names, List.lookup_cons,
              beq_eq_false_iff_ne.mpr notResult] using readWaiting
          have outputReport : (Path.mk "result" (report.map Name.text)).read env = some (.list reported) := by
            simp only [env, Path.read, List.lookup_cons, beq_self_eq_true, Option.bind_some]
            exact (projectNames (by simp [Path.names, Function.comp_def])).trans reportedAt
          rw [inputEnv, comparison] at answered
          have exact := replay_equality resultName exactWaiting inputQueue outputReport replayReads replayChecked answered
          refine ⟨each, ?_⟩
          rw [inputEnv]
          change expressionTrue file env claim = true
          simpa [expressionTrue, given, comparison, env] using exact

private def certify (file : File) (fn : FnDecl) (claim : Claim) : Option { _token : Unit // Sound file fn claim } :=
  match params : fn.params, steps : fn.steps, each : claim.each, given : claim.given, holds : claim.holds with
  | [calendar, context], [.bind remaining ty prepare], none, none,
      .compare (.path result waiting) .eq (.call replayName rhs) => do
    let prep ← call file ty.text prepare
    let promote ← call file fn.result.text fn.returnValue
    let replay ← call file "" (.call replayName rhs)
    let [sourceQueue, resultReport] := replay.paths | none
    let [_, needle] := prep.paths | none
    let [_, item] := promote.paths | none
    let key ← KeyedReplay.keyFor file replay.fn
    let candidate ← promotion file promote.fn sourceQueue.parts waiting resultReport.names key
    let prepared ← preparation file prep.fn sourceQueue.parts candidate.val key
    if ok : result.text = "result" ∧ calendar.name.text ≠ context.name.text ∧
        remaining.text ≠ context.name.text ∧ calendar.name.text ≠ "result" ∧
        prep.paths = [⟨calendar.name.text, []⟩, needle] ∧ needle.root = context.name.text ∧
        promote.paths = [⟨remaining.text, []⟩, item] ∧ item.root = context.name.text ∧
        replay.paths = [⟨calendar.name.text, sourceQueue.parts⟩, ⟨"result", resultReport.names.map Name.text⟩] ∧
        listAt file calendar.type.text sourceQueue.parts = true ∧ listAt file calendar.type.text candidate.val = true ∧
        KeyedReplay.checks file replay.fn key = true then
      let ⟨root, apart, fresh, notResult, prepReads, needleRoot, promoteReads, itemRoot, replayReads,
        waitingType, confirmedType, replayChecked⟩ := ok
      some ⟨(), cancel_sound params steps each given ⟨result, root, holds⟩ apart fresh notResult prepReads needleRoot
        promoteReads itemRoot replayReads waitingType confirmedType prepared.property candidate.property replayChecked⟩
    else none
  | _, _, _, _, _ => none

/-- A guarantee on the chosen arm of a match over a direct parameter. -/
private def ArmSound (file : File) (fn : FnDecl) (arm : MatchArm Value) (holds : Condition) : Prop :=
  ∀ {args result}, ListOK file → NoStoredDefinedOps file → ShapeArgs file args fn.params →
    (conditionValue file (("result", result) :: bindParams fn.params args) holds).isSome = true →
    SourceEvaluatesBody file true (bindParams fn.params args) (arm.steps.getD []) arm.result fn.result.text result →
    conditionValue file (("result", result) :: bindParams fn.params args) holds = some true

private theorem lookupParameter {file : File} {args : List Result} {params : List ParamDecl}
    (shape : ShapeArgs file args params) (name : String) :
    ((bindParams params args).lookup name).isSome = params.any (·.name.text == name) := by
  induction shape with
  | nil => rfl
  | @cons a rest p ps _ _ ih =>
    by_cases named : name = p.name.text
    · simp [bindParams, named]
    · simp [bindParams, List.lookup_cons, beq_eq_false_iff_ne.mpr named,
        beq_eq_false_iff_ne.mpr (Ne.symm named), ih]

private theorem arm_sound {file : File} {fn : FnDecl} {claim : Claim}
    {arm : MatchArm Value} {subject selector tag : Name} {arms : List (MatchArm Value)} {pos : Position}
    (steps : fn.steps = [])
    (body : fn.returnValue = .matchValue subject [] arms pos)
    (each : claim.each = none)
    (guard : claim.given = some (.compare (.path selector []) .eq (.path tag [])))
    (sameSelector : selector.text = subject.text)
    (selected : arms.find? (fun a => a.tag.text == tag.text) = some arm)
    (parameter : fn.params.any (·.name.text == subject.text) = true)
    (subjectName : subject.text ≠ "result")
    (tagName : tag.text ≠ "result")
    (tagUnbound : fn.params.any (·.name.text == tag.text) = false)
    (checked : ArmSound file fn arm claim.holds) : Sound file fn claim := by
  intro args result listOK nsd shapes answered run
  let inputs := bindParams fn.params args
  let env := ("result", result) :: inputs
  have unbound : inputs.lookup tag.text = none := by
    have absent := (lookupParameter shapes tag.text).trans tagUnbound
    exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp absent)
  have present : (inputs.lookup subject.text).isSome = true := (lookupParameter shapes _).trans parameter
  rw [steps] at run
  cases run with
  | ret returned =>
    rw [body] at returned
    cases returned with
    | matchGlobal _ missing _ _ _ _ => simp [inputs, missing] at present
    | matchLocal _ read picked branch =>
      rename_i actual fields actualArm isMatch
      have guardValue : conditionValue file env (.compare (.path selector []) .eq (.path tag [])) =
          some (decide (actual = tag.text)) := by
        simp [env, inputs, conditionValue, claimValue, sameSelector, List.lookup_cons, beq_eq_false_iff_ne.mpr subjectName,
          beq_eq_false_iff_ne.mpr tagName, read, unbound, Result.project, ClaimValue.ofResult, compareClaim]
      refine ⟨each, ?_⟩
      change expressionTrue file env claim = true
      by_cases sameTag : actual = tag.text
      · subst actual
        rw [selected] at picked
        cases picked
        have holds := checked listOK nsd shapes answered branch
        change conditionValue file env claim.holds = some true at holds
        simp [expressionTrue, guard, guardValue, holds]
      · simpa [expressionTrue, guard, guardValue, sameTag] using answered

private theorem arm_copy_sound {file : File} {fn : FnDecl} {arm : MatchArm Value}
    {left right : Name} {field fields : List Name} {copied : Path}
    (steps : arm.steps.getD [] = []) (leftName : left.text = "result")
    (rightName : right.text ≠ "result")
    (parameter : fn.params.any (·.name.text == right.text) = true)
    (located : copiedPath file fn.result.text arm.result field = some copied)
    (copy : copied = ⟨right.text, fields.map Name.text⟩) :
    ArmSound file fn arm (.compare (.path left field) .eq (.path right fields)) := by
  intro args result _ _ shapes answered run
  rw [steps] at run
  cases run with
  | ret returned =>
    subst copied
    have source := (lookupParameter shapes right.text).trans parameter
    have projected := ProjectedValue.copiedPath_sound located source returned
    cases read : (bindParams fn.params args).lookup right.text with
    | none => simp [read] at source
    | some value =>
      have same : result.project field = value.project fields := by
        rw [Path.read, read, Option.bind_some] at projected
        exact projected.trans (projectNames (by simp [Path.names, Function.comp_def]))
      cases path : value.project fields with
      | none =>
        simp [conditionValue, claimValue, leftName, List.lookup_cons, beq_eq_false_iff_ne.mpr rightName,
          read, same, path] at answered
      | some part =>
        simp only [conditionValue, claimValue, leftName, List.lookup_cons, beq_self_eq_true,
          beq_eq_false_iff_ne.mpr rightName, read, same, path, Option.map_some]
        cases part <;> simp [ClaimValue.ofResult, compareClaim]

private theorem arm_empty_sound {file : File} {fn : FnDecl} {arm : MatchArm Value}
    {left : Name} {field : List Name} {pos : Position} {target : ProjectedValue.Site}
    (steps : arm.steps.getD [] = []) (leftName : left.text = "result")
    (located : site file field fn.result.text arm.result = some target)
    (empty : ∃ pos, target.value = .list [] pos) (direct : target.remaining = []) :
    ArmSound file fn arm (.compare (.path left field) .eq (.list [] pos)) := by
  intro args result _ _ _ _ run
  rw [steps] at run
  cases run with
  | ret returned =>
    obtain ⟨value, evaluated, projected⟩ := ProjectedValue.site_sound located returned
    obtain ⟨_, empty⟩ := empty
    rw [empty] at evaluated
    cases evaluated with
    | list items =>
      cases items
      simp [conditionValue, claimValue, leftName, ClaimValue.ofResult, compareClaim, projected, direct, Result.project]

private def certifyArm (file : File) (fn : FnDecl) (arm : MatchArm Value)
    (holds : Condition) : Option { _token : Unit // ArmSound file fn arm holds } := do
  if steps : arm.steps.getD [] = [] then
    match shape : holds with
    | .compare (.path left field) .eq (.path right fields) => do
      let located ← (copiedPath file fn.result.text arm.result field).attach
      if checked : left.text = "result" ∧ right.text ≠ "result" ∧
          fn.params.any (·.name.text == right.text) = true ∧
          located.val = ⟨right.text, fields.map Name.text⟩ then
        some ⟨(), shape ▸ arm_copy_sound steps checked.1 checked.2.1 checked.2.2.1 located.property checked.2.2.2⟩
      else none
    | .compare (.path left field) .eq (.list [] pos) => do
      let target ← (site file field fn.result.text arm.result).attach
      match empty : target.val.value with
      | .list [] _ =>
        if checked : left.text = "result" ∧ target.val.remaining = [] then
          some ⟨(), shape ▸ arm_empty_sound (pos := pos) steps checked.1 target.property ⟨_, empty⟩ checked.2⟩
        else none
      | _ => none
    | _ => none
  else none

private theorem arm_replay_sound {file : File} {fn : FnDecl} {arm : MatchArm Value}
    {left : Name} {waiting : List Name} {helper : Name} {rhs : List Value}
    {replay : Call file "" (.call helper rhs)} {promote : Call file fn.result.text arm.result}
    {calendar : ParamDecl} {rest : List ParamDecl} {before confirmed : List String} {report : List Name}
    {key : Name} {context : Path}
    (steps : arm.steps.getD [] = []) (params : fn.params = calendar :: rest)
    (leftName : left.text = "result") (calendarName : calendar.name.text ≠ "result")
    (promoteReads : promote.paths = [⟨calendar.name.text, []⟩, context])
    (contextBound : fn.params.any (·.name.text == context.root) = true)
    (replayReads : replay.paths = [⟨calendar.name.text, before⟩, ⟨"result", report.map Name.text⟩])
    (waitingList : listAt file calendar.type.text before = true)
    (confirmedList : listAt file calendar.type.text confirmed = true)
    (promotes : PromotionSound file promote.fn before waiting report key confirmed)
    (replays : KeyedReplay.checks file replay.fn key = true) :
    ArmSound file fn arm (.compare (.path left waiting) .eq (.call helper rhs)) := by
  intro args result listOK nsd shapes answered run
  have contextPresent := (lookupParameter shapes context.root).trans contextBound
  rw [params] at shapes
  cases shapes with
  | cons calendarShape restShapes =>
    rename_i prepared tail
    let inputs := bindParams fn.params (prepared :: tail)
    let env := ("result", result) :: inputs
    have bound : inputs.lookup calendar.name.text = some prepared := by simp [inputs, params, bindParams]
    obtain ⟨oldWaiting, readWaiting⟩ := readsList listOK waitingList calendarShape
    obtain ⟨oldConfirmed, readConfirmed⟩ := readsList listOK confirmedList calendarShape
    rw [steps] at run
    cases run with
    | ret returned =>
      obtain ⟨passed, readPassed, executed⟩ := promote.observes (fun path member => by
        rw [promoteReads] at member
        rcases List.mem_cons.mp member with rfl | member
        · simpa [inputs] using congrArg Option.isSome bound
        · simp only [List.mem_singleton] at member
          subst path
          exact contextPresent) returned
      have input : (Path.mk calendar.name.text []).read inputs = some prepared := by
        simp [Path.read, bound, Path.names, Result.project]
      obtain ⟨contextValue, rfl⟩ := twoRead promoteReads input readPassed
      obtain ⟨ids, reportOut, waitingOut⟩ := promotes (initial := ⟨oldConfirmed, oldWaiting⟩)
        listOK nsd readWaiting readConfirmed executed
      have queue : (Path.mk calendar.name.text before).read env = some (.list oldWaiting) := by
        simpa [env, Path.read, List.lookup_cons, beq_eq_false_iff_ne.mpr calendarName, bound, Path.names] using readWaiting
      have reported : (Path.mk "result" (report.map Name.text)).read env = some (.list ids) := by
        simp only [env, Path.read, List.lookup_cons, beq_self_eq_true, Option.bind_some]
        exact (projectNames (by simp [Path.names, Function.comp_def])).trans reportOut
      exact replay_equality leftName waitingOut queue reported replayReads replays answered

private def certifyReplayArm (file : File) (fn : FnDecl) (arm : MatchArm Value)
    (holds : Condition) : Option { _token : Unit // ArmSound file fn arm holds } :=
  match steps : arm.steps.getD [], params : fn.params, holds with
  | [], calendar :: _, .compare (.path left waiting) .eq (.call helper rhs) => do
    let promote ← call file fn.result.text arm.result
    let replay ← call file "" (.call helper rhs)
    let [_, context] := promote.paths | none
    let [sourceQueue, resultReport] := replay.paths | none
    let key ← KeyedReplay.keyFor file replay.fn
    let candidate ← promotion file promote.fn sourceQueue.parts waiting resultReport.names key
    if ok : left.text = "result" ∧ calendar.name.text ≠ "result" ∧
        promote.paths = [⟨calendar.name.text, []⟩, context] ∧
        fn.params.any (·.name.text == context.root) = true ∧
        replay.paths = [⟨calendar.name.text, sourceQueue.parts⟩, ⟨"result", resultReport.names.map Name.text⟩] ∧
        listAt file calendar.type.text sourceQueue.parts = true ∧ listAt file calendar.type.text candidate.val = true ∧
        KeyedReplay.checks file replay.fn key = true then
      let ⟨root, calendarName, promoteReads, contextBound, replayReads, waitingType, confirmedType, replayChecked⟩ := ok
      some ⟨(), arm_replay_sound steps params root calendarName promoteReads contextBound replayReads waitingType
        confirmedType candidate.property replayChecked⟩
    else none
  | _, _, _ => none

private def certifyMatch (file : File) (fn : FnDecl) (claim : Claim) : Option { _token : Unit // Sound file fn claim } :=
  match steps : fn.steps, body : fn.returnValue, each : claim.each, guard : claim.given with
  | [], .matchValue subject [] arms _, none, some (.compare (.path selector []) .eq (.path tag [])) => do
    let arm ← (arms.find? (fun a => a.tag.text == tag.text)).attach
    let proven ← (certifyArm file fn arm.val claim.holds).orElse fun _ => certifyReplayArm file fn arm.val claim.holds
    if checked : selector.text = subject.text ∧ fn.params.any (·.name.text == subject.text) = true ∧
        subject.text ≠ "result" ∧ tag.text ≠ "result" ∧ fn.params.any (·.name.text == tag.text) = false then
      some ⟨(), arm_sound steps body each guard checked.1 arm.property checked.2.1
        checked.2.2.1 checked.2.2.2.1 checked.2.2.2.2 proven.property⟩
    else none
  | _, _, _, _ => none

def proves (file : File) (fn : FnDecl) (claim : Claim) : Bool :=
  ((certify file fn claim).orElse fun _ => certifyMatch file fn claim).isSome

def Answers (file : File) (fn : FnDecl) (claim : Claim) (args : List Result) (result : Result) : Prop :=
  proves file fn claim = true →
    (conditionValue file (("result", result) :: bindParams fn.params args) claim.holds).isSome = true

theorem proves_sound {file : File} {fn : FnDecl} {claim : Claim} {args : List Result} {result : Result}
    (listOK : ListOK file) (nsd : NoStoredDefinedOps file) (shapes : ShapeArgs file args fn.params)
    (checked : proves file fn claim = true) (answered : Answers file fn claim args result)
    (run : SourceEvaluatesBody file true (bindParams fn.params args) fn.steps fn.returnValue fn.result.text result) :
    claim.each = none ∧ expressionTrue file (("result", result) :: bindParams fn.params args) claim = true := by
  obtain ⟨certificate, _⟩ := Option.isSome_iff_exists.mp checked
  exact certificate.property listOK nsd shapes (answered checked) run

end Buttermilk.Verification.PairedReportClaim
