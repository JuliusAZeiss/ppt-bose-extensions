import PPTBose
import Lean.Util.CollectAxioms

/-!
# Coverage and axiom audit

Resolve the manuscript endpoints in Lean's environment and visit the dependencies of every
project declaration, including private helpers. The dependency traversal shares its visited
set across roots. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

open Lean Elab Command

private structure Component where
  endpoints : Array String
  hypotheses : Option (Array String)
  deriving FromJson

private structure Statement where
  components : Array Component
  deriving FromJson

private structure Coverage where
  literature_hypotheses : Array String
  statements : Array Statement
  deriving FromJson

elab "#audit_ppt_bose" : command => do
  let env ← getEnv
  let projectDir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let manifest ← IO.FS.readFile (projectDir / "manuscript_coverage.json")
  let coverage : Coverage ← IO.ofExcept <| do
    fromJson? (← Json.parse manifest)
  for hypothesis in coverage.literature_hypotheses do
    unless env.contains hypothesis.toName do throwError "unknown literature hypothesis: {hypothesis}"
  for statement in coverage.statements do
    for component in statement.components do
      let expected := component.hypotheses.getD #[]
      let mut used : NameSet := {}
      for endpoint in component.endpoints do
        let some info := env.find? endpoint.toName | throwError "unknown coverage endpoint: {endpoint}"
        used := info.type.getUsedConstants.foldl (fun s n => s.insert n) used
      for hypothesis in expected do
        unless coverage.literature_hypotheses.contains hypothesis do
          throwError "unregistered literature hypothesis: {hypothesis}"
      for hypothesis in coverage.literature_hypotheses do
        unless used.contains hypothesis.toName == expected.contains hypothesis do
          throwError "manifest disagrees with the types of {component.endpoints} on {hypothesis}"

  for entry in ← (projectDir / "PPTBose").readDir do
    if entry.path.extension == some "lean" then
      let modName := Name.str `PPTBose (entry.path.fileStem.getD "")
      unless env.header.moduleNames.contains modName do
        throwError "project module {modName} was not imported by PPTBose"

  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut state : CollectAxioms.State := {}
  let mut count := 0
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless `PPTBose |>.isPrefixOf env.header.moduleNames[idx]! do continue
    if info.isUnsafe then throwError "unsafe project declaration: {name}"
    let (_, next) := ((CollectAxioms.collect name).run env).run state
    for ax in next.axioms.extract state.axioms.size next.axioms.size do
      unless allowed.contains ax do throwError "{name} depends on unapproved axiom {ax}"
    state := next
    count := count + 1
  if count == 0 then throwError "no PPTBose declarations were audited"
  logInfo m!"AXIOM AUDIT PASSED: {count} project declarations checked; only propext, Classical.choice and Quot.sound are permitted."

#audit_ppt_bose
