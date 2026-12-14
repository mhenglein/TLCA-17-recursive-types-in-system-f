import Lean
import FrontierResearch.FamilyTraces.Result

open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let mut count := 0
  let mut modules := 0
  for mod in env.header.moduleNames do
    if !(`FrontierResearch.FamilyTraces).isPrefixOf mod then continue
    let some idx := env.getModuleIdx? mod | throwError "module missing"
    let names := env.header.moduleData[idx.toNat]!.constNames
    for n in names do
      let ax ← collectAxioms n
      for a in ax do
        unless [`propext, `Classical.choice, `Quot.sound].contains a do
          throwError "unexpected axiom {a} for {n}"
    IO.println s!"{mod} {names.size} declarations"
    count := count + names.size
    modules := modules + 1
  unless count > 0 && modules == 24 do throwError "incomplete audit"
  IO.println s!"Checked {count} declarations in {modules} modules"

#print axioms F17.FamilyTraces.typed
#print axioms F17.FamilyTraces.compare
#print axioms F17.FamilyTraces.rawCompare
#print axioms F17.FamilyTraces.walk
#print axioms F17.FamilyTraces.locate
#print axioms F17.FamilyTraces.capture
#print axioms F17.FamilyTraces.changeLevel
#print axioms F17.FamilyTraces.aligned
#print axioms F17.FamilyTraces.necessary
#print axioms F17.FamilyTraces.full
#print axioms F17.FamilyTraces.common
#print axioms F17.FamilyTraces.involution
#print axioms F17.FamilyTraces.actual
#print axioms F17.FamilyTraces.proper
#print axioms F17.FamilyTraces.smaller
#print axioms F17.FamilyTraces.impossible
#print axioms F17.FamilyTraces.hierarchy
#print axioms F17.FamilyTraces.Raw.termClosed
#print axioms F17.FamilyTraces.Raw.rawLeft
#print axioms F17.FamilyTraces.Raw.witnesses
#print axioms F17.FamilyTraces.Raw.samePath
#print axioms F17.FamilyTraces.Raw.noEntry
#print axioms F17.FamilyTraces.Raw.natural
#print axioms F17.FamilyTraces.Raw.only
#print axioms F17.FamilyTraces.Raw.exactAt
#print axioms F17.FamilyTraces.controls
#print axioms F17.FamilyTraces.required
#print axioms F17.FamilyTraces.sharp
