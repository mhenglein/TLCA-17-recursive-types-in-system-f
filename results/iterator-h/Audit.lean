import Lean
import FrontierResearch.IteratorH.Result

open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let mut count := 0
  let mut modules := 0
  for mod in env.header.moduleNames do
    if !(`FrontierResearch.IteratorH).isPrefixOf mod then continue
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
  unless count > 0 && modules == 13 do throwError "incomplete audit"
  IO.println s!"Checked {count} declarations in {modules} modules"

#print axioms F17.Layered.IteratorH.Open.typed
#print axioms F17.Layered.IteratorH.Open.ordinary
#print axioms F17.Layered.IteratorH.Open.fails
#print axioms F17.Layered.IteratorH.outside
#print axioms F17.Layered.IteratorH.criterion
#print axioms F17.Layered.IteratorH.Second.typing
#print axioms F17.Layered.IteratorH.Second.Rows.result
#print axioms F17.Layered.IteratorH.Second.Rows.toRefined
#print axioms F17.Layered.IteratorH.Second.Rows.step
#print axioms F17.Layered.IteratorH.Second.Rows.input
#print axioms F17.Layered.IteratorH.Second.Rows.handler
#print axioms F17.Layered.IteratorH.Second.Rows.member
#print axioms F17.Layered.IteratorH.accepted
#print axioms F17.Layered.IteratorH.ready
#print axioms F17.Layered.IteratorH.member
#print axioms F17.Layered.IteratorH.controls
#print axioms F17.Layered.IteratorH.transport
#print axioms F17.Layered.IteratorH.exclusion
#print axioms F17.Layered.IteratorH.noRule
#print axioms F17.Layered.IteratorH.noSplit
#print axioms F17.Layered.IteratorH.mutualNoRule
#print axioms F17.Layered.IteratorH.mutualNoSplit
#print axioms F17.Layered.IteratorH.separation
