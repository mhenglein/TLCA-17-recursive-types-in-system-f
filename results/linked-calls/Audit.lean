import Lean
import FrontierResearch.LinkedCalls.Control

open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let mut count := 0
  let mut modules := 0
  for mod in env.header.moduleNames do
    if !(`FrontierResearch.LinkedCalls).isPrefixOf mod then continue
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
  unless count > 0 && modules == 10 do throwError "incomplete audit"
  IO.println s!"Checked {count} declarations in {modules} modules"

#print axioms F17.LinkedCalls.bound
#print axioms F17.LinkedCalls.preserve
#print axioms F17.LinkedCalls.reject
#print axioms F17.LinkedCalls.markPass
#print axioms F17.LinkedCalls.failure
#print axioms F17.LinkedCalls.applyAt
#print axioms F17.LinkedCalls.recover
#print axioms F17.LinkedCalls.argument
#print axioms F17.LinkedCalls.Path.chain
#print axioms F17.LinkedCalls.live.pair
#print axioms F17.LinkedCalls.byTerm
#print axioms F17.LinkedCalls.byType
#print axioms F17.LinkedCalls.trace
#print axioms F17.LinkedCalls.constructor
#print axioms F17.LinkedCalls.necessary
#print axioms F17.LinkedCalls.returning
#print axioms F17.LinkedCalls.required
#print axioms F17.LinkedCalls.convertible
#print axioms F17.LinkedCalls.Separate.iterate
#print axioms F17.LinkedCalls.Separate.separation
#print axioms F17.LinkedCalls.Mixed.failsAll
#print axioms F17.LinkedCalls.Control.contract
#print axioms F17.LinkedCalls.Control.actual
#print axioms F17.LinkedCalls.Control.separation
