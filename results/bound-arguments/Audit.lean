import Lean
import FrontierResearch.BoundArguments.Together

open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let mut count := 0
  let mut modules := 0
  for mod in env.header.moduleNames do
    if !(`FrontierResearch.BoundArguments).isPrefixOf mod then continue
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
  unless count > 0 && modules == 9 do throwError "incomplete audit"
  IO.println s!"Checked {count} declarations in {modules} modules"

#print axioms F17.BoundArguments.sandwich
#print axioms F17.BoundArguments.substitute
#print axioms F17.BoundArguments.spikePass
#print axioms F17.BoundArguments.applyAt
#print axioms F17.BoundArguments.Form.typed
#print axioms F17.BoundArguments.direct
#print axioms F17.BoundArguments.sound
#print axioms F17.BoundArguments.beginAt
#print axioms F17.BoundArguments.trace
#print axioms F17.BoundArguments.constructor
#print axioms F17.BoundArguments.necessary
#print axioms F17.BoundArguments.required
#print axioms F17.BoundArguments.Example.iterate
#print axioms F17.BoundArguments.Example.marked
#print axioms F17.BoundArguments.Example.originalIterates
#print axioms F17.BoundArguments.Example.separation
#print axioms F17.BoundArguments.TwoMaps.shape
#print axioms F17.BoundArguments.TwoMaps.separation
#print axioms F17.BoundArguments.together
#print axioms F17.BoundArguments.both
