import Lean
import FrontierResearch.RigidAnswer.Control

open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let mut count := 0
  let mut modules := 0
  for mod in env.header.moduleNames do
    if !(`FrontierResearch.RigidAnswer).isPrefixOf mod then continue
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
  unless count > 0 && modules == 26 do throwError "incomplete audit"
  IO.println s!"Checked {count} declarations in {modules} modules"

#print axioms F17.RigidAnswer.necessaryLogic
#print axioms F17.RigidAnswer.necessaryLarge
#print axioms F17.RigidAnswer.necessaryLinked
#print axioms F17.RigidAnswer.elementary.into
#print axioms F17.RigidAnswer.elementary.fromX
#print axioms F17.RigidAnswer.Bridge.contrast
#print axioms F17.RigidAnswer.Bridge.constantControl
#print axioms F17.RigidAnswer.Church.identical
#print axioms F17.RigidAnswer.Church.reduces
#print axioms F17.RigidAnswer.atLaw
#print axioms F17.RigidAnswer.noIdentityInstance
#print axioms F17.RigidAnswer.Church.boundary
#print axioms F17.RigidAnswer.Bounds.equation
#print axioms F17.RigidAnswer.Bounds.exactAt
#print axioms F17.RigidAnswer.Bounds.noRule
#print axioms F17.RigidAnswer.Polarity.unfoldMenu
#print axioms F17.RigidAnswer.Polarity.activeRequired
#print axioms F17.RigidAnswer.Polarity.iteratorActive
#print axioms F17.RigidAnswer.Spikes.noRule
#print axioms F17.RigidAnswer.Spikes.noFullIterator
#print axioms F17.RigidAnswer.Spikes.Example.retract
#print axioms F17.RigidAnswer.Spikes.Example.boundary
