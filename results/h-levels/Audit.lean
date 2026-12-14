import Lean
import FrontierResearch.HLevels.Result

open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let mut count := 0
  let mut modules := 0
  for mod in env.header.moduleNames do
    if !(`FrontierResearch.HLevels).isPrefixOf mod then continue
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
  unless count > 0 && modules == 15 do throwError "incomplete audit"
  IO.println s!"Checked {count} declarations in {modules} modules"

#print axioms F17.HLevels.viewHas
#print axioms F17.HLevels.outHas
#print axioms F17.HLevels.rebuilt
#print axioms F17.HLevels.extracted
#print axioms F17.HLevels.levels
#print axioms F17.HLevels.recover
#print axioms F17.HLevels.strict
#print axioms F17.HLevels.cannotCover
#print axioms F17.HLevels.noFactor
#print axioms F17.HLevels.allInputs
#print axioms F17.HLevels.injective
#print axioms F17.HLevels.notTyped
#print axioms F17.HLevels.projectJoin
#print axioms F17.HLevels.Family.together
#print axioms F17.HLevels.Family.noTuple
#print axioms F17.HLevels.Mixed.validTree
#print axioms F17.HLevels.Mixed.choice
#print axioms F17.HLevels.Mixed.recover
#print axioms F17.HLevels.Mixed.minimal
#print axioms F17.HLevels.Mixed.tree
#print axioms F17.HLevels.Mixed.readLoop
#print axioms F17.HLevels.Mixed.accepted
#print axioms F17.HLevels.Mixed.rejected
#print axioms F17.HLevels.Experiment.passes
#print axioms F17.HLevels.Experiment.imagePass
#print axioms F17.HLevels.Experiment.necessary
#print axioms F17.HLevels.Experiment.fails
#print axioms F17.HLevels.Experiment.allWide
#print axioms F17.HLevels.Experiment.noDecoder
#print axioms F17.HLevels.context
#print axioms F17.HLevels.noTerm
#print axioms F17.HLevels.independent
#print axioms F17.HLevels.contrast
#print axioms F17.HLevels.Control.retract
#print axioms F17.HLevels.Control.pair
#print axioms F17.HLevels.Control.first
#print axioms F17.HLevels.Control.second
#print axioms F17.HLevels.Control.distinct
#print axioms F17.HLevels.Control.encFails
#print axioms F17.HLevels.Control.collision
#print axioms F17.HLevels.comparison
