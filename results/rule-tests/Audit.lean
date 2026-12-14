import Lean
import FrontierResearch.RuleTests.Operators

open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let mut count := 0
  let mut modules := 0
  for mod in env.header.moduleNames do
    if !(`FrontierResearch.RuleTests).isPrefixOf mod then continue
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

#print axioms F17.RuleTests.shape
#print axioms F17.RuleTests.unfoldLeast
#print axioms F17.RuleTests.atState
#print axioms F17.RuleTests.sectionAt
#print axioms F17.RuleTests.induct
#print axioms F17.RuleTests.characterization
#print axioms F17.RuleTests.universal
#print axioms F17.RuleTests.Image.induction
#print axioms F17.RuleTests.Image.reflect
#print axioms F17.RuleTests.Image.general
#print axioms F17.RuleTests.Seeds.universal
#print axioms F17.RuleTests.Iteration.extract
#print axioms F17.RuleTests.Iteration.necessary
#print axioms F17.RuleTests.Iteration.exact
#print axioms F17.RuleTests.Iteration.pureRules
#print axioms F17.RuleTests.Control.separation
#print axioms F17.RuleTests.Control.noFull
#print axioms F17.RuleTests.Operators.stableIff
#print axioms F17.RuleTests.Operators.passes
#print axioms F17.RuleTests.Operators.limit
#print axioms F17.RuleTests.Operators.universal
#print axioms F17.RuleTests.Operators.arbitrary
