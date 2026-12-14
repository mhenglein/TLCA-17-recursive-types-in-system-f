import Lean
import FrontierResearch.PartialSelection.Result

open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let mut count := 0
  let mut modules := 0
  for mod in env.header.moduleNames do
    if !(`FrontierResearch.PartialSelection).isPrefixOf mod then continue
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

#print axioms F17.PartialSelection.safe
#print axioms F17.PartialSelection.read
#print axioms F17.PartialSelection.atRoot
#print axioms F17.PartialSelection.oldGate
#print axioms F17.PartialSelection.changed
#print axioms F17.PartialSelection.oldLast
#print axioms F17.PartialSelection.laterLast
#print axioms F17.PartialSelection.rejected
#print axioms F17.PartialSelection.passed
#print axioms F17.PartialSelection.gap
#print axioms F17.PartialSelection.successor
#print axioms F17.PartialSelection.escapes
#print axioms F17.PartialSelection.liftF
#print axioms F17.PartialSelection.start
#print axioms F17.PartialSelection.signed
#print axioms F17.PartialSelection.nonneg
#print axioms F17.PartialSelection.onlyResult
#print axioms F17.PartialSelection.required
#print axioms F17.PartialSelection.needsPositive
#print axioms F17.PartialSelection.noRecovery
#print axioms F17.PartialSelection.noRecursion
#print axioms F17.PartialSelection.form
#print axioms F17.PartialSelection.readLeft
#print axioms F17.PartialSelection.readRight
#print axioms F17.PartialSelection.well
#print axioms F17.PartialSelection.priceLeft
#print axioms F17.PartialSelection.priceRight
#print axioms F17.PartialSelection.leftGap
#print axioms F17.PartialSelection.rightGap
#print axioms F17.PartialSelection.closed
#print axioms F17.PartialSelection.allHeights
#print axioms F17.PartialSelection.outside
#print axioms F17.PartialSelection.result
#print axioms F17.PartialSelection.smaller

open F17 F17.PackageDepth F17.PartialSelection
open F17.EarlierChoice (box)
open F17.LimitChoices.Iteration (M)
open F17.TraceRelabeling (Jty)
open F17.NestedChoices (F)

example : exampleType = F (eitherT (box Jty) carrier) := rfl
example : exampleType.ok 0 := closed
example (n) : ∃ z, EmptyPath.emptyPath z ∧ Leap (tower Bottom.floor n) exampleType z :=
  allHeights n
example (e r) : ¬ Embeds 0 exampleType (box (box M)) e r :=
  outside (self LimitChoices.Iteration.ok) 2
example (k e r) : ¬ Embeds 0 carrier (boxes M k) e r := smaller.2.1 k e r
example (e r) : ¬ Embeds 0 (F (box carrier)) carrier e r := smaller.2.2 e r
example {e r} (u : Has 0 [] e (.arr (Body.D carrier) carrier))
    (v : Has 0 [] r (Interaction.recursion carrier (Body.D FiniteSpecialisation.Relative.a))) :
    ¬ Algebra.Law carrier e r := noRecursion u v
