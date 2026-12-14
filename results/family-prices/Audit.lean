import Lean
import FrontierResearch.FamilyPrices.Result

open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let mut count := 0
  let mut modules := 0
  for mod in env.header.moduleNames do
    if !(`FrontierResearch.FamilyPrices).isPrefixOf mod then continue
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
  unless count > 0 && modules == 28 do throwError "incomplete audit"
  IO.println s!"Checked {count} declarations in {modules} modules"

#print axioms F17.FamilyPrices.typed
#print axioms F17.FamilyPrices.entry
#print axioms F17.FamilyPrices.compare
#print axioms F17.FamilyPrices.needed
#print axioms F17.FamilyPrices.enough
#print axioms F17.FamilyPrices.exact
#print axioms F17.FamilyPrices.price
#print axioms F17.FamilyPrices.tally
#print axioms F17.FamilyPrices.order
#print axioms F17.FamilyPrices.coverage
#print axioms F17.FamilyPrices.mono
#print axioms F17.FamilyPrices.names
#print axioms F17.FamilyPrices.covered
#print axioms F17.FamilyPrices.finite
#print axioms F17.FamilyPrices.grows
#print axioms F17.FamilyPrices.uniform
#print axioms F17.FamilyPrices.eventually
#print axioms F17.FamilyPrices.repeated
#print axioms F17.FamilyPrices.bothWays
#print axioms F17.FamilyPrices.position
#print axioms F17.FamilyPrices.Swap.separate
#print axioms F17.FamilyPrices.Swap.distinct
#print axioms F17.FamilyPrices.Swap.commutes
#print axioms F17.FamilyPrices.Swap.plain
#print axioms F17.FamilyPrices.Swap.raw
#print axioms F17.FamilyPrices.Swap.conflict
#print axioms F17.FamilyPrices.Fold.typed
#print axioms F17.FamilyPrices.Fold.putAt
#print axioms F17.FamilyPrices.Fold.readBack
#print axioms F17.FamilyPrices.Fold.builds
#print axioms F17.FamilyPrices.Fold.over
#print axioms F17.FamilyPrices.Fold.through
#print axioms F17.FamilyPrices.Fold.stages
#print axioms F17.FamilyPrices.Fold.big
#print axioms F17.FamilyPrices.Fold.outside
#print axioms F17.FamilyPrices.Fold.noTrace
#print axioms F17.FamilyPrices.Fold.collision
#print axioms F17.FamilyPrices.controls
#print axioms F17.FamilyPrices.required
#print axioms F17.FamilyPrices.sharp

-- A bare pair of encoder entries would not suffice. The decoder
-- evidence at the first entry lets C117 exclude this particular pair.
open F17 F17.FamilyPrices.Fold
example : ¬LeftInv dec enc := by
  intro law
  have h : Embeds 0 (FiniteSpecialisation.Relative.T TraceRelabeling.Jty)
      TraceRelabeling.Jty enc dec :=
    ⟨FiniteSpecialisation.Check.ok rfl,FiniteSpecialisation.Check.ok rfl,
      typed.1,typed.2,law⟩
  obtain ⟨p,q,v,_,ne,_,_,_,tr,u⟩ :=
    F17.FamilyPrices.Fold.collision TraceRelabeling.forest (TraceRelabeling.leaf 0)
  exact ne (ExactResources.singleEq ((ExactResources.costOnly h tr _).mp u)).symm
