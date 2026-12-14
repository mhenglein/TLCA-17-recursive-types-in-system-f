import Lean
import FrontierResearch.LimitedOffers.Result

open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let mut count := 0
  let mut modules := 0
  for mod in env.header.moduleNames do
    if !(`FrontierResearch.LimitedOffers).isPrefixOf mod then continue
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
  unless count > 0 && modules == 14 do throwError "incomplete audit"
  IO.println s!"Checked {count} declarations in {modules} modules"

#print axioms F17.LimitedOffers.totalTip
#print axioms F17.LimitedOffers.replace
#print axioms F17.LimitedOffers.rerun
#print axioms F17.LimitedOffers.thin
#print axioms F17.LimitedOffers.shape
#print axioms F17.LimitedOffers.matchTip
#print axioms F17.LimitedOffers.tipSame
#print axioms F17.LimitedOffers.sameAt
#print axioms F17.LimitedOffers.eitherQuiet
#print axioms F17.LimitedOffers.cause
#print axioms F17.LimitedOffers.different
#print axioms F17.LimitedOffers.needsTwo
#print axioms F17.LimitedOffers.seedAt
#print axioms F17.LimitedOffers.tipTest
#print axioms F17.LimitedOffers.blocked
#print axioms F17.LimitedOffers.atBox
#print axioms F17.LimitedOffers.atM
#print axioms F17.LimitedOffers.counter
#print axioms F17.LimitedOffers.forkGuarded
#print axioms F17.LimitedOffers.sound
#print axioms F17.LimitedOffers.stableJ
#print axioms F17.LimitedOffers.stableFold
#print axioms F17.LimitedOffers.copyF
#print axioms F17.LimitedOffers.target
#print axioms F17.LimitedOffers.needed
#print axioms F17.LimitedOffers.strict
#print axioms F17.LimitedOffers.noBox
#print axioms F17.LimitedOffers.equation
#print axioms F17.LimitedOffers.unique
#print axioms F17.LimitedOffers.priceH
#print axioms F17.LimitedOffers.transparentH
#print axioms F17.LimitedOffers.togetherH
#print axioms F17.LimitedOffers.copyH
#print axioms F17.LimitedOffers.witness
#print axioms F17.LimitedOffers.necessary
#print axioms F17.LimitedOffers.impossible
#print axioms F17.LimitedOffers.excluded
#print axioms F17.LimitedOffers.noLaw
#print axioms F17.LimitedOffers.result
#print axioms F17.LimitedOffers.bySyntax
#print axioms F17.LimitedOffers.atChurch
#print axioms F17.LimitedOffers.family

open F17 F17.LimitedOffers
open F17.EarlierChoice (box)
open F17.FiniteSpecialisation.Relative (T)
open F17.TraceRelabeling (Jty)
open F17.LimitChoices.Iteration (M)

example (e d) : ¬ Embeds 0 (T (box Jty)) (box Jty) e d := (atChurch.1 e d).1
example (e d) : ¬ Embeds 0 (NestedChoices.F (box Jty)) (box Jty) e d := (atChurch.1 e d).2
example (e d) : ¬ Embeds 0 M Jty e d := strict.2 e d
example : ¬ Stable M := counter.2
example : box M = ChildRequests.Pack.N := rfl
example : Excluded (box (NestedChoices.church (NestedChoices.repeatH 7
    FiniteSpecialisation.Relative.a))) := (family 7).1
