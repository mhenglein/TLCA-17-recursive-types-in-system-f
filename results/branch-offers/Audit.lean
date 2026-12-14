import Lean
import FrontierResearch.BranchOffers.Result

open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let mut count := 0
  let mut modules := 0
  for mod in env.header.moduleNames do
    if !(`FrontierResearch.BranchOffers).isPrefixOf mod then continue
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
  unless count > 0 && modules == 22 do throwError "incomplete audit"
  IO.println s!"Checked {count} declarations in {modules} modules"

#print axioms F17.BranchOffers.grows
#print axioms F17.BranchOffers.join
#print axioms F17.BranchOffers.consult
#print axioms F17.BranchOffers.readJ
#print axioms F17.BranchOffers.guardedJ
#print axioms F17.BranchOffers.atM
#print axioms F17.BranchOffers.moreH
#print axioms F17.BranchOffers.Cert.all
#print axioms F17.BranchOffers.collide
#print axioms F17.BranchOffers.supported
#print axioms F17.BranchOffers.closed
#print axioms F17.BranchOffers.minimal
#print axioms F17.BranchOffers.extension
#print axioms F17.BranchOffers.remains
#print axioms F17.BranchOffers.atStar
#print axioms F17.BranchOffers.substTy
#print axioms F17.BranchOffers.typed
#print axioms F17.BranchOffers.traceAt
#print axioms F17.BranchOffers.atH
#print axioms F17.BranchOffers.atBox
#print axioms F17.BranchOffers.fire
#print axioms F17.BranchOffers.discard
#print axioms F17.BranchOffers.thin
#print axioms F17.BranchOffers.adjust
#print axioms F17.BranchOffers.restore
#print axioms F17.BranchOffers.noGain
#print axioms F17.BranchOffers.stableM
#print axioms F17.BranchOffers.eitherQuiet
#print axioms F17.BranchOffers.blocked
#print axioms F17.BranchOffers.someBranch
#print axioms F17.BranchOffers.armAt
#print axioms F17.BranchOffers.detects
#print axioms F17.BranchOffers.separateAt
#print axioms F17.BranchOffers.rigidFork
#print axioms F17.BranchOffers.readH
#print axioms F17.BranchOffers.readF
#print axioms F17.BranchOffers.copyH
#print axioms F17.BranchOffers.copyF
#print axioms F17.BranchOffers.lowerStable
#print axioms F17.BranchOffers.fromJ
#print axioms F17.BranchOffers.notStable
#print axioms F17.BranchOffers.noBelow
#print axioms F17.BranchOffers.impossible
#print axioms F17.BranchOffers.exclusion
#print axioms F17.BranchOffers.interval
#print axioms F17.BranchOffers.mendler
#print axioms F17.BranchOffers.result

open F17 F17.BranchOffers
open F17.EarlierChoice (box)
open F17.FiniteSpecialisation.Relative (T a)
open F17.TraceRelabeling (Jty)
open F17.LimitChoices.Iteration (M)
open F17.ChildRequests.Pack (N enc iter)

example : box M = N := rfl
example : ArbitraryCarrier.iterLaw N enc iter := result.2.2.2.1
example (e d) : ¬ Embeds 0 (T N) N e d := (mendler.1 e d).1
example (e d) : ¬ Embeds 0 (NestedChoices.F N) N e d := (mendler.1 e d).2
example (e d) : ¬ Embeds 0 N M e d := noBelow EarlierChoice.splitJM stableM
example (c g) (u : Has 0 [] c (.arr (T N) N)) (h : Has 0 [] g (Interaction.recursion N (T a))) :
    ¬ Algebra.Law N c g := (mendler.2 c g).1 u h
example (c g) (u : Has 0 [] c (.arr (NestedChoices.F N) N))
    (h : Has 0 [] g (Interaction.recursion N (NestedChoices.F a))) :
    ¬ Algebra.Law N c g := (mendler.2 c g).2 u h
example : ¬ LimitedOffers.Stable M := LimitedOffers.counter.2
example : Stable M := stableM
example : ¬ Stable N := by
  obtain ⟨z,k⟩ := atM
  exact notStable LimitChoices.Iteration.ok k
example {s e d f g} (u : Embeds 0 Jty s e d) (v : Embeds 0 s M f g) :
    LimitedOffers.NoLaw (box s) := (interval u v).2
