import Lean
import FrontierResearch.EarlierChoice.Result

open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let mut count := 0
  let mut modules := 0
  for mod in env.header.moduleNames do
    if !(`FrontierResearch.EarlierChoice).isPrefixOf mod then continue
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
  unless count > 0 && modules == 25 do throwError "incomplete audit"
  IO.println s!"Checked {count} declarations in {modules} modules"

#print axioms F17.EarlierChoice.remains
#print axioms F17.EarlierChoice.atStar
#print axioms F17.EarlierChoice.weak
#print axioms F17.EarlierChoice.substTy
#print axioms F17.EarlierChoice.typed
#print axioms F17.EarlierChoice.transfer
#print axioms F17.EarlierChoice.atH
#print axioms F17.EarlierChoice.joined
#print axioms F17.EarlierChoice.Cert.all
#print axioms F17.EarlierChoice.noSmall
#print axioms F17.EarlierChoice.coreLive
#print axioms F17.EarlierChoice.supported
#print axioms F17.EarlierChoice.mendler
#print axioms F17.EarlierChoice.churchStep
#print axioms F17.EarlierChoice.small
#print axioms F17.EarlierChoice.simpleJ
#print axioms F17.EarlierChoice.simpleM
#print axioms F17.EarlierChoice.outside
#print axioms F17.EarlierChoice.observe
#print axioms F17.EarlierChoice.child
#print axioms F17.EarlierChoice.stored
#print axioms F17.EarlierChoice.entry
#print axioms F17.EarlierChoice.allInputs
#print axioms F17.EarlierChoice.hide
#print axioms F17.EarlierChoice.incompatible
#print axioms F17.EarlierChoice.traceTest
#print axioms F17.EarlierChoice.project
#print axioms F17.EarlierChoice.demands
#print axioms F17.EarlierChoice.accepted
#print axioms F17.EarlierChoice.obstruction
#print axioms F17.EarlierChoice.noTrace
#print axioms F17.EarlierChoice.noSplit
#print axioms F17.EarlierChoice.direct
#print axioms F17.EarlierChoice.gradient
#print axioms F17.EarlierChoice.startNow
#print axioms F17.EarlierChoice.doubleF
#print axioms F17.EarlierChoice.challenge
#print axioms F17.EarlierChoice.required
#print axioms F17.EarlierChoice.noF
#print axioms F17.EarlierChoice.bound
#print axioms F17.EarlierChoice.atChurch
#print axioms F17.EarlierChoice.splitJM
#print axioms F17.EarlierChoice.upSignal
#print axioms F17.EarlierChoice.atMendler
#print axioms F17.EarlierChoice.storage
#print axioms F17.EarlierChoice.controls

open F17 F17.EarlierChoice F17.ChildRequests.Pack
open F17.FiniteSpecialisation.Relative (T)
open F17.LimitChoices.Iteration (M)
open F17.TraceRelabeling (Jty)

-- The earlier projection is indeed a member of the family excluded here.
example : store M ChildRequests.Pack.project = enc := rfl
example : box M = N := rfl
example (f d) (w : Has 0 [] f (.arr N M)) : ¬Embeds 0 (T N) N (store M f) d := by
  obtain ⟨_,_,h⟩ := atMendler
  exact F17.EarlierChoice.noSplit h.ok h.simple h.signal w

-- The two new F exclusions do not need a storage hypothesis.
example (e d) : ¬Embeds 0 (NestedChoices.F Jty) Jty e d := noF simpleJ
example (e d) : ¬Embeds 0 (NestedChoices.F M) M e d := noF simpleM
