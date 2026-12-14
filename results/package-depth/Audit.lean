import Lean
import FrontierResearch.PackageDepth.Result

open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let mut count := 0
  let mut modules := 0
  for mod in env.header.moduleNames do
    if !(`FrontierResearch.PackageDepth).isPrefixOf mod then continue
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
  unless count > 0 && modules == 35 do throwError "incomplete audit"
  IO.println s!"Checked {count} declarations in {modules} modules"

#print axioms F17.PackageDepth.typed
#print axioms F17.PackageDepth.through
#print axioms F17.PackageDepth.child
#print axioms F17.PackageDepth.thin
#print axioms F17.PackageDepth.inheritStable
#print axioms F17.PackageDepth.blocked
#print axioms F17.PackageDepth.adjustAbove
#print axioms F17.PackageDepth.stableStep
#print axioms F17.PackageDepth.above
#print axioms F17.PackageDepth.someAt
#print axioms F17.PackageDepth.detects
#print axioms F17.PackageDepth.rigidFork
#print axioms F17.PackageDepth.Bottom.bridge
#print axioms F17.PackageDepth.Bottom.isM
#print axioms F17.PackageDepth.Floor.noGain
#print axioms F17.PackageDepth.Floor.adjustHeld
#print axioms F17.PackageDepth.stableM
#print axioms F17.PackageDepth.adjustM
#print axioms F17.PackageDepth.rises
#print axioms F17.PackageDepth.transmit
#print axioms F17.PackageDepth.moreThan
#print axioms F17.PackageDepth.readH
#print axioms F17.PackageDepth.readF
#print axioms F17.PackageDepth.copyH
#print axioms F17.PackageDepth.copyF
#print axioms F17.PackageDepth.separates
#print axioms F17.PackageDepth.interval
#print axioms F17.PackageDepth.atM
#print axioms F17.PackageDepth.atJ
#print axioms F17.PackageDepth.extremes
#print axioms F17.PackageDepth.sampleAt
#print axioms F17.PackageDepth.startF
#print axioms F17.PackageDepth.necessary
#print axioms F17.PackageDepth.avoids
#print axioms F17.PackageDepth.noSplit
#print axioms F17.PackageDepth.atAnyDepth
#print axioms F17.PackageDepth.Body.genericTyped
#print axioms F17.PackageDepth.Body.closed
#print axioms F17.PackageDepth.Body.decoder
#print axioms F17.PackageDepth.Body.specialize
#print axioms F17.PackageDepth.Body.reduce
#print axioms F17.PackageDepth.Body.split
#print axioms F17.PackageDepth.full
#print axioms F17.PackageDepth.anyUpper
#print axioms F17.PackageDepth.noLaw
#print axioms F17.PackageDepth.combined

open F17 F17.PackageDepth
open F17.EarlierChoice (box)
open F17.FiniteSpecialisation.Relative (T a)
open F17.TraceRelabeling (Jty)
open F17.LimitChoices.Iteration (M)
open F17.PackageDepth.Body (D)
open F17.NestedChoices (F)

example (e r) : ¬ Embeds 0 (box (box Jty)) (box M) e r :=
  extremes (Nat.le_refl 1) e r
example (e r) : ¬ Embeds 0 (T (box (box M))) (box (box M)) e r :=
  ((atM 1).1 e r).1
example (e r) : ¬ Embeds 0 (F (box (box Jty))) (box (box Jty)) e r :=
  ((atJ 1).1 e r).2
example (k e r) : ¬ Embeds 0 (F (box (boxes M k))) (boxes M k) e r :=
  atAnyDepth k e r
example : D M = F (box M) := rfl
example : D a = F (box (.var 2)) := rfl
example {s c r} (o : s.ok 0) (hc : Has 0 [] c (.arr (D s) s))
    (hr : Has 0 [] r (Interaction.recursion s (D a))) (v : Algebra.Law s c r) (n) :
    ∃ z, EmptyPath.emptyPath z ∧ Leap (tower Bottom.floor n) s z := (full o hc hr v).2 n
example {s e d c r} (u : Embeds 0 s M e d) (hc : Has 0 [] c (.arr (D s) s))
    (hr : Has 0 [] r (Interaction.recursion s (D a))) : ¬ Algebra.Law s c r :=
  noLaw (k := 0) u (self LimitChoices.Iteration.ok) hc hr
