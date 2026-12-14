import Lean
import FrontierResearch.ChurchDepth.Result

open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let mut count := 0
  let mut modules := 0
  for mod in env.header.moduleNames do
    if !(`FrontierResearch.ChurchDepth).isPrefixOf mod then continue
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
  unless count > 0 && modules == 18 do throwError "incomplete audit"
  IO.println s!"Checked {count} declarations in {modules} modules"

#print axioms F17.ChurchDepth.typed
#print axioms F17.ChurchDepth.ok
#print axioms F17.ChurchDepth.action
#print axioms F17.ChurchDepth.putAt
#print axioms F17.ChurchDepth.retEvent
#print axioms F17.ChurchDepth.close
#print axioms F17.ChurchDepth.roundTrip
#print axioms F17.ChurchDepth.passes
#print axioms F17.ChurchDepth.Maps.start
#print axioms F17.ChurchDepth.Maps.raise
#print axioms F17.ChurchDepth.fromSplit
#print axioms F17.ChurchDepth.every
#print axioms F17.ChurchDepth.unbounded
#print axioms F17.ChurchDepth.stepAt
#print axioms F17.ChurchDepth.links
#print axioms F17.ChurchDepth.traces
#print axioms F17.ChurchDepth.growth
#print axioms F17.ChurchDepth.increasing
#print axioms F17.ChurchDepth.injective
#print axioms F17.ChurchDepth.recoverPair
#print axioms F17.ChurchDepth.changed
#print axioms F17.ChurchDepth.collision
#print axioms F17.ChurchDepth.notStrict
#print axioms F17.ChurchDepth.failure
#print axioms F17.ChurchDepth.uniqueMany
#print axioms F17.ChurchDepth.fixedEvent
#print axioms F17.ChurchDepth.deterministic
#print axioms F17.ChurchDepth.extraction
#print axioms F17.ChurchDepth.oneUse
#print axioms F17.ChurchDepth.openMap
#print axioms F17.ChurchDepth.inspect
#print axioms F17.ChurchDepth.noRead
#print axioms F17.ChurchDepth.noRaw
#print axioms F17.ChurchDepth.onlyForm
#print axioms F17.ChurchDepth.nextAt
#print axioms F17.ChurchDepth.overlap
#print axioms F17.ChurchDepth.lost
#print axioms F17.ChurchDepth.anyLine
#print axioms F17.ChurchDepth.noChoice
#print axioms F17.ChurchDepth.shapeOf
#print axioms F17.ChurchDepth.noDecoderOf
#print axioms F17.ChurchDepth.noLawOf
#print axioms F17.ChurchDepth.mappedUpper
#print axioms F17.ChurchDepth.inspectD
#print axioms F17.ChurchDepth.after
#print axioms F17.ChurchDepth.inspectC
#print axioms F17.ChurchDepth.inspectB
#print axioms F17.ChurchDepth.actionUpper
#print axioms F17.ChurchDepth.allEntries
#print axioms F17.ChurchDepth.allHeights
#print axioms F17.ChurchDepth.passesAll
#print axioms F17.ChurchDepth.outside
#print axioms F17.ChurchDepth.everyDecoder
#print axioms F17.ChurchDepth.noDecoder
#print axioms F17.ChurchDepth.noLaw
#print axioms F17.ChurchDepth.result

open F17 F17.ChurchDepth
open F17.TraceRelabeling (forest)
open F17.ExactResources (table single trace)
open F17.PackageDepth (Leap tower)
open F17.EarlierChoice (box)
open F17.NestedChoices (F)

example : church = Ty.all (.arr (.arr (PackageDepth.Body.D (.var 0)) (.var 0)) (.var 0)) := rfl
example : size (output 0) = 1 := startSize
example : size (output 2) = 7 := by
  have a : size (output 2) = 1 + size (output 1) + size (output 1) := growth 1
  have b : size (output 1) = 1 + size (output 0) + size (output 0) := growth 0
  rw [a,b,startSize]
  decide
example (m n) (h : output m = output n) : m = n := injective h
example : Chain (Link enc dec) output := links
example (n) : EmptyPath.emptyPath (output (n+1)) ∧
    Leap (tower PackageDepth.Bottom.floor n) church (output (n+1)) := allHeights n
example (n) : ∃ p, source (level n) (output n) ≠ p ∧
    table forest enc (output (n+1)) (single p) := collision n
example {s e d} (h : Embeds 0 (F (box s)) s e d) :
    ∃ Q, Chain (Strict e d) Q := fromSplit h
example {d Q} (v : Chain (trace forest enc d) Q) (n) :
    ¬ Strict enc d (source (level n) (Q n)) (Q (n+1)) := everyDecoder v n
example (d : Tm) (h : d.bound 0) : ¬ LeftInv d enc := noDecoder h
example {r} (v : Has 0 [] r (Interaction.recursion church
    (PackageDepth.Body.D FiniteSpecialisation.Relative.a))) : ¬ Algebra.Law church enc r := noLaw v
