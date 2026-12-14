import FrontierResearch.LayerRecovery.Cycle

/-! A fold can inspect finite depth with the ordinary tree candidate.
Reconstruction of the raw cycle does not imply membership. -/
namespace F17.LayerRecovery.Cycle
open Tm Pure.Model Diagonal
open Tags (ap absD closedAp closedAbs eval bot cb cp constFin finAp)
open Tags.Boundary (finId)

def project := absD fun _ => absD fun j => constant (constant (ap j bot))

theorem focus : Tags.Fin (fun j => constant (constant (ap j bot))) :=
  fun j a => finAp finId (constFin bot) j (cod (cod a))

theorem closedProject : Closed project :=
  closedAbs (constFin _) fun _ _ => closedAbs focus fun _ c =>
    constClosed (constClosed (closedAp c _))

theorem select (i) {j u p} (cj : Closed j) (cu : Closed u) (cp' : Closed p) :
    ap (ap (ap (ap project (code i)) j) u) p = ap j bot := by
  rw [project,eval (constFin _) (show Closed (code i) from cp _),eval focus cj,
    constant,eval (constFin _) cu,constant,eval (constFin _) cp']

def count (x : D) := grow (ap (ap x (code vv)) project)
def algebra := absD count
theorem countFin : Tags.Fin count :=
  Halving.packFin (constFin _) (fun x z =>
    finAp (finAp finId (constFin _)) (constFin _) x (cod (cod z)))

theorem closedAlgebra : Closed algebra :=
  closedAbs countFin (fun _ c => Halving.packClosed (cp _) (Height.constClosed
    (closedAp (closedAp c _) _)))

def see (x : D) := ap (ap (ap x (code vv)) bot) algebra

theorem reads {x} (c : Closed x) : see (branch x) = grow (see x) := by
  have ct : Closed (code vv) := cp _
  have h := closedTag N ((valid (base I)).pushD ct)
  have y : Closed (LayerRecovery.ask I x bot) := CarrierAmplification.closedRequest I (constant x) bot
  rw [see,branch,raw,make,Tower.node,appLam _ _ _ _ y,appGen _ _ _ ct,
    appLam _ _ _ _ cb,appLam _ _ _ _ closedAlgebra]
  change ap algebra (ap (ap (ap (ap (raw I mapH) (tag N (push (code vv) (coded (base I)))))
    (code vv)) (roll (code vv) bot algebra)) (ask I x bot)) = _
  rw [LayerRecovery.ask,onRequest _ h ct (rollClosed _ _ _) (constClosed c) cb,constRun c,
    algebra,eval countFin (CarrierAmplification.closedRequest _ _ _),count,
    CarrierAmplification.run _ _ _ _ closedProject,CarrierAmplification.invoke]
  have cy : Closed (see x) := closedAp (closedAp (closedAp c _) _) _
  change grow (ap (ap (ap (ap project (code I)) (constant (see x))) bot) bot) = _
  rw [select _ (constClosed cy) cb cb,constant,eval (constFin _) cb]

theorem passes {W : Policy} (v : W vv answer) {x : D} (p : holds W N Tags.initial x) :
    answer.holds (see x) := by
  apply p vv validVV answer v bot cb (basic _ _ _) algebra closedAlgebra
  intro z cz hz
  rw [algebra,eval countFin cz]
  apply builds
  apply hz vv validVV answer v project closedProject
  intro i _ q _ j cj hj u cu _ p cp' _
  rw [select i cj cu cp']
  exact hj _ cb q.base

theorem fails {W : Policy} (v : W vv answer) : ¬ holds W N Tags.initial loop := by
  intro h
  exact noFix (passes v h) ((congrArg see equation.symm).trans (reads (Height.limitClosed good)))

theorem finitePass {W : Policy} (a : CarrierAmplification.menu W make read) (i) :
    holds W N Tags.initial (approx i) := by
  induction i with
  | zero => exact basic _ _ _
  | succ i ih =>
    rw [unfoldAt]
    have c := Height.chainClosed good i
    have tr : ∀ z, Closed z → Tree (ap (constant (approx i)) z) := by
      intro z cz
      rw [constant,eval (constFin _) cz]
      exact finite i
    apply (choice (show Ty.ok 0 I from ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩)
      a (constClosed c) cb tr).mpr
    refine ⟨Tags.tiny,?_,?_,?_⟩
    · apply a I
      intro h
      exact (show ¬ Probes.limit make < 1 by decide) h.2.2.1
    · intro x cx _
      rwa [constant,eval (constFin _) cx]
    intro _ _ _ _ _ _ _
    rw [Tags.apBot,Tags.apBot]
    exact Tags.tiny.base

theorem distinct (i) : loop ≠ approx i := by
  intro e
  have h := finitePass (W := Diagonal.full) (fun _ _ _ => trivial) i
  rw [← e] at h
  exact fails (W := Diagonal.full) trivial h

theorem boundary {W : Policy} (a : CarrierAmplification.menu W make read) :
    (∀ i, holds W N Tags.initial (approx i)) ∧
    ¬ holds W N Tags.initial loop ∧
    branch loop = loop ∧ ap (raw I read) loop = LayerRecovery.ask I loop bot ∧
    ¬ CarrierAmplification.fits W N I (constant loop) bot := by
  have g := fails (CarrierAmplification.free a _)
  refine ⟨finitePass a,g,equation,recoveredLoop,?_⟩
  rintro ⟨q,_,j,_⟩
  have t := j _ cb q.base
  rw [constant,eval (constFin _) cb] at t
  exact g t

end F17.LayerRecovery.Cycle
