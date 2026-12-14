import FrontierResearch.FilteredPairs.Relation

namespace F17.Layered.PairLaw.Filtered
open Pure.Model
open Tags (Can Assignment codes ap bot cb cp closedAp)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open CombinedCalls (trial)
open Paired (pair mark Trial reportAt)
open Cofinal (total)
open Diagonal (legal Assign fill)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem miss {μ ν w}
    (h : Refine.holds 0 (H a) (add total μ) (add (name (large a)) ν) w) :
    w ≠ FixedPrefix.Separation.read := by
  rintro rfl
  have first : low (Q a) (add total μ) (Cofinal.probe 0) := by
    intro i _ X f cf pf g cg pg l cl pl
    trivial
  have bad : Diagonal.answer.holds (ap (ap FixedPrefix.Separation.read (Cofinal.probe 0)) bot) :=
    h _ (Cofinal.pc _) first (Refine.passes 0 a μ) bot cb (name a).base
  rw [FixedPrefix.Separation.read, Tags.eval FixedPrefix.Separation.fin (Cofinal.pc _),
      FixedPrefix.Separation.out, Cofinal.on,Cofinal.fire Joins.ci Joins.ci cb cb] at bad
  exact Cofinal.runs bad

theorem trialPass (c j σ π δ μ ν) :
    holds c j N σ π δ μ ν bot ((trial j).probe 0) := by
  intro t _ i p e b d q perm w cw _ _ _ hw y cy _
  rw [Trial.picks,Tags.apBot,Tags.apBot]
  split
  · next hit =>
    have hi : i = j+2 := hit.1
    obtain ⟨rfl,rfl⟩ := perm.2 hi
    rw [reportAt cw cy]
    rcases perm.1.2.1 with u|⟨k,eq,_,_,_,passes⟩
    · omega
    exact (passes w (miss hw)).2.2
  · rw [run,Tags.apBot,Tags.apBot]
    exact q.base

def choices (c j) (τ : Assign) (ζ : Env) (σ : Relations) (π : Assignment)
    (δ : Table) (μ ν : Assignment) :=
  ∀ k, ∃ i, ζ k = codes.get i ∧ allow c j (τ k) i (π k) (fun r => δ r k) (μ k) (ν k) (σ k)

theorem assign {c j τ ζ σ π δ μ ν} (l : legal τ) (v : choices c j τ ζ σ π δ μ ν)
    (ev : Eventually π δ) (t : Ty) :
    ∃ i, Tags.tag t ζ = codes.get i ∧ allow c j (fill τ t 0) i (lowCan t π)
      (interp t δ) (lowCan t μ) (Refine.pred 0 t μ ν) (pred c j t σ π δ μ ν) := by
  by_cases k : ∃ k, t = Ty.var k
  · obtain ⟨k,rfl⟩ := k
    obtain ⟨i,e,p⟩ := v k
    refine ⟨i,e,?_⟩
    simp only [fill,Nat.not_lt_zero,if_false,Nat.sub_zero]
    exact p
  refine ⟨0,?_,⟨?_,.inl rfl,?_⟩,by intro eq; contradiction⟩
  · cases t with
    | var i => exact False.elim (k ⟨i,rfl⟩)
    | _ => rfl
  · obtain ⟨n,eq⟩ := ev
    refine ⟨n,fun r h => ?_⟩
    rw [interp,eq r h]
  intro eq
  have et := rigidN t ⟨k,τ,l,eq⟩
  subst t
  exact .inr ⟨j,Tags.basic _ _ _ _,Refine.basic _ _ _ _,trialPass c j σ π δ μ ν⟩

end F17.Layered.PairLaw.Filtered
