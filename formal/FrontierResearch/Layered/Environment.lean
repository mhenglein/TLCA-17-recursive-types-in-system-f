import FrontierResearch.Layered.Admission

/-! Lower arguments use ordinary typing at each actual subterm. -/
namespace F17.Layered
open Pure.Model
open Tags (ap bot cb cp codes closedAp extendAt initial Can Assignment)
open Diagonal (code coded base valid)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

structure Good (π : Assignment) (Γ : List Ty) (ζ s : Env) : Prop where
  g : Valid ζ
  r : Valid s
  l : Tags.Allowed codes Tags.allTags ζ
  p : Tags.Matches codes Tags.allTags π Γ s

namespace Good
variable {π Γ ζ s} (v : Good π Γ ζ s)
include v

theorem tm (t) {x} (cx : Closed x) (px : low t π x) :
    Good π (t :: Γ) ζ (push x s) := by
  refine ⟨v.g,v.r.pushD cx,v.l,?_⟩
  intro i u e
  cases i with
  | zero => simp at e; subst u; exact px
  | succ j => exact v.p _ _ e

theorem ty (i d) : Good (extendAt 0 (name d) π) (Γ.map (Ty.liftAt 0))
    (push (codes.get i) ζ) s := by
  refine ⟨v.g.pushD (codes.valid i),v.r,?_,?_⟩
  · intro j; cases j with
    | zero => exact ⟨i,trivial,rfl⟩
    | succ k => exact v.l k
  intro j a e
  rw [List.getElem?_map] at e
  obtain ⟨b,x,rfl⟩ := Option.map_eq_some_iff.mp e
  rw [Tags.weaken]
  exact v.p j b x

theorem get (k t m) (h : Has k Γ m t) : low t π (Tags.val m ζ s) :=
  Tags.fundamental h trivial v.g v.r v.l v.p

end Good

def ΓA := [H a,P N]
def ΓB := [FiniteSpecialisation.Joint.L a,Ty.arr (.var 1) a,Ty.arr a (.var 1),H (.var 1),P N]
def ΓK := FiniteSpecialisation.Joint.K a :: ΓB
def ΓN := N :: ΓK
def ΓZ := a :: ΓN.map (Ty.liftAt 0)
def ΓD := FiniteSpecialisation.Joint.L a :: Ty.arr (.var 3) a :: Ty.arr a (.var 3) :: ΓZ.map (Ty.liftAt 0)

theorem start : Good seed [] Stream.Raw.empty Stream.Raw.empty :=
  ⟨ce,ce,fun _ => ⟨0,trivial,rfl⟩,by intro i a h; simp at h⟩

theorem respond {sample : Sample} {x m d D i t q ξ ζ ρ s π}
    (perm : sample.withOutput x t i D q) (g : Valid ξ) (v : Good (extendAt 0 (name D) π) ΓD ζ s) (r : Valid ρ)
    (z : (chosen d).holds (ρ 4))
    (ne : i = 1 → D = large d → Tags.val m ζ s ≠ sample.value) :
    q.holds (run (run (ρ 4) (codes.get i) (code t))
      (Tags.val m ζ s) (val m ξ ζ ρ s)) := by
  change ρ 4 = bot ∨ ρ 4 = probe d at z
  rcases z with e|e
  · simp only [e,run,Tags.apBot]; exact q.base
  rw [e,picks]
  split
  · next hit =>
    obtain ⟨y,eq,u,o⟩ := perm.1 hit.1
    have ye := inj (eq.symm.trans hit.2)
    subst y
    rw [give (Tags.closedVal _ v.g v.r) (closed _ g v.g r v.r)]
    exact o _ (ne hit.1 u)
  simp only [run,Tags.apBot]
  exact q.base

theorem indirect {d D i t q ξ ζ ρ s π}
    (perm : W t i D q) (g : Valid ξ) (v : Good (extendAt 0 (name D) π) ΓD ζ s) (r : Valid ρ)
    (z : (chosen d).holds (ρ 4))
    (f : ∀ x, Closed x → (name D).holds x → (name d).holds (ap (s 2) x))
    (b : ∀ x, Closed x → (name d).holds x → (name D).holds (ap (s 1) x))
    (h : low (H a) (extendAt 0 (name d) seed) (s 9)) :
    q.holds (run (run (ρ 4) (codes.get i) (code t))
      (Tags.val Live.reply ζ s) (val Live.reply ξ ζ ρ s)) := by
  apply respond (sample := reader) perm g v r z
  intro _ e
  subst D
  exact replyNe v.g v.r f b h

end F17.Layered
