import FrontierResearch.SubstitutedReply.Substitution
import FrontierResearch.SelectedCalls.Fresh

namespace F17.SubstitutedReply
open Pure.Model Tags Tm
open Layered (low lowCan ΓD Good seed add name large)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint (H N)
open SelectedCalls (zero validZero)

-- Target variables k*, p and n are listed first. Δ may itself mention D.
def target (Δ : List Ty) := H a :: P N :: N :: Δ

structure Inputs (n : Nat) (Δ : List Ty) (τ : Types) (ρ : Terms) : Prop where
  fresh : τ 0 = a
  old : ∃ A, τ 3 = Ty.liftAt 0 A
  child : ρ 4 = var 2
  payload : ρ 10 = var 1
  types : ∀ i t, ΓD[i]? = some t → Has (n+1) (target Δ) (ρ i) (onTy τ t)

def terms := push ReplyFinite.handler zero
def extra (τ : Types) (S : Can) : Assignment := fun i => preds τ (add S seed) (i+1)

theorem legal : Allowed codes allTags zero := fun _ => ⟨0,trivial,rfl⟩
theorem valid : Valid terms := validZero.pushD ReplyFinite.closed

theorem head {τ : Types} (f : τ 0 = a) (S) :
    preds τ (add S seed) = add S (extra τ S) := by
  funext i
  cases i with
  | zero => simp only [preds,f]; cases S; rfl
  | succ => rfl

theorem good {n Δ τ ρ} (u : Inputs n Δ τ ρ) {S}
    (p : low (H a) (add S seed) ReplyFinite.handler) :
    Good (add S (extra τ S)) ΓD (labels τ zero) (values ρ zero terms) := by
  have h : Matches codes allTags (add S seed) (target Δ) terms := by
    intro i t e
    cases i with
    | zero => simp [target] at e; subst t; exact p
    | succ i => exact basic _ _ _ _
  refine ⟨fun i => closedTag _ validZero, fun i => closedVal _ validZero valid,
    fun i => allowedTag trivial legal (τ i), ?_⟩
  intro i t e
  have y := fundamental (u.types i t e) trivial validZero valid legal h
  change low (onTy τ t) (add S seed) _ at y
  rw [applied,head u.fresh] at y
  exact y

theorem totalMap {n Δ τ ρ} (u : Inputs n Δ τ ρ) (S) :
    Layered.Refine.TotalMap (extra τ S) (values ρ zero terms) := by
  have pass : low (H a) (add Cofinal.total seed) ReplyFinite.handler := by
    intro q cq pq
    trivial
  have h := (good u pass).p 2 (.arr a (.var 3)) rfl
  intro x cx
  have y := h x cx trivial
  obtain ⟨A,e⟩ := u.old
  change low (τ 3) (add Cofinal.total seed) _ at y
  change low (τ 3) (add S seed) _
  unfold low add at y ⊢
  rw [e,weaken] at y ⊢
  exact y

theorem miss {n Δ τ ρ m} (u : Inputs n Δ τ ρ) (hm : Has 4 ΓD m (H a)) :
    ¬ Conv (subst τ ρ m) (var 0) := by
  intro c
  have h := sound c validZero valid
  rw [evaluate] at h
  apply Layered.Refine.misses hm (good u (ReplyFinite.allowed I)) (totalMap u _) _ _ h
  · rw [values,u.payload]; rfl
  · rw [values,u.child]; rfl

end F17.SubstitutedReply
