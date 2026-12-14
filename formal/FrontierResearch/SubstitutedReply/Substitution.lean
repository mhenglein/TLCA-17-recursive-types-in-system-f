import FrontierResearch.AllPredicates.Miss

/-! Simultaneous substitution for the two independent de Bruijn contexts.
The substitution terms are already written in the target context. -/
namespace F17.SubstitutedReply
open Pure.Model Tags
open Layered (low lowCan add)

abbrev Types := Nat → Ty
abbrev Terms := Nat → Tm

def keepTy (τ : Types) : Types
  | 0 => .var 0
  | i+1 => (τ i).liftAt 0

def keepTm (ρ : Terms) : Terms
  | 0 => .var 0
  | i+1 => (ρ i).liftAt 0

def across (ρ : Terms) : Terms := fun i => (ρ i).liftTy 0

def onTy (τ : Types) : Ty → Ty
  | .var i => τ i
  | .arr a b => .arr (onTy τ a) (onTy τ b)
  | .all b => .all (onTy (keepTy τ) b)

def subst (τ : Types) (ρ : Terms) : Tm → Tm
  | .var i => ρ i
  | .app f x => .app (subst τ ρ f) (subst τ ρ x)
  | .inst f t => .inst (subst τ ρ f) (onTy τ t)
  | .lam t b => .lam (onTy τ t) (subst τ (keepTm ρ) b)
  | .gen b => .gen (subst (keepTy τ) (across ρ) b)

def preds (τ : Types) (π : Assignment) : Assignment := fun i => lowCan (τ i) π
def labels (τ : Types) (ξ : Env) : Env := fun i => tag (τ i) ξ
def values (ρ : Terms) (ξ r : Env) : Env := fun i => val (ρ i) ξ r

theorem predUp (τ π c) :
    preds (keepTy τ) (add c π) = add c (preds τ π) := by
  funext i
  cases i with
  | zero => cases c; rfl
  | succ i =>
    change interp codes allTags ((τ i).liftAt 0) (extendAt 0 c π) = interp codes allTags (τ i) π
    unfold interp
    congr 1
    exact weaken _ _ _ _ _ _

theorem applied (τ π t) : low (onTy τ t) π = low t (preds τ π) := by
  induction t generalizing τ π with
  | var => rfl
  | arr a b ha hb =>
    funext f
    change (∀ x, Closed x → low (onTy τ a) π x → low (onTy τ b) π (ap f x)) =
      (∀ x, Closed x → low a (preds τ π) x → low b (preds τ π) (ap f x))
    rw [ha,hb]
  | all b hb =>
    funext f
    apply propext
    change (∀ i, allTags i → ∀ c, low (onTy (keepTy τ) b) (add c π) (ap f (codes.get i))) ↔
      (∀ i, allTags i → ∀ c, low b (add c (preds τ π)) (ap f (codes.get i)))
    simp only [hb,predUp]

theorem tagApplied (τ ξ t) : tag (onTy τ t) ξ = tag t (labels τ ξ) := by
  cases t <;> rfl

theorem labelsUp (τ ξ x) :
    labels (keepTy τ) (push x ξ) = push x (labels τ ξ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => rw [← insert_zero]; exact tagUp _ _ _ _

theorem termsUp (ρ ξ r x) :
    values (keepTm ρ) ξ (push x r) = push x (values ρ ξ r) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => rw [← insert_zero]; exact upTm _ _ _ _ _

theorem over (ρ ξ r x) : values (across ρ) (push x ξ) r = values ρ ξ r := by
  funext i
  rw [← insert_zero]
  exact upTy _ _ _ _ _

theorem evaluate (τ ρ ξ r m) :
    val (subst τ ρ m) ξ r = val m (labels τ ξ) (values ρ ξ r) := by
  induction m generalizing τ ρ ξ r with
  | var => rfl
  | app f x hf hx => simp only [subst,val,hf,hx]
  | inst f t hf => simp only [subst,val,hf,tagApplied]
  | lam t b hb => simp only [subst,val,hb,termsUp]
  | gen b hb => simp only [subst,val,hb,over,labelsUp]

end F17.SubstitutedReply
