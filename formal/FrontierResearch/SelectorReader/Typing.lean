import FrontierResearch.SelectorReader.Policy

/-! The entire open typing lemma, with literal interpretation of
every type argument. Adapted from Diagonal.Typing and ProperSubtree.Patterns. -/
namespace F17.SelectorReader
open Pure.Model
open Tags (Assignment Can extendAt ap cp bot cb eval)
open Diagonal (Assign legal fill filledClosed extend)
open ProperSubtree (Scope covers root)

def agrees (W : Policy) (τ : Assign) (σ : Assignment) := ∀ i, W (τ i) (σ i)

def accepts (W V : Policy) :=
  ∀ {τ σ}, legal τ → agrees W τ σ → ∀ a, W (fill τ a 0) (interp V a σ)

theorem instantiate {W} (s : accepts W W) {τ σ} (l : legal τ) (u : agrees W τ σ)
    {b v} (p : holds W (.all b) σ v) (a) :
    holds W (Ty.put 0 a b) σ (ap v (tag a (coded τ))) := by
  rw [packed l,substitute]
  exact p _ (filledClosed l _ _) _ (s l u a)

theorem valid (τ : Assign) : Valid (coded τ) := fun _ => cp _

theorem envEq (τ t) : push (code t) (coded τ) = coded (extend t τ) := by
  funext i; cases i <;> rfl

def matchesEnv (W σ) (Γ : List Ty) (ρ : Env) :=
  ∀ i a, Γ[i]? = some a → holds W a σ (ρ i)

theorem typing {W} (u : accepts W W) {k Γ m t} (p : Has k Γ m t)
    {τ σ ρ} (l : legal τ) (h : agrees W τ σ) (r : Valid ρ) (v : matchesEnv W σ Γ ρ) :
    holds W t σ (val m (coded τ) ρ) := by
  induction p generalizing τ σ ρ with
  | var e => exact v _ _ e
  | app _ _ a b =>
    exact a l h r v _ (closedVal _ (valid τ) r)
      (b l h r v)
  | lam _ _ a =>
    intro x hx w
    rw [val,eval (finVal _ (Tags.fixed _) (Tags.change _)) hx]
    apply a l h (r.pushD hx)
    intro i t e
    cases i with
    | zero => simp at e; subst t; exact w
    | succ j => exact v _ _ e
  | @inst k Γ f a b e _ ih =>
    exact instantiate u l h (ih l h r v) a
  | gen _ p =>
    intro i o c w
    rw [val,eval (finVal _ (Tags.change _) (Tags.fixed _)) (show Closed (code i) from cp _),
      envEq]
    apply p _ _ r
    · intro j a e
      rw [List.getElem?_map] at e
      obtain ⟨b,x,g⟩ := Option.map_eq_some_iff.mp e
      subst a
      rw [weaken]; exact v j b x
    · intro j; cases j with
      | zero => exact o
      | succ j => exact l j
    · intro j; cases j with
      | zero => exact w
      | succ j => exact h j

def raw (t m) := val m (coded (fun _ => t)) Stream.Raw.empty
def start (t c) := ap (raw t c) bot

theorem closedRaw (t m) : Closed (raw t m) := closedVal _ (valid _) Stream.Raw.valid

theorem typed {W t m a q} (s : accepts W W) (o : Ty.ok 0 t) (k : W t q)
    (p : Has 0 [] m a) : holds W a (fun _ => q) (raw t m) :=
  typing s p (fun _ => o) (fun _ => k) Stream.Raw.valid (by intro i b e; simp at e)

structure Bridge (s : Scope) (W V : Policy) : Prop where
  pos : ∀ {t q}, s true t → W t q → ∀ x, holds V t initial x → q.holds x
  neg : ∀ {t q}, s false t → W t q → ∀ x, q.holds x → holds V t initial x

def root (s : Scope) (p : Bool) (a t : Ty) :=
  (∃ i, a = .var i) → t.ok 0 → s p t

theorem compareFill {s W V} (b : Bridge s W V) {τ} (l : legal τ)
    (a d σ x) (h : ∀ i, W (τ i) (σ (i+d))) :
    (root s true a (fill τ a d) → covers s true (fill τ a d) →
      holds V (fill τ a d) σ x → holds V a σ x) ∧
    (root s false a (fill τ a d) → covers s false (fill τ a d) →
      holds V a σ x → holds V (fill τ a d) σ x) := by
  induction a generalizing d σ x with
  | var i =>
    by_cases e : i < d
    · simp [fill,e]
    rw [fill,if_neg e,holds,fixed (l _) V σ initial]
    have w := h (i-d)
    rw [Nat.sub_add_cancel (Nat.le_of_not_lt e)] at w
    exact ⟨fun z _ => b.pos (z ⟨i,rfl⟩ (l _)) w x,
      fun z _ => b.neg (z ⟨i,rfl⟩ (l _)) w x⟩
  | arr a c ha hc =>
    constructor
    · intro _ r f y cy uy
      exact (hc d σ _ h).1 (fun _ => r.2.1) r.2.2
        (f y cy ((ha d σ _ h).2 (fun _ => r.1.1) r.1.2 uy))
    · intro _ r f y cy uy
      exact (hc d σ _ h).2 (fun _ => r.2.1) r.2.2
        (f y cy ((ha d σ _ h).1 (fun _ => r.1.1) r.1.2 uy))
  | all a ih =>
    have g (q) : ∀ i, W (τ i) (extendAt 0 q σ (i+(d+1))) := fun i => h i
    constructor
    · intro _ r f j oj q w
      exact (ih (d+1) _ _ (g q)).1 (fun _ => r.1) r.2 (f j oj q w)
    · intro _ r f j oj q w
      exact (ih (d+1) _ _ (g q)).2 (fun _ => r.1) r.2 (f j oj q w)

theorem patternPasses {s W V} (b : Bridge s W V) {τ σ} (l : legal τ)
    (h : agrees W τ σ) {a t} (v : ¬ ∃ i, a = Ty.var i) (e : fill τ a 0 = t)
    (r : covers s true t) {x} (y : holds V t initial x) (o : t.ok 0) :
    holds V a σ x := by
  rw [fixed o V initial σ] at y
  subst t
  exact (compareFill b l a 0 σ x h).1 (fun z => False.elim (v z)) r y

end F17.SelectorReader
