import FrontierResearch.Diagonal.Receiver

/-! Lift the typing lemma through an arbitrary check on occurrences
of instantiation. All the checks are made at actual typing judgments. -/
namespace F17.Diagonal
open Pure.Model
open Tags (Assignment extendAt ap cp bot cb eval initial)

abbrev Sites := Ty → Ty → Prop

def contains (s : Sites) (k : Nat) (Γ : List Ty) : Tm → Prop
  | .var _ => False
  | .app f x => contains s k Γ f ∨ contains s k Γ x
  | .lam a t => contains s k (a :: Γ) t
  | .inst f a => contains s k Γ f ∨ (∃ b, Has k Γ f (.all b) ∧ s a b)
  | .gen t => contains s (k+1) (Γ.map (Ty.liftAt 0)) t

abbrev Assign := Nat → Ty
def legal (τ : Assign) := ∀ i, (τ i).ok 0
def agrees (W : Policy) (τ : Assign) (σ : Assignment) := ∀ i, W (τ i) (σ i)

def permits (W : Policy) (s : Sites) :=
  ∀ {a b τ σ f}, legal τ → agrees W τ σ → ¬ s a b → holds W (.all b) σ f →
  holds W b (extendAt 0 (interp W a σ) σ) (ap f (code (fill τ a 0)))

def extend (t : Ty) (τ : Assign) : Assign
  | 0 => t
  | i+1 => τ i

theorem valid (τ : Assign) : Valid (coded τ) := fun _ => cp _

theorem envEq (τ t) : push (code t) (coded τ) = coded (extend t τ) := by
  funext i; cases i <;> rfl

def matchesEnv (W σ) (Γ : List Ty) (ρ : Env) :=
  ∀ i a, Γ[i]? = some a → holds W a σ (ρ i)

theorem typing {W s} (u : permits W s) {k Γ m t} (p : Has k Γ m t) (n : ¬ contains s k Γ m)
    {τ σ ρ} (l : legal τ) (h : agrees W τ σ) (r : Valid ρ) (v : matchesEnv W σ Γ ρ) :
    holds W t σ (val m (coded τ) ρ) := by
  induction p generalizing τ σ ρ with
  | var e => exact v _ _ e
  | app _ _ a b =>
    exact a (fun q => n (.inl q)) l h r v _ (closedVal _ (valid τ) r)
      (b (fun q => n (.inr q)) l h r v)
  | lam _ _ a =>
    intro x hx w
    rw [val,eval (finVal _ (Tags.fixed _) (Tags.change _)) hx]
    apply a n l h (r.pushD hx)
    intro i t e
    cases i with
    | zero => simp at e; subst t; exact w
    | succ j => exact v _ _ e
  | @inst k Γ f a b e _ ih =>
    rw [val,packed l,substitute]
    exact u l h (fun q => n (.inr ⟨b,e,q⟩)) (ih (fun q => n (.inl q)) l h r v)
  | gen _ p =>
    intro i o c w
    rw [val,eval (finVal _ (Tags.change _) (Tags.fixed _)) (show Closed (code i) from cp _),
      envEq]
    apply p n _ _ r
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

def base (n : Ty) : Assign := fun _ => other n
def raw (n m) := val m (coded (base n)) Stream.Raw.empty

theorem legalBase (n) : legal (base n) := fun _ => (differs n).1
theorem closedRaw (n m) : Closed (raw n m) := closedVal m (valid _) Stream.Raw.valid

theorem normal {m t} (p : Has 0 [] m t) (n) :
    holds full t initial (raw n m) := by
  let s : Sites := fun _ _ => False
  have u : permits full s := fun l _ _ g => g _ (filledClosed l _ _) _ trivial
  refine typing u p ?_ (legalBase n) (fun _ => trivial) Stream.Raw.valid (by intro i a e; simp at e)
  suffices q : ∀ k Γ, ¬ contains s k Γ m from q 0 []
  clear p
  induction m <;> simp_all [contains,s]

end F17.Diagonal
