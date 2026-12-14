import FrontierResearch.LinkedCalls.Argument

/-! A path starts at an actual match. It follows only the function
of each application and records the failure at every intermediate type. -/
namespace F17.LinkedCalls
open Pure.Model Diagonal Probes BoundArguments
open Tags (Assignment)

def bounded (τ : Assign) := ∃ d, ∀ j, width (τ j) ≤ d

theorem bounded.extend {τ} (b : bounded τ) (i) : bounded (Diagonal.extend i τ) := by
  obtain ⟨d,h⟩ := b
  refine ⟨max (width i) d,?_⟩
  intro j
  cases j with
  | zero => exact Nat.le_max_left _ _
  | succ j => exact Nat.le_trans (h j) (Nat.le_max_right _ _)

def test (n : Ty) (τ : Assign) (k : Nat) (i : Ty) :=
  Fresh n i ∧ avoids i 0 τ ∧ k < width i

theorem available {τ} (b : bounded τ) (n k) : ∃ i, test n τ k i := by
  obtain ⟨d,h⟩ := b
  let u := max d (max (width n) k)
  have s : spare u 0 ∈ supply u 0 := by simp [supply]
  obtain ⟨o,r,l⟩ := fresh s
  refine ⟨_,⟨o,r,?_⟩,?_,?_⟩
  · intro e
    rw [e] at l
    unfold u at *
    omega
  · intro j _ e
    have z := h j
    rw [e] at z
    unfold u at *
    omega
  · unfold u at *
    omega

theorem test.lower {n τ k i j} (h : test n τ k i) (e : j ≤ k) : test n τ j i :=
  ⟨h.1,h.2.1,Nat.lt_of_le_of_lt e h.2.2⟩

abbrev Places := Nat → List Ty → Tm → Tm → Prop

def find (s : Places) (k : Nat) (Γ : List Ty) : Tm → Prop
  | .var _ => False
  | .inst f _ => find s k Γ f
  | .app f x => find s k Γ f ∨ find s k Γ x ∨ s k Γ f x
  | .lam a m => find s k (a :: Γ) m
  | .gen m => find s (k+1) (Γ.map (Ty.liftAt 0)) m

theorem map {s t : Places} (r : ∀ k Γ f x, s k Γ f x → t k Γ f x)
    {k Γ m} (p : find s k Γ m) : find t k Γ m := by
  induction m generalizing k Γ with
  | var => contradiction
  | lam _ _ h | inst _ _ h | gen _ h => exact h p
  | app _ _ h g => exact Or.imp h (Or.imp g (r _ _ _ _)) p

/-- The easily checked syntactic consequence. -/
def chain (n : Ty) (k : Nat) (Γ : List Ty) : Tm → Prop
  | .app f _ => chain n k Γ f
  | .inst f a => chain n k Γ f ∨ ∃ b, Has k Γ f (.all b) ∧ critical n false a b
  | _ => False

def pair (n : Ty) : Places := fun k Γ f x =>
  chain n k Γ f ∧ (∃ a, Has k Γ x a ∧ ¬ Probes.check true a) ∧ uses n 0 0 k Γ x

def linked (n : Ty) (m : Tm) := find (pair n) 0 [] m

structure Context (n : Ty) (w : D) (Γ : List Ty) (τ : Assign) (σ : Assignment) (ρ : Env) : Prop where
  legal : Diagonal.legal τ
  agrees : Diagonal.agrees (main n w) τ σ
  valid : Valid ρ
  matchesEnv : Diagonal.matchesEnv (main n w) σ Γ ρ
  bounded : LinkedCalls.bounded τ
  zero : startEnv Γ ρ

structure Lost (n : Ty) (w : D) (τ : Assign) (σ : Assignment) (ρ : Env)
    (k : Nat) (Γ : List Ty) (m : Tm) (t : Ty) : Prop where
  form : Form false k Γ m t
  miss : ¬ holds (main n w) t σ (val m (coded τ) ρ)
  mixed : ¬ Probes.check false t

/-- Every step has the same assignment. The first lost test is
an unsafe instantiation at the carrier with a passing function. -/
inductive Path (n : Ty) (w : D) (τ : Assign) (σ : Assignment) (ρ : Env)
    (k : Nat) (Γ : List Ty) : Tm → Ty → Prop where
  | first {f a b} : Form false k Γ f (.all b) → holds (main n w) (.all b) σ (val f (coded τ) ρ) →
      critical n false a b → fill τ a 0 = n →
      Lost n w τ σ ρ k Γ (.inst f a) (Ty.put 0 a b) →
      Path n w τ σ ρ k Γ (.inst f a) (Ty.put 0 a b)
  | inst {f a b} : Path n w τ σ ρ k Γ f (.all b) →
      Lost n w τ σ ρ k Γ (.inst f a) (Ty.put 0 a b) →
      Path n w τ σ ρ k Γ (.inst f a) (Ty.put 0 a b)
  | app {f x a b} : Path n w τ σ ρ k Γ f (.arr a b) →
      Lost n w τ σ ρ k Γ (.app f x) b → Path n w τ σ ρ k Γ (.app f x) b

theorem Path.chain {n w τ σ ρ k Γ m t} (p : Path n w τ σ ρ k Γ m t) :
    LinkedCalls.chain n k Γ m := by
  induction p with
  | first h _ g _ _ => exact .inr ⟨_,h.typed,g⟩
  | inst _ _ h => exact .inl h
  | app _ _ h => exact h

def weak (n w i τ σ ρ t m) :=
  side (main n w) (privateAt n w i) false t σ (val m (coded τ) ρ)

def strong (n w i τ σ ρ t m) :=
  side (main n w) (privateAt n w i) true t σ (val m (coded τ) ρ)

def live (n : Ty) (w : D) : Places := fun k Γ f x =>
  ∃ τ σ ρ a b, Context n w Γ τ σ ρ ∧ Path n w τ σ ρ k Γ f (.arr a b) ∧
    Form true k Γ x a ∧ holds (main n w) a σ (val x (coded τ) ρ) ∧
    (¬ holds (main n w) b σ (val (.app f x) (coded τ) ρ)) ∧
    (¬ Probes.check true a) ∧ uses n 0 0 k Γ x ∧
    ∀ d, ∃ i, test n τ d i ∧ weak n w i τ σ ρ (.arr a b) f ∧
      (¬ strong n w i τ σ ρ a x) ∧ ¬ weak n w i τ σ ρ b (.app f x)

theorem live.pair {n w k Γ f x} (p : live n w k Γ f x) : LinkedCalls.pair n k Γ f x := by
  obtain ⟨_,_,_,_,_,_,path,h,_,_,bad,inner,_⟩ := p
  exact ⟨path.chain,⟨_,h.typed,bad⟩,inner⟩

end F17.LinkedCalls
