import FrontierResearch.BoundArguments.Application

/-! Normal and neutral forms share one inductive type. The two checks
below use the binder depth since entering the first term argument. -/
namespace F17.BoundArguments
open Pure.Model Diagonal Probes
open Tags (extendAt cp eval ap)
open Instances (sign)
open Returning (endsAt)

inductive Form : Bool → Nat → List Ty → Tm → Ty → Prop where
  | var {k} {Γ : List Ty} {j : Nat} {a} : Γ[j]? = some a → Form false k Γ (.var j) a
  | app {k Γ f x a b} : Form false k Γ f (.arr a b) → Form true k Γ x a →
      Form false k Γ (.app f x) b
  | inst {k Γ f a b} : Form false k Γ f (.all b) → Ty.ok k a →
      Form false k Γ (.inst f a) (Ty.put 0 a b)
  | lam {k Γ a b t} : Ty.ok k a → Form true k (a :: Γ) t b → Form true k Γ (.lam a t) (.arr a b)
  | gen {k Γ t b} : Form true (k+1) (Γ.map (Ty.liftAt 0)) t b → Form true k Γ (.gen t) (.all b)
  | input {k} {Γ : List Ty} {j : Nat} {a} : Γ[j]? = some a → Γ.length = j+1 → Form true k Γ (.var j) a
  | atom {k Γ t j} : Form false k Γ t (.var j) → Form true k Γ t (.var j)

theorem Form.typed {z k Γ m t} (p : Form z k Γ m t) : Has k Γ m t := by
  induction p with
  | var h => exact .var h
  | app _ _ u v => exact .app u v
  | inst _ o u => exact .inst u o
  | lam o _ u => exact .lam o u
  | gen _ u => exact .gen u
  | input h _ => exact .var h
  | atom _ u => exact u

/-- A local head or a previous carrier pattern on this very head spine. -/
def localHead (n : Ty) (u : Nat) : Tm → Prop
  | .var j => j < u
  | .app f _ => localHead n u f
  | .inst f a => localHead n u f ∨ pattern n a
  | _ => False

/-- A bare operand bound in an argument, with a positive occurrence
of the instantiated variable in the actual universal's body. -/
def uses (n : Ty) (u d k : Nat) (Γ : List Ty) : Tm → Prop
  | .var _ => False
  | .app f x => uses n u d k Γ f ∨ uses n u d k Γ x
  | .inst f a => uses n u d k Γ f ∨ localHead n u f ∧
      ∃ j b, a = .var j ∧ j < d ∧ Has k Γ f (.all b) ∧ ¬ sign false 0 b
  | .lam a m => uses n (u+1) d k (a :: Γ) m
  | .gen m => uses n u (d+1) (k+1) (Γ.map (Ty.liftAt 0)) m

/-- Initial introductions bind no marked variables. Once the head
is reached, every binder in its arguments is marked. -/
def exposed (n : Ty) (k : Nat) (Γ : List Ty) : Tm → Prop
  | .lam a m => exposed n k (a :: Γ) m
  | .gen m => exposed n (k+1) (Γ.map (Ty.liftAt 0)) m
  | m => uses n 0 0 k Γ m

theorem atHead {n k Γ m t} (p : Form false k Γ m t) :
    exposed n k Γ m ↔ uses n 0 0 k Γ m := by
  cases p <;> rfl

/-- The constructor input is the oldest term variable. -/
def startEnv (Γ : List Ty) (ρ : Env) := ∃ j, Γ.length = j+1 ∧ ρ j = Tags.bot

theorem startEnv.push {Γ ρ} (h : startEnv Γ ρ) (a x) : startEnv (a :: Γ) (Pure.Model.push x ρ) := by
  obtain ⟨j,y,k⟩ := h
  exact ⟨j+1,by simp [y],k⟩

theorem startEnv.lift {Γ ρ} (h : startEnv Γ ρ) :
    startEnv (Γ.map (Ty.liftAt 0)) ρ := by simpa [startEnv] using h

def env (U V σ) (u : Nat) (Γ : List Ty) (ρ : Env) :=
  ∀ j a, Γ[j]? = some a → side U V false a σ (ρ j) ∧ (¬ j < u → holds U a σ (ρ j))

theorem direct {n w l τ σ f a b} (o : legal τ) (h : agrees (big n w l) τ σ)
    (no : ¬ pattern n a) (v : holds (big n w l) (.all b) σ f) :
    holds (big n w l) (Ty.put 0 a b) σ (ap f (code (fill τ a 0))) := by
  rw [Diagonal.substitute]
  apply v _ (filledClosed o _ _)
  by_cases z : ∃ j, a = Ty.var j
  · obtain ⟨j,rfl⟩ := z
    simpa [fill,interp,holds] using h j
  exact fun y => False.elim (no ⟨z,τ,o,y⟩)

end F17.BoundArguments
