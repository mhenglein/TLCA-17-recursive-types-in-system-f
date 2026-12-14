import FrontierResearch.BoundArguments.Application

/-! Normal and neutral forms share one inductive type. The two checks
below use the binder depth since entering the first term argument. -/
namespace F17.BoundArguments
open Pure.Model Diagonal Probes
open Tags (extendAt cp eval)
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
  | atom {k Γ t j} : Form false k Γ t (.var j) → Form true k Γ t (.var j)

theorem Form.typed {z k Γ m t} (p : Form z k Γ m t) : Has k Γ m t := by
  induction p with
  | var h => exact .var h
  | app _ _ u v => exact .app u v
  | inst _ o u => exact .inst u o
  | lam o _ u => exact .lam o u
  | gen _ u => exact .gen u
  | atom _ u => exact u

/-- A bare operand bound in an argument, with a positive occurrence
of the instantiated variable in the actual universal's body. -/
def uses (d k : Nat) (Γ : List Ty) : Tm → Prop
  | .var _ => False
  | .app f x => uses d k Γ f ∨ uses d k Γ x
  | .inst f a => uses d k Γ f ∨ ∃ j b, a = .var j ∧ j < d ∧ Has k Γ f (.all b) ∧ ¬ sign false 0 b
  | .lam a m => uses d k (a :: Γ) m
  | .gen m => uses (d+1) (k+1) (Γ.map (Ty.liftAt 0)) m

/-- Initial introductions bind no marked variables. Once the head
is reached, every type binder in its arguments is marked. -/
def exposed (k : Nat) (Γ : List Ty) : Tm → Prop
  | .lam a m => exposed k (a :: Γ) m
  | .gen m => exposed (k+1) (Γ.map (Ty.liftAt 0)) m
  | m => uses 0 k Γ m

theorem atHead {k Γ m t} (p : Form false k Γ m t) :
    exposed k Γ m ↔ uses 0 k Γ m := by
  cases p <;> rfl

def env (U V σ) (Γ : List Ty) (ρ : Env) :=
  ∀ j a, Γ[j]? = some a → side U V false a σ (ρ j)

theorem sound {b i w l z k Γ m t} (e : endsAt 0 b) (v : i ∈ l) (r : rigid i)
    (p : Form z k Γ m t) (sz : limit m < width i) {d τ σ ρ}
    (a : ¬ uses d k Γ m) (o : legal τ) (h : agrees (big (.all b) w l) τ σ)
    (u : avoids i d τ) (g : Valid ρ)
    (s : env (big (.all b) w l) (small (.all b) w l i) σ Γ ρ) :
    side (big (.all b) w l) (small (.all b) w l i) z t σ (val m (coded τ) ρ) := by
  induction p generalizing d τ σ ρ with
  | var p => exact s _ _ p
  | app _ _ lf lx =>
    rw [limit,Nat.max_lt] at sz
    exact lf sz.1 (fun m => a (.inl m)) o h u g s _ (closedVal _ (valid _) g)
      (lx sz.2 (fun m => a (.inr m)) o h u g s)
  | @inst k Γ f t q lft _ ih =>
    rw [limit,Nat.max_lt] at sz
    rw [val,packed o]
    apply applyAt e v r o h u sz.2 _ (ih sz.1 (fun m => a (.inl m)) o h u g s)
    exact fun j eq lt => Classical.byContradiction fun z => a (.inr ⟨j,q,eq,lt,lft.typed,z⟩)
  | lam _ _ ih =>
    intro x c y
    rw [val,eval (finVal _ (Tags.fixed _) (Tags.change _)) c]
    apply ih sz a o h u (g.pushD c)
    intro j t m
    cases j with
    | zero => simp at m; subst t; exact y
    | succ j => exact s _ _ m
  | gen _ ih =>
    intro j ok q yes
    rw [val,eval (finVal _ (Tags.change _) (Tags.fixed _)) (show Closed (code j) from cp _),envEq]
    apply ih (d := d+1) sz a _ _ _ g
    · intro y t m
      rw [List.getElem?_map] at m
      obtain ⟨a,x,rfl⟩ := Option.map_eq_some_iff.mp m
      rw [shift]; exact s _ _ x
    · intro x; cases x with
      | zero => exact ok
      | succ x => exact o x
    · intro x; cases x with
      | zero => exact yes
      | succ x => exact h x
    · intro x lt; cases x with
      | zero => omega
      | succ x => exact u _ (Nat.le_of_succ_le_succ lt)
  | atom _ ih => exact ih sz a o h u g s

end F17.BoundArguments
