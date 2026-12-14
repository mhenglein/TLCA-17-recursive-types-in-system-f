import FrontierResearch.ExactResources.Application
import FrontierResearch.SwappedModels.Meaning

/-! Both abstractions extend the cost monoid by a fresh multiset
coordinate. Naturality lets us evaluate that coordinate later. -/
namespace F17.ExactResources
open Cost
open SwappedModels (add front next head tail)

variable {A B R S : Type} [Cost R] [Cost S]


abbrev Env (A R : Type) := Nat → Value A R
def onEnv {P Q : Type} (f : P → Q) (ρ : Nat → P) : Nat → Q := fun i => f (ρ i)
def shift (B : Type) (ρ : Env A R) := onEnv (liftV B) ρ
def push (ρ : Env A R) := front (fresh A R) (shift A ρ)
def noneV (A R : Type) : Value A R := fun _ _ => False
def empty (A R : Type) : Env A R := fun _ => noneV A R

theorem onAdd {P Q : Type} (f : P → Q) (ρ t k) :
    onEnv f (add k t ρ) = add k (f t) (onEnv f ρ) := by
  funext i
  unfold onEnv add
  split <;> first | rfl | (split <;> rfl)

def tag (a : Ty) (ξ : Env A R) : Value A R :=
  match a with
  | .var i => ξ i
  | _ => noneV A R

variable (w : Web)

def val (w : Web) : Tm → {R : Type} → [Cost R] → Env w.L R → Env w.D R → Value w.D R
  | .var i, _, _, _, ρ => ρ i
  | .app f x, _, _, ξ, ρ => ap w.tm (val w f ξ ρ) (val w x ξ ρ)
  | .inst f t, _, _, ξ, ρ => ap w.ty (val w f ξ ρ) (tag t ξ)
  | .lam _ b, _, _, ξ, ρ => absV w.tm (val w b (shift w.D ξ) (push ρ))
  | .gen b, _, _, ξ, ρ => absV w.ty (val w b (push ξ) (shift w.L ρ))

theorem sendNone (c : Change R S) :
    send c (noneV A R) = noneV A S := by funext a s; simp [send,noneV]

theorem sendTag (c : Change R S) (a : Ty) (ξ : Env A R) :
    send c (tag a ξ) = tag a (onEnv (send c) ξ) := by
  cases a with
  | var i => rfl
  | _ => exact sendNone c

theorem sendShift (B : Type) (c : Change R S) (ρ : Env A R) :
    onEnv (send (more B c)) (shift B ρ) = shift B (onEnv (send c) ρ) :=
  funext fun _ => sendLift _ _ _

theorem sendPush (c : Change R S) (ρ : Env A R) :
    onEnv (send (more A c)) (push ρ) = push (onEnv (send c) ρ) := by
  rw [push,front,onAdd,sendShift,sendFresh];rfl

theorem natural (m) (c : Change R S) (ξ ρ) :
    send c (val w m ξ ρ) = val w m (onEnv (send c) ξ) (onEnv (send c) ρ) := by
  induction m generalizing R S with
  | var i => rfl
  | app f x hf hx => rw [val,val,sendApp,hf,hx]
  | inst f a hf => rw [val,val,sendApp,hf,sendTag]
  | lam a b h => rw [val,val,sendAbs,h,sendShift,sendPush]
  | gen b h => rw [val,val,sendAbs,h,sendShift,sendPush]

theorem shifted (B) (m) (ξ : Env w.L R) (ρ) :
    val w m (shift B ξ) (shift B ρ) = liftV B (val w m ξ ρ) := by
  have k := natural w m (inclusion B R) ξ ρ
  rw [inc,show onEnv (send (inclusion B R)) ξ = shift B ξ from funext fun _ => inc _ _,
    show onEnv (send (inclusion B R)) ρ = shift B ρ from funext fun _ => inc _ _] at k
  exact k.symm

theorem shiftTag (B) (a) (ξ : Env A R) :
    tag a (shift B ξ) = liftV B (tag a ξ) := by
  have k := sendTag (inclusion B R) a ξ
  rw [inc,show onEnv (send (inclusion B R)) ξ = shift B ξ from funext fun _ => inc _ _] at k
  exact k.symm

end F17.ExactResources
