import FrontierResearch.MenuDiagonal.Gap

/-! One positive occurrence, and any finite depth of dependent choices.
The parameter m counts the additional nested tests beyond H. -/
namespace F17.PredicateChoices
open Instances (sign)
open FiniteSpecialisation.Relative (T a b)

def B : Nat → Ty
  | 0 => P a
  | m+1 => .all (.arr (.arr a b) (.arr (B m) b))

def step (m : Nat) (t : Ty) := Ty.all (.arr (.arr a ((t.liftAt 0).liftAt 0))
    (.arr (.arr a b) (.arr (B m) b)))
def F (m : Nat) (t : Ty) := Ty.all (.arr (step m t) a)

theorem first (u : Ty) : F 0 u = T u := rfl

theorem payload (m j) (h : 1 ≤ j) : (B m).ok j ∧ sign true j (B m) ∧ sign false j (B m) := by
  induction m generalizing j with
  | zero =>
    simp [B,P,a,Ty.liftAt,sign,Ty.ok]
    omega
  | succ m t =>
    have k := t (j+1) (by omega)
    simp [B,a,b,Ty.ok,sign,k.1,k.2.1,k.2.2]
    omega

theorem positive (m) : (F m a).ok 1 ∧ sign true 0 (F m a) := by
  have k := payload m 3 (by decide)
  simp [F,step,a,b,Ty.liftAt,Ty.ok,sign,k.1,(payload m 2 (by decide)).2.1]

theorem substitute (m) (u : Ty) : Ty.put 0 u (F m a) = F m u := by
  simp [F,step,a,b,Ty.put,Ty.liftAt,Stream.putClosed (payload m 2 (by decide)).1]

theorem closed {u : Ty} (t : u.ok 0) (m) : (F m u).ok 0 := by
  have k := payload m 2 (by decide)
  simp [F,step,a,b,Ty.ok,Stream.liftClosed t,
    Stream.larger (Stream.larger t),k.1]

end F17.PredicateChoices
