import FrontierResearch.Growth.Bands

/-! No type variable except B. Order and arity are unrestricted. -/
namespace F17.Growth
open Pure.Model
open Diagonal (bare)
open Tags (bot cb ap absD closedAbs constFin eval)

inductive Form where
  | atom
  | fn (s t : Form)

def expr : Form → Ty
  | .atom => .var 0
  | .fn s t => .arr (expr s) (expr t)

theorem exprOk (p k) : (expr p).ok k ↔ 0 < k := by
  induction p <;> simp_all [Ty.ok,expr]

theorem exposed (p) : bare (expr p) := by
  induction p <;> simp_all [expr,bare,exprOk]

def accepts (q : Can) : Form → Nat → Row → Prop
  | .atom, n, f => q.holds n f
  | .fn s t, n, f => ∀ m, n ≤ m → ∀ x, good x → accepts q s m x → accepts q t m (act f x)

theorem test (W p σ) : holds W (expr p) σ = accepts (σ 0) p := by
  induction p <;> funext n x <;> simp_all [expr,holds,accepts]

theorem empty (q p n) : accepts q p n (diag bot) := by
  induction p generalizing n with
  | atom => exact q.base _
  | fn s t _ ih => intro _ _ _ _ _; rw [actBot]; exact ih _

theorem sum {q} (u : Stable q) (p) {n x y} (a : accepts q p n x) (b : accepts q p n y) :
    accepts q p n (add x y) := by
  induction p generalizing n x y with
  | atom => exact u.sum a b
  | fn _ _ _ ih => intro m e z c g; rw [appAdd];exact ih (a m e z c g) (b m e z c g)

def constant : Form → D → D
  | .atom, y => y
  | .fn _ t, y => absD (fun _ => constant t y)

theorem constClosed (p) {y} (h : Closed y) : Closed (constant p y) := by
  induction p with
  | atom => exact h
  | fn _ _ _ ih => exact closedAbs (constFin _) (fun _ _ => ih)

theorem constPass (p) {q : Can} {n y} (h : q.holds n y) :
    accepts q p n (fun j => constant p (y j)) := by
  induction p generalizing n with
  | atom => exact h
  | fn s t _ ih =>
    intro m e x c _
    have eq : act (fun j => constant (.fn s t) (y j)) x = fun j => constant t (y j) :=
      funext fun j => eval (constFin _) (c j)
    rw [eq]; exact ih (q.later e h)

theorem goodBot : good (diag bot) := fun _ => cb

end F17.Growth
