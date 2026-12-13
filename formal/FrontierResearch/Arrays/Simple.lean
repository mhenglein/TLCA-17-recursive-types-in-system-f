import FrontierResearch.Arrays.Bands

/-! Simple argument types may now occur under any number of
additional type binders. Reuse the single-coordinate tests. -/
namespace F17.Arrays
open Pure.Model
open Diagonal (bare)
open Tags (bot cb constFin eval)
open Growth (Form constant)

def expr : Form → Nat → Ty
  | .atom, j => .var j
  | .fn s t, j => .arr (expr s j) (expr t j)

theorem exprOk (p j k) : (expr p j).ok k ↔ j < k := by
  induction p <;> simp_all [expr,Ty.ok]

theorem exposed (p j) : bare (expr p j) := by
  induction p <;> simp_all [expr,bare,exprOk]

def accepts (q : Can) : Form → Stage → Row → Prop
  | .atom, n, f => q.holds n f
  | .fn s t, n, f => ∀ m, n ≤ m → ∀ x, good x → accepts q s m x → accepts q t m (act f x)

theorem test (W p σ j) : holds W (expr p j) σ = accepts (σ j) p := by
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

def peak (p : Form) : Row := fun j => Growth.peak p (index j)
def extract (p : Form) (x : Row) : Row := fun j => Growth.look p (index j) (x j)

theorem peakGood (p) : good (peak p) := fun _ => Growth.peakGood _ _

theorem applied (s t) {x} (v : good x) :
    act (peak (.fn s t)) x =
      add (fun j => constant t (saturate (extract s x) j)) (peak t) := by
  funext j
  exact congrFun (Growth.applied s t (x := Growth.diag (x j)) (fun _ => v j)) (index j)

theorem tests {q} (v : Stable q) (p) :
    (∀ n, accepts q p n (peak p)) ∧
    ∀ {n x}, accepts q p n x → q.holds n (extract p x) := by
  induction p with
  | atom => exact ⟨q.base,fun h => h⟩
  | fn s t a b =>
    constructor
    · intro n m _ x c h
      rw [applied s t c]
      exact sum v t (constPass _ (v.sat (a.2 h))) (b.1 m)
    intro n x h
    exact b.2 (h n (stay _) _ (peakGood s) (a.1 n))

end F17.Arrays
