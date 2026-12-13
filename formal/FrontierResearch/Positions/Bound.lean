import FrontierResearch.Positions.Reflect

/-! The orbit would require infinitely many different rows.
At the Church type, each equation alone admits a typed solution. -/
namespace F17.Positions
open Pure.Model F17.Stream
open Tags (bot cb)
open Fibre (Body)

def orbit (s : Tm) : Nat → D
  | 0 => bot
  | k+1 => step s (orbit s k)

theorem good (s) (k) : Closed (orbit s k) := by
  cases k
  · exact cb
  · exact stepClosed _ _

theorem impossible {t z s h} (p : Body t) (a : Returning.endsAt 0 t = true)
    (q : Case (.all t) (.all t) z s h) : False := by
  have self (k) : R t (orbit s k) (orbit s k) := by
    induction k with
    | zero => exact basic _ _ _
    | succ k ih => exact forward p a q (good s k) (good s k) ih
  have distinct (i j) (lt : i < j) (r : R t (orbit s i) (orbit s j)) : False := by
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => exact Nat.lt_irrefl _ lt
      | succ j => exact stepLive q (orbit s j) (empty p (good s (j+1)) r)
    | succ i ih =>
      cases j with
      | zero => exact Nat.not_lt_zero _ lt
      | succ j =>
        exact ih j (Nat.lt_of_succ_lt_succ lt) (reflect p a q (good s i) (good s j) r)
  obtain ⟨i,j,lt,e⟩ := Fibre.repeatRow (few p) (orbit s)
  exact distinct i j lt (by rw [e]; exact self j)

namespace Control
open Tm F17.Stream.Church

def zero := gen (lam (.arr (.var 0) (.var 0)) (lam (.var 0) (var 0)))
def idN := lam N (var 0)
def left := lam cell (lam (seq N) (lam N (var 2)))
def right := lam cell (lam (seq N) (lam N (app (var 1) (var 0))))

theorem ok : N.ok 0 := by simp [N,Ty.ok]

theorem oneAtATime :
    Has 0 [] zero N ∧ Has 0 [] idN (.arr N N) ∧
    Has 0 [] left (selector N N) ∧ Has 0 [] right (selector N N) ∧
    Conv (app (app (app left (var 0)) (var 1)) zero) (var 0) ∧
    Conv (app (app (app right (var 0)) (var 2)) (app idN (var 1))) (app (var 2) (var 1)) := by
  have a : Ty.ok 1 (.var 0) := Nat.zero_lt_succ 0
  refine ⟨.gen (.lam ⟨a,a⟩ (.lam a (.var rfl))),.lam ok (.var rfl),
    .lam okCell (.lam ⟨ok,okCell⟩ (.lam ok (.var rfl))),
    .lam okCell (.lam ⟨ok,okCell⟩ (.lam ok (.app (a := N) (.var rfl) (.var rfl)))),?_,?_⟩
  · apply Conv.trans (Conv.app (Conv.app (Conv.beta _ _ _) .refl) .refl)
    apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
    exact Conv.beta _ _ _
  · apply Conv.trans (Conv.app (Conv.app (Conv.beta _ _ _) .refl) .refl)
    apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
    apply Conv.trans (Conv.beta _ _ _)
    exact Conv.app .refl (Conv.beta _ _ _)

theorem noChurch {z s h} : ¬ Case N N z s h :=
  impossible (.arr (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0))) rfl

end Control
end F17.Positions
