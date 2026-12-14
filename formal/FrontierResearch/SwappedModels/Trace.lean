import FrontierResearch.SwappedModels.Exchange

/-! Follow an actual failure. Result and binder steps keep the height.
At a domain one may inspect any earlier component of the argument. -/
namespace F17.SwappedModels
open Pure.Model
open Tags (ap bot cb cp codes closedAp absD eval constFin closedAbs finAp Can)
open Tags.Boundary (finId)

def depth : Ty → Nat
  | .var _ => 0
  | .all t => depth t
  | .arr a b => max (depth a + 1) (depth b)

variable (t : Ty) (e : Tm)

def hit (n b u σ x) :=
  top n (ladder t e n b) u σ x ∧ ¬ top n (ladder t e n (!b)) u (exchange σ) x

def atPath (n b u σ) (x : Row) (p : Path) :=
  top (n-p.length) (sub p (ladder t e n b)) u (view p σ) (x (n-p.length))

inductive Trace (m : Nat) : Nat → Bool → Ty → Assign → D → Prop where
  | bind {n b u σ f x C} (prior : hit t e n b (.all u) σ f)
      (c : valid x)
      (w : choice n (ladder t e n (!b)) x C)
      (h : Trace m n b u (front (swap C) σ) (feed (n+1) f x)) :
      Trace m n b (.all u) σ f
  | result {n b u v σ f x} (prior : hit t e n b (.arr u v) σ f)
      (c : valid x)
      (l : pass n (ladder t e n b) u σ x)
      (r : pass n (ladder t e n (!b)) u (exchange σ) x)
      (h : Trace m n b v σ (feed (n+1) f x)) :
      Trace m n b (.arr u v) σ f
  | domain {n b u v σ f x p j} (prior : hit t e n b (.arr u v) σ f)
      (bad : ¬ top n (ladder t e n (!b)) v (exchange σ) (feed (n+1) f x))
      (c : valid x)
      (r : pass n (ladder t e n (!b)) u (exchange σ) x)
      (l : List.length p ≤ n) (small : List.length p ≤ m)
      (edge : sub (flip p) (ladder t e n (!b)) = ladder t e (n-p.length) j)
      (h : Trace m (n-p.length) j u (view (flip p) (exchange σ)) (x (n-p.length))) :
      Trace m n b (.arr u v) σ f
  | jump {n b u v σ f x p} (prior : hit t e n b (.arr u v) σ f)
      (bad : ¬ top n (ladder t e n (!b)) v (exchange σ) (feed (n+1) f x))
      (c : valid x)
      (r : pass n (ladder t e n (!b)) u (exchange σ) x)
      (l : List.length p ≤ n) (big : m < List.length p)
      (h : ¬ atPath t e n b u σ x p) :
      Trace m n b (.arr u v) σ f

theorem gap {m n b u σ f} (g : m * depth u < n) (h : hit t e n b u σ f) :
    Trace t e m n b u σ f := by
  induction u generalizing n b σ f with
  | var i => exact (h.2 h.1).elim
  | all u ih =>
    cases n with
    | zero => omega
    | succ n =>
      apply Classical.byContradiction
      intro stop
      apply h.2
      intro x C cx c
      apply Classical.byContradiction
      intro k
      apply stop
      apply Trace.bind h cx c
      apply ih (b := b) g
      constructor
      · exact h.1 x (swap C) cx (by simpa using swapChoice c)
      rwa [exchangeFront,swapSwap]
  | arr u v left right =>
    rw [depth] at g
    have gl := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left m (Nat.le_max_left _ _)) g
    have gr := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left m (Nat.le_max_right _ _)) g
    rw [Nat.mul_add,Nat.mul_one] at gl
    apply Classical.byContradiction
    intro stop
    apply h.2
    intro x cx r
    apply Classical.byContradiction
    intro failure
    by_cases a : pass n (ladder t e n b) u σ x
    · exact stop (.result h cx a r (right (by omega) ⟨h.1 x cx a,failure⟩))
    apply a
    intro p l
    apply Classical.byContradiction
    intro z
    by_cases sm : p.length ≤ m
    · obtain ⟨j,s,q⟩ := endpoints t e n b p l
      apply stop
      apply Trace.domain h failure cx r l sm q
      apply left (by omega)
      constructor
      · have a := r (flip p) (by rw [flipLen]; exact l)
        simp only [build,flipLen,q] at a
        exact a
      rw [Bool.not_not,exchangeView,reversible,← s]
      exact z
    exact stop (.jump h failure cx r l (by omega) z)

end F17.SwappedModels
