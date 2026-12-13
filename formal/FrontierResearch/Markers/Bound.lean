import FrontierResearch.Markers.Reflect

/-! The masked successors form a sequence of pairwise distinct rows
even when the observation retains only private choices on the spine. -/
namespace F17.Markers
open Pure.Model F17.Stream
open Tags (bot cb ap count closedAp)
open Positions (bottom run)

def orbit (t : Ty) (s : Tm) : Nat → D
  | 0 => bot
  | n+1 => cut t (ap (Raw.value s) (orbit t s n))

theorem closedStep (s : Tm) (x : D) : Closed (ap (Raw.value s) x) :=
  closedAp (Tags.closedVal _ Raw.valid Raw.valid) _

theorem good (t s k) : Closed (orbit t s k) := by
  cases k
  · exact cb
  · exact cutClosed t (closedStep _ _)

theorem lower {t} (p : Shape t) (s i j) : reduced (count t) t (orbit t s i) (orbit t s j) := by
  have e : cut t bot = bot := funext fun _ => propext ⟨And.left,False.elim⟩
  cases i <;> cases j <;> simp only [orbit]
  · exact fun _ _ => bottom _ _ _
  · rw [← e]
    exact safe p cb (closedStep _ _)
  · rw [← e]
    exact safe p (closedStep _ _) cb
  · exact safe p (closedStep _ _) (closedStep _ _)

theorem impossible {t z s h} (p : Shape t) (q : Case t t z s h) : False := by
  have self (i) : full (count t) t (orbit t s i) (orbit t s i) := by
    induction i with
    | zero => exact bottom _ _ _
    | succ i ih =>
      exact keep p (closedStep _ _) (closedStep _ _)
        (run q.step _ _ _ (good t s i) (good t s i) ih)
  have distinct (i j) (lt : i < j) (r : full (count t) t (orbit t s i) (orbit t s j)) : False := by
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => exact Nat.lt_irrefl _ lt
      | succ j => exact live p q (orbit t s j) r
    | succ i ih =>
      cases j with
      | zero => exact Nat.not_lt_zero _ lt
      | succ j =>
        exact ih j (Nat.lt_of_succ_lt_succ lt)
          (undo p q (good t s i) (good t s j) (lower p s i j) r)
  obtain ⟨i,j,lt,e⟩ := Fibre.repeatRow (finite (count t) p) (orbit t s)
  apply distinct i j lt
  apply upgrade p (lower p s i j)
  rw [e]
  exact restrict (self j)

end F17.Markers
