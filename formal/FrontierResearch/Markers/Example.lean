import FrontierResearch.Markers.Bound

/-! A closed type with an interleaved binder and a positive P input.
Also test an unused binder and a genuine limit of the shape condition. -/
namespace F17.Markers.Example
open Pure.Model Tm F17.Stream
open Tags (codes count bot cb uniform)
open Positions (call big)

/-- ∀A. A → ∀B. P(A) → B → A -/
def body := Ty.arr (.var 0) (.all (.arr (P (.var 1)) (.arr (.var 0) (.var 1))))
def keepA := gen (lam (.var 0) (gen (lam (P (.var 1)) (lam (.var 0) (var 2)))))

theorem inhabit : Has 0 [] keepA (.all body) :=
  .gen (.lam (Nat.zero_lt_succ _) (.gen (.lam (by simp [P,Ty.ok,Ty.liftAt])
    (.lam (Nat.zero_lt_succ _) (.var rfl)))))

theorem shape : Shape (.all body) := by
  exact .all (.arr (.var _) trivial (.all
    (.arr (.poly (.var 1)) (by simp [P,Ty.liftAt,uniform]) (.arr (.var _) trivial (.var _)))))

theorem outside : ¬ Fibre.Body body := by
  intro h
  unfold body at h
  cases h with
  | arr _ b => cases b

theorem nested : ¬ Shape (.all (.arr Church.N (.var 0))) := by
  intro h
  cases h with
  | all p =>
    cases p with
    | arr b _ _ => unfold Church.N at b; cases b

/-- ∀A.∀B. A → A, so the second binder is vacuous. -/
def vacuous := Ty.all (.all (.arr (.var 1) (.var 1)))
theorem useVac : Has 0 [] (gen (gen (lam (.var 1) (var 0)))) vacuous ∧ Six.Prenex vacuous :=
  ⟨.gen (.gen (.lam (by simp [Ty.ok]) (.var rfl))),
   .all (.all (.done (.arr (.var 1) (.var 1))))⟩

def checkTwo (i j : Nat) := call (mask vacuous 2) [codes.get i,codes.get j,bot]

open Classical in
theorem pair (i j) : checkTwo i j = if Complete 2 [i,j] then big else bot :=
  maskCall (t := vacuous) (.type i (.type j (.term cb (.stop _)))) 2

theorem masks :
    checkTwo 1 2 = big ∧ checkTwo 2 1 = big ∧ checkTwo 1 1 = bot ∧ checkTwo 0 2 = bot := by
  have c (i j : Nat) (a : 1 ∈ [i,j]) (b : 2 ∈ [i,j]) : Complete 2 [i,j] := by
    intro n h
    rcases show n = 0 ∨ n = 1 by omega with rfl|rfl
    · exact a
    · exact b
  have d : ¬ Complete 2 [1,1] := fun h => by have := h 1 (by decide); simp at this
  have e : ¬ Complete 2 [0,2] := fun h => by have := h 0 (by decide); simp at this
  simp only [pair,if_pos (c 1 2 (by decide) (by decide)),if_pos (c 2 1 (by decide) (by decide)),
    if_neg d,if_neg e,and_self]

end F17.Markers.Example
