import FrontierResearch.RestrictedStep.Pulse

namespace F17.RestrictedStep
open Tm
open SelectedAnswers (Y)

/-- At a fresh X, supply either a single value of T or a map
    polymorphic over a further type Z. -/
inductive Mode where
  | constant
  | forward
  | both

/-- The ambient type variable 0 is X. The argument t has already
    been weakened past X. -/
def request (t : Ty) : Mode → Ty
  | .constant => t
  | .forward => .all (.arr (.arr (.var 1) (.var 0)) (.arr (.var 0) (t.liftAt 0)))
  | .both => .all (.arr (.arr (.var 1) (.var 0))
      (.arr (.arr (.var 0) (.var 1)) (.arr (.var 0) (t.liftAt 0))))

def rest (y : Ty) := Ty.arr (.arr (.var 0) y) (.arr (P (.var 0)) y)

def access (u : Ty) (d : Mode) :=
  Ty.all (.arr (request (u.liftAt 0) d) (rest (.var 1)))

def idX := lam (.var 0) (var 0)
def first : Mode → Tm
  | .constant => lam (.var 0) (var 1)
  | .forward => app (inst (var 0) (.var 0)) idX
  | .both => app (app (inst (var 0) (.var 0)) idX) idX

-- In g,Γ. Beneath ΛX.λa the term variables are a,g,Γ.
def view (u : Ty) (d : Mode) :=
  gen (lam (request (u.liftAt 0) d) (app (inst (var 1) (.var 0)) (first d)))

theorem firstTyped {n} (t : Ty) (d Γ) :
    Has (n+1) (request t d :: Γ) (first d) (.arr (.var 0) t) := by
  have v : Has (n+1) (request t d :: Γ) (var 0) (request t d) := .var rfl
  have i : Has (n+1) (request t d :: Γ) idX (.arr (.var 0) (.var 0)) :=
    .lam (Nat.zero_lt_succ _) (.var rfl)
  cases d with
  | constant => exact .lam (Nat.zero_lt_succ _) (.var rfl)
  | forward =>
    simp only [request] at v
    have a := Has.inst v (a := .var 0) (Nat.zero_lt_succ n)
    simp only [Ty.put,Ty.cancel] at a
    exact .app a i
  | both =>
    simp only [request] at v
    have a := Has.inst v (a := .var 0) (Nat.zero_lt_succ n)
    simp only [Ty.put,Ty.cancel] at a
    exact .app (.app a i) i

theorem viewTyped {n u} (hu : Ty.ok (n+1) u) (d Γ) :
    Has (n+1) (RAlg u Y :: Γ) (view u d) (access u d) := by
  let t := u.liftAt 0
  let Δ := (RAlg u Y :: Γ).map (Ty.liftAt 0)
  have ht : Ty.ok (n+2) t := Ty.up hu 0
  have ok : Ty.ok (n+2) (request t d) := by
    cases d with
    | constant => exact ht
    | forward => exact ⟨⟨Nat.succ_lt_succ (Nat.zero_lt_succ _), Nat.zero_lt_succ _⟩, Nat.zero_lt_succ _, Ty.up ht 0⟩
    | both => exact ⟨⟨Nat.succ_lt_succ (Nat.zero_lt_succ _), Nat.zero_lt_succ _⟩,
        ⟨Nat.zero_lt_succ _,Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩,Nat.zero_lt_succ _,Ty.up ht 0⟩
  have g : Has (n+2) (request t d :: Δ) (var 1) ((RAlg u Y).liftAt 0) := .var rfl
  have a := Has.inst g (a := .var 0) (Nat.zero_lt_succ _)
  simp only [Ty.liftAt,← Ty.liftLift u 0,Ty.put,Ty.cancel] at a
  exact .gen (.lam ok (.app a (firstTyped t d Δ)))

end F17.RestrictedStep
