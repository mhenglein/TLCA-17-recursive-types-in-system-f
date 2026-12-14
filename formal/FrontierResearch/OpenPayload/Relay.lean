import FrontierResearch.SelectedAnswers.Controls

/-! At an arbitrary old type B, a map g : B → D independent of the
    fresh v and s cannot relay v s at a new atom D. The argument of
    g may itself use v, s and g. -/
namespace F17.OpenPayload
open Tm Pure.Model Tags Tags.Boundary
open SelectedCalls (zero validZero allowedZero)
open SelectedAnswers (shift)

def atom := Ty.var 0
def wide : Can := ⟨fun _ => True,trivial⟩
def testAt (c : Can) := extendAt 0 c initial
def signal := point Tok.ground
def send := absD (fun _ => signal)
def inputs := push bot (push send zero)

theorem good : Closed send := closedAbs (constFin signal) (fun _ _ => cp _)
theorem ready : Valid inputs := (validZero.pushD good).pushD cb

-- In s:S, v:S→D, Γ.
def more (s : Ty) (Γ : List Ty) := s :: .arr s atom :: Γ
def left (g a : Tm) := app ((g.liftAt 0).liftAt 0) a
def right := app (var 1) (var 0)

theorem checked (s Γ) : Matches codes onlyZero (testAt wide) (more s Γ) inputs := by
  intro i t e
  cases i with
  | zero => exact basic _ _ _ _
  | succ i =>
    cases i with
    | zero =>
      simp [more] at e
      subst t
      intro x _ _
      exact trivial
    | succ j => exact basic _ _ _ _

theorem oldType {n s Γ a b}
    (ha : Has (n+1) (more s Γ) a (Ty.liftAt 0 b)) :
    holds codes onlyZero (Ty.liftAt 0 b) (testAt tiny) (val a zero inputs) := by
  have u := fundamental ha (show onlyZero 0 from rfl) validZero ready allowedZero (checked s Γ)
  rw [testAt,weaken] at u ⊢
  exact u

theorem forget (g : Tm) : val ((g.liftAt 0).liftAt 0) zero inputs = val g zero zero := by
  rw [inputs,← insert_zero,upTm,← insert_zero,upTm]

theorem separate {n s Γ g a b}
    (hg : Has (n+1) Γ g (.arr (Ty.liftAt 0 b) atom))
    (ha : Has (n+1) (more s Γ) a (Ty.liftAt 0 b)) :
    ¬ Conv (left g a) right := by
  have z : Matches codes onlyZero (testAt tiny) Γ zero := fun _ _ _ => basic _ _ _ _
  have k := fundamental hg (show onlyZero 0 from rfl) validZero validZero allowedZero z
  have b0 : val (left g a) zero inputs = bot := by
    rw [left,val,forget]
    exact k _ (closedVal a validZero ready) (oldType ha)
  have pos : val right zero inputs = signal := eval (constFin signal) cb
  intro eq
  have e := sound eq validZero ready
  rw [b0,pos] at e
  have h : signal Tok.ground := Ent.refl
  rw [← e] at h
  exact h

theorem endpoints {n s Γ g a b}
    (hg : Has (n+1) Γ g (.arr (Ty.liftAt 0 b) atom))
    (ha : Has (n+1) (more s Γ) a (Ty.liftAt 0 b)) :
    Has (n+1) (more s Γ) (left g a) atom ∧ Has (n+1) (more s Γ) right atom := by
  have v := shift hg 0 (.arr s atom :: Γ) (fun _ _ h => h)
  exact ⟨.app (shift v 0 _ (fun _ _ h => h)) ha,.app (a := s) (.var rfl) (.var rfl)⟩

end F17.OpenPayload
