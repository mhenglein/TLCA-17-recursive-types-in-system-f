import FrontierResearch.ActualAnswers.Actual
import FrontierResearch.Packing.Word

namespace F17.ActualAnswers
open Tm
open SelectedCalls (Sel)
open SelectedAnswers (Y shift)

def context (u : Ty) (Γ : List Ty) := RAlg u Y :: u :: P u :: Γ

theorem actualTyped {n t r} (hr : Has n [] r (RType t)) (Γ) :
    Has (n+1) (context (t.liftAt 0) Γ) (actual r) (.arr (t.liftAt 0) Y) := by
  have a := Algebra.inContext hr (context (t.liftAt 0) Γ)
  rw [Algebra.liftR] at a
  have f := Has.inst (b := RBody (t.liftAt 0)) a (a := Y) (Nat.zero_lt_succ n)
  rw [Algebra.applyR] at f
  exact .app f (.var rfl)

theorem typed {n t r m Γ} (ht : Ty.ok n t) (hr : Has n [] r (RType t))
    (hm : Has (n+1) (t.liftAt 0 :: P (t.liftAt 0) :: Γ) m (.arr (.arr Sel Y) Y)) :
    let u := t.liftAt 0
    let Δ := context u Γ
    Has (n+1) Δ (available r u) (.arr Sel Y) ∧
    Has (n+1) Δ (left r m u) Y ∧ Has (n+1) Δ (right r) Y := by
  let u := t.liftAt 0
  let Δ := context u Γ
  have a := actualTyped hr Γ
  have sel : Has (n+1) (Sel :: Δ) (var 0) Sel := .var rfl
  have atT : Has (n+1) (Sel :: Δ) (inst (var 0) u) (.arr (P u) u) :=
    .inst (b := .arr (P Y) Y) sel (Ty.up ht 0)
  have lifted := shift a 0 (Sel :: Δ) (fun _ _ h => h)
  have ok : Ty.ok (n+1) Sel := ⟨Pok (Nat.zero_lt_succ _),Nat.zero_lt_succ _⟩
  have offer : Has (n+1) Δ (available r u) (.arr Sel Y) :=
    .lam ok (.app lifted (.app atT (.var rfl)))
  exact ⟨offer,.app (shift hm 0 Δ (fun _ _ h => h)) offer,.app a (.var rfl)⟩

/-- Direct access to g gives the answer even if the program ignores its
    argument of selected answers. No law or constructor is needed here. -/
def direct (r : Tm) := lam (.arr Sel Y) ((right r).liftAt 0)

theorem visibleStep {n t r} (hr : Has n [] r (RType t)) (Γ) (v : Tm) :
    Has (n+1) (context (t.liftAt 0) Γ) (direct r) (.arr (.arr Sel Y) Y) ∧
    Conv (app (direct r) v) (right r) := by
  have h : Has (n+1) (context (t.liftAt 0) Γ) (right r) Y :=
    .app (actualTyped hr Γ) (.var rfl)
  have ok : Ty.ok (n+1) Sel := ⟨Pok (Nat.zero_lt_succ _),Nat.zero_lt_succ _⟩
  refine ⟨.lam ⟨ok,Nat.zero_lt_succ _⟩ (shift h 0 _ (fun _ _ e => e)),?_⟩
  apply Conv.trans (.beta _ _ _)
  rw [Packing.dropTm]
  exact .refl

end F17.ActualAnswers
