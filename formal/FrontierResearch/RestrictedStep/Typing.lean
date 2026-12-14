import FrontierResearch.RestrictedStep.Answers
import FrontierResearch.RestrictedStep.Reverse

namespace F17.RestrictedStep
open Tm
open SelectedCalls (Sel)
open SelectedAnswers (Y shift)

theorem offerType {n u m b d Γ} (hu : Ty.ok (n+1) u)
    (hm : Has (n+1) (P u :: Γ) m (body u d b)) :
    Has (n+1) (P u :: RAlg u Y :: Γ) (offer u d m) b := by
  have f := shift hm 1 (P u :: RAlg u Y :: Γ) (by
    intro i a hi; cases i <;> exact hi)
  exact .app f (shift (viewTyped hu d Γ) 0 _ (fun _ _ h => h))

theorem headType {n u h Γ} (hu : Ty.ok (n+1) u)
    (hh : Has (n+1) (P u :: RAlg u Y :: Γ) h (.arr u Y)) :
    Has (n+1) (P u :: RAlg u Y :: Γ) (head u h) Y := by
  let Δ := P u :: RAlg u Y :: Γ
  have g : Has (n+1) Δ (var 1) (RAlg u Y) := .var rfl
  have z := Has.inst g hu
  simp [Ty.put,Ty.cancel,Ty.liftAt,P] at z
  have i : Has (n+1) Δ ident I := .gen (.lam (Nat.zero_lt_succ _) (.var rfl))
  have j : Has (n+1) Δ (inst ident u) (.arr u u) := Has.inst i hu
  exact .app (.app (.app z j) hh) (.var rfl)

theorem askType {n u f Γ i} (hu : Ty.ok (n+1) u)
    (hf : Has (n+1) Γ f (.arr u Y)) (p : Γ[i]? = some (P u)) :
    Has (n+1) Γ (lam Sel (app (f.liftAt 0) (SelectedCalls.child (var 0) u (var (i+1)))))
      (.arr Sel Y) := by
  have s : Has (n+1) (Sel :: Γ) (var 0) Sel := .var rfl
  have a : Has (n+1) (Sel :: Γ) (inst (var 0) u) (.arr (P u) u) :=
    .inst (b := .arr (P Y) Y) s hu
  exact .lam ⟨Pok (Nat.zero_lt_succ _),Nat.zero_lt_succ _⟩
    (.app (shift hf 0 _ (fun _ _ h => h)) (.app a (.var p)))

theorem typed {n t r m Γ d} (ht : Ty.ok n t) (hr : Has n [] r (RType t))
    (hm : Has (n+1) (P (t.liftAt 0) :: Γ) m (consumer (t.liftAt 0) d)) :
    let u := t.liftAt 0
    let Δ := P u :: RAlg u Y :: Γ
    Has (n+1) Δ (useSelected r m u d) Y ∧
    Has (n+1) Δ (head u (Algebra.foldAt r)) Y := by
  let u := t.liftAt 0
  let Δ := P u :: RAlg u Y :: Γ
  have a := Algebra.inContext hr Δ
  rw [Algebra.liftR] at a
  have k := Has.inst (b := RBody u) a (a := Y) (Nat.zero_lt_succ n)
  rw [Algebra.applyR] at k
  have f : Has (n+1) Δ (Algebra.foldAt r) (.arr u Y) := .app k (.var rfl)
  exact ⟨.app (offerType (Ty.up ht 0) hm) (askType (i := 0) (Ty.up ht 0) f rfl),
    headType (Ty.up ht 0) f⟩

theorem recoveryTypes {n t r m Γ d} (ht : Ty.ok n t) (hr : Has n [] r (RType t))
    (hm : Has (n+1) (t.liftAt 0 :: P (t.liftAt 0) :: Γ) m (consumer (t.liftAt 0) d)) :
    let u := t.liftAt 0
    let Δ := ActualAnswers.context u Γ
    Has (n+1) Δ (recover r m u d) Y ∧ Has (n+1) Δ (ActualAnswers.right r) Y := by
  let u := t.liftAt 0
  let Δ := ActualAnswers.context u Γ
  have f := ActualAnswers.actualTyped hr Γ
  have k := viewTyped (Ty.up ht 0) d (u :: P u :: Γ)
  exact ⟨.app (.app (shift hm 0 Δ (fun _ _ h => h)) k)
    (askType (i := 2) (Ty.up ht 0) f rfl), .app f (.var rfl)⟩

end F17.RestrictedStep
