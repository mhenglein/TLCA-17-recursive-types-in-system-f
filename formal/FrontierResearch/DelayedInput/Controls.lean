import FrontierResearch.DelayedInput.Step

namespace F17.DelayedInput
open Tm FiniteSpecialisation
open SelectedCalls (Sel diagonal)
open SelectedAnswers (Y shift follow Z)

def context (t : Ty) (Γ : List Ty) := Ty.arr t Y :: P t :: Γ

theorem endpoints {n t Γ} (ht : Ty.ok (n+1) t) :
    Has (n+1) (context t Γ) (offer t) answers ∧
    Has (n+1) (context t Γ) (feed t) t ∧
    Has (n+1) (context t Γ) (target t) Y := by
  have sy : Has (n+1) (Sel :: context t Γ) (var 0) Sel := .var rfl
  have su : Has (n+1) (Sel :: context t Γ) (inst (var 0) t) (.arr (P t) t) :=
    .inst (b := .arr (P Y) Y) sy ht
  have ok : Ty.ok (n+1) Y := Nat.zero_lt_succ _
  have sel : Ty.ok (n+1) Sel := ⟨Pok (show Ty.ok (n+2) Y from Nat.zero_lt_succ _),
    Nat.zero_lt_succ _⟩
  have inp : Has (n+1) (context t Γ) (var 1) (P t) := .var rfl
  have e := Has.inst inp (a := .arr t Y) ⟨ht,ok⟩
  simp only [Ty.put,Ty.cancel] at e
  have fed : Has (n+1) (context t Γ) (feed t) t := .app e (.var rfl)
  exact ⟨.lam sel (.app (a := t) (.var rfl) (.app su (.var rfl))),fed,
    .app (.var rfl) fed⟩

theorem useTyped {n t Γ m b} (ht : Ty.ok (n+1) t)
    (hm : Has (n+1) (P t :: Γ) m (.arr answers b)) :
    Has (n+1) (context t Γ) (use t m) b :=
  .app (shift hm 0 _ (fun _ _ h => h)) (endpoints ht).1

-- T is a free type variable distinct from Y. The extra p in the
-- variable context is also the argument to the diagonal selector.
def chosen := app (var 0) (app (inst (var 1) (P Z)) (var 1))
def returnP := lam answers (app (inst (var 1) (P Z)) (var 1))
def supplyStep := lam answers (lam (RAlg Z Y)
  (app (app (app (inst (var 0) Z) (inst ident Z))
    (lam Z (app (var 2) diagonal))) (var 2)))

def openUse := app (lam answers ((full Z).liftAt 0)) (offer Z)

theorem controls :
    Has 2 [P Z] follow (.arr answers Y) ∧
    Has 2 (context Z []) chosen Y ∧ Conv (use Z follow) chosen ∧
    ¬ Conv (use Z follow) (target Z) ∧
    Has 2 [P Z] returnP (.arr answers Z) ∧ ¬ Conv (use Z returnP) (feed Z) ∧
    Has 2 [P Z] supplyStep (.arr answers (.arr (RAlg Z Y) Y)) ∧
    ¬ Conv (use Z supplyStep) (full Z) ∧
    Has 2 (context Z []) openUse (.arr (RAlg Z Y) Y) ∧ Conv openUse (full Z) := by
  have f : Has 2 [P Z] follow (.arr answers Y) := Check.sound rfl
  have a : Has 2 [P Z] returnP (.arr answers Z) := Check.sound rfl
  have s : Has 2 [P Z] supplyStep (.arr answers (.arr (RAlg Z Y) Y)) := Check.sound rfl
  exact ⟨f,Check.sound rfl,(Check.norm 8 (use Z follow)).property,impossible f,
    a,noFeed a,s,unrestricted (n := 1) (by change 1 < 2; decide) s,Check.sound rfl,
    (Check.norm 1 openUse).property⟩

end F17.DelayedInput
