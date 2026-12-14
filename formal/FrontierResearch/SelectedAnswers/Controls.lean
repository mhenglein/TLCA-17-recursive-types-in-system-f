import FrontierResearch.SelectedAnswers.Typing

namespace F17.SelectedAnswers
open Tm FiniteSpecialisation
open SelectedCalls (diagonal)

-- T = Z, with the fresh Y at index 0. In Δ the variables are h,x,p.
def Z := Ty.var 1
def Δ := context Z (P Y) []
def follow := lam (answers (P Y)) (app (var 0) diagonal)
def asked := supplyTo follow (P Y) Z
def chosen := app (var 0) (app (inst (var 2) (P Z)) (var 2))

-- Replace p by the constant reader at x. Under the selector we have u,h,x.
def constant := lam SelectedCalls.Sel
  (app (var 1) (SelectedCalls.child (var 0) Z (app (F17.K Z) (var 2))))
def again := app follow constant
-- A program with direct access to h can ignore all selected answers.
def visible := lam (answers (P Y)) (app (var 1) (var 2))

theorem followTyped : Has 2 [Z,P Z] follow (.arr (answers (P Y)) Y) := Check.sound rfl

theorem controls :
    Has 2 Δ asked Y ∧ Has 2 Δ chosen Y ∧ Has 2 Δ target Y ∧
    Conv asked chosen ∧ ¬ Conv asked target ∧
    Has 2 Δ again Y ∧ Conv again target ∧
    Has 2 Δ (app visible (offer (P Y) Z)) Y ∧ Conv (app visible (offer (P Y) Z)) target :=
  ⟨Check.sound rfl, Check.sound rfl, Check.sound rfl,
   (Check.norm 8 asked).property, reader (n := 1) (t := .var 0) (Γ := []) followTyped,
   Check.sound rfl, (Check.norm 8 again).property,
   Check.sound rfl, (Check.norm 4 (app visible (offer (P Y) Z))).property⟩

end F17.SelectedAnswers
