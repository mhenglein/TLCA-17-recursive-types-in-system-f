import FrontierResearch.AllPredicates.Transfer

namespace F17.Layered.Refine
open Pure.Model
open Tags (Can Assignment codes allTags extendAt ap bot cb cp closedAp)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint

open Cofinal (total)
open FiniteSpecialisation

/-- Slot 2 is a : D → A. The ordinary test has domain all closed graphs. -/
def TotalMap (π : Assignment) (s : Env) :=
  ∀ x, Closed x → (π 2).holds (ap (s 2) x)

theorem first {S π ζ s} (v : Good (add S π) ΓD ζ s) (f : TotalMap π s) :
    Good (add total π) ΓD ζ s := by
  refine ⟨v.g,v.r,v.l,?_⟩
  intro i t e
  have h := v.p _ _ e
  have b : i < 11 := (List.getElem?_eq_some_iff.mp e).choose
  match i with
  | 0 => cases e; intro x cx px y cy py; trivial
  | 1 => cases e; intro x cx px; trivial
  | 2 => cases e; exact fun x cx _ => f x cx
  | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => cases e; exact h

theorem refineAt {S π ζ s} (v : Good (add S π) ΓD ζ s)
    (pn : s 10 = bot) (nn : s 4 = bot) (j) :
    Matches j (add total π) (add S π) ΓD s := by
  intro i t e
  have h := v.p _ _ e
  have b : i < 11 := (List.getElem?_eq_some_iff.mp e).choose
  match i with
  | 0 => cases e; exact operation h
  | 1 => cases e; exact fun x cx p _ => h x cx p
  | 2 => cases e; exact fun x cx _ p => h x cx p
  | 3 => cases e; exact h
  | 4 => rw [nn]; exact basic _ _ _ _
  | 5 =>
    cases e
    exact iter (π := add (π 1) seed) (δ := add (π 1) seed) h
  | 6 => cases e; exact fun x cx p _ y cy q _ => h x cx p y cy q
  | 7 | 8 | 9 => cases e; exact fun x cx p _ => h x cx p
  | 10 => rw [pn]; exact basic _ _ _ _

end F17.Layered.Refine
