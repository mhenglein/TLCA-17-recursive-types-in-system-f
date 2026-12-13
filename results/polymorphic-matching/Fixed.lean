import FrontierResearch.PolymorphicMatching.Orbit
import FrontierResearch.FiniteSpecialisation.Reader

namespace F17.Paths.Fixed
open Tm Pure.Model FiniteSpecialisation
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev carrier := T false
def choose := lam bit (app (app (inst (var 0) carrier) (var 2)) (var 1))
def node := app (C false) choose
def selector (i : Nat) := gen (lam a (lam a (var i)))
def test (i : Nat) := lam carrier (app (app (D false) (var 0)) (selector i))

theorem openReader : Conv (app (D false) node) choose := by
  have h := Conv.replace (recovery false) (R false carrier) choose
  have c := (FiniteSpecialisation.typed false).1.bound
  have d := (FiniteSpecialisation.typed false).2.bound
  unfold cut at h
  simp only [put,untouched (k := 0) c,untouched (k := 0) d] at h
  exact h

theorem project (i : Nat) (hi : i < 2) :
    Conv (app (test i) node) (app choose (selector i)) := by
  apply Conv.trans (Conv.beta _ _ _)
  rw [put,put,untouched (k := 0) (FiniteSpecialisation.typed false).2.bound]
  rw [untouched (t := selector i) (k := 0) hi]
  exact Conv.app openReader .refl

theorem witness : Pair 0 carrier node (test 1) (test 0) := by
  constructor
  · exact Check.sound rfl
  · intro b
    cases b <;> exact Check.sound rfl
  · intro b
    cases b
    · exact (project 1 (by decide)).trans (Check.norm 10 (app choose (selector 1))).property
    · exact (project 0 (by decide)).trans (Check.norm 10 (app choose (selector 0))).property

theorem programs :
    Has 0 [] (lam carrier (lam carrier node)) (.arr carrier (.arr carrier carrier)) ∧
    Has 0 [] (test 1) (.arr carrier carrier) ∧ Has 0 [] (test 0) (.arr carrier carrier) :=
  ⟨.lam (Check.ok rfl) (.lam (Check.ok rfl) witness.node),witness.test false,witness.test true⟩

theorem growth (k : Nat) (f g : Word k → Bool) :
    Has 0 [carrier,carrier] (raw carrier node k f) carrier ∧
    (Conv (raw carrier node k f) (raw carrier node k g) → f = g) :=
  ⟨Paths.typed witness (Check.ok rfl) k f,separate witness k f g⟩

theorem infinite (b : Bool) (a : Tok) (i j : Nat) :
    Ent (orbit witness b a i) (orbit witness b a j) → i = j :=
  antichain witness b a i j

end F17.Paths.Fixed
