import FrontierResearch.Markers.Cut
import FrontierResearch.Six.Argument

/-! Each spine input may contain positive P binders. Restriction to
fewer tags must keep the supplied arguments related. -/
namespace F17.Markers
open Pure.Model
open Positions (Policy check Can insertAt bit total σ big bigAp bigClosed)
open Tags (ap bot cb codes World count uniform)
open Fibre (Body Rel arrow Few)

inductive Shape : Ty → Prop where
  | var (i) : Shape (.var i)
  | arr {a b} : Body a → uniform true a → Shape b → Shape (.arr a b)
  | all {b} : Shape b → Shape (.all b)

theorem simple {t} (h : Six.Simple t) : Body t ∧ uniform true t ∧ uniform false t := by
  induction h with
  | var => exact ⟨.var _,trivial,trivial⟩
  | arr _ _ a b => exact ⟨.arr a.1 b.1,⟨a.2.2,b.2.1⟩,⟨a.2.1,b.2.2⟩⟩

theorem prenex {t} (h : Six.Prenex t) : Shape t := by
  induction h with
  | done p =>
    induction p with
    | var => exact .var _
    | arr a _ _ h => exact .arr (simple a).1 (simple a).2.1 h
  | all _ h => exact .all h

def includeTag (W : World) (i : Nat) (c : Can) := i = 0 ∨ (W i ∧ c = bit)
def test (W : World) : Policy Nat :=
  ⟨codes.get,codes.get,includeTag W,codes.valid,codes.valid,
    fun _ => ⟨0,Or.inl rfl,rfl,rfl⟩⟩
def all (k : Nat) : World := fun i => i ≤ k
def without (k j : Nat) : World := fun i => i ≤ k ∧ i ≠ j+1
abbrev full (k t) := check (test (all k)) t σ
def reduced (k : Nat) (t : Ty) : Rel :=
  fun x y => ∀ j, j < k → check (test (without k j)) t σ x y

theorem fresh : insertAt 0 bit σ = σ := by funext i; cases i <;> rfl

theorem variance (k j t ρ x y) :
    (uniform true t →
      check (test (all k)) t ρ x y → check (test (without k j)) t ρ x y) ∧
    (uniform false t →
      check (test (without k j)) t ρ x y → check (test (all k)) t ρ x y) := by
  induction t generalizing ρ x y with
  | var => exact ⟨fun _ h => h,fun _ h => h⟩
  | arr a b ha hb =>
    exact ⟨fun p h u v cu cv m =>
      (hb _ _ _).1 p.2 (h u v cu cv ((ha _ _ _).2 p.1 m)),
      fun p h u v cu cv m =>
      (hb _ _ _).2 p.2 (h u v cu cv ((ha _ _ _).1 p.1 m))⟩
  | all t ih =>
    constructor
    · intro p h i c ok
      apply (ih _ _ _).1 p.2
      apply h i c
      exact ok.imp_right (fun a => ⟨a.1.1,a.2⟩)
    · intro p; cases p.1

theorem high {t} (a : Body t) (e : Policy Nat) : check e t σ big big := by
  induction a with
  | var => exact Iff.rfl
  | arr _ _ _ h => intro x y _ _ _; rw [bigAp,bigAp]; exact h
  | poly _ h =>
    intro i c _ x y _ _ _
    rw [Positions.weaken]
    simp only [bigAp]; exact h

/-- On the result spine use only nonzero tags. Inside a domain retain
every test, including the full choice of candidates at zero. -/
def privateOnly (k : Nat) : Ty → Rel
  | .var _ => bit.rel
  | .arr a b => arrow (full k a) (privateOnly k b)
  | .all b => fun x y => ∀ i, i < k →
      privateOnly k b (ap x (codes.get (i+1))) (ap y (codes.get (i+1)))

theorem restrict {k t x y} (h : full k t x y) : privateOnly k t x y := by
  induction t generalizing x y with
  | var => exact h
  | arr a b _ ih => exact fun u v cu cv q => ih (h u v cu cv q)
  | all b ih =>
    intro i hi
    have d := h (i+1) bit (Or.inr ⟨hi,rfl⟩)
    rw [fresh] at d
    exact ih d

end F17.Markers
