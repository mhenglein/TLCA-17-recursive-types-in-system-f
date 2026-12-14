import FrontierResearch.PredicateChoices.Body

namespace F17.PredicateChoices
open Pure.Model Diagonal
open Tags (ap absD bot cb cp closedAbs closedAp constFin finAp eval)
open Tags.Boundary (finId)
open Halving (pack packClosed packFin)
open ArbitraryCarrier (label legalLabel injective)

abbrev Value := {x : D // Closed x}
abbrev Table := Nat → Value → Prop
abbrev Matrix := Table → Value → Prop

def tag (d r : Nat) := label (d+r+2)
def mark (m : Nat) := code (label m)
def box m := ExactStep.record (mark m)

theorem inject {s t} (p : code s = code t) : s = t :=
  (hit _ _).mp (p.symm ▸ (show code t (key t) from Ent.refl))

theorem equal {i j x y a b s t} (h : box i x a s = box j y b t) :
    i = j ∧ x = y ∧ a = b ∧ s = t :=
  ⟨injective (inject (ExactStep.fields h).1),(ExactStep.fields h).2⟩

theorem nonempty (m x y z) : box m x y z ≠ bot := ExactStep.present _ _ _ _
theorem good (m) {x y z} (a : Closed x) (b : Closed y) (c : Closed z) :
    Closed (box m x y z) := packClosed (packClosed (cp _) a) (packClosed b c)

theorem finite (m) {x y z} (a : Tags.Fin x) (b : Tags.Fin y) (c : Tags.Fin z) :
    Tags.Fin (fun w => box m (x w) (y w) (z w)) :=
  ExactStep.finite (constFin _) a b c

def prompt z := box 0 z bot bot
def signBit (b : Bool) := if b then mark 1 else mark 0
def pin i b x := box 1 (mark i) (signBit b) x
def record (r : Nat) z t f q := box (r+2) z t (pack f q)

theorem pinEq {i j b c x y} (h : pin i b x = pin j c y) :
    i = j ∧ b = c ∧ x = y := by
  obtain ⟨_,v,w,p⟩ := equal h
  refine ⟨injective (inject v),?_,p⟩
  cases b <;> cases c
  all_goals first | rfl | exact False.elim (by have z := injective (inject w); contradiction)

theorem pinGood (i b) {x} (h : Closed x) : Closed (pin i b x) := by
  apply good _ (cp _) _ h
  unfold signBit
  split <;> exact cp _

theorem promptFin {z} (u : Tags.Fin z) : Tags.Fin (fun w => prompt (z w)) :=
  finite 0 u (constFin _) (constFin _)
theorem recordFin (r) {z t f q} (a : Tags.Fin z) (b : Tags.Fin t)
    (c : Tags.Fin f) (d : Tags.Fin q) :
    Tags.Fin (fun w => record r (z w) (t w) (f w) (q w)) :=
  finite _ a b (packFin c d)

end F17.PredicateChoices
