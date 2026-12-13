import FrontierResearch.SelectorReader.Pairing
import FrontierResearch.FiniteSpecialisation.Separation

/-! Cross-check against #62 at 202f630ccd23d90bad70c5cc34a4f724388ec625.
This test is external to the import tree. See results/selector-reader/verification.md. -/
namespace F17.SelectorReader.Reader62
open FiniteSpecialisation
open Pure.Model (Valid)
open Pairing (pair get proj)

theorem programs :
    Has 0 [] (pair (T false) (C false)) (.arr (T false) (.arr (T false) (T false))) ∧
    Has 0 [] (get (T false) (D false) 1) (.arr (T false) (T false)) ∧
    Has 0 [] (get (T false) (D false) 0) (.arr (T false) (T false)) :=
  Pairing.typed (by simp [T,H,FiniteSpecialisation.Q,R,a,bit,sel,Ty.liftAt,Ty.ok])
    (FiniteSpecialisation.typed false).1 (FiniteSpecialisation.typed false).2

theorem openProjections :
    Conv (proj (T false) (C false) (D false) 1) (.var 1) ∧
    Conv (proj (T false) (C false) (D false) 0) (.var 0) :=
  Pairing.openPair (FiniteSpecialisation.typed false).1
    (FiniteSpecialisation.typed false).2 (recovery false)

theorem paired {ξ ρ} (g : Valid ξ) (r : Valid ρ) :
    val (proj (T false) (C false) (D false) 1) ξ ρ = ρ 1 ∧
    val (proj (T false) (C false) (D false) 0) ξ ρ = ρ 0 :=
  Pairing.model (FiniteSpecialisation.typed false).1
    (FiniteSpecialisation.typed false).2 (recovery false) g r

theorem bothReaders (p : Bool) {ξ ρ} (g : Valid ξ) (r : Valid ρ) :
    val (FiniteSpecialisation.cut p) ξ ρ = ρ 0 :=
  sound (recovery p) g r

theorem underPolicy (p : Bool) {W} (s : accepts W W) {i q} (o : Ty.ok 0 i) (h : W i q) :
    holds W (.arr (R p (T p)) (T p)) (fun _ => q) (raw i (C p)) ∧
    holds W (.arr (T p) (R p (T p))) (fun _ => q) (raw i (D p)) :=
  ⟨SelectorReader.typed s o h (FiniteSpecialisation.typed p).1,
   SelectorReader.typed s o h (FiniteSpecialisation.typed p).2⟩

theorem quantified {c r input f} (hc : Has 0 [] c (.arr input (T true)))
    (hr : Has 0 [] r (Interaction.recursion (T true) f)) : ¬ Algebra.Law (T true) c r := by
  apply noRule _ _ _ hc hr
  · simp [T,H,FiniteSpecialisation.Q,R,a,Ty.liftAt,Ty.ok]
  · simp [T,H,FiniteSpecialisation.Q,R,a,Ty.liftAt,Diagonal.check,Diagonal.safe,Instances.sign]
  · simp [T,H,FiniteSpecialisation.Q,R,a,Ty.liftAt,ProperSubtree.covers,Ty.ok]

theorem boolOutside : ¬ ProperSubtree.covers scope true (T false) := by
  simp [T,H,FiniteSpecialisation.Q,R,a,bit,sel,Ty.liftAt,ProperSubtree.covers,Ty.ok,scope]
  intro i
  cases i <;> decide

theorem noFullLaw (p : Bool) {c r input f} (hc : Has 0 [] c (.arr input (T p)))
    (hr : Has 0 [] r (Interaction.recursion (T p) f)) : ¬ Algebra.Law (T p) c r :=
  noRecursor p hc hr

#print axioms programs
#print axioms openProjections
#print axioms paired
#print axioms bothReaders
#print axioms underPolicy
#print axioms quantified
#print axioms boolOutside
#print axioms noFullLaw
end F17.SelectorReader.Reader62
