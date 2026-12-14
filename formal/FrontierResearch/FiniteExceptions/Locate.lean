import FrontierResearch.FiniteExceptions.Prefix

/-! Follow a single path through the token. At a fixed
positive choice keep a witness to failure. Below a negative
choice the assignment may depend on the deletion. -/
namespace F17.FiniteExceptions
open ChoiceUnions
open ExactResources (Web Bag single trace fits fitsOne fitsEmpty nothing listRep supply
  Value oneSupply zeroSupply addSupply consB weight weightOne weightZero weightSum)
open FiniteSpecialisation.Relative (T a)
open TraceRelabeling (forest Node leaf Jty Y require skip ask)
open MarkedObservations (member fitsMembers)
open SwappedModels (front)
open NestedChoices (F W sign signed Prefix)
open PairedTraces (nilLeft onSingles Down)

open EmptyPath (signal top copy)


structure Event (n : Nat) (u : Ty) (p : Node) : Prop where
  above : n ≠ 0
  label : guardedAt p
  result : Visit y 0 true u (forest.ty.result p)
  argument : Visit d 0 false u (forest.ty.result p)
  shared : ∃ i, i < n ∧ ∃ x v, Visit x (i+1) v u (forest.ty.result p)
  choices : ∃ σ, isolates n u σ p

inductive Reach : Nat → Bool → Ty → Node → Prop where
  | stop {n u p} : Event n u p → Reach n true (.all u) p
  | left {n v u t z p} : member p (forest.tm.arg z) → Reach n (!v) u p →
      Reach n v (.arr u t) z
  | right {n v u t z} : Reach n v t (forest.tm.result z) → Reach n v (.arr u t) z
  | fixed {t z} : Reach 0 true t (forest.ty.result z) → Reach 0 true (.all t) z
  | neg {n t z} : Reach (n+1) false t (forest.ty.result z) → Reach n false (.all t) z
  | pos {n t z} : Reach (n+2) true t (forest.ty.result z) → Reach (n+1) true (.all t) z

variable {t u : Ty} {n : Nat} {v : Bool} {z : Node} {σ : Assignment forest}

theorem eventOf (a : guardedAt z) (h : isolates n t σ z) : Event n t z :=
  ⟨depends h,a,(indices h).1,(indices h).2,earlier h,σ,h⟩

theorem locate (a : ¬ bounded n v t σ z) : Reach n v t z := by
  induction t generalizing n v z σ with
  | var i => exact False.elim (a (variableOK _ _ _ _ _))
  | arr u t ih jh =>
    by_cases h : ∀ p, member p (forest.tm.arg z) → bounded n (!v) u σ p
    · exact .right (jh (fun r => a (arrowOK h r)))
    obtain ⟨p,f⟩ := Classical.not_forall.mp h
    obtain ⟨e,g⟩ := Classical.not_imp.mp f
    exact .left e (ih g)
  | all t ih =>
    cases v with
    | false => exact .neg (ih (fun b => a (negative b)))
    | true =>
      cases n with
      | zero =>
        have u : ¬ ∀ P, bounded 0 true t (front P σ) (forest.ty.result z) :=
          fun h => a (positive h)
        obtain ⟨P,g⟩ := Classical.not_forall.mp u
        exact .fixed (ih g)
      | succ n =>
        by_cases b : bounded (n+2) true t σ (forest.ty.result z)
        · exact .stop (eventOf (ownCut b a).1 (ownCut b a).2)
        exact .pos (ih b)

theorem necessary {e r} (a : Embeds 0 (G t) t e r) :
    ∃ z, trace forest e r probe z ∧ notices t z ∧ Reach 0 true t z := by
  obtain ⟨z,g,h⟩ := force a
  exact ⟨z,g,h,locate (noBound h)⟩

theorem full {e r} (o : t.ok 0) (c : Has 0 [] e (.arr (G t) t))
    (h : Has 0 [] r (Interaction.recursion t (G a))) (l : Algebra.Law t e r) :
    ∃ z, trace forest e (decode t r) probe z ∧ notices t z ∧ Reach 0 true t z :=
  necessary (split o c h l)

end F17.FiniteExceptions
