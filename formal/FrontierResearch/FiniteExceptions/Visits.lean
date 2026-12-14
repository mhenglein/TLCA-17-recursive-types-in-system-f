import FrontierResearch.FiniteExceptions.Moving

/-! Trace a change in truth to a visited occurrence, including
the exact demanded token and its sign. -/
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

variable {t u : Ty} {n : Nat} {v : Bool} {z : Node} {σ : Assignment forest}
open EmptyPath (signal top copy)

open SwappedModels (add next)

inductive Visit (x : Node) : Nat → Bool → Ty → Node → Prop where
  | var (k) : Visit x k true (.var k) x
  | left {k v u t z p} : member p (forest.tm.arg z) → Visit x k (!v) u p →
      Visit x k v (.arr u t) z
  | right {k v u t z} : Visit x k v t (forest.tm.result z) → Visit x k v (.arr u t) z
  | poly {k v t z} : Visit x (k+1) v t (forest.ty.result z) → Visit x k v (.all t) z

theorem reverseSign {x} (a : Visit x n v t z) : ¬ sign (!v) n t := by
  induction a with
  | var k => exact fun e => Bool.false_ne_true (e rfl)
  | left _ _ h => exact fun b => h b.1
  | right _ h => exact fun b => h b.2
  | poly _ h => exact h

def agrees (x : Node) (P Q : Mark) := (∀ i z, z ≠ x → P i z → Q i z) ∧ (∀ i z, Q i z → P i z)

theorem noChange {x P Q} (a : agrees x P Q)
    (h : ¬ Visit x n v t z) (m : Policy forest) (i : World) (σ : Assignment forest) :
    toSide v (interp m t (add n P σ) i z) (interp m t (add n Q σ) i z) := by
  induction t generalizing i n v σ z with
  | var j =>
    by_cases e : j = n
    · subst j
      simp only [interp,add,Nat.lt_irrefl,if_false,if_true]
      cases v
      · exact fun u => a.2 i z u
      exact fun u => a.1 i z (by rintro rfl;exact h (.var n)) u
    cases v <;> simp [interp,add,e,toSide]
  | arr u t ih jh =>
    have b (p) (d : member p (forest.tm.arg z)) (j) :=
      ih (n := n) (v := !v) (fun r => h (.left d r)) j σ
    have c (j) := jh (n := n) (v := v) (z := forest.tm.result z)
      (fun r => h (.right r)) j σ
    cases v
    · change interp m (.arr u t) (add n Q σ) i z → interp m (.arr u t) (add n P σ) i z
      intro k j o l
      exact c j (k j o ((fitsMembers _ _).mpr (fun p d => b p d j ((fitsMembers _ _).mp l p d))))
    change interp m (.arr u t) (add n P σ) i z → interp m (.arr u t) (add n Q σ) i z
    intro k j o l
    exact c j (k j o ((fitsMembers _ _).mpr (fun p d => b p d j ((fitsMembers _ _).mp l p d))))
  | all t ih =>
    have b (R P) : front R (add n P σ) = add (n+1) P (front R σ) := (next _ _ _ _).symm
    have f (R) := ih (n := n+1) (v := v) (z := forest.ty.result z)
      (fun r => h (.poly r)) i (front R σ)
    cases v <;> simp only [interp,toSide,Bool.false_eq_true,if_false,if_true] <;>
      intro k L R o d <;> rw [b] <;> exact f R (by rw [← b];exact k L R o d)

theorem indices (h : isolates n t σ z) :
    Visit y 0 true t (forest.ty.result z) ∧ Visit d 0 false t (forest.ty.result z) := by
  obtain ⟨i,_,τ,_,_,bad,good⟩ := h 0
  have a : agrees y (copy i false) (signal i false) := by
    constructor
    · rintro (_|k) u e o
      · exact False.elim (e o)
      exact o
    rintro (_|k) u o
    · exact False.elim o
    exact o
  have b : agrees d (signal i false) bottom := by
    constructor
    · rintro (_|k) u e o
      · exact False.elim o
      exact fun j => e j
    rintro (_|k) u o
    · exact False.elim o
    exact fun j => False.elim (o j)
  constructor
  · apply Classical.byContradiction
    intro e
    exact bad (noChange a e (menu whole) none τ
      (good (copy i false) (substituteOK (markedY _)) (.inr (.inr (.inl ⟨_,rfl⟩)))))
  apply Classical.byContradiction
  intro e
  exact bad (noChange b e (menu whole) none τ
    (good bottom (markedOK _) (.inr (.inl rfl))))

theorem mixed (h : isolates n t σ z) : ¬ sign true 0 t ∧ ¬ sign false 0 t :=
  ⟨reverseSign (indices h).2,reverseSign (indices h).1⟩

end F17.FiniteExceptions
