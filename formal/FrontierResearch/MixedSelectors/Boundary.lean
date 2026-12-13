import FrontierResearch.MixedSelectors.Law
import FrontierResearch.ProperSubtree.Identity

/-! Two failed shortcuts. Observing a key is insufficient to recover
partial tags. Reusing both old predicates loses literal instantiation. -/
namespace F17.MixedSelectors.Boundary
open Pure.Model Diagonal ProperSubtree
open Tags (Can bot cb cp ap absD eval constFin closedAbs initial tiny)
open Tags.Boundary (finId)
open Selector (left right options)
open Pattern (idI)

def observation := Tok.arr [] (.arr [.ground] (.arr [] .ground))
def keyOnly (g : Cuts) (f : D) := absD (fun t => keyed .two g t (ap f t))

theorem selectorTest :
    Closed left ∧ (Q .two).holds left ∧ (Q .two).holds right ∧
    ¬ (Q .two).holds (Square.joinD left right) := by
  obtain ⟨p,_,a,b,c⟩ := Selector.counterexample (outside atO options)
  exact ⟨p,(original .two _).mpr a,(original .two _).mpr b,fun v => c ((original .two _).mp v)⟩

/-- The tag domain is empty. The input at the first arrow supplies
ground. Requiring a tag key loses this token at every depth. -/
theorem keyLoss : left observation ∧ (∀ g, ¬ keyOnly g left observation) ∧
    cut (sizeOf observation) .two left observation := by
  have v : left observation := member (show Tok.ground ∈ [Tok.ground] by simp)
  refine ⟨v,?_,recover _ .two selectorTest.1 _ (Nat.le_refl _) v⟩
  intro g
  have z (a) : ¬ hull [] a := by simp [hull]
  rintro (⟨_,_,h,_⟩|⟨_,h,_⟩) <;> exact z _ h

def old : Slot → Can
  | .one => Interval.Q
  | .two => SelectorUnions.Q

def pasted : Policy := fun t q => ∀ j, t = ty j → ∀ x, q.holds x ↔ (old j).holds x

def constArgs (s : Slot) (v : D) :=
  match s with
  | .one => absD (fun _ => v)
  | .two => absD (fun _ => absD (fun _ => v))

/-- Ignore the arguments and return v at exactly the other tag. -/
def pulse (s j : Slot) (v : D) := absD (fun t a => t (key (ty j)) ∧ constArgs s v a)

theorem finPulse (s j v) : Tags.Fin (fun t a => t (key (ty j)) ∧ constArgs s v a) :=
  fun t a => both (finId t (key (ty j))) (constFin (constArgs s v) t a)

theorem closedPulse (s j) {v} (p : Closed v) : Closed (pulse s j v) := by
  have h : Closed (constArgs s v) := by
    cases s
    · exact closedAbs (constFin _) (fun _ _ => p)
    · exact closedAbs (constFin _) (fun _ _ => closedAbs (constFin _) (fun _ _ => p))
  exact closedAbs (finPulse _ _ _) (fun _ _ _ _ e z => ⟨z.1,h e z.2⟩)

theorem atPulse (s j v) {x y} (h : Closed x) (k : Closed y) :
    act s (pulse s j v) (ty j) x y = v := by
  have e : ap (pulse s j v) (code (ty j)) = constArgs s v := by
    rw [pulse,eval (finPulse _ _ _) (show Closed (code (ty j)) from cp _)]
    funext a
    simp
  rw [act,e]
  cases s <;> simp only [run,constArgs,eval (constFin _) h,eval (constFin _) k]

theorem offPulse (s j v t x y) (d : t ≠ ty j) : act s (pulse s j v) t x y = bot := by
  have e : ap (pulse s j v) (code t) = bot := by
    rw [pulse,eval (finPulse _ _ _) (show Closed (code t) from cp _)]
    funext a
    simp [d,bot]
  rw [act,e]
  cases s <;> simp [run]

theorem pulsePasses {W : Policy} {s j v}
    (p : ∀ q, W (ty j) q → q.holds v) : holds W (ty s) initial (pulse s j v) := by
  apply (meaning _ _ _).mpr
  intro t _ q k x y h l _ _
  by_cases d : t = ty j
  · subst t
    rw [atPulse _ _ _ h l]
    exact p q k
  rw [offPulse _ _ _ _ _ _ d]
  exact q.base

theorem pulseFails {W : Policy} {s j v} (p : W (ty j) tiny) (m : v ≠ bot) :
    ¬ holds W (ty s) initial (pulse s j v) := by
  intro z
  have e : act s (pulse s j v) (ty j) bot bot = bot :=
    (meaning _ _ _).mp z _ (shape j).1 tiny p bot bot cb cb rfl rfl
  rw [atPulse _ _ _ cb cb] at e
  exact m e

theorem idPasses (W) : holds W I initial idI := by
  intro t _ q _ x h a
  rw [Pattern.idI,eval (constFin _) (show Closed (code t) from cp _),Pattern.w,eval finId h]
  exact a

theorem firstPasses (W) : holds W K initial left := by
  intro t _ q _ x h a y k _
  rw [Selector.first t h k]
  exact a

theorem oldLiteral (s) (v) :
    (old s).holds v ↔ holds (Exact.policy (ty s) (old s)) (ty s) initial v := by
  cases s
  · exact Interval.original v
  · exact SelectorUnions.original v

/-- For either component, a closed semantic value passes under both
two-tag policies and fails the corresponding old one-tag predicate. -/
theorem gap (s) : ∃ f, Closed f ∧ (Q s).holds f ∧ holds pasted (ty s) initial f ∧
    ¬ (old s).holds f := by
  have witness (j) (v : D) (d : ty j ≠ ty s) (c : Closed v) (m : v ≠ bot)
      (a : ∀ W, holds W (ty j) initial v) :
      Closed (pulse s j v) ∧ (Q s).holds (pulse s j v) ∧
      holds pasted (ty s) initial (pulse s j v) ∧ ¬ (old s).holds (pulse s j v) := by
    refine ⟨closedPulse _ _ c,(original _ _).mpr (pulsePasses ?_),pulsePasses ?_,?_⟩
    · exact fun q h => (h j rfl v).mpr ((original j v).mpr (a _))
    · exact fun q h => (h j rfl v).mpr ((oldLiteral j v).mpr (a _))
    exact fun h => pulseFails (Exact.outside (old s) d tiny) m ((oldLiteral s _).mp h)
  cases s
  · have m : left ≠ bot := fun e => (show bot observation from e ▸ keyLoss.1)
    exact ⟨_,witness .two left disjoint.symm selectorTest.1 m firstPasses⟩
  · have m : idI ≠ bot := by
      let a := Tok.arr [] (.arr [.ground] .ground)
      have b : idI a := member (show Tok.ground ∈ [Tok.ground] by simp)
      exact fun e => (show bot a from e ▸ b)
    exact ⟨_,witness .one idI disjoint Pattern.ci m idPasses⟩

theorem literalFailure (s) : ¬ pasted (ty s) (interp pasted (ty s) initial) := by
  obtain ⟨f,_,_,h,v⟩ := gap s
  exact fun m => v ((m s rfl f).mp h)

theorem substitutionFailure : ¬ accepts pasted pasted := by
  let τ : Assign := fun _ => vv
  have l : legal τ := fun _ => validVV
  have h : agrees pasted τ initial := fun _ j e => False.elim (atO j e)
  exact fun k => literalFailure .one (k l h I)

end F17.MixedSelectors.Boundary
