import FrontierResearch.ChoiceUnions.Upper

/-! Read a singleton type demand and a singleton term demand.
In an implication to y only the root can fail. In a map to d
any of the incomparable leaves can witness a failure. -/
namespace F17.ChoiceUnions
open SwappedModels (add front next head tail)
open ExactResources (Web Bag bag single listRep Pred Value Env tag val table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB
  fits fitsOne fitsEmpty provides present supports presentSupports provided offer presented offerSupport)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open TraceRelabeling (forest Node leaf Jty Y nextNode skip ask require)

variable {w : Web} {R A B : Type} [Cost R]

variable {p q : Pair}


noncomputable def need (k : Nat) (x : Node) := require forest (single k) x
noncomputable def use (x z : Node) := ask forest x z
noncomputable def omitArg (x : Node) := skip forest x
def atLeaves (P : Mark) (x : Node) := ∀ t, P (some t) x

theorem look (p : Pair) (f) (i u) :
    allT (policy p) f none (need i u) ↔
    ∀ X, persistent X → options p i X → f X none u := by
  rw [allT,need,require,forest.ty.right,forest.ty.left]
  exact ⟨fun h X a e => h _ _ (choose a e) (atLabel i),
    fun h _ _ a e => h _ ((policy p).legal a) (atOne i a e)⟩

theorem useAt (P Q : Mark) (i x z) :
    arr forest P Q i (use x z) ↔ ∀ j, reaches i j → P j x → Q j z := by
  rw [arr,use,ask,forest.tm.left,forest.tm.right]
  simp only [fitsOne]

theorem rootAt (P Q : Mark) (x z) (a : atLeaves Q z) :
    arr forest P Q none (use x z) ↔ (P none x → Q none z) := by
  rw [useAt]
  constructor
  · exact fun h => h _ (here _)
  rintro h (_|j) _ b
  · exact h b
  exact a j

theorem markedY (s) : atLeaves (marked s) y :=
  fun _ e => by cases e

theorem rootFalse (P : Mark) (x s) :
    arr forest P (marked s) none (use x y) ↔ ¬ P none x :=
  rootAt _ _ _ _ (markedY s)

theorem atTipOf (P Q : Mark) {x z} (a : atLeaves Q z) :
    atLeaves (arr forest P Q) (use x z) := by
  intro i
  rw [useAt]
  intro j h _
  rw [last h]
  exact a i

theorem skippedAt (P Q : Mark) (x) (h : persistent Q) :
    arr forest P Q none (omitArg x) ↔ Q none x := by
  rw [arr,omitArg,skip,forest.tm.left,forest.tm.right]
  exact ⟨fun o => o _ (here _) (fitsEmpty _),fun a _ e _ => h e _ a⟩

theorem omittedAt (P Q : Mark) {z} (a : atLeaves Q z) :
    atLeaves (arr forest P Q) (omitArg z) := by
  intro i
  rw [arr,omitArg,skip,forest.tm.right]
  intro j h _
  rw [last h]
  exact a i

theorem access (m : Tip → Prop) (i) :
    arr forest (key i) (marked m) none (use d d) ↔ m i := by
  rw [useAt]
  constructor
  · intro h;exact h _ (below _) rfl rfl
  intro v j _ e
  change j = some i at e
  subst j
  exact fun _ => v

theorem forceBit (s t : Bits) :
    (∀ i, bit s i → bit t i) ↔ s = t := by
  constructor
  · intro h
    funext j
    apply propext
    constructor
    · intro u;exact (h (j,true) (iff_of_true rfl u)).mp rfl
    intro u
    apply Classical.byContradiction
    intro v
    have l := h (j,false) (iff_of_false Bool.false_ne_true v)
    exact Bool.false_ne_true (l.mpr u)
  rintro rfl _ e;exact e

end F17.ChoiceUnions
