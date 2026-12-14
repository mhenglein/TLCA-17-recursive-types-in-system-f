import FrontierResearch.EarlierChoice.Result
import FrontierResearch.EmptyPath.Results

/-! Each later star has the four original labels. Further singleton labels allow either constant predicate. -/
namespace F17.BranchOffers
open SwappedModels (add front next head tail)
open ExactResources (Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports supports offerSupport oneSupply zeroSupply addSupply)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M alg)
open ChoiceUnions (Tree World Tip Mark persistent Pair policy separate combine label
  reaches here below last chain ready later variance fromHere same included arr Policy test interp allT y d need use omitArg useAt key keyOK atLabel)
variable {p q : Pair} {R : Type} [Cost R]

def constant (b : Prop) : Mark := fun _ _ => b

def more (L : Pred Nat) (X : Mark) :=
  ∃ i, 4 ≤ i ∧ L = label i ∧ ∃ b : Prop, X = constant b

def star (p : Pair) : Policy forest where
  permits L X := (policy p).permits L X ∨ more L X
  all _ h := .inl ((policy p).all _ h)
  legal := by
    rintro _ _ (h|⟨_,_,_,_,rfl⟩)
    · exact (policy p).legal h
    exact fun _ _ z => z

theorem grows (p q) : ChoiceUnions.covers (star p) (star q) := by
  rintro L X (h|h)
  · obtain ⟨Y,v,b⟩ := ChoiceUnions.dominates p q L X h
    exact ⟨Y,.inl v,b⟩
  exact ⟨_,.inr h,fun _ _ e => e⟩

theorem join (p q) : ChoiceUnions.Combines (star p) (star q) (star (combine p q)) := by
  have h := ChoiceUnions.combined p q
  refine ⟨fun _ _ a => Or.imp (h.left _ _) id a,fun _ _ a => Or.imp (h.right _ _) id a,
    ?_,grows _ _,grows _ _⟩
  rintro L X (v|v)
  · exact Or.imp Or.inl Or.inl (h.split _ _ v)
  exact .inl (.inr v)

theorem consult (p : Pair) (f) {i : Nat} (e : i < 4) (z) :
    allT (star p) f none (need i z) ↔
    ∀ X, persistent X → ChoiceUnions.options p i X → f X none z := by
  rw [← ChoiceUnions.look,allT,allT]
  refine ⟨fun h L X b => h _ _ (.inl b),?_⟩
  rintro h L X (v|⟨j,u,rfl,_⟩) b
  · exact h _ _ v b
  rw [need,require,forest.ty.left,fitsOne] at b
  have a : i = j := b
  omega

end F17.BranchOffers
