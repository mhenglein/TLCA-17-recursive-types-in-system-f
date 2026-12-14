import FrontierResearch.EarlierChoice.Result
import FrontierResearch.EmptyPath.Results

/-! One extra offer at a chosen label. At each tip a single option covers an entire bag of simultaneous demands. -/
namespace F17.LimitedOffers
open SwappedModels (front)
open ExactResources (Bag bag single Pred nothing fits fitsOne fitsEmpty trace)
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M)
open ChoiceUnions (Tree World Tip Mark persistent Policy label key keyOK base y d markedOK
  reaches here below last chain later variance fromHere same included arr allT layer handler
  payload test interp need use omitArg useAt atLabel)
open EarlierChoice (box)
variable {s : Ty} {i : Nat}

def zero : Mark := fun _ _ => False
def full : Mark := fun _ _ => True
def corner := key (0,false)
def old (i : Nat) (X : Mark) :=
  (i = 0 ∧ X = base) ∨ (i = 3 ∧ ∃ t, X = key t) ∨
  ((i = 1 ∨ i = 2) ∧ (X = zero ∨ X = full))
def extra (i : Nat) (X : Mark) := (i = 1 ∨ i = 2) ∧ X = corner
def options (a i : Nat) (X : Mark) := old i X ∨ (i = a ∧ extra i X)
def menu (a : Nat) : Policy forest where
  permits L P := persistent P ∧ (L = nothing _ ∨ ∃ i, L = label i ∧ options a i P)
  all _ h := ⟨h,.inl rfl⟩
  legal h := h.1

theorem good {a X} (h : options a i X) : persistent X := by
  rcases h with (⟨_,rfl⟩|⟨_,t,rfl⟩|⟨_,rfl|rfl⟩)|⟨_,_,rfl⟩
  · exact markedOK _
  · exact keyOK _
  · exact fun _ _ f => f
  · exact fun _ _ f => f
  exact keyOK _

theorem chosen {a X} (o : options a i X) : (menu a).permits (label i) X :=
  ⟨good o,.inr ⟨i,rfl,o⟩⟩

theorem atLabelOnly {a X L} (i) (h : (menu a).permits L X)
    (v : fits L (single i)) : options a i X := by
  have z := (fitsOne _ _).mp v
  rcases h.2 with rfl|⟨j,rfl,u⟩
  · exact False.elim z
  exact (show i = j from z).symm ▸ u

theorem readAt (a : Nat) (f) (i u) :
    allT (menu a) f none (need i u) ↔
    ∀ X, options a i X → f X none u := by
  rw [allT,need,require,forest.ty.left,forest.ty.right]
  exact ⟨fun h X e => h _ _ (chosen e) (atLabel i),
    fun h _ _ v e => h _ (atLabelOnly i v e)⟩

theorem keyAt (a t) : (menu a).permits (label 3) (key t) :=
  chosen (.inl (.inr (.inl ⟨rfl,t,rfl⟩)))

theorem enabled (a) : EmptyPath.enabled (menu a) :=
  ⟨_,_,keyAt a (0,false),rfl⟩

theorem overlap (a : Nat) : ChoiceUnions.extendsBy (menu 0) (menu a) := by
  rintro L P ⟨h,rfl|⟨j,rfl,v|⟨e,b,_⟩⟩⟩
  · exact (menu a).all _ h
  · exact chosen (.inl v)
  omega

theorem totalTip {a L P} (h : (menu a).permits L P) (t) :
    ∃ Q, (menu a).permits L Q ∧ ∀ z, Q (some t) z := by
  rcases h.2 with rfl|⟨j,rfl,(⟨rfl,_⟩|⟨rfl,_⟩|⟨b,_⟩)|⟨_,b,_⟩⟩
  · exact ⟨full,(menu a).all _ (fun _ _ f => f),fun _ => trivial⟩
  · exact ⟨base,chosen (.inl (.inl ⟨rfl,rfl⟩)),fun _ _ => trivial⟩
  · exact ⟨_,keyAt a t,fun _ => rfl⟩
  all_goals exact ⟨full,chosen (.inl (.inr (.inr ⟨b,.inr rfl⟩))),fun _ => trivial⟩

end F17.LimitedOffers
