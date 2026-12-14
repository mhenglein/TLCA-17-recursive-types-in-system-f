import FrontierResearch.ChoiceUnions.Partitions

/-! Four labels. Two carry a string and one selects a single
tip. The last carries a fixed predicate failing at the root. -/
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

abbrev Mark := Tree Node
def y := leaf 0
def d := leaf 1
def label (i : Nat) : Pred Nat := fun j => j = i

def marked (s : Tip → Prop) : Mark
  | none, _ => False
  | some i, z => z = d → s i

def base : Mark := marked (fun _ => True)
def key (i : Tip) : Mark := fun j _ => j = some i
def bit (s : Bits) (i : Tip) := i.2 = true ↔ s i.1
def leftChoice (s : Bits) : Mark := marked (bit s)
def rightChoice (s : Bits) : Mark := marked (fun i => ¬ bit s i)

def options (p : Pair) : Nat → Mark → Prop
  | 0, P => P = base
  | 1, P => P none y ∨ ∃ s, p.1 s ∧ P = leftChoice s
  | 2, P => P none y ∨ ∃ s, p.2 s ∧ P = rightChoice s
  | 3, P => ∃ i, P = key i
  | _+4, _ => False

def policy (p : Pair) : Policy forest where
  permits L P := persistent P ∧ (L = nothing _ ∨ ∃ i, L = label i ∧ options p i P)
  all _ h := ⟨h,.inl rfl⟩
  legal h := h.1

theorem markedOK (s) : persistent (marked s) := by
  intro i j o z h
  rcases o with rfl|rfl
  · exact False.elim h
  exact h

theorem keyOK (k) : persistent (key k) := by
  intro i j o z h
  change i = some k at h
  subst i
  exact last o

theorem choose {p i P} (x : persistent P) (o : options p i P) :
    (policy p).permits (label i) P := ⟨x,.inr ⟨i,rfl,o⟩⟩

theorem atOne {p L P} (i) (h : (policy p).permits L P)
    (v : fits L (single i)) : options p i P := by
  have z := (fitsOne _ _).mp v
  rcases h.2 with rfl|⟨j,rfl,u⟩
  · exact False.elim z
  exact (show i = j from z).symm ▸ u

theorem atLabel (i) : fits (label i) (single i) := (fitsOne _ _).mpr rfl

theorem coversLabel {p L P} (i) (h : (policy p).permits L P)
    (v : L i) : options p i P := atOne _ h ((fitsOne _ _).mpr v)

end F17.ChoiceUnions
