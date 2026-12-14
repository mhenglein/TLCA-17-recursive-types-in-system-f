import FrontierResearch.BranchOffers.Least
import FrontierResearch.BranchOffers.Signal

/-! Selections are initially false. A selected branch is true at every world on every token. Old choices always miss part of the required test or include an overlap. -/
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

abbrev Set := Pred Node
abbrev Region := Pred Pair

structure View where
  now : Set
  high : Pair → Mark

def Live (V : View) := (∀ p, persistent (V.high p)) ∧ ∀ p z, V.now z → V.high p none z

def select (c : Region) : View := ⟨nothing _,fun p => constant (c p)⟩

def emptyR : Region := fun _ => False
def allR : Region := fun _ => True
def one (b : Pair) : Region := fun p => p = b
def plus (b : Pair) : Region := fun p => separate p ∨ p = b
def basic : View := ⟨nothing _,fun _ => key (0,false)⟩

def old (i : Nat) (X : View) :=
  (i = 3 ∧ X = basic) ∨ (i = 7 ∧ X = select allR) ∨
  (i = 6 ∧ ∃ b, X = select (one b)) ∨
  ((i = 4 ∨ i = 5) ∧ (X = select emptyR ∨ ∃ b, ¬separate b ∧ X = select (plus b)))

def options (a i : Nat) (X : View) :=
  old i X ∨ (i = a ∧ (i = 4 ∨ i = 5) ∧ X = select separate)

def permit (a : Nat) (L : Pred Nat) (V : View) :=
  (L = nothing _ ∧ Live V) ∨ ∃ i, L = label i ∧ options a i V

theorem liveSelect (c) : Live (select c) :=
  ⟨fun _ => fun _ _ h => h,fun _ _ h => False.elim h⟩

theorem basicOK : Live basic := ⟨fun _ => keyOK _,fun _ _ h => False.elim h⟩

variable {m i : Nat} {L : Pred Nat} {V : View}

theorem splitOption (v : options m i V) :
    (i = 3 ∧ V = basic) ∨ (4 ≤ i ∧ ∃ c, V = select c) := by
  rcases v with (a|⟨h,rfl⟩|⟨h,b,rfl⟩|⟨h,rfl|⟨b,_,rfl⟩⟩)|⟨_,h,rfl⟩
  · exact .inl a
  all_goals exact .inr ⟨by omega,_,rfl⟩

theorem permitLive (v : permit m L V) : Live V := by
  rcases v with a|⟨_,_,h⟩
  · exact a.2
  rcases splitOption h with ⟨_,rfl⟩|⟨_,c,rfl⟩
  · exact basicOK
  exact liveSelect _

theorem remains (p) (v : permit m L V) : (star p).permits L (V.high p) := by
  rcases v with ⟨rfl,h⟩|⟨i,rfl,h⟩
  · exact (star p).all _ (h.1 p)
  rcases splitOption h with ⟨rfl,rfl⟩|⟨k,c,rfl⟩
  · exact .inl (ChoiceUnions.choose (keyOK _) ⟨_,rfl⟩)
  exact .inr ⟨i,k,rfl,_,rfl⟩

theorem keep (m) (v : permit 0 L V) : permit m L V := by
  rcases v with h|⟨i,rfl,b|⟨u,g,_⟩⟩
  · exact .inl h
  · exact .inr ⟨_,rfl,.inl b⟩
  omega

theorem chosen (h : options m i V) : permit m (label i) V :=
  .inr ⟨_,rfl,h⟩
theorem seen (i) (h : permit m L V) (v : fits L (single i)) : options m i V := by
  rw [fitsOne] at v
  rcases h with ⟨rfl,_⟩|⟨j,rfl,g⟩
  · exact False.elim v
  exact (show i = j from v).symm ▸ g

end F17.BranchOffers
