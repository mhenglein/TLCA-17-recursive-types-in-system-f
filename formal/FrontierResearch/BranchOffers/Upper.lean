import FrontierResearch.BranchOffers.Iterator
import FrontierResearch.LimitedOffers.Result

/-! The single request at the package has an unchanged set of initial assignments on at least one side. The map returns at M and the H inputs then transfer. -/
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

open EarlierChoice (box)
open EmptyPath (requests emptyPath)
open ChargedTests (rigid)
variable {m : Nat} {x z : Node}

def quiet (m : Nat) (x : Node) :=
  ∀ L X, permit m L X → fits L (forest.ty.arg x) →
    ∃ K, permit 0 K X ∧ fits K (forest.ty.arg x)

theorem eitherQuiet (x) : quiet 4 x ∨ quiet 5 x := by
  have h (i : Nat) (a : fits (label i) (forest.ty.arg x) → forest.ty.arg x = 0) :
      quiet i x := by
    rintro L X (b|⟨j,rfl,b|⟨rfl,_,rfl⟩⟩) v
    · exact ⟨_,.inl b,v⟩
    · exact ⟨_,oldChoice _ b,v⟩
    exact ⟨_,.inl ⟨rfl,liveSelect _⟩,by rw [a v];exact fitsEmpty _⟩
  by_cases e : fits (label 4) (forest.ty.arg x)
  · right
    apply h
    intro w
    apply Classical.byContradiction
    intro k
    obtain ⟨j,b⟩ := ChoiceUnions.hasItem k
    have u : j = 4 := (fitsMembers _ _).mp e j b
    have r : j = 5 := (fitsMembers _ _).mp w j b
    exact absurd (u.symm.trans r) (by decide)
  exact Or.inl (h 4 (fun v => False.elim (e v)))

def Stable (s : Ty) := ∀ m, Incl (value m s) (value 0 s)

theorem stableM : Stable M := fun m => ⟨noGain m,fun _ => same _ _⟩

variable {s : Ty}

theorem unchanged (h : Stable s) (v : quiet m x) (A : View)
    (b : (field 0 (value 0 s) A).now x) : (field m (value m s) A).now x := by
  apply check (U := value m s) b.1
  intro L X u k g
  obtain ⟨K,a,t⟩ := v L X u k
  exact fire b a t ⟨included (mapUp (sameV X) (h m)) g.1,included (thin m (sameV X)).1 g.2⟩

theorem singleRead (o : s.ok 0) (h : Stable s)
    (b : requests forest z = ExactResources.single x) (v : quiet m x)
    (w : sees m (box s) z) : sees 0 (box s) z := by
  change (value m (box s)).now z at w
  change (value 0 (box s)).now z
  rw [atBox _ o] at w ⊢
  refine ⟨w.1,fun L X u f => ⟨(w.2 _ _ (keep m u) f).1,?_⟩⟩
  intro g
  apply (w.2 _ _ (keep m u) f).2
  rw [requests] at b
  rw [b,fitsOne] at g ⊢
  exact unchanged h v _ g

def separates (t : Ty) (z : Node) := sees 4 t z ∧ sees 5 t z ∧ ¬sees 0 t z

theorem blocked (o : s.ok 0) (h : Stable s) (a : emptyPath z)
    (k : rigid forest (box s) z) : ¬separates (box s) z := by
  rintro ⟨r,l,n⟩
  obtain ⟨x,t,_⟩ := LimitedOffers.unique o (a _ .start) k
  rcases eitherQuiet x with v|v
  · exact n (singleRead o h t v r)
  exact n (singleRead o h t v l)

end F17.BranchOffers
