import FrontierResearch.AddressPrices.Results

/-! Relate *all* pairs of observations of one function. In
particular the two argument bags may have different sizes. -/
namespace F17.PairedTraces
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost

variable {A B J K R S : Type} [Cost R] [Cost S]
open TraceRelabeling (imp Node leaf forest Link nextNode endAt ask start skip input output)
variable {w v : Web}
open MarkedObservations (member fitsMembers wants)
open ExactResources (fits fitsOne fitsEmpty fitsAt provides provided present offer presented offerSupport
  supports presentSupports supplyOf)


abbrev Rel (A B : Type) := A → B → Prop
def cross (r : Rel A B) (k : Bag A) (l : Bag B) :=
  ∀ x, member x k → ∀ y, member y l → r x y

structure Reading (w v : Web) where
  term : Rel w.D v.D
  label : Rel w.L v.L
  arrow : ∀ k l p q, term (w.tm.code k p) (v.tm.code l q) ↔ (cross term k l → term p q)
  poly : ∀ k l p q, term (w.ty.code k p) (v.ty.code l q) ↔ (cross label k l → term p q)

def together (r : Rel A B) (x : Value A R) (y : Value B S) :=
  ∀ p i, x p i → ∀ q j, y q j → r p q

theorem paid {x : Value A R} {y : Value B S} {k l i j} {r : Rel A B}
    (h : together r x y) (a : supply x k i) (b : supply y l j) : cross r k l := by
  intro p u q z
  obtain ⟨m,d⟩ := (fitsMembers _ _).mp (provides (presentSupports x) a) p u
  obtain ⟨n,f⟩ := (fitsMembers _ _).mp (provides (presentSupports y) b) q z
  exact h _ _ d _ _ f

def showBag (R : Type) [Cost R] (l : Bag A) : Value A R := offer R (fun p => member p l)

theorem vivid (R : Type) [Cost R] (l : Bag A) : supply (showBag R l) l 0 :=
  provided ((fitsMembers _ _).mpr fun _ u => u) _

theorem seen {r : Rel A B} {k l} (h : cross r k l) :
    together r (showBag R k) (showBag S l) :=
  fun _ _ a _ _ b => h _ a.1 _ b.1

theorem nilLeft (r : Rel A B) (l) : cross r 0 l :=
  fun _ u => False.elim ((fitsMembers _ _).mp (fitsEmpty (nothing _)) _ u)
theorem nilRight (r : Rel A B) (k) : cross r k 0 :=
  fun _ _ _ u => False.elim ((fitsMembers _ _).mp (fitsEmpty (nothing _)) _ u)

theorem atOne (a x : A) : member x (single a) ↔ x = a := by
  constructor
  · intro h
    exact (fitsMembers _ _).mp ((fitsOne (fun t => t = a) a).mpr rfl) _ h
  rintro rfl
  exact ⟨_,rfl,List.mem_cons_self⟩

theorem onSingles (r : Rel A B) (x y) : cross r (single x) (single y) ↔ r x y := by
  simp [cross,atOne]

end F17.PairedTraces
