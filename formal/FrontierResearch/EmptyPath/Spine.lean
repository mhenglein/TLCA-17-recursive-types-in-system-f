import FrontierResearch.NestedChoices.Controls

/-! Force a result path with no type demands at all. Neither
the types of the two programs nor the child are used here. -/
namespace F17.EmptyPath
open ChoiceUnions
open ExactResources (Web Bag single trace fits fitsOne fitsEmpty nothing listRep supply
  Value oneSupply zeroSupply addSupply consB weight weightOne weightZero weightSum)
open FiniteSpecialisation.Relative (T a)
open TraceRelabeling (forest Node leaf Jty Y require skip ask)
open MarkedObservations (member fitsMembers)
open SwappedModels (front)
open NestedChoices (F W)
open PairedTraces (nilLeft onSingles Down)

variable {t : Ty} {w : Web}

noncomputable def silent := need 3 (omitArg (omitArg (omitArg y)))
noncomputable def support := require forest 0 (use silent y)
noncomputable def N (z) := require forest 0 (use (use support (use z y)) y)

noncomputable def never : PairedTraces.Reading forest forest :=
  PairedTraces.view (fun _ _ => False) (fun _ _ => False)

def absent (q : Node) := ¬ never.term q q
def emptyPath (q : Node) := ∀ u, Down q u → forest.ty.arg u = 0

theorem leafFalse : ¬ never.term y y := fun h => (PairedTraces.leafLeft _ _ _ _).mp h

theorem fails : absent support := by
  have a : never.term silent silent := by
    unfold silent need require
    rw [never.poly,onSingles]
    exact fun u => False.elim u
  unfold absent support require use ask
  rw [never.poly,never.arrow,onSingles]
  exact fun h => leafFalse (h (nilLeft _ _) a)

theorem always (z) : absent (N z) := by
  unfold absent N require use ask
  rw [never.poly,never.arrow,onSingles,never.arrow,onSingles]
  exact fun h => leafFalse (h (nilLeft _ _) (fun u => False.elim (fails u)))

theorem emptySlot {q : Node} (h : absent q) :
    forest.ty.arg q = 0 ∧ absent (forest.ty.result q) := by
  have e := never.poly (forest.ty.arg q) (forest.ty.arg q)
    (forest.ty.result q) (forest.ty.result q)
  rw [forest.ty.eta] at e
  constructor
  · apply Classical.byContradiction
    intro a
    obtain ⟨i,v⟩ := hasItem a
    exact h (e.mpr (fun p => False.elim (p i v i v)))
  exact fun k => h (e.mpr (fun _ => k))

theorem step {q : Node} (h : absent q) : absent (forest.tm.result q) := by
  have e := never.arrow (forest.tm.arg q) (forest.tm.arg q)
    (forest.tm.result q) (forest.tm.result q)
  rw [forest.tm.eta] at e
  exact fun k => h (e.mpr (fun _ => k))

theorem down {q u} (h : absent q) (d : Down q u) : absent u := by
  induction d with
  | start => exact h
  | term _ a => exact step a
  | type _ a => exact (emptySlot a).2

theorem raw {e r z q} (h : trace forest e r (N z) q) : emptyPath q :=
  fun _ v => (emptySlot (down (fun k => always z ((PairedTraces.compare never h h).mpr k)) v)).1

end F17.EmptyPath
