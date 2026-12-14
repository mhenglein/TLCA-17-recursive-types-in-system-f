import FrontierResearch.ChoiceUnions.Agreement

/-! No J observation with an empty or fixed outer choice
can recognize disjointness for the entire family. -/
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

def zeroOnly (t : Node) :=
  ∀ i, member i (forest.ty.arg t) → i = 0

theorem openRoot (t : Node) (h : forest.ty.arg t = 0) (m) :
    test (policy m) Jty none t ↔ accepts family (forest.ty.result t) m := by
  rw [unfoldJ]
  constructor
  · intro u P a
    exact u _ _ ((policy m).all P a) (by rw [h];exact fitsEmpty _)
  exact fun a _ _ o _ => a _ ((policy m).legal o)

theorem hasItem {l : Bag A} (h : l ≠ 0) : ∃ x, member x l := by
  obtain ⟨s,rfl⟩ := listRep l
  cases s with
  | nil => exact False.elim (h rfl)
  | cons a l => exact ⟨a,_,rfl,List.mem_cons_self⟩

theorem fixedRoot (t : Node) (z : zeroOnly t) (h : forest.ty.arg t ≠ 0) (m) :
    test (policy m) Jty none t ↔ consumes family m (forest.ty.result t) base := by
  rw [unfoldJ]
  constructor
  · intro u
    exact u _ _ (choose (i := 0) (markedOK _) rfl) ((fitsMembers _ _).mpr z)
  intro u L P a e
  obtain ⟨x,v⟩ := hasItem h
  have j := coversLabel x a ((fitsMembers _ _).mp e _ v)
  rw [z _ v] at j
  change P = base at j
  subst P
  exact u

theorem impossible (t : Node) (z : zeroOnly t)
    (e : ∀ m, test (policy m) Jty none t ↔ separate m) : False := by
  by_cases h : forest.ty.arg t = 0
  · have k (m) := (openRoot t h m).symm.trans (e m)
    apply noRecord (records nodes) (record family (forest.ty.result t))
    intro m n a _ b
    exact (k _).mp (moveOpen family (joinAll m n) b ((k _).mpr a))
  have k (m) := (fixedRoot t z h m).symm.trans (e m)
  apply noRecord (records nodes) (fixedRecord family base)
  intro m n a _ b
  exact (k _).mp (moveFixed family (joinAll m n) _ b ((k _).mpr a))

end F17.ChoiceUnions
