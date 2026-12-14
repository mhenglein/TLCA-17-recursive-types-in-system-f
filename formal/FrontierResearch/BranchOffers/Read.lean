import FrontierResearch.BranchOffers.Rigid

/-! A fresh answer may require the original observation now and accept every token at all later worlds. -/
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

open LimitedOffers (sourceH transparentH)
variable {m : Nat} {U V : View} {z q : Node}

theorem appNow (h : (implies U V).now (use z q)) (u : U.now z) : V.now q := by
  rw [use,ask] at h
  have v := h.2
  rwa [Slot.left,Slot.right,fitsOne,iff_true_intro u,true_implies] at v

theorem skipNow (h : (implies U V).now (omitArg z)) : V.now z := by
  rw [omitArg,skip] at h
  have v := h.2
  rw [Slot.left,Slot.right] at v
  exact v (fitsEmpty _)

theorem instNow {f : View → View} (h : (allV m f).now (require forest 0 z)) (v : Live U) :
    (f U).now z := by
  have k := h.2
  rw [require,Slot.left,Slot.right] at k
  exact k _ _ (.inl ⟨rfl,v⟩) (fitsEmpty _)

theorem atThree {f : View → View} (h : (allV m f).now (need 3 z)) : (f basic).now z := by
  rw [need,require] at h
  have k := h.2
  rw [Slot.left,Slot.right] at k
  exact k _ _ (basicAt m) (atLabel _)

def answer (P : Prop) : View := ⟨fun _ => P,fun _ => constant True⟩
theorem liveAnswer (P) : Live (answer P) :=
  ⟨fun _ => fun _ _ _ => trivial,fun _ _ _ => trivial⟩
theorem enabled (p) : EmptyPath.enabled (star p) :=
  ⟨_,_,remains p (basicAt 0),rfl⟩

theorem readH (m t z) : sees m (T t) (sourceH z) ↔ sees m t z := by
  change (see m (T t) emptyV).now _ ↔ (value m t).now z
  rw [atH]
  let U := value m t
  let k := need 3 (use (omitArg z) (omitArg (omitArg y)))
  change (layer m U).now (require forest 0 (use k y)) ↔ U.now z
  constructor
  · intro h
    apply appNow (instNow (f := fun A => implies (handle m U A) A) h (liveAnswer (U.now z)))
    refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial,?_⟩
    intro L X v b
    unfold k
    rw [need,require,Slot.right,use,ask]
    refine ⟨fun _ _ _ _ _ _ _ _ _ _ => trivial,fun g => ?_⟩
    rw [Slot.left,fitsOne] at g
    exact ⟨fun _ _ _ _ _ _ _ => trivial,fun _ =>
      ⟨fun _ _ _ _ => trivial,fun _ => (show U.now z from skipNow g)⟩⟩
  intro h
  have a := atStar baseOK m t
  have hi (p) : test (star p) (T t) none (sourceH z) :=
    (transparentH _ (enabled p) _ _ _).mpr (a.2 p z h)
  have l (p) : (layer m U).high p none (require forest 0 (use k y)) := by
    specialize hi p
    change (value m (T t)).high p none (sourceH z) at hi
    unfold value at hi
    rw [atH] at hi
    exact hi
  refine ⟨l,?_⟩
  intro L A v b
  refine ⟨fun p => l p _ _ (remains p v) b,?_⟩
  rw [require,Slot.right,use,ask,Slot.left,Slot.right,fitsOne]
  intro g
  have r := atThree (f := fun X => implies (implies X U)
    (implies (implies X A) (implies (payload m X) A))) g
  apply skipNow (skipNow (appNow r ?_))
  rw [omitArg,skip]
  refine ⟨fun p j e _ => ?_,?_⟩
  · rw [Slot.right]
    exact a.1 p e _ (a.2 p _ h)
  rw [Slot.right]
  exact fun _ => h

end F17.BranchOffers
