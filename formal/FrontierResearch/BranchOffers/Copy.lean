import FrontierResearch.BranchOffers.Read

/-! At F the supporting H input is available at the new predecessor too. Either split must copy every rigid input on one trace. -/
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

open EmptyPath (support silent emptyPath N)
open NestedChoices (F)
open scoped ChargedTests
open ChargedTests (rigid)
variable {m : Nat} {s t : Ty} {e r : Tm} {z : Node}

theorem supportNow (m U) : (layer m U).now support := by
  have hi (p) : (layer m U).high p none support :=
    EmptyPath.supported _ (enabled p) _ _
  refine ⟨hi,fun L Y v b => ⟨fun p => hi p _ _ (remains p v) b,?_⟩⟩
  rw [support,require,Slot.right,use,ask,Slot.left,Slot.right,fitsOne]
  intro g
  have k := atThree (f := fun X => implies (implies X U)
    (implies (implies X Y) (implies (payload m X) Y))) g
  exact skipNow (skipNow (skipNow k))

def fBody (m : Nat) (U : View) :=
  allV m (fun Y => implies (implies (layer m Y) (implies U Y)) Y)

theorem atF (m t σ) : see m (F t) σ = fBody m (see m t σ) := by
  simp only [F,poly,arrow,atH,a,atom,front,under]
  rfl

theorem pull (m U z) (h : (fBody m U).now (N z)) : U.now z := by
  have c := instNow (z := use (use support (use z y)) y) (m := m)
    (f := fun Y => implies (implies (layer m Y) (implies U Y)) Y)
    h (liveAnswer (U.now z))
  apply appNow (z := use support (use z y)) (q := y) c
  rw [use,ask]
  refine ⟨fun _ _ _ _ _ _ _ => trivial,fun _ => ?_⟩
  rw [Slot.right,use,ask]
  refine ⟨fun _ _ _ _ => trivial,?_⟩
  rw [Slot.left,fitsOne]
  exact fun w => w

theorem push (m U z) (l : ∀ p, (fBody m U).high p none (N z)) (h : U.now z) :
    (fBody m U).now (N z) := by
  refine ⟨l,fun L A v b => ⟨?_,?_⟩⟩
  · intro p
    change arr forest (arr forest ((layer m A).high p)
      (arr forest (U.high p) (A.high p))) (A.high p) none _
    rw [layerHigh]
    have w := l p _ _ (remains p v) b
    change arr forest (arr forest ((layer m (start (A.high p))).high p)
      (arr forest (U.high p) (A.high p))) (A.high p) none _ at w
    rw [layerHigh] at w
    exact w
  rw [N,require,Slot.right,use,ask,Slot.left,Slot.right,fitsOne]
  exact fun g => appNow (V := A) (U := U) (z := z) (q := y)
    (appNow (z := support) (q := use z y) g (supportNow m A)) h

theorem readF (m t z) : sees m (F t) (N z) ↔ sees m t z := by
  change (see m (F t) emptyV).now _ ↔ (value m t).now z
  rw [atF]
  let U := value m t
  change (fBody m U).now _ ↔ U.now z
  refine ⟨pull m U z,?_⟩
  intro h
  have l (p) : (fBody m U).high p none (N z) := by
    have w : (value m (F t)).high p none (N z) :=
      (EmptyPath.transparent _ (enabled p) _ _ _).mpr ((atStar baseOK m t).2 p _ h)
    unfold value at w
    rw [atF] at w
    exact w
  exact push m U z l h

def Copies (s : Ty) :=
  ∀ z, rigid forest s z → ∃ q, emptyPath q ∧ rigid forest s q ∧
    ∀ m, sees m s q ↔ sees m s z

theorem copy (a : Embeds 0 t s e r) (f : Node → Node)
    (v : ∀ z, EmptyPath.absent (f z))
    (p : ∀ z, rigid forest s z → rigid forest t (f z))
    (k : ∀ m z, sees m t (f z) ↔ sees m s z) : Copies s := by
  obtain ⟨g,_,b,h,_⟩ := EmptyPath.carry a
  intro z d
  exact ⟨_,h _ (v z),ChargedTests.forces a (b _) (p z d),
    fun m => (traceAt a (b _) m).symm.trans (k m z)⟩

theorem copyH (a : Embeds 0 (T s) s e r) : Copies s :=
  copy a LimitedOffers.sourceH LimitedOffers.absentH
    (fun _ h i => (LimitedOffers.priceH _ EmptyPath.zeroOK _ _ i).trans (h i))
    (fun m => readH m s)

theorem copyF (a : Embeds 0 (F s) s e r) : Copies s :=
  copy a N EmptyPath.always (fun _ => EmptyPath.retains) (fun m => readF m s)

end F17.BranchOffers
