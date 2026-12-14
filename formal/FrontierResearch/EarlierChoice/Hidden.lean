import FrontierResearch.EarlierChoice.Box
import FrontierResearch.EarlierChoice.Read

/-! The package can examine at the predecessor anything tested at S on the star. The chosen package token always passes on the star. -/
namespace F17.EarlierChoice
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
  reaches here below last chain ready later variance fromHere same included arr)
variable {p q : Pair} {R : Type} [Cost R]

variable {s : Ty} {z t : Node}

def StarSignal (s : Ty) (z : Node) :=
  ∀ p, ChoiceUnions.test (policy p) s none z ↔ separate p

structure Hidden (s : Ty) (t : Node) : Prop where
  late : ∀ p, ChoiceUnions.test (policy p) s none t
  now : ∀ p, sees p s t ↔ separate p

theorem boxAt (o : s.ok 0) (p : Pair) : see p (box s) emptyV = boxV p (see p s emptyV) := by
  unfold box block FiniteSpecialisation.Relative.b
  simp only [poly,arrow,atH,a,atom,head,tail,closed p o]
  rfl

theorem hide (o : s.ok 0) (v : StarSignal s z) : Hidden (box s) (item z) := by
  constructor
  · intro p
    rw [← isOld,boxAt o]
    exact outside _ _ _
  intro p
  change (see p (box s) emptyV).now (item z) ↔ _
  rw [boxAt o,observe p (atStar baseOK p s),isOld]
  exact v p

theorem raise {s t} (v : Hidden s t) : Hidden (T s) (read t) := by
  constructor
  · intro p
    rw [← isOld,atH]
    exact oldRead _ _ _ (atStar baseOK p s).1 (v.late p)
  intro p
  change (see p (T s) emptyV).now (read t) ↔ _
  rw [atH,child p _ _ (atStar baseOK p s)]
  exact v.now p

theorem incompatible (h : Simple s) (v : Hidden s t) : False := by
  apply noSmall
  intro p a
  exact (h t v.late p ((v.now p).mpr a)).map (fun _ b => (v.now _).mp b)

theorem traceTest {b e d q} (he : Has 0 [] e (.arr s b))
    (hd : Has 0 [] d (.arr b s)) (u : trace forest e d t q) (p : Pair) :
    sees p s t ↔ sees p b q := by
  refine ⟨fun g => transfer he p u.1 ((fitsOne _ _).mpr g),?_⟩
  intro h
  obtain ⟨k,b,z⟩ := u.2
  have y := ExactResources.suppliesZero (fun _ g => transfer he p g (fitsEmpty _)) z
  exact transfer hd p b ((addSupply _ _ _ _).mpr ⟨0,0,(fitsOne _ _).mpr h,y,rfl⟩)

theorem through {b e d q} (v : Hidden s t) (he : Has 0 [] e (.arr s b))
    (hd : Has 0 [] d (.arr b s)) (u : trace forest e d t q) : Hidden b q :=
  ⟨fun p => ChoiceUnions.transfer forest he _ _ u.1 ((fitsOne _ _).mpr (v.late p)),
    fun p => (traceTest he hd u p).symm.trans (v.now p)⟩

end F17.EarlierChoice
