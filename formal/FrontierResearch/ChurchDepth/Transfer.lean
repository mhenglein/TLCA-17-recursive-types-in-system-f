import FrontierResearch.PackageDepth.Result

/-! A typed round trip on a single input suffices to preserve each of the C151 tests. -/
namespace F17.ChurchDepth
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports oneSupply zeroSupply addSupply listRep)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open TraceRelabeling (require ask skip nextNode endAt forest Node Hom)
open FiniteSpecialisation.Relative (T a)
open FamilyTraces (makes)
open Tm
open ExactResources (push shift unroll liftV fresh freshCost)
open scoped ChargedTests
open PackageDepth.Body (D)
variable {R : Type} [Cost R] {W : Web}

variable {s t : Ty} {e d : Tm} {p q : Node}

structure Maps (s t : Ty) (e d : Tm) : Prop where
  code : Has 0 [] e (.arr s t)
  decode : Has 0 [] d (.arr t s)

def Link (e d : Tm) (p q : Node) :=
  table forest e q (single p) ∧ table forest d p (single q)

theorem Link.traced (h : Link e d p q) : trace forest e d p q := by
  refine ⟨h.1,0,?_,rfl⟩
  rw [addZero]
  exact h.2

theorem passes {U V : Pred Node}
    (a : ∀ q k, table forest e q k → fits U k → V q)
    (b : ∀ p k, table forest d p k → fits V k → U p)
    (u : trace forest e d p q) : U p ↔ V q := by
  constructor
  · exact fun h => a _ _ u.1 ((fitsOne _ _).mpr h)
  intro h
  obtain ⟨k,v,z⟩ := u.2
  apply b _ _ v
  have y := ExactResources.suppliesZero (fun _ g => a _ _ g (fitsEmpty _)) z
  exact (addSupply _ _ _ _).mpr ⟨0,0,(fitsOne _ _).mpr h,y,rfl⟩

open ChargedTests in
theorem Maps.price (l : Maps s t e d) (u : trace forest e d p q)
    (m : Menu forest R) (r : R) : test m s p r ↔ test m t q r := by
  constructor
  · exact fun v => transfers l.code u.1 m ((oneSupply _ _ _).mpr v)
  intro v
  obtain ⟨k,b,z⟩ := u.2
  exact transfers l.decode b m ((addSupply _ _ _ _).mpr
    ⟨r,0,(oneSupply _ _ _).mpr v,other l.code z m,addZero _⟩)

theorem Maps.rigid (l : Maps s t e d) (u : trace forest e d p q)
    (h : ChargedTests.rigid forest s p) : ChargedTests.rigid forest t q :=
  fun r => (l.price u _ r).symm.trans (h r)

open PackageDepth (Frame sees Leap readF)
open EarlierChoice (box)
open NestedChoices (F sample)

theorem Maps.start (l : Maps (F t) s e d) (o : t.ok 0) (u : trace forest e d sample q) :
    BranchOffers.Signal s q := by
  refine ⟨l.rigid u (ChargedTests.basic (PackageDepth.clean t) (NestedChoices.okF o)),?_⟩
  intro b
  apply Iff.trans _ (PackageDepth.sampleAt b t)
  exact (passes (fun _ _ => ChoiceUnions.transfer forest l.code (BranchOffers.star b) none)
    (fun _ _ => ChoiceUnions.transfer forest l.decode (BranchOffers.star b) none) u).symm

theorem Maps.raise {A : Frame} (l : Maps (F t) s e d)
    (u : trace forest e d (EmptyPath.N p) q) (h : Leap A t p) :
    EmptyPath.emptyPath q ∧ Leap A s q := by
  have a (m) : sees A m s q ↔ sees A m t p :=
    (passes (fun _ _ => PackageDepth.transfer l.code A m)
      (fun _ _ => PackageDepth.transfer l.decode A m) u).symm.trans (readF A m t p)
  exact ⟨EmptyPath.raw u,l.rigid u (EmptyPath.retains h.1),
    (a 4).mpr h.2.1,(a 5).mpr h.2.2.1,fun g => h.2.2.2 ((a 0).mp g)⟩

end F17.ChurchDepth
