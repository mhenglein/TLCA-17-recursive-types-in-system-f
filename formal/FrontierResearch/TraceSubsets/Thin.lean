import FrontierResearch.SuccessorStep.Results

/-! Thin the actual encoding to an arbitrary section plus
the constant outputs. The same decoder is an inverse on all sets. -/
namespace F17.TraceSubsets
open SuccessorStep
open ExactResources (Web Bag single bag fits fitsOne fitsAt fitsEmpty nothing listRep
  Trivial Value offer val ap Slot supply Pred)
open TraceRelabeling (forest Node leaf ask skip require)
open MarkedObservations (member fitsMembers)
open SwappedModels (front add next)
open FiniteSpecialisation.Relative (T a)
open Tm

variable {A B : Type} {s t : Ty}
open ExactResources (trace table empty natural erase sendEmpty zeroCost suppliesZero addSupply)

abbrev Select (e d : Tm) (f : Node → Node) := ∀ p, trace forest e d p (f p)
variable {e d : Tm} {f : Node → Node}

theorem emptyLift : liftEnv (void A) = empty A Trivial := by
  funext i z r;simp [liftEnv,void,empty,offer,nothing,ExactResources.noneV]

theorem asSet (e : Tm) (z : Node) :
    closed e z ↔ ExactResources.raw forest e z 0 := by
  unfold closed SuccessorStep.read
  rw [emptyLift,emptyLift]
  have a := natural forest e (ExactResources.erase (Bag Node) Trivial) (empty _ _) (empty _ _)
  rw [sendEmpty,sendEmpty] at a
  rw [← a]
  constructor
  · rintro ⟨r,h,_⟩
    rwa [← zeroCost forest h]
  exact fun h => ⟨0,h,rfl⟩

theorem called (e x z) :
    call (closed e) x z ↔ ∃ k, table forest e z k ∧ fits x k := by
  simp only [call,run,asSet,table]

def consts (e : Tm) : SetD := fun z => table forest e z 0
def thin (e : Tm) (f : Node → Node) (x : SetD) : SetD :=
  fun z => consts e z ∨ ∃ p, x p ∧ z = f p

theorem inside (a : Select e d f) (x) :
    sub (thin e f x) (call (closed e) x) := by
  rintro z (h|⟨p,h,rfl⟩)
  · exact (called _ _ _).mpr ⟨0,h,fitsEmpty _⟩
  exact (called _ _ _).mpr ⟨single p,(a p).1,(fitsOne _ _).mpr h⟩

theorem monotone {x y : SetD} (c : sub x y) (g) : sub (call g x) (call g y) := by
  rintro z ⟨k,u,h⟩
  exact ⟨k,u,(fitsMembers _ _).mpr (fun z b => c _ ((fitsMembers _ _).mp h _ b))⟩

theorem recover (a : Select e d f) (x) : sub x (call (closed d) (thin e f x)) := by
  intro p h
  obtain ⟨k,r,l⟩ := (a p).2
  apply (called _ _ _).mpr
  refine ⟨_,r,?_⟩
  have u : fits (thin e f x) k := suppliesZero (fun _ v => .inl v) l
  exact (addSupply _ _ _ _).mpr ⟨0,0,(fitsOne _ _).mpr (.inr ⟨p,h,rfl⟩),u,rfl⟩

theorem restore (b : Embeds 0 s t e d) (a : Select e d f) (x) :
    call (closed d) (thin e f x) = x := by
  have k := monotone (inside a x) (closed d)
  rw [inverse b] at k
  exact funext fun z => propext ⟨k z,recover a x z⟩

theorem preserved (b : Embeds 0 s t e d) (a : Select e d f) (m x) :
    (J m t).holds (thin e f x) ↔ (J m s).holds x := by
  constructor
  · intro h
    have c := program b.decode m _ h
    rwa [restore b a] at c
  exact fun h => (J _ _).smaller (inside a x) (program b.code m _ h)

end F17.TraceSubsets
