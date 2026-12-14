import FrontierResearch.ChurchDepth.Collision
import FrontierResearch.ChurchDepth.Inspect
import FrontierResearch.ChurchDepth.Separate

/-! No choice of the final address can prevent the same redistribution at a fork. -/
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
open FamilyPrices.Fold (Event Many child pack count fires inverse returns free retH retB retD retC)
open PackageDepth.Body (D)
variable {R : Type} [Cost R] {W : Web}

open NestedChoices (sample)
open TraceRelabeling (flatOne flatAdd)

def Shape (W : Web) (e : Tm) := ∀ p q, table W e q (single p) →
  ∃ z k out, event W (project W) p z k ∧ q = resultOf W z out k

theorem onlyForm {e : Tm} (u : Shape W e) {p z k q} (v : event W (project W) p z k)
    (h : table W e q (single p)) : ∃ out, q = resultOf W z out k := by
  obtain ⟨_,_,out,w,rfl⟩ := u _ _ h
  obtain ⟨rfl,rfl⟩ := uniqueAt (deterministic W) v w
  exact ⟨out,rfl⟩

theorem firstAt (u : Shape forest enc) {q} (h : table forest enc q (single sample)) :
    ∃ b : Entry, q = b.out ∧ b.requests ≠ 0 := by
  obtain ⟨out,rfl⟩ := onlyForm u (seed _) h
  exact ⟨store out sample 0,rfl,fun e => ExactResources.singleNe _ (ExactResources.sumZero e).1⟩

theorem nextAt (u : Shape forest enc) {q} (t : Nat) (b : Entry)
    (h : table forest enc q (single (source t b.out))) :
    ∃ out, q = pack forest out (source t b.body) (b.requests + b.requests) := by
  have m : project forest b.out b.body (single b.out) := by
    simp only [project,Entry.out,endAt,Slot.right,and_self]
  obtain ⟨out,rfl⟩ := onlyForm u (stepAt t m) h
  refine ⟨out,?_⟩
  simp only [resultOf,labels,demands,flatAdd,flatOne,Entry.out,endAt,Slot.right,Slot.left,
    addZero,pack]

theorem overlap (u : Shape forest enc) (t : Nat) (b : Entry) {q}
    (h : table forest enc q (single (source t b.out))) :
    table forest enc q (single (shifted t b)) := by
  obtain ⟨out,rfl⟩ := nextAt u t b h
  exact otherAt t b out

theorem lost (u : Shape forest enc) : loses forest enc :=
  ⟨_,_,changed (level 0) (line 0) (occupied 0),fun _ h => overlap u _ _ h⟩

theorem anyLine (u : Shape forest enc) {d : Tm} {Q : Nat → Node}
    (v : Chain (trace forest enc d) Q) (n) : ∃ b : Entry, Q n = b.out ∧ b.requests ≠ 0 := by
  induction n with
  | zero => exact firstAt u v.1.1
  | succ n ih =>
    obtain ⟨b,x,_⟩ := ih
    have h := (v.2 n).1
    rw [x] at h
    obtain ⟨out,m⟩ := nextAt u (level n) b h
    exact ⟨store out (source (level n) b.body) (b.requests + b.requests),m,
      fun e => ExactResources.singleNe _ (ExactResources.sumZero e).1⟩

theorem noChoice (u : Shape forest enc) {d : Tm} {Q : Nat → Node}
    (v : Chain (trace forest enc d) Q) (n) :
    ¬ Strict enc d (source (level n) (Q n)) (Q (n+1)) := by
  intro h
  obtain ⟨b,x,y⟩ := anyLine u v n
  rw [x] at h
  exact changed (level n) b y
    (ExactResources.singleEq (h.2 _ (overlap u (level n) b h.1.1))).symm

end F17.ChurchDepth
