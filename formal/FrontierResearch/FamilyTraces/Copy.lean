import FrontierResearch.FamilyTraces.Mark

/-! One fixed program traverses four domains, using h at every occurrence it finds. The outer call also stores the whole input. -/
namespace F17.FamilyTraces
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports)
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
variable {ι : Type} {A B R : ι → Type} [∀ i, Cost (R i)] {w : ι → Web}

open ExactResources (push shift unroll liftV fresh freshCost zeroSupply oneSupply addSupply
  listRep consB gather)
open ExactResources.Cost
open TraceRelabeling (ask skip require nextNode endAt flat flatOne flatAdd flatNil Jty)
open Tm
namespace Raw
variable {W : Web} {S : Type} [Cost S] {F H : Value W.D S} {D : W.D → Bag W.D}

def view (h : Tm) := app all (app dom (app all (app dom (app cod
  (app all (app dom (app dom h)))))))

def aux (W : Web) := body W (left W (body W (left W (right W
  (body W (left W (left W (initial W))))))))

def requests (W : Web) (p) := initial W p + aux W p
def store (W : Web) (p) := endAt W (requests W p) p
def enc := lam I (gen (lam I (app (var 0) (app (view (var 0)) (var 1)))))
def dec := lam I (app (inst (var 0) I) (same I))

theorem viewDecor (W : Web) (ξ : Env W.L S) (ρ : Env W.D S) :
    decor W (ρ 0) (val W (view (var 0)) ξ ρ) (aux W) := by
  exact underAll (underDom (underAll (underDom (underCod
    (underAll (underDom (underDom (start W (ρ 0)) ξ ρ) ξ ρ) ξ ρ) ξ ρ) ξ ρ) ξ ρ) ξ ρ) ξ ρ

theorem encTable (W : Web) (p) : table W enc (store W p) (single p) := by
  rw [table,raw,enc,val,unroll,store,endAt,val,unroll,val,unroll,val,val,val,val]
  let rest := aux W p
  let top := single (ask W p p)
  refine makes (p := p) (i := (0,top)) (j := (((0,single p),0),rest)) rfl ?_
    (Prod.ext (zeroAdd _) rfl)
  refine makes (p := p) (i := (0,rest)) (j := (((0,single p),0),0))
    ?_ ?_ (Prod.ext (zeroAdd _) (addZero _))
  · apply viewDecor
    exact (freshCost _ _).mpr rfl
  exact ⟨⟨rfl,rfl⟩,rfl⟩

theorem pulls {D : W.D → Bag W.D} (x : Value W.D S)
    (h : ∀ p, supply x (D p) 0) (p) : supply x (left W D p) 0 := by
  unfold left
  obtain ⟨l,r⟩ := listRep (W.tm.arg p)
  rw [← r]
  clear r
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [← consB,flatAdd,flatOne,addSupply]
    exact ⟨0,0,h q,ih,addZero _⟩

theorem collected (x : Value W.D S) (h : ∀ p, x (ask W p p) 0) (p) :
    supply x (requests W p) 0 := by
  have a (q) : supply x (initial W q) 0 := (oneSupply _ _ _).mpr (h q)
  have b q := pulls x (D := left W (initial W)) (pulls x a) q
  rw [requests,addSupply]
  refine ⟨0,0,a p,?_,addZero _⟩
  unfold aux body right
  apply pulls
  intro q
  apply pulls
  exact fun _ => b _

theorem decTable (W : Web) (p) : table W dec p (single (store W p)) := by
  rw [table,raw,dec,val,unroll,val,val,val]
  refine ⟨requests W p,(0,single (store W p)),0,?_,?_,addZero _⟩
  · exact ⟨0,_,0,rfl,rfl,addZero _⟩
  exact collected _ (fun q => sendsSame W I q _ _ _) p

theorem witnesses (W : Web) (p) : trace W enc dec p (store W p) := by
  refine ⟨encTable _ _,0,?_,rfl⟩
  rw [addZero]
  exact decTable _ _

open FiniteSpecialisation.Check (norm)
theorem idDom : Conv (app dom (same I)) (same I) :=
  (norm 8 _).property.trans (.lam I (.eta I (var 0)))

theorem idCod : Conv (app cod (same I)) (same I) :=
  (norm 8 _).property.trans (.lam I (.eta I (var 0)))

theorem idAll : Conv (app all (same I)) (same I) :=
  (norm 8 _).property.trans (.lam I (.etaTy (var 0)))

theorem idView : Conv (view (same I)) (same I) := by
  have applyId {m f} (v : Conv (app m (same I)) (same I)) (k : Conv f (same I)) :
      Conv (app m f) (same I) := (Conv.app .refl k).trans v
  exact applyId idAll (applyId idDom (applyId idAll (applyId idDom (applyId idCod
    (applyId idAll (applyId idDom idDom))))))

theorem termClosed : enc.bound 0 ∧ dec.bound 0 := by
  simp [enc,dec,same,view,all,cod,dom,bound]

theorem rawLeft (x) : Conv (app dec (app enc x)) x := by
  have openEq : LeftInv dec enc := by
    apply Conv.trans (Conv.beta _ _ _)
    apply Conv.trans (Conv.app (.inst I (.beta _ _ _)) .refl)
    apply Conv.trans (Conv.app (Conv.betaTy _ _) .refl)
    apply Conv.trans (Conv.beta _ _ _)
    change Conv (app (same I) (app (view (same I)) (var 0))) (var 0)
    apply Conv.trans (Conv.beta _ _ _)
    exact (Conv.app idView .refl).trans (.beta _ _ _)
  have h := Conv.replace openEq I x
  change Conv (app (put 0 x dec) (app (put 0 x enc) x)) x at h
  rw [untouched termClosed.2 x,untouched termClosed.1 x] at h
  exact h

end Raw

end F17.FamilyTraces
