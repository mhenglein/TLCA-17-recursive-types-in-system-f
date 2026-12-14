import FrontierResearch.ChildRequests.Menu

/-! The test at H reads precisely one child. With the two labels tested separately the child fails at N, even though the observed projections pass at M. -/
namespace F17.ChildRequests
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost oneSupply zeroSupply addSupply listRep
  liftV shift fresh push absV unroll freshCost)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf)
variable {R A B : Type} [Cost R] {W : Web}

open Tm
open FiniteSpecialisation.Relative (a b T)
open FiniteSpecialisation.Check (norm sound)
open LimitChoices.Iteration (M alg)
open ArbitraryCarrier (iterator iterLaw)
open FamilyPrices.Fold (liftH fires action)
namespace Pack

open ExactResources (Policy init interp Assignment fits fitsOne fitsEmpty offer provided
  provides supports suppliesZero step)
variable {i j : W.L} {z : W.D} {L : Pred W.L} {G : Pred W.D}

theorem checkChild (m : Policy W) (u : Ty) (σ : Assignment W) (t z : W.D) :
    interp m (T u) σ (input W z (single (skip W t))) ↔ interp m u σ t := by
  simp only [T,interp,input,require,ask,Slot.left,Slot.right,fitsOne,fitsEmpty,true_implies,
    RAlg,row,skip,a,head]
  constructor
  · intro e
    apply Classical.byContradiction
    intro h
    apply e _ (nothing W.D) (m.all _)
    intro L S _ b
    rw [ExactResources.weak,ExactResources.weak] at b
    exact False.elim (h b)
  intro v L P _ y
  apply y _ (nothing W.D) (m.all _)
  rw [ExactResources.weak,ExactResources.weak]
  exact v

theorem innerFails (d : i ≠ j) (z : W.D) (σ : Assignment W) :
    ¬interp (menu W i j) M σ (inner W j z) := by
  simp only [M,interp,inner,require,skip,Slot.left,Slot.right,fitsOne,fitsEmpty,true_implies,a,head]
  intro v
  exact v (fun k => k = j) (nothing _) (fun e => False.elim (d e)) rfl

theorem outside (d : i ≠ j) (z : W.D) (σ : Assignment W) :
    ¬interp (menu W i j) N σ (outer W i j z) := by
  simp only [N,block,interp,outer,require,request,ask,skip,Slot.left,Slot.right,
    fitsOne,fitsEmpty,true_implies,a,b,head,tail]
  intro v
  apply v (fun k => k = i) (nothing _) (fun _ => Ne.symm d) rfl
  intro _ _ _ h
  exact False.elim (innerFails d z _ h)

theorem recordPass (m : Policy W) (σ : Assignment W) (p y : W.D) (k : Bag W.D)
    (X : Pred W.D) (maps : ∀ τ, fits (fun q => fits X (W.tm.arg q) →
      interp m M τ (W.tm.result q)) k)
    (child : ∀ τ, interp m (T a) (front X τ) p) :
    interp m N σ (record W k (single p) y) := by
  rw [N,interp]
  intro L P _ _
  rw [interp]
  simp only [record,require,ask,Slot.left,Slot.right,fitsOne]
  intro v
  rw [block,interp] at v
  have w := v _ X (m.all _) (by rw [Slot.left]; exact fitsEmpty _)
  simp only [Slot.right,Slot.left,interp,fitsOne] at w
  exact w (maps _) (child _)

theorem admitted (i j : W.L) (z : W.D) (σ : Assignment W) {q}
    (v : table W enc q (single (test W i j z))) :
    interp (menu W i j) N σ q := by
  obtain ⟨k,y,rfl,h⟩ := (entry _ _ _).mp v
  apply recordPass _ _ _ _ _ (select W i j z)
  · exact fun τ => provides (hidden i j z τ) h
  intro τ
  rw [test,checkChild]
  exact Eq.refl _

theorem noTrace (e : i ≠ j) (z q : W.D) {d} (h : Has 0 [] d (.arr N (T N))) :
    ¬trace W enc d (test W i j z) q := by
  rintro ⟨v,k,b,w⟩
  have g : fits (interp (menu W i j) N (init W)) k :=
    suppliesZero (fun _ u => ExactResources.transfer W typed.2.2.2.1 _ u (fitsEmpty _)) w
  have r := ExactResources.transfer W h (menu W i j) b ((addSupply _ _ _ _).mpr
    ⟨0,0,(fitsOne _ _).mpr (admitted _ _ _ _ v),g,rfl⟩)
  rw [test,checkChild] at r
  exact outside e z _ r

theorem noDecoder {d} : ¬Embeds 0 (T N) N enc d := by
  intro u
  obtain ⟨q,v⟩ := ExactResources.existsTrace forest u (test forest 0 1 (leaf 0))
  exact noTrace (W := forest) (i := 0) (j := 1) (by decide) _ _ u.decode v

end Pack

end F17.ChildRequests
