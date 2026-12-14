import FrontierResearch.FamilyPrices.Trace

/-! Read the arbitrary cost relation at an empty continuation binder. A single choice of requests must work for the full argument grid. -/
namespace F17.FamilyPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports oneSupply zeroSupply addSupply listRep)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
open FamilyTraces (Terms Labels grid atEmpty atSingles)
variable {ι : Type} {V : Web} {w : ι → Web} {R : Type} [Cost R]

open MarkedObservations (C body)

def image (m : Menu V w R) (s : Ty) (σ : Nat → Rate V w R) (a : V.D) (b : Terms w) : Rate V w R :=
  fun x y r => ∃ h : V.D, member h (V.tm.arg (V.ty.result a)) ∧
    ∃ j : Terms w, (∀ i, member (j i) ((w i).tm.arg ((w i).ty.result (b i)))) ∧
      V.tm.result h = x ∧ (fun i => (w i).tm.result (j i)) = y ∧
      supply (across (test m s σ) (fun i => (w i).tm.arg (j i))) (V.tm.arg h) r

def select (m : Menu V w R) (s : Ty) (σ) (a : V.D) (b : Terms w) (r : R) :=
  image m s σ a b (V.tm.result (V.ty.result a))
    (fun i => (w i).tm.result ((w i).ty.result (b i))) r

theorem needed (m : Menu V w R) (s : Ty) (σ) (a : V.D) (b : Terms w) (r : R)
    (v : V.ty.arg a = 0) (u : ∀ i, (w i).ty.arg (b i) = 0)
    (y : test m (C s) σ a b r) : select m s σ a b r := by
  let P := image m s σ a b
  have h := y _ _ P (m.all _) (fun i => by rw [u]; exact fitsEmpty _) 0
    (by rw [v]; exact (zeroSupply _ _).mpr rfl)
  rw [addZero,body,test] at h
  have z := h 0
  rw [addZero] at z
  apply z
  apply ChargedTests.widen
    (x := offer R (fun h => member h (V.tm.arg (V.ty.result a))))
  · rintro h _ ⟨mem,rfl⟩ j n e k
    rw [zeroAdd]
    simp only [front,weak] at k
    exact ⟨h,mem,j,n,rfl,rfl,k⟩
  exact vivid _ _

theorem enough (m : Menu V w R) (s : Ty) (σ) (a : V.D) (b : Terms w) (r : R)
    (v : V.ty.arg a = 0) {f} (g : V.tm.arg (V.ty.result a) = single f)
    (y : select m s σ a b r) : test m (C s) σ a b r := by
  obtain ⟨h,h1,j,j1,j2,j3,k⟩ := y
  rw [g,atOne] at h1
  subst h
  intro L K P _ _ c t d e
  rw [v,zeroSupply] at t
  subst c
  rw [g,oneSupply] at e
  have p := e j j1 r
  simp only [test,front,weak,head] at p
  rw [j2,j3,comm d] at p
  rw [addZero]
  exact p k

theorem exact (m : Menu V w R) (s : Ty) (σ) (a : V.D) (b : Terms w) (r : R)
    (v : V.ty.arg a = 0) (u : ∀ i, (w i).ty.arg (b i) = 0)
    {f} (g : V.tm.arg (V.ty.result a) = single f) :
    test m (C s) σ a b r ↔ select m s σ a b r :=
  ⟨needed m s σ a b r v u,enough m s σ a b r v g⟩

end F17.FamilyPrices
