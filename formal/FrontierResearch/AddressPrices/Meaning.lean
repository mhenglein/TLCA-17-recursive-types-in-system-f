import FrontierResearch.AddressPrices.Probe

/-! Both slots are read, even below the variables of the type.
The interpretation checks raw terms independently of typing. -/
namespace F17.AddressPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost

variable {A B J K R S : Type} [Cost R] [Cost S]
open TraceRelabeling (imp Node leaf forest Link nextNode endAt ask start skip input output)
variable {w : Web}

open ChargedTests (within widen)

structure Reading (w : Web) (R : Type) [Cost R] where
  tag : Value w.L R
  obs : Value w.D R
  termEq : ∀ l p, obs (w.tm.code l p) = imp (supply obs l) (obs p)
  typeEq : ∀ l p, obs (w.ty.code l p) = imp (supply tag l) (obs p)

variable (a : Reading w R)

theorem accepted (t : Tm) {ξ ρ} (k : ∀ i, within (ξ i) a.tag) (h : ∀ i, within (ρ i) a.obs) :
    within (val w t ξ ρ) a.obs := by
  induction t generalizing ξ ρ with
  | var i => exact h i
  | app _ _ f g =>
    rintro p _ ⟨l,i,j,v,u,rfl⟩
    have y := f k h _ _ v
    rw [a.termEq] at y
    exact y _ (widen (g k h) u)
  | inst _ t f =>
    rintro p _ ⟨l,i,j,v,u,rfl⟩
    have y := f k h _ _ v
    rw [a.typeEq] at y
    have o : within (tag t ξ) a.tag := by
      cases t with
      | var i => exact k i
      | _ => exact fun _ _ x => False.elim x
    exact y _ (widen o u)
  | lam t b f =>
    intro p r g
    have v := f (ρ := front a.obs ρ) k (by rintro (_|i);exact fun _ _ => id; exact h i)
    rw [← ExactResources.lam w ξ ρ t b a.obs] at v
    rw [← w.tm.eta p]
    rw [a.termEq]
    intro i u
    exact v _ _ ⟨w.tm.arg p,r,i,by rwa [w.tm.eta],u,rfl⟩
  | gen t f =>
    intro p r g
    have v := f (ξ := front a.tag ξ) (by rintro (_|i);exact fun _ _ => id;exact k i) h
    rw [← ExactResources.gen w ξ ρ t a.tag] at v
    rw [← w.ty.eta p]
    rw [a.typeEq]
    intro i u
    exact v _ _ ⟨w.ty.arg p,r,i,by rwa [w.ty.eta],u,rfl⟩


theorem entry {t q l} (u : table w t q l) {r} (v : supply a.obs l r) :
    a.obs q r := by
  have k := accepted a t (ξ := empty _ _) (ρ := empty _ _) (fun _ _ _ h => False.elim h)
    (fun _ _ _ h => False.elim h) _ _ (ChargedTests.atZero u)
  rw [a.termEq] at k
  simpa using k _ v

theorem bothWays {e d p q} (h : trace w e d p q) : a.obs p = a.obs q := by
  obtain ⟨k,l,g,u⟩ := h
  funext r
  apply propext
  constructor
  · exact fun z => entry a k ((oneSupply _ _ _).mpr z)
  intro z
  have v : supply a.obs l 0 := by
    apply widen (x := ExactResources.offer R (fun q => a.obs q 0))
    · rintro q _ ⟨t,rfl⟩;exact t
    apply ExactResources.provided
    exact ExactResources.suppliesZero (fun _ b => entry a b ((zeroSupply _ _).mpr rfl)) u
  exact entry a g ((addSupply _ _ _ _).mpr ⟨r,0,(oneSupply _ _ _).mpr z,v,addZero _⟩)

end F17.AddressPrices
