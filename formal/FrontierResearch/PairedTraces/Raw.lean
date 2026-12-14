import FrontierResearch.PairedTraces.Pairs

/-! Apply the same raw syntax on both sides. At an abstraction
the whole demand bag can be supplied in the new environment. -/
namespace F17.PairedTraces
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost

variable {A B J K R S : Type} [Cost R] [Cost S]
open TraceRelabeling (imp Node leaf forest Link nextNode endAt ask start skip input output)
variable {w v : Web}
open MarkedObservations (member fitsMembers wants)
open ExactResources (fits fitsOne fitsEmpty fitsAt provides provided present offer presented offerSupport
  supports presentSupports supplyOf)


variable (b : Reading w v)

theorem rawRelated (t : Tm) {ξ ρ η σ} (k : ∀ i, together b.label (ξ i) (η i))
    (h : ∀ i, together b.term (ρ i) (σ i)) :
    together b.term (val w t (R := R) ξ ρ) (val v t (R := S) η σ) := by
  induction t generalizing ξ ρ η σ with
  | var i => exact h i
  | app _ _ f g =>
    rintro p _ ⟨l,i,j,r,s,rfl⟩ q _ ⟨l',i',j',r',s',rfl⟩
    exact (b.arrow _ _ _ _).mp (f k h _ _ r _ _ r') (paid (g k h) s s')
  | inst _ a f =>
    rintro p _ ⟨l,i,j,r,s,rfl⟩ q _ ⟨l',i',j',r',s',rfl⟩
    have u : together b.label (tag a ξ) (tag a η) := by
      cases a with
      | var i => exact k i
      | _ => exact fun _ _ z => False.elim z
    exact (b.poly _ _ _ _).mp (f k h _ _ r _ _ r') (paid u s s')
  | lam a t f =>
    intro p i r q j s
    rw [← w.tm.eta p,← v.tm.eta q,b.arrow]
    intro m
    have u := f (ρ := front (showBag R (w.tm.arg p)) ρ)
      (σ := front (showBag S (v.tm.arg q)) σ) k (by
        rintro (_|i)
        · exact seen m
        exact h i)
    rw [← ExactResources.lam w ξ ρ a t _,← ExactResources.lam v η σ a t _] at u
    exact u _ _ ⟨w.tm.arg p,i,0,by rwa [w.tm.eta],vivid _ _,rfl⟩
      _ _ ⟨v.tm.arg q,j,0,by rwa [v.tm.eta],vivid _ _,rfl⟩
  | gen t f =>
    intro p i r q j s
    rw [← w.ty.eta p,← v.ty.eta q,b.poly]
    intro m
    have u := f (ξ := front (showBag R (w.ty.arg p)) ξ)
      (η := front (showBag S (v.ty.arg q)) η) (by
        rintro (_|i)
        · exact seen m
        exact k i) h
    rw [← ExactResources.gen w ξ ρ t _,← ExactResources.gen v η σ t _] at u
    exact u _ _ ⟨w.ty.arg p,i,0,by rwa [w.ty.eta],vivid _ _,rfl⟩
      _ _ ⟨v.ty.arg q,j,0,by rwa [v.ty.eta],vivid _ _,rfl⟩

theorem entry {t p q l k} (x : table w t p l) (y : table v t q k) :
    cross b.term l k → b.term p q :=
  (b.arrow _ _ _ _).mp (rawRelated b t (R := Bag w.D) (S := Bag v.D)
    (ξ := empty _ _) (η := empty _ _) (ρ := empty _ _) (σ := empty _ _)
    (fun _ _ _ j => False.elim j) (fun _ _ _ j => False.elim j) _ _ x _ _ y)


theorem listed {e q p l} (t : table w e q (single p)) (h : supply (table w e) l 0)
    {a} (s : member a (single q + l)) :
    (a = q ∧ table w e a (single p)) ∨ table w e a 0 := by
  have c : fits (fun z => z = q ∨ table w e z 0) (single q + l) := by
    rw [ExactResources.fits,addSupply]
    refine ⟨0,0,?_,?_,rfl⟩
    · exact (fitsOne _ _).mpr (Or.inl rfl)
    exact ExactResources.suppliesZero (fun _ u => Or.inr u) h
  rcases (fitsMembers _ _).mp c _ s with rfl|g
  · exact Or.inl ⟨rfl,t⟩
  exact Or.inr g

theorem compare {e d p q x y} (a : trace w e d p q) (c : trace v e d x y) :
    b.term p x ↔ b.term q y := by
  constructor
  · exact fun h => entry b a.1 c.1 ((onSingles _ _ _).mpr h)
  obtain ⟨r,l,f,s⟩ := a
  obtain ⟨t,k,g,u⟩ := c
  intro h
  apply entry b f g
  intro i j m n
  rcases listed r s j with ⟨rfl,o⟩|o <;> rcases listed t u n with ⟨rfl,z⟩|z
  · exact h
  · exact entry b o z (nilRight _ _)
  · exact entry b o z (nilLeft _ _)
  · exact entry b o z (nilLeft _ _)

end F17.PairedTraces
