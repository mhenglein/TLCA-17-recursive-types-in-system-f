import FrontierResearch.BinderPrices.Shift

/-! All fully guarded tokens have a threshold price of zero.
Its existence then follows the actual trace through a split. -/
namespace F17.BinderPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Bag bag single listRep Pred Value Env tag val table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB weight weightZero
  weightOne weightSum)
open ChargedTests (Rates moves residual reprice up down priced exactly Prices zeros within widen atZero)
open scoped ChargedTests

variable {w v : Web} {A B : Type}

open ChargedTests (freeRates guarded)
open MarkedObservations (member)

def rigid (w : Web) (t : Ty) (p) :=
  ∀ r, test (freeRates w) t p r ↔ 0 ≤ r

theorem allZero {l : Bag A} {v : Value A Int}
    (h : ∀ q, member q l → ∀ r, v q r ↔ 0 ≤ r) :
    supply v l 0 ∧ ∀ r, supply v l r → 0 ≤ r := by
  obtain ⟨l,rfl⟩ := listRep l
  induction l with
  | nil =>
    refine ⟨rfl,fun r e => ?_⟩
    change r = 0 at e;omega
  | cons a l ih =>
    have z := h a ⟨_,rfl,List.mem_cons_self⟩
    obtain ⟨u,j⟩ := ih (fun q v => h q (by
      obtain ⟨s,e,i⟩ := v
      exact ⟨a::s,by rw [← consB,e,consB],List.mem_cons_of_mem _ i⟩))
    rw [← consB]
    constructor
    · exact (addSupply _ _ _ _).mpr
        ⟨0,0,(oneSupply _ _ _).mpr ((z 0).mpr (by omega)),u,rfl⟩
    intro r k
    obtain ⟨x,y,m,n,rfl⟩ := (addSupply _ _ _ _).mp k
    exact Int.add_nonneg ((z _).mp ((oneSupply _ _ _).mp m)) (j _ n)

theorem simple {t p} (h : guarded w t p) {k} (o : t.ok k) (σ : Env w.D Int)
    (z : ∀ i, i < k → ∀ q r, σ i q r ↔ 0 ≤ r) (r) :
    interp (freeRates w) t σ p r ↔ 0 ≤ r := by
  induction t generalizing k σ p r with
  | var i => exact z _ o _ _
  | arr a b i j =>
    have x := allZero (fun q v => i (h.1 q v) o.1 σ z)
    simp only [interp,j h.2 o.2 σ z]
    exact ⟨fun a => by simpa using a 0 x.1,fun a _ v => Int.add_nonneg a (x.2 _ v)⟩
  | all t i =>
    rw [onlyZero _ _ _ _ h.1]
    have s : ∀ j, j < k+1 → ∀ q r, front (zero _) σ j q r ↔ 0 ≤ r := by
      rintro (_|j) e
      · exact fun _ _ => Iff.rfl
      exact z j (by omega)
    exact i h.2 o _ s r

theorem basic {t p} (h : guarded w t p) (o : t.ok 0) : rigid w t p :=
  simple h o _ (by intro i l;omega)

theorem threshold {t p} (a : rigid w t p) (g : Rates w) (r) :
    test g t p r ↔ charge g t p ≤ r := by
  have h := atTest g t p (r - charge g t p)
  rw [Int.sub_add_cancel,a] at h
  exact h.symm.trans (by omega)

theorem forces {s t e d p q} (a : Embeds 0 s t e d) (v : trace w e d p q)
    (h : rigid w s p) : rigid w t q :=
  fun r => (transport a v _ r).symm.trans (h r)

theorem equality {s t e d p q} (a : Embeds 0 s t e d) (v : trace w e d p q)
    (h : rigid w s p) (g : Rates w) :
    charge g s p = charge g t q := by
  have u (r) := (threshold h g r).symm.trans ((transport a v g r).trans
    (threshold (forces a v h) g r))
  exact Int.le_antisymm ((u _).mpr (Int.le_refl _)) ((u _).mp (Int.le_refl _))

end F17.BinderPrices
