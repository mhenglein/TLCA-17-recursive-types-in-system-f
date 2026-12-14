import FrontierResearch.ChargedTests.Translation

/-! A singleton at the zero tariff forces a single bill
for all ways of pricing unrestricted bound variables. -/
namespace F17.ChargedTests
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost)
open ExactResources.Cost

variable {w : Web}
open ExactResources (weight weightZero weightOne weightSum consB)


abbrev rigid (w : Web) (t : Ty) (p : w.D) :=
  ∀ r, test (market (freeRates w)) t p r ↔ r = 0

theorem price {t p} (a : rigid w t p) (g : Rates w) (π : Plan w t) (r) :
    test (market g) t p r ↔ r = amount g t π p := by
  have h := shiftTest g t π p (r - amount g t π p)
  rw [Int.sub_add_cancel,a] at h
  exact h.symm.trans (by omega)

theorem forces {s t e d p q} (a : Embeds 0 s t e d) (v : trace w e d p q)
    (h : rigid w s p) : rigid w t q :=
  fun r => (transport a v _ r).symm.trans (h r)

theorem equalBill {s t e d p q} (a : Embeds 0 s t e d) (v : trace w e d p q)
    (h : rigid w s p) (g : Rates w) (π : Plan w s) (ρ : Plan w t) :
    amount g s π p = amount g t ρ q :=
  (price (forces a v h) g ρ _).mp ((transport a v _ _).mp ((price h g π _).mpr rfl))

def guarded (w : Web) : Ty → w.D → Prop
  | .var _, _ => True
  | .arr a b, p =>
      (∀ q, MarkedObservations.member q (w.tm.arg p) → guarded w a q) ∧
      guarded w b (w.tm.result p)
  | .all t, p => w.ty.arg p ≠ 0 ∧ guarded w t (w.ty.result p)

theorem zeroDemand {A : Type} {l : Bag A} {v : Value A Int}
    (h : ∀ q, MarkedObservations.member q l → ∀ r, v q r ↔ r = 0) (r) :
    supply v l r ↔ r = 0 := by
  obtain ⟨l,rfl⟩ := listRep l
  induction l generalizing r with
  | nil => rfl
  | cons q l ih =>
    have a := h q ⟨_,rfl,List.mem_cons_self⟩
    have b := fun r => ih r (fun x k => h x (by
      obtain ⟨j,t,g⟩ := k
      exact ⟨q::j,by rw [← consB,t,consB],List.mem_cons_of_mem _ g⟩))
    rw [← consB,addSupply]
    simp [a,b,eq_comm]

theorem simple {t p} (h : guarded w t p) {k} (o : t.ok k) (σ : Env w.D Int)
    (z : ∀ i, i < k → ∀ q r, σ i q r ↔ r = 0) (r) :
    interp (market (freeRates w)) t σ p r ↔ r = 0 := by
  induction t generalizing k σ p r with
  | var i => exact z _ o _ _
  | arr a b i j =>
    have x := zeroDemand (fun q v => i (h.1 q v) o.1 σ z)
    simp only [interp,x,j h.2 o.2 σ z]
    simp
  | all t i =>
    rw [fixed _ _ _ _ _ h.1]
    have s : ∀ j, j < k+1 → ∀ q r, front (priced (freeRates w).term) σ j q r ↔ r = 0 := by
      rintro (_|j) e
      · exact fun _ _ => Iff.rfl
      exact z j (by omega)
    rw [i h.2 o _ s]
    simp only [freeRates,labelZero,Int.add_zero]

theorem basic {t p} (h : guarded w t p) (o : t.ok 0) : rigid w t p :=
  simple h o _ (by intro i l; omega)

end F17.ChargedTests
