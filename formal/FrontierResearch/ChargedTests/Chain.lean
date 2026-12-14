import FrontierResearch.ChargedTests.Balance

/-! Reuse the *actual* sequence from the deletion test. Every
unrestricted reindexing gives the same alternating bill for it. -/
namespace F17.ChargedTests
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost)
open ExactResources.Cost

variable {w : Web}
open ExactResources (weight weightZero weightOne weightSum consB)

open MarkedObservations (Heads guard skip ask atom pair initialToken iterate)
open FiniteSpecialisation.Relative (T)

variable {H : Heads}


def rates (H : Heads) (v : H.w.D → Int) : Rates H.w := ⟨fun _ => 0,v⟩
def shop (H : Heads) (v : H.w.D → Int) := market (rates H v)

theorem tagAt (v : H.w.D → Int) (t σ z r) :
    interp (shop H v) (.all t) σ (guard H z) r ↔
    interp (shop H v) t (front (priced v) σ) z r := by
  have k : H.w.ty.arg (guard H z) ≠ 0 := by
    rw [MarkedObservations.guard,H.w.ty.left]
    exact ExactResources.singleNe _
  rw [shop,fixed _ _ _ _ _ k,MarkedObservations.guard,H.w.ty.right]
  simp only [rates,labelZero,Int.add_zero]

theorem skipAt (v : H.w.D → Int) (a b σ z r) :
    interp (shop H v) (.arr a b) σ (skip H z) r ↔
    interp (shop H v) b σ z r := by
  simp [interp,skip,H.w.tm.left,H.w.tm.right]

theorem askAt (v : H.w.D → Int) (a b σ x z r) :
    interp (shop H v) (.arr a b) σ (ask H x z) r ↔
    ∀ i, interp (shop H v) a σ x i → interp (shop H v) b σ z (r+i) := by
  simp only [interp,ask,H.w.tm.left,H.w.tm.right,oneSupply]

theorem beginAt (v : H.w.D → Int) {t : Ty} {k} (o : t.ok k) (σ : Env H.w.D Int)
    (a : ∀ i, i < k → σ i = priced v) (r) :
    interp (shop H v) t σ (initialToken H t) r ↔ r = v (atom H 0) := by
  induction t generalizing k σ with
  | var i => rw [initialToken,interp,a i o];rfl
  | arr x y _ h => rw [initialToken,skipAt,h o.2 _ a]
  | all t h =>
    rw [initialToken,tagAt]
    apply h o
    rintro (_|i) e
    · rfl
    exact a i (by omega)

theorem nextAt (v : H.w.D → Int) (t : Ty) (p z)
    (h : ∀ r, test (shop H v) t p r ↔ r = z) (n r) :
    test (shop H v) (T t) (pair H n p) r ↔
    r = v (atom H (2*n+2)) - (v (atom H (2*n+1)) - z) := by
  have a : ∀ i, interp (shop H v) t (empty _ _) p i ↔ i = z := h
  unfold test T MarkedObservations.pair
  rw [tagAt,askAt]
  simp only [RAlg,tagAt,askAt,skipAt,front,weak]
  change (∀ i : Int, (∀ j, interp (shop H v) t (empty _ _) p j → i+j = v (atom H (2*n+1))) →
    r+i = v (atom H (2*n+2))) ↔ _
  simp only [a,forall_eq]
  constructor
  · intro k
    have u := k (v (atom H (2*n+1)) - z) (by omega)
    omega
  intro k i u
  omega


noncomputable def total (H : Heads) (v : H.w.D → Int) : Nat → Int
  | 0 => v (atom H 0)
  | n+1 => v (atom H (2*n+2)) - (v (atom H (2*n+1)) - total H v n)

variable {t : Ty} {e d : Tm} {f : H.w.D → H.w.D}

theorem forcedTotal (a : Embeds 0 (T t) t e d) (u : ∀ p, trace H.w e d p (f p))
    (v : H.w.D → Int) (n r) :
    test (shop H v) t (iterate H t f n) r ↔ r = total H v n := by
  induction n generalizing r with
  | zero => exact beginAt v a.target _ (by intro i l;omega) r
  | succ n h =>
    rw [iterate,← transport a (u _) _ _]
    exact nextAt v t _ _ h n r

theorem zeroTotal (H : Heads) (n : Nat) : total H (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n h => simp [total,h]

theorem allPlans (a : Embeds 0 (T t) t e d) (u : ∀ p, trace H.w e d p (f p))
    (v : H.w.D → Int) (n) (π : Plan H.w t) :
    amount (rates H v) t π (iterate H t f n) = total H v n := by
  have h : rigid H.w t (iterate H t f n) := by
    intro r
    exact (forcedTotal a u (fun _ => 0) n r).trans (by rw [zeroTotal])
  exact (forcedTotal a u v n _).mp ((price h (rates H v) π _).mpr rfl)

end F17.ChargedTests
