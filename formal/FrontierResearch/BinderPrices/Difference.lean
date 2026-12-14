import FrontierResearch.BinderPrices.Separate

/-! A second difference of the maximum recovers precisely the
mass of each site with the selected normalized local price. -/
namespace F17.BinderPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Bag bag single listRep Pred Value Env tag val table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB weight weightZero
  weightOne weightSum)
open ChargedTests (Rates moves residual reprice up down priced exactly Prices zeros within widen atZero)
open scoped ChargedTests

variable {w v : Web} {A B : Type}

open ChargedTests (freeRates)

theorem noCharge (t p) : amount w t p (freeRates w) = 0 := by
  have e : front (freeRates w).term (zeros w) = zeros w := by
    funext i;cases i <;> rfl
  rw [amount,e,occZero,freeRates,ChargedTests.labelZero];rfl

def sample (a : Profile w) (g : Rates w) (n i : Int) :=
  mix i (flat w) (mix n (mix (-a.val g) (flat w) (mix (scale a) g (freeRates w))) (freeRates w))

theorem centre (a : Profile w) (g : Rates w) (n i : Int) (t p) :
    amount w t p (sample a g n i) =
      i * mass (w.ty.arg p) + n * gap a (t,p) g := by
  rw [sample,mixed,flatMass,mixed,mixed,flatMass,mixed,noCharge,Int.add_zero,Int.add_zero,
    Int.neg_mul,Int.mul_comm (a.val g),Int.add_comm (-(_ * _))]
  simp only [gap,Int.sub_eq_add_neg]

noncomputable def selected (a : Profile w) (t p) := by
  classical
  exact if matchesAt a t p then mass (w.ty.arg p) else 0

noncomputable def count (a : Profile w) := total w (selected a)

def probe (f : Rates w → Int) (a : Profile w) (g : Rates w) (n : Int) :=
  1 * f (sample a g n 1) +
    ((-2) * f (sample a g n 0) + f (sample a g n (-1)))

theorem recover (a : Profile w) (g : Rates w) (n : Int) (t p)
    (o : 0 < n) (x : mass (w.ty.arg p) < n)
    (h : gap a (t,p) g = 0 → matchesAt a t p) :
    probe (fun b => fee b t p) a g n = selected a t p := by
  classical
  by_cases q : w.ty.arg p = 0
  · simp [probe,fee,q,selected,mass]
  have m := massPositive _ q
  simp only [probe,fee,if_neg q,centre,Int.neg_mul,Int.one_mul,Int.zero_mul]
  by_cases e : matchesAt a t p
  · have z : gap a (t,p) g = 0 := Int.sub_eq_zero.mpr (e g)
    rw [selected,if_pos e,z,Int.mul_zero]
    omega
  rw [selected,if_neg e]
  have k : gap a (t,p) g ≠ 0 := fun v => e (h v)
  by_cases j : 0 < gap a (t,p) g
  · have u := Int.mul_le_mul_of_nonneg_left
      (show 1 ≤ gap a (t,p) g by omega) (Int.le_of_lt o)
    rw [Int.mul_one] at u;omega
  have u := Int.mul_le_mul_of_nonneg_left
    (show gap a (t,p) g ≤ -1 by omega) (Int.le_of_lt o)
  rw [Int.mul_neg,Int.mul_one] at u;omega

theorem probeSum (a : Profile w) (g : Rates w) (n : Int) (s p) :
    total w (fun t q => probe (fun b => fee b t q) a g n) s p =
    probe (fun b => charge b s p) a g n := by
  unfold probe charge
  rw [combine w (fee _) (fun t q => (-2) * fee _ t q + fee _ t q) 1]
  simp only [combine w (fee _) (fee _) (-2)]

theorem selectedTotal (a : Profile w) (g : Rates w) (n : Int) (s p) (o : 0 < n)
    (x : ∀ u ∈ sites w s p, mass (w.ty.arg u.2) < n)
    (h : ∀ u ∈ sites w s p, gap a u g = 0 → matchesAt a u.1 u.2) :
    probe (fun b => charge b s p) a g n = count a s p := by
  rw [← probeSum,count]
  exact changeOn w _ _ _ _ fun u z => recover a g n _ _ o (x u z) (h u z)

theorem preserve {s t e d p q} (a : Embeds 0 s t e d) (v : trace w e d p q)
    (h : rigid w s p) (r : Profile w) : count r s p = count r t q := by
  let l := sites w s p ++ sites w t q
  obtain ⟨g,y⟩ := distinct r l
  obtain ⟨n,o,x⟩ := bound (fun u : Site w => mass (w.ty.arg u.2)) l
  have left : ∀ u ∈ sites w s p, u ∈ l := fun _ k => List.mem_append.mpr (.inl k)
  have right : ∀ u ∈ sites w t q, u ∈ l := fun _ k => List.mem_append.mpr (.inr k)
  rw [← selectedTotal r g n s p o (fun u z => (x u (left u z)).2) (fun u z => y u (left u z)),
    ← selectedTotal r g n t q o (fun u z => (x u (right u z)).2) (fun u z => y u (right u z))]
  exact congrArg (fun f => probe f r g n) (funext (equality a v h))

end F17.BinderPrices
