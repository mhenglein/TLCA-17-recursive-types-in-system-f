import FrontierResearch.BinderPrices.Witness

/-! One actual output contains a positive witness for each
requested pair, even for an arbitrarily large finite list. -/
namespace F17.BinderPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Bag bag single listRep Pred Value Env tag val table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB weight weightZero
  weightOne weightSum)
open ChargedTests (Rates moves residual reprice up down priced exactly Prices zeros within widen atZero)
open scoped ChargedTests

variable {w v : Web} {A B : Type}

open FiniteSpecialisation.Relative (T a)
open TraceRelabeling (nextNode ask skip require start Jty)
open AddressPrices (source)
open ChargedTests (freeRates)

def initial (w : Web) (u : w.L) (x : w.D) : Ty → w.D
  | .var _ => x
  | .arr _ t => skip w (initial w u x t)
  | .all t => require w (single u) (initial w u x t)

theorem ready (w : Web) (u x t) : ChargedTests.guarded w t (initial w u x t) := by
  induction t with
  | var _ => trivial
  | arr s t _ i =>
    rw [initial,ChargedTests.guarded,skip,w.tm.left,w.tm.right]
    exact ⟨fun q h => False.elim (PairedTraces.nilLeft (fun _ _ : w.D => False)
      (single q) q h q ((PairedTraces.atOne _ _).mpr rfl)),i⟩
  | all t i =>
    rw [initial,ChargedTests.guarded,require,w.ty.left,w.ty.right]
    exact ⟨ExactResources.singleNe _,i⟩

noncomputable def focus (w : Web) (k : w.L) : Rates w := by
  classical
  exact ⟨fun i => if i = k then 1 else 0,atZeroRate _⟩

noncomputable def point (w : Web) (y : w.D) : Rates w := by
  classical
  exact ⟨fun _ => 0,fun z => if z = y then 1 else 0⟩

theorem initialCount (r : Profile w) (u z t) :
    0 ≤ count r t (initial w u z t) := by
  classical
  unfold count
  induction t with
  | var _ => exact Int.le_refl _
  | arr s t _ i =>
    rw [initial,total,skip,w.tm.left,w.tm.right,weightZero,Int.sub_zero];exact i
  | all t i =>
    rw [initial,total,selected]
    simp only [require,w.ty.right,mass,w.ty.left,weightOne]
    split <;> omega

theorem miss (w : Web) (k u) {x y} (e : x ≠ y) :
    hit (together w k x y) (bare w u) = 0 := by
  classical
  unfold hit
  split
  · rename_i h
    have v := h (point w y)
    simp [together,point,e,bare] at v
  rfl

theorem selfHit (w : Web) (k x y) :
    hit (together w k x y) (together w k x y) = 1 := by
  classical
  simp [hit,scale,together]

theorem positive {k} (x y) (l : List (Entry w)) (e : x ≠ y) :
    0 ≤ changeBy (together w k x y) l ∧
      ((∃ i ∈ l, i.k = k ∧ i.x = x ∧ i.y = y) → 0 < changeBy (together w k x y) l) := by
  classical
  induction l with
  | nil => simp [changeBy]
  | cons r l i =>
    rw [changeBy,miss w k r.u e]
    have z : 0 ≤ hit (together w k x y) (together w r.k r.x r.y) := by
      unfold hit;split <;> decide
    refine ⟨by omega,?_⟩
    rintro ⟨s,m,a,b,c⟩
    rcases List.mem_cons.mp m with rfl|v
    · rw [a,b,c,selfHit];omega
    have := i.2 ⟨s,v,a,b,c⟩
    omega

def retained (w : Web) (t : Ty) (f : w.D → w.D) :=
  ∀ u z (l : List (Entry w)) (i : Entry w), i ∈ l → i.x ≠ i.y →
    has (together w i.k i.x i.y) true t (run w f (initial w u z t) l)

theorem keep {t e d} (h : Embeds 0 (T t) t e d) {f : w.D → w.D}
    (b : ∀ p, trace w e d p (f p)) : retained w t f := by
  intro u z l i o e
  apply (locate _ _ _).1
  rw [(exactRun h b (basic (ready _ _ _ _) h.target) l).2]
  exact Int.add_pos_of_pos_of_nonneg ((positive i.x i.y l e).2 ⟨i,o,rfl,rfl,rfl⟩)
    (initialCount _ _ _ _)

end F17.BinderPrices
