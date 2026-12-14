import FrontierResearch.BinderPrices.Sequence

/-! If the signed count is positive, at least one positive
occurrence realizes the entire local profile. -/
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

def atSite (w : Web) (t : Ty) (p : w.D) : Profile w where
  denomPred := (mass (w.ty.arg p)).toNat - 1
  val := amount w t p
  affine := fun _ _ _ => mixed _ _ _ _ _

theorem scaled (w : Web) (t p) (o : w.ty.arg p ≠ 0) :
    scale (atSite w t p) = mass (w.ty.arg p) := by
  have h := massPositive _ o
  simp only [atSite,scale];omega

def has (a : Profile w) : Bool → Ty → w.D → Prop
  | _, .var _, _ => False
  | b, .arr s t, p => has a b t (w.tm.result p) ∨
      ∃ q ∈ members (w.tm.arg p), has a (!b) s q
  | b, .all t, p => (b = true ∧ w.ty.arg p ≠ 0 ∧ matchesAt a t p) ∨
      has a b t (w.ty.result p)

theorem inside (f : A → Int) (l : Bag A) (h : 0 < weight f l) :
    ∃ q ∈ members l, 0 < f q := by
  rw [← represents l] at h
  generalize members l = s at *
  induction s with
  | nil => exact False.elim ((Int.lt_irrefl 0) h)
  | cons a s i =>
    rw [← consB,weightSum,weightOne] at h
    by_cases e : 0 < f a
    · exact ⟨a,List.mem_cons_self,e⟩
    obtain ⟨q,v,t⟩ := i (by omega)
    exact ⟨q,List.mem_cons_of_mem _ v,t⟩

theorem negative (f : A → Int) (l : Bag A) (h : weight f l < 0) :
    ∃ q ∈ members l, f q < 0 := by
  have e : 0 < weight (fun q => (-1) * f q) l := by rw [times];omega
  obtain ⟨q,v,t⟩ := inside _ _ e
  exact ⟨q,v,by omega⟩

theorem locate (a : Profile w) (t p) :
    (0 < count a t p → has a true t p) ∧ (count a t p < 0 → has a false t p) := by
  classical
  unfold count
  induction t generalizing p with
  | var _ => simp [total]
  | arr s t i j =>
    rw [total,has,has]
    constructor
    · intro h
      by_cases e : 0 < total w (selected a) t (w.tm.result p)
      · exact .inl ((j _).1 e)
      obtain ⟨q,l,r⟩ := negative (total w (selected a) s) (w.tm.arg p) (by omega)
      exact .inr ⟨q,l,(i _).2 r⟩
    intro h
    by_cases e : total w (selected a) t (w.tm.result p) < 0
    · exact .inl ((j _).2 e)
    obtain ⟨q,l,r⟩ := inside (total w (selected a) s) (w.tm.arg p) (by omega)
    exact .inr ⟨q,l,(i _).1 r⟩
  | all t i =>
    rw [total,has,has]
    by_cases m : matchesAt a t p
    · rw [selected,if_pos m]
      by_cases e : w.ty.arg p = 0
      · rw [e,mass,weightZero,Int.zero_add]
        exact ⟨fun h => .inr ((i _).1 h),fun h => .inr ((i _).2 h)⟩
      have b := massPositive _ e
      exact ⟨fun _ => .inl ⟨rfl,e,m⟩,fun h => .inr ((i _).2 (by omega))⟩
    rw [selected,if_neg m,Int.zero_add]
    exact ⟨fun h => .inr ((i _).1 h),fun h => .inr ((i _).2 h)⟩

end F17.BinderPrices
