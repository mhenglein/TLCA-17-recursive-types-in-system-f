import FrontierResearch.BinderPrices.Rigid

/-! Collect all universal sites of a type at a token. The
order of a representative list plays no role in any charge. -/
namespace F17.BinderPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Bag bag single listRep Pred Value Env tag val table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB weight weightZero
  weightOne weightSum)
open ChargedTests (Rates moves residual reprice up down priced exactly Prices zeros within widen atZero)
open scoped ChargedTests

variable {w v : Web} {A B : Type}

abbrev Site (w : Web) := Ty × w.D

noncomputable def members (b : Bag A) := Classical.choose (listRep b)
theorem represents (b : Bag A) : bag (members b) = b :=
  Classical.choose_spec (listRep b)

noncomputable def sites (w : Web) : Ty → w.D → List (Site w)
  | .var _, _ => []
  | .arr a b, p => (members (w.tm.arg p)).flatMap (sites w a) ++ sites w b (w.tm.result p)
  | .all t, p => (t,p) :: sites w t (w.ty.result p)

theorem agree (f g : A → Int) (b) (e : ∀ x ∈ members b, f x = g x) :
    weight f b = weight g b := by
  conv => lhs;rhs;rw [← represents b]
  conv => rhs;rhs;rw [← represents b]
  generalize members b = l at *
  induction l with
  | nil => rfl
  | cons a l h =>
    rw [← consB,weightSum,weightSum,weightOne,weightOne,
      e _ List.mem_cons_self,h (fun x v => e x (List.mem_cons_of_mem _ v))]

theorem changeOn (w : Web) (f g : Ty → w.D → Int) (t p)
    (h : ∀ u ∈ sites w t p, f u.1 u.2 = g u.1 u.2) :
    total w f t p = total w g t p := by
  induction t generalizing p with
  | var _ => rfl
  | arr a b i j =>
    rw [sites] at h
    rw [total,total,j _ (fun u l => h u (List.mem_append.mpr (.inr l)))]
    apply congrArg (_ - ·)
    apply agree
    exact fun x l => i x (fun u v => h u
      (List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨x,l,v⟩))))
  | all t i =>
    rw [sites] at h
    rw [total,total,i _ (fun u l => h u (List.mem_cons_of_mem _ l)),h _ List.mem_cons_self]

theorem combine (w : Web) (f g : Ty → w.D → Int) (n : Int) (t) :
    total w (fun a p => n * f a p + g a p) t =
      fun p => n * total w f t p + total w g t p := by
  induction t with
  | var _ => funext p;simp [total]
  | arr a b i j =>
    funext p
    simp only [total,i,j,plus,times,Int.mul_sub]
    omega
  | all t i =>
    funext p
    simp only [total,i,Int.mul_add]
    omega

end F17.BinderPrices
