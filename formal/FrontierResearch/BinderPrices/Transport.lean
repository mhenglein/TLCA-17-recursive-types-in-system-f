import FrontierResearch.BinderPrices.Upper

/-! Adapt the C119 argument to the smaller domain of
quantification. Closure under type substitution is essential. -/
namespace F17.BinderPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Bag bag single listRep Pred Value Env tag val table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB weight weightZero
  weightOne weightSum)
open ChargedTests (Rates moves residual reprice up down priced exactly Prices zeros within widen atZero)
open scoped ChargedTests

variable {w v : Web} {A B : Type}

variable {m : Rates w}

def allowed (m : Rates w) (σ : Env w.D Int) (ξ : Env w.L Int) :=
  ∀ i, permits m (ξ i) (σ i)
def good (m : Rates w) (σ : Env w.D Int) (Γ : List Ty) (ρ : Env w.D Int) :=
  ∀ i t, Γ[i]? = some t → within (ρ i) (interp m t σ)

theorem allowedAt {σ ξ} (k : allowed m σ ξ) (a) :
    permits m (tag a ξ) (interp m a σ) := by
  have o := upward m a (σ := σ) (fun i => possible (k i))
  cases a with
  | var i => exact k i
  | _ => exact Or.inl ⟨rfl,o⟩

theorem typed {n Γ t a} (h : Has n Γ t a) {σ ξ} {ρ : Env w.D Int}
    (k : allowed m σ ξ) (v : good m σ Γ ρ) :
    within (val w t ξ ρ) (interp m a σ) := by
  induction h generalizing σ ξ ρ with
  | var h => exact v _ _ h
  | app _ _ f x =>
    rintro p _ ⟨l,i,j,u,g,rfl⟩
    have a := f k v _ _ u
    rw [interp,w.tm.left,w.tm.right] at a
    exact a j (widen (x k v) g)
  | @inst _ _ _ t b _ _ ih =>
    rintro p _ ⟨l,i,j,u,g,rfl⟩
    have a := ih k v _ _ u
    rw [interp,w.ty.left,w.ty.right] at a
    rw [substTy]
    exact a _ _ (allowedAt k t) j g
  | @lam _ Γ a b t _ _ ih =>
    intro p r c u q
    let x := interp m a σ
    have gx : good m σ (a::Γ) (front x ρ) := by
      rintro (_|i) j e
      · simp at e; subst j; exact fun _ _ y => y
      exact v i j e
    have j := ih k gx
    rw [← ExactResources.lam w ξ ρ a t x] at j
    exact j _ _ ⟨w.tm.arg p,r,u,by rwa [w.tm.eta],q,rfl⟩
  | @gen _ Γ t b _ ih =>
    intro p r c L P h u q
    have kx : allowed m (front P σ) (front L ξ) := by
      rintro (_|i)
      · exact h
      exact k i
    have gv : good m (front P σ) (Γ.map (Ty.liftAt 0)) ρ := by
      intro i j e
      rw [List.getElem?_map] at e
      obtain ⟨a,l,rfl⟩ := Option.map_eq_some_iff.mp e
      rw [front,weak]
      exact v i a l
    have j := ih kx gv
    rw [← ExactResources.gen w ξ ρ t L] at j
    exact j _ _ ⟨w.ty.arg p,r,u,by rwa [w.ty.eta],q,rfl⟩

def test (m : Rates w) (t : Ty) := interp m t (empty _ Int)

theorem transfers {s t e q l} (h : Has 0 [] e (.arr s t)) (a : table w e q l)
    (m : Rates w) {r} (v : supply (test m s) l r) : test m t q r := by
  have f := typed h (m := m) (σ := empty _ Int) (ξ := empty _ Int) (ρ := empty _ Int)
    (fun _ => Or.inl ⟨rfl,fun _ _ _ _ e => e⟩) (by intro i j k; simp at k) _ _ (atZero a)
  rw [interp,w.tm.left,w.tm.right] at f
  simpa only [test,Int.zero_add] using f _ v

theorem other {s t e k} (h : Has 0 [] e (.arr s t)) (a : supply (table w e) k 0)
    (m : Rates w) : supply (test m t) k 0 := by
  apply widen (x := ExactResources.offer Int (fun q => test m t q 0))
  · rintro q _ ⟨p,rfl⟩;exact p
  apply ExactResources.provided
  exact ExactResources.suppliesZero (fun _ b =>
    transfers h b m ((zeroSupply _ _).mpr rfl)) a

theorem transport {s t e d p q} (h : Embeds 0 s t e d) (a : trace w e d p q)
    (m : Rates w) (r : Int) : test m s p r ↔ test m t q r := by
  constructor
  · exact fun v => transfers h.code a.1 m ((oneSupply _ _ _).mpr v)
  intro v
  obtain ⟨k,b,z⟩ := a.2
  exact transfers h.decode b m ((addSupply _ _ _ _).mpr
    ⟨r,0,(oneSupply _ _ _).mpr v,other h.code z m,Int.add_zero _⟩)

end F17.BinderPrices
