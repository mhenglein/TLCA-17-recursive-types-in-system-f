import FrontierResearch.ChargedTests.Menu

/-! At either binder one can supply the entire relation of
permitted pairs of tokens and costs. -/
namespace F17.ChargedTests
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost)
open ExactResources.Cost

variable {w : Web} {R : Type} [Cost R]

variable {m : Menu w R}

def allowed (m : Menu w R) (σ : Env w.D R) (ξ : Env w.L R) :=
  ∀ i, m.permits (ξ i) (σ i)
def within {A : Type} (x y : Value A R) := ∀ a r, x a r → y a r
def good (m : Menu w R) (σ : Env w.D R) (Γ : List Ty) (ρ : Env w.D R) :=
  ∀ i t, Γ[i]? = some t → within (ρ i) (interp m t σ)

theorem allowedAt {σ ξ} (k : allowed m σ ξ) (a) :
    m.permits (tag a ξ) (interp m a σ) := by
  cases a with
  | var i => exact k i
  | _ => exact m.all _

theorem widen {A : Type} {x y : Value A R} (v : within x y) {l r}
    (h : supply x l r) : supply y l r := by
  obtain ⟨l,rfl⟩ := listRep l
  change gather x l r at h
  change gather y l r
  induction l generalizing r with
  | nil => exact h
  | cons a l ih =>
    obtain ⟨i,j,g,t,rfl⟩ := h
    exact ⟨i,j,v _ _ g,ih t,rfl⟩

theorem typed {n Γ t a} (h : Has n Γ t a) {σ ξ} {ρ : Env w.D R}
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

end F17.ChargedTests
