import FrontierResearch.ExactResources.Types

/-! Each term token obtained at any cost belongs to the interpreted
type. In particular the result does not require finite type menus. -/
namespace F17.ExactResources
open Cost
open SwappedModels (add front next head tail)

variable {A B R S : Type} [Cost R] [Cost S]


omit [Cost R] in
theorem presentSupports (x : Value A R) : supports x (present x) :=
  fun _ _ k => ⟨_,k⟩

theorem offerSupport (P : Pred A) : supports (offer R P) P := fun _ _ k => k.1

theorem presented (P : Pred A) : present (offer R P) = P := by
  funext a; simp [offer,present]

theorem supplyOf (x : Value A R) (l) (p : fits (present x) l) : ∃ r, supply x l r := by
  obtain ⟨l,rfl⟩ := listRep l
  rw [fitsAt] at p
  induction l with
  | nil => exact ⟨0,rfl⟩
  | cons a l h =>
    obtain ⟨⟨u,r⟩,s⟩ := List.forall_mem_cons.mp p
    obtain ⟨v,q⟩ := h s
    exact ⟨u+v,show gather _ _ _ from ⟨u,v,r,q,rfl⟩⟩

variable {w : Web} {m : Policy w}

def allowed (m : Policy w) (σ : Assignment w) (ξ : Env w.L R) :=
  ∀ i, m.permits (present (ξ i)) (σ i)
def good (m : Policy w) (σ : Assignment w) (Γ : List Ty) (ρ : Env w.D R) :=
  ∀ i t, Γ[i]? = some t → supports (ρ i) (interp m t σ)

omit [Cost R] in
theorem allowedAt {σ} {ξ : Env w.L R} (k : allowed m σ ξ) (a) :
    m.permits (present (tag a ξ)) (interp m a σ) := by
  have e : present (noneV w.L R) = nothing w.L := by
    funext i; simp [present,noneV,nothing]
  cases a with
  | var i => exact k i
  | _ => simp only [tag,e]; exact m.all _

theorem applied {σ a b} {f x : Value w.D R}
    (u : supports f (interp m (.arr a b) σ)) (v : supports x (interp m a σ)) :
    supports (ap w.tm f x) (interp m b σ) := by
  rintro p r ⟨l,i,j,h,k,_⟩
  have a := u _ _ h
  rw [interp,w.tm.left,w.tm.right] at a
  exact a (provides v k)

theorem instantiated {σ b} {f : Value w.D R} {x : Value w.L R} {P}
    (u : supports f (interp m (.all b) σ)) (v : m.permits (present x) P) :
    supports (ap w.ty f x) (interp m b (front P σ)) := by
  rintro p r ⟨l,i,j,h,k,_⟩
  have a := u _ _ h
  rw [interp,w.ty.left,w.ty.right] at a
  exact a _ _ v (provides (presentSupports _) k)

theorem typed {n Γ t a} (h : Has n Γ t a) {σ ξ} {ρ : Env w.D R}
    (k : allowed m σ ξ) (v : good m σ Γ ρ) :
    supports (val w t ξ ρ) (interp m a σ) := by
  induction h generalizing σ ξ ρ with
  | var h => exact v _ _ h
  | app _ _ f x => exact applied (f k v) (x k v)
  | @inst _ _ _ t b _ _ ih =>
    rw [substTy]
    exact instantiated (ih k v) (allowedAt k t)
  | @lam _ Γ a b t _ _ ih =>
    intro p r c q
    let x := offer R (interp m a σ)
    have gx : good m σ (a::Γ) (front x ρ) := by
      rintro (_|i) j e
      · simp at e; subst j; exact offerSupport _
      exact v i j e
    have j := ih k gx
    rw [← lam w ξ ρ a t x] at j
    exact j _ _ ⟨w.tm.arg p,r,0,by rwa [w.tm.eta],provided q R,addZero _⟩
  | @gen _ Γ t b _ ih =>
    intro p r c L P u q
    let x := offer R L
    have kx : allowed m (front P σ) (front x ξ) := by
      rintro (_|i)
      · rw [head,head,show x = offer R L from rfl,presented]; exact u
      exact k i
    have gv : good m (front P σ) (Γ.map (Ty.liftAt 0)) ρ := by
      intro i j e
      rw [List.getElem?_map] at e
      obtain ⟨a,l,rfl⟩ := Option.map_eq_some_iff.mp e
      rw [front,weak]
      exact v i a l
    have j := ih kx gv
    rw [← gen w ξ ρ t x] at j
    exact j _ _ ⟨w.ty.arg p,r,0,by rwa [w.ty.eta],provided q R,addZero _⟩

end F17.ExactResources
