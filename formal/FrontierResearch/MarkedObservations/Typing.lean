import FrontierResearch.MarkedObservations.Menu

/-! The restricted empty choice still suffices for all substitutions. -/
namespace F17.MarkedObservations
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Assignment Value Env fits fitsAt
  fitsOne fitsEmpty supports offer present presented tag val raw table trace
  provided provides presentSupports offerSupport noneV nothing empty step init)
open ExactResources.Cost

variable {H : Heads}

open ExactResources (Cost ap)

variable {R : Type} [Cost R] {m : Menu H}
def allowed (m : Menu H) (σ : Assignment H.w) (ξ : Env H.w.L R) :=
  ∀ i, m.permits (present (ξ i)) (σ i)
def good (m : Menu H) (σ : Assignment H.w) (Γ : List Ty) (ρ : Env H.w.D R) :=
  ∀ i t, Γ[i]? = some t → supports (ρ i) (interp m t σ)

omit [Cost R] in
theorem allowedAt {σ} {ξ : Env H.w.L R} (k : allowed m σ ξ) (a) :
    m.permits (present (tag a ξ)) (interp m a σ) := by
  have e : present (noneV H.w.L R) = nothing H.w.L := by
    funext i; simp [present,noneV,nothing]
  have g : ready m σ := fun i => permitted (k i)
  cases a with
  | var i => exact k i
  | _ => simp only [tag,e]; exact Or.inl ⟨rfl,inactive g _⟩

theorem applied {σ a b} {f x : Value H.w.D R}
    (u : supports f (interp m (.arr a b) σ)) (v : supports x (interp m a σ)) :
    supports (ap H.w.tm f x) (interp m b σ) := by
  rintro p r ⟨l,i,j,h,k,_⟩
  have a := u _ _ h
  rw [interp,H.w.tm.left,H.w.tm.right] at a
  exact a (provides v k)

theorem instantiated {σ b} {f : Value H.w.D R} {x : Value H.w.L R} {P}
    (u : supports f (interp m (.all b) σ)) (v : m.permits (present x) P) :
    supports (ap H.w.ty f x) (interp m b (front P σ)) := by
  rintro p r ⟨l,i,j,h,k,_⟩
  have a := u _ _ h
  rw [interp,H.w.ty.left,H.w.ty.right] at a
  exact a _ _ v (provides (presentSupports _) k)

theorem typed {n Γ t a} (h : Has n Γ t a) {σ ξ} {ρ : Env H.w.D R}
    (k : allowed m σ ξ) (v : good m σ Γ ρ) :
    supports (val H.w t ξ ρ) (interp m a σ) := by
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
    rw [← ExactResources.lam H.w ξ ρ a t x] at j
    exact j _ _ ⟨H.w.tm.arg p,r,0,by rwa [H.w.tm.eta],provided q R,addZero _⟩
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
    rw [← ExactResources.gen H.w ξ ρ t x] at j
    exact j _ _ ⟨H.w.ty.arg p,r,0,by rwa [H.w.ty.eta],provided q R,addZero _⟩


theorem program {e t} (h : Has 0 [] e t) (m : Menu H) :
    supports (raw H.w e) (interp m t (origin H)) := by
  apply typed h
  · intro i
    have r : present (noneV H.w.L (Bag H.w.D)) = nothing H.w.L := by
      funext a; simp [present,noneV,nothing]
    rw [empty,r]
    exact Or.inl ⟨rfl,initial m i⟩
  intro i a v; simp at v

theorem transfer {e t s} (h : Has 0 [] e (.arr s t)) (m : Menu H) {q l}
    (a : table H.w e q l) (b : fits (interp m s (origin H)) l) :
    interp m t (origin H) q := by
  have v := program h m _ _ a
  rw [interp,H.w.tm.left,H.w.tm.right] at v
  exact v b

theorem transport {s t e d} (l : Embeds 0 s t e d) {p q} (u : trace H.w e d p q)
    (m : Menu H) : interp m s (origin H) p ↔ interp m t (origin H) q := by
  constructor
  · exact fun h => transfer l.code m u.1 ((fitsOne _ _).mpr h)
  intro h
  obtain ⟨k,b,z⟩ := u.2
  apply transfer l.decode m b
  have y : fits (interp m t (origin H)) k :=
    ExactResources.suppliesZero (fun _ g => transfer l.code m g (fitsEmpty _)) z
  exact (ExactResources.addSupply _ _ _ _).mpr ⟨0,0,(fitsOne _ _).mpr h,y,rfl⟩

end F17.MarkedObservations
