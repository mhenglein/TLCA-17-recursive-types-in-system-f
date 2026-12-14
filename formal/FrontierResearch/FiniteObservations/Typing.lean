import FrontierResearch.FiniteObservations.Plans

/-! Adapt the substitution proof of SwappedModels.Typing to bounds.
Arrow and universal uses check closedness of the supplied function. -/
namespace F17.FiniteObservations
open Pure.Model
open SwappedModels (Row valid zero vz fill fillValid fillFin copy act actValid actFin feed feedFin
  feedClosed feedBot same front add next EnvR good val lam gen validVal validTag tag empty clean
  mapTerm mappedValid inverse lit litValid)
open Tags (bot cb point cp)


variable {ι : Type}

theorem buildEq {t u k} {C : Nat → Plan ι → Assign ι → Tree ι} (h : ∀ n W σ,
    atRoot t n W σ = atRoot u n W (add k (C n W σ) σ))
    (l : ∀ n W σ p, sub p (C n W σ) = C (n-p.length) (sub p W) (view p σ)) (n) (W : Plan ι) (σ) :
    interp n W t σ = interp n W u (add k (C n W σ) σ) := by
  funext p
  simp only [interp,build,h,viewAdd,l]

theorem weakTop (t k n) (W : Plan ι) (σ C) :
    atRoot (Ty.liftAt k t) n W (add k C σ) = atRoot t n W σ := by
  induction t generalizing n W k C σ with
  | var i =>
    simp only [Ty.liftAt,atRoot,add]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | arr a b f g =>
    have r : interp n W (a.liftAt k) (add k C σ) = interp n W a σ := by
      funext p
      simp only [interp,build,viewAdd,f]
    unfold interp at r
    simp only [Ty.liftAt,atRoot,arrow,r,g]
  | all b f =>
    simp only [Ty.liftAt,atRoot,quant,← next,f]

theorem weaken (t k n) (W : Plan ι) (σ C) :
    interp n W (Ty.liftAt k t) (add k C σ) = interp n W t σ := by
  funext p
  simp only [interp,build,viewAdd,weakTop]

theorem substituteTop (t k u n) (W : Plan ι) (σ) :
    atRoot (Ty.put k u t) n W σ = atRoot t n W (add k (interp n W u σ) σ) := by
  induction t generalizing k u n W σ with
  | var i =>
    by_cases h : i < k
    · simp [Ty.put,atRoot,add,h]
    by_cases e : i = k
    · subst i; simp [Ty.put,atRoot,add,interp,build,subNil,viewNil]
    simp [Ty.put,atRoot,add,h,e]
  | arr a b f g =>
    have r : interp n W (Ty.put k u a) σ = interp n W a (add k (interp n W u σ) σ) :=
      buildEq (C := fun n W σ => interp n W u σ) (f k u) (fun n W σ => project n W σ u) _ _ _
    unfold interp at r
    simp only [Ty.put,atRoot,arrow,r,g,interp]
  | all b f =>
    simp only [Ty.put,atRoot,quant,f,weaken,← next]

theorem substitute (t k u n) (W : Plan ι) (σ) :
    interp n W (Ty.put k u t) σ = interp n W t (add k (interp n W u σ) σ) :=
  buildEq (C := fun n W σ => interp n W u σ) (substituteTop t k u)
    (fun n W σ => project n W σ u) _ _ _


def allowed (n) (W : Plan ι) (σ : Assign ι) (ξ : EnvR) := ∀ i, choice n W (ξ i) (σ i)
def env (n) (W : Plan ι) (σ) (Γ : List Ty) (ρ : EnvR) :=
  ∀ i a, Γ[i]? = some a → pass n W a σ (ρ i)

theorem allowed.project {n} {W : Plan ι} {σ ξ} (v : allowed n W σ ξ) {p : Path ι} (l : p.length ≤ n) :
    allowed (n-p.length) (sub p W) (view p σ) ξ :=
  fun i => (v i).projected l

theorem env.project {n} {W : Plan ι} {σ Γ ρ} (v : env n W σ Γ ρ) {p : Path ι} (l : p.length ≤ n) :
    env (n-p.length) (sub p W) (view p σ) Γ ρ :=
  fun i a e => lower (v i a e) l

theorem permitted {n} {W : Plan ι} {σ ξ} (v : allowed n W σ ξ) (t) :
    choice n W (tag t ξ) (interp n W t σ) := by
  cases t with
  | var i =>
    have h : interp n W (.var i) σ = σ i := by funext p; simp [interp,build,atRoot,view,sub]
    rw [h]
    exact v i
  | _ => exact any _ _ _

theorem applyAt {n} {W : Plan ι} {a b σ f x} (p : pass n W (.arr a b) σ f)
    (c : valid f) (v : valid x) (k : pass n W a σ x) : pass n W b σ (act f x) :=
  fun _ l => (arrAt (c _)).mp (p _ l) x v (lower k l)

theorem specialize {n} {W : Plan ι} {b σ f x C} (p : pass n W (.all b) σ f)
    (c : valid f) (v : valid x) (k : choice n W x C) : pass n W b (front C σ) (act f x) := by
  intro u l
  change (atRoot b _ _ (view u (add 0 C σ))).holds _
  rw [viewAdd]
  exact (allAt (c _)).mp (p _ l) x (sub u C) v (k.projected l)

theorem typed {n} {W : Plan ι} {σ k Γ m t} (h : Has k Γ m t)
    {ξ ρ} (g : good ξ) (r : good ρ) (a : allowed n W σ ξ) (u : env n W σ Γ ρ) :
    pass n W t σ (val m ξ ρ) := by
  induction h generalizing n W σ ξ ρ with
  | var h => exact u _ _ h
  | app _ _ f x => exact applyAt (f g r a u) (validVal _ g r) (validVal _ g r) (x g r a u)
  | @inst _ _ _ t b _ _ ih =>
    unfold pass
    rw [substitute]
    exact specialize (ih g r a u) (validVal _ g r) (validTag t g) (permitted a t)
  | @lam _ _ t _ _ _ _ ih =>
    intro p l
    apply (arrAt (validVal _ g r _)).mpr
    intro x cx px
    change (atRoot _ _ _ _).holds (act (val (.lam t _) ξ ρ) x (n-p.length))
    rw [lam _ _ _ _ cx]
    apply root (ih g (r.ext cx) (a.project l) _)
    rintro (_|i) b h
    · simp at h; subst b; exact px
    exact u.project l i b h
  | gen _ ih =>
    intro p l
    apply (allAt (validVal _ g r _)).mpr
    intro x C cx px
    change (atRoot _ _ _ _).holds (act (val (.gen _) ξ ρ) x (n-p.length))
    rw [gen _ _ _ cx]
    apply root (ih (g.ext cx) r _ _)
    · rintro (_|i)
      · exact px
      exact a.project l i
    intro i b h
    rw [List.getElem?_map] at h
    obtain ⟨c,e,rfl⟩ := Option.map_eq_some_iff.mp h
    unfold pass front
    rw [weaken]
    exact u.project l i c e


theorem allowedInit (n) (W : Plan ι) : allowed n W init empty := fun _ => any _ _ _

theorem program {t m} (h : Has 0 [] m t) (n) (W : Plan ι) {x} (c : valid x) :
    pass n W t init (val m empty (front x empty)) :=
  typed h clean (clean.ext c) (allowedInit _ _) (by intro i u r; simp at r)

theorem encodes {t s m} (h : Has 0 [] m (.arr s t)) {n} {W : Plan ι} {x}
    (c : valid x) (u : pass n W s init x) : pass n W t init (mapTerm m x) :=
  applyAt (program h _ _ c) (validVal _ clean (clean.ext c)) c u

end F17.FiniteObservations
