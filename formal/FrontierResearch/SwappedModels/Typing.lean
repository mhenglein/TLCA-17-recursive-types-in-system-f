import FrontierResearch.SwappedModels.Interpret

namespace F17.SwappedModels
open Pure.Model
open Tags (ap bot cb cp codes closedAp absD eval constFin closedAbs finAp Can)
open Tags.Boundary (finId)

theorem buildEq {t u k} {C : Nat → Plan → Assign → Tree} (h : ∀ n W σ,
    atRoot t n W σ = atRoot u n W (add k (C n W σ) σ))
    (l : ∀ n W σ p, sub p (C n W σ) = C (n-p.length) (sub p W) (view p σ)) (n W σ) :
    interp n W t σ = interp n W u (add k (C n W σ) σ) := by
  funext p
  simp only [interp,build,h,viewAdd,l]

theorem weakTop (t k n W σ C) :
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

theorem weaken (t k n W σ C) :
    interp n W (Ty.liftAt k t) (add k C σ) = interp n W t σ := by
  funext p
  simp only [interp,build,viewAdd,weakTop]

theorem substituteTop (t k u n W σ) :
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

theorem substitute (t k u n W σ) :
    interp n W (Ty.put k u t) σ = interp n W t (add k (interp n W u σ) σ) :=
  buildEq (C := fun n W σ => interp n W u σ) (substituteTop t k u)
    (fun n W σ => project n W σ u) _ _ _


def allowed (n W) (σ : Assign) (ξ : EnvR) := ∀ i, choice n W (ξ i) (σ i)
def env (n W σ) (Γ : List Ty) (ρ : EnvR) :=
  ∀ i a, Γ[i]? = some a → pass n W a σ (ρ i)

theorem allowed.project {n W σ ξ} (v : allowed n W σ ξ) {p : Path} (l : p.length ≤ n) :
    allowed (n-p.length) (sub p W) (view p σ) ξ :=
  fun i => (v i).projected l

theorem env.project {n W σ Γ ρ} (v : env n W σ Γ ρ) {p : Path} (l : p.length ≤ n) :
    env (n-p.length) (sub p W) (view p σ) Γ ρ :=
  fun i a e => lower (v i a e) l

theorem permitted {n W σ ξ} (v : allowed n W σ ξ) (t) :
    choice n W (tag t ξ) (interp n W t σ) := by
  cases t with
  | var i =>
    have h : interp n W (.var i) σ = σ i := by funext p; simp [interp,build,atRoot,view,sub]
    rw [h]
    exact v i
  | _ => exact any _ _ _

theorem applyAt {n W a b σ f x} (p : pass n W (.arr a b) σ f)
    (v : valid x) (k : pass n W a σ x) : pass n W b σ (act f x) :=
  fun _ l => p _ l x v (lower k l)

theorem specialize {n W b σ f x C} (p : pass n W (.all b) σ f)
    (v : valid x) (k : choice n W x C) : pass n W b (front C σ) (act f x) := by
  intro u l
  change (atRoot b _ _ (view u (add 0 C σ))).holds _
  rw [viewAdd]
  exact p _ l x (sub u C) v (k.projected l)

theorem typed {n W σ k Γ m t} (h : Has k Γ m t)
    {ξ ρ} (g : good ξ) (r : good ρ) (a : allowed n W σ ξ) (u : env n W σ Γ ρ) :
    pass n W t σ (val m ξ ρ) := by
  induction h generalizing n W σ ξ ρ with
  | var h => exact u _ _ h
  | app _ _ f x => exact applyAt (f g r a u) (validVal _ g r) (x g r a u)
  | @inst _ _ _ t b _ _ ih =>
    unfold pass
    rw [substitute]
    exact specialize (ih g r a u) (validTag t g) (permitted a t)
  | @lam _ _ t _ _ _ _ ih =>
    intro p l x cx px
    change (atRoot _ _ _ _).holds (act (val (.lam t _) ξ ρ) x (n-p.length))
    rw [lam _ _ _ _ cx]
    apply root (ih g (r.ext cx) (a.project l) _)
    rintro (_|i) b h
    · simp at h; subst b; exact px
    exact u.project l i b h
  | gen _ ih =>
    intro p l x C cx px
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


def empty : EnvR := fun _ => zero
theorem clean : good empty := fun _ => vz
theorem allowedInit (n W) : allowed n W init empty := fun _ => any _ _ _

def mapTerm (e : Tm) (x : Row) := act (val e empty (front x empty)) x
theorem mappedValid (e) {x} (h : valid x) : valid (mapTerm e x) :=
  actValid (validVal e clean (clean.ext h)) _

theorem inverse {s t e d x} (p : Embeds 0 s t e d) (c : valid x) :
    act (val d empty (front x empty)) (mapTerm e x) = x :=
  sound p.left clean (clean.ext c)

theorem reflect {s t e d x} (p : Embeds 0 s t e d) (c : valid x) (n W) :
    pass n W t init (mapTerm e x) ↔ pass n W s init x := by
  have closed (m a) (h : Has 0 [] m a) : pass n W a init (val m empty (front x empty)) :=
    typed h clean (clean.ext c) (allowedInit _ _) (by intro i u r; simp at r)
  refine ⟨fun h => ?_,applyAt (closed _ _ p.code) c⟩
  have v := applyAt (closed _ _ p.decode) (mappedValid _ c) h
  rwa [inverse p c] at v

theorem liftTest {s t e d} (p : Embeds 0 s t e d) {x} (c : Closed x) (n W) :
    top n W t init (mapTerm e (fill zero n x) n) ↔ top n W s init x := by
  let v := fill zero n x
  have cv := fillValid vz n c
  refine ⟨fun h => ?_,fun h => root ((reflect p cv n W).mpr (isolated h))⟩
  have u : pass n W t init (mapTerm e v) := by
    intro q l
    cases q with
    | nil => exact h
    | cons i q =>
      have a : pass (n-(i::q).length) (sub (i::q) W) s init v := by
        apply changeBelow (allZero _ _ _ _)
        intro k hk
        have ne : k ≠ n := by simp at hk l; omega
        simp [v,fill,ne]
      exact root ((reflect p cv _ _).mpr a)
  have r := root ((reflect p cv n W).mp u)
  rwa [show fill zero n x n = x by simp [fill]] at r

end F17.SwappedModels
