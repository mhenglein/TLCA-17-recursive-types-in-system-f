import FrontierResearch.OffSpine.ArityNested

/-! Mark the actual carrier, including the chosen arity. The
interpretation of a hidden type variable is kept even at the carrier tag. -/
namespace F17.OffSpine.Arity
open Pure.Model Arrays Transfer
open Diagonal (code other val closedVal)
open Finite (mark pick)
open Tags (cp cb bot)
open Ty (var)
open Sparse (EnvOK)

variable (r₀ : Nat)
theorem okCarrier : Ty.ok 0 (carrier r₀) := by
  simp [carrier,handlerTy,query,H,S,Ty.ok,Ty.liftAt,opOK]
theorem okOther : Ty.ok 0 (other (carrier r₀)) := (Diagonal.differs _).1
theorem tagO : validTag (fixed (other (carrier r₀))) := fun _ => okOther _
theorem tagN : validTag (fixed (carrier r₀)) := fun _ => okCarrier _

variable {r₀}
variable {y : Row} {i : Ty} {w : World}
theorem allowO (e : i ∈ privateTags) (p : Pred) :
    tests r₀ y i w (const (other (carrier r₀))) p := by
  apply carry (w := none) (Or.inl rfl)
  exact ⟨_,rfl,Ne.symm ((spare r₀) e).2.2,(tagO r₀),.inr ⟨_,rfl⟩,
    fun h => False.elim ((Diagonal.differs (carrier r₀)).2 (sameTag h)),
    fun _ h d => False.elim (((spare r₀) h).2.2 (sameTag d.symm))⟩

theorem allowN (e : i ∈ privateTags) (σ) :
    tests r₀ y i w (const (carrier r₀)) (interpret (tests r₀ y i) (carrier r₀) σ) := by
  apply carry (w := none) (Or.inl rfl)
  exact ⟨_,rfl,Ne.symm ((spare r₀) e).2.1,(tagN r₀),.inr ⟨_,rfl⟩,
    fun _ => .inr ⟨i,e,probePass e σ _⟩,
    fun _ h d => False.elim (((spare r₀) h).2.1 (sameTag d.symm))⟩

def value (r₀ : Nat) (m : Tm) (τ : TEnv) (ρ : MEnv) : F :=
  fun j e l => val (mark (carrier r₀) m) (tyEnv τ l) (tmEnv ρ j e l)
theorem allowed {τ σ} (e : i ∈ privateTags) (g : fits (tests r₀ y i) w σ τ) (a : Ty) :
    ∃ t, tests r₀ y i w t (interpret (tests r₀ y i) a σ) ∧
      ∀ l, Diagonal.tag (pick (carrier r₀) a) (tyEnv τ l) = code (t l) := by
  by_cases v : ∃ k, a = var k
  · obtain ⟨k,rfl⟩ := v
    have h : interpret (tests r₀ y i) (var k) σ = σ k := by
      unfold interpret; simp only [rel]
    rw [h]
    exact ⟨_,g k,fun _ => rfl⟩
  rw [Finite.compound v]
  split
  · subst a; exact ⟨_,allowN e σ,fun _ => literal (okCarrier r₀) _⟩
  exact ⟨_,allowO e _,fun _ => literal (okOther r₀) _⟩

theorem valueGood {τ ρ} (a : scopedT w τ) (b : scopedM w ρ)
    (h : ∀ j e l, Valid (tmEnv ρ j e l)) (m) : sound w (value r₀ m τ ρ) :=
  ⟨fun j e l => closedVal _ (fun _ => cp _) (h j e l),joinScope a b (val (mark (carrier r₀) m))⟩

theorem scopeTag {t p} (a : tests r₀ y i w t p) : bounded w (tag t) := by
  cases w with
  | none =>
    obtain ⟨_,rfl,_⟩ := a
    exact ⟨0,fun _ => rfl,fun _ _ _ _ _ _ _ => rfl⟩
  | some q =>
    obtain ⟨_,k,g⟩ := symb a
    exact ⟨k+1,by simp,fun _ _ _ _ _ _ h => congrArg code (g _ _ (h k (Nat.lt_succ_self k)))⟩

theorem fundamental (e : i ∈ privateTags) {k Γ m t} (p : Has k Γ m t)
    {τ σ ρ n} (a : scopedT w τ) (b : scopedM w ρ)
    (g : fits (tests r₀ y i) w σ τ) (c : ∀ j z l, Valid (tmEnv ρ j z l))
    (v : envMem (tests r₀ y i) σ w n Γ ρ) :
    rel (tests r₀ y i) t σ w n (value r₀ m τ ρ) := by
  induction p generalizing τ σ ρ w n with
  | var h => exact v _ _ h
  | app _ _ f x => exact f a b g c v _ (here _) _ (stay _) _ (valueGood a b c _) (x a b g c v)
  | @lam k Γ A B m _ _ ih =>
    intro r d l u x cx p
    have eq : app (value r₀ (.lam A m) τ ρ) x = value r₀ m τ (pushVal x ρ) := by
      funext j z t
      unfold app value; rw [mark,betaL (cx.1 _ _ _),pushTerm]
    rw [eq]
    apply ih (upScope d a) _ (fun j => carry d (g j))
    · intro j z t; rw [pushTerm]; exact (c j z t).pushD (cx.1 _ _ _)
    · intro j t h
      cases j with
      | zero => simp at h; subst t; exact p
      | succ j => exact persist d u (v _ _ h)
    · unfold scopedM; simp only [show tmEnv (pushVal x ρ) =
          (fun j z t => push (x j z t) (tmEnv ρ j z t)) from funext fun j =>
            funext fun z => funext fun t => pushTerm _ _ j z t]
      exact joinScope cx.2 (upScope d b) push
  | @inst k Γ m A B _ _ ih =>
    obtain ⟨t,p,r⟩ := allowed e g A
    have eq : value r₀ (.inst m A) τ ρ = app (value r₀ m τ ρ) (tag t) := by
      funext j z l
      unfold value; rw [mark,val,r]; rfl
    rw [eq,Transfer.substitute]
    exact ih a b g c v _ (here _) _ (stay _) _ _ p
  | @gen k Γ m B _ ih =>
    intro r d l u t p h
    have eq : app (value r₀ (.gen m) τ ρ) (tag t) = value r₀ m (pushVal t τ) ρ := by
      funext j z s
      unfold app value tag
      rw [mark,betaG (show Closed (code (t s)) from cp _),pushType]
    rw [eq]
    apply ih _ (upScope d b) _ c
    · intro j a h
      rw [List.getElem?_map] at h
      obtain ⟨b,p,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [Transfer.weaken]
      exact persist d u (v _ _ p)
    · unfold scopedT; simp only [pushType]
      exact joinScope (scopeTag h) (upScope d a) push
    · intro j; cases j
      · exact h
      · exact carry d (g _)

theorem atBase (e : i ∈ privateTags) {m t} (p : Has 0 [] m t) :
    rel (tests r₀ y i) t init none start (lift (diag (Diagonal.raw (carrier r₀) (mark (carrier r₀) m)))) := by
  have h : big r₀ y (fixed (other (carrier r₀))) (down allP) :=
    ⟨(tagO r₀),.inl rfl,fun _ => .inl trivial,fun _ _ _ => .inr (.inl rfl)⟩
  exact fundamental e p (τ := fun _ => const (other (carrier r₀))) (ρ := fun _ => zero)
    ⟨0,fun _ => rfl,fun _ _ _ _ _ _ _ => rfl⟩
    ⟨0,fun _ => rfl,fun _ _ _ _ _ _ _ => rfl⟩
    (fun _ => ⟨_,rfl,Ne.symm ((spare r₀) e).2.2,h⟩) (fun _ _ _ _ => cb)
    (by intro j t a; simp at a)

variable {y : Row} {i : Ty} {n : Stage} {p : Pred} {q : Can}

theorem extract {x} (a : Safe r₀ q n (lift x)) : q.holds n x := by
  let b : Inputs := fun _ => Stream.Raw.empty
  let l : Table := fun _ _ => (carrier r₀)
  have v : EnvOK q n b := by
    refine ⟨fun _ => Stream.Raw.valid,?_⟩
    intro k t _ z _
    change q.holds n (act (act (diag bot) (markTag t)) z)
    rw [actBot,actBot]; exact q.base _
  exact a.1 n (stay _) b l v (fun _ _ => (okCarrier r₀))

theorem transferJ {σ τ z} (v : rel (tests r₀ y i) (query r₀ (var 0)) (ext 0 p σ) none n (lift z)) :
    holds (big r₀ y) (query r₀ (var 0)) (extendAt 0 (down p) τ) n z := by
  intro m e t _ b g l f h c a j0 w opVal co ho s u x d r
  rcases g.2.1 with rfl|⟨j,rfl⟩
  · trivial
  by_cases eq : b = top
  · subst b; trivial
  have test : tests r₀ y i (some b) (const j) (Answer r₀ b) := by
    by_cases h : j = i
    · subst j; exact .inr (.inl ⟨rfl,rfl,g,eq⟩)
    exact .inl ⟨_,rfl,h,g.1⟩
  have h1 := v (some b) (.inl rfl) _ e _ _ test (some b) (here _) _ f
    (lift h) (raised c _) (liftH c a i _) (some b) (here _) _ w (lift opVal) (raised co _)
    (liftOp ho _ _) (some b) (here _) _ u (lift x) (raised d _)
    (p.mono (show reach none (some b) from .inl rfl) (stay s)
      (show p.mem none s (lift x) from r))
  exact extract (x := act (act (act (act z (markTag (fixed j))) h) opVal) x) (n := s) (q := b) h1

theorem transferK {σ τ k} (v : rel (tests r₀ y i) (Ty.arr (var 0) (var 1))
    (ext 0 p (ext 0 (root q) σ)) none n (lift k)) :
    holds (big r₀ y) (Ty.arr (var 0) (var 1)) (extendAt 0 (down p) (extendAt 0 q τ)) n k := by
  intro m e x c a
  have d := v none (here _) m e (lift x) (raised c _) a
  exact d rfl _ rfl



/-- No syntactic case split on the hidden instance. If its interpreted
predicate is used at the base, its projection is already permitted there. -/
theorem liftV {f σ} (h : holds (big r₀ y) (handlerTy r₀ (var 0)) (extendAt 0 q initial) n f) (i) :
    rel (tests r₀ y i) (handlerTy r₀ (var 0)) (ext 0 (root q) σ) none n (lift f) := by
  intro w _ m e t p a v r l d z cz hz b s j u k ck hk c g o b0 x cx hx
  change (root q).mem c o _
  intro eq
  subst c
  have e1 := toBase g; subst b
  have e2 := toBase s; subst v
  have e3 := toBase r; subst w
  obtain ⟨A,rfl,_,wA⟩ := a
  obtain ⟨z0,z1,rfl⟩ := lower cz
  obtain ⟨k0,k1,rfl⟩ := lower ck
  obtain ⟨x0,x1,rfl⟩ := lower cx
  have valid : validTag (fixed A) := wA.1
  have out := h m e (fixed A) valid _ wA l d z0 z1 (transferJ hz)
    j u k0 k1 (transferK hk) o b0 x0 x1 hx
  intro y0 hy
  have exactRow : act (act (act (act f (markTag (fixed A))) z0) k0) x0 = y0 :=
    funext fun j => congrFun (congrFun (congrFun hy j) Stream.Raw.empty) (Diagonal.base (carrier r₀))
  rw [← exactRow]; exact out

theorem constructorPasses {a c} (p : Has 0 [] c (.arr a (carrier r₀))) (y n) :
    holds (big r₀ y) (carrier r₀) initial n (diag (Diagonal.start (carrier r₀) (Finite.mark (carrier r₀) c))) := by
  intro m _ t _ q v l d f cf h
  rcases v.2.1 with rfl|⟨b,rfl⟩
  · trivial
  obtain ⟨i,e,bne⟩ := Rows.either [] b
  have test : tests r₀ y i none (const b) (root q) := by
    refine ⟨b,rfl,bne,?_⟩
    rw [downRoot]; exact v
  have w := atBase (y := y) e p none (here _) m (beginAt _) zero (zeroSound _)
    (bottom _ _ _ _ _) none (here _) m (stay _) _ _ test none (here _) l d
    (lift f) (raised cf _) (liftV h i)
  exact w rfl _ rfl

end F17.OffSpine.Arity
