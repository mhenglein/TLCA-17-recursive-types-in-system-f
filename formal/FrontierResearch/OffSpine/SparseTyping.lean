import FrontierResearch.OffSpine.SparseNested

/-! Instantiate the typing argument at the mixed carrier. Keep the
same scoped families and substitution lemmas as for the original H₀. -/
namespace F17.OffSpine.Sparse
open Pure.Model Arrays Transfer
open Diagonal (code other val closedVal)
open Finite (mark pick)
open Tags (cp cb bot)
open Ty (var)
open Branching (N2 well)

theorem okN2 : Ty.ok 0 N2 := well _
theorem okOther : Ty.ok 0 (other N2) := (Diagonal.differs _).1
theorem tagO : validTag (fixed (other N2)) := fun _ => okOther
theorem tagN : validTag (fixed N2) := fun _ => okN2

variable {y : Row} {i : Ty} {w : World}
theorem allowO (e : i ∈ privateTags) (p : Pred) :
    tests y i w (const (other N2)) p := by
  apply carry (w := none) (Or.inl rfl)
  exact ⟨_,rfl,Ne.symm (spare e).2.2,tagO,.inr ⟨_,rfl⟩,
    fun h => False.elim ((Diagonal.differs N2).2 (sameTag h)),
    fun _ h d => False.elim ((spare h).2.2 (sameTag d.symm))⟩

theorem allowN (e : i ∈ privateTags) (σ) :
    tests y i w (const N2) (interpret (tests y i) N2 σ) := by
  apply carry (w := none) (Or.inl rfl)
  exact ⟨_,rfl,Ne.symm (spare e).2.1,tagN,.inr ⟨_,rfl⟩,
    fun _ => .inr ⟨i,e,probePass e σ _⟩,
    fun _ h d => False.elim ((spare h).2.1 (sameTag d.symm))⟩

def value (m : Tm) (τ : TEnv) (ρ : MEnv) : F :=
  fun j e l => val (mark N2 m) (tyEnv τ l) (tmEnv ρ j e l)
theorem allowed {τ σ} (e : i ∈ privateTags) (g : fits (tests y i) w σ τ) (a : Ty) :
    ∃ t, tests y i w t (interpret (tests y i) a σ) ∧
      ∀ l, Diagonal.tag (pick N2 a) (tyEnv τ l) = code (t l) := by
  by_cases v : ∃ k, a = var k
  · obtain ⟨k,rfl⟩ := v
    have h : interpret (tests y i) (var k) σ = σ k := by
      unfold interpret; simp only [rel]
    rw [h]
    exact ⟨_,g k,fun _ => rfl⟩
  rw [Finite.compound v]
  split
  · subst a; exact ⟨_,allowN e σ,fun _ => literal okN2 _⟩
  exact ⟨_,allowO e _,fun _ => literal okOther _⟩

theorem valueGood {τ ρ} (a : scopedT w τ) (b : scopedM w ρ)
    (h : ∀ j e l, Valid (tmEnv ρ j e l)) (m) : sound w (value m τ ρ) :=
  ⟨fun j e l => closedVal _ (fun _ => cp _) (h j e l),joinScope a b (val (mark N2 m))⟩

theorem scopeTag {t p} (a : tests y i w t p) : bounded w (tag t) := by
  cases w with
  | none =>
    obtain ⟨_,rfl,_⟩ := a
    exact ⟨0,fun _ => rfl,fun _ _ _ _ _ _ _ => rfl⟩
  | some q =>
    obtain ⟨_,k,g⟩ := symb a
    exact ⟨k+1,by simp,fun _ _ _ _ _ _ h => congrArg code (g _ _ (h k (Nat.lt_succ_self k)))⟩

theorem fundamental (e : i ∈ privateTags) {k Γ m t} (p : Has k Γ m t)
    {τ σ ρ n} (a : scopedT w τ) (b : scopedM w ρ)
    (g : fits (tests y i) w σ τ) (c : ∀ j z l, Valid (tmEnv ρ j z l))
    (v : envMem (tests y i) σ w n Γ ρ) :
    rel (tests y i) t σ w n (value m τ ρ) := by
  induction p generalizing τ σ ρ w n with
  | var h => exact v _ _ h
  | app _ _ f x => exact f a b g c v _ (here _) _ (stay _) _ (valueGood a b c _) (x a b g c v)
  | @lam k Γ A B m _ _ ih =>
    intro r d l u x cx p
    have eq : app (value (.lam A m) τ ρ) x = value m τ (pushVal x ρ) := by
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
    have eq : value (.inst m A) τ ρ = app (value m τ ρ) (tag t) := by
      funext j z l
      unfold value; rw [mark,val,r]; rfl
    rw [eq,Transfer.substitute]
    exact ih a b g c v _ (here _) _ (stay _) _ _ p
  | @gen k Γ m B _ ih =>
    intro r d l u t p h
    have eq : app (value (.gen m) τ ρ) (tag t) = value m (pushVal t τ) ρ := by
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
    rel (tests y i) t init none start (lift (diag (Diagonal.raw N2 (mark N2 m)))) := by
  have h : big y (fixed (other N2)) (down allP) :=
    ⟨tagO,.inl rfl,fun _ => .inl trivial,fun _ _ _ => .inr (.inl rfl)⟩
  exact fundamental e p (τ := fun _ => const (other N2)) (ρ := fun _ => zero)
    ⟨0,fun _ => rfl,fun _ _ _ _ _ _ _ => rfl⟩
    ⟨0,fun _ => rfl,fun _ _ _ _ _ _ _ => rfl⟩
    (fun _ => ⟨_,rfl,Ne.symm (spare e).2.2,h⟩) (fun _ _ _ _ => cb)
    (by intro j t a; simp at a)

end F17.OffSpine.Sparse
