import FrontierResearch.OffSpine.Nested

/-! Fundamental lemma for the two levels of tests. Raw letter
environments need not be legal, but a closed tag ignores them. -/
namespace F17.OffSpine.Transfer
open Pure.Model Arrays
open Diagonal (code other val closedVal)
open Finite (mark pick)
open Pairs (big)
open Tags (cp cb bot)
open Ty (var)

theorem unbound {a d} (o : Ty.ok d a) (ξ t) : Diagonal.reads a d ξ t ↔ a = t := by
  induction a generalizing d t with
  | var i => cases t <;> simp_all [Ty.ok,Diagonal.reads,eq_comm]
  | arr a b ha hb => cases t <;> simp [Diagonal.reads,ha o.1,hb o.2]
  | all b hb => cases t <;> simp [Diagonal.reads,hb o]

theorem literal {a} (o : Ty.ok 0 a) (ξ) : Diagonal.tag a ξ = code a := by
  cases a with
  | var i => exact False.elim (Nat.not_lt_zero _ o)
  | arr a b =>
    funext x
    simp [Diagonal.tag,Diagonal.bundle,unbound o,code,Tags.point]
  | all b =>
    funext x
    simp [Diagonal.tag,Diagonal.bundle,unbound o,code,Tags.point]

theorem okN : Ty.ok 0 N := by simp [N,V,J,H,S,Ty.ok,Ty.liftAt]
theorem otherOK : Ty.ok 0 (other N) := (Diagonal.differs N).1
theorem legalO : legal (fixed (other N)) := fun _ => by simp [keys,fixed]
theorem legalN : legal (fixed N) := fun _ => by simp [keys,fixed]

variable {y : Row} {i : Ty} {w : World}
theorem allowO (e : i ∈ privateTags) (p : Pred) :
    policy y i w (const (other N)) p := by
  apply carry (w := none) (Or.inl rfl)
  exact ⟨_,rfl,Ne.symm (fresh e).2.2,legalO,.inr ⟨_,rfl⟩,
    fun h => False.elim ((Diagonal.differs N).2 (sameTag h)),
    fun _ h d => False.elim ((fresh h).2.2 (sameTag d.symm))⟩

theorem allowN (e : i ∈ privateTags) (σ) :
    policy y i w (const N) (interpret (policy y i) N σ) := by
  apply carry (w := none) (Or.inl rfl)
  exact ⟨_,rfl,Ne.symm (fresh e).2.1,legalN,.inr ⟨_,rfl⟩,
    fun _ => .inr ⟨i,e,probePass e σ _⟩,
    fun _ h d => False.elim ((fresh h).2.1 (sameTag d.symm))⟩

abbrev TEnv := Nat → Tag
abbrev MEnv := Nat → F
def tyEnv (τ : TEnv) (l : Labels) : Env := fun k => code (τ k l)
def tmEnv (ρ : MEnv) (j : Slot) (e : Env) (l : Labels) : Env := fun k => ρ k j e l
def value (m : Tm) (τ : TEnv) (ρ : MEnv) : F :=
  fun j e l => val (mark N m) (tyEnv τ l) (tmEnv ρ j e l)
def pushVal {α : Type} (x : α) (ρ : Nat → α) : Nat → α
  | 0 => x
  | k+1 => ρ k

def fits (R : Rule) (w : World) (σ : Assign) (τ : TEnv) :=
  ∀ k, R w (τ k) (σ k)
theorem allowed {τ σ} (e : i ∈ privateTags) (g : fits (policy y i) w σ τ) (a : Ty) :
    ∃ t, policy y i w t (interpret (policy y i) a σ) ∧
      ∀ l, Diagonal.tag (pick N a) (tyEnv τ l) = code (t l) := by
  by_cases v : ∃ k, a = var k
  · obtain ⟨k,rfl⟩ := v
    have h : interpret (policy y i) (var k) σ = σ k := by
      unfold interpret; simp only [rel]
    rw [h]
    exact ⟨_,g k,fun _ => rfl⟩
  rw [Finite.compound v]
  split
  · subst a; exact ⟨_,allowN e σ,fun _ => literal okN _⟩
  exact ⟨_,allowO e _,fun _ => literal otherOK _⟩

theorem joinScope {α β : Type} {f : Slot → Env → Labels → α}
    {g : Slot → Env → Labels → β} (a : bounded w f) (b : bounded w g)
    {γ : Type} (h : α → β → γ) : bounded w (fun j e l => h (f j e l) (g j e l)) := by
  obtain ⟨r,v,p⟩ := a
  obtain ⟨s,u,q⟩ := b
  refine ⟨max r s,fun e => by simp [v e,u e],?_⟩
  intro j e d l t x z
  have a := fun k (f : k ≤ max r s) =>
    show sameTo k e d ∧ sameTo k l t from
      ⟨fun i o => x i (Nat.lt_of_lt_of_le o f),fun i o => z i (Nat.lt_of_lt_of_le o f)⟩
  obtain ⟨a1,a2⟩ := a r (Nat.le_max_left _ _)
  obtain ⟨b1,b2⟩ := a s (Nat.le_max_right _ _)
  dsimp only; rw [p _ _ _ _ _ a1 a2,q _ _ _ _ _ b1 b2]

def scopedT (w : World) (τ : TEnv) := bounded w (fun _ _ l => tyEnv τ l)
def scopedM (w : World) (ρ : MEnv) := bounded w (tmEnv ρ)
theorem valueGood {τ ρ} (a : scopedT w τ) (b : scopedM w ρ)
    (h : ∀ j e l, Valid (tmEnv ρ j e l)) (m) : sound w (value m τ ρ) :=
  ⟨fun j e l => closedVal _ (fun _ => cp _) (h j e l),joinScope a b (val (mark N m))⟩

theorem pushType (τ t l) :
    tyEnv (pushVal t τ) l = push (code (t l)) (tyEnv τ l) := by
  funext k; cases k <;> rfl
theorem pushTerm (ρ x j e l) :
    tmEnv (pushVal x ρ) j e l = push (x j e l) (tmEnv ρ j e l) := by
  funext k; cases k <;> rfl
theorem scopeTag {t p} (a : policy y i w t p) : bounded w (tag t) := by
  cases w with
  | none =>
    obtain ⟨_,rfl,_⟩ := a
    exact ⟨0,fun _ => rfl,fun _ _ _ _ _ _ _ => rfl⟩
  | some q =>
    obtain ⟨_,k,g⟩ := symb a
    exact ⟨k+1,by simp,fun _ _ _ _ _ _ h => congrArg code (g _ _ (h k (Nat.lt_succ_self k)))⟩

def envMem (R σ w n) (Γ : List Ty) (ρ : MEnv) :=
  ∀ (j : Nat) a, Γ[j]? = some a → rel R a σ w n (ρ j)

theorem fundamental (e : i ∈ privateTags) {k Γ m t} (p : Has k Γ m t)
    {τ σ ρ n} (a : scopedT w τ) (b : scopedM w ρ)
    (g : fits (policy y i) w σ τ) (c : ∀ j z l, Valid (tmEnv ρ j z l))
    (v : envMem (policy y i) σ w n Γ ρ) :
    rel (policy y i) t σ w n (value m τ ρ) := by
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
    rw [eq,substitute]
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
      rw [weaken]
      exact persist d u (v _ _ p)
    · unfold scopedT; simp only [pushType]
      exact joinScope (scopeTag h) (upScope d a) push
    · intro j; cases j
      · exact h
      · exact carry d (g _)

def init : Assign := fun _ => allP
theorem atBase (e : i ∈ privateTags) {m t} (p : Has 0 [] m t) :
    rel (policy y i) t init none start (lift (diag (Diagonal.raw N (mark N m)))) := by
  have h : big y (fixed (other N)) (down allP) :=
    ⟨legalO,.inl rfl,fun _ => .inl trivial,fun _ _ _ => .inr (.inl rfl)⟩
  exact fundamental e p (τ := fun _ => const (other N)) (ρ := fun _ => zero)
    ⟨0,fun _ => rfl,fun _ _ _ _ _ _ _ => rfl⟩
    ⟨0,fun _ => rfl,fun _ _ _ _ _ _ _ => rfl⟩
    (fun _ => ⟨_,rfl,Ne.symm (fresh e).2.2,h⟩) (fun _ _ _ _ => cb)
    (by intro j t a; simp at a)

end F17.OffSpine.Transfer
