import FrontierResearch.Pure

/-!
A filter model for the sole purpose of separating variables. A token records
finitely many requirements on an argument and one observation of a result.
The ground token behaves like the arrow from no requirements to itself.
-/
namespace Pure.Model

inductive Tok where
  | ground
  | arr (us : List Tok) (a : Tok)

def dom : Tok → List Tok
  | .ground => []
  | .arr us _ => us

def cod : Tok → Tok
  | .ground => .ground
  | .arr _ a => a

/- Stronger observations entail weaker ones. -/
mutual
inductive Ent : Tok → Tok → Prop where
  | refl {a} : Ent a a
  | trans {a b c} : Ent a b → Ent b c → Ent a c
  | arrow {a b} :
      (∀ u ∈ dom a, Covers (dom b) u) → Ent (cod a) (cod b) → Ent a b
inductive Covers : List Tok → Tok → Prop where
  | intro {us u} (v : Tok) : v ∈ us → Ent v u → Covers us u
end

abbrev D := Tok → Prop
abbrev Env := Nat → D
def Closed (X : D) := ∀ ⦃a b⦄, Ent a b → X a → X b
def Valid (ρ : Env) := ∀ i, Closed (ρ i)
def hull (us : List Tok) : D := fun u => ∃ v ∈ us, Ent v u
def Fits (X : D) (us : List Tok) := ∀ u ∈ us, X u

theorem member {u us} (h : u ∈ us) : hull us u := ⟨u, h, .refl⟩

theorem closedHull (us) : Closed (hull us) := by
  rintro a b hab ⟨c, hc, h⟩
  exact ⟨c, hc, h.trans hab⟩

theorem extend {us X} (hx : Closed X) (h : Fits X us) {a} (ha : hull us a) : X a := by
  obtain ⟨c,hc,e⟩ := ha
  exact hx e (h c hc)

theorem view {a b} (h : Ent a b) : Fits (hull (dom b)) (dom a) ∧ Ent (cod a) (cod b) := by
  induction h using Ent.rec (motive_2 := fun us u _ => hull us u) with
  | refl => exact ⟨fun _ h => member h, .refl⟩
  | trans _ _ i j => exact ⟨fun u h => extend (closedHull _) j.1 (i.1 u h), i.2.trans j.2⟩
  | arrow d c hd _ => exact ⟨hd,c⟩
  | intro v m e _ => exact ⟨v,m,e⟩

def push (X : D) (ρ : Env) : Env
  | 0 => X
  | i+1 => ρ i

theorem Valid.pushD {ρ X} (h : Valid ρ) (hx : Closed X) : Valid (push X ρ)
  | 0 => hx
  | i+1 => h i

def sem : T → Env → D
  | .var i, ρ => ρ i
  | .app f x, ρ => fun a => ∃ us, sem f ρ (.arr us a) ∧ Fits (sem x ρ) us
  | .lam b, ρ => fun a => sem b (push (hull (dom a)) ρ) (cod a)

theorem mono (t : T) {ρ σ : Env} (h : ∀ i a, ρ i a → σ i a) {a} :
    sem t ρ a → sem t σ a := by
  induction t generalizing ρ σ a with
  | var i => exact h i a
  | app f x hf hx =>
    rintro ⟨us,hf',hx'⟩
    exact ⟨us, hf h hf', fun u hu => hx h (hx' u hu)⟩
  | lam b hb =>
    apply hb (ρ := push (hull (dom a)) ρ) (σ := push (hull (dom a)) σ) (a := cod a)
    intro i; cases i with
    | zero => exact fun _ e => e
    | succ i => exact h i

theorem closed (t : T) {ρ : Env} (h : Valid ρ) : Closed (sem t ρ) := by
  induction t generalizing ρ with
  | var i => exact h i
  | app f x hf _ =>
    rintro a b e ⟨us,g,z⟩
    exact ⟨us, hf h (Ent.arrow (a := .arr us a) (b := .arr us b) (fun u hu => ⟨u,hu,.refl⟩) e) g, z⟩
  | lam b hb =>
    intro a a' e g
    apply hb (h.pushD (closedHull (dom a'))) (view e).2
    refine mono b (ρ := push (hull (dom a)) ρ) ?_ g
    intro i v hv
    cases i with
    | zero => exact extend (closedHull _) (view e).1 hv
    | succ i => exact hv

/-- A successful observation needs only finitely many facts about X. -/
def FiniteAt (X : D) (p : D → Prop) :=
  p X → ∃ us, Fits X us ∧ ∀ Y, Fits Y us → p Y

theorem both {X p q} (hp : FiniteAt X p) (hq : FiniteAt X q) :
    FiniteAt X (fun Y => p Y ∧ q Y) := by
  rintro ⟨h,k⟩
  obtain ⟨u,hu,f⟩ := hp h
  obtain ⟨v,hv,g⟩ := hq k
  refine ⟨u ++ v, fun a ha => ?_, fun Y hy =>
    ⟨f Y (fun _ m => hy _ (List.mem_append_left _ m)),
     g Y (fun _ m => hy _ (List.mem_append_right _ m))⟩⟩
  exact (List.mem_append.mp ha).elim (hu a) (hv a)

theorem many {X} {p : D → D} (h : ∀ a, FiniteAt X (fun Y => p Y a)) (us) :
    FiniteAt X (fun Y => Fits (p Y) us) := by
  induction us with
  | nil => exact fun _ => ⟨[], by simp [Fits], by simp [Fits]⟩
  | cons a us ih =>
    have step (Y : D) : Fits (p Y) (a :: us) ↔ p Y a ∧ Fits (p Y) us := by simp [Fits]
    simp only [step]
    exact both (h a) ih

theorem finite (t : T) {X : D} {g : D → Env}
    (h : ∀ i a, FiniteAt X (fun Y => g Y i a)) (a : Tok) :
    FiniteAt X (fun Y => sem t (g Y) a) := by
  induction t generalizing g a with
  | var i => exact h i a
  | app f x hf hx =>
    rintro ⟨us,u,v⟩
    obtain ⟨ws,hw,k⟩ := both (hf h (.arr us a)) (many (p := fun Y => sem x (g Y)) (hx h) us) ⟨u,v⟩
    exact ⟨ws,hw,fun Y hy => ⟨us, k Y hy⟩⟩
  | lam b hb =>
    apply hb (g := fun Y => push (hull (dom a)) (g Y)) _ (cod a)
    intro i u
    cases i with
    | zero => exact fun z => ⟨[], by simp [Fits], fun _ _ => z⟩
    | succ i => exact h i u

theorem betaSem (b : T) (ρ : Env) {X : D} (hx : Closed X) (a : Tok) :
    (∃ us, sem b (push (hull us) ρ) a ∧ Fits X us) ↔ sem b (push X ρ) a := by
  constructor
  · rintro ⟨us,g,h⟩
    refine mono b ?_ g
    intro i u z
    cases i with
    | zero => exact extend hx h z
    | succ i => exact z
  · intro e
    have k (i u) : FiniteAt X (fun Y => push Y ρ i u) := by
      cases i with
      | zero => exact fun z => ⟨[u], by simpa [Fits, push] using z, fun _ h => h u (by simp)⟩
      | succ i => exact fun z => ⟨[], by simp [Fits], fun _ _ => z⟩
    obtain ⟨us,h,g⟩ := finite b (g := fun Y => push Y ρ) k a e
    exact ⟨us,g _ (fun _ m => member m),h⟩

theorem etaSem {X : D} (hx : Closed X) (a : Tok) :
    (∃ us, X (.arr us (cod a)) ∧ Fits (hull (dom a)) us) ↔ X a := by
  constructor
  · rintro ⟨us,h,k⟩
    apply hx _ h
    refine Ent.arrow (a := .arr us (cod a)) (b := a) ?_ .refl
    intro u m
    obtain ⟨v,hv,e⟩ := k u m
    exact ⟨v,hv,e⟩
  · intro h
    exact ⟨dom a, hx (Ent.arrow (a := a) (b := .arr (dom a) (cod a)) (fun u m => ⟨u,m,.refl⟩) .refl) h, fun _ m => member m⟩

/-- Insert a value at index k, moving the former slots up by one. -/
def insert (k : Nat) (X : D) (ρ : Env) : Env := fun i =>
  if i < k then ρ i else if i = k then X else ρ (i-1)

theorem insert_zero (X ρ) : insert 0 X ρ = push X ρ := by
  funext i; cases i <;> rfl

theorem insert_next (k X Y ρ) :
    insert (k+1) X (push Y ρ) = push Y (insert k X ρ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [insert, Nat.succ_lt_succ_iff, Nat.succ.injEq, push, Nat.add_sub_cancel]
    split
    · rfl
    · split
      · rfl
      · cases i with
        | zero => omega
        | succ => rfl

theorem shiftSem (t : T) (k X ρ) :
    sem (shiftAt k t) (insert k X ρ) = sem t ρ := by
  induction t generalizing k ρ with
  | var i =>
    simp only [shiftAt]
    split
    · have h : ¬ i+1 < k := by omega
      have g : i+1 ≠ k := by omega
      simp [sem,insert,h,g]
    · have h : i < k := by omega
      simp [sem,insert,h]
  | app f x hf hx => simp only [shiftAt,sem,hf,hx]
  | lam b hb =>
    funext a
    simp only [shiftAt,sem,← insert_next,hb]

theorem shift0 (t X ρ) : sem (shift t) (push X ρ) = sem t ρ := by
  rw [← insert_zero, shift, shiftSem]

theorem substSem (t u : T) (k ρ) :
    sem (substAt k u t) ρ = sem t (insert k (sem u ρ) ρ) := by
  induction t generalizing k ρ u with
  | var i => simp only [substAt,sem,insert]; split <;> first | rfl | (split <;> rfl)
  | app f x hf hx => simp only [substAt,sem,hf,hx]
  | lam b hb =>
    funext a
    simp only [substAt,sem,hb,shift0,insert_next]

theorem sound {t u : T} (e : Conv t u) {ρ} (h : Valid ρ) : sem t ρ = sem u ρ := by
  induction e generalizing ρ with
  | refl => rfl
  | symm _ ih => exact (ih h).symm
  | trans _ _ ih ij => exact (ih h).trans (ij h)
  | app _ _ ih ij => simp only [sem, ih h, ij h]
  | lam _ ih =>
    funext a
    exact congrFun (ih (h.pushD (closedHull (dom a)))) (cod a)
  | beta b x =>
    rw [subst0, substSem, insert_zero]
    funext a
    exact propext (betaSem b ρ (closed x h) a)
  | eta f =>
    funext a
    simp only [sem, shift0]
    exact propext (etaSem (closed f h) a)

theorem distinct : ¬ Conv (.var 0) (.var 1) := by
  let ρ : Env := fun i _ => i = 0
  have valid : Valid ρ := fun _ _ _ _ h => h
  intro e
  have zero : sem (.var 0) ρ .ground := rfl
  rw [sound e valid] at zero
  exact Nat.one_ne_zero zero

end Pure.Model
