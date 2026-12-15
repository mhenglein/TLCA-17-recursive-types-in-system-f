# evidence/Exact.lean · conditional review input

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
/- Church-style System F. The two sorts of indices are independent. -/
namespace F17

inductive Ty where
  | var (i : Nat)
  | arr (a b : Ty)
  | all (b : Ty)
  deriving DecidableEq, Repr

namespace Ty
def ok (n : Nat) : Ty → Prop
  | var i => i < n
  | arr a b => a.ok n ∧ b.ok n
  | all b => b.ok (n+1)

def liftAt (k : Nat) : Ty → Ty
  | var i => var (if i < k then i else i+1)
  | arr a b => arr (a.liftAt k) (b.liftAt k)
  | all b => all (b.liftAt (k+1))

def put (k : Nat) (u : Ty) : Ty → Ty
  | var i => if i < k then var i else if i = k then u else var (i-1)
  | arr a b => arr (put k u a) (put k u b)
  | all b => all (put (k+1) (u.liftAt 0) b)

@[simp] theorem cancel (t u : Ty) (k : Nat) :
    put k u (t.liftAt k) = t := by
  induction t generalizing k u with
  | var i =>
    by_cases h : i < k
    · simp [liftAt, put, h]
    · have a : ¬ i+1 < k := by omega
      have b : i+1 ≠ k := by omega
      simp [liftAt, put, h, a, b]
  | arr a b ha hb => simp [liftAt, put, ha, hb]
  | all b hb => simp [liftAt, put, hb]
end Ty

inductive Tm where
  | var (i : Nat)
  | app (f x : Tm)
  | lam (a : Ty) (b : Tm)
  | inst (f : Tm) (a : Ty)
  | gen (b : Tm)
  deriving DecidableEq, Repr

namespace Tm

def liftTy (k : Nat) : Tm → Tm
  | var i => var i
  | app f x => app (f.liftTy k) (x.liftTy k)
  | lam a b => lam (a.liftAt k) (b.liftTy k)
  | inst f a => inst (f.liftTy k) (a.liftAt k)
  | gen b => gen (b.liftTy (k+1))

def putTy (k : Nat) (u : Ty) : Tm → Tm
  | var i => var i
  | app f x => app (f.putTy k u) (x.putTy k u)
  | lam a b => lam (Ty.put k u a) (b.putTy k u)
  | inst f a => inst (f.putTy k u) (Ty.put k u a)
  | gen b => gen (b.putTy (k+1) (u.liftAt 0))

def liftAt (k : Nat) : Tm → Tm
  | var i => var (if i < k then i else i+1)
  | app f x => app (f.liftAt k) (x.liftAt k)
  | lam a b => lam a (b.liftAt (k+1))
  | inst f a => inst (f.liftAt k) a
  | gen b => gen (b.liftAt k)

def put (k : Nat) (u : Tm) : Tm → Tm
  | var i => if i < k then var i else if i = k then u else var (i-1)
  | app f x => app (put k u f) (put k u x)
  | lam a b => lam a (put (k+1) (u.liftAt 0) b)
  | inst f a => inst (put k u f) a
  | gen b => gen (put k (u.liftTy 0) b)

def bound (k : Nat) : Tm → Prop
  | var i => i < k
  | app f x => f.bound k ∧ x.bound k
  | lam _ b => b.bound (k+1)
  | inst f _ => f.bound k
  | gen b => b.bound k

theorem untouched {t : Tm} {k : Nat} (h : t.bound k) (u : Tm) :
    put k u t = t := by
  induction t generalizing k u with
  | var i => exact if_pos h
  | app f x hf hx => rw [put, hf h.1, hx h.2]
  | lam a b hb => rw [put, hb h]
  | inst f a hf => rw [put, hf h]
  | gen b hb => rw [put, hb h]
end Tm

/-- Type context length n and most recent term hypothesis first.
    The gen rule weakens every assumption across the new type binder. -/
inductive Has : Nat → List Ty → Tm → Ty → Prop where
  | var {n} {Γ : List Ty} {i : Nat} {a} : Γ[i]? = some a → Has n Γ (.var i) a
  | app {n Γ f x a b} : Has n Γ f (.arr a b) → Has n Γ x a → Has n Γ (.app f x) b
  | lam {n Γ a b t} : Ty.ok n a → Has n (a :: Γ) t b → Has n Γ (.lam a t) (.arr a b)
  | inst {n Γ f a b} : Has n Γ f (.all b) → Ty.ok n a →
      Has n Γ (.inst f a) (Ty.put 0 a b)
  | gen {n Γ t b} : Has (n+1) (Γ.map (Ty.liftAt 0)) t b → Has n Γ (.gen t) (.all b)

theorem Has.bound {n Γ t a} (h : Has n Γ t a) : t.bound Γ.length := by
  induction h with
  | var h => exact List.getElem?_eq_some_iff.mp h |>.choose
  | app _ _ hf hx => exact ⟨hf, hx⟩
  | lam _ _ hb => exact hb
  | inst _ _ hf => exact hf
  | gen _ hb => rw [List.length_map] at hb; exact hb

/-- A raw conversion relation. Typing is required of the proposed maps
    separately. No semantic equality rule is present. -/
inductive Conv : Tm → Tm → Prop where
  | refl {x} : Conv x x
  | symm {x y} : Conv x y → Conv y x
  | trans {x y z} : Conv x y → Conv y z → Conv x z
  | app {f g x y} : Conv f g → Conv x y → Conv (.app f x) (.app g y)
  | lam (a) {x y} : Conv x y → Conv (.lam a x) (.lam a y)
  | gen {x y} : Conv x y → Conv (.gen x) (.gen y)
  | inst (a) {x y} : Conv x y → Conv (.inst x a) (.inst y a)
  | beta (a b u) : Conv (.app (.lam a b) u) (Tm.put 0 u b)
  | betaTy (b a) : Conv (.inst (.gen b) a) (b.putTy 0 a)
  | eta (a f) : Conv (.lam a (.app (f.liftAt 0) (.var 0))) f
  | etaTy (f) : Conv (.gen (.inst (f.liftTy 0) (.var 0))) f

theorem Conv.replace {f g : Tm} (h : Conv f g) (a : Ty) (u : Tm) :
    Conv (Tm.put 0 u f) (Tm.put 0 u g) :=
  (Conv.beta a f u).symm.trans ((Conv.app (.lam a h) .refl).trans (.beta a g u))

end F17
/-!
# Untyped βη separation

This file uses ordinary de Bruijn indices.  `shift` raises free indices by one,
and `subst0` replaces the outermost variable, lowering indices above it.
-/

namespace Pure

inductive T where
  | var (n : Nat)
  | app (f a : T)
  | lam (b : T)
deriving Repr, DecidableEq

open T

def shiftAt (cutoff : Nat) : T → T
  | var n => if cutoff ≤ n then var (n + 1) else var n
  | app f a => app (shiftAt cutoff f) (shiftAt cutoff a)
  | lam b => lam (shiftAt (cutoff + 1) b)

def shift (t : T) : T := shiftAt 0 t

def substAt (cutoff : Nat) (arg : T) : T → T
  | var n =>
      if n < cutoff then var n
      else if n = cutoff then arg
      else var (n - 1)
  | app f a => app (substAt cutoff arg f) (substAt cutoff arg a)
  | lam b => lam (substAt (cutoff + 1) (shift arg) b)

def subst0 (body arg : T) : T := substAt 0 arg body

inductive Conv : T → T → Prop where
  | refl (t : T) : Conv t t
  | symm {t u : T} : Conv t u → Conv u t
  | trans {t u v : T} : Conv t u → Conv u v → Conv t v
  | app {f f' a a' : T} : Conv f f' → Conv a a' → Conv (app f a) (app f' a')
  | lam {b b' : T} : Conv b b' → Conv (lam b) (lam b')
  | beta (body arg : T) : Conv (app (lam body) arg) (subst0 body arg)
  | eta (f : T) : Conv (lam (app (shift f) (var 0))) f

end Pure

/-!
A filter model for the sole purpose of separating variables. A token records
finitely many requirements on an argument and one observation of a result.
The ground token behaves like the arrow from no requirements to itself.
-/
namespace Pure.Model

inductive Tok where
  | ground
  | key (h n : Nat)
  | see (i : Nat) (a : Tok)
  | arr (us : List Tok) (a : Tok)

def dom : Tok → List Tok
  | .ground | .key .. | .see .. => []
  | .arr us _ => us

def cod : Tok → Tok
  | .ground => .ground
  | .key h n => .key h (n+1)
  | .see i a => .see (i+1) a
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

/-! Two environments, one for type tags and one for term arguments.
A nonvariable type always has the default tag. -/
namespace F17.Tags
open Pure.Model

def bot : D := fun _ => False
theorem cb : Closed bot := fun _ _ _ h => h

def ap (f x : D) : D := fun a => ∃ us, f (.arr us a) ∧ Fits x us
def absD (f : D → D) : D := fun a => f (hull (dom a)) (cod a)
def tag : Ty → Env → D
  | .var i, ξ => ξ i
  | _, _ => bot

def val : Tm → Env → Env → D
  | .var i, _, ρ => ρ i
  | .app f x, ξ, ρ => ap (val f ξ ρ) (val x ξ ρ)
  | .inst f t, ξ, ρ => ap (val f ξ ρ) (tag t ξ)
  | .lam _ b, ξ, ρ => absD (fun X => val b ξ (push X ρ))
  | .gen b, ξ, ρ => absD (fun X => val b (push X ξ) ρ)

def Fin (f : D → D) := ∀ X a, FiniteAt X (fun Y => f Y a)
def Family (g : D → Env) := ∀ i, Fin (fun X => g X i)

theorem constFin (x : D) : Fin (fun _ => x) :=
  fun _ _ e => ⟨[], by simp [Fits], fun _ _ => e⟩

theorem fixed (ξ : Env) : Family (fun _ => ξ) := fun _ => constFin _

theorem change (ξ : Env) : Family (fun X => push X ξ)
  | 0 => fun _ a e => ⟨[a], by simpa [Fits,push] using e, fun _ h => h a (by simp)⟩
  | i+1 => constFin (ξ i)

theorem Family.ext {g : D → Env} (h : Family g) (x) : Family (fun Y => push x (g Y))
  | 0 => constFin x
  | i+1 => h i

theorem finAp {f x : D → D} (hf : Fin f) (hx : Fin x) : Fin (fun Y => ap (f Y) (x Y)) := by
  rintro X a ⟨us,h,k⟩
  obtain ⟨ws,hw,s⟩ := both (hf X (.arr us a)) (many (p := x) (hx X) us) ⟨h,k⟩
  exact ⟨ws,hw,fun Y hy => ⟨us,s Y hy⟩⟩

theorem finVal (m : Tm) {g r} (hg : Family g) (hr : Family r) :
    Fin (fun X => val m (g X) (r X)) := by
  induction m generalizing g r with
  | var i => exact hr i
  | app f x hf hx => exact finAp (hf hg hr) (hx hg hr)
  | inst f t hf =>
    refine finAp (hf hg hr) (x := fun Y => tag t (g Y)) ?_
    cases t with
    | var i => exact hg i
    | _ => exact constFin bot
  | lam _ b hb => exact fun X a => hb hg (hr.ext (hull (dom a))) X (cod a)
  | gen b hb => exact fun X a => hb (hg.ext (hull (dom a))) hr X (cod a)

theorem Fin.mono {f} (h : Fin f) {x y : D} (le : ∀ a, x a → y a) {a} (hx : f x a) : f y a := by
  obtain ⟨us,k,s⟩ := h x a hx
  exact s y (fun u m => le u (k u m))

theorem closedAp {f : D} (h : Closed f) (x) : Closed (ap f x) := by
  rintro a b e ⟨us,g,z⟩
  exact ⟨us,h (Ent.arrow (a := .arr us a) (b := .arr us b) (fun u m => ⟨u,m,.refl⟩) e) g,z⟩

theorem closedAbs {f : D → D} (h : Fin f) (k : ∀ x, Closed x → Closed (f x)) :
    Closed (absD f) := by
  intro a b e ha
  apply k _ (closedHull (dom b)) (view e).2
  exact h.mono (x := hull (dom a)) (fun _ m => extend (closedHull _) (view e).1 m) ha

theorem closedVal (m : Tm) {ξ ρ} (g : Valid ξ) (r : Valid ρ) : Closed (val m ξ ρ) := by
  induction m generalizing ξ ρ with
  | var i => exact r i
  | app f x hf _ | inst f x hf => exact closedAp (hf g r) _
  | lam _ b hb => exact closedAbs (finVal b (fixed ξ) (change ρ)) (fun _ h => hb g (r.pushD h))
  | gen b hb => exact closedAbs (finVal b (change ξ) (fixed ρ)) (fun _ h => hb (g.pushD h) r)

theorem eval {f : D → D} (hf : Fin f) {x} (hx : Closed x) : ap (absD f) x = f x := by
  funext a
  apply propext
  constructor
  · rintro ⟨us,k,h⟩
    exact hf.mono (x := hull us) (fun _ m => extend hx h m) k
  · intro h
    obtain ⟨us,k,s⟩ := hf x a h
    exact ⟨us,s _ (fun _ m => member m),k⟩

theorem eta {x} (h : Closed x) : absD (ap x) = x :=
  funext fun a => propext (etaSem h a)

end F17.Tags

namespace F17.Tags
open Pure.Model

theorem tagUp (t : Ty) (k x ξ) : tag (t.liftAt k) (insert k x ξ) = tag t ξ := by
  cases t with
  | var i =>
    simp only [Ty.liftAt,tag,Pure.Model.insert]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | _ => rfl

theorem tagPut (t u : Ty) (k ξ) : tag (Ty.put k u t) ξ = tag t (insert k (tag u ξ) ξ) := by
  cases t with
  | var i =>
    by_cases h : i < k
    · simp [Ty.put,tag,Pure.Model.insert,h]
    · by_cases e : i = k
      · subst i; simp [Ty.put,tag,Pure.Model.insert]
      · simp [Ty.put,tag,Pure.Model.insert,h,e]
  | _ => rfl

theorem upTm (t : Tm) (k x ξ ρ) : val (t.liftAt k) ξ (insert k x ρ) = val t ξ ρ := by
  induction t generalizing k ξ ρ with
  | var i => exact tagUp (.var i) k x ρ
  | _ => simp only [Tm.liftAt, val, ← insert_next, *]

theorem upTy (t : Tm) (k x ξ ρ) : val (t.liftTy k) (insert k x ξ) ρ = val t ξ ρ := by
  induction t generalizing k ξ ρ with
  | var i => rfl
  | _ => simp only [Tm.liftTy,val,← insert_next,tagUp, *]

theorem subTm (t u : Tm) (k ξ ρ) :
    val (Tm.put k u t) ξ ρ = val t ξ (insert k (val u ξ ρ) ρ) := by
  induction t generalizing u k ξ ρ with
  | var i => simp only [Tm.put,val,Pure.Model.insert]; split <;> first | rfl | (split <;> rfl)
  | app f x hf hx => simp only [Tm.put,val,hf,hx]
  | inst f a hf => simp only [Tm.put,val,hf]
  | lam a b hb =>
    simp only [Tm.put,val,hb,insert_next]
    exact congrArg absD (funext fun x => by rw [← insert_zero x ρ, upTm])
  | gen b hb =>
    simp only [Tm.put,val,hb]
    exact congrArg absD (funext fun x => by rw [← insert_zero x ξ, upTy])

theorem subTy (t : Tm) (u : Ty) (k ξ ρ) :
    val (t.putTy k u) ξ ρ = val t (insert k (tag u ξ) ξ) ρ := by
  induction t generalizing u k ξ ρ with
  | gen b hb =>
    simp only [Tm.putTy,val,hb,insert_next]
    exact congrArg absD (funext fun x => by rw [← insert_zero x ξ, tagUp])
  | _ => simp only [Tm.putTy,val,tagPut, *]

theorem closedTag (t : Ty) {ξ} (h : Valid ξ) : Closed (tag t ξ) := by
  cases t with
  | var i => exact h i
  | _ => exact cb

theorem absEq {f g : D → D} (h : ∀ x, Closed x → f x = g x) : absD f = absD g :=
  funext fun a => congrFun (h _ (closedHull (dom a))) (cod a)

/-- No typing premise on the environment of the open equation. -/
theorem sound {t u} (e : Conv t u) {ξ ρ} (g : Valid ξ) (r : Valid ρ) :
    val t ξ ρ = val u ξ ρ := by
  induction e generalizing ξ ρ with
  | refl => rfl
  | symm _ ih => exact (ih g r).symm
  | trans _ _ ih ij => exact (ih g r).trans (ij g r)
  | app _ _ ih ij => simp only [val, ih g r, ij g r]
  | lam _ _ ih => exact absEq (fun _ h => ih g (r.pushD h))
  | gen _ ih => exact absEq (fun _ h => ih (g.pushD h) r)
  | inst a _ ih => exact congrArg (fun f => ap f (tag a ξ)) (ih g r)
  | beta a b u =>
    rw [subTm,insert_zero]
    exact eval (finVal b (fixed ξ) (change ρ)) (closedVal u g r)
  | betaTy b a =>
    rw [subTy,insert_zero]
    exact eval (finVal b (change ξ) (fixed ρ)) (closedTag a g)
  | eta a f =>
    simp only [val, ← insert_zero, upTm]
    exact eta (closedVal f g r)
  | etaTy f =>
    simp only [val, ← insert_zero, upTy]
    exact eta (closedVal f g r)

end F17.Tags
open F17
namespace FirstPass
-- rx i a is atomic for type checking. Its saved operand a is immutable.
inductive A where
  | idx (i : Nat)
  | ext (x : Nat)
  | rx (i : Nat) (a : A)
  | arr (s t : A)
  | all (t : A)

def ok (k : Nat) : A → Prop
  | .idx i => i < k
  | .arr s t => ok k s ∧ ok k t
  | .all t => ok (k+1) t
  | .rx _ a => ok 0 a
  | _ => True

def plug (k : Nat) (a : A) : A → A
  | .idx i => if i = k then a else .idx i
  | .arr s t => .arr (plug k a s) (plug k a t)
  | .all t => .all (plug (k+1) a t)
  | t => t

theorem fixed {t : A} {k : Nat} (h : ok k t) (a : A) (j : Nat) (hj : k ≤ j) :
    plug j a t = t := by
  induction t generalizing j k with
  | idx n => simp [ok] at h; simp [plug, show n ≠ j by omega]
  | arr s t l r => simp [ok] at h; simp [plug, l h.1 _ hj, r h.2 _ hj]
  | all b t => simp [plug, t h (j+1) (by omega)]
  | _ => rfl

abbrev Env := Nat → A
def add {Z : Type} (s : Nat → Z) (a : Z) : Nat → Z
  | 0 => a
  | i+1 => s i

def read (s : Env) (k : Nat) : Ty → A
  | .var i => if i < k then .idx i else s (i-k)
  | .arr u v => .arr (read s k u) (read s k v)
  | .all v => .all (read s (k+1) v)

abbrev at0 (s : Env) := read s 0
abbrev Safe (s : Env) := ∀ i, ok 0 (s i)
variable {s t : Env}
theorem push (h : Safe s) {a} (u : ok 0 a) : Safe (add s a) := by
  intro i
  cases i with
  | zero => exact u
  | succ i => exact h i

theorem mono {a : A} {i j} (o : ok i a) (ij : i ≤ j) : ok j a := by
  induction a generalizing i j with
  | idx k => exact Nat.lt_of_lt_of_le o ij
  | arr x y l r => exact ⟨l o.1 ij,r o.2 ij⟩
  | all _ ih => exact ih o (Nat.succ_le_succ ij)
  | _ => exact o

theorem well (h : Safe s) (k : Nat) (a : Ty) : ok k (read s k a) := by
  induction a generalizing k with
  | var i =>
    simp only [read]
    split
    · assumption
    · exact mono (h _) (Nat.zero_le k)
  | arr _ _ l r => exact ⟨l k,r k⟩
  | all _ ih => exact ih (k+1)

theorem openRead (h : Safe s) (a : A) (k : Nat) (d : Ty) :
    plug k a (read s (k+1) d) = read (add s a) k d := by
  induction d generalizing k with
  | arr x y l r => simp [read, plug, l, r]
  | all x ih => simp [read, plug, ih]
  | var i =>
    by_cases e : i < k
    · simp [read, plug, e, show i < k+1 by omega, show i ≠ k by omega]
    by_cases f : i = k
    · subst i; simp [read, plug, add]
    · have d : i-k = (i-(k+1))+1 := by omega
      simp only [read, if_neg e, if_neg (show ¬i < k+1 by omega), d, add]
      exact fixed (h _) a k (Nat.zero_le _)

theorem liftRead (s : Env) (a : A) (k : Nat) (d : Ty) :
    read (add s a) k (d.liftAt k) = read s k d := by
  induction d generalizing k with
  | arr _ _ l r => simp [read, Ty.liftAt,l,r]
  | all _ ih => simp [read,Ty.liftAt,ih]
  | var i =>
    by_cases h : i < k
    · simp [read,Ty.liftAt,h]
    · have l : i+1-k = i-k+1 := by omega
      simp [read,Ty.liftAt,h,show ¬ i+1 < k by omega,l,add]

def lifts (j k : Nat) : Ty → Ty
  | .var i => .var (if i < j then i else i+k)
  | .arr a b => .arr (lifts j k a) (lifts j k b)
  | .all b => .all (lifts (j+1) k b)

theorem zero (j) (a : Ty) : lifts j 0 a = a := by
  induction a generalizing j <;> simp_all [lifts]

theorem succ (j k) (a : Ty) : (lifts j k a).liftAt j = lifts j (k+1) a := by
  induction a generalizing j with
  | var i =>
    by_cases h : i < j
    · simp [lifts,Ty.liftAt,h]
    · simp [lifts,Ty.liftAt,h,show ¬ i+k < j by omega,Nat.add_assoc]
  | _ => simp_all [lifts,Ty.liftAt]

theorem lifted (s : Env) (j k) (a : Ty) :
    read s (j+k) (lifts j k a) = read s j a := by
  induction a generalizing j with
  | var i =>
    by_cases h : i < j
    · simp [read,lifts,h,show i < j+k by omega]
    · simp [read,lifts,h,show i+k-(j+k)=i-j by omega]
  | arr _ _ l r => simp [read,lifts,l,r]
  | all _ ih => simp [read,lifts,show j+k+1=j+1+k by omega,ih]

theorem substRead (s : Env) (u : Ty) (k) (d : Ty) :
    read s k (Ty.put k (lifts 0 k u) d) = read (add s (at0 s u)) k d := by
  induction d generalizing k with
  | var i =>
    by_cases h : i < k
    · simp [Ty.put,read,h]
    by_cases e : i = k
    · subst i; simpa [Ty.put,read,add,at0] using lifted s 0 k u
    · simp only [Ty.put,read,if_neg h,if_neg e,if_neg (show ¬ i-1 < k by omega),
        show i-k=i-1-k+1 by omega,add]
  | arr _ _ l r => simp [Ty.put,read,l,r]
  | all _ ih => simp [Ty.put,read,succ,ih]

theorem instRead (s : Env) (u d : Ty) :
    at0 s (Ty.put 0 u d) = at0 (add s (at0 s u)) d := by
  simpa [zero,at0] using substRead s u 0 d

inductive Pair : A → A → Prop where
  | eq {a} : Pair a a
  | left {a i} : Pair (.rx i a) a
  | right {a i} : Pair a (.rx i a)

def Good (s t : Env) := Safe s ∧ Safe t ∧ ∀ i, Pair (s i) (t i)
theorem swap {a b} (p : Pair a b) : Pair b a := by
  cases p with
  | eq => exact .eq
  | left => exact .right
  | right => exact .left

theorem rev (g : Good s t) : Good t s :=
  ⟨g.2.1,g.1,fun i => swap (g.2.2 i)⟩

theorem grow (g : Good s t) {a} (h : ok 0 a) (i) :
    Good (add s (.rx i a)) (add t a) := by
  refine ⟨push g.1 h,push g.2.1 h,fun x => ?_⟩
  cases x with
  | zero => exact .left
  | succ x => exact g.2.2 x

inductive V where
  | ref (i : Nat) (a : A)
  | code (m : Tm) (s : Env) (e : Nat → V)
  | gate (d : Ty) (s t : Env) (x : V)

inductive W : V → A → Prop where
  | ref {i a} : ok 0 a → W (.ref i a) a
  | code {n g m d s e} : Has n g m d → Safe s →
      (∀ i a, g[i]? = some a → W (e i) (at0 s a)) → W (.code m s e) (at0 s d)
  | gate {d s t v} : Good s t → W v (at0 s d) → W (.gate d s t v) (at0 t d)

inductive F where
  | arg (x : V)
  | inst (a : A)
  | up (i : Nat)
  | down (i : Nat)
abbrev Fs := List F

def atom : A → Prop
  | .ext _ => True
  | .rx _ a => atom a
  | _ => False

-- A suffix of unmatched introductions is allowed only at a final atom.
inductive EndAt : A → Fs → Prop where
  | done {a} : atom a → EndAt a []
  | up {a i l} : EndAt (.rx i a) l → EndAt a (.up i :: l)

theorem terminal {a l} (e : EndAt a l) : atom a := by
  induction e with
  | done h => exact h
  | up _ ih => exact ih

inductive Fit : A → Fs → Prop where
  | stop {a l} : EndAt a l → Fit a l
  | down {a i l} : Fit a l → Fit (.rx i a) (.down i :: l)
  | app {a b x l} : W x a → Fit b l → Fit (.arr a b) (.arg x :: l)
  | inst {d a l} : ok 0 a → Fit (plug 0 a d) l → Fit (.all d) (.inst a :: l)

inductive Turn : A → A → Fs → Fs → Prop where
  | keep {a l} : Turn a a l l
  | down {a i l} : Turn (.rx i a) a l (.down i :: l)
  | cancel {a i l} : Turn a (.rx i a) (.down i :: l) l
  | up {a i l} : EndAt (.rx i a) l → Turn a (.rx i a) l (.up i :: l)

theorem turn {a b l} (p : Pair a b) (h : Fit b l) :
    ∃ u, Turn a b l u ∧ Fit a u := by
  cases p with
  | eq => exact ⟨_, .keep,h⟩
  | left => exact ⟨_, .down,.down h⟩
  | right =>
    cases h with
    | stop h => exact ⟨_,.up h,.stop (.up h)⟩
    | down h => exact ⟨_,.cancel,h⟩

inductive Jump : Ty → Env → Env → Nat → Fs → Nat → Fs → Prop where
  | done {i s t n l u} : Turn (s i) (t i) l u → Jump (.var i) s t n l n u
  | arr {a d s t n l j u x} : Jump d s t n l j u →
      Jump (.arr a d) s t n (.arg x :: l) j (.arg (.gate a t s x) :: u)
  | all {d s t n l j u a} : Jump d (add s (.rx n a)) (add t a) (n+1) l j u →
      Jump (.all d) s t n (.inst a :: l) j (.inst (.rx n a) :: u)

theorem cross (d : Ty) (g : Good s t) (n) {l} (f : Fit (at0 t d) l) :
    ∃ j u, Jump d s t n l j u ∧ Fit (at0 s d) u := by
  induction d generalizing s t n l with
  | var i =>
    simp only [at0,read,Nat.not_lt_zero,if_false,Nat.sub_zero] at f ⊢
    obtain ⟨u,h,r⟩ := turn (g.2.2 i) f
    exact ⟨_,u,.done h,r⟩
  | arr a d _ ih =>
    cases f with
    | stop e => exact False.elim (terminal e)
    | app w r =>
      obtain ⟨j,u,o,b⟩ := ih g n r
      exact ⟨j,_,.arr o,.app (.gate (rev g) w) b⟩
  | all d ih =>
    cases f with
    | stop e => exact False.elim (terminal e)
    | @inst _ a _ h r =>
      rw [openRead g.2.1] at r
      obtain ⟨j,u,o,b⟩ := ih (grow g h n) (n+1) r
      refine ⟨j,_,.all o,.inst h ?_⟩
      rw [openRead g.1]
      exact b

-- Expand every saved type all the way down. Keep the ordinary type
-- environment and the entire type operand of every pending application.
def full : A → A
  | .rx _ a => full a
  | .all b => .all (full b)
  | .arr a b => .arr (full a) (full b)
  | a => a
def showEnv (s : Env) : Env := fun i => full (s i)

theorem pushEnv (s : Env) (a : A) :
    showEnv (add s a) = add (showEnv s) (full a) := by
  funext i; cases i <;> rfl

theorem fullRead (s : Env) (k) (d : Ty) :
    full (read s k d) = read (showEnv s) k d := by
  induction d generalizing k with
  | var i => simp only [read]; split <;> rfl
  | _ => simp_all [read, full]
inductive P where
  | ref (i : Nat)
  | code (m : Tm) (s : Env) (e : Nat → P)
inductive Q where
  | arg (x : P)
  | inst (a : A)
abbrev Qs := List Q

def erase : V → P
  | .ref i _ => .ref i
  | .code m s e => .code m (showEnv s) (fun i => erase (e i))
  | .gate _ _ _ x => erase x

def drop : Fs → Qs
  | [] => []
  | .arg x :: l => .arg (erase x) :: drop l
  | .inst a :: l => .inst (full a) :: drop l
  | .up _ :: l | .down _ :: l => drop l

def tick : P → Qs → Option (P × Qs)
  | .code (.var i) _ e, l => some (e i, l)
  | .code (.app f x) s e, l => some (.code f s e, .arg (.code x s e)::l)
  | .code (.lam _ b) s e, .arg x::l => some (.code b s (add e x), l)
  | .code (.inst f a) s e, l => some (.code f s e, .inst (at0 s a)::l)
  | .code (.gen b) s e, .inst a :: l => some (.code b (add s a) e, l)
  | _, _ => none

inductive Hit : P → Qs → Nat → Qs → Prop where
  | done {i l} : Hit (.ref i) l i l
  | more {v l x u i z} : tick v l = some (x,u) → Hit x u i z → Hit v l i z

inductive Local : V → Fs → V → Fs → Prop where
  | fetch {i s e l} : Local (.code (.var i) s e) l (e i) l
  | app {f x s e l} : Local (.code (.app f x) s e) l
      (.code f s e) (.arg (.code x s e) :: l)
  | lam {a b s e x l} : Local (.code (.lam a b) s e) (.arg x :: l) (.code b s (add e x)) l
  | inst {f a s e l} : Local (.code (.inst f a) s e) l
      (.code f s e) (.inst (at0 s a) :: l)
  | gen {b s e a l} : Local (.code (.gen b) s e) (.inst a :: l) (.code b (add s a) e) l

theorem eraseStep {v l x u} (h : Local v l x u) :
    tick (erase v) (drop l) = some (erase x,drop u) := by
  cases h with
  | @lam a b s e x l =>
    have same : (fun i => erase (add e x i)) = add (fun i => erase (e i)) (erase x) := by
      funext i; cases i <;> rfl
    simp [tick,erase,drop,same]
  | inst => simp [erase,tick,drop,at0,fullRead]
  | gen => simp [erase,tick,drop,pushEnv]
  | _ => rfl

theorem eraseTurn {a b l u} (h : Turn a b l u) : drop l = drop u := by
  cases h <;> rfl

theorem eraseJump {d n l j u} (h : Jump d s t n l j u) : drop l = drop u := by
  induction h with
  | done h => exact eraseTurn h
  | _ => simp_all [erase,drop,full]

def Ready (v : V) (l : Fs) := ∃ a, W v a ∧ Fit a l
theorem advance {m s e l} (h : Ready (.code m s e) l) :
    ∃ v u, Local (.code m s e) l v u ∧ Ready v u := by
  obtain ⟨a,w,f⟩ := h
  cases w with
  | @code n g m d s e p o env =>
    cases p with
    | var p => exact ⟨_,_,.fetch,_,env _ _ p,f⟩
    | app fn x => exact ⟨_,_,.app,_,.code fn o env,.app (.code x o env) f⟩
    | @inst _ _ _ a b fn _ =>
      rw [instRead, at0, ← openRead o] at f
      exact ⟨_,_,.inst,_,.code fn o env,.inst (well o 0 a) f⟩
    | lam _ body =>
      cases f with
      | stop q => exact False.elim (terminal q)
      | app w f =>
        refine ⟨_,_,.lam,_,.code body o ?_,f⟩
        intro i a h
        cases i with
        | zero => simp at h; subst a; exact w
        | succ i => exact env i a h
    | gen body =>
      cases f with
      | stop q => exact False.elim (terminal q)
      | @inst _ a _ good f =>
        rw [openRead o] at f
        refine ⟨_,_,.gen,_,.code body (push o good) ?_,f⟩
        intro i b h
        rw [List.getElem?_map] at h
        cases eq : g[i]? with
        | none => simp [eq] at h
        | some t =>
          simp [eq] at h
          subst b
          rw [at0,liftRead]
          exact env i t eq

-- Exec records only steps taken at typed states. The fourth
-- argument is the next unused reception number after the run.
inductive Exec : V → Fs → Nat → Nat → V → Fs → Prop where
  | done {v l n} : Ready v l → Exec v l n n v l
  | step {v l n x u j z f} : Ready v l → Local v l x u → Exec x u n j z f → Exec v l n j z f
  | gate {d s t x l n j u k z f} : Ready (.gate d s t x) l →
      Jump d s t n l j u → Exec x u j k z f → Exec (.gate d s t x) l n k z f

theorem compose {v l n j x u k z f}
    (a : Exec v l n j x u) (b : Exec x u j k z f) : Exec v l n k z f := by
  induction a with
  | done => exact b
  | step h p _ ih => exact .step h p (ih b)
  | gate h p _ ih => exact .gate h p (ih b)

def clear : V → Prop
  | .gate .. => False
  | _ => True

theorem peel {v a l} (h : W v a) (f : Fit a l) (n) :
    ∃ x u j, clear x ∧ Ready x u ∧ erase x = erase v ∧ drop u = drop l ∧ Exec v l n j x u := by
  induction h generalizing l n with
  | @ref i a h =>
    have a : Ready (.ref i a) l := ⟨_,.ref h,f⟩
    exact ⟨.ref i _,l,n,trivial,a,rfl,rfl,.done a⟩
  | @code k g m d s e p o env =>
    have a : Ready (.code m s e) l := ⟨_,.code p o env,f⟩
    exact ⟨.code m s e,l,n,trivial,a,rfl,rfl,.done a⟩
  | @gate d s t v g w ih =>
    obtain ⟨j,u,h,a⟩ := cross d g n f
    obtain ⟨x,p,k,c,b,e,l,r⟩ := ih a j
    exact ⟨x,p,k,c,b,e,l.trans (eraseJump h).symm,.gate ⟨_,.gate g w,f⟩ h r⟩

theorem record {y a i z} (path : Hit y a i z)
    {v l} (typed : Ready v l) (head : erase v = y) (args : drop l = a) (n : Nat) :
    ∃ j b u, Exec v l n j (.ref i b) u ∧ Fit b u ∧ drop u = z := by
  induction path generalizing v l n with
  | done =>
    obtain ⟨b,h,f⟩ := typed
    obtain ⟨x,u,j,c,t,e,r,k⟩ := peel h f n
    have eq := e.trans head
    cases x with
    | gate => exact False.elim c
    | code => simp [erase] at eq
    | ref x a =>
      simp [erase] at eq
      subst x
      obtain ⟨_,w,f⟩ := t
      cases w
      exact ⟨_,_,_,k,f,r.trans args⟩
  | more walk _ ih =>
    obtain ⟨b,h,f⟩ := typed
    obtain ⟨x,u,j,c,t,e,r,k⟩ := peel h f n
    rw [← head, ← args, ← e, ← r] at walk
    cases x with
    | gate => exact False.elim c
    | ref => simp [erase,tick] at walk
    | code =>
      obtain ⟨w,p,c,g⟩ := advance t
      rw [eraseStep c] at walk
      obtain ⟨l,q⟩ := Prod.mk.inj (Option.some.inj walk)
      obtain ⟨m,b,a,o,y,s⟩ := ih g l q j
      exact ⟨m,b,a,compose k (.step t c o),y,s⟩

theorem first {v l i z} (typed : Ready v l) (path : Hit (erase v) (drop l) i z)
    (n : Nat) : ∃ j b u, Exec v l n j (.ref i b) u ∧ Fit b u ∧ drop u = z :=
  record path typed rfl rfl n

-- Root at a fresh input 0. Every argument gets its own external name.
def base : Env := fun _ => .ext 0
theorem safe : Safe base := fun _ => trivial
def enter (s : Env) (j : Nat) : Ty → Fs
  | .var _ => []
  | .arr a b => .arg (.ref j (at0 s a)) :: enter s (j+1) b
  | .all b => .inst (.ext j) :: enter (add s (.ext j)) (j+1) b

theorem startFit (s : Env) (h : Safe s) (o : ∀ i, atom (s i)) (j) (d : Ty) :
    Fit (at0 s d) (enter s j d) := by
  induction d generalizing j s with
  | var i =>
    simp only [at0,read,Nat.not_lt_zero,if_false,Nat.sub_zero]
    exact .stop (.done (o i))
  | arr a b _ ih => exact .app (.ref (well h 0 a)) (ih s h o (j+1))
  | all b ih =>
    refine .inst trivial ?_
    rw [openRead h]
    apply ih (add s (.ext j)) (push h (a := .ext j) trivial)
    intro i
    cases i with
    | zero => trivial
    | succ i => exact o i

def close (m : Tm) := V.code m base (fun _ => .ref 0 (.ext 0))
theorem closed {m a} (h : Has 0 [] m a) : W (close m) (at0 base a) := by
  refine .code h safe ?_
  intro i b e
  simp at e

-- Evaluate f x via one ordinary application and two environment entries.
def applyV (f x : V) := V.code (.app (.var 1) (.var 0)) base
  (add (fun _ => f) x)
theorem appW {f x u v} (p : W f (at0 base (.arr u v)))
    (q : W x (at0 base u)) : W (applyV f x) (at0 base v) := by
  have m : Has 0 [u,.arr u v] (.app (.var 1) (.var 0)) v :=
    .app (.var rfl) (.var rfl)
  refine .code m safe ?_
  intro i b h
  match i with
  | 0 => simp at h; subst b; exact q
  | 1 => simp at h; subst b; exact p
  | i+2 => simp at h

def root (u v : Ty) (e d : Tm) : V :=
  applyV (close d) (.gate v base base (applyV (close e) (.ref 0 (at0 base u))))

theorem recorded {u v : Ty} {e d : Tm} {i z}
    (he : Has 0 [] e (.arr u v)) (hd : Has 0 [] d (.arr v u))
    (ordinary : Hit (erase (root u v e d)) (drop (enter base 1 u)) i z) :
    ∃ j b l, Exec (root u v e d) (enter base 1 u) 0 j (.ref i b) l ∧ Fit b l ∧ drop l = z := by
  have g : Good base base := ⟨safe,safe,fun _ => .eq⟩
  have w : W (root u v e d) (at0 base u) :=
    appW (closed hd) (.gate g (appW (closed he) (.ref (well safe 0 u))))
  exact first ⟨_,w,startFit base safe (fun _ => trivial) 1 u⟩ ordinary 0


-- Select the k-th elimination of an ordinary exterior head. Each
-- type operand before that term argument must be atomic.
inductive Pick : Env → Ty → Qs → Nat → Ty → Env → P → Prop where
  | here {s a d y z} : Pick s (.arr a d) (.arg y::z) 0 a s y
  | later {s a d y z k c t w} : Pick s d z k c t w →
      Pick s (.arr a d) (.arg y::z) (k+1) c t w
  | all {s a d z k c t w} : atom a → Pick (add s a) d z k c t w →
      Pick s (.all d) (.inst a::z) (k+1) c t w

theorem atomic {a : A} (h : atom (full a)) : atom a := by
  induction a with
  | rx _ _ ih => exact ih h
  | _ => exact h

def Atomic (s : Env) := ∀ i, atom (s i)
-- The exact gated environment at position k, not just one with the
-- same ordinary expansion. Pick guarantees this position exists.
def through (s : Env) : Fs → Nat → Env
  | .inst a::l,k+1 => through (add s a) l k
  | .arg _::l,k+1 => through s l k
  | _,_ => s

theorem atSlot {d c t w k l} (good : Safe s) (old : Atomic s)
    (f : Fit (at0 s d) l) (p : Pick (showEnv s) d (drop l) k c t w) :
    ∃ r x, Safe r ∧ Atomic r ∧ showEnv r = t ∧ l[k]? = some (.arg x) ∧
      erase x = w ∧ W x (at0 r c) ∧ through s l k = r := by
  induction d generalizing s l k with
  | var => cases p
  | arr a b _ ih =>
    cases f with
    | stop h => exact False.elim (terminal h)
    | @app _ _ x f u v =>
      simp only [drop] at p
      cases p with
      | here => exact ⟨s,x,good,old,rfl,rfl,rfl,u,rfl⟩
      | later p =>
        obtain ⟨r,y,e,g,i,j,q,o,pass⟩ := ih good old v p
        exact ⟨r,y,e,g,i,j,q,o,pass⟩
  | all b ih =>
    cases f with
    | stop h => exact False.elim (terminal h)
    | @inst _ a l u v =>
      simp only [drop] at p
      cases p with
      | all h p =>
        have o : Atomic (add s a) := by
          intro i
          cases i with
          | zero => exact atomic h
          | succ i => exact old i
        rw [openRead good] at v
        rw [← pushEnv] at p
        obtain ⟨r,y,e,g,i,j,q,a⟩ := ih (push good u) o v p
        exact ⟨r,y,e,g,i,j,q,a⟩

theorem dropEnter (s t : Env) (j) (c : Ty) :
    drop (enter s j c) = drop (enter t j c) := by
  induction c generalizing s t j with
  | var => rfl
  | arr _ _ _ ih => simp only [enter, drop, erase, ih s t (j+1)]
  | all _ ih =>
    simp only [enter,drop]
    rw [ih _ (add t (.ext j))]


-- Track only accessible free references. A closed code cell's unused
-- environment entries do not supply any references.
inductive Uses (R : Nat → A → Prop) : V → Prop where
  | ref {i a} : R i a → Uses R (.ref i a)
  | gate {d s t v} : Uses R v → Uses R (.gate d s t v)
  | code {m s e n} : m.bound n → (∀ i, i < n → Uses R (e i)) → Uses R (.code m s e)

variable {R S : Nat → A → Prop}
theorem enlarge {x} (u : Uses R x) (f : ∀ i a, R i a → S i a) : Uses S x := by
  induction u with
  | ref r => exact .ref (f _ _ r)
  | gate _ ih => exact .gate ih
  | code b _ ih => exact .code b ih

def UsesAll (R : Nat → A → Prop) (l : Fs) := ∀ x, F.arg x ∈ l → Uses R x

theorem byJump {d n l j u} (h : Jump d s t n l j u) (k : UsesAll R l) : UsesAll R u := by
  induction h with
  | done h =>
    have aux : ∀ {a b l u}, Turn a b l u → UsesAll R l → UsesAll R u := by
      intro a b l u h
      cases h <;> simp [UsesAll]
    exact aux h k
  | arr _ ih =>
    intro x e
    rcases List.mem_cons.mp e with eq|tail
    · cases eq
      exact .gate (k _ List.mem_cons_self)
    · exact ih (fun a h => k a (List.mem_cons_of_mem _ h)) x tail
  | all _ ih =>
    simp only [UsesAll,List.mem_cons,reduceCtorEq,false_or] at k ih ⊢
    exact ih k

theorem byLocal {v l w u} (h : Local v l w u)
    (p : Uses R v) (k : UsesAll R l) : Uses R w ∧ UsesAll R u := by
  cases h <;> cases p with
  | code b e =>
    first
    | exact ⟨e _ b,k⟩
    | refine ⟨.code b.1 e,?_⟩
      intro x h
      rcases List.mem_cons.mp h with eq|tail
      · cases eq; exact .code b.2 e
      · exact k _ tail
    | refine ⟨.code b ?_,fun x h => k _ (List.mem_cons_of_mem _ h)⟩
      intro i h
      cases i with
      | zero => exact k _ List.mem_cons_self
      | succ i => exact e i (Nat.lt_of_succ_lt_succ h)
    | exact ⟨.code b e,fun x h => k x (by simpa using h)⟩
    | exact ⟨.code b e,fun x h => k x (List.mem_cons_of_mem _ h)⟩

theorem origin {v l n j w u} (h : Exec v l n j w u)
    (p : Uses R v) (k : UsesAll R l) : Uses R w ∧ UsesAll R u := by
  induction h with
  | done => exact ⟨p,k⟩
  | step _ a _ ih =>
    obtain ⟨g,f⟩ := byLocal a p k
    exact ih g f
  | gate _ a _ ih =>
    cases p with
    | gate p => exact ih p (byJump a k)

def width : Ty → Nat
  | .var _ => 0
  | .arr _ b | .all b => width b + 1

inductive Intro : Env → Nat → Ty → Nat → A → Prop where
  | now {s j a b} : Intro s j (.arr a b) j (at0 s a)
  | arr {s j a b k c} : Intro s (j+1) b k c → Intro s j (.arr a b) k c
  | all {s j b k c} : Intro (add s (.ext j)) (j+1) b k c → Intro s j (.all b) k c

theorem rangeOf {j d k a} (h : Intro s j d k a) : j ≤ k ∧ k < j + width d := by
  induction h <;> simp only [width] <;> omega

theorem inputs {j d} (e : ∀ k a, Intro s j d k a → R k a) : UsesAll R (enter s j d) := by
  induction d generalizing s j with
  | var => simp [enter,UsesAll]
  | arr a b _ ih =>
    intro x h
    rcases List.mem_cons.mp h with f|t
    · cases f; exact .ref (e _ _ .now)
    · exact ih (s:=s) (j:=j+1) (fun _ _ p => e _ _ (.arr p)) x t
  | all b ih =>
    intro x h
    rcases List.mem_cons.mp h with f|t
    · contradiction
    · exact ih (s:=add s (.ext j)) (j:=j+1) (fun _ _ p => e _ _ (.all p)) x t

theorem place {o d z k c t w} (p : Pick o d z k c t w)
    (s : Env) (safe : Safe s) (old : Atomic s) (j) :
    ∃ r, Safe r ∧ Atomic r ∧ through s (enter s j d) k = r ∧ ∀ i a, Intro s j d i a → i = j+k → a = at0 r c := by
  induction p generalizing s j with
  | here =>
    refine ⟨s,safe,old,rfl,?_⟩
    intro i a h e
    cases h with
    | now => rfl
    | arr h => have q := rangeOf h; omega
  | later _ ih =>
    obtain ⟨r,a,b,pass,h⟩ := ih s safe old (j+1)
    refine ⟨r,a,b,pass,?_⟩
    intro i x u e
    cases u with
    | now => omega
    | arr q => exact h i x q (by omega)
  | all _ _ ih =>
    have o : Atomic (add s (.ext j)) := by
      intro i
      cases i with
      | zero => trivial
      | succ i => exact old i
    obtain ⟨r,a,b,pass,h⟩ := ih _ (push safe (a:=.ext j) trivial) o (j+1)
    refine ⟨r,a,b,pass,?_⟩
    intro i x u e
    cases u with
    | all q => exact h i x q (by omega)

theorem pickAgain {o d z k c t w} (p : Pick o d z k c t w) (s : Env) :
    k < width d ∧ ∃ g, Pick s d z k c g w := by
  induction p generalizing s with
  | here => exact ⟨Nat.zero_lt_succ _,_,.here⟩
  | later _ ih =>
    obtain ⟨l,g,h⟩ := ih s
    exact ⟨Nat.succ_lt_succ l,g,.later h⟩
  | @all _ a _ _ _ _ _ _ h _ ih =>
    obtain ⟨l,g,q⟩ := ih (add s a)
    exact ⟨Nat.succ_lt_succ l,g,.all h q⟩

-- The ordinary visit exposes the specified head, exactly the fresh
-- type operands and, in each surviving argument, another such visit.
inductive Shape : Ty → Nat → Qs → Prop where
  | endAt {i j} : Shape (.var i) j []
  | app {a b j x l} : Shape b (j+1) l → Shape (.arr a b) j (.arg x::l)
  | inst {b j l} : Shape b (j+1) l → Shape (.all b) j (.inst (.ext j)::l)

theorem freshScope {o d z k c t w} (p : Pick o d z k c t w)
    {s j} (same : showEnv s = o) (h : Shape d j z) :
    showEnv (through s (enter s j d) k) = t := by
  induction p generalizing s j with
  | here => exact same
  | later _ ih => cases h with | app m => exact ih same m
  | all _ _ ih =>
    cases h with
    | inst m =>
      exact ih (s:=add s (.ext j)) (by rw [pushEnv,same]; rfl) m

inductive Visit : Ty → P → Nat → Nat → Prop where
  | head {d y i j z} : Hit y (drop (enter base j d)) i z → Shape d j z →
      (∀ k c r w, Pick base d z k c r w → Visit c w (j+k) (j+width d)) →
      Visit d y i j

-- s is the actual argument's type environment, t belongs to the required
-- free variable. All descents start from the very same l and q.
mutual
inductive Recorded : Ty → Env → Env → V → Nat → Nat → Nat → Prop where
  | head {d s t v i j n q l} :
      Safe s → Atomic s → Safe t → Atomic t → showEnv s = showEnv t → W v (at0 s d) →
      Exec v (enter s j d) n q (.ref i (at0 t d)) l → Fit (at0 t d) l →
      Shape d j (drop l) →
      (∀ k c r w, Pick (showEnv t) d (drop l) k c r w →
        Child s t d l k w r c j q) →
      Recorded d s t v i j n
inductive Child : Env → Env → Ty → Fs → Nat → P → Env → Ty → Nat → Nat → Prop where
  | found {s t d l k w r c j q x a b} :
      l[k]? = some (F.arg x) → erase x = w → showEnv a = r →
      through t l k = a → through s (enter s j d) k = b →
      Recorded c a b x (j+k) (j+width d) q → Child s t d l k w r c j q
end

def Own (i j : Nat) (a : A) (r : Nat) (b : A) := r < j ∧ (r = i → b = a)

theorem visit {d y i j} (h : Visit d y i j) {v s t} (e : erase v = y)
    (a : Safe s) (b : Atomic s) (c : Safe t) (f : Atomic t) (eqF : showEnv s = showEnv t) (lt : i < j)
    (w : W v (at0 s d)) (old : Uses (Own i j (at0 t d)) v)
    (n : Nat) : Recorded d s t v i j n := by
  induction h generalizing v s t n with
  | @head d y i j z head shape _ ih =>
    rw [← e,dropEnter base s] at head
    obtain ⟨q,u,l,x,g,r⟩ := first ⟨_,w,startFit s a b j d⟩ head n
    let T := fun k m => Own i j (at0 t d) k m ∨ Intro s j d k m
    have seen : Uses T v := enlarge old (fun _ _ p => Or.inl p)
    obtain ⟨ref,slots⟩ := origin x seen (inputs (fun _ _ p => Or.inr p))
    have eq : u = at0 t d := by
      cases ref with
      | ref p =>
        cases p with
        | inl m => exact m.2 rfl
        | inr m => exact False.elim (Nat.not_le_of_lt lt (rangeOf m).1)
    subst u
    have sh : Shape d j (drop l) := r.symm ▸ shape
    refine .head a b c f eqF w x g sh ?_
    intro k child given arg p
    obtain ⟨localS,y,a',b',sEq,pos,er,well,pA⟩ := atSlot c f g p
    obtain ⟨localT,c',f',pB,loc⟩ := place p s a b j
    obtain ⟨lim,r',other⟩ := pickAgain p base
    rw [r] at other
    have refs : Uses T y := slots y (List.mem_of_getElem? pos)
    have owns : Uses (Own (j+k) (j+width d) (at0 localT child)) y := by
      apply enlarge refs
      intro id ty h
      cases h with
      | inl old =>
        have short := old.1
        exact ⟨by omega, fun bad => by omega⟩
      | inr fresh => exact ⟨(rangeOf fresh).2,loc id ty fresh⟩
    have same := freshScope p eqF sh
    rw [pB] at same
    exact .found (b:=localT) pos er sEq pA pB
      (ih _ _ _ _ other er a' b' c' f' (sEq.trans same.symm) (by omega) well owns q)

theorem usesClosed {m d} (h : Has 0 [] m d) : Uses R (close m) :=
  .code (n:=0) h.bound (fun _ h => False.elim (Nat.not_lt_zero _ h))

theorem usesApp {f x} (a : Uses R f) (b : Uses R x) : Uses R (applyV f x) := by
  refine .code (n:=2) (by simp [Tm.bound]) ?_
  intro i _
  cases i with
  | zero => exact b
  | succ => exact a

theorem extract {u v : Ty} {e d : Tm}
    (he : Has 0 [] e (.arr u v)) (hd : Has 0 [] d (.arr v u))
    (ordinary : Visit u (erase (root u v e d)) 0 1) :
    Recorded u base base (root u v e d) 0 1 0 := by
  have g : Good base base := ⟨safe,safe,fun _ => .eq⟩
  have w : W (root u v e d) (at0 base u) :=
    appW (closed hd) (.gate g (appW (closed he) (.ref (well safe 0 u))))
  have p : Uses (Own 0 1 (at0 base u)) (root u v e d) :=
    usesApp (usesClosed hd) (.gate (usesApp (usesClosed he) (.ref ⟨by decide,fun _ => rfl⟩)))
  exact visit ordinary rfl safe (fun _ => trivial) safe (fun _ => trivial) rfl (by decide) w p 0
end FirstPass
namespace R2Head
open Pure.Model F17 F17.Tags

def nth : List D → Nat → D
 | [], _ => bot
 | a :: _, 0 => a
 | _ :: r, i+1 => nth r i

def N (h : Nat) (xs : List D) : D
 | .ground => False
 | .key k n => h = k ∧ xs.length = n
 | .see i t => nth xs i t
 | .arr us a => N h (hull us :: xs) a

theorem nEta (h xs) : N h xs = absD (fun x => N h (x::xs)) := by
 funext a
 cases a <;> simp [absD,N,dom,cod,nth]

theorem finiteNth (xs ys i) : Fin (fun x => nth (ys ++ x::xs) i) := by
 induction ys generalizing i with
 | nil =>
   cases i with
   | zero =>
     intro x u e
     exact ⟨[u],by simpa [Fits,nth] using e, fun _ m => m u (by simp)⟩
   | succ i => exact constFin (nth xs i)
 | cons y ys ih =>
   cases i with
   | zero => exact constFin y
   | succ i => exact ih i

theorem finiteN (h xs) : Fin (fun x => N h (x::xs)) := by
 intro x a
 suffices ∀ ys : List D, FiniteAt x (fun y => N h (ys ++ y::xs) a) from this []
 induction a using Tok.rec (motive_2 := fun _ => True) with
 | ground => intro ys; exact constFin bot x .ground
 | key k n =>
   intro ys z
   exact ⟨[],by simp [Fits],fun y _ => by simpa [N] using z⟩
 | see i t _ => exact fun ys => finiteNth xs ys i x t
 | arr us a _ ih => exact fun ys => ih (hull us :: ys)
 | nil | cons => trivial

theorem nClosed (h xs) : Closed (N h xs) := by
 intro a b e
 induction e using Ent.rec (motive_2 := fun us u _ => hull us u) generalizing xs with
 | refl => exact id
 | trans _ _ ih ik => exact fun z => ik xs (ih xs z)
 | @arrow a b _ _ cover ih =>
   intro z
   have step : N h (hull (dom a) :: xs) (cod a) := by
     rw [nEta] at z
     exact z
   rw [nEta]
   apply ih (hull (dom b) :: xs)
   exact (finiteN h xs).mono (x := hull (dom a))
     (fun _ m => extend (closedHull _) cover m) step
 | intro v m e _ => exact ⟨v,m,e⟩

theorem nApp {h xs x} (ok : Closed x) : ap (N h xs) x = N h (x::xs) := by
 rw [nEta h xs]
 exact eval (finiteN h xs) ok

theorem nInj {h k xs ys} (e : N h xs = N k ys) : h = k ∧ xs = ys := by
 have mk : N k ys (.key h xs.length) := e ▸ (show N h xs (.key h xs.length) from ⟨rfl,rfl⟩)
 have len : xs.length = ys.length := mk.2.symm
 have eq : ∀ i, nth xs i = nth ys i := fun i => funext fun a => congrFun e (.see i a)
 refine ⟨mk.1.symm, ?_⟩
 clear mk e
 induction xs generalizing ys with
 | nil => exact (List.eq_nil_of_length_eq_zero len.symm).symm
 | cons x xs ih =>
   cases ys with
   | nil => simp at len
   | cons y ys =>
     have hs : x = y := eq 0
     have ht := ih (Nat.succ.inj len) (fun j => eq (j+1))
     rw [hs, ht]

theorem notBot {h xs} : N h xs ≠ bot := by
 intro e
 have z : N h xs (.key h xs.length) := ⟨rfl,rfl⟩
 rw [e] at z
 exact z

end R2Head
namespace R2Head
open Pure.Model F17 F17.Tags FirstPass

def tv : A → D
 | .ext i => N (2*i+1) []
 | _ => bot

def tyEnv (s : FirstPass.Env) := fun i => tv (s i)
theorem tvClosed (a) : Closed (tv a) := by
 cases a <;> first | exact cb | exact nClosed _ _

theorem tvRead (s a) : tv (at0 s a) = tag a (tyEnv s) := by
 cases a <;> rfl

def den : P → D
 | .ref i => N (2*i) []
 | .code m s e => val m (tyEnv s) (fun i => den (e i))

theorem denClosed (p) : Closed (den p) := by
 induction p with
 | ref => exact nClosed _ _
 | code m s e ih => exact closedVal _ (fun _ => tvClosed _) ih

def argVal : Q → D
 | .arg p => den p
 | .inst a => tv a

theorem qClosed (q) : Closed (argVal q) := by
 cases q with
 | arg => exact denClosed _
 | inst => exact tvClosed _

def run (x : D) (l : Qs) := (l.map argVal).foldl ap x

theorem pushTy (s a) : tyEnv (add s a) = Pure.Model.push (tv a) (tyEnv s) := by
 funext i; cases i <;> rfl

theorem pushTm (e : Nat → P) (x) :
 (fun i => den (add e x i)) = Pure.Model.push (den x) (fun i => den (e i)) := by
 funext i; cases i <;> rfl

theorem stepDen {p l y u} (t : tick p l = some (y,u)) :
 run (den p) l = run (den y) u := by
 cases p with
 | ref => cases t
 | code m s e =>
   cases m with
   | var | app => cases t; rfl
   | inst =>
     simp only [tick, Option.some.injEq, Prod.mk.injEq] at t
     obtain ⟨rfl,rfl⟩ := t
     simp [run,den,val,argVal,tvRead]
   | lam a b =>
     cases l with
     | nil => cases t
     | cons q l =>
       cases q with
       | inst => cases t
       | arg x =>
         simp only [tick, Option.some.injEq, Prod.mk.injEq] at t
         obtain ⟨rfl,rfl⟩ := t
         simp only [run,List.map_cons,List.foldl_cons,den,val,argVal,pushTm]
         rw [eval (finVal b (fixed _) (change _)) (denClosed x)]
   | gen b =>
     cases l with
     | nil => cases t
     | cons q l =>
       cases q with
       | arg => cases t
       | inst a =>
         simp only [tick, Option.some.injEq, Prod.mk.injEq] at t
         obtain ⟨rfl,rfl⟩ := t
         simp only [run,List.map_cons,List.foldl_cons,den,val,argVal,pushTy]
         rw [eval (finVal b (change _) (fixed _)) (tvClosed a)]

theorem hitDen {p l i z} (h : Hit p l i z) : run (den p) l = run (den (.ref i)) z := by
 induction h with
 | done => rfl
 | more t _ ih => exact (stepDen t).trans ih

theorem fields (h xs l) : run (N h xs) l = N h ((l.map argVal).reverse ++ xs) := by
 induction l generalizing xs with
 | nil => rfl
 | cons q l ih =>
   change run (ap (N h xs) (argVal q)) l = _
   rw [nApp (qClosed q),ih]
   simp

theorem exactHit {p l i z k} (h : Hit p l i z) (v : den p = N (2*k) []) :
 i = k ∧ z.map argVal = l.map argVal := by
 have r := hitDen h
 rw [v, den, fields, fields] at r
 obtain ⟨he,hl⟩ := nInj r
 refine ⟨by omega, ?_⟩
 simpa using congrArg List.reverse hl.symm

end R2Head
namespace R2Head
open Pure.Model F17 F17.Tags FirstPass

inductive Stops : P → Qs → Prop where
 | endAt {p l} : tick p l = none → Stops p l
 | next {p l x u} : tick p l = some (x,u) → Stops x u → Stops p l

def handles : Q → (Qs → Prop) → Prop
 | .arg x, ok => ∀ l, ok l → Stops x l
 | .inst _, _ => True

def accepts : Tok → Qs → Prop
 | .arr us a, q :: l => (∀ u, u ∈ us → handles q (accepts u)) ∧ accepts a l
 | _, _ => True
termination_by t _ => sizeOf t
decreasing_by
 · have := List.sizeOf_lt_of_mem (by assumption : u ∈ us)
   simp_wf
   omega
 · simp_wf; omega

def real (q : Q) (a : Tok) := handles q (accepts a)

theorem request {a q l} :
 accepts a (q::l) ↔ (∀ u, u ∈ dom a → real q u) ∧ accepts (cod a) l := by
 cases a <;> simp [accepts,dom,cod,real]

theorem realize {a b} (f : ∀ l, accepts b l → accepts a l) :
 ∀ q, real q a → real q b := by
 intro q
 cases q with
 | inst => exact id
 | arg => exact fun h l z => h l (f l z)

theorem realMove {a b} (h : Ent a b) : ∀ q, real q a → real q b := by
 apply realize
 induction h using Ent.rec (motive_2 := fun us u _ =>
    ∀ q : Q, (∀ v, v ∈ us → real q v) → real q u) with
 | refl => exact fun _ z => z
 | trans _ _ f g => exact fun l z => f l (g l z)
 | intro v hv _ ih =>
   rename_i q hs
   exact realize ih q (hs v hv)
 | @arrow a b _ _ parts tail =>
   intro l ok
   cases l with
   | nil => cases a <;> simp [accepts]
   | cons q l =>
     obtain ⟨ps,tl⟩ := request.mp ok
     exact request.mpr ⟨fun u hu => parts u hu q ps, tail l tl⟩

end R2Head
namespace R2Head
open Pure.Model F17 F17.Tags FirstPass

def realizes (p : P) (x : D) := ∀ t, x t → real (.arg p) t
def respect (e : Nat → P) (ρ : Pure.Model.Env) := ∀ i, realizes (e i) (ρ i)

theorem body (m : Tm) (s : FirstPass.Env) (e : Nat → P) (ξ ρ : Pure.Model.Env)
 (he : respect e ρ) : realizes (.code m s e) (val m ξ ρ) := by
 induction m generalizing s e ξ ρ with
 | var i =>
   intro a h l ok
   exact .next (x:=e i) (u:=l) rfl (he i a h l ok)
 | app f x ih ix =>
   intro a h l ok
   obtain ⟨us,g,b⟩ := h
   apply Stops.next (x:=.code f s e) (u:=.arg (.code x s e)::l) rfl
   exact ih _ _ _ _ he _ g _ (request.mpr ⟨fun t ht => ix _ _ _ _ he _ (b t ht),ok⟩)
 | inst f u ih =>
   intro a h l ok
   obtain ⟨us,g,_⟩ := h
   apply Stops.next (x:=.code f s e) (u:=.inst (at0 s u)::l) rfl
   exact ih _ _ _ _ he _ g _ (request.mpr ⟨fun _ _ => trivial,ok⟩)
 | lam a b ih =>
   intro t h l ok
   cases l with
   | nil => exact .endAt rfl
   | cons q l =>
     cases q with
     | inst => exact .endAt rfl
     | arg x =>
       obtain ⟨good,tail⟩ := request.mp ok
       have r : respect (add e x) (Pure.Model.push (hull (dom t)) ρ) := by
         intro i
         cases i with
         | zero =>
           rintro w ⟨v,hv,edge⟩
           exact realMove edge _ (good v hv)
         | succ i => exact he i
       exact .next (x:=.code b s (add e x)) (u:=l) rfl (ih _ _ ξ _ r (cod t) h l tail)
 | gen b ih =>
   intro t h l ok
   cases l with
   | nil => exact .endAt rfl
   | cons q l =>
     cases q with
     | arg => exact .endAt rfl
     | inst a =>
       exact .next (x:=.code b (add s a) e) (u:=l) rfl
         (ih _ _ (Pure.Model.push (hull (dom t)) ξ) _ he (cod t) h l (request.mp ok).2)

theorem codeReal (p : P) : realizes p (den p) := by
 induction p with
 | ref => exact fun _ _ _ _ => .endAt rfl
 | code m s e ih => exact body m s e _ _ ih

theorem terminates {p l t} (enabled : run (den p) l t) (ok : accepts t []) : Stops p l := by
 suffices ∀ (xs : Qs) (x : D) (u : Tok) (r : Qs), run x xs u → accepts u r →
   ∃ a, x a ∧ accepts a (xs ++ r) by
   obtain ⟨a,ha,k⟩ := this l (den p) t [] enabled ok
   rw [List.append_nil] at k
   exact codeReal _ a ha _ k
 intro xs
 induction xs with
 | nil => exact fun x u r h ok => ⟨u,h,ok⟩
 | cons q xs ih =>
   intro x u r e b
   obtain ⟨d,⟨us,g,fit⟩,rest⟩ := ih (ap x (argVal q)) u r e b
   refine ⟨.arr us d,g,request.mpr ⟨?_,rest⟩⟩
   intro v hv
   cases q with
   | arg y => exact codeReal y v (fit v hv)
   | inst => trivial

theorem halts {p h} (e : den p = N h []) (l) : Stops p l := by
 apply terminates (t:=.key h l.length)
 · rw [e, fields]
   simp [N]
 · simp [accepts]

end R2Head
namespace R2Head
open Pure.Model F17 F17.Tags FirstPass

theorem toHit {y l} (halts : Stops y l) {v f} (r : Ready v f)
 (p : erase v = y) (q : drop f = l) : ∃ i z, Hit y l i z := by
 induction halts generalizing v f with
 | endAt stuck =>
   obtain ⟨a,h,b⟩ := r
   obtain ⟨x,u,_,c,t,e,g,_⟩ := peel h b 0
   rw [← p,← q,← e,← g] at stuck ⊢
   cases x with
   | ref => exact ⟨_,_,.done⟩
   | gate => exact False.elim c
   | code =>
     obtain ⟨w,k,d,_⟩ := advance t
     rw [eraseStep d] at stuck
     contradiction
 | next step _ ih =>
   obtain ⟨a,h,b⟩ := r
   obtain ⟨x,u,_,c,t,e,g,_⟩ := peel h b 0
   rw [← p,← q,← e,← g] at step ⊢
   cases x with
   | gate => exact False.elim c
   | ref => cases step
   | code =>
     obtain ⟨w,k,d,s⟩ := advance t
     have eq := (eraseStep d).symm.trans step
     obtain ⟨e1,e2⟩ := Prod.mk.inj (Option.some.inj eq)
     obtain ⟨i,z,hit⟩ := ih s e1 e2
     exact ⟨_,_,.more step hit⟩

theorem identityTag {a j} (e : tv a = N (2*j+1) []) : a = .ext j := by
 cases a with
 | ext i =>
   have he : 2*i+1 = 2*j+1 := (nInj e).1
   congr 1; omega
 | _ => exact False.elim (notBot e.symm)

def probes (j d) := drop (enter base j d)
theorem prArr (j a b) :
 probes j (.arr a b) = .arg (.ref j) :: probes (j+1) b := rfl
theorem prAll (j b) :
 probes j (.all b) = .inst (.ext j) :: probes (j+1) b := by
 simp only [probes,enter,drop,full,dropEnter (add base (.ext j)) base]

theorem spine {s d l j} (hs : Safe s) (f : Fit (at0 s d) l)
 (same : (drop l).map argVal = (probes j d).map argVal) :
 Shape d j (drop l) := by
 induction d generalizing l j s with
 | var i =>
   have hn : drop l = [] := by simpa [probes,enter,drop] using same
   rw [hn]
   exact .endAt
 | arr a b _ ih =>
   cases f with
   | stop h => exact False.elim (terminal h)
   | app w t =>
     simp only [drop,List.map_cons,prArr,List.cons.injEq] at same
     exact .app (ih hs t same.2)
 | all b ih =>
   cases f with
   | stop h => exact False.elim (terminal h)
   | @inst _ a _ h t =>
     simp only [drop,List.map_cons,prAll,List.cons.injEq] at same
     have eq : full a = A.ext j := identityTag same.1
     rw [openRead hs] at t
     simp only [drop,eq]
     exact .inst (ih (FirstPass.push hs h) t same.2)

theorem picked {s d z k c r w} (p : Pick s d z k c r w) (j)
 (eq : z.map argVal = (probes j d).map argVal) :
 den w = N (2*(j+k)) [] := by
 induction p generalizing j with
 | here =>
   simp only [prArr,List.map_cons,List.cons.injEq] at eq
   exact eq.1
 | later _ ih =>
   simp only [prArr,List.map_cons,List.cons.injEq] at eq
   simpa [Nat.add_assoc, Nat.add_comm 1] using ih (j+1) eq.2
 | all _ _ ih =>
   simp only [prAll,List.map_cons,List.cons.injEq] at eq
   simpa [Nat.add_assoc, Nat.add_comm 1] using ih (j+1) eq.2

end R2Head
namespace R2Head
open Pure.Model F17 F17.Tags FirstPass

theorem smaller {o d z k c r w} (p : Pick o d z k c r w) : sizeOf c < sizeOf d := by
 induction p <;> simp_wf <;> omega

theorem visitAt (n : Nat) {d v s t i j} (nd : sizeOf d ≤ n)
 (a : Safe s) (b : Atomic s) (c : Safe t) (f : Atomic t) (lt : i < j)
 (w : W v (at0 s d)) (old : Uses (Own i j (at0 t d)) v)
 (value : den (erase v) = N (2*i) []) :
 Visit d (erase v) i j := by
 induction n generalizing d v s t i j with
 | zero => cases d <;> simp [Ty.var.sizeOf_spec, Ty.arr.sizeOf_spec, Ty.all.sizeOf_spec] at nd <;> omega
 | succ n ih =>
   have ready : Ready v (enter s j d) := ⟨_,w,startFit s a b j d⟩
   obtain ⟨k,z,head⟩ := toHit (halts value _) ready rfl rfl
   obtain ⟨eq,same⟩ := exactHit head value
   subst k
   obtain ⟨q,u,l,x,g,r⟩ := FirstPass.first ready head 0
   let T := fun k m => Own i j (at0 t d) k m ∨ Intro s j d k m
   have seen : Uses T v := enlarge old (fun _ _ p => Or.inl p)
   obtain ⟨ref,slots⟩ := origin x seen (inputs (fun _ _ p => Or.inr p))
   have eq : u = at0 t d := by
     cases ref with
     | ref p =>
       cases p with
       | inl m => exact m.2 rfl
       | inr m => exact False.elim (Nat.not_le_of_lt lt (rangeOf m).1)
   subst u
   rw [dropEnter s base] at head same
   have checks : (drop l).map argVal = (probes j d).map argVal := r.symm ▸ same
   have shape : Shape d j (drop l) := spine c g checks
   rw [← r] at head
   refine .head head shape ?_
   intro k child given arg p
   have less := smaller p
   have childVal := picked p j checks
   obtain ⟨lim,_,other⟩ := pickAgain p (showEnv t)
   obtain ⟨_,y,a',b',_,pos,er,well,_⟩ := atSlot c f g other
   obtain ⟨localT,c',f',_,loc⟩ := place p s a b j
   have refs : Uses T y := slots y (List.mem_of_getElem? pos)
   have owns : Uses (Own (j+k) (j+width d) (at0 localT child)) y := by
     apply enlarge refs
     intro id ty h
     cases h with
     | inl prior =>
       have short := prior.1
       exact ⟨by omega, fun bad => by omega⟩
     | inr fresh => exact ⟨(rangeOf fresh).2,loc id ty fresh⟩
   rw [← er] at childVal ⊢
   exact ih (d:=child) (by omega) a' b' c' f' (by omega) well owns childVal

theorem ordinary {u v : Ty} {e d : Tm}
 (he : Has 0 [] e (.arr u v)) (hd : Has 0 [] d (.arr v u))
 (raw : Conv (.app d (.app e (.var 0))) (.var 0)) :
 Visit u (erase (root u v e d)) 0 1 := by
 have g : Good base base := ⟨safe,safe,fun _ => .eq⟩
 have w : W (root u v e d) (at0 base u) :=
   appW (FirstPass.closed hd) (.gate g (appW (FirstPass.closed he) (.ref (well safe 0 u))))
 have p : Uses (Own 0 1 (at0 base u)) (root u v e d) :=
   usesApp (usesClosed hd) (.gate (usesApp (usesClosed he) (.ref ⟨by decide,fun _ => rfl⟩)))
 have h := F17.Tags.sound raw (ξ:=tyEnv (showEnv base)) (ρ:=fun _ => N 0 [])
    (fun _ => tvClosed _) (fun _ => nClosed _ _)
 exact visitAt (sizeOf u) (Nat.le_refl _) safe (fun _ => trivial) safe
    (fun _ => trivial) (by decide) w p h

theorem fromRaw {u v : Ty} {e d : Tm}
 (he : Has 0 [] e (.arr u v)) (hd : Has 0 [] d (.arr v u))
 (raw : Conv (.app d (.app e (.var 0))) (.var 0)) :
 Recorded u base base (root u v e d) 0 1 0 :=
 FirstPass.extract he hd (ordinary he hd raw)

#print axioms ordinary
#print axioms fromRaw
end R2Head

````
