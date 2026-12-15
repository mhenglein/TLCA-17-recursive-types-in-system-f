# cert/Observation.lean · conditional review input

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import FrontierResearch.Pure
import Traversal

/-!
A filter model for the sole purpose of separating variables. A token records
finitely many requirements on an argument and one observation of a result.
The ground token behaves like the arrow from no requirements to itself.
-/
namespace Pure.Model17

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

end Pure.Model17

/-! Two environments, one for type tags and one for term arguments.
A nonvariable type always has the default tag. -/
namespace F17.Tags17
open Pure.Model17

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

end F17.Tags17

namespace F17.Tags17
open Pure.Model17

theorem tagUp (t : Ty) (k x ξ) : tag (t.liftAt k) (insert k x ξ) = tag t ξ := by
  cases t with
  | var i =>
    simp only [Ty.liftAt,tag,Pure.Model17.insert]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | _ => rfl

theorem tagPut (t u : Ty) (k ξ) : tag (Ty.put k u t) ξ = tag t (insert k (tag u ξ) ξ) := by
  cases t with
  | var i =>
    by_cases h : i < k
    · simp [Ty.put,tag,Pure.Model17.insert,h]
    · by_cases e : i = k
      · subst i; simp [Ty.put,tag,Pure.Model17.insert]
      · simp [Ty.put,tag,Pure.Model17.insert,h,e]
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
  | var i => simp only [Tm.put,val,Pure.Model17.insert]; split <;> first | rfl | (split <;> rfl)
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

end F17.Tags17

open F17
namespace R2Head
open Pure.Model17 F17 F17.Tags17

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
open Pure.Model17 F17 F17.Tags17 FirstPass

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

theorem pushTy (s a) : tyEnv (add s a) = Pure.Model17.push (tv a) (tyEnv s) := by
 funext i; cases i <;> rfl

theorem pushTm (e : Nat → P) (x) :
 (fun i => den (add e x i)) = Pure.Model17.push (den x) (fun i => den (e i)) := by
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
open Pure.Model17 F17 F17.Tags17 FirstPass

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
open Pure.Model17 F17 F17.Tags17 FirstPass

def realizes (p : P) (x : D) := ∀ t, x t → real (.arg p) t
def respect (e : Nat → P) (ρ : Pure.Model17.Env) := ∀ i, realizes (e i) (ρ i)

theorem body (m : Tm) (s : FirstPass.Env) (e : Nat → P) (ξ ρ : Pure.Model17.Env)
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
       have r : respect (add e x) (Pure.Model17.push (hull (dom t)) ρ) := by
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
         (ih _ _ (Pure.Model17.push (hull (dom t)) ξ) _ he (cod t) h l (request.mp ok).2)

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
open Pure.Model17 F17 F17.Tags17 FirstPass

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
open Pure.Model17 F17 F17.Tags17 FirstPass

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
 have h := F17.Tags17.sound raw (ξ:=tyEnv (showEnv base)) (ρ:=fun _ => N 0 [])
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
