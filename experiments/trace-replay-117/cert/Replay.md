# cert/Replay.lean · conditional review input

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import FrontierResearch.SystemF
open F17
namespace SamePass
inductive Mark where
  | old
  | bare (y : Nat) (path : List Nat)
  | bound (i : Nat)
abbrev Labels := Nat → Option (Nat × List Nat)

def mark (r : Labels) (k : Nat) : Ty → Mark
  | .var i => if i < k then .bound i else
      match r (i-k) with
      | none => .old
      | some (y,p) => .bare y p
  | _ => .old

def send (i : Nat) : Mark → Mark
  | .bare y p => .bare y (i :: p)
  | t => t

def inc (k : Nat) : Mark → Mark
  | .bound i => .bound (if i < k then i else i+1)
  | t => t

def replace (k : Nat) (u : Mark) : Mark → Mark
  | .bound i => if i = k then u else .bound i
  | t => t

variable {r : Labels}

theorem up (k i : Nat) (e : i ≤ k) (a : Ty) :
    mark r (k+1) (a.liftAt i) = inc i (mark r k a) := by
  cases a with
  | var n =>
    by_cases u : n < i
    · simp [Ty.liftAt, mark, u, show n < k+1 by omega, show n < k by omega, inc]
    by_cases t : n < k
    · simp [Ty.liftAt, mark, u, t, inc]
    · simp [Ty.liftAt, mark, u, t]
      cases r (n-k) <;> rfl
  | _ => rfl

theorem put (k : Nat) (u a : Ty) :
    mark r k (Ty.put k u a) = replace k (mark r k u) (mark r (k+1) a) := by
  cases a with
  | var n =>
    by_cases l : n < k
    · simp [Ty.put,mark,l,show n < k+1 by omega,replace,show n ≠ k by omega]
    by_cases m : n = k
    · subst n; simp [Ty.put,mark,replace]
    · simp [Ty.put, mark,l,m,show ¬ n < k+1 by omega,show ¬ n-1 < k by omega,
            show n-1-k = n-(k+1) by omega]
      cases r (n-(k+1)) <;> rfl
  | _ => rfl

-- Drop term binder annotations. A gate stores an address, its written
-- type and the list interpreting its free indices (newest first).
inductive E (A : Type) where
  | v (i : Nat)
  | lam (e : E A)
  | app (e x : E A)
  | gen (e : E A)
  | inst (e : E A) (a : A)
  | gate (i : Nat) (d : Ty) (env : List Nat) (e : E A)

variable {A B : Type}
def map (f : Nat → A → B) (k : Nat) : E A → E B
  | .v i => .v i
  | .lam e => .lam (map f k e)
  | .app e x => .app (map f k e) (map f k x)
  | .gen e => .gen (map f (k+1) e)
  | .inst e a => .inst (map f k e) (f k a)
  | .gate i d w e => .gate i d w (map f k e)

def lift (k : Nat) : E A → E A
  | .v i => .v (if i < k then i else i+1)
  | .lam e => .lam (lift (k+1) e)
  | .app e x => .app (lift k e) (lift k x)
  | .gen e => .gen (lift k e)
  | .inst e a => .inst (lift k e) a
  | .gate i d w e => .gate i d w (lift k e)

abbrev raise := fun i (a : Ty) => a.liftAt i

def term (f : Nat → A → A) (k : Nat) (u : E A) : E A → E A
  | .v i => if i < k then .v i else if i = k then u else .v (i-1)
  | .lam e => .lam (term f (k+1) (lift 0 u) e)
  | .app e x => .app (term f k u e) (term f k u x)
  | .gen e => .gen (term f k (map f 0 u) e)
  | .inst e a => .inst (term f k u e) a
  | .gate i d w e => .gate i d w (term f k u e)

def typeSub (f : Nat → A → A) (g : Nat → A → A → A) (k : Nat) (u : A) : E A → E A
  | .v i => .v i
  | .lam e => .lam (typeSub f g k u e)
  | .app e x => .app (typeSub f g k u e) (typeSub f g k u x)
  | .gen e => .gen (typeSub f g (k+1) (f 0 u) e)
  | .inst e a => .inst (typeSub f g k u e) (g k u a)
  | .gate i d w e => .gate i d w (typeSub f g k u e)

abbrev look (r : Labels) := map (mark r)
theorem mapLift (e : E Ty) (k n : Nat) :
    look r n (lift k e) = lift k (look r n e) := by
  induction e generalizing k n <;> simp_all [look,map,lift]

theorem both {X Y Z : Type} (f : X → Y → Z) {x x' y y'} (e : x = x') (h : y = y') :
    f x y = f x' y' := by rw [e, h]

theorem mapRaise (e : E Ty) (k n : Nat) (h : k ≤ n) :
    look r (n+1) (map raise k e) = map inc k (look r n e) := by
  induction e generalizing k n with
  | gen e ih => exact congrArg E.gen (ih (k+1) (n+1) (by omega))
  | inst e a ih => exact both E.inst (ih k n h) (up n k h a)
  | _ => simp_all [look,map]

theorem mapTerm (e u : E Ty) (k n : Nat) :
    look r n (term raise k u e) = term inc k (look r n u) (look r n e) := by
  induction e generalizing k n u with
  | v i => simp only [look,map,term]; split <;> first | rfl | (split <;> rfl)
  | lam e ih =>
    exact congrArg E.lam ((ih _ (k+1) n).trans (by rw [mapLift]))
  | gen e ih =>
    exact congrArg E.gen ((ih _ k (n+1)).trans (by rw [mapRaise _ _ _ (Nat.zero_le _)]))
  | _ => simp_all [look, map, term]

theorem mapType (e : E Ty) (u : Ty) (k : Nat) :
    look r k (typeSub raise Ty.put k u e) =
    typeSub inc replace k (mark r k u) (look r (k+1) e) := by
  induction e generalizing k u with
  | gen e ih =>
    exact congrArg E.gen ((ih (u.liftAt 0) (k+1)).trans (by rw [up _ _ (Nat.zero_le _)]))
  | inst e a ih => exact both E.inst (ih u k) (put _ _ _)
  | _ => simp_all [look,map,typeSub]

inductive F (A : Type) where
  | arg (e : E A)
  | atTy (a : A)
  | cast (i : Nat) (up : Bool)

abbrev Fs (A : Type) := List (F A)
def strip (r : Labels) : Fs Ty → Fs Mark
  | [] => []
  | .arg e :: fs => .arg (look r 0 e) :: strip r fs
  | .atTy a :: fs => .atTy (mark r 0 a) :: strip r fs
  | .cast .. :: fs => strip r fs

-- At the written terminal an execution can leave the stack alone,
-- insert a conversion, or cancel a pending conversion.
inductive Tail : Fs Ty → Fs Ty → Prop where
  | keep (s) : Tail s s
  | add (i b s) : Tail s (.cast i b :: s)
  | cancel (i b s) : Tail (.cast i b :: s) s

theorem tail {s t} (h : Tail s t) : strip r s = strip r t := by
  cases h <;> rfl

abbrev Out (A : Type) := Nat × Nat × Fs A

def jump (d : Ty) (w : List Nat) (n m : Nat) (s : Fs Mark) : Option (Out Mark) :=
  match d, s with
  | .var _, _ => some (n,m,s)
  | .all t, .atTy u :: fs => do
      let (j,k,gs) ← jump t (n::w) (n+1) m fs
      return (j,k,.atTy (send n u) :: gs)
  | .arr b t, .arg x :: fs => do
      let (j,k,gs) ← jump t w n (m+1) fs
      return (j,k,.arg (.gate m b w x) :: gs)
  | _, _ => none

-- n numbers choices, m numbers argument gates. No constraints on
-- the receiving type other than the label of its top variable.
inductive Opens (r : Labels) (clean : Bool) :
    Ty → List Nat → Nat → Nat → Fs Ty → Nat → Nat → Fs Ty → Prop where
  | stop {i w n m s t} : Tail s t → (clean = true → t = s) → Opens r clean (.var i) w n m s n m t
  | dom {b d w n m s j k t x} : Opens r clean d w n (m+1) s j k t →
      Opens r clean (.arr b d) w n m (.arg x :: s) j k (.arg (.gate m b w x) :: t)
  | inst {d w n m s j k t a b} : mark r 0 b = send n (mark r 0 a) →
      (clean = true → mark r 0 a = .old → b = a) →
      Opens r clean d (n::w) (n+1) m s j k t →
      Opens r clean (.all d) w n m (.atTy a :: s) j k (.atTy b :: t)

variable {clean other : Bool}

theorem jumpEq {d w n m s j k t} (h : Opens r clean d w n m s j k t) :
    jump d w n m (strip r s) = some (j,k,strip r t) := by
  induction h with
  | stop h _ => simp [jump,tail (r:=r) h]
  | dom _ ih => simp [strip,jump,ih,look,map]
  | inst e _ _ ih => simp [strip,jump,ih,e]

structure C (A : Type) where
  head : E A
  args : Fs A
  choice : Nat
  birth : Nat

def proj (r : Labels) (s : C Ty) : C Mark :=
  ⟨look r 0 s.head, strip r s.args, s.choice, s.birth⟩

def next (s : C Mark) : Option (C Mark) :=
  let ⟨e, fs, n, m⟩ := s
  match e, fs with
  | .app b x, _ => some ⟨b, .arg x :: fs, n, m⟩
  | .inst b a, _ => some ⟨b, .atTy a :: fs, n, m⟩
  | .lam b, .arg x :: t => some ⟨term inc 0 x b, t, n, m⟩
  | .gen b, .atTy a :: t => some ⟨typeSub inc replace 0 a b, t, n, m⟩
  | .gate _ d w b, _ => do
      let (j,k,t) ← jump d w n m fs
      return ⟨b,t,j,k⟩
  | _, _ => none

inductive Step (r : Labels) (clean : Bool) : C Ty → C Ty → Prop where
  | app {b x s n m} : Step r clean ⟨.app b x,s,n,m⟩ ⟨b,.arg x :: s,n,m⟩
  | inst {b a s n m} : Step r clean ⟨.inst b a,s,n,m⟩ ⟨b,.atTy a :: s,n,m⟩
  | beta {b x s n m} : Step r clean ⟨.lam b,.arg x :: s,n,m⟩ ⟨term raise 0 x b,s,n,m⟩
  | betaTy {b a s n m} : Step r clean ⟨.gen b,.atTy a :: s,n,m⟩ ⟨typeSub raise Ty.put 0 a b,s,n,m⟩
  | demand {i b s n m d w j k t} : Opens r clean d w n m s j k t →
      Step r clean ⟨.gate i d w b,s,n,m⟩ ⟨b,t,j,k⟩

theorem nextEq {s t} (h : Step r clean s t) : next (proj r s) = some (proj r t) := by
  cases h with
  | app | inst => rfl
  | @beta b x s n m => exact congrArg (fun z => some (C.mk z (strip r s) n m)) (mapTerm (r:=r) b x 0 0).symm
  | @betaTy b a s n m => exact congrArg (fun z => some (C.mk z (strip r s) n m)) (mapType (r:=r) b a 0).symm
  | demand h => simp [next,proj,look,map,jumpEq h]

inductive Run (r : Labels) (clean : Bool) : C Ty → List (C Ty) → Prop where
  | done {i s n m} : Run r clean ⟨.v i,s,n,m⟩ [⟨.v i,s,n,m⟩]
  | more {s t l} : Step r clean s t → Run r clean t l → Run r clean s (s::l)

theorem same {r' : Labels} {s t l u} (h : Run r clean s l) (k : Run r' other t u)
    (p : proj r s = proj r' t) :
    l.map (proj r) = u.map (proj r') := by
  induction h generalizing t u with
  | done =>
    cases k with
    | done => exact congrArg (fun q => [q]) p
    | more g _ =>
      have w := nextEq g
      rw [← p] at w
      contradiction
  | more h _ ih =>
    cases k with
    | done =>
      have w := nextEq h
      rw [p] at w
      contradiction
    | more g k =>
      have e := nextEq h
      rw [p,nextEq g] at e
      exact both List.cons p (ih k (Option.some.inj e.symm))


def Ordinary : Fs Ty → Prop
  | [] => True
  | .cast .. :: _ => False
  | _ :: s => Ordinary s

theorem give {u v a : Ty} {n : Nat}
    (h : mark r 0 v = send n (mark r 0 u)) (w : mark r 0 u = mark r 0 a) :
    ∃ b, mark r 0 b = send n (mark r 0 a) ∧
      (true = true → mark r 0 a = .old → b = a) := by
  cases e : mark r 0 a with
  | old => exact ⟨a, by rw [e]; rfl, fun _ _ => rfl⟩
  | _ => exact ⟨v, h.trans (congrArg (send n) (w.trans e)), fun _ f => by contradiction⟩

theorem reopen {d w n m s j k t} (h : Opens r false d w n m s j k t)
    {fs} (p : strip r s = strip r fs) (ok : Ordinary fs) :
    ∃ gs, Opens r true d w n m fs j k gs ∧ Ordinary gs := by
  induction h generalizing fs with
  | stop h _ => exact ⟨_, .stop (.keep _) (fun _ => rfl), ok⟩
  | dom _ ih =>
    cases fs with
    | nil => simp [strip] at p
    | cons f fs =>
      cases f with
      | cast => exact False.elim ok
      | atTy => simp [strip] at p
      | arg x =>
        simp only [strip, List.cons.injEq] at p
        obtain ⟨gs,o,g⟩ := ih p.2 ok
        exact ⟨_, .dom o, g⟩
  | inst h _ _ ih =>
    cases fs with
    | nil => simp [strip] at p
    | cons f fs =>
      cases f with
      | cast => exact False.elim ok
      | arg => simp [strip] at p
      | atTy a =>
        simp only [strip, List.cons.injEq, F.atTy.injEq] at p
        obtain ⟨gs,o,g⟩ := ih p.2 ok
        obtain ⟨b,l,t⟩ := give h p.1
        exact ⟨_, .inst l t o, g⟩

theorem restep {s t a : C Ty} (h : Step r false s t)
    (p : proj r s = proj r a) (ok : Ordinary a.args) :
    ∃ b, Step r true a b ∧ Ordinary b.args := by
  rcases a with ⟨e,fs,n,m⟩
  change Ordinary fs at ok
  cases h with
  | app =>
    cases e <;> simp [proj,look,map] at p
    exact ⟨_, .app, ok⟩
  | inst =>
    cases e <;> simp [proj,look,map] at p
    exact ⟨_, .inst, ok⟩
  | beta =>
    cases e <;> simp [proj,look,map] at p
    cases fs with
    | nil => simp [strip] at p
    | cons f fs =>
      cases f with
      | cast => exact False.elim ok
      | atTy => simp [strip] at p
      | arg => exact ⟨_, .beta, ok⟩
  | betaTy =>
    cases e <;> simp [proj,look,map] at p
    cases fs with
    | nil => simp [strip] at p
    | cons f fs =>
      cases f with
      | cast => exact False.elim ok
      | arg => simp [strip] at p
      | atTy => exact ⟨_, .betaTy, ok⟩
  | demand h =>
    cases e <;> simp [proj,look,map] at p
    rcases p with ⟨⟨rfl,rfl,rfl,_⟩,a,rfl,rfl⟩
    obtain ⟨gs,o,g⟩ := reopen h a ok
    exact ⟨_, .demand o, g⟩

theorem replay {s a : C Ty} {l} (h : Run r false s l)
    (p : proj r s = proj r a) (ok : Ordinary a.args) :
    ∃ z, Run r true a z ∧ l.map (proj r) = z.map (proj r) := by
  induction h generalizing a with
  | done =>
    rcases a with ⟨e,fs,n,m⟩
    cases e <;> simp [proj,look,map] at p
    exact ⟨_, .done, congrArg (fun q => [q]) (by simp [proj,look,map,p])⟩
  | more h _ ih =>
    obtain ⟨b,g,t⟩ := restep h p ok
    have eq := nextEq h
    rw [p,nextEq g] at eq
    obtain ⟨l,k,v⟩ := ih (Option.some.inj eq.symm) t
    exact ⟨_, .more g k, both List.cons p v⟩


-- Reserve indices below B for external names. The opaque variable
-- for choice i is B+i. The table is free of forward references at
-- the queried choice. A is the recorded operand at each choice.
def assign (r : Labels) (B : Nat) (A : Nat → Ty) : Nat → Labels
  | 0 => r
  | i+1 =>
    let h := assign r B A i
    fun x => if x = B+i then
      match mark h 0 (A i) with
      | .bare y p => some (y, i::p)
      | _ => none
    else h x

theorem stable (r : Labels) (B : Nat) (A : Nat → Ty) {i n x : Nat}
    (h : i ≤ n) (k : x < B+i) :
    assign r B A n x = assign r B A i x := by
  induction n with
  | zero => have : i = 0 := by omega
            rw [this]
  | succ n ih =>
    by_cases e : i = n+1
    · rw [e]
    · rw [assign]
      simp only [show x ≠ B+n by omega, if_false]
      exact ih (by omega)

theorem fromHistory (r : Labels) (B : Nat) (A : Nat → Ty) (i n : Nat)
    (lt : i < n) (wf : (A i).ok (B+i)) :
    mark (assign r B A n) 0 (.var (B+i)) = send i (mark (assign r B A n) 0 (A i)) := by
  have old : mark (assign r B A n) 0 (A i) = mark (assign r B A i) 0 (A i) := by
    cases u : A i with
    | var x =>
      rw [u] at wf
      simp only [mark,Nat.not_lt_zero, Nat.sub_zero, if_false]
      rw [stable r B A (Nat.le_of_lt lt) wf]
    | _ => rfl
  rw [old]
  simp only [mark,Nat.not_lt_zero,Nat.sub_zero,if_false]
  rw [stable r B A (i:=i+1) lt (by omega),assign]
  simp only [if_true]
  cases A i with
  | var x =>
    simp only [mark,Nat.not_lt_zero,Nat.sub_zero,if_false]
    cases assign r B A i x <;> rfl
  | _ => rfl

#print axioms fromHistory
#check fromHistory

#print axioms replay
#print axioms same
#check replay
#check same
end SamePass

````
