# cert/Sides.lean · conditional replay test

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import NumberedTree
import Origin
open F17 FirstPass

namespace Cut17.Numbered
set_option maxHeartbeats 1600000

/-- The whole-prefix comparison uses only incidents in written syntax.
    It assigns every newly allocated choice and gate the demanded bit. -/
structure Ink where
  bit : Nat → Bool
  gate : Nat → Bool

def Talks (p : Ink) (q : Bool) (d : Ty) (w : List Nat) : Prop :=
  d.ok w.length ∧ ∀ i, slotAt d w i → p.bit i = q

def Respect (p : Ink) (e : Event) : Prop :=
  Talks p (p.gate e.tag.birth) e.written e.tag.slots ∧
  (∀ i, e.start ≤ i → i < e.finish → p.bit i = p.gate e.tag.birth) ∧
  (∀ i, e.first ≤ i → i < e.limit → p.gate i = p.gate e.tag.birth)

def flips (p : Ink) : A → Bool
  | .rx i a => p.bit i ^^ flips p a
  | _ => false

/-- Permit arbitrary restrictions on a bare name's original bit.
    No restriction at all on an opaque compound. -/
def Bare (p : Ink) (B : Nat → Bool → Prop) (q : Bool) (a : A) : Prop :=
  ∀ y, full a = .ext y → B y (q ^^ flips p a)

theorem bareRead {p B q s} (h : ∀ i, Bare p B q (s i)) (t : Ty) :
    Bare p B q (at0 s t) := by
  cases t with
  | var i => simpa [at0,FirstPass.read] using h i
  | _ => intro y eq; cases eq

/-- R observes one reference with its actual label and region.
    The code case includes the saved values, including delayed gates. -/
def Side (p : Ink) (B : Nat → Bool → Prop) (R : Nat → Nat → Bool → Prop) :
    {v : V} → D v → Bool → Prop
  | .ref i _, .ref occ, q => R i occ q
  | .code _ s _, .code env, q => (∀ i, Bare p B q (s i)) ∧ ∀ i, Side p B R (env i) q
  | .gate _ _ _ _, .gate g _ x, q => Side p B R x (q ^^ p.gate g.birth)

/-- The region below a cast differs by its reception bit.
    The last bit is the region beyond the entire pending stack. -/
def Pending (p : Ink) (B : Nat → Bool → Prop) (R : Nat → Nat → Bool → Prop)
    (last : Bool) : {l : Fs} → Deck l → Bool → Prop
  | [], .nil, q => q = last
  | .arg _::_, .arg x z, q => Side p B R x q ∧ Pending p B R last z q
  | .inst a::_, .inst z, q => Bare p B q a ∧ Pending p B R last z q
  | .down i::_, .down z, q => Pending p B R last z (q ^^ p.bit i)
  | .up i::_, .up z, q => Pending p B R last z (q ^^ p.bit i)

variable {p : Ink} {B : Nat → Bool → Prop} {R : Nat → Nat → Bool → Prop}
    {q last : Bool}

theorem localSide {v l x u} {a : D v} {b : Deck l} {c : D x} {d : Deck u}
    (step : Move a b c d) (h : Side p B R a q) (s : Pending p B R last b q) :
    Side p B R c q ∧ Pending p B R last d q := by
  cases step with
  | fetch => exact ⟨h.2 _,s⟩
  | app => exact ⟨h,h,s⟩
  | lam =>
    refine ⟨⟨h.1,?_⟩,s.2⟩
    rintro (_|i)
    · exact s.1
    · exact h.2 i
  | inst => exact ⟨h,bareRead h.1 _,s⟩
  | gen =>
    refine ⟨⟨?_,h.2⟩,s.2⟩
    rintro (_|i)
    · exact s.1
    · exact h.1 i

theorem twice (q c : Bool) : ((q ^^ c) ^^ c) = q := by cases q <;> cases c <;> rfl

theorem endSide {a b l u i} {z : Deck l} {r : Deck u}
    (endAt : Ending (_a:=a) (_b:=b) z r) (pair : a = .rx i b ∨ b = .rx i a)
    (h : Pending p B R last z q) : Pending p B R last r (q ^^ p.bit i) := by
  cases endAt with
  | keep => rcases pair with e|e <;> cases e
  | down =>
    rcases pair with e|e
    · cases e
      simp only [Pending,twice]; exact h
    · cases e
  | cancel =>
    rcases pair with e|e
    · cases e
    · cases e; exact h
  | up =>
    rcases pair with e|e
    · cases e
    · cases e
      simp only [Pending,twice]; exact h

theorem openSide {ev path d s t w pos n j l u m k c} {z : Deck l} {r : Deck u}
    (op : Opening ev path d s t w pos n j z r m k) (al : Aligned s t w)
    (valid : Talks p c d w)
    (cs : ∀ i, n ≤ i → i < j → p.bit i = c)
    (gs : ∀ i, m ≤ i → i < k → p.gate i = c)
    (h : Pending p B R last z q) : Pending p B R last r (q ^^ c) := by
  induction op with
  | @stop i s t w pos n l u m z r e =>
    have lt : i < w.length := valid.1
    have ix : w[i]? = some w[i] := List.getElem?_eq_getElem lt
    have pair := al i
    rw [ix] at pair
    have col := valid.2 w[i] ⟨Nat.zero_le _,ix⟩
    rw [← col]
    exact endSide e pair h
  | @arr a d s t w pos n j l u x m k v z r ok sub ih =>
    have b := bounds sub
    refine ⟨?_,ih al ⟨valid.1.2,fun i used => valid.2 i (.inr used)⟩ cs
      (fun i lt => gs i (by omega)) h.2⟩
    simp only [Side,gs m (Nat.le_refl _) b.2,twice]
    exact h.1
  | @all d s t w pos n j l u a m k z r sub ih =>
    have b := bounds sub
    have now := cs n (Nat.le_refl _) b.1
    refine ⟨?_,ih (extend al n a) ⟨?_,?_⟩ (fun i lt => cs i (by omega)) gs h.2⟩
    · intro y e
      rw [flips,now,← Bool.xor_assoc,twice]
      exact h.1 y e
    · exact valid.1
    · intro i used
      by_cases e : i = n
      · exact e.symm ▸ now
      · exact valid.2 i (older e used)

/-- Only demands after the cut must inherit their entering colour.
    Demands at or below the old history length are compared by suffix. -/
def Since (p : Ink) (past hist : List Event) : Prop :=
  ∀ front e back, hist = front ++ e :: back → past.length ≤ back.length → Respect p e

def total (p : Ink) (hist : List Event) : Bool :=
  hist.foldr (fun e b => p.gate e.tag.birth ^^ b) false

def change (p : Ink) (past hist : List Event) : Bool := total p past ^^ total p hist

theorem follow {v l n m past z f j k hist} {a : D v} {b : Deck l} {c : D z} {e : Deck f}
    (r : Run n m past j k hist a b c e) (paint : Since p past hist)
    (h : Side p B R a q) (s : Pending p B R last b q) :
    Side p B R c (q ^^ change p past hist) ∧ Pending p B R last e (q ^^ change p past hist) := by
  induction r generalizing q with
  | done =>
    simp only [change,Bool.xor_self,Bool.xor_false]
    exact ⟨h,s⟩
  | step _ _ mv _ ih =>
    obtain ⟨a,b⟩ := localSide mv h s
    exact ih paint a b
  | @gate d s₁ t x l n j u m h' k y z f hist past g ok a b c e r ready jump op sub ih =>
    let ev : Event := ⟨g,d,s₁,t,n,j,m,h'⟩
    obtain ⟨more,eq⟩ := (history sub).2.2
    obtain ⟨va,cs,gs⟩ := paint more ev past eq (Nat.le_refl _)
    have rest : Since p (ev::past) hist := by
      intro a b c e lt
      apply paint a b c e
      simp at lt; omega
    have next := ih rest (q:=q ^^ p.gate g.birth) h (openSide op ok va cs gs s)
    have same : (q ^^ p.gate g.birth ^^ change p (ev::past) hist) = (q ^^ change p past hist) := by
      have e : total p (ev::past) = (p.gate g.birth ^^ total p past) := rfl
      rw [change,change,e]
      cases q <;> cases p.gate g.birth <;> cases total p past <;> cases total p hist <;> rfl
    rw [same] at next
    exact next

/-- Keep the exact final type, including every reception token.
    Neither W nor Fit alone names the result below the tail casts. -/
inductive Outcome : A → Fs → A → Prop where
  | nil {a} : Outcome a [] a
  | up {a i l z} : Outcome (.rx i a) l z → Outcome a (.up i::l) z
  | down {a i l z} : Outcome a l z → Outcome (.rx i a) (.down i::l) z
  | arg {a b x l z} : W x a → Outcome b l z → Outcome (.arr a b) (.arg x::l) z
  | inst {d a l z} : FirstPass.ok 0 a → Outcome (plug 0 a d) l z → Outcome (.all d) (.inst a::l) z

theorem outTurn {a b l u z} (turn : Turn a b l u) (h : Outcome b l z) :
    Outcome a u z := by
  cases turn with
  | keep => exact h
  | down => exact .down h
  | cancel => cases h; assumption
  | up => exact .up h

theorem outJump {d s t n l j u z} (h : Jump d s t n l j u)
    (g : Good s t) (a : Outcome (at0 t d) l z) : Outcome (at0 s d) u z := by
  induction h with
  | done turn =>
    simp only [at0,FirstPass.read,Nat.not_lt_zero,if_false,Nat.sub_zero] at *
    exact outTurn turn a
  | arr _ ih =>
    cases a with
    | arg w tail => exact .arg (.gate (rev g) w) (ih g tail)
  | @all d s t n l j u x _ ih =>
    cases a with
    | inst safe tail =>
      rw [openRead g.2.1] at tail
      refine .inst safe ?_
      rw [openRead g.1]
      exact ih (grow g safe n) tail

theorem outLocal {v l x u a z} (h : Local v l x u)
    (wt : W v a) (out : Outcome a l z) : ∃ b, W x b ∧ Outcome b u z := by
  cases h with
  | fetch =>
    cases wt with | code ty _ env => cases ty with | var e => exact ⟨_,env _ _ e,out⟩
  | app =>
    cases wt with | code ty o env =>
      cases ty with | app f x => exact ⟨_,.code f o env,.arg (.code x o env) out⟩
  | inst =>
    cases wt with | code ty o env =>
      cases ty with
      | inst f _ =>
        rw [instRead,at0,← openRead o] at out
        exact ⟨_,.code f o env,.inst (well o 0 _) out⟩
  | lam =>
    cases wt with | code ty o env =>
      cases ty with
      | lam _ body =>
        cases out with
        | arg w tail =>
          refine ⟨_,.code body o ?_,tail⟩
          intro i a e
          cases i with
          | zero => simp at e; subst a; exact w
          | succ i => exact env i a e
  | gen =>
    cases wt with | @code n g m d s e ty o env =>
      cases ty with
      | gen body =>
        cases out with
        | inst good tail =>
          rw [openRead o] at tail
          refine ⟨_,.code body (push o good) ?_,tail⟩
          intro i b h
          rw [List.getElem?_map] at h
          cases eq : g[i]? with
          | none => simp [eq] at h
          | some t =>
            simp [eq] at h
            subst b
            rw [at0,liftRead]
            exact env i t eq

theorem result {v l n j x u a z} (r : Exec v l n j x u)
    (w : W v a) (h : Outcome a l z) : ∃ b, W x b ∧ Outcome b u z := by
  induction r generalizing a with
  | done => exact ⟨_,w,h⟩
  | step _ mv _ ih =>
    obtain ⟨_,b,t⟩ := outLocal mv w h
    exact ih b t
  | gate _ jp _ ih =>
    cases w with | gate g sub => exact ih sub (outJump jp g h)

/-- Stop at the end of the written type. In a recorded traversal
    this leaves only administrative conversions. -/
def tip (s : Env) (j : Nat) : Ty → A
  | .var i => s i
  | .arr _ d => tip s (j+1) d
  | .all d => tip (add s (.ext j)) (j+1) d

theorem inputResult {s} (a : Safe s) (j d) :
    Outcome (at0 s d) (enter s j d) (tip s j d) := by
  induction d generalizing s j with
  | var i => simp only [enter,tip,at0,FirstPass.read,Nat.not_lt_zero,if_false,Nat.sub_zero]; exact .nil
  | arr _ _ _ ih => exact .arg (.ref (well a 0 _)) (ih a _)
  | all _ ih =>
    refine .inst trivial ?_
    rw [openRead a]
    exact ih (push a (a:=.ext _) trivial) _

/-- All written type operands in order, before projecting receptions. -/
inductive Spine (p : Ink) (B : Nat → Bool → Prop) (q : Bool) :
    Ty → Nat → Env → Fs → A → Prop where
  | terminal {i j s l a} : drop l = [] → a = s i → Spine p B q (.var i) j s l a
  | arg {a d j s x l z} : Spine p B q d (j+1) s l z →
      Spine p B q (.arr a d) j s (.arg x::l) z
  | inst {d j s a l z} : full a = .ext j → B j (q ^^ flips p a) →
      Spine p B q d (j+1) (add s a) l z → Spine p B q (.all d) j s (.inst a::l) z

theorem casts {l z a} {b : Deck l} (o : Outcome a l z) (nil : drop l = [])
    (pend : Pending p B R last b q) : (q ^^ flips p a) = (last ^^ flips p z) := by
  induction o generalizing q with
  | nil =>
    cases b
    have h : q = last := pend
    rw [h]
  | @up a i l z h ih =>
    cases b with
    | up b =>
      have e := ih (b:=b) (q:=q ^^ p.bit i) nil pend
      rwa [flips,← Bool.xor_assoc,twice] at e
  | @down a i l z h ih =>
    cases b with
    | down b =>
      rw [flips,← Bool.xor_assoc]
      exact ih (b:=b) nil pend
  | arg | inst => cases nil

theorem readSpine {s j d l z} {b : Deck l} (safe : Safe s)
    (fit : Fit (at0 s d) l) (o : Outcome (at0 s d) l z) (shape : Shape d j (drop l))
    (pend : Pending p B R last b q) :
    ∃ a, Spine p B q d j s l a ∧ (q ^^ flips p a) = (last ^^ flips p z) := by
  induction d generalizing s j l with
  | var i =>
    have done : drop l = [] := by generalize drop l = f at *; cases shape; rfl
    simp only [at0,FirstPass.read,Nat.not_lt_zero,if_false,Nat.sub_zero] at o
    exact ⟨_,.terminal done rfl,casts o done pend⟩
  | arr a d _ ih =>
    cases fit with
    | stop h => exact False.elim (terminal h)
    | app w ft =>
      cases o with
      | arg _ tail =>
        cases b with
        | arg x b =>
          simp only [drop] at shape
          cases shape with
          | app sh =>
            obtain ⟨a,sp,e⟩ := ih (b:=b) safe ft tail sh pend.2
            exact ⟨_,.arg sp,e⟩
  | all d ih =>
    cases fit with
    | stop h => exact False.elim (terminal h)
    | @inst _ a l good ft =>
      cases o with
      | inst _ tail =>
        cases b with
        | inst b =>
          simp only [drop] at shape
          generalize eq : full a = x at shape
          cases shape with
          | inst sh =>
            rw [openRead safe] at tail ft
            obtain ⟨_,sp,e⟩ := ih (b:=b) (push safe good) ft tail sh pend.2
            exact ⟨_,.inst eq (pend.1 _ eq) sp,e⟩

theorem supply {s j d} (bt : ∀ k, j ≤ k → k < j + width d → B k q)
    (rf : ∀ k, j ≤ k → k < j + width d → R k k q) :
    Pending p B R q (entry s j d) q := by
  induction d generalizing s j with
  | var => exact rfl
  | arr a b _ ih =>
    simp only [width] at bt rf
    exact ⟨rf _ (by omega) (by omega),ih (fun k l b => bt k (by omega) (by omega))
      (fun k l b => rf k (by omega) (by omega))⟩
  | all b ih =>
    simp only [width] at bt rf
    refine ⟨?_,ih (fun k l b => bt k (by omega) (by omega))
      (fun k l b => rf k (by omega) (by omega))⟩
    intro y e
    cases e
    simpa [flips] using bt j (Nat.le_refl _) (by omega)

theorem sameSide {s d l j z k c a w x} {deck : Deck l} {label : D x}
    (sp : Spine p B q d j s l z) (pick : Pick (showEnv s) d (drop l) k c a w)
    (sel : Selected deck k label) (pend : Pending p B R last deck q) :
    Side p B R label q := by
  induction sp generalizing k c a w with
  | terminal => cases pick
  | arg _ ih =>
    cases deck with
    | arg v deck =>
      cases pick with
      | here => cases sel; exact pend.1
      | later pick =>
        cases sel with | arg s => exact ih pick s pend.2
  | @inst d j s a l z _ _ _ ih =>
    cases deck with
    | inst deck =>
      simp only [drop] at pick
      cases pick with
      | all _ pick =>
        rw [← pushEnv] at pick
        cases sel with | inst s => exact ih pick s pend.2

/-- Read both comparisons on the very same invocation. The left side of
    the equation is the colour of the contributing head with its terminal
    transfers. The right side comes from the actual incoming type.
    The Spine also tests every type application, vacuous ones included. -/
theorem atHead {v s t d i j n m past l occ k h hist} {seed : D v} {deck : Deck l}
    (ss : Safe s) (st : Safe t) (wt : W v (at0 s d))
    (r : Run (z:=.ref i (at0 t d)) n m past k h hist seed (entry s j d) (.ref occ) deck)
    (ft : Fit (at0 t d) l) (sh : Shape d j (drop l))
    (paint : Since p past hist) (side : Side p B R seed q)
    (bt : ∀ x, j ≤ x → x < j + width d → B x q)
    (rf : ∀ x, j ≤ x → x < j + width d → R x x q) :
    let u := q ^^ change p past hist
    R i occ u ∧ Pending p B R q deck u ∧
      ∃ a, Spine p B u d j t l a ∧ (u ^^ flips p a) = (q ^^ flips p (tip s j d)) := by
  obtain ⟨head,pend⟩ := follow r paint side (supply bt rf)
  obtain ⟨b,endRef,res⟩ := result r.forget wt (inputResult ss j d)
  cases endRef
  exact ⟨head,pend,readSpine st ft res sh pend⟩

theorem relax {v} {a : D v} {B' : Nat → Bool → Prop} {R' : Nat → Nat → Bool → Prop}
    (h : Side p B R a q) (b : ∀ y u, B y u → B' y u) (r : ∀ i o u, R i o u → R' i o u) :
    Side p B' R' a q := by
  induction a generalizing q with
  | ref => exact r _ _ _ h
  | code env ih => exact ⟨fun i y e => b _ _ (h.1 i y e),fun i => ih _ (h.2 i)⟩
  | gate g _ _ ih => exact ih h

def Old (j : Nat) (x : Nat) (_ : Bool) := x < j
def Earlier (j : Nat) (R : Nat → Nat → Bool → Prop) (i o : Nat) (b : Bool) :=
  i < j ∧ R i o b
def Expect (i : Nat) (q : Bool) (x _ : Nat) (b : Bool) := x = i → b = q
def RangeBit (j u : Nat) (q : Bool) (x : Nat) (b : Bool) :=
  x < u ∧ (j ≤ x → b = q)

/-- At every written universal the listed operand is the very fresh
    variable for that position. Its actual reception parity equals c. -/
inductive Transfers (p : Ink) (c : Bool) : Ty → Nat → Env → Fs → A → Prop where
  | terminal {i j s l a} : drop l = [] → a = s i → Transfers p c (.var i) j s l a
  | arg {a d j s x l z} : Transfers p c d (j+1) s l z →
      Transfers p c (.arr a d) j s (.arg x::l) z
  | inst {d j s a l z} : full a = .ext j → flips p a = c →
      Transfers p c d (j+1) (add s a) l z → Transfers p c (.all d) j s (.inst a::l) z

theorem toTransfers {j u d s l z start} (c : Bool)
    (h : Spine p (RangeBit start u q) (q ^^ c) d j s l z) (le : start ≤ j) :
    Transfers p c d j s l z := by
  induction h with
  | terminal a b => exact .terminal a b
  | arg _ ih => exact .arg (ih (by omega))
  | @inst d j s a l z eq bit _ ih =>
    refine .inst eq ?_ (ih (by omega))
    have e := bit.2 le
    revert e
    generalize flips p a = b
    cases q <;> cases c <;> cases b <;> decide

/-- A single-pass version of the two equalities for a whole-prefix
    colouring. The initial occurrence need not have a known colour.
    Every argument starts at the head side and expects the other
    endpoint (the side which supplied that argument). -/
theorem onePass {v s t d i j n m past l occ k h hist} {seed : D v} {deck : Deck l}
    (ss : Safe s) (st : Safe t) (wt : W v (at0 s d)) (lt : i < j)
    (r : Run (z:=.ref i (at0 t d)) n m past k h hist seed (entry s j d) (.ref occ) deck)
    (ft : Fit (at0 t d) l) (sh : Shape d j (drop l))
    (paint : Since p past hist) (side : Side p (Old j) (Earlier j R) seed q) :
    let c := change p past hist
    R i occ (q ^^ c) ∧
    (∃ a, Transfers p c d j t l a ∧ (flips p a ^^ flips p (tip s j d)) = c) ∧
    ∀ {u b g w x} {label : D x}, Pick (showEnv t) d (drop l) u b g w →
      Selected deck u label →
      Side p (Old (j+width d)) (Earlier (j+width d) (Expect (j+u) q)) label (q ^^ c) := by
  let top := j+width d
  let rr := fun x o b => RangeBit j top q x b ∧ (x < j → R x o b)
  have lifted : Side p (RangeBit j top q) rr seed q := by
    apply relax side
    · intro x u e
      unfold Old at e
      exact ⟨by omega,fun l => by omega⟩
    · intro x o u e
      exact ⟨⟨Nat.lt_of_lt_of_le e.1 (Nat.le_add_right _ _),fun l => False.elim (Nat.not_le_of_gt e.1 l)⟩,
        fun _ => e.2⟩
  obtain ⟨head,pend,a,sp,eq⟩ := atHead ss st wt r ft sh paint lifted
    (fun _ _ b => ⟨b,fun _ => rfl⟩) (fun x l b => ⟨⟨b,fun _ => rfl⟩,fun e => by omega⟩)
  refine ⟨head.2 lt,⟨a,toTransfers _ sp (Nat.le_refl _),?_⟩,?_⟩
  · clear_value top
    revert eq
    generalize change p past hist = c
    generalize flips p a = a'
    generalize flips p (tip s j d) = b'
    cases q <;> cases c <;> cases a' <;> cases b' <;> decide
  · intro u b g w x label pick sel
    apply relax (sameSide sp pick sel pend)
    · exact fun _ _ e => e.1
    · intro y o z e
      exact ⟨e.1.1,fun eq => e.1.2 (by omega)⟩

/-- The child's required reference comes from the earlier supply.
    Consequently the very same difference c recurs at every descendant. -/
theorem nextPass {v s t d i j n m past l occ k h hist c} {seed : D v} {deck : Deck l}
    (ss : Safe s) (st : Safe t) (wt : W v (at0 s d)) (lt : i < j)
    (r : Run (z:=.ref i (at0 t d)) n m past k h hist seed (entry s j d) (.ref occ) deck)
    (ft : Fit (at0 t d) l) (sh : Shape d j (drop l))
    (paint : Since p past hist)
    (side : Side p (Old j) (Earlier j (Expect i (q ^^ c))) seed q) :
    change p past hist = c ∧
    (∃ a, Transfers p c d j t l a ∧ (flips p a ^^ flips p (tip s j d)) = c) ∧
    ∀ {u b g w x} {label : D x}, Pick (showEnv t) d (drop l) u b g w →
      Selected deck u label →
      Side p (Old (j+width d)) (Earlier (j+width d) (Expect (j+u) q)) label (q ^^ c) := by
  obtain ⟨head,rest⟩ := onePass ss st wt lt r ft sh paint side
  have eq : change p past hist = c := by
    have f := head rfl
    revert f
    generalize change p past hist = y
    cases q <;> cases c <;> cases y <;> decide
  rw [eq] at rest
  exact ⟨eq,rest⟩

theorem initial (u v : Ty) (e d : Tm) :
    Side p (Old 1) (Earlier 1 (fun _ _ _ => True)) (start u v e d) false := by
  have em (x : Bool) (j : Nat) : Bare p (Old 1) x (base j) := by
    intro y h
    cases h
    exact Nat.zero_lt_succ _
  have cl (t : Tm) (x : Bool) :
      Side p (Old 1) (Earlier 1 (fun _ _ _ => True)) (closedCode t) x :=
    ⟨em x,fun _ => ⟨Nat.zero_lt_succ _,trivial⟩⟩
  refine ⟨em _,?_⟩
  rintro (_|i)
  · refine ⟨em _,?_⟩
    rintro (_|i)
    · exact ⟨Nat.zero_lt_succ _,trivial⟩
    · exact cl _ _
  · exact cl _ _

/-- A real nonzero example. One arrow, two identical actual operands,
    and a hidden type inside a received compound. -/
example (ink : Ink) (i : Nat) (e : ink.bit i = true) (a : A) :
    flips ink (.rx i (.rx i a)) = flips ink a ∧
    flips ink (.rx i (.ext 4)) = true ∧
    flips ink (.arr (.rx i (.ext 4)) (.ext 4)) = false := by
  simp [flips,e]

#print axioms follow
#print axioms result
#print axioms onePass
#print axioms nextPass
end Cut17.Numbered

namespace Cut17.Numbered.Test
open F17 FirstPass
def d := Ty.all (.var 0)
def v := V.gate d base base (.ref 0 (at0 base d))
def seed : D v := .gate rootTag (by intro i; simp [rootTag]) (.ref 5)
def l : Fs := [.inst (.rx 0 (.ext 1)),.down 0]
def deck : Deck l := .inst (.down .nil)
def ev : Event := ⟨rootTag,d,base,base,0,1,1,1⟩
def paint : Ink := ⟨fun _ => true,fun _ => true⟩

theorem hit : Run (z:=.ref 0 (at0 base d)) 0 1 [] 1 1 [ev] seed (entry base 1 d) (.ref 5) deck := by
  have typed : W (.ref 0 (at0 base d)) (at0 base d) := .ref (well safe 0 _)
  have start : Ready v (enter base 1 d) :=
    ⟨_,.gate ⟨safe,safe,fun _ => .eq⟩ typed,startFit _ safe (fun _ => trivial) _ _⟩
  have fin : Ready (.ref 0 (at0 base d)) l :=
    ⟨_,typed,.inst trivial (.down (.stop (.done trivial)))⟩
  exact .gate start (.all (.done .down)) (.all (.stop .down)) (.done fin)

theorem yes : Since paint [] [ev] := by
  intro front e back eq _
  have h : e ∈ [ev] := eq ▸ (by simp : e ∈ front ++ e :: back)
  simp at h
  subst e
  exact ⟨⟨Nat.zero_lt_succ _,fun _ _ => rfl⟩,fun _ _ _ => rfl,fun _ _ _ => rfl⟩

example : ¬ Since ⟨fun _ => false,fun _ => true⟩ [] [ev] := by
  intro h
  cases (h [] ev [] rfl (Nat.le_refl _)).2.1 0 (Nat.le_refl _) (Nat.zero_lt_succ _)

theorem nonzero : ∃ a, Transfers paint true d 1 base l a ∧
    (flips paint a ^^ flips paint (tip base 1 d)) = true := by
  have side : Side paint (Old 1) (Earlier 1 (fun _ _ _ => True)) seed false :=
    ⟨Nat.zero_lt_succ _,trivial⟩
  have wt : W v (at0 base d) :=
    .gate ⟨safe,safe,fun _ => .eq⟩ (.ref (well safe 0 _))
  have ft : Fit (at0 base d) l := .inst trivial (.down (.stop (.done trivial)))
  exact (onePass safe safe wt (Nat.zero_lt_succ _) hit ft (.inst .endAt) yes side).2.1

#print axioms nonzero
end Cut17.Numbered.Test

````
