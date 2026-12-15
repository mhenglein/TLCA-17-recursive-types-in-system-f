# cert/Forest.lean · conditional replay test

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import Sides
open F17 FirstPass

namespace Cut17.Numbered
set_option maxHeartbeats 1500000

/-- Every arrow of the written spine emits one child.
    No private operand is inspected, even at a polymorphic terminal. -/
inductive Emits (ev : Nat) (path : List Nat) :
    Ty → List Nat → Nat → Nat → Nat → Ty → Tag → Prop where
  | here {b d w pos n m} : Emits ev path (.arr b d) w pos n m b ⟨m,pos::path,some ev,w⟩
  | skip {b d w pos n m a g} : Emits ev path d w (pos+1) n (m+1) a g →
      Emits ev path (.arr b d) w pos n m a g
  | all {d w pos n m a g} : Emits ev path d (n::w) pos (n+1) m a g →
      Emits ev path (.all d) w pos n m a g

def Children (e : Event) (ev : Nat) := Emits ev e.tag.path e.written e.tag.slots 0 e.start e.first

/-- The historical stock includes gates that are no longer live. -/
inductive Born (v : Ty) : List Event → Ty → Tag → Prop where
  | root : Born v [] v rootTag
  | prior {hist a g e} : Born v hist a g → Born v (e::hist) a g
  | fresh {hist a g e} : Children e hist.length a g → Born v (e::hist) a g

theorem address {ev path d w pos n m a g} (h : Emits ev path d w pos n m a g) :
    g.parent = some ev ∧ ∃ i, pos ≤ i ∧ g.path = i::path ∧ g.birth = m + (i-pos) := by
  induction h with
  | here => exact ⟨rfl,_,Nat.le_refl _,rfl,by simp⟩
  | skip _ ih =>
    obtain ⟨p,i,le,eq,b⟩ := ih
    exact ⟨p,i,by omega,eq,by omega⟩
  | all _ ih => exact ih

theorem olderSlot {ev path d w pos n m a g i} (h : Emits ev path d w pos n m a g)
    (lt : i < n) (used : slotAt a g.slots i) : slotAt d w i := by
  induction h with
  | here => exact .inl used
  | skip _ ih => exact .inr (ih lt used)
  | all _ ih => exact older (Nat.ne_of_lt lt) (ih (by omega) used)

theorem parent {v hist d g} (h : Born v hist d g) :
    (g = rootTag ∧ d = v) ∨ ∃ front e back, hist = front ++ e::back ∧
      g.parent = some back.length ∧ Children e back.length d g ∧
      ∃ i, g.path = i :: e.tag.path := by
  induction h with
  | root => exact .inl ⟨rfl,rfl⟩
  | prior _ ih =>
    rcases ih with h | ⟨f,e,b,rfl,u,w,x⟩
    · exact .inl h
    · exact .inr ⟨_::f,e,b,rfl,u,w,x⟩
  | fresh w =>
    obtain ⟨p,i,_,z,_⟩ := address w
    exact .inr ⟨[],_,_,rfl,p,w,i,z⟩

/-- The parent index singles out exactly one earlier event on a branch. -/
theorem uniqueParent {front back front' back' : List Event} {e e' : Event} {g : Tag}
    (a : g.parent = some back.length) (b : g.parent = some back'.length)
    (eq : front ++ e :: back = front' ++ e' :: back') : e = e' ∧ back = back' := by
  have le := Option.some.inj (a.symm.trans b)
  have len := congrArg List.length eq
  simp only [List.length_append,List.length_cons] at len
  have same : front.length = front'.length := by omega
  have t := congrArg (List.drop front.length) eq
  rw [List.drop_left,same,List.drop_left] at t
  exact List.cons.inj t

def Track (P : Ty → Tag → Prop) : {v : V} → D v → Prop
  | .ref .., .ref _ => True
  | .code .., .code env => ∀ i, Track P (env i)
  | .gate d .., .gate g _ x => P d g ∧ Track P x

def All (P : Ty → Tag → Prop) : {l : Fs} → Deck l → Prop
  | [], .nil => True
  | .arg _::_, .arg a b => Track P a ∧ All P b
  | .inst _::_, .inst b | .up _::_, .up b | .down _::_, .down b => All P b

variable {P Q : Ty → Tag → Prop}

theorem trackMono {v} {a : D v} (h : Track P a) (e : ∀ d g, P d g → Q d g) : Track Q a := by
  induction a with
  | ref => trivial
  | code _ ih => exact fun i => ih i (h i)
  | gate _ _ _ ih => exact ⟨e _ _ h.1,ih h.2⟩

theorem allMono {l} {b : Deck l} (h : All P b) (e : ∀ d g, P d g → Q d g) : All Q b := by
  induction b with
  | nil => trivial
  | arg _ _ ih => exact ⟨trackMono h.1 e,ih h.2⟩
  | _ _ ih => exact ih h

theorem selection {l x k} {b : Deck l} {a : D x} (h : All P b) (sel : Selected b k a) :
    Track P a := by
  induction sel with
  | here => exact h.1
  | arg _ ih => exact ih h.2
  | _ _ ih => exact ih h

theorem entering {s j d} : All P (entry s j d) := by
  induction d generalizing s j with
  | var => trivial
  | arr _ _ _ ih => exact ⟨trivial,ih⟩
  | all _ ih => exact ih

theorem originSeed (u v e d) : Track (Born v []) (start u v e d) := by
  have cl (x : Tm) : Track (Born v []) (closedCode x) := fun _ => trivial
  rintro (_|i)
  · refine ⟨.root,?_⟩
    rintro (_|i)
    · trivial
    · exact cl _
  · exact cl _

theorem moveKeep {v l x u} {a : D v} {b : Deck l} {c : D x} {d : Deck u}
    (mv : Move a b c d) (h : Track P a) (s : All P b) : Track P c ∧ All P d := by
  cases mv with
  | fetch => exact ⟨h _,s⟩
  | app => exact ⟨h,h,s⟩
  | lam =>
    refine ⟨?_,s.2⟩
    rintro (_|i)
    · exact s.1
    · exact h i
  | inst | gen => exact ⟨h,s⟩

theorem endKeep {a b l u} {z : Deck l} {r : Deck u}
    (e : Ending (_a:=a) (_b:=b) z r) (old : All P z) : All P r := by
  cases e <;> exact old

theorem openKeep {ev path d s t w pos n j l u m k} {z : Deck l} {r : Deck u}
    (op : Opening ev path d s t w pos n j z r m k)
    (new : ∀ a g, Emits ev path d w pos n m a g → P a g) (old : All P z) : All P r := by
  induction op with
  | stop e => exact endKeep e old
  | arr _ _ ih => exact ⟨⟨new _ _ .here,old.1⟩,ih (fun _ _ h => new _ _ (.skip h)) old.2⟩
  | all _ ih => exact ih (fun _ _ h => new _ _ (.all h)) old

def Bounded (n : Nat) (w : List Nat) := w.Nodup ∧ ∀ i ∈ w, i < n

theorem hereBound {n w} (h : Bounded n w) : Bounded (n+1) (n::w) := by
  refine ⟨List.nodup_cons.mpr ⟨fun e => Nat.lt_irrefl _ (h.2 _ e),h.1⟩,?_⟩
  intro i e
  rcases List.mem_cons.mp e with rfl|e
  · omega
  · have := h.2 i e; omega

theorem atBound {w i d n} (b : Bounded n w) (h : slotAt d w i) : i < n := by
  suffices f : ∀ t k, slotAt.seen w i t k → i < n from f d 0 h
  intro t
  induction t with
  | var a => exact fun _ h => b.2 _ (List.mem_of_getElem? h.2)
  | arr _ _ ih jh => exact fun k h => Or.elim h (ih k) (jh k)
  | all _ ih => exact fun k h => ih (k+1) h

def Fits (n m : Nat) (d : Ty) (g : Tag) :=
  g.birth < m ∧ Bounded n g.slots ∧ d.ok g.slots.length

theorem enlargeFit {n m j k d g} (f : Fits n m d g) (a : n ≤ j) (b : m ≤ k) :
    Fits j k d g := ⟨Nat.lt_of_lt_of_le f.1 b,
      ⟨f.2.1.1,fun i e => Nat.lt_of_lt_of_le (f.2.1.2 i e) a⟩,f.2.2⟩

theorem birthBound {ev path d s t w pos n j l u m k} {z : Deck l} {r : Deck u}
    (op : Opening ev path d s t w pos n j z r m k)
    (scope : d.ok w.length) (bound : Bounded n w)
    {a g} (em : Emits ev path d w pos n m a g) : m ≤ g.birth ∧ Fits j k a g := by
  induction op with
  | stop => cases em
  | @arr a d s t w pos n j l u x m k v z b ok sub ih =>
    cases em with
    | here =>
      have h := bounds sub
      exact ⟨Nat.le_refl _,h.2,⟨bound.1,fun i e =>
        Nat.lt_of_lt_of_le (bound.2 _ e) h.1⟩,scope.1⟩
    | skip em =>
      obtain ⟨b,t⟩ := ih scope.2 bound em
      exact ⟨by omega,t⟩
  | all _ ih =>
    cases em with | all em => exact ih scope (hereBound bound) em

/-- A history remembers even emitted gates that have been discarded.
    A later demand can only consume a previously emitted gate or the root. -/
inductive Forest (v : Ty) : Nat → Nat → List Event → Prop where
  | base : v.ok 0 → Forest v 0 1 []
  | add {n m past j k g d s t l u} {b : Deck l} {c : Deck u} :
      Forest v n m past → Born v past d g →
      Opening past.length g.path d s t g.slots 0 n j b c m k →
      Forest v j k (⟨g,d,s,t,n,j,m,k⟩::past)

theorem scope {v n m hist d g} (f : Forest v n m hist) (a : Born v hist d g) :
    Fits n m d g := by
  induction f generalizing d g with
  | base o =>
    cases a with
    | root => exact ⟨Nat.zero_lt_succ _,⟨List.nodup_nil,by simp [rootTag]⟩,o⟩
  | add _ used op ih =>
    cases a with
    | prior w => exact enlargeFit (ih w) (bounds op).1 (bounds op).2
    | fresh w => exact (birthBound op (ih used).2.2 (ih used).2.1 w).2

theorem runForest {v l n m past x f j k hist t} {a : D v} {b : Deck l} {c : D x} {e : Deck f}
    (r : Run n m past j k hist a b c e)
    (h : Forest t n m past) (head : Track (Born t past) a) (args : All (Born t past) b) :
    Forest t j k hist ∧ Track (Born t hist) c ∧ All (Born t hist) e := by
  induction r with
  | done => exact ⟨h,head,args⟩
  | step _ _ mv _ ih =>
    obtain ⟨c,d⟩ := moveKeep mv head args
    exact ih h c d
  | gate _ _ op _ ih =>
    apply ih (.add h head.1 op) (trackMono head.2 fun _ _ old => .prior old)
    exact openKeep op (fun _ _ new => .fresh new) (allMono args fun _ _ old => .prior old)

theorem uniqueEmit {ev path d w pos n m a g b h}
    (x : Emits ev path d w pos n m a g) (y : Emits ev path d w pos n m b h)
    (eq : g.birth = h.birth) : a = b ∧ g = h := by
  induction x generalizing b h with
  | here =>
    cases y with
    | here => exact ⟨rfl,rfl⟩
    | skip y =>
      obtain ⟨_,i,_,_,e⟩ := address y
      simp only at eq; omega
  | skip x ih =>
    cases y with
    | here =>
      obtain ⟨_,i,_,_,e⟩ := address x
      simp only at eq; omega
    | skip y => exact ih y eq
  | all _ ih =>
    cases y with | all y => exact ih y eq

theorem uniqueBirth {v n m hist a g b h} (f : Forest v n m hist)
    (x : Born v hist a g) (y : Born v hist b h) (eq : g.birth = h.birth) : a = b ∧ g = h := by
  induction f with
  | base => cases x; cases y; exact ⟨rfl,rfl⟩
  | add f used op ih =>
    have fit := scope f used
    cases x with
    | prior x =>
      cases y with
      | prior y => exact ih x y
      | fresh y =>
        have := (scope f x).1
        have := (birthBound op fit.2.2 fit.2.1 y).1
        omega
    | fresh x =>
      cases y with
      | prior y =>
        have := (scope f y).1
        have := (birthBound op fit.2.2 fit.2.1 x).1
        omega
      | fresh y => exact uniqueEmit x y eq

/-- Pairwise constancy on each written clique. This condition includes
    singletons and permits a suffix starting at choice number keep. -/
def ClosedBits (v : Ty) (hist : List Event) (keep : Nat) (b : Nat → Bool) : Prop :=
  ∀ a g, Born v hist a g → ∀ i j, keep ≤ i → keep ≤ j →
    slotAt a g.slots i → slotAt a g.slots j → b i = b j

def Coloured (v : Ty) (hist : List Event) (keep : Nat) (p : Ink) : Prop :=
  ∀ a g, Born v hist a g → ∀ i, keep ≤ i → slotAt a g.slots i → p.bit i = p.gate g.birth

/-- A gate without a retained incident bit-one choice starts at zero.
    In particular a copied root under a positive gate still starts at zero. -/
def Meets (v : Ty) (hist : List Event) (keep : Nat) (b : Nat → Bool) (r : Nat) : Prop :=
  ∃ a g, Born v hist a g ∧ g.birth = r ∧ ∃ i, keep ≤ i ∧ slotAt a g.slots i ∧ b i = true

noncomputable def cutInk (v : Ty) (hist : List Event) (keep : Nat) (b : Nat → Bool) : Ink := by
  classical
  exact ⟨b,fun r => decide (Meets v hist keep b r)⟩

theorem gateBit {v hist keep b r} :
    (cutInk v hist keep b).gate r = true ↔ Meets v hist keep b r := by
  classical
  simp [cutInk]

theorem cutValid {v hist keep b n m} (f : Forest v n m hist) (h : ClosedBits v hist keep b) :
    Coloured v hist keep (cutInk v hist keep b) := by
  intro a g old i le hit
  change b i = _
  cases eq : b i with
  | true => exact (gateBit.mpr ⟨_,_,old,rfl,i,le,hit,eq⟩).symm
  | false =>
    suffices no : ¬ (cutInk v hist keep b).gate g.birth = true by
      cases e : (cutInk v hist keep b).gate g.birth <;> simp_all
    intro pos
    obtain ⟨c,q,born,same,j,lj,other,on⟩ := gateBit.mp pos
    obtain ⟨rfl,rfl⟩ := uniqueBirth f born old same
    have e := h _ _ old i j le lj hit other
    simp [on,eq] at e

def Retain (n m : Nat) (p r : Ink) :=
  (∀ i, i < n → r.bit i = p.bit i) ∧ (∀ i, i < m → r.gate i = p.gate i)

def fill (p : Ink) (n m : Nat) (c : Bool) : Ink :=
  ⟨fun i => if i < n then p.bit i else c,fun i => if i < m then p.gate i else c⟩

theorem inherited {v n m past j k g d s t l u keep p} {b : Deck l} {c : Deck u}
    (f : Forest v n m past) (born : Born v past d g)
    (op : Opening past.length g.path d s t g.slots 0 n j b c m k)
    (old : Coloured v past keep p) :
    Coloured v (⟨g,d,s,t,n,j,m,k⟩::past) keep (fill p n m (p.gate g.birth)) := by
  intro a z w i le hit
  cases w with
  | prior w =>
    have af := scope f w
    simp only [fill,if_pos af.1,if_pos (atBound af.2.1 hit)]
    exact old _ _ w i le hit
  | fresh w =>
    have gf := scope f born
    have bound := (birthBound op gf.2.2 gf.2.1 w).1
    simp only [fill,if_neg (Nat.not_lt_of_ge bound)]
    split
    · next lt => exact old _ _ born i le (olderSlot w lt hit)
    · rfl

def After (keep : Nat) (p : Ink) (e : Event) : Prop :=
  (∀ i, keep ≤ i → slotAt e.written e.tag.slots i → p.bit i = p.gate e.tag.birth) ∧
  e.written.ok e.tag.slots.length ∧
  (∀ i, e.start ≤ i → i < e.finish → p.bit i = p.gate e.tag.birth) ∧
  (∀ i, e.first ≤ i → i < e.limit → p.gate i = p.gate e.tag.birth)

def Segment (keep : Nat) (p : Ink) (past hist : List Event) : Prop :=
  ∀ front e back, hist = front ++ e :: back → past.length ≤ back.length → After keep p e

theorem whole {p past hist} (a : Segment 0 p past hist) : Since p past hist := by
  intro front e back h l
  obtain ⟨slot,sc,cs,gs⟩ := a front e back h l
  exact ⟨⟨sc,fun i => slot i (Nat.zero_le _)⟩,cs,gs⟩

/-- Extend the old assignment through the actual run without replacing
    any old birth or reception. All historical cliques are retained. -/
theorem propagate {v l n m past x f j k hist t p keep}
    {a : D v} {b : Deck l} {c : D x} {e : Deck f}
    (r : Run n m past j k hist a b c e)
    (h : Forest t n m past) (head : Track (Born t past) a) (args : All (Born t past) b)
    (old : Coloured t past keep p) :
    ∃ u, Retain n m p u ∧ Coloured t hist keep u ∧ Segment keep u past hist := by
  induction r generalizing p with
  | @done v l n m past a b ready =>
    refine ⟨p,⟨fun _ _ => rfl,fun _ _ => rfl⟩,old,?_⟩
    intro front e back eq le
    have len := congrArg List.length eq
    simp only [List.length_append,List.length_cons] at len
    omega
  | step _ _ mv _ ih =>
    obtain ⟨c,d⟩ := moveKeep mv head args
    exact ih h c d old
  | @gate d s t' x l n j u m h' k y z f hist past g ok a b c e r ready jump op sub ih =>
    let ev : Event := ⟨g,d,s,t',n,j,m,h'⟩
    have f' : Forest t j h' (ev::past) := .add h head.1 op
    have stack : All (Born t (ev::past)) c :=
      openKeep op (fun _ _ new => .fresh new) (allMono args fun _ _ old => .prior old)
    obtain ⟨u,⟨bits,gates⟩,cl,next⟩ := ih f'
      (trackMono head.2 fun _ _ old => .prior old) stack (inherited h head.1 op old)
    have low := bounds op
    have stay : Retain n m p u := by
      constructor
      · intro i lt
        rw [bits i (by omega)]
        exact if_pos lt
      · intro i lt
        rw [gates i (by omega)]
        exact if_pos lt
    refine ⟨u,stay,cl,?_⟩
    intro front event back eq le
    by_cases lt : past.length < back.length
    · exact next _ _ _ eq lt
    obtain ⟨more,same⟩ := (history sub).2.2
    have key : ({birth := 0,path := [],parent := some past.length,slots := []} : Tag).parent =
        some back.length := congrArg some (by omega : past.length = back.length)
    have link : more ++ ev :: past = front ++ event :: back := same.symm.trans eq
    obtain ⟨rfl,rfl⟩ := uniqueParent rfl key link
    have gf := scope h head.1
    have gate := stay.2 _ gf.1
    refine ⟨?_,gf.2.2,?_,?_⟩
    · intro i le hit
      change u.bit i = u.gate g.birth
      rw [stay.1 _ (atBound gf.2.1 hit),gate]
      exact old _ _ head.1 i le hit
    · intro i ge lt'
      change u.bit i = u.gate g.birth
      rw [bits _ lt',gate]
      exact if_neg (Nat.not_lt_of_ge ge)
    · intro i ge lt'
      change u.gate i = u.gate g.birth
      rw [gates _ lt',gate]
      exact if_neg (Nat.not_lt_of_ge ge)

theorem retint {v a n m past t p u q j R} (valid : Forest t n m past)
    (h : Track (Born t past) (a : D v)) (old : Retain n m p u)
    (orig : Side p (Old j) R a q) : Side u (Old j) R a q := by
  induction a generalizing q with
  | ref => exact orig
  | code env ih =>
    refine ⟨?_,fun i => ih i (h i) (orig.2 i)⟩
    exact fun i y eq => orig.1 i y eq
  | gate g _ _ ih =>
    simp only [Side,old.2 _ (scope valid h.1).1]
    exact ih h.2 orig

/-- The colouring premise of onePass is discharged by the stock of
    written gates. No later event has to be coloured in advance. -/
theorem paintedPass {t v s a d i j n m past l occ k h hist p q R}
    {seed : D v} {deck : Deck l}
    (ss : Safe s) (st : Safe a) (wt : W v (at0 s d)) (lt : i < j)
    (r : Run (z:=.ref i (at0 a d)) n m past k h hist seed (entry s j d) (.ref occ) deck)
    (ft : Fit (at0 a d) l) (sh : Shape d j (drop l))
    (valid : Forest t n m past) (live : Track (Born t past) seed)
    (old : Coloured t past 0 p) (side : Side p (Old j) (Earlier j R) seed q) :
    Forest t k h hist ∧ ∃ ink, Retain n m p ink ∧ Coloured t hist 0 ink ∧ Since ink past hist ∧
    let c := change ink past hist
    R i occ (q ^^ c) ∧
    (∃ z, Transfers ink c d j a l z ∧ (flips ink z ^^ flips ink (tip s j d)) = c) ∧
    ∀ {u b g w x} {label : D x}, Pick (showEnv a) d (drop l) u b g w →
      Selected deck u label → Track (Born t hist) label ∧
      Side ink (Old (j+width d)) (Earlier (j+width d) (Expect (j+u) q)) label (q ^^ c) := by
  obtain ⟨f,_,stack⟩ := runForest r valid live entering
  obtain ⟨ink,keep,col,new⟩ := propagate r valid live entering old
  have since := whole new
  obtain ⟨ref,pass,children⟩ := onePass ss st wt lt r ft sh since (retint valid live keep side)
  exact ⟨f,ink,keep,col,since,ref,pass,fun pick sel => ⟨selection stack sel,children pick sel⟩⟩

/-- The first comparison at a cut may use an arbitrary clique-constant
    bit on the entire prefix. No side condition on a reference label. -/
theorem startCut {v j n m past t b q} {a : D v}
    (valid : Forest t n m past) (bits : ClosedBits t past 0 b)
    (early : ∀ p : Ink, Side p (Old j) (Earlier j (fun _ _ _ => True)) a q) :
    ∃ ink, ink.bit = b ∧ Coloured t past 0 ink ∧
      Side ink (Old j) (Earlier j (fun _ _ _ => True)) a q :=
  ⟨cutInk t past 0 b,rfl,cutValid valid bits,early _⟩

#print axioms uniqueBirth
#print axioms uniqueParent
#print axioms olderSlot
#print axioms runForest
#print axioms cutValid
#print axioms propagate
#print axioms paintedPass
end Cut17.Numbered

````
