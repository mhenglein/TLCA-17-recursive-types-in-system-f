# cert/Numbered.lean · conditional replay test

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import Traversal
open F17 FirstPass
namespace Cut17.Numbered

/-- A gate keeps its birth number, reverse arrow path in V, demand
    that created it, and the names of its free slots, newest first. -/
structure Tag where
  birth : Nat
  path : List Nat
  parent : Option Nat
  slots : List Nat

def rootTag : Tag := ⟨0, [], none, []⟩

def Aligned (s t : Env) (w : List Nat) : Prop := ∀ i,
  match w[i]? with
  | none => s i = t i
  | some k => s i = .rx k (t i) ∨ t i = .rx k (s i)

theorem reverseSides {s t w} (h : Aligned s t w) : Aligned t s w := by
  intro i
  have e := h i
  cases eq : w[i]? <;> rw [eq] at e
  · exact Eq.symm e
  · exact Or.symm e

theorem extend {s t w} (h : Aligned s t w) (n a) :
    Aligned (add s (.rx n a)) (add t a) (n::w) := by
  rintro (_|i)
  · exact Or.inl rfl
  · exact h i

/-- Data indexed by the original saved value. The two endpoint
    environments are actual fields of the index. A ref label can
    be chosen independently of its free variable number. -/
inductive Decoration : V → Type where
  | ref {i a} (occ : Nat) : Decoration (.ref i a)
  | code {m s e} (saved : ∀ i, Decoration (e i)) : Decoration (.code m s e)
  | gate {d s t x} (g : Tag) (ok : Aligned s t g.slots) (inside : Decoration x) :
      Decoration (.gate d s t x)

abbrev D := Decoration
inductive Deck : Fs → Type where
  | nil : Deck []
  | arg {x l} : D x → Deck l → Deck (.arg x :: l)
  | inst {a l} : Deck l → Deck (.inst a :: l)
  | down {i l} : Deck l → Deck (.down i :: l)
  | up {i l} : Deck l → Deck (.up i :: l)

def bind {e : Nat → V} {x} (env : ∀ i, D (e i)) (a : D x) : ∀ i, D (add e x i)
  | 0 => a
  | i+1 => env i

/-- The proof objects below are indexed by the exact machine states.
    The original transition need not be reconstructed by equality of
    erasures. In particular a fetch restores the same captured tree. -/
inductive Move : {v : V} → {l : Fs} → {x : V} → {u : Fs} →
    D v → Deck l → D x → Deck u → Prop where
  | fetch {i s e l} {env : ∀ j, D (e j)} {z : Deck l} :
      Move (v := .code (.var i) s e) (.code env) z (env i) z
  | app {f x s e l} {env : ∀ j, D (e j)} {z : Deck l} :
      Move (v := .code (.app f x) s e) (x := .code f s e)
        (u := .arg (.code x s e) :: l) (.code env) z (.code env) (.arg (.code env) z)
  | lam {a b s e x l} {env : ∀ j, D (e j)} {w : D x} {z : Deck l} :
      Move (v := .code (.lam a b) s e) (x := .code b s (add e x))
        (.code env) (.arg w z) (.code (bind env w)) z
  | inst {f a s e l} {env : ∀ j, D (e j)} {z : Deck l} :
      Move (v := .code (.inst f a) s e) (x := .code f s e)
        (u := .inst (at0 s a) :: l) (.code env) z (.code env) (.inst z)
  | gen {b s e a l} {env : ∀ j, D (e j)} {z : Deck l} :
      Move (v := .code (.gen b) s e) (x := .code b (add s a) e)
        (l := .inst a :: l) (.code env) (.inst z) (.code env) z

theorem move {v l x u} (h : Local v l x u) (a : D v) (b : Deck l) :
    ∃ c : D x, ∃ d : Deck u, Move a b c d := by
  cases h with
  | fetch => cases a; exact ⟨_,_,.fetch⟩
  | app => cases a; exact ⟨_,_,.app⟩
  | inst => cases a; exact ⟨_,_,.inst⟩
  | lam => cases a; cases b; exact ⟨_,_,.lam⟩
  | gen => cases a; cases b; exact ⟨_,_,.gen⟩

inductive Ending : {_a _b : A} → {l u : Fs} → Deck l → Deck u → Prop where
  | keep {a l} {z : Deck l} : Ending (_a:=a) (_b:=a) z z
  | down {a i l} {z : Deck l} :
      Ending (_a:=.rx i a) (_b:=a) (u:=.down i::l) z (.down z)
  | cancel {a i l} {z : Deck l} :
      Ending (_a:=a) (_b:=.rx i a) (l:=.down i::l) (.down z) z
  | up {a i l} {z : Deck l} : EndAt (.rx i a) l →
      Ending (_a:=a) (_b:=.rx i a) (u:=.up i::l) z (.up z)

theorem turnLift {a b l u} (h : Turn a b l u) (z : Deck l) :
    ∃ w : Deck u, Ending (_a:=a) (_b:=b) z w := by
  cases h with
  | keep => exact ⟨_,.keep⟩
  | down => exact ⟨_,.down⟩
  | cancel => cases z; exact ⟨_,.cancel⟩
  | up t => exact ⟨_,.up t⟩

/-- `ev` is the fresh demand number. `pos` counts written domains
    on this spine. The last two arguments bound new gate births. -/
inductive Opening (ev : Nat) (path : List Nat) :
    Ty → Env → Env → List Nat → Nat → Nat → {l : Fs} → Nat → {u : Fs} →
    Deck l → Deck u → Nat → Nat → Prop where
  | stop {i s t w pos n l u m} {z : Deck l} {b : Deck u} :
      Ending (_a:=s i) (_b:=t i) z b →
      Opening ev path (.var i) s t w pos n n z b m m
  | arr {a d s t w pos n j l u x m k} {v : D x} {z : Deck l} {b : Deck u}
      (ok : Aligned s t w) :
      Opening ev path d s t w (pos+1) n j z b (m+1) k →
      Opening ev path (.arr a d) s t w pos n j
        (u:=.arg (.gate a t s x)::u)
        (.arg v z) (.arg (.gate ⟨m,pos::path,some ev,w⟩ (reverseSides ok) v) b) m k
  | all {d s t w pos n j l u a m k} {z : Deck l} {b : Deck u} :
      Opening ev path d (add s (.rx n a)) (add t a) (n::w) pos (n+1) j z b m k →
      Opening ev path (.all d) s t w pos n j
        (l:=.inst a::l) (u:=.inst (.rx n a)::u) (.inst z) (.inst b) m k

theorem atGate {d s t n l j u} (h : Jump d s t n l j u)
    (ev path pos m) {w} (ok : Aligned s t w) (z : Deck l) :
    ∃ k, ∃ b : Deck u, Opening ev path d s t w pos n j z b m k := by
  induction h generalizing w pos m with
  | done t =>
    obtain ⟨b,endAt⟩ := turnLift t z
    exact ⟨_,_,.stop endAt⟩
  | arr _ ih =>
    cases z with
    | arg x z =>
      obtain ⟨k,b,g⟩ := ih (pos+1) (m+1) ok z
      exact ⟨_,_,.arr ok g⟩
  | @all d s t n l j u a h ih =>
    cases z with
    | inst z =>
      obtain ⟨k,b,g⟩ := ih pos m (extend ok n a) z
      exact ⟨_,_,.all g⟩

structure Event where
  tag : Tag
  written : Ty
  left : Env
  right : Env
  start : Nat
  finish : Nat
  first : Nat
  limit : Nat

/-- Each demand is numbered by the length of the preceding history.
    A copy of a gate reuses its birth number but gets a new demand.
    History is newest first. Counters are branch-local. -/
inductive Run : {v : V} → {l : Fs} → Nat → Nat → List Event →
    {z : V} → {f : Fs} → Nat → Nat → List Event → D v → Deck l → D z → Deck f → Prop where
  | done {v l n m past} {a : D v} {b : Deck l} :
      Ready v l → Run n m past n m past a b a b
  | step {v l x u z f n m past j k hist}
      {a : D v} {b : Deck l} {c : D x} {d : Deck u} {e : D z} {g : Deck f} :
      Ready v l → Local v l x u → Move a b c d →
      Run n m past j k hist c d e g → Run n m past j k hist a b e g
  | gate {d s t x l n j u m h k y z f hist}
      {past : List Event} {g : Tag} {ok : Aligned s t g.slots}
      {a : D x} {b : Deck l} {c : Deck u} {e : D z} {r : Deck f} :
      Ready (.gate d s t x) l → Jump d s t n l j u →
      Opening past.length g.path d s t g.slots 0 n j b c m h →
      Run j h (⟨g,d,s,t,n,j,m,h⟩ :: past) k y hist a c e r →
      Run (v:=.gate d s t x) n m past k y hist (.gate g ok a) b e r

theorem liftRun {v l n j z f} (ex : Exec v l n j z f)
    (m : Nat) (past : List Event) (a : D v) (b : Deck l) :
    ∃ k hist, ∃ c : D z, ∃ e : Deck f, Run n m past j k hist a b c e := by
  induction ex generalizing m past with
  | done h => exact ⟨_,_,_,_,.done h⟩
  | step h p _ ih =>
    obtain ⟨c,d,mv⟩ := move p a b
    obtain ⟨_,_,_,_,r⟩ := ih m past c d
    exact ⟨_,_,_,_,.step h p mv r⟩
  | @gate d s t x l n j u k z f h p _ ih =>
    cases a with
    | gate g ok a =>
      obtain ⟨i,c,op⟩ := atGate p past.length g.path 0 m ok b
      obtain ⟨_,_,_,_,r⟩ := ih i (⟨g,d,s,t,n,j,m,i⟩ :: past) a c
      exact ⟨_,_,_,_,.gate h p op r⟩

theorem Run.forget {v l n m past z f j k hist} {a : D v} {b : Deck l} {c : D z} {e : Deck f}
    (r : Run n m past j k hist a b c e) : Exec v l n j z f := by
  induction r with
  | done h => exact .done h
  | step h p _ _ ih => exact .step h p ih
  | gate h p _ _ ih => exact .gate h p ih

def entry (s : Env) (j : Nat) : (d : Ty) → Deck (enter s j d)
  | .var _ => .nil
  | .arr _ b => .arg (.ref j) (entry s (j+1) b)
  | .all b => .inst (entry (add s (.ext j)) (j+1) b)

inductive Selected : {l : Fs} → Deck l → Nat → {x : V} → D x → Prop where
  | here {l x} {z : Deck l} {a : D x} : Selected (.arg a z) 0 a
  | arg {l x y k} {z : Deck l} {a : D x} {b : D y} :
      Selected z k a → Selected (.arg b z) (k+1) a
  | inst {l x k t} {z : Deck l} {a : D x} :
      Selected z k a → Selected (l:=.inst t::l) (.inst z) (k+1) a
  | up {l x k i} {z : Deck l} {a : D x} :
      Selected z k a → Selected (l:=.up i::l) (.up z) (k+1) a
  | down {l x k i} {z : Deck l} {a : D x} :
      Selected z k a → Selected (l:=.down i::l) (.down z) (k+1) a

theorem choose {l x k} (b : Deck l) (h : l[k]? = some (F.arg x)) :
    ∃ a : D x, Selected b k a := by
  induction b generalizing k with
  | nil => simp at h
  | arg v z ih =>
    cases k with
    | zero => simp at h; subst x; exact ⟨v,.here⟩
    | succ k =>
      obtain ⟨a,e⟩ := ih (k:=k) (by simpa using h)
      exact ⟨a,.arg e⟩
  | inst z ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      obtain ⟨a,e⟩ := ih (k:=k) (by simpa using h)
      exact ⟨a,.inst e⟩
  | down z ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      obtain ⟨a,e⟩ := ih (k:=k) (by simpa using h)
      exact ⟨a,.down e⟩
  | up z ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      obtain ⟨a,e⟩ := ih (k:=k) (by simpa using h)
      exact ⟨a,.up e⟩

def closedCode (m : Tm) : D (close m) := .code (fun _ => .ref 0)

def appD {x y} (a : D x) (b : D y) : D (applyV x y) :=
  .code (bind (fun _ => a) b)

def start (u v : Ty) (e d : Tm) : D (root u v e d) :=
  appD (closedCode d)
    (.gate rootTag (by intro i; simp [rootTag]) (appD (closedCode e) (.ref 0)))

theorem bounds {ev path d s t w pos n j l u m k} {z : Deck l} {b : Deck u}
    (h : Opening ev path d s t w pos n j z b m k) : n ≤ j ∧ m ≤ k := by
  induction h <;> omega

theorem history {v l n m past z f j k hist} {a : D v} {b : Deck l} {c : D z} {e : Deck f}
    (r : Run n m past j k hist a b c e) :
    n ≤ j ∧ m ≤ k ∧ ∃ more, hist = more ++ past := by
  induction r with
  | done => exact ⟨Nat.le_refl _,Nat.le_refl _,[],rfl⟩
  | step _ _ _ _ ih => exact ih
  | gate _ _ op _ ih =>
    obtain ⟨l1,l2⟩ := bounds op
    obtain ⟨r1,r2,more,h⟩ := ih
    exact ⟨by omega,by omega,more ++ [_],by rw [List.append_assoc]; exact h⟩

#print axioms liftRun
#print axioms Run.forget
#print axioms history
end Cut17.Numbered

````
