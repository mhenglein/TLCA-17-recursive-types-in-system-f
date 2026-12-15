# cert/Traversal.lean · conditional review input

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import FrontierResearch.FiniteSpecialisation.Check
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

#print axioms first
#print axioms recorded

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

#print axioms extract
#check extract

-- Check that the ordinary premise is realized by the identity on ∀X.X→X.
def I := Ty.all (.arr (.var 0) (.var 0))
def idI := Tm.lam I (.var 0)
theorem sanity :
    ∃ j b l, Exec (root I I idI idI) (enter base 1 I) 0 j (.ref 0 b) l ∧
      Fit b l ∧ drop l = [.inst (.ext 1),.arg (.ref 2)] := by
  have good : Has 0 [] idI (.arr I I) := .lam (by simp [I,Ty.ok]) (.var rfl)
  apply recorded good good
  repeat' first | exact Hit.done | refine Hit.more rfl ?_
#print axioms sanity

-- I crosses two gates as a private compound before its pending
-- type and term applications can execute.
open Tm
def X := Ty.var 0
def method := Ty.all (.arr I (.arr X X))
def publicTy := Ty.all (.arr method (.arr X X))
def enc := lam I (gen (lam method (lam X
  (app (inst (app (app (inst (var 1) I) (gen (lam X (var 0)))) (var 2)) X) (var 0)))))
def relay := gen (lam I (lam X (app (inst (var 1) X) (var 0))))
def dec := lam publicTy (gen (lam X (app (app (inst (var 1) X) relay) (var 0))))
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem two :
    ∃ j b l w, Exec (root I publicTy enc dec) (enter base 1 I) 0 j (.ref 0 b) l ∧
      Fit b l ∧ drop l = [.inst (.ext 1),.arg w] ∧ Hit w [] 2 [] := by
  have e : Has 0 [] enc (.arr I publicTy) := FiniteSpecialisation.Check.sound rfl
  have d : Has 0 [] dec (.arr publicTy I) := FiniteSpecialisation.Check.sound rfl
  suffices h : ∃ w, Hit (erase (root I publicTy enc dec)) (drop (enter base 1 I))
      0 [.inst (.ext 1),.arg w] ∧ Hit w [] 2 [] by
    obtain ⟨w,path,z⟩ := h
    obtain ⟨j,b,l,u,k,a⟩ := recorded e d path
    exact ⟨j,b,l,w,u,k,a,z⟩
  apply Exists.intro
  apply And.intro
  · repeat' first | exact Hit.done | refine Hit.more rfl ?_
  · repeat' first | exact Hit.done | refine Hit.more rfl ?_
#print axioms two

theorem project {v l n j x u i z} (r : Exec v l n j x u) (h : Hit (erase x) (drop u) i z) :
    Hit (erase v) (drop l) i z := by
  induction r with
  | done => exact h
  | step _ s _ ih => exact .more (eraseStep s) (ih h)
  | gate _ s _ ih =>
    rw [eraseJump s]
    exact ih h

-- Test the whole traversal, including the delayed child.
theorem sample : Recorded I base base (root I publicTy enc dec) 0 1 0 := by
  have e : Has 0 [] enc (.arr I publicTy) := FiniteSpecialisation.Check.sound rfl
  have d : Has 0 [] dec (.arr publicTy I) := FiniteSpecialisation.Check.sound rfl
  obtain ⟨_,_,_,w,run,_,eq,h⟩ := two
  apply extract e d
  suffices path : Hit (erase (root I publicTy enc dec)) (drop (enter base 1 I))
      0 [.inst (.ext 1), .arg w] by
    refine .head path (.inst (.app .endAt)) ?_
    intro k c r arg p
    unfold I at p
    cases p with
    | all _ p =>
      cases p with
      | here =>
        refine .head h .endAt ?_
        intro k c r arg p
        cases p
      | later p => cases p
  rw [← eq]
  exact project run Hit.done
#print axioms sample

end FirstPass

````
