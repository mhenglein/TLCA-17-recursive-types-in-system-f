# cert/Gate.lean · conditional review input

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import FrontierResearch.SystemF
open F17
namespace BitGate
inductive A where
  | idx (n : Nat)
  | old (x : Nat)
  | fresh (y : Nat) (b : Bool)
  | arr (s t : A)
  | all (b : Bool) (t : A)

def ok (k : Nat) : A → Prop
  | .idx i => i < k
  | .arr s t => ok k s ∧ ok k t
  | .all _ t => ok (k+1) t
  | _ => True

-- All external names are constants. The inserted operand has no loose indices.
def put (k : Nat) (a : A) : A → A
  | .idx j => if j = k then a else .idx j
  | .arr s t => .arr (put k a s) (put k a t)
  | .all b t => .all b (put (k+1) a t)
  | t => t

theorem fixed {t : A} {k : Nat} (h : ok k t) (a : A) (j : Nat) (hj : k ≤ j) :
    put j a t = t := by
  induction t generalizing j k with
  | idx n => simp [ok] at h; simp [put, show n ≠ j by omega]
  | arr s t l r => simp [ok] at h; simp [put, l h.1 _ hj, r h.2 _ hj]
  | all b t ih => simp [ok] at h; simp [put, ih h (j+1) (by omega)]
  | _ => rfl

abbrev Env := Nat → A
def push (s : Env) (a : A) : Env
  | 0 => a
  | i+1 => s i

def view (p : Bool) (s : Env) (k : Nat) : Ty → A
  | .var i => if i < k then .idx i else s (i-k)
  | .arr u v => .arr (view p s k u) (view p s k v)
  | .all v => .all p (view p s (k+1) v)

theorem openView (p : Bool) (s : Env) (h : ∀ i, ok 0 (s i))
    (a : A) (k : Nat) (d : Ty) :
    put k a (view p s (k+1) d) = view p (push s a) k d := by
  induction d generalizing k with
  | arr x y l r => simp [view, put, l, r]
  | all x ih => simp [view, put, ih]
  | var i =>
    by_cases e : i < k
    · simp [view, put, e, show i < k+1 by omega, show i ≠ k by omega]
    by_cases f : i = k
    · subst i; simp [view, put, push]
    · have d : i-k = (i-(k+1))+1 := by omega
      simp only [view, if_neg e, if_neg (show ¬i < k+1 by omega), d, push]
      exact fixed (h _) a k (Nat.zero_le _)

def legal (q : Bool) : A → Prop
  | .fresh _ b => q = b
  | _ => True

def send (p : Bool) : A → A
  | .fresh y _ => .fresh y p
  | a => a

def Pair (p q : Bool) (u v : A) :=
  u = v ∨ ∃ y, u = .fresh y p ∧ v = .fresh y q

def Good (p q : Bool) (s t : Env) :=
  ∀ i, ok 0 (s i) ∧ ok 0 (t i) ∧ Pair p q (s i) (t i)

variable {s t : Env} {p q : Bool}

theorem add {a : A} (g : Good p q s t) (h : ok 0 a) (l : legal q a) :
    Good p q (push s (send p a)) (push t a) := by
  intro i
  cases i with
  | succ i => exact g i
  | zero =>
    cases a <;> simp_all [push, send, ok, Pair, legal]

def Final : A → Prop
  | .fresh .. | .old .. => True
  | _ => False

inductive F where
  | arg (t : A)
  | atTy (t : A)

inductive Run : A → List F → A → Prop where
  | done {x} : Final x → Run x [] x
  | arg {s t fs z} : Run t fs z → Run (.arr s t) (.arg s :: fs) z
  | inst {a q t fs z} : ok 0 a → legal q a → Run (put 0 a t) fs z →
      Run (.all q t) (.atTy a :: fs) z

-- Consume the entire written prefix, recording reversed domain gates.
inductive Move : Bool → Bool → Env → Env → Ty → List F → List F → Prop where
  | atom {p q s t i fs} : (fs = [] ∨ s i = t i) →
      Move p q s t (.var i) fs fs
  | arr {p q s t d u fs gs} : Good q p t s → Move p q s t u fs gs →
      Move p q s t (.arr d u) (.arg (view p s 0 d) :: fs) (.arg (view q t 0 d) :: gs)
  | inst {p q s t a u fs gs} : Move p q (push s (send p a)) (push t a) u fs gs →
      Move p q s t (.all u) (.atTy (send p a) :: fs) (.atTy a :: gs)

theorem transport (d : Ty) {fs : List F} {z : A} (g : Good p q s t)
    (r : Run (view q t 0 d) fs z) :
    ∃ gs w, Move p q s t d gs fs ∧ Run (view p s 0 d) gs w ∧ Pair p q w z := by
  induction d generalizing s t fs with
  | var i =>
    simp only [view, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at *
    rcases (g i).2.2 with h | ⟨y, l, e⟩
    · exact ⟨fs, z, .atom (.inr h), h.symm ▸ r, .inl rfl⟩
    · rw [e] at r
      cases r
      exact ⟨[], s i, .atom (.inl rfl), .done (by rw [l]; trivial), .inr ⟨y,l,rfl⟩⟩
  | arr d u _ ih =>
    simp only [view] at r
    cases r with
    | done f => cases f
    | arg r =>
      obtain ⟨gs,w,m,a,b⟩ := ih g r
      have rev : Good q p t s := by
        intro i
        obtain ⟨x,y,e⟩ := g i
        refine ⟨y,x,?_⟩
        rcases e with h | ⟨j,h,k⟩
        · exact .inl h.symm
        · exact .inr ⟨j,k,h⟩
      exact ⟨_, w, .arr rev m, .arg a, b⟩
  | all u ih =>
    simp only [view] at r
    cases r with
    | done f => cases f
    | @inst a _ _ tail _ ha la r =>
      rw [openView q t (fun i => (g i).2.1) a 0 u] at r
      obtain ⟨gs,w,m,b,e⟩ := ih (add g ha la) r
      rw [← openView p s (fun i => (g i).1) (send p a) 0 u] at b
      refine ⟨_,w,.inst m,.inst ?_ ?_ b,e⟩
      · exact (add g ha la 0).1
      · cases a <;> simp [send,legal]

#print axioms transport
#check transport

-- Chronological substitutions, newest slot first. All old exterior variables
-- are neutral. Their names distinguish the two regions.
abbrev Past := List (Bool × Ty)

def recv : Past → Bool → Env
  | [], q => fun i => .old (2*i + q.toNat)
  | (b,d)::tail, q =>
      push (recv tail q) (view (q ^^ b) (recv tail (q ^^ b)) 0 d)

def given : Past → Bool → Nat → A
  | [], _, _ => .old 0
  | (_,d)::tail, q, 0 => view q (recv tail q) 0 d
  | _::tail, q, i+1 => given tail q i

theorem agree {h : Past} {i : Nat} {d : Ty}
    (hit : h[i]? = some (p ^^ q,d)) : recv h p i = given h q i := by
  induction h generalizing i with
  | nil => simp at hit
  | cons entry tail ih =>
    cases i with
    | zero =>
      simp at hit
      subst entry
      cases p <;> cases q <;> rfl
    | succ i =>
      simp only [List.getElem?_cons_succ] at hit
      change recv tail p i = given tail q i
      exact ih hit

theorem mono {a : A} {m n : Nat} (e : ok m a) (b : m ≤ n) : ok n a := by
  induction a generalizing m n with
  | idx j => exact Nat.lt_of_lt_of_le e b
  | arr l r x y => exact ⟨x e.1 b, y e.2 b⟩
  | all q t ih => exact ih e (Nat.succ_le_succ b)
  | _ => trivial

theorem okView (q : Bool) (h : ∀ i, ok 0 (s i)) (k : Nat) (d : Ty) :
    ok k (view q s k d) := by
  induction d generalizing k with
  | var i =>
    simp only [view]
    split
    · assumption
    · exact mono (h _) (Nat.zero_le _)
  | arr _ _ x y => exact ⟨x k, y k⟩
  | all _ ih => exact ih (k+1)

theorem live (h : Past) (p : Bool) (i : Nat) : ok 0 (recv h p i) := by
  induction h generalizing p i with
  | nil => trivial
  | cons entry tail ih =>
    cases i with
    | zero => exact okView _ (ih _) _ _
    | succ i => exact ih p i

abbrev Slot := Option (Nat × Bool)
def side (h : Past) (p left : Bool) : Slot → A
  | none => .old 0
  | some (i,l) => if left = l then recv h p i else given h p i

theorem start (h : Past) (slots : Nat → Slot)
    (uniform : ∀ x i l, slots x = some (i,l) → ∃ d, h[i]? = some (p ^^ q,d)) :
    Good p q (fun i => side h p true (slots i)) (fun i => side h q false (slots i)) := by
  intro x
  change ok 0 (side h p true (slots x)) ∧ ok 0 (side h q false (slots x)) ∧
    Pair p q (side h p true (slots x)) (side h q false (slots x))
  cases e : slots x with
  | none => exact ⟨trivial, trivial, .inl rfl⟩
  | some slot =>
    obtain ⟨i,l⟩ := slot
    obtain ⟨d,k⟩ := uniform x i l e
    cases l
    · have m : h[i]? = some (q ^^ p,d) := by rw [Bool.xor_comm]; exact k
      simp only [side, if_neg (show true ≠ false by decide), ← agree m]
      exact ⟨live _ _ _, live _ _ _, .inl rfl⟩
    · simp only [side, if_neg (show false ≠ true by decide), ← agree k]
      exact ⟨live _ _ _, live _ _ _, .inl rfl⟩

#print axioms start
#check start

end BitGate

````
