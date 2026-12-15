# Interpret both sets of labels and retained operands

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Tint

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

/-- In the first comparison vary only exterior names at or above
    'split'. In the second comparison also colour written binders. -/
structure Scheme where
  split : Nat
  keep : Nat
  later : Bool
  ink : Ink

def Scheme.oldBit (c : Scheme) (i : Nat) :=
  if c.keep ≤ i then c.ink.bit i else false
def Scheme.gate (c : Scheme) (r : Line) := c.ink.gate r.root.tag.birth
def Scheme.col (c : Scheme) : Region → Bool
  | [] => false
  | x::xs => c.col xs ^^ c.ink.gate x.tag.birth
def Scheme.mark (c : Scheme) (b : Bool) := c.later && b
def Scheme.hue (c : Scheme) (q : Region) := c.mark (c.col q)
def Scheme.bit (c : Scheme) (i : Nat) := c.mark (c.ink.bit i)
def Scheme.flip (c : Scheme) (r : Line) := c.mark (c.gate r)

@[simp] theorem reverseGate (c : Scheme) (r e) :
    c.gate (Line.child r e) = c.gate r := rfl

theorem sides (c : Scheme) (r : Line) :
    (c.hue r.right ^^ c.flip r) = c.hue r.left := by
  unfold Scheme.hue Scheme.flip Scheme.mark Line.right Line.left Scheme.gate
  cases r.reversed <;> cases c.later <;> cases h : c.ink.gate r.root.tag.birth <;>
    cases e : c.col r.above <;> simp [Scheme.col,h,e]

/-- Recursively inspect the actual saved operands. At an earlier
    reception change the ambient colour *before* entering its payload. -/
def expand (c : Scheme) (p : Bool) : A → K
  | .idx i => .idx i
  | .ext i => .old i (if c.split ≤ i then p else false)
  | .rx i a => expand c (p ^^ c.oldBit i) a
  | .arr a b => .arr (expand c p a) (expand c p b)
  | .all a => .all (c.mark p) (expand c p a)

def paint (c : Scheme) : {a : A} → Paint a → K
  | _, .old q a => expand c (c.col q) a
  | _, .idx i => .idx i
  | _, .fresh q i => .fresh i (c.hue q)
  | _, .arr a b => .arr (paint c a) (paint c b)
  | _, .all q a => .all (c.hue q) (paint c a)
  | _, .rx _ _ r a => K.move (c.flip r) (paint c a)

def paints (c : Scheme) {s : FirstPass.Env} (u : Colours s) : K.Env :=
  fun i => paint c (u i)
def old {s : FirstPass.Env} (q : Region) : Colours s := fun i => .old q (s i)

theorem readOld (c : Scheme) (q) (s) (k) (d : Ty) :
    expand c (c.col q) (FirstPass.read s k d) =
      K.read (c.hue q) (paints c (old (s:=s) q)) k d := by
  induction d generalizing k with
  | var i =>
    simp only [FirstPass.read,K.read]
    split <;> rfl
  | arr _ _ a b => exact congr (congrArg K.arr (a k)) (b k)
  | all _ a => exact congrArg (K.all _) (a (k+1))

theorem paintCast (c : Scheme) {a b} (h : a = b) (e : Paint a = Paint b) (x : Paint a) :
    paint c (cast e x) = paint c x := by
  cases h
  rfl

theorem taggedRead (c : Scheme) (q) {s} (u : Colours s) (k) (d : Ty) :
    paint c (paintRead q u k d) = K.read (c.hue q) (paints c u) k d := by
  induction d generalizing k with
  | var i =>
    simp only [paintRead,K.read]
    by_cases h : i < k
    · have r : Nat.decLt i k = .isTrue h := Subsingleton.elim _ _
      simp [r,h,id]; apply paintCast; simp [FirstPass.read,h]
    · have r : Nat.decLt i k = .isFalse h := Subsingleton.elim _ _
      simp [r,h,id,paints]; apply paintCast; simp [FirstPass.read,h]
  | arr _ _ a b => exact congr (congrArg K.arr (a k)) (b k)
  | all _ a => exact congrArg (K.all _) (a (k+1))

@[simp] theorem paintsSave (c : Scheme) {s a} (u : Colours s) (p : Paint a) :
    paints c (save u p) = add (paints c u) (paint c p) := by
  funext i
  cases i <;> rfl

theorem oldScope (c : Scheme) (p : Bool) {k a} (h : ok k a) :
    K.scopeAt k (expand c p a) := by
  induction a generalizing k p with
  | idx => exact h
  | ext => trivial
  | arr _ _ x y => exact ⟨x _ h.1,y _ h.2⟩
  | all _ x => exact x _ h
  | rx _ _ x => exact K.raise (x _ h) (Nat.zero_le _)

theorem oldNeutral (c : Scheme) (p b : Bool) (a : A) :
    K.move b (expand c p a) = expand c p a ∧ K.allow b (expand c p a) := by
  induction a generalizing p with
  | rx _ _ ih => exact ih _
  | _ => exact ⟨rfl,trivial⟩

def Valid (c : Scheme) (q : Region) {s} (u : Colours s) :=
  K.safe (paints c u) ∧ ∀ i, K.allow (c.hue q) (paints c u i)

theorem validOld {s} (h : Safe s) (c : Scheme) (q) :
    Valid c q (old (s:=s) q) :=
  ⟨fun i => oldScope c _ (h i),fun i => (oldNeutral c _ _ (s i)).2⟩

theorem Valid.save {c q s a} {u : Colours s} (v : Valid c q u)
    {p : Paint a} (h : K.scopeAt 0 (paint c p)) (l : K.allow (c.hue q) (paint c p)) :
    Valid c q (Colour117.save u p) := by
  constructor
  · intro i; cases i with
    | zero => exact h
    | succ i => exact v.1 i
  · intro i; cases i with
    | zero => exact l
    | succ i => exact v.2 i

theorem Valid.allowed {c q s} {u : Colours s} (v : Valid c q u) (a : Ty) :
    K.allow (c.hue q) (K.at0 (c.hue q) (paints c u) a) := by
  cases a with
  | var i => simpa [K.at0,K.read] using v.2 i
  | _ => trivial

end Colour117
````
