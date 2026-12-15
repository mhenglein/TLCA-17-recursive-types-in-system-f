# Start the labelling on the cut and fresh probes

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Use

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

/-- Numbering is local to the expanded argument before the new probes.
    A cut gate includes *both* actual type environments. -/
structure Site where
  firstLeaf : Nat
  tag : Tag
  written : Ty
  left : FirstPass.Env
  right : FirstPass.Env

abbrev Region := List Site

/-- One frontier gate, with its precise nesting and the subsequent
    demands that produced this particular descendant. -/
structure Line where
  root : Site
  above : Region
  reversed : Bool
  parents : List Nat

def Line.left (r : Line) := if r.reversed then r.above else r.root :: r.above
def Line.right (r : Line) := if r.reversed then r.root :: r.above else r.above
def Line.child (r : Line) (ev : Nat) : Line :=
  { r with reversed := !r.reversed, parents := ev :: r.parents }
@[simp] theorem childLeft (r ev) : (Line.child r ev).left = r.right := by
  unfold Line.left Line.right Line.child
  cases r.reversed <;> rfl
@[simp] theorem childRight (r ev) : (Line.child r ev).right = r.left := by
  unfold Line.left Line.right Line.child
  cases r.reversed <;> rfl

/-- Old assignments are saved in full. Later aliases are extra nodes,
    carrying the actual supplied operand with all its internal labels. -/
inductive Paint : A → Type where
  | old (q : Region) (a : A) : Paint a
  | idx (i : Nat) : Paint (.idx i)
  | fresh (q : Region) (i : Nat) : Paint (.ext i)
  | arr {a b} : Paint a → Paint b → Paint (.arr a b)
  | all {b} (q : Region) : Paint b → Paint (.all b)
  | rx {a} (i ev : Nat) (r : Line) : Paint a → Paint (.rx i a)

abbrev Colours (s : FirstPass.Env) := ∀ i, Paint (s i)
def save {s : FirstPass.Env} {a} (e : Colours s) (x : Paint a) : Colours (add s a)
  | 0 => x
  | i+1 => e i

def paintRead {s} (q : Region) (e : Colours s) (k : Nat) :
    (d : Ty) → Paint (FirstPass.read s k d)
  | .var i => by
    simp only [FirstPass.read]
    split
    · exact .idx _
    · exact e _
  | .arr a b => .arr (paintRead q e k a) (paintRead q e k b)
  | .all b => .all q (paintRead q e (k+1) b)

inductive Place where
  | cut (leaf : Nat)
  | probe

/-- The environment is indexed by *use*, then by the variable it fetches.
    This avoids assigning one label to repeated syntactic accesses. -/
inductive Tape : {v : FirstPass.V} → D v → Type where
  | ref {i a o} (place : Place) (q : Region) (decl : Paint a) :
      Tape (v:=.ref i a) (.ref o)
  | code {m s e} {a : ∀ i, D (e i)}
      (q : Region) (col : Colours s) (r : ∀ _ : Nat, ∀ i, Tape (a i)) :
      Tape (v:=.code m s e) (.code a)
  | gate {d s t x g ok} {a : D x}
      (r : Line) (u : Colours s) (w : Colours t) (v : Tape a) :
      Tape (v:=.gate d s t x) (.gate g ok a)

inductive Rack : {l : Fs} → Deck l → Type where
  | nil : Rack .nil
  | arg {x l} {v : D x} {b : Deck l} : Tape v → Rack b → Rack (.arg v b)
  | inst {a l} {b : Deck l} : Paint a → Rack b → Rack (l:=.inst a::l) (.inst b)
  | up {i l} {b : Deck l} (r : Line) : Rack b → Rack (l:=.up i::l) (.up b)
  | down {i l} {b : Deck l} (r : Line) : Rack b → Rack (l:=.down i::l) (.down b)

def sizeV : FirstPass.V → Nat
  | .ref .. => 1
  | .gate _ _ _ x => sizeV x
  | .code m _ e => mass m (fun i => sizeV (e i))

def prime : {v : FirstPass.V} → (d : D v) → Nat → Region → Tape d
  | .ref _ a, .ref _, o, p => .ref (.cut o) p (.old p a)
  | .code m s e, .code f, o, p =>
    .code p (fun i => .old p (s i)) (fun l i =>
       prime (f i) (o+before m (fun k => sizeV (e k)) l) p)
  | .gate d s t _, .gate g _ x, o, p =>
    let a : Site := ⟨o,g,d,s,t⟩
    .gate ⟨a,p,false,[]⟩ (fun i => .old (a::p) (s i))
       (fun i => .old p (t i)) (prime x o (a::p))

def startRack {s} (q : Region) (u : Colours s) (j : Nat) :
    (d : Ty) → Rack (entry s j d)
  | .var _ => .nil
  | .arr a b => .arg (.ref .probe q (paintRead q u 0 a)) (startRack q u (j+1) b)
  | .all b => .inst (.fresh q j) (startRack q (save u (.fresh q j)) (j+1) b)

theorem unpackSize {v m} (u : Unpack (FirstPass.erase v) m) : sizeV v = leaves m := by
  induction v generalizing m with
  | ref => cases u; rfl
  | gate _ _ _ _ ih => exact ih u
  | code m s e ih =>
    cases u with
    | @code _ _ _ a r f =>
      have b : (fun i => sizeV (e i)) = sizes r := funext fun i => ih i (f i)
      rw [sizeV,b,massSub]

end Colour117

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

-- Even keys are allocated only to cut uses. All probes have odd keys.
def numberOf (g : Nat) (i : Nat) : Place → Nat
  | .cut o => 2 * row g o i
  | .probe => 2*i+1

abbrev Val := Pure.Model17.D

def live (g : Nat) : {v : FirstPass.V} → {a : D v} → Tape a → Val
  | .ref i _, _, .ref x _ _ => N (numberOf g i x) []
  | .gate .., _, .gate _ _ _ y => live g y
  | .code m _ _, _, .code _ _ f => readRows m (fun l i => live g (f l i))

theorem liveClosed (g) {v} {a : D v} (x : Tape a) : Pure.Model17.Closed (live g x) := by
  induction x with
  | ref => exact nClosed _ _
  | gate _ _ _ _ h => exact h
  | code _ _ _ h => exact rowClosed _ _ h

def cells (g o : Nat) : Rows := fun r i => N (2*row g (o+r) i) []

theorem primeValue {v m} (u : Unpack (FirstPass.erase v) m) (a : D v) (g o p) :
    live g (prime a o p) = readRows m (cells g o) := by
  induction v generalizing m o p with
  | ref => cases a; cases u; rfl
  | gate _ _ _ _ ih => cases a with | gate _ _ x => exact ih u x _ _
  | code m s e ih =>
    cases a with
    | code h =>
      cases u with
      | @code _ _ _ a r f =>
        have b : (fun i => sizeV (e i)) = sizes r := funext fun i => unpackSize (f i)
        simp only [prime,live,b,readSub]
        congr 1
        funext l i
        rw [ih i (f i)]
        congr 1
        funext u j
        simp only [cells,Nat.add_assoc]

theorem initialValue {Γ v m k} (u : Unpack (FirstPass.erase v) m) (a : D v)
    (sel : Conv (selected Γ m) (.var k)) :
    live Γ.length (prime a 0 []) = N (2*k) [] := by
  rw [primeValue u]
  have e := Pure.Model17.sound (erase_conv sel) (ρ:=fun i => N (2*i) []) (fun _ => nClosed _ _)
  rw [selected,rowSem] at e
  exact e

def inputs (g : Nat) : {l : Fs} → {b : Deck l} → Rack b → List Val
  | _, _, .nil => []
  | _, _, .arg x s => live g x :: inputs g s
  | _, _, .inst _ s => inputs g s
  | _, _, .up _ s => inputs g s
  | _, _, .down _ s => inputs g s

def feed (x : Val) (ys : List Val) := ys.foldl Tags17.ap x

theorem onList (i xs ys) (h : ∀ x ∈ ys, Pure.Model17.Closed x) :
    feed (N i xs) ys = N i (ys.reverse ++ xs) := by
  induction ys generalizing xs with
  | nil => rfl
  | cons y l ih =>
    change feed (Tags17.ap (N i xs) y) l = _
    rw [nApp (h y (by simp)),ih _ (fun x p => h _ (List.mem_cons_of_mem _ p))]
    simp

theorem inputsClosed (g) {l} {b : Deck l} (x : Rack b) :
    ∀ y ∈ inputs g x, Pure.Model17.Closed y := by
  induction x with
  | nil => simp [inputs]
  | arg a _ ih =>
    intro y mem
    rcases List.mem_cons.mp mem with rfl|w
    · exact liveClosed _ _
    · exact ih _ w
  | inst _ _ ih | up _ _ ih | down _ _ ih => exact ih

end Colour117
````
