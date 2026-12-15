# Carry labels through local steps and terminal turns

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Mark

namespace Colour117
open F17 FirstPass Cut17.Numbered R2Head R2Split

def pushTape {e : Nat → FirstPass.V} {x}
    {env : ∀ i, D (e i)} {v : D x}
    (r : ∀ _ : Nat, ∀ i, Tape (env i)) (w : Tape v) :
    ∀ _ : Nat, ∀ i, Tape (bind env v i)
  | _, 0 => w
  | p, i+1 => r p i

/-- Exact environment entries and exact stack positions. A beta-bound
    argument is copied with all prior labels, without renumbering it. -/
inductive Hop : {v x : FirstPass.V} → {l u : Fs} →
    {a : D v} → {b : Deck l} → {c : D x} → {d : Deck u} →
    Tape a → Rack b → Tape c → Rack d → Prop where
  | fetch {i s e l} {env : ∀ j, D (e j)} {z : Deck l}
      {q} {u : Colours s} {r : ∀ _ : Nat, ∀ j, Tape (env j)} {d : Rack z} :
      Hop (v:=.code (.var i) s e) (.code q u r) d (r 0 i) d
  | app {f x s e l} {env : ∀ j, D (e j)} {z : Deck l}
      {q} {u : Colours s} {r : ∀ _ : Nat, ∀ j, Tape (env j)} {d : Rack z} :
      Hop (v:=.code (.app f x) s e) (x:=.code f s e)
        (u:=.arg (.code x s e)::l) (.code q u r) d (.code q u r)
        (.arg (.code q u (fun p => r (leaves f+p))) d)
  | lam {a b s e x l} {env : ∀ j, D (e j)} {v : D x} {z : Deck l}
      {q} {u : Colours s} {r : ∀ _ : Nat, ∀ j, Tape (env j)} {w : Tape v} {d : Rack z} :
      Hop (v:=.code (.lam a b) s e) (x:=.code b s (add e x))
        (.code q u r) (.arg w d) (.code q u (pushTape r w)) d
  | inst {f a s e l} {env : ∀ j, D (e j)} {z : Deck l}
      {q} {u : Colours s} {r : ∀ _ : Nat, ∀ j, Tape (env j)} {d : Rack z} :
      Hop (v:=.code (.inst f a) s e) (x:=.code f s e)
        (.code q u r) d (.code q u r) (.inst (paintRead q u 0 a) d)
  | gen {b s e a l} {env : ∀ j, D (e j)} {z : Deck l}
      {q} {u : Colours s} {r : ∀ _ : Nat, ∀ j, Tape (env j)} {w : Paint a} {d : Rack z} :
      Hop (v:=.code (.gen b) s e) (x:=.code b (add s a) e)
        (.code q u r) (.inst w d) (.code q (save u w) r) d

theorem hop {v x l u} {a : D v} {b : Deck l} {c : D x} {d : Deck u}
    (h : Move a b c d) (k : Tape a) (s : Rack b) :
    ∃ g : Tape c, ∃ w : Rack d, Hop k s g w := by
  cases h with
  | fetch => cases k; exact ⟨_,_,.fetch⟩
  | app => cases k; exact ⟨_,_,.app⟩
  | lam => cases k; cases s; exact ⟨_,_,.lam⟩
  | inst => cases k; exact ⟨_,_,.inst⟩
  | gen => cases k; cases s; exact ⟨_,_,.gen⟩

theorem pushValue {e : Nat → FirstPass.V} {x}
    {env : ∀ i, D (e i)} {v : D x} (g : Nat)
    (r : ∀ _ : Nat, ∀ i, Tape (env i)) (w : Tape v) :
    (fun p i => live g (pushTape r w p i)) =
    fun p => Pure.Model17.push (live g w) (fun i => live g (r p i)) := by
  funext p i; cases i <;> rfl

theorem hopValue {v x l u} {a : D v} {b : Deck l} {c : D x} {d : Deck u}
    {k : Tape a} {s : Rack b} {t : Tape c} {w : Rack d}
    (h : Hop k s t w) (g : Nat) :
    feed (live g k) (inputs g s) = feed (live g t) (inputs g w) := by
  cases h with
  | lam =>
    simp only [live,readRows,inputs,feed,List.foldl_cons,pushValue]
    rw [betaR _ _ (liveClosed _ _)]
  | _ => rfl

/-- Terminal conversions record their exact stack change.
    A cancellation consumes the previously saved down frame. -/
inductive Finish (r : Line) : {l u : Fs} → {z : Deck l} → {b : Deck u} →
    Rack z → Rack b → Prop where
  | keep {l} {b : Deck l} {x : Rack b} : Finish r x x
  | down {l i} {b : Deck l} {x : Rack b} :
      Finish r (u:=.down i :: l) x (.down r x)
  | cancel {l i a} {b : Deck l} {x : Rack b} :
      Finish r (l:=.down i :: l) (.down a x) x
  | up {l i} {b : Deck l} {x : Rack b} :
      Finish r (u:=.up i :: l) x (.up r x)

theorem finish {a b l u} {z : Deck l} {y : Deck u}
    (h : Ending (_a:=a) (_b:=b) z y) (r) (x : Rack z) :
    ∃ w : Rack y, Finish r x w := by
  cases h with
  | keep => exact ⟨_,.keep⟩
  | down => exact ⟨_,.down⟩
  | up => exact ⟨_,.up⟩
  | cancel => cases x; exact ⟨_,.cancel⟩

theorem finishInputs {l u r} {b : Deck l} {d : Deck u} {x : Rack b} {y : Rack d}
    (h : Finish r x y) (g) : inputs g x = inputs g y := by
  cases h <;> rfl

end Colour117
````
