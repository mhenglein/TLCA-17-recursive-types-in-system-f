# Select the same argument from the labelled final deck

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Winner

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

inductive Picked : {l : Fs} → {b : Deck l} → Rack b → Nat →
    {v : FirstPass.V} → {a : D v} → Tape a → Prop where
  | here {l v} {b : Deck l} {a : D v} {r : Rack b} {p : Tape a} :
      Picked (.arg p r) 0 p
  | arg {l v u k} {b : Deck l} {a : D v} {d : D u} {r : Rack b} {p : Tape a} {x : Tape d} :
      Picked r k p → Picked (.arg x r) (k+1) p
  | inst {l v k t} {b : Deck l} {a : D v} {r : Rack b} {p : Tape a} {y : Paint t} :
      Picked r k p → Picked (.inst y r) (k+1) p
  | up {l v k i q} {b : Deck l} {a : D v} {r : Rack b} {p : Tape a} :
      Picked r k p → Picked (l:=.up i::l) (.up q r) (k+1) p
  | down {l v k i q} {b : Deck l} {a : D v} {r : Rack b} {p : Tape a} :
      Picked r k p → Picked (l:=.down i::l) (.down q r) (k+1) p

variable {l v k} {b : Deck l} {a : D v} {r : Rack b} {p : Tape a}

theorem Picked.restore (w : Picked r k p) : Selected b k a := by
  induction w with
  | here => exact .here
  | arg _ h => exact .arg h
  | inst _ h => exact .inst h
  | up _ h => exact .up h
  | down _ h => exact .down h

theorem pick (s : Selected b k a) (z : Rack b) : ∃ x : Tape a, Picked z k x := by
  induction s with
  | here => cases z; exact ⟨_,.here⟩
  | arg _ ih => cases z; obtain ⟨_,q⟩ := ih _; exact ⟨_,.arg q⟩
  | inst _ ih => cases z; obtain ⟨_,q⟩ := ih _; exact ⟨_,.inst q⟩
  | up _ ih => cases z; obtain ⟨_,q⟩ := ih _; exact ⟨_,.up q⟩
  | down _ ih => cases z; obtain ⟨_,q⟩ := ih _; exact ⟨_,.down q⟩

theorem Picked.only (w : Picked r k p) {p' : Tape a} (s : Picked r k p') : p = p' := by
  induction w with
  | here => cases s; rfl
  | arg _ ih | inst _ ih | up _ ih | down _ ih => cases s; apply ih; assumption

theorem Picked.keeps (s : Picked r k p) {f} (e : Every f r) : All f p := by
  induction s with
  | here => exact e.1
  | arg _ ih => exact ih e.2
  | inst _ ih | up _ ih | down _ ih => exact ih e

end Colour117
````
