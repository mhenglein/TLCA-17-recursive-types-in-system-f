# Find the actual labelled argument at a written binder

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Unique

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

open Cut17.Numbered.Shadow

/-- Use ordinary mixed positions. No type operand can be found
    after skipping a conversion below a terminal atom. -/
inductive Supplied : {l : Fs} → {deck : Deck l} → Rack deck →
    Nat → {a : A} → Paint a → Prop where
  | here {l a} {deck : Deck l} {x : Paint a} {r : Rack deck} :
      Supplied (.inst x r) 0 x
  | arg {l a i v} {deck : Deck l} {x : Paint a} {r : Rack deck} {d : D v} {p : Tape d} :
      Supplied r i x → Supplied (.arg p r) (i+1) x
  | inst {l a i t} {deck : Deck l} {x : Paint a} {r : Rack deck} {p : Paint t} :
      Supplied r i x → Supplied (.inst p r) (i+1) x

variable {l a i} {deck : Deck l} {y : Rack deck} {x : Paint a}

theorem Supplied.lookup (p : Supplied y i x) : l[i]? = some (.inst a) := by
  induction p with
  | here => rfl
  | arg _ ih | inst _ ih => exact ih

theorem Supplied.record {b pages} (p : Supplied y i x) (h : InRack b pages y) :
    Account b pages x := by
  induction p with
  | here => exact h.1
  | arg _ ih | inst _ ih => exact ih h.2

theorem shapeInst {d j l a} (sh : Shape (.all d) j (.inst a::l)) :
    a = .ext j ∧ Shape d (j+1) l := by cases sh; exact ⟨rfl,by assumption⟩

theorem atWritten {d j s} (good : Safe s) (fit : Fit (at0 s d) l)
    (shape : Shape d j (drop l)) (slot : Binder d i) (y : Rack deck) :
    ∃ a, ∃ x : Paint a, Supplied y i x ∧ full a = .ext (j+i) := by
  induction slot generalizing s l j with
  | first =>
    cases fit with
    | stop h => exact False.elim (terminal h)
    | inst =>
      cases y
      simp only [drop] at shape
      exact ⟨_,_,.here,(shapeInst shape).1⟩
  | arr _ ih =>
    cases fit with
    | stop h => exact False.elim (terminal h)
    | app _ g =>
      cases y with
      | arg _ rest =>
        simp only [drop] at shape
        cases shape with
        | app tail =>
          obtain ⟨_,_,loc,eq⟩ := ih good g tail rest
          exact ⟨_,_,.arg loc,by rw [eq]; congr 1; omega⟩
  | all _ ih =>
    cases fit with
    | stop h => exact False.elim (terminal h)
    | inst h g =>
      rw [openRead good] at g
      cases y with
      | inst _ rest =>
        simp only [drop] at shape
        obtain ⟨_,_,loc,eq⟩ := ih (push good h) g (shapeInst shape).2 rest
        exact ⟨_,_,.inst loc,by rw [eq]; congr 1; omega⟩

theorem Supplied.allowed {c d r s z} {u : Colours s} (p : Supplied y i x)
    (slot : Binder d i) (ok : Valid c r u) (out : Carries c y (instAt c r u d) z) :
    K.allow (c.hue r) (paint c x) := by
  induction p generalizing s d with
  | here =>
    cases slot
    cases out with
    | inst _ permit _ => exact permit
  | arg _ ih =>
    cases slot with
    | all => cases out
    | arr next =>
      cases out with
      | arg _ sub => exact ih next ok sub
  | inst _ ih =>
    cases slot with
    | arr => cases out
    | all next =>
      cases out with
      | inst safe h sub =>
        apply ih next (ok.save safe h)
        unfold instAt K.at0
        rw [paintsSave,← K.openRead ok.1]
        exact sub

end Colour117
````
