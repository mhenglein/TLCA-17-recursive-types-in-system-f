# Start the two typings directly from a cut

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import CutDates

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

open Cut17

/-- The binder colour is read at the written code or written gate.
    A saved operand keeps its own labels. -/
def instAt (c : Scheme) (q : Region) {s} (u : Colours s) (d : Ty) :=
  K.at0 (c.hue q) (paints c u) d

inductive Lineage : Line → Tag → Prop where
  | original (s : Site) (above) : Lineage ⟨s,above,false,[]⟩ s.tag
  | born {r g} (ev b pos w) : Lineage r g →
      Lineage (r.child ev) ⟨b,pos::g.path,some ev,w⟩

structure AtGate (c : Scheme) (r : Line) (g : Tag) (d : Ty) {s t}
    (u : Colours s) (v : Colours t) : Prop where
  line : Lineage r g
  origin : c.ink.gate g.birth = c.gate r
  left : Valid c r.left u
  right : Valid c r.right v
  free : Links c u v d

inductive Checked (c : Scheme) : {v : FirstPass.V} → {a : D v} → Tape a → K → Prop where
  | ref {i a o k q} {t : Paint a} : K.scopeAt 0 (paint c t) →
      Checked c (v:=.ref i a) (a:=.ref o) (.ref k q t) (paint c t)
  | code {n g m d s e} {a : ∀ i, D (e i)} {q : Region} {u : Colours s}
      {r : ∀ _ : Nat, ∀ i, Tape (a i)} :
      Has n g m d → Valid c q u →
      (∀ l i b, g[i]? = some b → Checked c (r l i) (instAt c q u b)) →
      Checked c (v:=.code m s e) (.code q u r) (instAt c q u d)
  | gate {d s t x g ok} {a : D x} {r} {u : Colours s} {v : Colours t} {p : Tape a} :
      AtGate c r g d u v → Checked c p (instAt c r.left u d) →
      Checked c (v:=.gate d s t x) (a:=.gate g ok a) (.gate r u v p) (instAt c r.right v d)

/-- The pending conversions use the same assigned bit in both directions.
    They have no effect on compounds or old copies. -/
inductive Carries (c : Scheme) : {l : Fs} → {b : Deck l} → Rack b → K → K → Prop where
  | nil {x} : Carries c .nil x x
  | arg {z l} {a : D z} {b : Deck l} {p : Tape a} {u : Rack b} {x y w} :
      Checked c p x → Carries c u y w → Carries c (.arg p u) (.arr x y) w
  | inst {a l} {b : Deck l} {t : Paint a} {u : Rack b} {q y w} :
      K.scopeAt 0 (paint c t) → K.allow q (paint c t) →
      Carries c u (K.plug 0 (paint c t) y) w → Carries c (.inst t u) (.all q y) w
  | down {i r l} {b : Deck l} {u : Rack b} {x w} :
      Carries c u (K.move (c.bit i) x) w →
      Carries c (l:=.down i::l) (.down r u) x w
  | up {i r l} {b : Deck l} {u : Rack b} {x w} :
      Carries c u (K.move (c.bit i) x) w →
      Carries c (l:=.up i::l) (.up r u) x w

theorem initial {v t root n m hist} {a : D v} {c : Scheme}
    (w : W v t) (fr : Forest root n m hist) (used : Track (Born root hist) a)
    (history : Stored (Quiet c.keep c.split) v)
    (spec : c.later = true → c.keep = 0) (bits : Coloured root hist c.keep c.ink)
    (b q) : Checked c (prime a b q) (expand c (c.col q) t) := by
  induction w generalizing b q with
  | ref h => cases a; exact .ref (oldScope _ _ h)
  | @code _ g m d s e typed safe _ ih =>
    cases a with
    | code u =>
      rw [at0,readOld]
      refine .code typed (validOld safe c q) ?_
      intro l i t p
      have h := ih i t p (used i) (history.2 i) (b+before m (fun j => sizeV (e j)) l) q
      rw [at0,readOld] at h
      exact h
  | @gate d s t x good _ ih =>
    cases a with
    | gate g ok h =>
      let site : Site := ⟨b,g,d,s,t⟩
      let r : Line := ⟨site,q,false,[]⟩
      have scope := (Cut17.Numbered.scope fr used.1).2.2
      have live : AtGate c r g d (old (s:=s) (site::q)) (old (s:=t) q) :=
        ⟨.original site q,rfl,validOld good.1 c _,validOld good.2.1 c _,
          cutLinks spec rfl ok scope history.1 history.2.1 (bits _ _ used.1)⟩
      have v := ih (a:=h) used.2 history.2.2 b (site::q)
      rw [at0,readOld] at v ⊢
      exact .gate live v

theorem probesFit {c : Scheme} {q s} {u : Colours s} (h : Valid c q u)
    (j d) : ∃ w, Carries c (startRack q u j d) (instAt c q u d) w := by
  induction d generalizing j s with
  | var => exact ⟨_,.nil⟩
  | arr x _ _ ih =>
    obtain ⟨w,t⟩ := ih h (j+1)
    have g : Checked c (v:=.ref j (at0 s x)) (a:=.ref j)
        (.ref .probe q (paintRead q u 0 x)) (instAt c q u x) := by
      have e := taggedRead c q u 0 x
      unfold instAt K.at0
      rw [← e]
      exact .ref (by rw [e]; exact K.well h.1 _ _ _)
    exact ⟨w,.arg g t⟩
  | all d ih =>
    obtain ⟨w,t⟩ := ih (h.save (p:=.fresh q j) trivial rfl) (j+1)
    refine ⟨w,.inst trivial rfl ?_⟩
    unfold instAt K.at0 at t
    rw [paintsSave] at t
    rw [K.openRead h.1]
    exact t

end Colour117
````
