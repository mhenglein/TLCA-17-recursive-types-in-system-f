# Follow the typing through a complete numbered pass

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Receive

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

open Cut17

variable {v l n m past z f j k hist} {a : D v} {b : Deck l} {e : D z} {d : Deck f}
    {p : Tape a} {q : Rack b} {x : Tape e} {y : Rack d} {log : List Entry}

theorem cutSegment {keep ink past hist} {ev : Event}
    (seg : Segment keep ink past hist)
    (h : ∃ front, hist = front ++ ev :: past) :
    After keep ink ev ∧ Segment keep ink (ev :: past) hist := by
  obtain ⟨front,e⟩ := h
  refine ⟨seg front ev past e (Nat.le_refl _),?_⟩
  exact fun before w after same le => seg before w after same
    (Nat.le_trans (Nat.le_succ _) le)

theorem Trip.preserve (h : Trip n m past j k hist p q x y log)
    {c u goal} (t : Checked c p u) (s : Carries c q u goal)
    (seg : Segment c.keep c.ink past hist) :
    (∃ w, Checked c x w ∧ Carries c y w goal) ∧
    ∀ item ∈ log, LegalEntry c item := by
  induction h generalizing u with
  | done => exact ⟨⟨_,t,s⟩,by simp⟩
  | step _ _ _ e _ ih =>
    obtain ⟨w,ht,hs⟩ := localStep e t s
    exact ih ht hs seg
  | gate _ _ op tail ih =>
    cases t with
    | gate v t =>
      obtain ⟨ok,seg'⟩ := cutSegment seg (Cut17.Numbered.history tail.restore).2.2
      obtain ⟨args,items⟩ := openStep op rfl v
        ⟨fun i a b => (ok.2.2.1 i a b).trans v.origin,
         fun i a b => (ok.2.2.2 i a b).trans v.origin⟩ s
      obtain ⟨result,later⟩ := ih t args seg'
      refine ⟨result,?_⟩
      intro item mem
      rcases List.mem_append.mp mem with h|h
      · exact later item h
      · have w := List.mem_singleton.mp h
        subst item
        exact ⟨v.line,v.origin,items⟩

/-- One lift can be interpreted with either scheme. Its output head
    colour is determined by the source address already fixed by winner. -/
def Result (c : Scheme) (path : Region) (decl : A)
    {l} {deck : Deck l} (out : Rack deck) (log : List Entry) (goal : K) :=
  Carries c out (expand c (c.col path) decl) goal ∧ ∀ e ∈ log, LegalEntry c e

theorem Trip.result {o i decl place path} {y : Rack d}
    (h : Trip (z:=.ref i decl) (c:=.ref o) n m past j k hist p q
      (.ref place path (.old path decl)) y log)
    {c u goal} (t : Checked c p u) (s : Carries c q u goal)
    (seg : Segment c.keep c.ink past hist) : Result c path decl y log goal := by
  obtain ⟨⟨w,hx,hy⟩,entries⟩ := h.preserve t s seg
  cases hx
  exact ⟨hy,entries⟩

end Colour117
````
