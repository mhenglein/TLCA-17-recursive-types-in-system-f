# Lift one numbered run and recover its history

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Aperture

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

/-- Histories are newest first. An entry retains the exact source
    Event, the origin at the cut and the choices and children it created. -/
structure Entry where
  id : Nat
  event : Event
  line : Line
  items : List Item

inductive Trip : {v : FirstPass.V} → {l : Fs} → Nat → Nat → List Event →
    {z : FirstPass.V} → {f : Fs} → Nat → Nat → List Event →
    {a : D v} → {b : Deck l} → {c : D z} → {g : Deck f} →
    Tape a → Rack b → Tape c → Rack g → List Entry → Prop where
  | done {v l n m past} {a : D v} {b : Deck l} {x : Tape a} {y : Rack b} :
      Ready v l → Trip n m past n m past x y x y []
  | step {v l x u z f n m past j k hist log}
      {a : D v} {b : Deck l} {c : D x} {d : Deck u} {e : D z} {g : Deck f}
      {p : Tape a} {q : Rack b} {r : Tape c} {s : Rack d} {h : Tape e} {i : Rack g} :
      Ready v l → Local v l x u → Move a b c d → Hop p q r s →
      Trip n m past j k hist r s h i log → Trip n m past j k hist p q h i log
  | gate {d s t x l n j u m h k y z f hist log}
      {past : List Event} {g : Tag} {ok : Aligned s t g.slots}
      {a : D x} {b : Deck l} {c : Deck u} {e : D z} {r : Deck f}
      {line left right items} {p : Tape a} {q : Rack b} {w : Rack c} {head : Tape e} {out : Rack r} :
      Ready (.gate d s t x) l → Jump d s t n l j u →
      Aperture past.length g.path line d (s:=s) (t:=t) left right g.slots 0 n j q w m h items →
      Trip j h (⟨g,d,s,t,n,j,m,h⟩ :: past) k y hist p w head out log →
      Trip (v:=.gate d s t x) (a:=.gate g ok a) n m past k y hist
        (.gate line left right p) q head out
        (log ++ [⟨past.length,⟨g,d,s,t,n,j,m,h⟩,line,items⟩])

variable {v l n m past z f j k hist} {a : D v} {b : Deck l} {c : D z} {d : Deck f}

theorem travel (h : Run n m past j k hist a b c d) (p : Tape a) (q : Rack b) :
    ∃ x : Tape c, ∃ y : Rack d, ∃ log, Trip n m past j k hist p q x y log := by
  induction h with
  | done t => exact ⟨_,_,_,.done t⟩
  | step u f w _ g =>
    obtain ⟨r,s,e⟩ := hop w p q
    obtain ⟨x,y,log,a⟩ := g r s
    exact ⟨_,_,_,.step u f w e a⟩
  | gate u f w _ g =>
    cases p with
    | gate line left right a =>
      obtain ⟨r,items,b⟩ := aperture w line left right q
      obtain ⟨x,y,log,c⟩ := g a r
      exact ⟨_,_,_,.gate u f b c⟩

variable {p : Tape a} {q : Rack b} {x : Tape c} {y : Rack d} {log : List Entry}

theorem Trip.restore (h : Trip n m past j k hist p q x y log) :
    Run n m past j k hist a b c d := by
  induction h with
  | done h => exact .done h
  | step u l w _ _ g => exact .step u l w g
  | gate u f w _ g => exact .gate u f w.restore g

theorem Trip.observe (h : Trip n m past j k hist p q x y log) (g) :
    feed (live g p) (inputs g q) = feed (live g x) (inputs g y) := by
  induction h with
  | done => rfl
  | step _ _ _ m _ ih => exact (hopValue m g).trans ih
  | gate _ _ w _ ih => rw [w.keeps g]; exact ih

def Honest (e : Entry) :=
  issued e.items = List.range' e.event.start (e.event.finish - e.event.start) ∧
  births e.items = List.range' e.event.first (e.event.limit - e.event.first)

theorem Trip.history (h : Trip n m past j k hist p q x y log) :
    hist = log.map Entry.event ++ past ∧
    log.reverse.map Entry.id = List.range' past.length log.length ∧ ∀ e ∈ log, Honest e := by
  induction h with
  | done => simp
  | step _ _ _ _ _ ih => exact ih
  | gate _ _ w _ ih =>
    obtain ⟨he,hf,hp⟩ := ih
    refine ⟨by simpa using he,?_,?_⟩
    · simp only [List.length_cons] at hf
      simp [hf,List.range']
    · intro e v
      rcases List.mem_append.mp v with z|z
      · exact hp _ z
      · simp only [List.mem_singleton] at z
        subst e
        exact w.numbers

/-- The original display label and variable are retained by the Tape
    index. The chosen position is an additional piece of evidence. -/
theorem identifies {i o t pth j0} {y : Rack d} {col : Paint t}
    (h : Trip (z:=.ref i t) (c:=.ref o) n m past j k hist p q (.ref j0 pth col) y log)
    (g u : Nat) (val : live g p = N (2*u) []) :
    ∃ b, j0 = .cut b ∧ row g b i = u := by
  have e := h.observe g
  rw [val,live,onList _ _ _ (inputsClosed _ _),onList _ _ _ (inputsClosed _ _)] at e
  have r := (nInj e).1
  cases j0 with
  | probe => simp only [numberOf] at r; omega
  | cut a => exact ⟨_,rfl, by simp only [numberOf] at r; omega⟩

end Colour117
````
