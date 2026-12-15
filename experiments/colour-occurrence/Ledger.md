# Record each gate payload and validate the book

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Book

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

/-- A sent operand comes from the prior book. A child or terminal
    can use earlier receptions of this very demand, recorded in order. -/
def Cited (b : Cut) (prior : Pages) (e : Entry) : Item → Prop
  | .sent _ p => Account b prior p
  | .born _ _ l u => InEnv b (e::prior) l ∧ InEnv b (e::prior) u
  | .tip x y => Account b (e::prior) x ∧ Account b (e::prior) y

inductive Written (b : Cut) : Pages → Prop where
  | start : Written b []
  | entry {e prior} : Written b prior → Honest e →
      (∀ i ∈ e.items, Cited b prior e i) → Written b (e::prior)

variable {baseCut : Cut} {book : Pages}

theorem InRack.picked {l v k} {b : Deck l} {a : D v} {r : Rack b} {p : Tape a}
    (h : InRack baseCut book r) (s : Picked r k p) : InTape baseCut book p := by
  induction s with
  | here => exact h.1
  | arg _ ih | inst _ ih => exact ih h.2
  | up _ ih | down _ ih => exact ih h

theorem hopBook {v x l u} {a : D v} {b : Deck l} {e : D x} {d : Deck u}
    {k : Tape a} {s : Rack b} {t : Tape e} {w : Rack d}
    (h : Hop k s t w) (q : InTape baseCut book k) (y : InRack baseCut book s) :
    InTape baseCut book t ∧ InRack baseCut book w := by
  cases h with
  | fetch => exact ⟨q.2 0 _,y⟩
  | app => exact ⟨q,⟨q.1,fun _ => q.2 _⟩,y⟩
  | inst => exact ⟨q,q.1.read _ _ _,y⟩
  | gen => exact ⟨⟨q.1.push y.1,q.2⟩,y.2⟩
  | lam =>
    refine ⟨⟨q.1,?_⟩,y.2⟩
    intro l i
    cases i with
    | zero => exact y.1
    | succ => exact q.2 _ _

theorem openBook {ev path r d s t w pos n j l u m k} {z : Deck l} {b : Deck u}
    {x : Rack z} {y : Rack b} {left : Colours s} {right : Colours t} {log}
    (op : Aperture ev path r d left right w pos n j x y m k log)
    (e : Entry) (eid : e.id = ev) (line : e.line = r) (inside : log ⊆ e.items)
    (lo : baseCut.choice ≤ n)
    (l : InEnv baseCut (e::book) left) (t : InEnv baseCut (e::book) right)
    (h : InRack baseCut book x) :
    InRack baseCut (e::book) y ∧ ∀ i ∈ log, Cited baseCut book e i := by
  have ext : book ⊆ e::book := fun _ h => List.mem_cons_of_mem _ h
  induction op with
  | stop _ f =>
    refine ⟨?_,?_⟩
    · have s := h.add ext
      cases f <;> exact s
    · simp only [List.forall_mem_singleton,Cited]
      exact ⟨l _,t _⟩
  | arr _ _ ih =>
    obtain ⟨v,g⟩ := ih (fun _ h => inside (List.mem_cons_of_mem _ h)) lo l t h.2
    refine ⟨⟨⟨Or.inr ⟨e,List.mem_cons_self,by rw [line,eid],inside List.mem_cons_self⟩,
      t,l,h.1.add ext⟩,v⟩,?_⟩
    intro i m
    rcases List.mem_cons.mp m with rfl|z
    · exact ⟨t,l⟩
    · exact g _ z
  | @all d s t' w pos n j l' u a m k z b p xs ys left right log rest ih =>
    have stamp : Account baseCut (e::book) (.rx n ev r p) :=
      ⟨lo,⟨e,List.mem_cons_self,eid,line,inside List.mem_cons_self⟩,h.1.add ext⟩
    obtain ⟨v,g⟩ := ih (fun _ h => inside (List.mem_cons_of_mem _ h)) (by omega)
      (l.push stamp) (t.push (h.1.add ext)) h.2
    refine ⟨⟨stamp,v⟩,?_⟩
    intro i m
    rcases List.mem_cons.mp m with rfl|z
    · exact h.1
    · exact g _ z

theorem Trip.ledger {v l n m past z f j k hist}
    {a : D v} {b : Deck l} {e : D z} {d : Deck f}
    {p : Tape a} {q : Rack b} {x : Tape e} {y : Rack d} {log : List Entry}
    (h : Trip n m past j k hist p q x y log) (lo : baseCut.choice ≤ n)
    (valid : Written baseCut book) (start : InTape baseCut book p) (args : InRack baseCut book q) :
    Written baseCut (log ++ book) ∧ InTape baseCut (log ++ book) x ∧
      InRack baseCut (log ++ book) y := by
  induction h generalizing book with
  | done => exact ⟨valid,start,args⟩
  | step _ _ _ mv _ ih =>
    obtain ⟨t,s⟩ := hopBook mv start args
    exact ih lo valid t s
  | @gate d s t x l n j u m h k y z f hist log past g ok a b c e r line left right items p q w head out _ _ op tail ih =>
    let page : Entry := ⟨past.length,⟨g,d,s,t,n,j,m,h⟩,line,items⟩
    have ext : book ⊆ page::book := fun _ h => List.mem_cons_of_mem _ h
    obtain ⟨stack,recorded⟩ := openBook op page rfl rfl (fun _ h => h) lo
      (start.2.1.add ext) (start.2.2.1.add ext) args
    have fresh : Written baseCut (page::book) := .entry valid op.numbers recorded
    have high := (bounds op.restore).1
    rw [List.append_assoc]
    exact ih (by omega) fresh (start.2.2.2.add ext) stack

end Colour117
````
