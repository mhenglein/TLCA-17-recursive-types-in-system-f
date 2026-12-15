# Maintain all three counters along a branch

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Ledger

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

structure From where
  cut : Cut
  birth : Nat
  prior : List Event

/-- A single branch extends one book, with three separate counters. -/
inductive Sequence (b : From) : Nat → Nat → List Event → Pages → Prop where
  | start : Sequence b b.cut.choice b.birth b.prior []
  | cons {n m hist pages} {e : Entry} :
      Sequence b n m hist pages → e.id = hist.length → e.event.start = n →
      e.event.first = m → n ≤ e.event.finish → m ≤ e.event.limit → Honest e →
      Sequence b e.event.finish e.event.limit (e.event :: hist) (e :: pages)

variable {b : From} {pages : Pages} {n m : Nat} {past : List Event}

theorem Sequence.earlier (s : Sequence b n m past pages) :
    b.cut.choice ≤ n ∧ b.birth ≤ m ∧ b.prior.length ≤ past.length := by
  induction s with
  | start => exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  | cons _ _ _ _ h k _ ih =>
    exact ⟨Nat.le_trans ih.1 h,Nat.le_trans ih.2.1 k,Nat.le_succ_of_le ih.2.2⟩

theorem Trip.sequence {v l z f j k hist}
    {a : D v} {w : Deck l} {e : D z} {d : Deck f}
    {p : Tape a} {q : Rack w} {x : Tape e} {y : Rack d} {log : List Entry}
    (h : Trip n m past j k hist p q x y log)
    (s : Sequence b n m past pages) : Sequence b j k hist (log ++ pages) := by
  induction h generalizing pages with
  | done => exact s
  | step _ _ _ _ _ ih => exact ih s
  | @gate d s' t x l n j u m h k y z f hist log past g ok a w c e r line left right items p q w' head out _ _ op _ ih =>
    let page : Entry := ⟨past.length,⟨g,d,s',t,n,j,m,h⟩,line,items⟩
    rw [List.append_assoc]
    obtain ⟨i,k⟩ := bounds op.restore
    exact ih (.cons (e:=page) s rfl rfl rfl i k op.numbers)

theorem extendRange {i j k : Nat} (h : i ≤ j) (v : j ≤ k) :
    List.range' i (j-i) ++ List.range' j (k-j) = List.range' i (k-i) := by
  have e := List.range'_append_1 (s:=i) (m:=j-i) (n:=k-j)
  rwa [show i+(j-i)=j by omega,show j-i+(k-j)=k-i by omega] at e

def allChoices (log : Pages) := log.reverse.flatMap (fun e => issued e.items)
def allBirths (log : Pages) := log.reverse.flatMap (fun e => births e.items)

theorem Sequence.listed (s : Sequence b n m past pages) :
    past = pages.map Entry.event ++ b.prior ∧
    pages.reverse.map Entry.id = List.range' b.prior.length (past.length-b.prior.length) ∧
    allChoices pages = List.range' b.cut.choice (n-b.cut.choice) ∧
    allBirths pages = List.range' b.birth (m-b.birth) := by
  induction s with
  | start => simp [allChoices,allBirths]
  | @cons n m h ps e prev ix a g le lt ok ih =>
    obtain ⟨l,r,len⟩ := prev.earlier
    obtain ⟨old,oldId,oldCs,oldBs⟩ := ih
    refine ⟨by simp [← old],?_,?_,?_⟩
    · simp only [List.reverse_cons,List.map_append,List.map_singleton,oldId,ix,List.length_cons]
      rw [show h.length+1-b.prior.length = h.length-b.prior.length+1 by omega,
        List.range'_1_concat,show b.prior.length+(h.length-b.prior.length)=h.length by omega]
    · unfold allChoices at *
      simp only [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,oldCs,ok.1,a]
      exact extendRange l le
    · unfold allBirths at *
      simp only [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,oldBs,ok.2,g]
      exact extendRange r lt

theorem Sequence.distinct (s : Sequence b n m past pages) :
    (pages.reverse.map Entry.id).Nodup ∧ (allChoices pages).Nodup ∧ (allBirths pages).Nodup := by
  obtain ⟨_,l,h,t⟩ := s.listed
  rw [l,h,t]
  exact ⟨List.nodup_range',List.nodup_range',List.nodup_range'⟩

end Colour117
````
