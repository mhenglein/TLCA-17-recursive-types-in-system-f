# Carry each supplied type and number each child gate

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Steps

namespace Colour117
open F17 FirstPass Cut17.Numbered

/-- A record includes actual arguments, even those absent from the
    ordinary Event fields. No comparison of full expansions is used. -/
inductive Item where
  | sent (i : Nat) {a : A} (x : Paint a)
  | born (tag : Tag) (written : Ty) {s t} (left : Colours s) (right : Colours t)
  | tip {a b} (left : Paint a) (right : Paint b)

inductive Aperture (ev : Nat) (path : List Nat) (r : Line) :
    Ty → {s t : FirstPass.Env} → Colours s → Colours t → List Nat → Nat →
    Nat → {l : Fs} → Nat → {u : Fs} → {z : Deck l} → {b : Deck u} →
    Rack z → Rack b → Nat → Nat → List Item → Prop where
  | stop {i s t w pos n l u m} {z : Deck l} {b : Deck u}
      {x : Rack z} {y : Rack b} {left : Colours s} {right : Colours t} :
      Ending (_a:=s i) (_b:=t i) z b → Finish r x y →
      Aperture ev path r (.var i) left right w pos n n x y m m [.tip (left i) (right i)]
  | arr {a d s t w pos n j l u x m k} {v : D x} {z : Deck l} {b : Deck u}
      {p : Tape v} {xs : Rack z} {ys : Rack b} {left : Colours s} {right : Colours t} {log}
      (ok : Aligned s t w) :
      Aperture ev path r d left right w (pos+1) n j xs ys (m+1) k log →
      Aperture ev path r (.arr a d) left right w pos n j
        (u:=.arg (.gate a t s x)::u)
        (b:=.arg (.gate ⟨m,pos::path,some ev,w⟩ (reverseSides ok) v) b)
        (.arg p xs) (.arg (.gate (r.child ev) right left p) ys) m k
        (.born ⟨m,pos::path,some ev,w⟩ a right left :: log)
  | all {d s t w pos n j l u a m k} {z : Deck l} {b : Deck u}
      {p : Paint a} {xs : Rack z} {ys : Rack b} {left : Colours s} {right : Colours t} {log} :
      Aperture ev path r d (save left (.rx n ev r p)) (save right p)
        (n::w) pos (n+1) j xs ys m k log →
      Aperture ev path r (.all d) left right w pos n j
        (.inst p xs) (.inst (.rx n ev r p) ys) m k (.sent n p :: log)

theorem aperture {ev path d s t w pos n j l u m k} {z : Deck l} {b : Deck u}
    (h : Opening ev path d s t w pos n j z b m k) (r)
    (left : Colours s) (right : Colours t) (a : Rack z) :
    ∃ o : Rack b, ∃ log, Aperture ev path r d left right w pos n j a o m k log := by
  induction h with
  | stop q =>
    obtain ⟨o,c⟩ := finish q r a
    exact ⟨_,_,.stop q c⟩
  | arr ok _ ih =>
    cases a with
    | arg p a =>
      obtain ⟨o,z,c⟩ := ih left right a
      exact ⟨_,_,.arr ok c⟩
  | @all d s t w pos n j l u v m k z b h ih =>
    cases a with
    | inst p a =>
      obtain ⟨o,z,c⟩ := ih (save left (.rx n ev r p)) (save right p) a
      exact ⟨_,_,.all c⟩

variable {ev path r d s t w pos n j l u m k} {z : Deck l} {b : Deck u}
    {x : Rack z} {y : Rack b} {left : Colours s} {right : Colours t} {log}

theorem Aperture.restore (h : Aperture ev path r d left right w pos n j x y m k log) :
    Opening ev path d s t w pos n j z b m k := by
  induction h with
  | stop a _ => exact .stop a
  | arr p _ g => exact .arr p g
  | all _ g => exact .all g

theorem Aperture.keeps (h : Aperture ev path r d left right w pos n j x y m k log)
    (g) : inputs g x = inputs g y := by
  induction h with
  | stop _ a => exact finishInputs a g
  | arr _ _ f => exact congrArg (List.cons _) f
  | all _ f => exact f

def issued : List Item → List Nat
  | [] => []
  | .sent n _ :: l => n :: issued l
  | _ :: l => issued l

def births : List Item → List Nat
  | [] => []
  | .born tag _ _ _ :: l => tag.birth :: births l
  | _ :: l => births l

theorem Aperture.numbers (h : Aperture ev path r d left right w pos n j x y m k log) :
    issued log = List.range' n (j-n) ∧ births log = List.range' m (k-m) := by
  induction h with
  | stop => simp [issued,births]
  | @arr _ _ _ _ _ _ _ _ _ _ _ m k _ _ _ _ _ _ _ _ _ _ a ih =>
    have lt := (bounds a.restore).2
    have e : k-m = (k-(m+1))+1 := by omega
    simp [issued,births,e,ih,List.range']
  | @all _ _ _ _ _ n j _ _ _ _ _ _ _ _ _ _ _ _ _ a ih =>
    have lt := (bounds a.restore).1
    have e : j-n = (j-(n+1))+1 := by omega
    simp [issued,births,e,ih,List.range']

end Colour117
````
