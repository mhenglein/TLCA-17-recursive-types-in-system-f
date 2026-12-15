# Determine the marked answer and full log from the input

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import FromCut

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

/-- Pack the dependent indices too. Equality below includes the actual
    value, decorated deck and marked operands, not just a projection. -/
structure StackBox where
  l : Fs
  b : Deck l
  y : Rack b

theorem turnUnique {a b l u v} {z : Deck l} {g : Deck u} {w : Deck v}
    (e : Ending (_a:=a) (_b:=b) z g) (f : Ending (_a:=a) (_b:=b) z w)
    {x : Rack z} {y : Rack g} {p : Rack w} {r}
    (h : Finish r x y) (k : Finish r x p) :
    (⟨_,_,y⟩ : StackBox) = ⟨_,_,p⟩ := by
  cases e <;> cases f <;> cases h <;> cases k <;> first | rfl | contradiction

theorem openUnique {ev path r d s t w pos n j j' l u u' m k k'}
    {a : Deck l} {b : Deck u} {b' : Deck u'} {x : Rack a} {y : Rack b} {y' : Rack b'}
    {left : Colours s} {right : Colours t} {log log'}
    (first : Aperture ev path r d left right w pos n j x y m k log)
    (other : Aperture ev path r d left right w pos n j' x y' m k' log') :
    j = j' ∧ k = k' ∧ (⟨_,_,y⟩ : StackBox) = ⟨_,_,y'⟩ ∧ log = log' := by
  induction first generalizing j' k' u' log' with
  | stop e h => cases other with
    | stop f k => exact ⟨rfl,rfl,turnUnique e f h k,rfl⟩
  | arr _ _ ih => cases other with
    | arr _ p =>
      obtain ⟨l,r,eq,lg⟩ := ih p
      cases eq
      exact ⟨l,r,rfl,by rw [lg]⟩
  | all _ ih => cases other with
    | all p =>
      obtain ⟨l,r,eq,lg⟩ := ih p
      cases eq
      exact ⟨l,r,rfl,by rw [lg]⟩

structure FocusBox where
  v : FirstPass.V
  a : D v
  p : Tape a

theorem moveUnique {v x x' l u u'} {a : D v} {b : Deck l} {c : D x} {e : Deck u}
    {c' : D x'} {e' : Deck u'} {p : Tape a} {q : Rack b} {z : Tape c} {y : Rack e}
    {z' : Tape c'} {y' : Rack e'} (h : Hop p q z y) (f : Hop p q z' y') :
    (⟨_,_,z⟩ : FocusBox) = ⟨_,_,z'⟩ ∧ (⟨_,_,y⟩ : StackBox) = ⟨_,_,y'⟩ := by
  cases h <;> cases f <;> exact ⟨rfl,rfl⟩

def terminalRef : FirstPass.V → Prop
  | .ref .. => True
  | _ => False

theorem Trip.unique {v l n m past z f j k hist z' f' j' k' hist'}
    {a : D v} {b : Deck l} {e : D z} {d : Deck f} {e' : D z'} {d' : Deck f'}
    {p : Tape a} {q : Rack b} {x : Tape e} {y : Rack d} {log}
    {x' : Tape e'} {y' : Rack d'} {log'}
    (first : Trip n m past j k hist p q x y log) (tx : terminalRef z)
    (other : Trip n m past j' k' hist' p q x' y' log') (ty : terminalRef z') :
    j = j' ∧ k = k' ∧ hist = hist' ∧ (⟨_,_,x⟩ : FocusBox) = ⟨_,_,x'⟩ ∧
    (⟨_,_,y⟩ : StackBox) = ⟨_,_,y'⟩ ∧ log = log' := by
  induction first generalizing z' f' j' k' hist' log' with
  | done =>
    cases other with
    | done => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    | step _ l => cases l <;> cases tx
    | gate => cases tx
  | step _ l _ mv _ ih =>
    cases other with
    | done => cases l <;> cases ty
    | gate => cases l
    | step _ _ _ mv' tail =>
      obtain ⟨e,f⟩ := moveUnique mv mv'
      cases e
      cases f
      exact ih tx tail ty
  | gate _ _ op _ ih =>
    cases other with
    | done => cases ty
    | step _ l => cases l
    | gate _ _ op' tail =>
      obtain ⟨rfl,rfl,e,rfl⟩ := openUnique op op'
      cases e
      obtain ⟨v,w,h,f,g,log⟩ := ih tx tail ty
      exact ⟨v,w,h,f,g,by rw [log]⟩

structure NumberedHead where
  v : FirstPass.V
  a : D v

structure NumberedStack where
  l : Fs
  b : Deck l

/-- Runs may stop early at a ready state. For runs to references
    the entire numbered answer is forced, including the final deck. -/
theorem oneAnswer {v s d i u o i' u' o' n m past j f k h hist f' k' h' hist'}
    {a : D v} {b : Deck f} {b' : Deck f'}
    (x : Run (z:=.ref i u) n m past k h hist a (entry s j d) (.ref o) b)
    (y : Run (z:=.ref i' u') n m past k' h' hist' a (entry s j d) (.ref o') b') :
    k = k' ∧ h = h' ∧ hist = hist' ∧
    (⟨.ref i u,.ref o⟩ : NumberedHead) = ⟨.ref i' u',.ref o'⟩ ∧
    (⟨_,b⟩ : NumberedStack) = ⟨_,b'⟩ := by
  obtain ⟨_,_,_,r⟩ := travel x (prime a 0 []) (startRack [] (old []) j d)
  obtain ⟨_,_,_,t⟩ := travel y (prime a 0 []) (startRack [] (old []) j d)
  obtain ⟨l,m,n,p,q,_⟩ := r.unique trivial t trivial
  exact ⟨l,m,n,congrArg (fun z : FocusBox => (⟨_,z.a⟩ : NumberedHead)) p,
    congrArg (fun z : StackBox => (⟨_,z.b⟩ : NumberedStack)) q⟩

end Colour117
````
