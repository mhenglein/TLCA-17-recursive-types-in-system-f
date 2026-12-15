# Check an opening with inherited colours and exact operands

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Reduction

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

/-- Check actual child assignments, including empty slot lists, and
    the type supplied at each reception. -/
def LegalItem (c : Scheme) (r : Line) (ev : Nat) : Item → Prop
  | .sent i p => c.ink.bit i = c.gate r ∧ K.scopeAt 0 (paint c p) ∧
      K.allow (c.hue r.right) (paint c p) ∧
      K.allow (c.hue r.left) (paint c (.rx i ev r p)) ∧
      Link c (.rx i ev r p) p
  | .born t d l u => t.parent = some ev ∧ AtGate c (r.child ev) t d l u
  | .tip x y => Link c x y

def LegalEntry (c : Scheme) (e : Entry) :=
  Lineage e.line e.event.tag ∧ c.ink.gate e.event.tag.birth = c.gate e.line ∧
  ∀ i ∈ e.items, LegalItem c e.line e.id i

def Allocation (c : Scheme) (r : Line) (n j m k : Nat) :=
  (∀ i, n ≤ i → i < j → c.ink.bit i = c.gate r) ∧
  (∀ i, m ≤ i → i < k → c.ink.gate i = c.gate r)

theorem crossing {c : Scheme} {r : Line} {a} {p : Paint a}
    (h : K.allow (c.hue r.right) (paint c p)) (n ev) :
    K.allow (c.hue r.left) (paint c (.rx n ev r p)) := by
  rw [← sides c r,paint]
  exact K.send h _

theorem openStep {ev path r d s t w pos n j l u m k} {z : Deck l} {b : Deck u}
    {x : Rack z} {y : Rack b} {left : Colours s} {right : Colours t} {log}
    (op : Aperture ev path r d left right w pos n j x y m k log)
    {c g aim} (line : g.path = path) (v : AtGate c r g d left right)
    (new : Allocation c r n j m k)
    (args : Carries c x (instAt c r.right right d) aim) :
    Carries c y (instAt c r.left left d) aim ∧
    ∀ it ∈ log, LegalItem c r ev it := by
  induction op with
  | @stop i s t w pos n l u m z b x y left right e f =>
    have endpt := v.free i rfl
    have h : Carries c x (paint c (right i)) aim := by
      simpa [instAt,K.at0,K.read,paints] using args
    refine ⟨?_,?_⟩
    · simpa [instAt,K.at0,K.read,paints] using turnStep e f endpt h
    · simpa only [List.forall_mem_singleton,LegalItem] using endpt
  | @arr a d s t w pos n j l u x m k lab z b p xs ys left right log ok rest ih =>
    have lt := (bounds rest.restore).2
    let tag : Tag := ⟨m,pos::path,some ev,w⟩
    have child : AtGate c (r.child ev) tag a right left := by
      refine ⟨?_,new.2 m (Nat.le_refl _) lt,?_,?_,fun i h => swapLink (v.free i (Or.inl h))⟩
      · unfold tag
        rw [← line]
        exact .born _ _ _ _ v.line
      · rw [childLeft]; exact v.right
      · rw [childRight]; exact v.left
    have stay : AtGate c r g d left right :=
      { v with free := fun i h => v.free i (Or.inr h) }
    cases args with
    | arg arg tail =>
      obtain ⟨out,all⟩ := ih stay ⟨new.1,fun i p => new.2 i (by omega)⟩ tail
      refine ⟨.arg ?_ out,?_⟩
      · have chk := Checked.gate (p:=p) (ok:=reverseSides ok) child
        rw [childLeft,childRight] at chk
        exact chk arg
      · intro it mem
        rcases List.mem_cons.mp mem with rfl|later
        · exact ⟨rfl,child⟩
        · exact all it later
  | @all d s t w pos n j l u a m k z b p xs ys left right log rest ih =>
    have lt := (bounds rest.restore).1
    have bit := new.1 n (Nat.le_refl _) lt
    cases args with
    | inst good permit tail =>
      have sent := crossing (p:=p) (r:=r) permit n ev
      have closed : K.scopeAt 0 (paint c (.rx n ev r p)) := by simpa [paint] using good
      have crossed := afterSend (x:=p) ev bit
      have v' : AtGate c r g d (save left (.rx n ev r p)) (save right p) :=
        ⟨v.line,v.origin,v.left.save closed sent,v.right.save good permit,subLinks v.free crossed⟩
      have h : Carries c xs (instAt c r.right (save right p) d) aim := by
        unfold instAt K.at0
        rw [paintsSave,← K.openRead v.right.1]
        exact tail
      obtain ⟨out,all⟩ := ih v' ⟨fun i u => new.1 i (by omega),new.2⟩ h
      refine ⟨.inst closed sent ?_,?_⟩
      · unfold instAt K.at0 at out
        rw [paintsSave] at out
        rw [K.openRead v.left.1]
        exact out
      · intro it mem
        rcases List.mem_cons.mp mem with rfl|later
        · exact ⟨bit,good,permit,sent,crossed⟩
        · exact all it later

end Colour117
````
