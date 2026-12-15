# Retain the exact old and new source of every alias

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import AliasTrace

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

abbrev Pages := List Entry
def InEnv (b : Cut) (book : Pages) {s} (u : Colours s) := ∀ i, Account b book (u i)

def Original {s t} (r : Line) (g : Tag) (d : Ty) (u : Colours s) (w : Colours t) :=
  r = ⟨⟨r.root.firstLeaf,g,d,s,t⟩,r.above,false,[]⟩ ∧ u = old r.left ∧ w = old r.right

def Location (book : Pages) {s t} (r : Line) (g : Tag) (d : Ty) (u : Colours s) (w : Colours t) :=
  Original r g d u w ∨
    ∃ e ∈ book, r = e.line.child e.id ∧ .born g d u w ∈ e.items

def InTape (b : Cut) (book : Pages) : {v : FirstPass.V} → {d : D v} → Tape d → Prop
  | _, _, .ref _ _ p => Account b book p
  | _, _, .code _ u x => InEnv b book u ∧ ∀ l i, InTape b book (x l i)
  | .gate d _ _ _, .gate g _ _, .gate r u w x =>
      Location book r g d u w ∧ InEnv b book u ∧ InEnv b book w ∧ InTape b book x

def InRack (b : Cut) (book : Pages) : {l : Fs} → {d : Deck l} → Rack d → Prop
  | _, _, .nil => True
  | _, _, .arg x y => InTape b book x ∧ InRack b book y
  | _, _, .inst p y => Account b book p ∧ InRack b book y
  | _, _, .up _ y | _, _, .down _ y => InRack b book y

variable {b : Cut} {book more : Pages}

theorem Account.add {a} {p : Paint a} (h : Account b book p) (m : book ⊆ more) :
    Account b more p := by
  induction p with
  | rx i e r x ih =>
    obtain ⟨z,v,eq⟩ := h.2.1
    exact ⟨h.1,⟨z,m v,eq⟩,ih h.2.2⟩
  | arr _ _ l r => exact ⟨l h.1,r h.2⟩
  | all _ _ ih => exact ih h
  | _ => exact h

theorem InEnv.add {s} {e : Colours s} (h : InEnv b book e) (m : book ⊆ more) :
    InEnv b more e := fun i => (h i).add m

theorem InTape.add {v} {d : D v} {x : Tape d} (h : InTape b book x) (m : book ⊆ more) :
    InTape b more x := by
  induction x with
  | ref => exact Account.add h m
  | code _ _ _ ih => exact ⟨h.1.add m,fun l i => ih l i (h.2 l i)⟩
  | gate _ _ _ _ ih =>
    refine ⟨?_,h.2.1.add m,h.2.2.1.add m,ih h.2.2.2⟩
    rcases h.1 with old|⟨e,a,w⟩
    · exact Or.inl old
    · exact Or.inr ⟨e,m a,w⟩

theorem InRack.add {l} {d : Deck l} {y : Rack d} (h : InRack b book y) (m : book ⊆ more) :
    InRack b more y := by
  induction y with
  | nil => trivial
  | arg _ _ ih | inst _ _ ih => exact ⟨h.1.add m,ih h.2⟩
  | up _ _ ih | down _ _ ih => exact ih h

theorem InEnv.push {s a} {u : Colours s} {x : Paint a}
    (h : InEnv b book u) (e : Account b book x) : InEnv b book (save u x) := by
  rintro (_|i)
  · exact e
  · exact h i

theorem InEnv.read {s} {u : Colours s} (h : InEnv b book u) (q k d) :
    Account b book (paintRead q u k d) := by
  induction d generalizing k with
  | arr _ _ a e => exact ⟨a k,e k⟩
  | all _ ih => exact ih (k+1)
  | var i =>
    have castOK : ∀ {a a'} (e : a = a') (w : Paint a = Paint a') (x : Paint a),
        Account b book x → Account b book (cast w x) := by
      intro a a' e w x
      cases e
      exact id
    simp only [paintRead]
    by_cases hi : i < k
    · have r : Nat.decLt i k = .isTrue hi := Subsingleton.elim _ _
      simp only [r,id]
      apply castOK
      · simp [FirstPass.read,hi]
      · trivial
    · have r : Nat.decLt i k = .isFalse hi := Subsingleton.elim _ _
      simp only [r,id]
      apply castOK
      · simp [FirstPass.read,hi]
      · exact h _

theorem bookStart {s} {u : Colours s} (e : InEnv b book u) (q) {j} (le : b.name ≤ j) (d) :
    InRack b book (startRack q u j d) := by
  induction d generalizing s j with
  | var => trivial
  | arr a _ _ ih => exact ⟨e.read q 0 a,ih e (by omega)⟩
  | all _ ih => exact ⟨le,ih (e.push (x:=.fresh q j) le) (by omega)⟩

theorem bookOld {s n j ds} (h : Shelf (AtDate n j ds) s) (q) :
    InEnv ⟨j,n⟩ book (old (s:=s) q) := fun i => ⟨(h i).1,(h i).2.1⟩

theorem bookPrime {v n j ds} {d : D v}
    (h : Stored (AtDate n j ds) v) (k p) : InTape ⟨j,n⟩ book (prime d k p) := by
  induction d generalizing k p with
  | ref => exact ⟨h.1,h.2.1⟩
  | code _ ih => exact ⟨bookOld h.1 _,fun _ i => ih i (h.2 i) _ _⟩
  | gate _ _ _ ih =>
    exact ⟨Or.inl ⟨rfl,rfl,rfl⟩,bookOld h.1 _,bookOld h.2.1 _,ih h.2.2 _ _⟩

end Colour117
````
