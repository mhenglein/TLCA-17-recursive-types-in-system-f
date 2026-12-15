# Distinguish probes from older and newer names

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Select

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

def Older (j : Nat) : Check := fun i _ _ _ _ _ => i < j

theorem All.change {v} {d : D v} {p : Tape d} {f g : Check} (a : Colour117.All f p)
    (h : ∀ i o t x q k, f i o t x q k → g i o t x q k) : Colour117.All g p := by
  induction p with
  | ref => exact h _ _ _ _ _ _ a
  | code _ _ _ ih => exact onMap a (fun l i => ih l i)
  | gate _ _ _ _ ih => exact ih a

theorem olderAny {v} {d : D v} {p : Tape d} {j} (h : Colour117.All (Older j) p)
    (p' : Tape d) : Colour117.All (Older j) p' := by
  induction p with
  | ref => cases p'; exact h
  | code _ _ _ ih =>
    cases p' with
    | code _ _ r => exact onMap h (fun l i w => ih l i w (r l i))
  | gate _ _ _ _ ih => cases p'; exact ih h _

theorem entryOlder {s} (q) (u : Colours s) (j d) {high} (h : j+width d ≤ high) :
    Every (Older high) (startRack q u j d) := by
  induction d generalizing s j with
  | var => trivial
  | arr _ _ _ ih =>
    simp only [width] at h
    exact ⟨show j < high by omega,ih _ _ (by omega)⟩
  | all _ ih =>
    simp only [width] at h
    exact ih _ _ (by omega)

theorem youngChild {v s l j d n m past k h hist i t o q z b c e g w}
    {a : D v} {deck : Deck l} {p : Tape a} {u : Colours s} {decl : Paint t}
    {out : Rack deck} {log idx path} {label : D z} {arg : Tape label}
    (r : Trip (z:=.ref i t) (c:=.ref o) n m past k h hist
      p (startRack q u j d) (.ref idx path decl) out log)
    (low : Colour117.All (Older j) p) (sel : Picked out b arg)
    (pick : Pick e d (drop l) b c g w) :
    Colour117.All (Older (j+width d)) arg ∧
    Colour117.All (Need (j+b) (expected q u j d b c)) arg := by
  have prev : Colour117.All (Older (j+width d)) p := low.change (fun i _ _ _ _ _ h =>
    Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
  have missing : Colour117.All (Need (j+b) (expected q u j d b c)) p := by
    apply low.change
    intro i o a p r v lt eq
    change i < j at lt
    omega
  exact ⟨sel.keeps (followAll r prev (entryOlder q u j d (Nat.le_refl _))).2,
    sel.keeps (followAll r missing (actualProbe pick q u j)).2⟩

theorem alreadyGiven {v s l j d n m past k h hist i t o q recipient}
    {a : D v} {deck : Deck l} {p : Tape a} {u : Colours s} {decl : Paint t}
    {out : Rack deck} {log idx path}
    (r : Trip (z:=.ref i t) (c:=.ref o) n m past k h hist
      p (startRack q u j d) (.ref idx path decl) out log)
    (need : Colour117.All (Need i recipient) p) (lt : i < j) :
    (⟨i,o,t,idx,path,decl⟩ : Incoming) = recipient := by
  have noNew : Every (Need i recipient) (startRack q u j d) := by
    apply belowRack
    intro x _ _ _ _ h e
    omega
  exact (followAll r need noNew).1 rfl

def Young {v} (d : D v) (j : Nat) := ∀ p : Tape d, Colour117.All (Older j) p

theorem firstYoung (u v e d) : Young (start u v e d) 1 := by
  have shut (x : Tm) : Young (closedCode x) 1 := by
    intro p
    cases p with
    | code _ _ f =>
      apply onAll
      intro l i
      cases f l i
      exact Nat.zero_lt_succ _
  have app {x y} {a : D x} {b : D y} (l : Young a 1) (r : Young b 1) : Young (appD a b) 1 := by
    intro p
    cases p with
    | code _ _ f =>
      exact ⟨l (f 0 1),r (f 1 0)⟩
  apply app (shut d)
  intro p
  cases p with
  | gate _ _ _ q =>
    apply app (shut e) _ q
    intro y
    cases y
    exact Nat.zero_lt_succ _

end Colour117
````
