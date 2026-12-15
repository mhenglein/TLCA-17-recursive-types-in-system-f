# Keep initial gate colours and private expansions fixed

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Plan

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

open Cut17

def Historical (t : Ty) (hist : List Event) (p : Region) :=
  ∀ s ∈ p, Born t hist s.written s.tag

def Prior (t : Ty) (hist : List Event) : Check
  | _, _, _, .cut _, p, _ => Historical t hist p
  | _, _, _, .probe, _, _ => True

theorem onAll {f} (m : Tm) (h : ∀ i j, f i j) : onFree m f := by
  induction m generalizing f with
  | var => exact h _ _
  | app _ _ l r => exact ⟨l h,r (fun _ => h _)⟩
  | gen _ ih | inst _ _ ih => exact ih h
  | lam _ _ ih =>
    apply ih
    intro l i
    cases i with
    | zero => trivial
    | succ i => exact h _ _

theorem priorInput {v t hist} {a : D v} (h : Track (Born t hist) a) (b)
    {p} (u : Historical t hist p) : Colour117.All (Prior t hist) (prime a b p) := by
  induction a generalizing b p with
  | ref => exact u
  | code e ih =>
    simp only [Colour117.All,prime]
    exact onAll _ fun _ i => ih i (h i) _ u
  | gate _ _ _ ih =>
    apply ih h.2
    intro z m
    rcases List.mem_cons.mp m with rfl|mem
    · exact h.1
    · exact u z mem

theorem Trip.path {v n m past z f j k hist i o path s l d start}
    {a : D v} {b : Deck f} {y : Rack b} {log t p}
    (h : Trip (z:=.ref i z) (c:=.ref o) n m past j k hist
      (prime a 0 []) (startRack (s:=s) [] start l d)
      (.ref (.cut p) path (.old path z)) y log)
    (u : Track (Born t past) a) : Historical t past path :=
  (followAll h (priorInput u 0 (by intro x g; cases g))
    (allProbes (f:=Prior t past) (fun _ _ _ _ => trivial) _ _ _ _)).1

theorem sameColour {t n m past path} (h : Forest t n m past)
    (w : Historical t past path) {a b : Scheme} (r : Retain n m a.ink b.ink) :
    b.col path = a.col path := by
  induction path with
  | nil => rfl
  | cons q p ih =>
    have cut := Cut17.Numbered.scope h (w q (List.mem_cons_self))
    rw [Scheme.col,Scheme.col,ih (fun y z => w y (List.mem_cons_of_mem _ z)),r.2 _ cut.1]

theorem sameView {t n m past} (h : Forest t n m past) {cuts}
    (a : Plan t past cuts) {b} (r : Retain n m a.anchor b)
    {path} (w : Historical t past path) {z} (old : Under n z) :
    expand (a.use b) ((a.use b).col path) z =
    expand (a.use a.anchor) ((a.use a.anchor).col path) z := by
  rw [sameColour (a:=a.use a.anchor) (b:=a.use b) h w r]
  generalize (a.use a.anchor).col path = q
  suffices e : ∀ x (p : Bool) k, k ≤ n → Under k x →
      expand (a.use b) p x = expand (a.use a.anchor) p x from e z q n (Nat.le_refl _) old
  intro x
  induction x with
  | idx | ext => intros; rfl
  | arr _ _ l f =>
    intro p k le s
    simp [expand,l p k le s.1,f p k le s.2]
  | all _ g =>
    intro p k le s
    exact congrArg (K.all _) (g p k le s)
  | rx i x g =>
    intro p k le s
    have lt := Nat.lt_of_lt_of_le s.1 le
    have u : (a.use b).oldBit i = (a.use a.anchor).oldBit i := by
      simp only [Scheme.oldBit,Plan.use,r.1 i lt]
      rfl
    rw [expand,u,expand]
    exact g _ _ (Nat.le_of_lt lt) s.2

end Colour117
````
