import FrontierResearch.ChoiceUnions.Fold

/-! A family of individually addressable yes/no tests.
Merging needs equality of all the relevant answers. -/
namespace F17.ChoiceUnions
open SwappedModels (add front next head tail)
open ExactResources (Web Bag bag single listRep Pred Value Env tag val table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB
  fits fitsOne fitsEmpty provides present supports presentSupports provided offer presented offerSupport)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open TraceRelabeling (forest Node leaf Jty Y nextNode skip ask require)

variable {w : Web} {R A B : Type} [Cost R]

variable {I : Type}

variable (f : Family I w)

def joins (m n z : I) := ∀ P i p, f.act m P i p → f.act n P i p → f.act z P i p

theorem fire {m n z} (a : joins f m n z) {P i h}
    (x : triggers f m P i h) (y : triggers f n P i h) : triggers f z P i h :=
  (fitsMembers _ _).mpr fun p u =>
    a P i p ((fitsMembers _ _).mp x p u) ((fitsMembers _ _).mp y p u)

def answers (q : w.D) (m : I) (i : World) (l : List w.D) (h : w.D) :=
  triggers f m (least f q i l) i h

def accepts (q : w.D) (m : I) :=
  ∀ P, persistent P → consumes f m q P

theorem pass {q m n z} (a : joins f m n z)
    (e : ∀ i l h, answers f q m i l h → answers f q n i l h)
    (v : accepts f q m) : accepts f q z := by
  intro P k
  apply (reading f z q P).mpr
  intro i h
  let l := selected w q i P
  let Q := least f q i l
  have r : Candidates f q i l Q := minimum f q i l
  have o : Candidates f q i l P := selectOk f k h
  have sub : fromHere i Q P := fun _ _ _ t => t P o
  apply sub i (here _)
  apply (reading f m q Q).mp (v Q r.1) i
  intro j b
  by_cases u : j = i
  · subst j
    intro c d t
    have w' := fire f a t (e i l c t)
    have j := h i (here _) c d (rises f z sub w')
    exact r.2.1 c (chosen d j)
  exact r.2.2 j b u m

theorem fixedPass {q m n z} (a : joins f m n z) (P)
    (e : ∀ i h, triggers f m P i h → triggers f n P i h)
    (v : consumes f m q P) : consumes f z q P := by
  rw [reading] at v ⊢
  intro i h
  exact v i fun j b c d t => h j b c d (fire f a t (e j c t))

abbrev RecordIndex (A : Type) := World × List A × A

def record (q : w.D) (m : I) (i : RecordIndex w.D) := answers f q m i.1 i.2.1 i.2.2
def fixedRecord (P : Tree w.D) (m : I) (i : RecordIndex w.D) :=
  triggers f m P i.1 i.2.2

theorem moveOpen {q m n z} (a : joins f m n z) (e : record f q m = record f q n)
    (v : accepts f q m) : accepts f q z :=
  pass f a (fun i l h => Eq.mp (congrFun e (i,l,h))) v

theorem moveFixed {q m n z} (a : joins f m n z) (P)
    (e : fixedRecord f P m = fixedRecord f P n) (v : consumes f m q P) : consumes f z q P :=
  fixedPass f a P (fun i h => Eq.mp (congrFun e (i,[],h))) v

end F17.ChoiceUnions
