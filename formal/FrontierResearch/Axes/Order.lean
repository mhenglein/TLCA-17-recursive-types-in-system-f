import FrontierResearch.Axes.Prime

/-! The minimal primes Q and their maximal extensions E move together. -/
namespace F17.Axes
open Pure.Model
open Tags (bot cb token)
open Positions (big bigClosed)
open Square (subsetD)

structure Map (f : D → D) : Prop where
  closed : ∀ x, Closed x → Closed (f x)
  mono : ∀ {x y}, subsetD x y → subsetD (f x) (f y)

structure Iso (f g : D → D) : Prop where
  go : Map f
  back : Map g
  left : ∀ {x}, Closed x → g (f x) = x
  right : ∀ {y}, Closed y → f (g y) = y

namespace Iso
variable {f g : D → D} (e : Iso f g)
include e

theorem symm : Iso g f := ⟨e.back,e.go,e.right,e.left⟩

theorem low : f bot = bot := by
  refine eqOfBoth ?_ (fun _ h => False.elim h)
  have m : subsetD bot (g bot) := fun _ h => False.elim h
  simpa only [e.right cb] using e.go.mono m

theorem high : f big = big := by
  refine eqOfBoth (fun _ _ => trivial) ?_
  have m : subsetD (g big) big := fun _ _ => trivial
  simpa only [e.right bigClosed] using e.go.mono m

theorem pull {x y} (v : Closed x) (h : subsetD (f x) y) : subsetD x (g y) := by
  simpa only [e.left v] using e.back.mono h

theorem push {x y} (v : Closed y) (h : subsetD x (g y)) : subsetD (f x) y := by
  simpa only [e.right v] using e.go.mono h

theorem transport {u} (p : Prime u) : Prime (f u) := by
  have c := e.go.closed u p.closed
  refine ⟨c,?_,?_,?_⟩
  · apply Classical.byContradiction
    intro a
    have h := e.pull p.closed (y := bot) (fun t r => False.elim (a ⟨t,r⟩))
    rw [e.symm.low] at h
    obtain ⟨v,m⟩ := p.live
    exact h _ m
  · intro a
    have h : subsetD big (f u) := fun _ _ => c (Square.greatest _) a
    have k := e.symm.push (x := big) p.closed h
    rw [e.symm.high] at k
    exact p.proper (k _ trivial)
  · intro x y cx cy a
    have j : subsetD (cap (g x) (g y)) (g (f u)) := by
      apply e.pull (closedCap (e.back.closed _ cx) (e.back.closed _ cy))
      have l : subsetD (cap (g x) (g y)) (g x) := fun _ w => w.1
      have r : subsetD (cap (g x) (g y)) (g y) := fun _ w => w.2
      exact fun _ w => a _ ⟨e.push cx l _ w,e.push cy r _ w⟩
    rw [e.left p.closed] at j
    exact (p.prime _ _ (e.back.closed _ cx) (e.back.closed _ cy) j).imp
      (e.symm.pull cx) (e.symm.pull cy)

theorem minimal (i) : ∃ j, f (Q i) = Q j := by
  obtain ⟨j,h⟩ := contains (e.transport (primeQ i))
  obtain ⟨k,m⟩ := contains (e.symm.transport (primeQ j))
  have r := e.symm.push (primeQ i).closed h
  have a : i = k := Tags.unique (r _ (m _ Ent.refl))
  subst k
  exact ⟨j,eqOfBoth (e.push (primeQ j).closed m) h⟩

theorem above {i j} (a : f (Q i) = Q j) : subsetD (f (E i)) (E j) := by
  apply maximal (e.transport (primeE i))
  intro k h
  obtain ⟨l,m⟩ := e.symm.minimal k
  have r := e.symm.push (primeE i).closed h
  rw [m] at r
  have b := (has i l).mp (r _ Ent.refl)
  subst l
  have eq : Q j = Q k := by rw [← a,← m,e.right (primeQ k).closed]
  exact Tags.unique (show Q j (token k) from eq.symm ▸ (show Q k (token k) from Ent.refl))

theorem paired (i) : ∃ j, f (Q i) = Q j ∧ f (E i) = E j := by
  obtain ⟨j,a⟩ := e.minimal i
  have r : g (Q j) = Q i := by rw [← a,e.left (primeQ i).closed]
  exact ⟨j,a,eqOfBoth (e.above a) (e.symm.pull (primeE j).closed (e.symm.above r))⟩

end Iso
end F17.Axes
