import FrontierResearch.IteratorH.Lower

/-! From a handler for the old H test to a handler under the new one.
Both maps and the reader see the very same hidden choice. -/
namespace F17.Layered.IteratorH.Second
open Pure.Model PairLaw
open PairLaw.Filtered (filterPair)
open Tags (Can Assignment)
open Cofinal (total)

variable {W : PairLaw.Policy} {j i l s : Nat} {t v : Ty} {p b d A : Can}
  {e α : Column} {q r : Binary} {π μ ν : Assignment} {δ : Table} {σ : Relations} {x y : D}

theorem Rows.readerPair (w : Rows W)
    (k : low (P a) (add b μ) x)
    (h : Refine.holds 0 (P a) (add b μ) (add d ν) x)
    (z : holds W j (P a) (PairLaw.bind 0 q σ) (add p π) (more e δ)
      (add b μ) (add d ν) x y) (e' : Column) :
    PairLaw.holds W (P a) (PairLaw.bind 0 (filterPair b d q) σ) (add p π) (more e' δ) x y := by
  intro t ot i P E R choice u cu pu eu v cv ruv
  have c := both k h i cu
  exact ⟨c.1,c.2,z t ot i P E _ _ R (w.reuse choice j)
    u cu pu eu (relax pu _ _) pu v cv ruv⟩

set_option maxHeartbeats 1200000

theorem Rows.step (w : Rows W) (hx : allow W j t i p e b d q) (f : spare s)
    (k : PairLaw.holds W S
      (PairLaw.bind 0 r (PairLaw.bind 0 (filterPair b d q) σ))
      (add A (add p π)) (more α (more (edit i e s b) δ)) x y) :
    holds W j S (PairLaw.bind 0 r (PairLaw.bind 0 q σ))
      (add A (add p π)) (more (edit l α s total) (more e δ))
      (add (extra j l A) (add b μ)) (add (α s) (add d ν)) x y := by
  intro Z oz m Q E B D U z
    j0 cj pj ej bj dj j1 cj1 hj
    r0 cr pr er br dr r1 cr1 hr
    a0 ca pa ea ba da a1 ca1 ha
  refine k Z oz m Q _ _ (w.inner z s) j0 cj pj ?_ j1 cj1 ?_
    r0 cr pr ?_ r1 cr1 ?_ a0 ca pa ?_ a1 ca1 (w.readerPair ba da ha _)
  · intro u x cx vx
    change (edit i e s b u).holds (Tags.ap j0 x)
    change (edit m E s (meet (E s) (meet B D)) u).holds x at vx
    by_cases g : u = s
    · subst u
      have h := w.intoInner z f vx
      exact w.fromFirst hx f (bj x cx h.1) (dj x cx h.1 h.2)
    rw [old g]
    rw [old g] at vx
    exact ej u x cx vx
  · intro x cx px ex y cy v
    exact ⟨bj x cx v.1,dj x cx v.1 v.2.1,hj x cx px (fun u => retain (i := m) (e := E) (s := s) (b := B) (d := D) (u := u) (ex u)) v.1 v.2.1 y cy v.2.2⟩
  · intro u x cx vx
    change (edit m E s (meet (E s) (meet B D)) u).holds x at vx
    by_cases g : u = s
    · subst u
      have h := w.intoInner z f vx
      exact dr x cx h.1 h.2
    have h : (edit l α s total u).holds (Tags.ap r0 x) := er u x cx (by rw [old g] at vx; exact vx)
    rwa [old g] at h
  · intro x cx px ex y cy v
    exact hr x cx px (fun u => retain (i := m) (e := E) (s := s) (b := B) (d := D) (u := u) (ex u)) v.1 v.2.1 y cy v.2.2
  · intro u m' _ X x cx px
    change (edit m E s (meet (E s) (meet B D)) u).holds _
    by_cases g : u = s
    · subst u
      by_cases n : m = 0
      · rw [show edit m E s (meet (E s) (meet B D)) s = meet (E s) (meet B D) from if_pos ⟨n,rfl⟩]
        exact ⟨ea s m' trivial X _ cx px,both ba da m' cx⟩
      rw [same n]
      exact ea s m' trivial X _ cx px
    rw [old g]
    exact ea u m' trivial X _ cx px

end F17.Layered.IteratorH.Second
