import FrontierResearch.IteratorH.Rows

/-! Lower obligations on the argument of H. The input to S in the
refined test uses the intersection of the two hidden predicates. -/
namespace F17.Layered.IteratorH.Second
open Pure.Model PairLaw
open Tags (Can Assignment)
open Cofinal (total)

variable {W : PairLaw.Policy} {j i l s : Nat} {t v : Ty} {p b d A : Can}
  {e α : Column} {q r : Binary} {π μ ν : Assignment} {δ : Table} {x : D}

theorem both {p b : Can} {π μ ν : Assignment} {u}
    (a : low (P IteratorH.a) (add p π) u)
    (h : Refine.holds 0 (P IteratorH.a) (add b μ) ν u)
    (k) {z} (cz : Closed z) :
    p.holds (Tags.ap (Tags.ap u (Tags.codes.get k)) z) ∧
      (ν 0).holds (Tags.ap (Tags.ap u (Tags.codes.get k)) z) :=
  ⟨a k trivial total z cz trivial,h k total total (fun _ => rfl) z cz trivial trivial⟩

theorem Rows.toPrimary (w : Rows W) (hx : allow W j t i p e b d q)
    (hy : W v l A α r) (f : spare s)
    (h : low S (add A (add p π)) x)
    (k : test S (more α (more (edit i e s b) δ)) x) :
    low S (add (extra j l A) (add b μ)) x := by
  unfold extra
  split
  · intro z _ Z g cg pg u cu pu y cy py
    trivial
  next n =>
    have m : l ≠ 0 := fun v => n (.inl v)
    have a : l ≠ j+2 := fun v => n (.inr v)
    by_cases z : i = 0
    · have v : low S (add (α s) (add (edit i e s b s) (δ s))) x := k s
      rw [w.atSpare hy m f,show edit i e s b s = b from if_pos ⟨z,rfl⟩] at v
      exact v
    by_cases h' : i = j+2
    · have v : low S (add (α (row j)) (add (edit i e s b (row j)) (δ (row j)))) x :=
        k (row j)
      rw [w.away hy m a,same z,w.atHit hx.1 h'] at v
      rw [(hx.2.1 h').1]
      exact v
    rw [(hx.2.2 z h').1]
    exact h

theorem Rows.toColumn (w : Rows W) (hy : W v l A α r) (f : spare s) (g : e s = p)
    (h : low S (add A (add p π)) x)
    (k : test S (more α (more (edit i e s b) δ)) x) :
    test S (more (edit l α s total) (more e δ)) x := by
  intro y
  change low S (add (edit l α s total y) (add (e y) (δ y))) x
  by_cases n : y = s
  · subst y
    rw [g]
    by_cases z : l = 0
    · rw [show edit l α s total s = total from if_pos ⟨z,rfl⟩]
      intro z _ Z a ca pa u cu pu y cy py
      trivial
    rw [same z,w.atSpare hy z f]
    exact h
  have a : low S (add (α y) (add (edit i e s b y) (δ y))) x := k y
  rw [old n] at a
  rw [old n]
  exact a

theorem Rows.toRefined (w : Rows W) (hx : allow W j t i p e b d q)
    (f : spare s) (k : test S (more α (more (edit i e s b) δ)) x) (B : Can) :
    Refine.holds 0 S (add B (add b μ)) (add (α s) (add d ν)) x := by
  intro i X Y _ u cu pu hu z cz pz hz a ca pa ha
  apply k s i trivial (meet X Y) u cu _ z cz _ a ca
  · intro t _ _ y cy _
    exact both pa ha t cy
  · intro y cy gy
    exact w.fromFirst hx f (pu y cy gy.1) (hu y cy gy.1 gy.2)
  · intro y cy gy
    exact hz y cy gy.1 gy.2

end F17.Layered.IteratorH.Second
