import FrontierResearch.Joins.Criterion

namespace F17.Joins
open Pure.Model Diagonal
open Tags (ap finAp constFin eval)
open Tags.Boundary (finId)
open Probes (supply)
open Returning (endsAt)
open Interaction (recursion)

def compare (u : Ty) (l is : List Ty) : Observation where
  test j := ∀ i ∈ is, seen u i (ap j (probe u l i))
  finite := by
    intro f p x
    exact every is (fun i y => seen u i (ap (f y) (probe u l i)))
      (fun i => finAp (finAp (finAp p (constFin (probe u l i))) (constFin (code i)))
        (constFin (echo u)) x .ground)

theorem passes (u l is) : (compare u l is).test identity := by
  intro i _
  rw [identity,eval finId (probeClosed _ _ _)]
  exact sees _ _ _

theorem separates {u} (e : endsAt 1 u) (l c r w) :
    (compare u l (names u c r)).separates (big u w (names u c r) l) (carrier u) w := by
  intro q b j _ t h
  rcases b.1 rfl with z|⟨i,v,z⟩
  · exact z
  exact False.elim (excludes v e (h _ (probeClosed _ _ _) z) (t i v))

/-- Every such program pair must make a proper match in the recursor,
even with unboundedly many direct inputs at positive binders. -/
theorem necessary {u c r a f m} (o : (carrier u).ok 0) (e : endsAt 1 u)
    (s : check (m+1) true (.all u))
    (p : Has 0 [] c (.arr a (carrier u))) (z : Has 0 [] r (recursion (carrier u) f))
    (h : Algebra.Law (carrier u) c r) : atSite (carrier u) true r := by
  apply Classical.byContradiction
  intro x
  let l := supply 0 m
  have b : check l.length true (.all u) := by rw [Probes.size]; exact s
  have v := constructorPasses e (Probes.distinct 0 m) (fun _ y => (Probes.fresh y).1)
    b p r (start (carrier u) c)
  exact Observation.criterion _ o (otherAt _ _ _ _ _ _) v (recursorPasses o e v z x)
    (passes _ _ _) (separates e l c r _) h

theorem noRule {u c r a f m} (o : (carrier u).ok 0) (e : endsAt 1 u)
    (s : check (m+1) true (.all u)) (b : bare (carrier u))
    (p : Has 0 [] c (.arr a (carrier u))) (z : Has 0 [] r (recursion (carrier u) f)) :
    ¬ Algebra.Law (carrier u) c r :=
  fun h => impossible (Diagonal.unique b) r 0 [] (Joins.necessary o e s p z h)

open Probes.Mixed (N)

/-- The carrier in Theorem 27. The two programs may both change. -/
theorem mixed {c r a f} (p : Has 0 [] c (.arr a N))
    (z : Has 0 [] r (recursion N f)) : ¬ Algebra.Law N c r := by
  apply Joins.noRule (m := 2) Probes.Mixed.ok rfl _ Probes.Mixed.boundary.1 p z
  simp [check,Probes.Mixed.ask,direct,Probes.width,Instances.sign]

end F17.Joins
