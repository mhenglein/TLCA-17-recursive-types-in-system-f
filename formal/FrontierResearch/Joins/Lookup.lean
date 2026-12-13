import FrontierResearch.Joins.Relay

namespace F17.Joins.Relay
open Pure.Model Diagonal
open Tags (extendAt bot cb cp ap eval closedAp constFin initial finAp)

def w := start N C
def family := echo (.arr (.var 0) (.var 1))
def tags := names body C reader
def policy (l) := big body w tags l
def arg := code (other N)

theorem cw : Closed w := closedAp (closedRaw N C) _
theorem cf : Closed family := echoClosed _

def observe (l : List Ty) : Observation where
  test z := ∀ i ∈ tags, ap (ap (ap z (code i)) family) (Joins.probe body l i) .ground
  finite := by
    intro f p x
    exact every tags (fun i y => ap (ap (ap (f y) (code i)) family) (Joins.probe body l i) .ground)
      (fun i => finAp (finAp (finAp p (constFin (code i))) (constFin family))
        (constFin (Joins.probe body l i)) x .ground)

def handler (l) := (observe l).step N w
theorem ch (l) : Closed (handler l) := (observe l).closed N w

theorem passes (l) : holds (policy l) V (extendAt 0 answer initial) (handler l) := by
  intro i _ q d z hz lz u hu lu p hp _
  rw [handler,(observe l).invoke _ _ (show Closed (code i) from cp _) hz hu hp]
  change answer.holds ((observe l).gate N w (code i) z u)
  by_cases e : code i (key N) ∧ (observe l).test z
  · rw [(observe l).success e]
    rcases d.1 ((hit i N).mp e.1) with m|⟨j,v,m⟩
    · exact builds (lu w cw m)
    · have b := lz j (proper v).1 palette ((privateAt v _ _ _).mpr (.inl rfl))
        family cf (echoPasses (u := .arr (.var 0) (.var 1)) rfl _ _)
        (Joins.probe body l j) (Joins.probeClosed _ _ _) m
      exact False.elim (low b (e.2 j v))
  · rw [(observe l).silent e]
    exact answer.base

/-- The reply family returns its tag even on the empty term argument. -/
theorem reply (j) : ap (ap family (code j)) bot = code j :=
  echoes (.arr (.var 0) (.var 1)) j

theorem forwarded {ξ ρ : Env} (p : ρ 1 = family) (j) :
    Joins.run body (ap (val relay ξ ρ) (code j)) = code j := by
  simp only [body,Joins.run]
  unfold relay
  rw [val,eval (finVal _ (Tags.change _) (Tags.fixed _)) (show Closed (code j) from cp _),
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cb,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cb,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cb]
  change ap (ap (ρ 1) (code j)) bot = code j
  rw [p,reply]

end F17.Joins.Relay
