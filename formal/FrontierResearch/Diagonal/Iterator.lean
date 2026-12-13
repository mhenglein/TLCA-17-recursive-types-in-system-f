import FrontierResearch.Diagonal.Example

/-! Why the changed policy cannot be used as an unrestricted model.
Even the standard iterator at the identity body fails the test on w. -/
namespace F17.Diagonal.Iter
open Pure.Model F17.Stream
open Tags (bot cb ap cp closedAp absD closedAbs constFin finAp eval initial)
open Tags.Boundary (finId)
open Fibre (hi hiAp)

def M := Hidden.M (.var 0)
def C := Hidden.wrap (.var 0)
def w := start M C

theorem ok : M.ok 0 := Hidden.good (Nat.zero_lt_succ _)
theorem typed : Has 0 [] C (.arr M M) := Hidden.wrapHas (Nat.zero_lt_succ _)
theorem cw : Closed w := closedAp (closedRaw M C) bot

/-- Use the single function twice, once as the test and once to call. -/
def handler := absD (fun t => absD (fun u => absD (fun _ => output M w t u u)))

theorem outside (z : D) (h : Closed z) (m : z .ground) : ¬ answer.holds z := by
  intro e
  apply Height.noSelf (s := Height.edge Tags.codes Tags.allTags) e
  have b : z = hi := funext fun a => propext ⟨fun _ => Square.greatest a,fun u => h u m⟩
  subst z
  refine ⟨?_,0,trivial,bot,cb,?_⟩
  · simp only [Height.marked,Square.obs,hiAp (Tags.codes.valid _),hiAp cb]
    exact Ent.refl
  · simp only [Height.field,Height.see,Square.obs,hiAp (Tags.codes.valid _),hiAp cb]
    exact .refl _

theorem outFin : Tags.Fin (fun t => absD (fun u => absD (fun _ => output M w t u u))) :=
  fun x a => finite M w finId (constFin (hull (dom a))) (constFin (hull (dom a)))
    x (cod (cod a))

theorem inFin (t) : Tags.Fin (fun u => absD (fun _ => output M w t u u)) :=
  fun x a => finite M w (constFin t) finId finId x (cod a)

theorem ch : Closed handler := by
  apply closedAbs outFin
  intro t _
  apply closedAbs (inFin t)
  intro u a
  apply closedAbs (constFin _)
  intro _ _
  have k : Closed (grow (ap u w)) :=
    Halving.packClosed (cp _) (closedAbs (constFin _) (fun _ _ =>
      closedAbs (constFin _) (fun _ _ => closedAp a w)))
  exact fun _ _ e g => ⟨g.1,k e g.2⟩

theorem invoke {i : Ty} {u p} (a : Closed u) (b : Closed p) :
    ap (ap (ap handler (code i)) u) p = output M w (code i) u u := by
  rw [handler,eval outFin (show Closed (code i) from cp _), eval (inFin _) a,
    eval (constFin _) b]

theorem allowed :
    holds (guard M w) (Hidden.step (.var 0)) (Tags.extendAt 0 answer initial) handler := by
  intro i _ q g u v h p b _
  rw [invoke v b]
  change answer.holds (output M w (code i) u u)
  by_cases e : fire M (code i) u
  · rw [success e]
    rcases g ((hit i M).mp e.1) with a|a
    · exact builds (h w cw a)
    · exact False.elim (outside _ (closedAp v hi) e.2 (h hi (cp _) a))
  · rw [silent e]
    exact answer.base

end F17.Diagonal.Iter
