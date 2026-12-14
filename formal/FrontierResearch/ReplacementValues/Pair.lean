import FrontierResearch.ReplacementValues.Probe

/-! Read the pair passed at the first observation. Both projections
are evaluated using the same coordinates and type tag as before. -/
namespace F17.ReplacementValues
open SwappedModels ErasedArguments Pure.Model
open Tags (bot cb)
open CapturedIdentity
open FiniteSpecialisation.Relative (a b)

local notation "one" => raw CapturedIdentity.ident

theorem leavesO (w r i) {x} (c : Closed x) (l : on w r i) :
    trans patch w O r i x = x := by
  refine Eq.trans ?_ (eta c (i+1))
  rw [O,trans,if_pos l]
  apply bindEq
  intro y _
  rw [a,trans,if_pos l]

theorem leavesI (w i) (l : on w 4 i) :
    trans patch w CapturedIdentity.I 4 i (one i) = one i := by
  have v := validRaw CapturedIdentity.ident
  change change patch w CapturedIdentity.I 4 one i = _
  apply applyExt _ (goodChange _ _ _ _ v) v
  intro x cx
  rw [idAt cx,act,change,CapturedIdentity.I,applyArr _ _ cx _ _ _ _ _ l,
    leavesO _ _ _ (feedClosed (v _) _ _) l]
  change act one (change patch w O 5 x) i = _
  rw [idAt (goodChange _ _ _ _ cx),change,leavesO _ _ _ (cx _) (above l (by decide))]

def delivered (w n) := act (change patch w fieldType 2 (incoming n)) zero
theorem deliveredValid (w n) : valid (delivered w n) :=
  actValid (goodChange _ _ _ _ (incomingValid _)) _

theorem muted (w n i) (l : ¬ ErasedArguments.on w 2 i) :
    delivered w n i = put zero i := by
  rw [delivered,act,change,dormant _ _ _ _ _ _ l]
  have e : patch.atGap fieldType 2 i (incoming n i) = supply i := by
    simp [patch,pad]
  rw [e,supply,constAt _ _ vz]

theorem enabled (w n i) (l : on w 2 i) {k} (c : valid k) :
    act (act (delivered w n) zero) k i =
    act (act k (change patch w B 4 (sample n))) (change patch w CapturedIdentity.I 4 one) i := by
  have given : delivered w n i = trans patch w Y 2 i (put (sample n) i) := by
    rw [delivered,act,change,fieldType,applyArr _ _ vz _ _ _ _ _ l]
    change trans _ _ _ _ _ (act (incoming n) (change _ _ _ _ zero) i) = _
    rw [incomingAt _ (goodChange _ _ _ _ vz)]
  let t := Ty.arr B (.arr CapturedIdentity.I a)
  have eq : act (act (delivered w n) zero) k i =
     act (act (change patch w t 3 k) (sample n)) one i := by
    rw [act,act,given,Y,applyAll _ _ vz _ _ _ _ l,applyArr _ _ c _ _ _ _ _ l,a,trans,if_pos l]
    change act (act (put (sample n)) zero) (change patch w t 3 k) i = _
    rw [take _ _ (sampleValid _) vz (goodChange _ _ _ _ c)]
  have e : on w 3 i := above l (by decide)
  unfold t at eq
  rw [eq,act,act,change,applyArr _ _ (sampleValid _) _ _ _ _ _ e,
    applyArr _ _ (validRaw _) _ _ _ _ _ e,a,trans,if_pos e]
  rfl

theorem firstGot (w n i) (l : on w 2 i) :
    CapturedIdentity.first (delivered w n) i = change patch w B 4 (sample n) i := by
  rw [CapturedIdentity.first,enabled _ _ _ l (validRaw _),
    fstAt (goodChange _ _ _ _ (sampleValid _)) (goodChange _ _ _ _ (validRaw _))]

theorem secondGot (w n) : second (delivered w n) = one := by
  funext i
  unfold second
  by_cases l : on w 2 i
  · rw [enabled _ _ _ l (validRaw _),
      sndAt (goodChange _ _ _ _ (sampleValid _)) (goodChange _ _ _ _ (validRaw _)),
      change,leavesI _ _ (above l (by decide))]
  rw [actHere _ (muted _ _ _ l), take _ _ vz vz (validRaw _),sndAt vz (validRaw _)]

end F17.ReplacementValues
