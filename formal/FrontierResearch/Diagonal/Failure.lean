import FrontierResearch.Diagonal.Iterator

namespace F17.Diagonal.Iter
open Pure.Model F17.Stream
open Tags (bot cb ap cp closedAp absD closedAbs constFin finAp eval initial)
open Tags.Boundary (finId)
open Fibre (hi hiAp)

def arg := code (other M)
def u := absD (fun x => ap (ap x arg) handler)

theorem cu : Closed u := closedAbs (finAp (finAp finId (constFin _)) (constFin _))
  (fun _ h => closedAp (closedAp h arg) handler)

theorem compute {x} (h : Closed x) : ap u x = ap (ap x arg) handler :=
  eval (finAp (finAp finId (constFin _)) (constFin _)) h

theorem fires : fire M (code M) u := by
  have a : Closed arg := cp _
  constructor
  · exact Ent.refl
  · rw [compute (show Closed hi from cp _),hiAp a,hiAp ch]
    exact Ent.refl

theorem openAt : ap (ap w arg) handler = ap (ap (ap handler (code M)) u) bot := by
  have a : Closed arg := cp _
  unfold w start raw C Hidden.wrap
  rw [val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cb,
    val,eval (finVal _ (Tags.change _) (Tags.fixed _)) a,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) ch]
  have b : tag M (push arg (coded (base M))) = code M := by
    unfold arg
    rw [envEq]
    have o : legal (extend (other M) (base M)) := by
      rintro (_|j)
      · exact (differs M).1
      · exact legalBase M j
    rw [packed o,literal ok]
  simp only [val]
  change ap (ap (ap handler (tag M (push arg (coded (base M))))) u) bot = _
  rw [b]

theorem failure : ¬ admissible M w := by
  intro p
  have a : answer.holds (ap (ap w arg) handler) :=
    p (other M) (differs M).1 answer (fun e => False.elim ((differs M).2 e)) handler ch allowed
  apply noFix a
  exact openAt.trans ((invoke cu cb).trans ((success fires w u).trans (congrArg grow (compute cw))))

theorem control :
    holds full M initial w ∧ ¬ admissible M w ∧ atSite M false C ∧
    bare M ∧ ¬ check true M := by
  refine ⟨normal typed M bot cb (basic _ _ _),failure,
    Classical.byContradiction (fun e => failure (accepted ok typed e)),?_,
    fun e => failure (fromType typed e)⟩
  simp [M,Hidden.M,MIterator.carrier,MIterator.body,MIterator.step,MIterator.stepBody,
    Ty.liftAt,bare,Ty.ok]

end F17.Diagonal.Iter
