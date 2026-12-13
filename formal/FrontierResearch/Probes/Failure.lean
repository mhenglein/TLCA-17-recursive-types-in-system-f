import FrontierResearch.Probes.Handler

namespace F17.Probes.Mixed
open Pure.Model Diagonal
open Tags (bot cb ap cp closedAp absD closedAbs constFin finAp eval initial)
open Tags.Boundary (finId)
open Fibre (hi hiAp)
open F17.Stream hiding code

def arg := code (other N)
def table (l) := val read (push arg (coded (base N))) (push (handler l) (push bot Raw.empty))
def u (l) := absD (fun x => ap (ap x arg) (handler l))

theorem ct (l) : Closed (table l) :=
  closedVal read ((valid (base N)).pushD (show Closed arg from cp _))
    ((Raw.valid.pushD cb).pushD (ch l))

theorem cu (l) : Closed (u l) :=
  closedAbs (finAp (finAp finId (constFin _)) (constFin _))
    (fun _ h => closedAp (closedAp h arg) (handler l))

theorem compute (l) :
    ap (u l) w = ap (ap w arg) (handler l) :=
  eval (finAp (finAp finId (constFin _)) (constFin _)) cw

theorem consult (l i) :
    ap (ap (ap (table l) (code i)) bot) (spike i) = hi := by
  have a : Closed (code i) := cp _
  have b : Closed (spike i) := cp _
  unfold table read
  rw [val,eval (finVal _ (Tags.change _) (Tags.fixed _)) a,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cb,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) b]
  change ap (ap (spike i) (code i)) bot = hi
  rw [onTag,hiAp cb]

theorem detects (l) : fires N l (code N) (flip (table l)) := by
  refine ⟨Ent.refl,?_⟩
  intro i _
  rw [seen,flipped (show Closed (spike i) from cp _) (show Closed (code i) from cp _),consult]
  exact Ent.refl

theorem openAt (l) :
    ap (ap w arg) (handler l) =
      ap (ap (ap (ap (handler l) (code N)) (table l)) (u l)) bot := by
  have a : Closed arg := cp _
  unfold w start raw C
  rw [val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cb,
    val,eval (finVal _ (Tags.change _) (Tags.fixed _)) a,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) (ch l)]
  have b : tag N (push arg (coded (base N))) = code N := by
    unfold arg
    rw [envEq]
    have o : legal (extend (other N) (base N)) := by
      rintro (_|j)
      · exact (differs N).1
      · exact legalBase N j
    rw [packed o,literal ok]
  change ap (ap (ap (ap (handler l) (tag N (push arg (coded (base N))))) (table l)) (u l)) bot = _
  rw [b]

theorem fails {l} (g : good l) : ¬ holds (big N w l) N initial w := by
  intro p
  have a : answer.holds (ap (ap w arg) (handler l)) :=
    p (other N) (differs N).1 answer (fun e => False.elim ((differs N).2 e))
      _ (ch l) (passes g)
  apply noFix a
  exact (openAt l).trans ((invoke _ (ct l) (cu l) cb).trans
    ((Probes.success (detects l) w (u l)).trans (congrArg grow (compute l))))

theorem control :
    holds full N initial w ∧ (∀ i ∈ tests N C, holds (small N w (tests N C) i) N initial w) ∧
      ¬ holds (big N w (tests N C)) N initial w := by
  refine ⟨normal typed N bot cb (basic _ _ _),fun _ v => one rfl typed v,fails ?_⟩
  exact fun _ v => ⟨(properties v).1,(properties v).2.2.2.1⟩

end F17.Probes.Mixed
