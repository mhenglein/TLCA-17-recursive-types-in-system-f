import FrontierResearch.LinkedCalls.Separate

/-! One exact record tests the fixed C032 constructor against all
fresh labels together. It gives a counterexample to descent by itself. -/
namespace F17.LinkedCalls.Mixed
open Pure.Model Diagonal Probes.Mixed ExactStep
open Tags (bot cb ap cp closedAp absD closedAbs constFin finAp eval initial extendAt tiny)
open Tags.Boundary (finId)
open Probes (spike onTag)
open Fibre (hi hiAp)
open F17.Stream hiding code

def table := val read (push arg (coded (base N))) (push step (push bot Raw.empty))
def recurValue := absD (fun x => ap (ap x arg) step)

theorem ct : Closed table :=
  closedVal read ((valid (base N)).pushD (show Closed arg from cp _))
    ((Raw.valid.pushD cb).pushD closedStep)

theorem cu : Closed recurValue :=
  closedAbs (finAp (finAp finId (constFin _)) (constFin _))
    (fun _ h => closedAp (closedAp h arg) step)

theorem compute :
    ap recurValue w = ap (ap w arg) step :=
  eval (finAp (finAp finId (constFin _)) (constFin _)) cw

theorem consult (i) :
    ap (ap (ap table (code i)) bot) (spike i) = hi := by
  have a : Closed (code i) := cp _
  have b : Closed (spike i) := cp _
  unfold table Probes.Mixed.read
  rw [val,eval (finVal _ (Tags.change _) (Tags.fixed _)) a,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cb,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) b]
  change ap (ap (spike i) (code i)) bot = hi
  rw [onTag,hiAp cb]

theorem openAt :
    ap (ap w arg) step =
      ap (ap (ap (ap step (code N)) table) recurValue) bot := by
  have a : Closed arg := cp _
  unfold w start raw C
  rw [val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cb,
    val,eval (finVal _ (Tags.change _) (Tags.fixed _)) a,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) closedStep]
  have b : tag N (push arg (coded (base N))) = code N := by
    unfold arg
    rw [envEq]
    have o : legal (extend (other N) (base N)) := by
      rintro (_|j)
      · exact (differs N).1
      · exact legalBase N j
    rw [packed o,literal ok]
  change ap (ap (ap (ap step (tag N (push arg (coded (base N))))) table) recurValue) bot = _
  rw [b]


def exceptRecord : Tags.Can where
  holds y := y ≠ record (code N) table recurValue bot
  base := (present _ _ _ _).symm

theorem equation : ap recurValue w = record (code N) table recurValue bot :=
  compute.trans (openAt.trans (run (show Closed (code N) from cp _) ct cu cb))

theorem passesAll :
    holds (main N w) Probes.Mixed.K (extendAt 0 exceptRecord initial) step := by
  intro i _ q d z hz lz u hu lu p hp _
  rw [run (show Closed (code i) from cp _) hz hu hp]
  intro e
  obtain ⟨tags,rfl,rfl,rfl⟩ := fields e
  have same : i = N := (hit i N).mp (tags.symm ▸ (show code N (key N) from Ent.refl))
  rcases d same with h|h|⟨j,v,h⟩
  · exact lu w cw h equation
  · have r : ap (ap (ap table arg) bot) hi = bot :=
      lz (other N) (differs N).1 tiny (fun t => False.elim ((differs N).2 t)) bot cb rfl hi (cp _) h
    have a : Closed arg := cp _
    unfold table Probes.Mixed.read at r
    rw [val,eval (finVal _ (Tags.change _) (Tags.fixed _)) a,
      val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cb,
      val,eval (finVal _ (Tags.fixed _) (Tags.change _)) (show Closed hi from cp _)] at r
    change ap (ap hi arg) bot = bot at r
    rw [hiAp a,hiAp cb] at r
    exact Instances.different r
  · have z : mark j N = spike j := rfl
    rw [z] at h
    have r : ap (ap (ap table (code j)) bot) (spike j) = bot :=
      lz j v.1 tiny (fun t => False.elim (v.2.2 t)) bot cb rfl (spike j) (cp _) h
    rw [consult] at r
    exact Instances.different r

theorem failsAll : ¬ holds (main N w) N initial w := by
  intro h
  have r := h (other N) (differs N).1 exceptRecord (fun e => False.elim ((differs N).2 e))
    step closedStep passesAll
  exact r (compute.symm.trans equation)

end F17.LinkedCalls.Mixed
