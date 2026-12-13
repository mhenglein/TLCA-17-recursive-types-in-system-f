import FrontierResearch.Joins.Lookup

namespace F17.Joins.Relay
open Pure.Model Diagonal
open Tags (bot cb ap cp closedAp absD closedAbs constFin finAp eval initial)
open Tags.Boundary (finId)
open F17.Stream hiding code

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

theorem detects (l) : code N (key N) ∧ (observe l).test (table l) := by
  refine ⟨Ent.refl,?_⟩
  intro i _
  have a : Closed (code i) := cp _
  let x := Joins.probe body l i
  have b : Closed x := Joins.probeClosed _ _ _
  let ξ := push (code i) (push arg (coded (base N)))
  let ρ := push x (push family (push (handler l) (push bot Raw.empty)))
  have g : Closed (val relay ξ ρ) :=
    closedVal _ (((valid _).pushD (show Closed arg from cp _)).pushD a)
      ((((Raw.valid.pushD cb).pushD (ch l)).pushD cf).pushD b)
  unfold table read
  rw [val,eval (finVal _ (Tags.change _) (Tags.fixed _)) a,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cf,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) b]
  change ap (ap (Joins.probe body l i) (code i)) (val relay ξ ρ) .ground
  rw [Joins.probe,eval (first _ _ _) a,eval (second _ _ _ _) g]
  refine ⟨Ent.refl,?_⟩
  intro j _
  rw [forwarded (ρ := ρ) rfl]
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

theorem fails (l) : ¬ holds (policy l) N initial w := by
  intro p
  have a : answer.holds (ap (ap w arg) (handler l)) :=
    p (other N) (differs N).1 answer (otherAt _ _ _ _ _ _) _ (ch l) (passes l)
  apply noFix a
  exact (openAt l).trans (((observe l).invoke N w (show Closed (code N) from cp _)
    (ct l) (cu l) cb).trans
      (((observe l).success (detects l) w (u l)).trans (congrArg grow (compute l))))

theorem control (m : Nat) :
    let l := Probes.supply 0 m
    l.length = m+1 ∧ l.Nodup ∧ holds full N initial w ∧
    (∀ i ∈ tags, holds (small (policy l) i l) N initial w) ∧ ¬ holds (policy l) N initial w := by
  refine ⟨Probes.size _ _,Probes.distinct _ _,normal typed N bot cb (basic _ _ _),?_,fails _⟩
  exact fun _ v => one v rfl (fun _ h => (Probes.fresh h).1) typed w

end F17.Joins.Relay
