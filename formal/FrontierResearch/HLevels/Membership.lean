import FrontierResearch.HLevels.Limit

/-! At the very same directed limit, recovery survives but type
membership fails. All finite approximants pass the full policy. -/
namespace F17.HLevels.Mixed
open Pure.Model Diagonal
open Tags (ap absD bot cb eval constFin finAp closedAbs closedAp cp initial Can)
open Tags.Boundary (finId)
open LimitChoices.Iteration (M wrap typed alg call)
open CarrierAmplification (request closedRequest invoke)

theorem oneMore {x} (p : holds full M initial x) (c : Closed x) :
    holds full M initial (node x) := by
  apply normal typed I _ (closedRequest _ _ _)
  intro i _ q _ s cs u
  rw [CarrierAmplification.run _ _ _ _ cs]
  apply u I (show I.ok 0 by simp [I,Ty.ok]) Tags.tiny trivial _
    (closedAbs (constFin _) fun _ _ => c) _ bot cb (basic _ _ _) bot cb (basic _ _ _)
  intro y cy _
  rw [weaken,weaken,eval (constFin _) cy]
  exact p

theorem accepted (n) : holds full M initial (approx node n) ∧ Closed (approx node n) := by
  induction n with
  | zero => exact ⟨basic _ _ _,cb⟩
  | succ _ ih => exact ⟨oneMore ih.1 ih.2,closedAp (closedRaw _ _) _⟩

def finiteOnly : Can where
  holds y := ∃ n, y = approx node n
  base := ⟨0,rfl⟩

-- A constant first map remembers its value even in the raw request.
theorem nodeInjective {x y} (cx : Closed x) (cy : Closed y)
    (h : node x = node y) : x = y := by
  have i := injective (closedRequest _ _ _) (closedRequest _ _ _) h
  have k := congrArg (fun z => ap (ap z (code I)) ExactStep.step) i
  have v : Closed (reply x) := closedAbs (constFin _) fun _ _ => cx
  have w : Closed (reply y) := closedAbs (constFin _) fun _ _ => cy
  simp only [CarrierAmplification.run _ _ _ _ ExactStep.closedStep,invoke,
    ExactStep.run (show Closed (code I) from cp _) v cb cb,
    ExactStep.run (show Closed (code I) from cp _) w cb cb] at k
  have t := congrArg (fun z => ap z bot) (ExactStep.fields k).2.1
  rwa [reply,reply,eval (constFin _) cb,eval (constFin _) cb] at t

theorem noFix {x} (u : finiteOnly.holds x) : x ≠ node x := by
  obtain ⟨n,rfl⟩ := u
  induction n with
  | zero => exact fun h => notEmpty (closedRequest _ _ _) h.symm
  | succ n ih => exact fun h => ih (nodeInjective (accepted n).2 (accepted (n+1)).2 h)

def waitFor (j) := absD (fun _ => absD (fun _ => ap j bot))
def grab := absD (fun _ => absD waitFor)

theorem waitFin : Tags.Fin waitFor :=
  fun x a => finAp finId (constFin bot) x (cod (cod a))
theorem grabClosed : Closed grab := closedAbs (constFin _) fun _ _ =>
  closedAbs waitFin fun _ c => closedAbs (constFin _) fun _ _ =>
    closedAbs (constFin _) fun _ _ => closedAp c _

theorem take {j r p} (i : Ty) (cj : Closed j) (cr : Closed r) (cp' : Closed p) :
    ap (ap (ap (ap grab (code i)) j) r) p = ap j bot := by
  rw [grab,eval (constFin _) (show Closed (code i) from cp _),eval waitFin cj,
    waitFor,eval (constFin _) cr,eval (constFin _) cp']

def child (v) := ap (ap v (code vv)) grab
theorem childClosed {v} (c : Closed v) : Closed (child v) := closedAp (closedAp c _) _
theorem childFin : Tags.Fin child := finAp (finAp finId (constFin _)) (constFin _)

theorem childAsk {x} (c : Closed x) : child (ask x) = x := by
  have j : Closed (reply x) := closedAbs (constFin _) fun _ _ => c
  rw [child,ask,CarrierAmplification.run _ _ _ _ grabClosed,invoke,take _ j cb cb,
    reply,eval (constFin _) cb]

def applyFn (f v : D) := node (ap f (child v))
def run := absD (fun _ => absD (fun f => absD (applyFn f)))

theorem applyFin f : Tags.Fin (applyFn f) := by
  intro x a h
  obtain ⟨us,c,d⟩ := finite _ _ h
  obtain ⟨ws,e,g⟩ := Pure.Model.many (p := fun v => ap f (child v))
    (finAp (constFin f) childFin x) us c
  exact ⟨ws,e,fun y k => d _ (g y k)⟩

theorem runFin : Tags.Fin (fun f => absD (applyFn f)) := by
  intro x a h
  obtain ⟨us,c,d⟩ := finite _ _ h
  obtain ⟨ws,e,g⟩ := Pure.Model.many (p := fun f => ap f (child (hull (dom a))))
    (finAp finId (constFin _) x) us c
  exact ⟨ws,e,fun y k => d _ (g y k)⟩

theorem runClosed : Closed run :=
  closedAbs (constFin _) fun _ _ => closedAbs runFin fun f _ =>
    closedAbs (applyFin f) fun _ _ => closedAp (closedRaw _ _) _

theorem compute (i) {f v} (cf : Closed f) (cv : Closed v) :
    ap (ap (ap run (code i)) f) v = node (ap f (child v)) := by
  rw [run,eval (constFin _) (show Closed (code i) from cp _),eval runFin cf,eval (applyFin f) cv]
  rfl

theorem approved : holds full alg (Tags.extendAt 0 finiteOnly initial) run := by
  intro i _ q _ f cf p v cv h
  rw [compute i cf cv]
  have k : q.holds (child v) := by
    apply h vv validVV q trivial grab grabClosed
    intro j _ u _ a ca ha r cr _ s cs _
    rw [take _ ca cr cs]
    exact ha _ cb u.base
  obtain ⟨n,l⟩ := p _ (childClosed cv) k
  exact ⟨n+1,congrArg node l⟩

theorem rejected : ¬ holds full M initial loop := by
  intro h
  have u : finiteOnly.holds (ap (ap loop (code vv)) run) :=
    h vv validVV finiteOnly trivial run runClosed approved
  apply noFix u
  have e := LimitChoices.Iteration.equationAt (x := ask loop) (closedRequest _ _ _)
    validVV runClosed
  change ap (ap (node loop) (code vv)) run = _ at e
  have c := (validTree loopTree).1
  rw [show node loop = loop from equation finite,
    compute _ (LimitChoices.Iteration.callClosed _ _) (show Closed (ask loop) from closedRequest _ _ _),
    childAsk c,LimitChoices.Iteration.call,eval (LimitChoices.Iteration.callFin _ _) c] at e
  exact e

end F17.HLevels.Mixed
