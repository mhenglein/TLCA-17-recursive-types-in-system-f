import FrontierResearch.HLevels.Control

/-! The action preserves the label of a request even when different
answer labels carry different requests. -/
namespace F17.HLevels.Control
open Tm F17.Stream Pure.Model Diagonal
open Tags (ap absD cb bot cp eval constFin closedAp initial)
open LayerRecovery (action mapH adapt appLam appGen composeD term)
open CarrierAmplification (invoke)
open Experiment (pulse pin send question ask next sendClosed sendAt)
open PositiveRequests (atCode)

theorem atMap {j z : D} {b i : Ty} (cj : Closed j) (cz : Closed z)
    (h : ∀ s, Closed s → ap (ap z (code i)) s = invoke b j bot s)
    (X Y : Ty) (f : Tm) {s} (cs : Closed s) :
    ap (ap (ap (raw I (action.map X Y f)) z) (code i)) s =
      invoke b (composeD (raw I f) j) bot s := by
  let u := tag X (coded (base I))
  let v := tag Y (coded (base I))
  have cu : Closed u := closedTag _ (valid _)
  have cv : Closed v := closedTag _ (valid _)
  have cf := closedRaw I f
  have ci : Closed (code i) := cp _
  change ap (ap (ap (ap (ap (ap (raw I mapH) u) v) (raw I f)) z) (code i)) s = _
  rw [raw,mapH,appGen _ _ _ cu,appGen _ _ _ cv,appLam _ _ _ _ cf,appLam _ _ _ _ cz,
    appGen _ _ _ ci,appLam _ _ _ _ cs,val,val,val]
  have cξ := (((valid (base I)).pushD cu).pushD cv).pushD ci
  have cρ := (((Stream.Raw.valid.pushD cf).pushD cz).pushD cs)
  let ξ := push (code i) (push v (push u (coded (base I))))
  let ρ := push s (push z (push (raw I f) Stream.Raw.empty))
  change ap (ap z (code i)) (val adapt ξ ρ) = _
  rw [h _ (closedVal _ cξ cρ),invoke,adapt,appGen _ _ _ (show Closed (code b) from cp _),
    appLam _ _ _ _ cj,appLam _ _ _ _ cb,appLam _ _ _ _ cb]
  rfl

theorem composeClosed (f j) : Closed (composeD (raw I f) j) :=
  Tags.closedAbs (Tags.finAp (constFin _) (Tags.finAp (constFin _) Tags.Boundary.finId))
    fun _ _ => closedAp (closedRaw _ _) _

theorem applyMap (f j) {x} (c : Closed x) :
    ap (composeD (raw I f) j) x = ap (raw I f) (ap j x) :=
  eval (Tags.finAp (constFin _) (Tags.finAp (constFin _) Tags.Boundary.finId)) c

def sent := composeD (raw I delta) send
def cut := ap (raw I down) question
def encoded := ap (raw I enc) question
def other := ap (raw I dec) encoded

theorem sentClosed : Closed sent := composeClosed _ _
theorem cutClosed : Closed cut := closedAp (closedRaw _ _) _

theorem deltaAt (i) : ap (ap (raw I delta) (pulse i 0)) (code i) = Fibre.hi := by
  have c := Experiment.pulseClosed i 0
  have k : Closed (code i) := cp _
  rw [raw,delta,appLam _ _ _ _ c,appGen _ _ _ k,val,val,val]
  change ap (ap (pulse i 0) (code i)) _ = _
  rw [pulse,MenuDiagonal.atTag,atCode,if_pos rfl]
  exact Fibre.hiAp (closedVal _ ((valid _).pushD k) (Stream.Raw.valid.pushD c))

theorem atPin (i) (h : i = vv ∨ i = I) :
    ap (ap sent (code (pin 0 i))) (code i) = Fibre.hi := by
  rw [sent,applyMap _ _ (show Closed (code (pin 0 i)) from cp _),sendAt _ _ h,deltaAt]

theorem atCut i {s} (c : Closed s) :
    ap (ap cut (code i)) s = invoke (next i) sent bot s :=
  atMap sendClosed Experiment.closed (fun _ => ask i) _ _ _ c

theorem projectAt : other = ap (raw I up) cut := by
  have h := Diagonal.sound (project (var 0)) (valid (base I)) (Stream.Raw.valid.pushD Experiment.closed)
  rw [val,val,val,val,val,val,term decHas,term encHas,term pair.code,term pair.decode] at h
  exact h

theorem readAt : ap (raw I (load 1)) encoded = cut := by
  have h := Diagonal.sound (recoverDown (var 0)) (valid (base I)) (Stream.Raw.valid.pushD Experiment.closed)
  rw [val,val,val,val,term (levels 1).1.decode,term encHas,term pair.decode] at h
  exact h

theorem equal : ap (raw I enc) other = encoded := by
  have h := Diagonal.sound (first (var 0)) (valid (base I)) (Stream.Raw.valid.pushD Experiment.closed)
  rw [val,val,val,val,term encHas,term decHas] at h
  exact h

def reply := composeD (raw I (store 0)) sent

theorem atOther i {s} (c : Closed s) :
    ap (ap other (code i)) s = invoke (next i) reply bot s := by
  rw [projectAt]
  exact atMap sentClosed cutClosed (fun _ => atCut i) _ _ _ c

theorem changed : ap reply bot ≠ ap send bot := by
  rw [reply,applyMap _ _ cb,send,PositiveRequests.atBot]
  let y := ap sent bot
  have cy : Closed y := closedAp sentClosed _
  have h := Diagonal.sound (compApply (a := O) LimitChoices.Iteration.typed.bound constHas.bound
    (var 0)) (valid (base I)) (Stream.Raw.valid.pushD cy)
  rw [val,val,val,val,val,term (compTyped retract.source LimitChoices.Iteration.typed constHas),
    term LimitChoices.Iteration.typed,
    term constHas] at h
  exact fun e => Mixed.notEmpty (closedAp (closedRaw _ _) _) (h.symm.trans e)

theorem distinct : other ≠ question := by
  intro e
  have k := congrArg (fun z => ap (ap z (code I)) ExactStep.step) e
  have v : Closed (code (next I)) := cp _
  have w : Closed reply := composeClosed _ _
  simp only [atOther _ ExactStep.closedStep,ask _ ExactStep.closedStep,invoke,
    ExactStep.run v w cb cb,ExactStep.run v sendClosed cb cb] at k
  exact changed (congrArg (fun f => ap f bot) (ExactStep.fields k).2.1)

end F17.HLevels.Control
