import FrontierResearch.LayerRecovery.Levels

/-! Action and fold equations on arbitrary closed graphs. The raw
type arguments to the action may be arbitrary graphs as well. -/
namespace F17.LayerRecovery
open Tm Pure.Model Diagonal
open Tags (ap absD eval closedAp absEq bot cb cp)
open CarrierAmplification (request invoke supported)

theorem term {a m} (t : Has 0 [] m a) (x) :
    val m (coded (base I)) (push x Stream.Raw.empty) = raw I m := by
  have h := upTm m 0 x (coded (base I)) Stream.Raw.empty
  rwa [Stream.still t,insert_zero] at h

theorem appLam (a m ξ ρ) {v} (c : Closed v) :
    ap (val (lam a m) ξ ρ) v = val m ξ (push v ρ) :=
  eval (finVal _ (Tags.fixed _) (Tags.change _)) c

theorem appGen (m ξ ρ) {v} (c : Closed v) :
    ap (val (gen m) ξ ρ) v = val m (push v ξ) ρ :=
  eval (finVal _ (Tags.change _) (Tags.fixed _)) c

def composeD (f j : D) := absD (fun x => ap f (ap j x))

theorem onRequest {u v f j p : D} (b : Ty)
    (cu : Closed u) (cv : Closed v) (cf : Closed f) (cj : Closed j) (cp' : Closed p) :
    ap (ap (ap (ap (raw I mapH) u) v) f) (request b j p) =
      request b (composeD f j) p := by
  rw [raw,mapH,appGen _ _ _ cu,appGen _ _ _ cv,appLam _ _ _ _ cf,
    appLam _ _ _ _ (CarrierAmplification.closedRequest _ _ _),val]
  apply absEq
  intro t ct
  rw [val]
  apply absEq
  intro s cs
  rw [val,val,val]
  have cξ := (((valid (base I)).pushD cu).pushD cv).pushD ct
  have cρ := (((Stream.Raw.valid.pushD cf).pushD
    (CarrierAmplification.closedRequest b j p)).pushD cs)
  let ξ := push t (push v (push u (coded (base I))))
  let ρ := push s (push (request b j p) (push f Stream.Raw.empty))
  change ap (ap (request b j p) t) (val adapt ξ ρ) = invoke b (composeD f j) p s
  rw [request,eval (Tags.constFin _) ct,eval (supported _ _ _) (closedVal _ cξ cρ),
    invoke,adapt,appGen _ _ _ (show Closed (code b) from cp _),
    appLam _ _ _ _ cj,appLam _ _ _ _ cb,appLam _ _ _ _ cp']
  rfl

def fixed (x : D) := ap (raw I rebuild) x = x

theorem encoded {m} {v : D} (c : Closed v) :
    fixed (ap (raw I (seed.code m)) v) := by
  have h := sound (seed.simultaneous m).2 (valid (base I)) (Stream.Raw.valid.pushD c)
  rw [val,val,val,term rebuildHas,term (seed.allLayers m).code] at h
  exact h

theorem rebuilt {x : D} (c : Closed x) :
    ap (raw I rebuild) (ap (raw I make) x) =
    ap (raw I make) (ap (raw I (action.map N N rebuild)) x) := by
  have h := sound (seed.rebuildNode (var 0)) (valid (base I)) (Stream.Raw.valid.pushD c)
  have t := action.mapped seed.valid seed.valid rebuildHas
  change ap (val rebuild _ _) (ap (val make _ _) x) =
    ap (val make _ _) (ap (val (action.map N N rebuild) _ _) x) at h
  rw [term rebuildHas,term makeHas,term t] at h
  exact h

theorem recovered {x : D} (c : Closed x) :
    ap (raw I read) (ap (raw I make) x) = ap (raw I (action.map N N rebuild)) x := by
  have h := sound (seed.outNode (var 0)) (valid (base I)) (Stream.Raw.valid.pushD c)
  have t := action.mapped seed.valid seed.valid rebuildHas
  change ap (val read _ _) (ap (val make _ _) x) =
    ap (val (action.map N N rebuild) _ _) x at h
  rw [term readHas,term makeHas,term t] at h
  exact h

theorem preserved {j p : D} (b : Ty) (cj : Closed j) (cp' : Closed p)
    (h : ∀ x, Closed x → fixed (ap j x)) :
    ap (raw I (action.map N N rebuild)) (request b j p) = request b j p := by
  have e : composeD (raw I rebuild) j = j := by
    apply Eq.trans _ (Tags.eta cj)
    exact absEq h
  have t : Closed (tag N (coded (base I))) := closedTag _ (valid _)
  exact (onRequest b t t (closedRaw _ rebuild) cj cp').trans (by rw [e])

end F17.LayerRecovery
