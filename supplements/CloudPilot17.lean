import FrontierResearch.OpenPayload.Controls

namespace F17.CloudPilot17
open Tm Pure.Model Tags Tags.Boundary
open FiniteSpecialisation.Joint (N P Q make decode)
open OpenPayload (atom J)
open SelectedCalls (zero validZero)
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

-- h lives in j alone. Insert p at index 0 on both sides.
def U := Ty.arr N atom
def left (c h : Tm) := app (h.liftAt 0) c
def right (h : Tm) :=
  let r := h.liftAt 0
  app (app (var 1) (var 0)) (app r (app (inst (var 0) U) r))
def law (c h : Tm) := Conv (left c h) (right h)

theorem endpoints {c h} (hc : Has 1 [P N,J] c N) (hh : Has 1 [J] h U) :
    Has 1 [P N,J] (left c h) atom ∧ Has 1 [P N,J] (right h) atom := by
  have r := SelectedAnswers.shift hh 0 [P N,J] (fun _ _ e => e)
  have p : Has 1 [P N,J] (inst (var 0) U) (.arr U N) :=
    FiniteSpecialisation.Check.sound rfl
  exact ⟨.app r hc,.app (a := atom) (.app (a := P N) (.var rfl) (.var rfl)) (.app r (.app p r))⟩

def ask := absD (fun x => ap x (codes.get 1))
def env (x : D) := push x (push ask zero)
theorem valid {x} (hx : Closed x) : Valid (env x) :=
  (validZero.pushD (closedAbs (finAp finId (constFin _))
    (fun _ h => closedAp h _))).pushD hx

-- c is the constructor body (free p). No typing needed for soundness.
theorem exclude {c h : Tm}
    (blind : val c zero (env probe) = val c zero (env bot)) : ¬ law c h := by
  let r := h.liftAt 0
  let child := app r (app (inst (var 0) U) r)
  intro e
  have eq (x) (hx : Closed x) :
      ap (val h zero (push ask zero)) (val c zero (env x)) =
      ap (ap x (codes.get 1)) (val child zero (env x)) := by
    have t := sound e validZero (valid hx)
    change ap (val (h.liftAt 0) zero (push x (push ask zero))) _ =
      ap (ap ask x) (val child zero (env x)) at t
    rw [← insert_zero x,upTm,ask,eval (finAp finId (constFin _)) hx] at t
    exact t
  have b := eq bot cb
  rw [apBot,apBot] at b
  have s := eq probe (cp _)
  rw [blind,b] at s
  have fit : Fits (codes.get 1) [token 0] := by
    intro a ha
    simp only [List.mem_singleton] at ha
    subst a
    exact Ent.refl
  change bot = ap (ap (point (.arr [token 0] (.arr [] .ground)))
    (codes.get 1)) (val child zero (env probe)) at s
  rw [supply _ _ (codes.valid 1) fit,
      supply _ _ (closedVal child validZero (valid (x := probe) (cp _))) (by simp [Fits])] at s
  have pos : point .ground .ground := Ent.refl
  rw [← s] at pos
  exact pos

-- Send z by its Church encoding at ∀W.(Z→W)→W.
def boxTy := Ty.all (.arr (.arr (.var 1) atom) atom)
def boxArg := gen (lam (.arr (.var 1) atom) (app (var 0) (var 1)))
def wrap (t : Ty) (u : Tm) := gen (lam atom (app (inst (var 1) t) u))
def body (d : Tm) (t : Ty) (u : Tm) := app (d.liftAt 0) (wrap t u)

theorem compound (d h u : Tm) (t : Ty) (tag0 : ∀ ξ, tag t ξ = bot) :
    ¬ law (body d t u) h := by
  apply exclude
  unfold body
  rw [val,val,env,env,← insert_zero probe,upTm,← insert_zero bot,upTm]
  congr 1
  unfold wrap
  rw [val,val]
  apply absEq
  intro z _
  rw [val,val]
  apply absEq
  intro y _
  have m : ap probe bot = bot :=
    miss [token 0] (.arr [] .ground) cb (fun f => f (token 0) (by simp))
  rw [insert_zero,insert_zero bot]
  simp only [val,tag0,push,m,apBot]

def boxed := lam (P N) (body make boxTy boxArg)
def input := app boxed (var 0)
theorem boxed_exclusion :
    Has 0 [] boxed (.arr (P N) N) ∧
    ∀ h, Has 1 [J] h U → Has 1 [P N,J] (left input h) atom ∧
      Has 1 [P N,J] (right h) atom ∧ ¬ law input h := by
  refine ⟨FiniteSpecialisation.Check.sound rfl,fun h hh => ?_⟩
  have t := endpoints (c := input) (FiniteSpecialisation.Check.sound rfl) hh
  refine ⟨t.1,t.2,fun e => compound make h boxArg boxTy (fun _ => rfl) ?_⟩
  exact (Conv.app Conv.refl (Conv.beta (P N) (body make boxTy boxArg) (var 0))).symm.trans e

-- Probes.second uses this form at a potentially fresh type.
def constH (t : Ty) (v : Tm) := lam (Q t) (v.liftAt 0)
theorem flat_miss (t : Ty) (v : Tm) : ¬ Conv (constH t v) (var 0) := by
  intro e
  have s := sound e validZero (validZero.pushD Joins.ci)
  have f (x) (cx : Closed x) : val v zero (push Joins.identity zero) = x := by
    have g := congrArg (fun y => ap y x) s
    change ap (val (constH t v) zero (push Joins.identity zero)) x =
      ap Joins.identity x at g
    rw [constH,val,eval (finVal _ (fixed _) (change _)) cx,
      ← insert_zero x,upTm,Joins.identity,eval finId cx] at g
    exact g
  exact SelectedCalls.distinct I ((f probe (cp _)).symm.trans (f bot cb))

open FiniteSpecialisation.Joint.Probes (shell second split2)

-- Recovery rules out the premise of exclude at the two-view constructor.
theorem visible_second :
    val (app second (var 0)) zero (env probe) ≠
      val (app second (var 0)) zero (env bot) := by
  intro e
  have read (x) (hx : Closed x) :
      ap (val decode zero (push ask zero)) (val (app second (var 0)) zero (env x)) = x := by
    have s := sound split2 validZero (valid hx)
    change ap (val (decode.liftAt 0) zero (push x (push ask zero)))
      (val (app second (var 0)) zero (env x)) = x at s
    rw [← insert_zero x,upTm] at s
    exact s
  exact SelectedCalls.distinct I ((read probe (cp _)).symm.trans
    ((congrArg (ap (val decode zero (push ask zero))) e).trans (read bot cb)))

theorem flat_beta (w p v : Tm) (t : Ty) :
    Conv (app (inst (app (shell w) p) t) (constH t v)) v := by
  unfold shell constH
  apply Conv.trans (Conv.app (Conv.inst t (Conv.beta _ _ _)) .refl)
  apply Conv.trans (Conv.app (Conv.betaTy _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  apply Conv.trans (Conv.beta _ _ _)
  rw [Scott.cancelLift]
  exact .refl

end F17.CloudPilot17
