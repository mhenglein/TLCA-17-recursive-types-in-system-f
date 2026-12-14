import FrontierResearch.PairedProbes.Guard
import FrontierResearch.FixedPrefix.Separation

namespace F17.Layered.Paired
open Pure.Model
open Tags (ap absD bot cb cp codes closedAp closedAbs constFin eval finAp initial Can extendAt)
open Tags.Boundary (finId)
open Diagonal (code key coded base valid)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Choice
open ReplyRange (const cc kc)

def act (first : Bool) (f g l : D) :=
  let y := ap f (ap (ap l bot) bot)
  if first then y else ap f (ap g y)

def pick (first : Bool) := const (absD fun f => absD fun g => absD (act first f g))
def child (first : Bool) := const (absD fun h => ap h (pick first))

theorem finite (b) {f g l} (hf : Tags.Fin f) (hg : Tags.Fin g) (hl : Tags.Fin l) :
    Tags.Fin (fun x => act b (f x) (g x) (l x)) := by
  have u := finAp hf (finAp (finAp hl (constFin bot)) (constFin bot))
  cases b
  · exact finAp hf (finAp hg u)
  · exact u

theorem ff (b) : Tags.Fin (fun f => absD fun g => absD (act b f g)) :=
  fun x z => finite b finId (constFin _) (constFin _) x (cod (cod z))
theorem gf (b f) : Tags.Fin (fun g => absD (act b f g)) :=
  fun x z => finite b (constFin _) finId (constFin _) x (cod z)
theorem lf (b f g) : Tags.Fin (act b f g) :=
  finite b (constFin _) (constFin _) finId

theorem pc (b) : Closed (pick b) := by
  apply cc
  refine closedAbs (ff b) (fun _ cf => closedAbs (gf b _) (fun _ _ =>
    closedAbs (lf b _ _) (fun _ _ => ?_)))
  cases b <;> exact closedAp cf _

theorem cf (b) : Tags.Fin (fun h => ap h (pick b)) := finAp finId (constFin _)
theorem childClosed (b) : Closed (child b) := cc (closedAbs (cf b) fun _ c => closedAp c _)

theorem read (b i) {f g l} (u : Closed f) (v : Closed g) (w : Closed l) :
    ap (ap (ap (ap (pick b) (codes.get i)) f) g) l = act b f g l := by
  rw [pick,kc (codes.valid _),eval (ff _) u,eval (gf _ _) v,eval (lf _ _ _) w]

theorem passes (b π) : low N π (child b) := by
  intro i _ A h ch ph
  rw [child,kc (codes.valid _),eval (cf _) ch]
  apply ph _ (pc _)
  intro j _ B f u pf g v pg l w pl
  rw [read _ _ u v w]
  have y := pf _ (closedAp (closedAp w _) _)
    (pl _ cb (Tags.basic _ _ _ _) _ cb (Tags.basic _ _ _ _))
  cases b
  · exact pf _ (closedAp v _) (pg _ (closedAp u _) y)
  · exact y

open Tm
open Tags (closedVal)
open FixedPrefix.Separation (use)
open Request (ctor)
def second := Tm.lam (H a) (use.liftAt 0)
def first := Tm.lam (P (H a)) (Tm.lam (.arr (FiniteSpecialisation.Joint.K (H a)) (H a))
  ((ReplyRange.reply.liftAt 0).liftAt 0))
def handler := Tm.lam (Q (H a)) (FiniteSpecialisation.Joint.call (var 0) (H a) (Tm.lam (H a) (var 0))
  (second.liftAt 0) (first.liftAt 0))
def reply := app (inst (var 4) (H a)) handler
def recover := app FiniteSpecialisation.Joint.decode (app (ctor reply) (var 0))
def iterate := app foldI (app (ctor reply) (var 0))

theorem typed : Has 4 ΓD reply (H a) := FiniteSpecialisation.Check.sound rfl
theorem controls :
    Has 0 [] (ctor reply) (.arr (P N) N) ∧
    Has 0 [P N] recover (P N) ∧ Has 1 [P N,FiniteSpecialisation.Joint.K a] iterate a ∧
    Conv recover (var 0) ∧ Conv iterate rhs := by
  refine ⟨FiniteSpecialisation.Check.sound rfl,FiniteSpecialisation.Check.sound rfl,
    FiniteSpecialisation.Check.sound rfl,?_,?_⟩
  · apply Conv.trans _ ((expandN (var 0)).property)
    exact (FiniteSpecialisation.Check.norm 40 recover).property
  apply Conv.trans (FiniteSpecialisation.Check.norm 40 iterate).property
  exact (FiniteSpecialisation.Check.norm 40 rhs).property.symm

theorem excluded {r} (hr : Has 0 [] r (RType N)) :
    ¬ Algebra.Law N (ctor reply) r := Guard.excludes typed .refl typed rfl hr

theorem evaluate {ζ s} (g : Valid ζ) (v : Valid s) (b) (e : s 4 = child b) :
    Tags.val reply ζ s = if b then Tags.val ReplyRange.reply ζ s else Tags.val use ζ s := by
  rw [reply,Tags.val,Tags.val,Tags.val,e,child,kc (show Closed (Tags.tag (H a) ζ) from cb),eval (cf _) (closedVal _ g v),
    handler,ReplyRange.arg _ _ _ _ (pc _),FiniteSpecialisation.Joint.call,Tags.val,Tags.val,Tags.val,Tags.val,Tags.val]
  change ap (ap (ap (ap (pick b) (codes.get 0)) _) _) _ = _
  rw [← insert_zero,Tags.upTm,Tags.upTm]
  have c : Closed (Tags.val (Tm.lam (H a) (var 0)) ζ (insert 0 (pick b) s)) :=
    closedVal _ g (by rw [insert_zero]; exact v.pushD (pc _))
  rw [read _ _ c (closedVal _ g v) (closedVal _ g v),act,first,
    ReplyRange.arg _ _ _ _ cb,ReplyRange.arg _ _ _ _ cb,
    ← insert_zero,Tags.upTm,← insert_zero,Tags.upTm]
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte]
    rw [ReplyRange.arg _ _ _ _ (closedVal _ g v),Tags.val]
    change ap _ (ap (Tags.val second ζ s) (Tags.val ReplyRange.reply ζ s)) = _
    rw [second,ReplyRange.arg _ _ _ _ (closedVal _ g v),← insert_zero,Tags.upTm,
      ReplyRange.arg _ _ _ _ (closedVal _ g v),Tags.val]
    rfl
  · rw [ReplyRange.arg _ _ _ _ (closedVal _ g v),Tags.val]
    rfl

end Choice
end F17.Layered.Paired
