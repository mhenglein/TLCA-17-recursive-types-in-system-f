import FrontierResearch.ReplyRange.Calculation

/-! The probe's own failed test is realized in the lower reply environment. -/
namespace F17.ReplyRange
open Pure.Model
open Tags (ap absD bot cb cp codes closedAp closedAbs constFin finAp eval absEq eta
  closedVal finVal fixed change extendAt)
open Tags.Boundary (finId)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Layered (low name add seed large)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Tags (val)
open Stream.Raw (empty)
open Layered (Good ΓD diagnostic stamp probe run)

def tags := push (codes.get 1) (push (codes.get 0) (push (codes.get 0) (push (codes.get 0) empty)))
def env := push op (push lift (push atZero (push bot (push bot (push bot (push bot
  (push bot (push bot (push handler (push bot empty))))))))))
def assignment := add funTree (add tree (add tree (add tree seed)))

theorem good : Good assignment ΓD tags env := by
  have va := ((Layered.start.tm (P N) cb (Tags.basic _ _ _ _)).ty 0 a).tm (H a) ch handlerGood
  have vb := (((va.ty 0 a).tm (.arr a (.var 1)) cb (Tags.basic _ _ _ _)).tm
    (.arr (.var 1) a) cb (Tags.basic _ _ _ _)).tm (FiniteSpecialisation.Joint.L a) cb (Tags.basic _ _ _ _)
  have vn := (vb.tm (FiniteSpecialisation.Joint.K a) cb (Tags.basic _ _ _ _)).tm N cb (Tags.basic _ _ _ _)
  have vz := (vn.ty 0 a).tm a cb (Tags.basic _ _ _ _)
  exact (((vz.ty 1 (large a)).tm (.arr a (.var 3)) ca aGood).tm (.arr (.var 3) a) cv vGood).tm
    (FiniteSpecialisation.Joint.L a) co opGood

def inner q x := push op (push lift (push atZero (push x (push q env))))
theorem vi {q x} (cq : Closed q) (cx : Closed x) : Valid (inner q x) :=
  ((((good.r.pushD cq).pushD cx).pushD ca).pushD cv).pushD co
theorem vg : Valid (push bot tags) := good.g.pushD cb

theorem lastBot (q x) : val last (push bot tags) (inner q x) = bot := by
  rw [last,val]
  change _ = const bot
  apply absEq; intro u _
  rw [val]
  change _ = const bot
  apply absEq; intro v _
  rw [shift,shift]
  simp only [val,inner,env,push,Tags.apBot]
  rw [lc cb]
  rfl

theorem atArg {q x} (cq : Closed q) (cx : Closed x) :
    val inside (push bot tags) (inner q x) = ap (Layered.out q) x := by
  have v := vi cq cx
  rw [inside,getAt vg v _ _ _ _ _ _ rfl rfl rfl,applied,call,val,val,val,val,
    fwd,moveAt vg v _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl,
    back,moveAt vg v _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl,lastBot]
  rfl

theorem equal : val reply tags env = Layered.read := by
  rw [reply,val,Layered.read]
  apply absEq
  intro q cq
  have v := good.r.pushD cq
  rw [tabAt good.g v _ _ _ _ _ _ rfl rfl rfl]
  apply pointwise (closedVal _ good.g v) (closedAp (closedAp (closedAp (closedAp cq _) _) _) _)
  intro x cx
  rw [arg _ _ _ _ cx,val,val]
  change ap handler (val (pack (.var 3) inside) tags (push x (push q env))) = _
  rw [handler,eval fi (closedVal _ good.g (v.pushD cx)),inspect,pack,val,
    eval (finVal _ (change _) (fixed _)) cb,arg _ _ _ _ ca,arg _ _ _ _ cv,arg _ _ _ _ co]
  exact atArg cq cx

theorem permitted : Layered.W (stamp a) 1 (large a) diagnostic :=
  ⟨fun _ => ⟨a,rfl,rfl,fun _ e => e⟩,by intro e; contradiction⟩

theorem fails {y} (cy : Closed y) :
    ¬ diagnostic.holds (run (run (probe a) (codes.get 1) (Diagonal.code (stamp a)))
      (val reply tags env) y) := by
  rw [Layered.picks,if_pos ⟨rfl,rfl⟩,equal,Layered.give Layered.readClosed cy]
  exact fun e => e rfl

end F17.ReplyRange
