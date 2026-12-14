import FrontierResearch.ReplyFinite.Examples

/-! A package can also be passed to a local type binder through
the earlier answer. At S = A = trees, the pointwise reply of #77
can copy the entire new test including all its branches. -/
namespace F17.ReplyFinite
open Pure.Model
open Tags (ap bot cb cp codes closedAp absD eval constFin finAp closedVal closedAbs)
open Tags.Boundary (finId)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Layered (add name seed large low ΓD Good)
open Layered.Request
open Height (field node see)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Pointwise
open ReplyRange (atZero lift op const cc kc ca cv co aGood vGood opGood
  arg shift tabAt getAt moveAt reply last inside applied fwd back tags assignment funTree tree)
open Tags (val absEq finVal change)
open Stream.Raw (empty)

def inspect (p t : D) := ap (ap (ap (ap p t) atZero) lift) op
def family (p) := absD (fun t => const (inspect p t))
def observe (p) := node (family p)
def outer := absD observe

theorem fin {p t} (u : Tags.Fin p) (v : Tags.Fin t) :
    Tags.Fin (fun x => inspect (p x) (t x)) :=
  finAp (finAp (finAp (finAp u v) (constFin _)) (constFin _)) (constFin _)

theorem obsFin : Tags.Fin observe :=
  Halving.packFin (constFin Fibre.hi)
    (fun x z => fin finId (constFin (hull (dom z))) x (cod (cod z)))

theorem famFin (p) : Tags.Fin (fun t => const (inspect p t)) :=
  ReplyRange.finConst (fin (constFin _) finId)
theorem co' : Closed outer :=
  closedAbs obsFin fun p cp' =>
    Halving.packClosed (cp _) (closedAbs (famFin p) fun _ _ =>
      cc (closedAp (closedAp (closedAp (closedAp cp' _) _) _) _))

theorem passes : low (H a) (add tree seed) outer := by
  intro p cp' h
  rw [outer,eval obsFin cp']
  apply Height.build
  intro i _ y cy
  rw [family,see,eval (famFin _) (codes.valid i),kc cy]
  exact h i trivial funTree _ ca aGood _ cv vGood _ co opGood

def env := push op (push lift (push atZero (push bot (push bot (push bot (push bot
  (push bot (push bot (push outer (push bot empty))))))))))

theorem good : Good assignment ΓD tags env := by
  have va := ((Layered.start.tm (P N) cb (Tags.basic _ _ _ _)).ty 0 a).tm (H a) co' passes
  have vb := (((va.ty 0 a).tm (.arr a (.var 1)) cb (Tags.basic _ _ _ _)).tm
    (.arr (.var 1) a) cb (Tags.basic _ _ _ _)).tm (FiniteSpecialisation.Joint.L a) cb (Tags.basic _ _ _ _)
  have vn := (vb.tm (FiniteSpecialisation.Joint.K a) cb (Tags.basic _ _ _ _)).tm N cb (Tags.basic _ _ _ _)
  have vz := (vn.ty 0 a).tm a cb (Tags.basic _ _ _ _)
  exact (((vz.ty 1 (large a)).tm (.arr a (.var 3)) ca aGood).tm (.arr (.var 3) a) cv vGood).tm
    (FiniteSpecialisation.Joint.L a) co opGood

def inner q x := push op (push lift (push atZero (push x (push q env))))

theorem bottom (q x t) : val last (push t tags) (inner q x) = bot := by
  rw [last,val]
  change _ = const bot
  apply absEq; intro u _
  rw [val]
  change _ = const bot
  apply absEq; intro v _
  rw [shift,shift]
  simp only [val,inner,env,push,Tags.apBot]
  rw [ReplyRange.lc cb]
  rfl

theorem insideAt {q x t} (cq : Closed q) (cx : Closed x) (ct : Closed t) :
    val inside (push t tags) (inner q x) = branch q x t := by
  have g := good.g.pushD ct
  have v : Valid (inner q x) := ((((good.r.pushD cq).pushD cx).pushD ca).pushD cv).pushD co
  rw [inside,getAt g v _ _ _ _ _ _ rfl rfl rfl,applied,call,val,val,val,val,
    fwd,moveAt g v _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl,
    back,moveAt g v _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl,bottom]
  rfl

theorem equal : val reply tags env = handler := by
  rw [reply,val,handler]
  apply absEq
  intro q cq
  have v := good.r.pushD cq
  rw [tabAt good.g v _ _ _ _ _ _ rfl rfl rfl]
  have cr : Closed (result q) := by
    rw [show result q = ap handler q from (eval ff cq).symm]
    exact closedAp closed _
  apply ReplyRange.pointwise (closedVal _ good.g v) cr
  intro x cx
  rw [arg _ _ _ _ cx,val,val,result,eval (rf (constFin _) finId) cx]
  change ap outer (val (pack (.var 3) inside) tags (push x (push q env))) = _
  rw [outer,eval obsFin (closedVal _ good.g (v.pushD cx)),observe,root]
  apply congrArg node
  apply absEq
  intro t ct
  apply congrArg const
  rw [inspect,pack,val,eval (finVal _ (change _) (Tags.fixed _)) ct,
    arg _ _ _ _ ca,arg _ _ _ _ cv,arg _ _ _ _ co]
  exact insideAt cq cx ct

theorem infinite : ¬ FiniteUse (val reply tags env) := by
  rw [equal]
  exact unbounded

end Pointwise
end F17.ReplyFinite
