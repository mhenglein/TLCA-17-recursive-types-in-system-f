import FrontierResearch.ReplyGrowth.Limit

/-! All the lower type tags occur as children of a single node.
The package is supplied with two identities and bottom at each. -/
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

def branch (q x t : D) :=
  ap (ap (ap (ap (ap q t) Joins.identity) Joins.identity) bot) x
def children (q x) := absD (fun t => ReplyRange.const (branch q x t))
def root (q x) := node (children q x)
def result (q) := absD (root q)
def handler := absD result

theorem bf {u v w} (f : Tags.Fin u) (g : Tags.Fin v) (h : Tags.Fin w) :
    Tags.Fin (fun z => branch (u z) (v z) (w z)) :=
  finAp (finAp (finAp (finAp (finAp f h) (constFin _)) (constFin _)) (constFin _)) g

theorem rf {u v} (f : Tags.Fin u) (g : Tags.Fin v) :
    Tags.Fin (fun z => root (u z) (v z)) :=
  Halving.packFin (constFin Fibre.hi)
    (fun x t => bf f g (constFin (hull (dom t))) x (cod (cod t)))

theorem ff : Tags.Fin result :=
  fun x z => rf finId (constFin (hull (dom z))) x (cod z)

theorem cf (q x) : Tags.Fin (fun t => ReplyRange.const (branch q x t)) :=
  ReplyRange.finConst (bf (constFin _) (constFin _) finId)

theorem closed : Closed handler :=
  closedAbs ff fun q cq => closedAbs (rf (constFin q) finId) fun x _ =>
    Halving.packClosed (cp _) (closedAbs (cf q x) fun _ _ =>
      ReplyRange.cc (closedAp (closedAp (closedAp (closedAp (closedAp cq _) _) _) _) _))

theorem applyAt {q x} (cq : Closed q) (cx : Closed x) :
    ap (ap handler q) x = root q x := by
  rw [handler,eval ff cq,result,eval (rf (constFin _) finId) cx]

theorem child (q x i) {y} (cy : Closed y) :
    see codes (field (root q x)) i y = branch q x (codes.get i) := by
  rw [root,Height.project,see,children,eval (cf q x) (codes.valid i),ReplyRange.kc cy]

theorem nonempty : handler ≠ bot := by
  intro e
  have p := applyAt cb cb
  rw [e,Tags.apBot,Tags.apBot] at p
  have h : Height.marked (root bot bot) := Height.mark _
  rw [← p] at h
  simp [Height.marked,Square.obs,Tags.apBot,bot] at h

theorem allowed (d) : low (H a) (add (name (large d)) seed) handler := by
  intro q cq pq x cx px
  rw [applyAt cq cx]
  apply Height.build
  intro i _ y cy
  rw [children,see,eval (cf _ _) (codes.valid i),ReplyRange.kc cy]
  have id : ∀ z, Closed z → (name (large d)).holds z →
      (name (large d)).holds (ap Joins.identity z) := by
    intro z cz pz
    rw [Joins.identity,eval finId cz]
    exact pz
  exact pq i trivial (name (large d)) _ Joins.ci id _ Joins.ci id bot cb
    (Tags.basic _ _ _ _) x cx px

def sample : Layered.Sample := ⟨handler,nonempty,closed,allowed⟩
end F17.ReplyFinite
