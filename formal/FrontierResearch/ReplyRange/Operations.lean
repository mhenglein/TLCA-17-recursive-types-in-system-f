import FrontierResearch.Layered.Exclusion

/-! A single choice of l can both evaluate and assemble functions. -/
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

def atZero := absD fun y => ap y bot
def const (x : D) := absD fun _ => x
def lift := absD const
def iter (x : D) := const (const (const x))
def build (r s x : D) := ap (ap s (iter (const x))) (ap (ap (ap r bot) bot) bot)
def second (r : D) := absD fun s => absD (build r s)
def op := absD second
def inspect (q : D) := ap (ap (ap (ap q bot) atZero) lift) op
def handler := absD inspect

theorem finConst {f} (p : Tags.Fin f) : Tags.Fin (fun x => const (f x)) :=
  fun x z => p x (cod z)
theorem cc {x} (c : Closed x) : Closed (const x) :=
  closedAbs (constFin _) fun _ _ => c
theorem ci {x} (c : Closed x) : Closed (iter x) := cc (cc (cc c))
theorem ca : Closed atZero := closedAbs (finAp finId (constFin _))
  fun _ c => closedAp c _
theorem cv : Closed lift := closedAbs (finConst finId) fun _ c => cc c
theorem finite {r s x} (pr : Tags.Fin r) (ps : Tags.Fin s) (px : Tags.Fin x) :
    Tags.Fin (fun z => build (r z) (s z) (x z)) :=
  finAp (finAp ps (finConst (finConst (finConst (finConst px)))))
    (finAp (finAp (finAp pr (constFin _)) (constFin _)) (constFin _))
theorem f1 : Tags.Fin second := fun x z =>
  finite finId (constFin (hull (dom z))) (constFin (hull (dom (cod z)))) x (cod (cod z))
theorem f2 r : Tags.Fin (fun s => absD (build r s)) :=
  fun x z => finite (constFin _) finId (constFin (hull (dom z))) x (cod z)
theorem co : Closed op :=
  closedAbs f1 fun r _ => closedAbs (f2 r) fun _ s =>
    closedAbs (finite (constFin _) (constFin _) finId) fun _ _ =>
      closedAp (closedAp s _) _
theorem fi : Tags.Fin inspect :=
  finAp (finAp (finAp (finAp finId (constFin _)) (constFin _)) (constFin _)) (constFin _)
theorem ch : Closed handler := closedAbs fi fun _ h =>
  closedAp (closedAp (closedAp (closedAp h _) _) _) _

theorem az {y} (c : Closed y) : ap atZero y = ap y bot :=
  eval (finAp finId (constFin _)) c
theorem lc {x} (c : Closed x) : ap lift x = const x := eval (finConst finId) c
theorem kc {x y} (c : Closed y) : ap (const x) y = x := eval (constFin _) c
theorem compute {r s x} (cr : Closed r) (cs : Closed s) (cx : Closed x) :
    ap (ap (ap op r) s) x = build r s x := by
  rw [op,eval f1 cr,second,eval (f2 r) cs,eval (finite (constFin _) (constFin _) finId) cx]

abbrev tree := Diagonal.answer
def funTree := name (large a)
abbrev slot := add funTree (add tree seed)

theorem aGood : low (.arr a (.var 1)) slot atZero := by
  intro y cy py; rw [az cy]; exact py bot cb tree.base
theorem vGood : low (.arr (.var 1) a) slot lift := by
  intro x cx px u cu _
  rw [lc cx,kc cu]
  exact px

theorem kGood {y} (h : funTree.holds y) : low (FiniteSpecialisation.Joint.K a) slot (iter y) := by
  intro i _ q u cu _ p cp' _
  rw [iter,kc (codes.valid i),kc cu,kc cp']
  exact h

theorem opGood : low (FiniteSpecialisation.Joint.L a) slot op := by
  intro r cr pr s cs ps x cx px
  rw [compute cr cs cx,build]
  have c : funTree.holds (const x) := by
    intro t ct _
    rw [kc ct]; exact px
  have h : funTree.holds (ap s (iter (const x))) := ps _ (ci (cc cx)) (kGood c)
  exact h _ (closedAp (closedAp (closedAp cr _) _) _) (pr 0 trivial tree bot cb tree.base bot cb tree.base)

theorem handlerGood : low (H a) (add tree seed) handler := by
  intro q cq pq
  rw [handler,eval fi cq]
  exact pq 0 trivial funTree _ ca aGood _ cv vGood _ co opGood

end F17.ReplyRange
