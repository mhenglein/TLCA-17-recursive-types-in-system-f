import FrontierResearch.BottomChild.Local

namespace F17.Layered.BottomChild.Local
open Pure.Model
open Tags (ap absD bot cb cp codes closedAp closedAbs constFin eval finAp initial Can extendAt
  closedVal)
open Tags.Boundary (finId)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open ReplyRange (const cc kc finConst arg)
open Request (ctor)
open Tm

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Fibre (hi)
open Paired (Silent)
open Stream.Raw (empty)

/-- The two observations of a package. Both evaluate its second map
at bottom. Only the outer observation supplies an off-tag argument. -/
def probe (f : D → D) := const (const (absD fun g => const (f (ap g bot))))
theorem pc {f} (a : Tags.Fin (fun g => f (ap g bot)))
    (b : ∀ x, Closed x → Closed (f x)) : Closed (probe f) :=
  cc (cc (closedAbs (finConst a) fun _ h => cc (b _ (closedAp h _))))

theorem pick {f} (a : Tags.Fin (fun g => f (ap g bot))) {t x g l}
    (ct : Closed t) (cx : Closed x) (cg : Closed g) (cl : Closed l) :
    ap (ap (ap (ap (probe f) t) x) g) l = f (ap g bot) := by
  rw [probe,kc ct,kc cx,eval (finConst a) cg,kc cl]

def inspect (x : D) := ap (ap x hi) bot
def outer := probe inspect
def inner := probe id

theorem ifin : Tags.Fin (fun g => id (ap g bot)) := finAp finId (constFin _)
theorem ofin : Tags.Fin (fun g => inspect (ap g bot)) :=
  finAp (finAp ifin (constFin _)) (constFin _)
theorem ic : Closed inner := pc ifin (fun _ c => c)
theorem oc : Closed outer := pc ofin (fun _ c => closedAp (closedAp c _) _)

def useInner := absD fun x => ap x inner
theorem uf : Tags.Fin (fun x => ap x inner) := finAp finId (constFin _)
theorem uc : Closed useInner := closedAbs uf fun _ c => closedAp c _

def gate (t : D) : D := fun u => t .ground ∧ useInner u
def child := absD gate
theorem gf : Tags.Fin gate := by
  intro x a h
  obtain ⟨l,e,d⟩ := finId x _ h.1
  exact ⟨l,e,fun y r => ⟨d y r,h.2⟩⟩

theorem closedChild : Closed child :=
  closedAbs gf fun _ _ _ _ e h => ⟨h.1,uc e h.2⟩
theorem silent : Silent child := by
  intro i
  rw [child,eval gf (codes.valid _)]
  funext u
  apply propext
  refine ⟨fun h => ?_, fun h => False.elim h⟩
  cases i with
  | zero => exact False.elim h.1
  | succ j => exact False.elim (Tags.noGround _ h.1)

theorem hit : ap child hi = useInner := by
  rw [child,eval gf (show Closed hi from cp _)]
  funext a
  exact propext ⟨fun h => h.2,fun h => ⟨Ent.refl,h⟩⟩

def env (h : D) : Env := fun i => if i = 4 then child else if i = 9 then h else bot

theorem good {h} (c : Closed h) (p : low (H a) (add (name a) seed) h) :
    Good (add (name a) (add (name a) (add (name a) (add (name a) seed)))) ΓD
      ReplyRange.tags (env h) := by
  refine ⟨ReplyRange.good.g,?_,ReplyRange.good.l,?_⟩
  · intro i
    unfold env
    split
    · exact closedChild
    split
    · exact c
    exact cb
  intro i t e
  unfold env
  split
  · rename_i b
    subst i
    cases e
    exact Paired.atCarrier silent _
  split
  · rename_i b
    subst i
    cases e
    exact p
  exact Tags.basic _ _ _ _

end F17.Layered.BottomChild.Local
