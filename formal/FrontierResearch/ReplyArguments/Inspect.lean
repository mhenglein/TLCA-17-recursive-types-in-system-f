import FrontierResearch.ReplyArguments.Failure

/-! At lower tag 2, sample the first map at two different inputs.
At all other legal tags both packages are bottom. -/
namespace F17.ReplyArguments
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
open ReplyRange (const cc kc finConst arg)
open Layered (constant constClosed readAt)
open Tm

open Tags (token)
open ReplyFinite (handler root branch)

def action (x : D) := absD fun f => const (const (ap f x))
def gate (x t : D) := fun z => t (token 1) ∧ action x z
def inspect (x) := absD (gate x)

theorem af (x) : Tags.Fin (fun f => const (const (ap f x))) :=
  finConst (finConst (finAp finId (constFin _)))

theorem ac (x) : Closed (action x) :=
  closedAbs (af x) fun _ cf => cc (cc (closedAp cf _))

theorem gf (x) : Tags.Fin (gate x) := by
  intro t z h
  obtain ⟨s,a,p⟩ := finId t _ h.1
  exact ⟨s,a,fun y b => ⟨p y b,h.2⟩⟩

theorem ic (x) : Closed (inspect x) :=
  closedAbs (gf x) fun _ _ _ _ e p => ⟨p.1,ac x e p.2⟩

theorem hit {t} (ct : Closed t) (p : t (token 1)) (x) : ap (inspect x) t = action x := by
  rw [inspect,eval (gf _) ct]
  funext z
  exact propext ⟨fun h => h.2,fun h => ⟨p,h⟩⟩

theorem miss {t} (ct : Closed t) (p : ¬ t (token 1)) (x) : ap (inspect x) t = bot := by
  rw [inspect,eval (gf _) ct]
  funext z
  exact propext ⟨fun h => False.elim (p h.1),fun h => False.elim h⟩

theorem atOne (x) : ap (inspect x) (codes.get 1) = bot :=
  miss (codes.valid _) (fun p => absurd (Tags.privateToken p) (by decide)) x

theorem firstMap {t x y} (ct : Closed t) (cx : Closed x) (cy : Closed y) {u} (cu : Closed u) :
    ap (ap (inspect x) t) (const u) = ap (ap (inspect y) t) (const u) := by
  by_cases h : t (token 1)
  · rw [hit ct h,hit ct h,action,action]
    rw [eval (af _) (cc cu),eval (af _) (cc cu),kc cx,kc cy]
  rw [miss ct h,miss ct h]

theorem atTwo {x} (cx : Closed x) :
    branch (inspect x) bot (codes.get 2) = ap x bot := by
  rw [branch,hit (codes.valid _) (show codes.get 2 (token 1) from Ent.refl),
    action,eval (af _) Joins.ci,kc Joins.ci,kc cb,Joins.identity,eval finId cx]

theorem distinguish {x y} (cx : Closed x) (cy : Closed y)
    (ne : ap x bot ≠ ap y bot) : ap handler (inspect x) ≠ ap handler (inspect y) := by
  intro e
  have eq := (ReplyFinite.applyAt (ic x) cb).symm.trans
    ((congrArg (fun z => ap z bot) e).trans (ReplyFinite.applyAt (ic y) cb))
  have p := ReplyFinite.child (inspect x) bot 2 cb
  rw [eq,ReplyFinite.child _ _ _ cb,atTwo cx,atTwo cy] at p
  exact ne p.symm

end F17.ReplyArguments
