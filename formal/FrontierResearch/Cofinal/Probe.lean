import FrontierResearch.Cofinal.Signal
import FrontierResearch.Cofinal.Transfer

namespace F17.Cofinal
open Pure.Model
open Tags (ap bot cb cp codes closedAp absD eval constFin finAp closedVal closedAbs
  Can Assignment extendAt allTags point)
open Tags.Boundary (finId)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Layered (add name seed large low ΓD Good)
open Height (field node see sub)
open ReplyRange (const cc kc finConst)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

/-! Only the fresh tag activates the signal. The two remaining
arguments of the package are ignored. -/

open ReplyFinite (handler branch)
open Joins (identity ci)
def maps (f : D) := absD (fun g => const (const (signal f g)))
def active := absD maps
def gate (j : Nat) (u : D) : D := fun a => u (Tags.token j) ∧ active a
def probe (j) := absD (gate j)

theorem mf : Tags.Fin maps :=
  fun x a => finConst (finConst (signalFin finId (constFin (hull (dom a))))) x (cod a)
theorem inside (f) : Tags.Fin (fun g => const (const (signal f g))) :=
  finConst (finConst (signalFin (constFin _) finId))
theorem ac : Closed active :=
  closedAbs mf fun f _ => closedAbs (inside f) fun g _ => cc (cc (signalClosed f g))
theorem gf (j) : Tags.Fin (gate j) := by
  intro t z h
  obtain ⟨s,a,p⟩ := finId t _ h.1
  exact ⟨s,a,fun y b => ⟨p y b,h.2⟩⟩
theorem pc (j) : Closed (probe j) :=
  closedAbs (gf _) fun _ _ _ _ e p => ⟨p.1,ac e p.2⟩

theorem on (j) : ap (probe j) (codes.get (j+1)) = active := by
  rw [probe,eval (gf _) (codes.valid _)]
  funext a
  exact propext ⟨fun h => h.2,fun h => ⟨Ent.refl,h⟩⟩

theorem off {j i} (e : i ≠ j+1) : ap (probe j) (codes.get i) = bot := by
  rw [probe,eval (gf _) (codes.valid _)]
  funext a
  exact propext ⟨fun h => False.elim (e (Tags.privateToken h.1)),fun h => False.elim h⟩

theorem fire {f g l x} (cf : Closed f) (cg : Closed g) (cl : Closed l) (cx : Closed x) :
    ap (ap (ap (ap active f) g) l) x = signal f g := by
  rw [active,eval mf cf,maps,eval (inside _) cg,kc cl,kc cx]

theorem passes (j t π) :
    holds j (Q a) (add (name (large t)) π) (probe j) := by
  intro i X sm f cf pf g cg pg l cl _ x cx _
  by_cases e : i = j+1
  · subst i
    rw [on,fire cf cg cl cx]
    exact stops (noCover (t := t) (sm rfl) cf cg pf pg)
  rw [off e,Tags.apBot,Tags.apBot,Tags.apBot,Tags.apBot]
  exact Height.bottom

theorem fails (j t π) : ¬ holds j (H a) (add (name (large t)) π) handler := by
  intro h
  have ok : Diagonal.answer.holds (ap (ap handler (probe j)) bot) :=
    h _ (pc j) (passes _ _ _) _ cb (name t).base
  rw [ReplyFinite.applyAt (pc _) cb] at ok
  have edge : Height.edge codes allTags (signal identity identity) (ReplyFinite.root (probe j) bot) := by
    refine ⟨Height.mark _,j+1,trivial,bot,cb,?_⟩
    rw [ReplyFinite.child _ _ _ cb,branch,on,fire ci ci cb cb]
    exact .refl _
  exact runs (Acc.inv ok edge)

end F17.Cofinal
