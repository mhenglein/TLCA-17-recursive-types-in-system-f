import FrontierResearch.Finite.Handler

namespace F17.Finite
open Pure.Model Diagonal
open Tags (ap absD cp cb bot eval closedAbs constFin finAp)
open Tags.Boundary (finId)
open Probes (top)
open Joins (every palette reduced absentKey low)

theorem askFin (s) {f} (h : Tags.Fin f) : Tags.Fin (fun x => ask (f x) s) := by
  cases s with
  | arr => exact finAp (finAp (finAp (finAp h (constFin _)) (constFin _)) (constFin _)) (constFin _)
  | _ => exact constFin bot

def reply (l : List Ty) (i : Ty) (t f : D) : D :=
  fun _ => t (key i) ∧ ∀ s ∈ l, ask f s (key s)

def probe (l i) := absD (fun t => absD (reply l i t))

theorem replyFin (l i) {t f} (a : Tags.Fin t) (b : Tags.Fin f) :
    Tags.Fin (fun x => reply l i (t x) (f x)) :=
  fun x _ => both (a x _) (every l (fun s y => ask (f y) s (key s))
    (fun s => askFin s b x (key s)))

theorem first (l i) : Tags.Fin (fun t => absD (reply l i t)) :=
  fun x a => replyFin l i finId (constFin (hull (dom a))) x (cod a)

theorem second (l i t) : Tags.Fin (reply l i t) :=
  replyFin l i (constFin t) finId

theorem probeClosed (l i) : Closed (probe l i) :=
  closedAbs (first _ _) (fun _ _ => closedAbs (second _ _ _) (fun _ _ => fun _ _ _ h => h))

def seen (d i x) := ap (ap x (code i)) (handler d i) .ground

theorem sees (d k i) : seen d i (probe (words k (d+1)) i) := by
  rw [seen,probe,eval (first _ _) (show Closed (code i) from cp _),
    eval (second _ _ _) (handlerClosed _ _)]
  refine ⟨Ent.refl,?_⟩
  intro s h
  rw [answers h]
  exact Ent.refl

theorem unseen {d i x W σ} (o : Ty.ok 0 i) (p : W i palette)
    (h : holds W (N d) σ x) : ¬ seen d i x :=
  low (h i o palette p _ (handlerClosed _ _) (handlerPasses o p _ _))

theorem probePasses {W k i d σ} (a : Alphabet W k)
    (p : ∀ q, W i q → reduced (words k (d+1)) q) :
    holds W (N d) σ (probe (words k (d+1)) i) := by
  intro t _ q r f hf g
  rw [probe,eval (first _ _) (show Closed (code t) from cp _),eval (second _ _ _) hf]
  change q.holds (reply (words k (d+1)) i (code t) f)
  by_cases e : q = top
  · rw [e]; trivial
  suffices reply (words k (d+1)) i (code t) f = bot by rw [this]; exact q.base
  funext u
  apply propext
  refine ⟨fun z => ?_,fun b => False.elim b⟩
  have m := (hit t i).mp z.1
  subst t
  obtain ⟨s,v,y⟩ := (p q r).resolve_left e
  obtain ⟨j,b,w,h,rfl⟩ := step.mp v
  have c : q.holds (ask f (.arr j w)) :=
    g j (a.valid _ b) top (a.total _ b) (select w) (selectClosed w)
      (selectPasses a h _) bot cb (basic _ _ _) bot cb trivial
  rw [y] at c
  exact False.elim (absentKey c (z.2 _ v))

end F17.Finite
