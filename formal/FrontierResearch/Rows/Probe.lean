import FrontierResearch.Rows.Handler

namespace F17.Rows
open Pure.Model Diagonal
open Tags (ap absD cp cb bot eval closedAbs constFin finAp)
open Tags.Boundary (finId)
open Joins (every)
open Finite (words step)

theorem askFin (d s) {f} (h : Tags.Fin f) : Tags.Fin (fun x => ask d (f x) s) := by
  cases s with
  | arr => exact finAp (finAp (finAp (finAp h (constFin _)) (constFin _)) (constFin _)) (constFin _)
  | _ => exact constFin bot

def reply (d : List Path) (l : List Ty) (i : Ty) (t f : D) : D :=
  fun _ => t (key i) ∧ ∀ s ∈ l, ask d f s (key s)

def probe (d l i) := absD (fun t => absD (reply d l i t))

theorem replyFin (d l i) {t f} (a : Tags.Fin t) (b : Tags.Fin f) :
    Tags.Fin (fun x => reply d l i (t x) (f x)) :=
  fun x _ => both (a x _) (every l (fun s y => ask d (f y) s (key s))
    (fun s => askFin d s b x (key s)))

theorem first (d l i) : Tags.Fin (fun t => absD (reply d l i t)) :=
  fun x a => replyFin d l i finId (constFin (hull (dom a))) x (cod a)

theorem second (d l i t) : Tags.Fin (reply d l i t) :=
  replyFin d l i (constFin t) finId

theorem probeClosed (d l i) : Closed (probe d l i) :=
  closedAbs (first _ _ _) (fun _ _ => closedAbs (second _ _ _ _) (fun _ _ => fun _ _ _ h => h))

def solo (y : D) : Row
  | none => y
  | some _ => bot

theorem soloGood {y} (h : Closed y) : good (solo y) := by
  intro j; cases j
  · exact h
  · exact cb

def seen (d i x) := ap (ap x (code i)) (handler d i none) .ground

theorem sees (d k i) : seen d i (probe d (words k (most d + 1)) i) := by
  rw [seen,probe,eval (first _ _ _) (show Closed (code i) from cp _),
    eval (second _ _ _ _) (handlerClosed _ _ none)]
  refine ⟨Ent.refl,?_⟩
  intro s h
  rw [answers h]
  exact Ent.refl

theorem unseen {d i x W σ} (o : Ty.ok 0 i) (p : W i palette)
    (h : holds W (N d) σ x) : ¬ seen d i (x none) :=
  low (h i o palette p _ (handlerClosed _ _) (handlerPasses o p _ _))

theorem probePasses {W k i d σ} (a : Alphabet W k)
    (p : ∀ q, W i q → reduced (words k (most d + 1)) q) :
    holds W (N d) σ (solo (probe d (words k (most d + 1)) i)) := by
  let l := words k (most d + 1)
  intro t _ q r f hf g
  by_cases e : q = top
  · rw [e]; trivial
  suffices act (act (solo (probe d l i)) (diag (code t))) f = diag bot by
    rw [this]; exact q.base
  funext j
  cases j with
  | some j => exact (congrArg (fun y => ap y (f (some j))) (Tags.apBot _)).trans (Tags.apBot _)
  | none =>
    change ap (ap (probe d l i) (code t)) (f none) = bot
    rw [probe,eval (first _ _ _) (show Closed (code t) from cp _),eval (second _ _ _ _) (hf none)]
    funext u
    apply propext
    refine ⟨fun z => ?_,fun b => False.elim b⟩
    have m := (hit t i).mp z.1
    subst t
    obtain ⟨s,v,y⟩ := (p q r).resolve_left e
    obtain ⟨j,b,w,h,rfl⟩ := step.mp v
    have c := g j (a.valid _ b) top (a.total _ b) (diag (select d w)) (fun _ => selectClosed _ _)
      (selectPasses a h _) (diag bot) (fun _ => cb) (basic _ _ _) (diag bot) (fun _ => cb) trivial
    rw [y] at c
    exact False.elim (absentKey c (z.2 _ v))

end F17.Rows
