import FrontierResearch.Joins.Spine

/-! All m answers must be present on a single handler. -/
namespace F17.Joins
open Pure.Model Diagonal
open Tags (Can extendAt ap absD cp bot constFin finAp eval closedAbs)
open Tags.Boundary (finId)
open Probes (top)
open Returning (endsAt)

theorem every (l : List Ty) (p : Ty → D → Prop) {x}
    (h : ∀ i, FiniteAt x (p i)) : FiniteAt x (fun y => ∀ i ∈ l, p i y) := by
  induction l with
  | nil => exact fun _ => ⟨[],by simp [Fits],by simp⟩
  | cons a l ih =>
    simp only [List.forall_mem_cons]
    exact both (h a) ih

def reply (u : Ty) (l : List Ty) (i : Ty) (t k : D) : D :=
  fun _ => t (key i) ∧ ∀ j ∈ l, run u (ap k (code j)) (key j)

def probe (u l i) := absD (fun t => absD (reply u l i t))

theorem replyFin (u l i) {t k} (a : Tags.Fin t) (b : Tags.Fin k) :
    Tags.Fin (fun x => reply u l i (t x) (k x)) :=
  fun x _ => both (a x _) (every l (fun j y => run u (ap (k y) (code j)) (key j))
    (fun j => runFin u (finAp b (constFin (code j))) x (key j)))

theorem first (u l i) : Tags.Fin (fun t => absD (reply u l i t)) :=
  fun x a => replyFin u l i finId (constFin (hull (dom a))) x (cod a)

theorem second (u l i t) : Tags.Fin (reply u l i t) :=
  replyFin u l i (constFin t) finId

theorem probeClosed (u l i) : Closed (probe u l i) :=
  closedAbs (first _ _ _) (fun _ _ => closedAbs (second _ _ _ _) (fun _ _ => fun _ _ _ h => h))

def seen (u i x) := ap (ap x (code i)) (echo u) .ground

theorem sees (u l i) : seen u i (probe u l i) := by
  rw [seen,probe,eval (first _ _ _) (show Closed (code i) from cp _),
    eval (second _ _ _ _) (echoClosed _)]
  refine ⟨Ent.refl,?_⟩
  intro j _
  rw [echoes]
  exact Ent.refl

theorem unseen {u i x W σ} (e : endsAt 1 u) (o : Ty.ok 0 i) (p : W i palette)
    (h : holds W (carrier u) σ x) : ¬ seen u i x :=
  low (h i o palette p _ (echoClosed u) (echoPasses e _ _))

theorem accepts {u l i W σ} (h : ∀ s, W s top) (o : ∀ j ∈ l, Ty.ok 0 j)
    (e : endsAt 1 u) (k : ∀ c, W i c → reduced l c) :
    holds W (carrier u) σ (probe u l i) := by
  intro t _ c r f hf g
  rw [probe,eval (first _ _ _) (show Closed (code t) from cp _),eval (second _ _ _ _) hf]
  change c.holds (reply u l i (code t) f)
  by_cases q : c = top
  · rw [q]; trivial
  suffices reply u l i (code t) f = bot by rw [this]; exact c.base
  funext a
  apply propext
  refine ⟨fun z => ?_,fun b => False.elim b⟩
  have m := (hit t i).mp z.1
  subst t
  obtain ⟨j,v,y⟩ := (k c r).resolve_left q
  have b : c.holds (run u (ap f (code j))) := runPasses (h vv) e (g j (o j v) top (h j))
  rw [y] at b
  exact False.elim (absentKey b (z.2 j v))

end F17.Joins
