import FrontierResearch.SwappedModels.Trace

/-! A long jump requires a genuine joint dependence on the assignment
and the endpoint. Record each tag-zero choice in the scope of its binder. -/
namespace F17.SwappedModels
open Pure.Model
open Tags (ap bot cb cp codes closedAp absD eval constFin closedAbs finAp Can)
open Tags.Boundary (finId)

open FiniteSpecialisation.Relative (T)

def uses : Ty → Nat → Prop
  | .var j, i => i = j
  | .arr a b, i => uses a i ∨ uses b i
  | .all a, i => uses a (i+1)

theorem support {t σ τ} (a : ∀ i, uses t i → σ i = τ i) (n W) :
    atRoot t n W σ = atRoot t n W τ := by
  induction t generalizing n W σ τ with
  | var i => simp only [atRoot,a i rfl]
  | arr s t f g =>
    have r : interp n W s σ = interp n W s τ := by
      funext p
      apply f
      intro i h
      exact congrArg (sub p) (a i (Or.inl h))
    unfold interp at r
    simp only [atRoot,arrow,r,g (σ := σ) (τ := τ) (fun i h => a i (Or.inr h))]
  | all t ih =>
    have r (q) : atRoot t n W (front q σ) = atRoot t n W (front q τ) := by
      apply ih
      rintro (_|i) h
      · rfl
      exact a i h
    simp only [atRoot,quant,r]

def quiet (σ : Assign) (A : Nat → Prop) :=
  ∀ i, ¬ A i → ∀ p : Path, 2 ≤ p.length → σ i p = total

def extend (x : Row) (n : Nat) (A : Nat → Prop) := front (same (n+1) x zero) A

variable {t : Ty} {e : Tm}
theorem quiet.binder {n b σ A x C} (s : quiet σ A) (w : choice n (ladder t e n b) x C)
    (l : 0 < n) : quiet (front (swap C) σ) (extend x n A) := by
  rintro (_|i) k
  · obtain ⟨_,rfl⟩ := w.resolve_left k
    intro p h
    cases n with
    | zero => omega
    | succ n =>
      match p with
      | [] | [_] => simp at h
      | _ :: _ :: _ => rfl
  exact s i k

theorem quiet.project {σ A} (s : quiet σ A) (p) :
    quiet (view p (exchange σ)) A := by
  intro i h q k
  apply s i h (flip (p++q))
  rw [flipLen,List.length_append]
  omega

def rectangle (t e n u b σ τ z) :=
  top n (ladder t e n (!b)) u (exchange σ) z ∧ top n (ladder t e n b) u τ z ∧
    ¬ top n (ladder t e n b) u σ z

/-- Bind and paths are witnessed by the actual test. -/
def crossed (t e m u) (A : Nat → Prop) :=
  ∃ n b σ x, ∃ p : Path, ∃ j i,
    valid x ∧ m < p.length ∧ p.length ≤ n ∧
    pass n (ladder t e n (!b)) u (exchange σ) x ∧
    rectangle t e (n-p.length) u j (view p σ) (view p (exchange σ)) (x (n-p.length)) ∧
    A i ∧ uses u i ∧ view p σ i ≠ view p (exchange σ) i

inductive route (t : Ty) (e : Tm) (m : Nat) : Ty → (Nat → Prop) → Prop where
  | domain {a b A} : route t e m a A → route t e m (.arr a b) A
  | result {a b A} : route t e m b A → route t e m (.arr a b) A
  | bind {u A x n} : valid x → route t e m u (extend x n A) → route t e m (.all u) A
  | stop {a b A} : crossed t e m a A → route t e m (.arr a b) A

theorem corner {n m b u σ x p A} (q : quiet σ A) (a : 1 ≤ m)
    (c : valid x) (r : pass n (ladder t e n (!b)) u (exchange σ) x)
    (l : List.length p ≤ n) (big : m < List.length p)
    (h : ¬ atPath t e n b u σ x p) : crossed t e m u A := by
  obtain ⟨j,w,v⟩ := endpoints t e n b p l
  have z : sub p (ladder t e n (!b)) = sub p (ladder t e n b) := by
    cases n with
    | zero => omega
    | succ n =>
      cases p with
      | nil => simp at big
      | cons i p => rfl
  have sameAt := r p l
  have otherAt := r (flip p) (by rwa [flipLen])
  simp only [build,z,w] at sameAt
  simp only [build,v,flipLen,← exchangeView,twice] at otherAt
  unfold atPath at h
  rw [w] at h
  have existsDiff : ∃ i, uses u i ∧ view p σ i ≠ view p (exchange σ) i := by
    apply Classical.byContradiction
    intro no
    apply h
    have g : ∀ i, uses u i → view p σ i = view p (exchange σ) i :=
      fun i y => Classical.byContradiction fun ne => no ⟨_,y,ne⟩
    rw [top,support g]
    exact sameAt
  obtain ⟨i,y,d⟩ := existsDiff
  refine ⟨n,b,σ,x,p,j,i,c,big,l,r,⟨otherAt,sameAt,h⟩,?_,y,d⟩
  apply Classical.byContradiction
  intro f
  apply d
  funext k
  change σ i (p++k) = σ i (flip (p++k))
  rw [q i f _ (by rw [List.length_append]; omega),
    q i f _ (by rw [flipLen,List.length_append]; omega)]


theorem Trace.high {m n b u σ f} (h : Trace t e m n b u σ f) : m < n := by
  induction h with
  | bind _ _ _ _ ih | result _ _ _ _ _ ih => exact ih
  | domain _ _ _ _ _ _ _ _ ih => omega
  | jump _ _ _ _ _ _ _ => omega

theorem Trace.extract {m n b u σ f A} (h : Trace t e m n b u σ f)
    (q : quiet σ A) (a : 1 ≤ m) : route t e m u A := by
  induction h generalizing A with
  | bind _ c w h ih => exact .bind c (ih (q.binder w (by have := h.high; omega)))
  | result _ _ _ _ _ ih => exact .result (ih q)
  | domain _ _ _ _ _ _ _ _ ih => exact .domain (ih (q.project _))
  | jump _ _ c r l big h => exact .stop (corner q a c r l big h)

theorem trace {d} (p : Embeds 0 (T t) t e d) (m n) (g : m * depth t < n) :
    Trace t e m n true t init (value t e n) :=
  gap t e g ⟨(separates p n true).mpr rfl,
    fun h => Bool.false_ne_true ((separates p n false).mp h)⟩

theorem shortcut {d} (p : Embeds 0 (T t) t e d) (m) :
    route t e (m+1) t (fun _ => False) :=
  (trace p (m+1) ((m+1)*depth t + 1) (by omega)).extract (fun _ _ _ _ => rfl) (by omega)

end F17.SwappedModels
