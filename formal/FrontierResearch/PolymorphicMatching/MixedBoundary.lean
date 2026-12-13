import FrontierResearch.PolymorphicMatching.Mixed

namespace F17.Paths.Mixed.Boundary
open Pure.Model Tags Height Descent
open Tags.Boundary (finId)

-- Ignore each argument on the result path. Probe the same path at bottom.
def wrap : Ty → D → D
  | .var _, x => x
  | .arr _ b, x | .all b, x => const (wrap b x)
def read : Ty → D → D
  | .var _, x => x
  | .arr _ b, x | .all b, x => read b (ap x bot)

theorem wrapClosed (t) {x} (h : Closed x) : Closed (wrap t x) := by
  induction t with
  | var => exact h
  | arr _ _ _ ih | all _ ih => exact constOk ih

theorem wrapFin (t) {f} (h : Tags.Fin f) : Tags.Fin (fun x => wrap t (f x)) := by
  induction t with
  | var => exact h
  | arr _ _ _ ih | all _ ih => exact fun x a => ih x (cod a)

theorem readFin (t) {f} (h : Tags.Fin f) : Tags.Fin (fun x => read t (f x)) := by
  induction t generalizing f with
  | var => exact h
  | arr _ _ _ ih | all _ ih => exact ih (finAp h (constFin bot))

theorem readClosed (t) {x} (h : Closed x) : Closed (read t x) := by
  induction t generalizing x with
  | var => exact h
  | arr _ _ _ ih | all _ ih => exact ih (closedAp h _)

theorem cancel (t x) : read t (wrap t x) = x := by
  induction t with
  | var => rfl
  | arr _ _ _ ih | all _ ih => rw [wrap,read,Mixed.constAt cb,ih]

theorem retract {t j} (e : ends j t) (σ : Assignment) (x : D) :
    ((σ j).holds x → test t σ (wrap t x)) ∧ (test t σ x → (σ j).holds (read t x)) := by
  induction t generalizing j σ x with
  | var i =>
    change i = j at e
    subst i
    exact ⟨id,id⟩
  | arr a b _ ih =>
    constructor
    · intro h v hv _
      rw [wrap,Mixed.constAt hv]
      exact (ih e σ x).1 h
    · intro h
      exact (ih e σ _).2 (h bot cb (basic _ _ _ _))
  | all b ih =>
    constructor
    · intro h i _ c
      rw [wrap,Mixed.constAt (rich.valid i)]
      apply (ih (j := j+1) e (extendAt 0 c σ) x).1
      simpa [extendAt] using h
    · intro h
      have v := (ih (j := j+1) e (extendAt 0 tiny σ) _).2 (h 0 trivial tiny)
      simpa [extendAt,read,rich] using v

def tower : Nat → D
  | 0 => bot
  | i+1 => node (tower i)
def heights : Can := ⟨fun v => ∃ i, v = tower i,⟨0,rfl⟩⟩

theorem strict (i) : ¬ sub (tower (i+1)) (tower i) := by
  induction i with
  | zero =>
    intro h
    have k := h.look 1 bot .ground (mark _)
    simp [tower,Square.obs,bot,ap] at k
  | succ i ih =>
    intro h
    apply ih
    have u : sub (field (node (tower (i+1)))) (field (node (tower i))) := h.look 2 bot
    rwa [project,project] at u

def handler (t) := absD fun x => node (read t x)
theorem handlerFin (t) : Tags.Fin (fun x => node (read t x)) :=
  Halving.packFin (constFin _) (readFin t finId)
theorem handlerClosed (t) : Closed (handler t) :=
  closedAbs (handlerFin t) fun _ h => Halving.packClosed (cp _) (readClosed t h)

def run (t : Ty) : Nat → D → D
  | 0, _ => bot
  | i+1, h => ap h (wrap t (run t i h))

theorem runFin (t i) : Tags.Fin (run t i) := by
  induction i with
  | zero => exact constFin _
  | succ _ ih => exact finAp finId (wrapFin t ih)

theorem runClosed (t i) {h} (m : Closed h) : Closed (run t i h) := by
  cases i with
  | zero => exact cb
  | succ => exact closedAp m _

def seq (t i) := const (absD (run t i))
def carrier (t) := Ty.all (.arr (.arr t (.var 0)) (.var 0))

theorem admittedSeq {t} (e : ends 0 t) (i) :
    Closed (seq t i) ∧ test (carrier t) initial (seq t i) := by
  refine ⟨constOk (closedAbs (runFin t i) fun _ k => runClosed t i k),?_⟩
  intro j _ c h k v
  rw [seq,Mixed.constAt (rich.valid j),eval (runFin t i) k]
  change c.holds (run t i h)
  induction i with
  | zero => exact c.base
  | succ i ih =>
    exact v _ (wrapClosed t (runClosed t i k)) ((retract e (extendAt 0 c initial) _).1 ih)

theorem increasingSeq (t) : rises (seq t) := by
  have a (h i j) (u : i ≤ j) : sub (run t i h) (run t j h) := by
    induction i generalizing j with
    | zero => exact fun _ p => False.elim p
    | succ i ih =>
      cases j with
      | zero => omega
      | succ j =>
        exact (sub.refl h).app (fun _ p => (wrapFin t finId).mono (ih j (by omega)) p)
  exact fun i j u v => a (hull (dom (cod v))) i j u (cod (cod v))

theorem atHandler (t i) : run t i (handler t) = tower i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have k := runClosed t i (handlerClosed t)
    rw [ih] at k
    rw [run,ih,handler,eval (handlerFin t) (wrapClosed t k),cancel,tower]

theorem unbounded {t} (e : ends 0 t) {y} (p : test (carrier t) initial y)
    (u : ∀ i, sub (seq t i) y) : False := by
  have w := p 0 trivial heights (handler t) (handlerClosed t)
  have m : heights.holds (ap (ap y bot) (handler t)) := by
    apply w
    intro x hx k
    rw [handler,eval (handlerFin t) hx]
    have b : heights.holds (read t x) := (retract e (extendAt 0 heights initial) _).2 k
    obtain ⟨i,v⟩ := b
    exact ⟨i+1,congrArg node v⟩
  obtain ⟨i,v⟩ := m
  have a := ((u (i+1)).app (.refl bot)).app (.refl (handler t))
  rw [v,seq,Mixed.constAt cb,eval (runFin t _) (handlerClosed t),atHandler] at a
  exact strict i a

end F17.Paths.Mixed.Boundary
