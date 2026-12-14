import FrontierResearch.MarkedObservations.Paths

/-! When a head never occurs at both signs, an unrestricted
quantifier has a least favourable choice for this one test. -/
namespace F17.MarkedObservations
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Assignment Value Env fits fitsAt
  fitsOne fitsEmpty supports offer present presented tag val raw table trace
  provided provides presentSupports offerSupport noneV nothing empty step init)
open ExactResources.Cost

variable {H : Heads}


def leAt (u : Bool) (p q : Prop) := if u then p → q else q → p
theorem reverse (u p q) : leAt (!u) p q → leAt u q p := by cases u <;> exact id

def compareAt (H : Heads) (t p) (σ τ : Assignment H.w) :=
  ∀ u x, Visit H t p u (H.name x) → ∀ i, leAt u (σ i x) (τ i x)

theorem weaker {m : Menu H} {t p σ τ} (c : compareAt H t p σ τ) :
    interp m t σ p → interp m t τ p := by
  induction t generalizing p σ τ with
  | var i => exact c true p .root i
  | arr a b f g =>
    rw [arrTest,arrTest]
    intro h u
    apply g (fun j x v => c _ _ (.right v))
    apply h
    exact fun q d => f (fun j x v i => reverse j _ _ (c _ _ (.left d v) i)) (u _ d)
  | all b h =>
    intro k L P a v
    apply h _ (k L P a v)
    rintro u x t (_|i)
    · change leAt u (P x) (P x)
      cases u <;> exact id
    exact c _ _ (.all t) i

def least (H : Heads) (s : SetN) (b : Ty) (p : H.w.D) : Pred H.w.D :=
  fun x => ¬ s (H.name x) ∨ Visit H b p false (H.name x)

theorem belowEvery {m : Menu H} {b p σ Q} (h : consistent H b p m.live)
    (f : free m Q) :
    compareAt H b p (front (least H m.live b p) σ) (front Q σ) := by
  rintro u x v (_|i)
  · cases u with
    | false => exact fun _ => Or.inr v
    | true =>
      rintro (n|w)
      · exact f x n
      exact f x (fun r => Bool.false_ne_true (h _ r _ _ w v))
  change leAt u (σ i x) (σ i x)
  cases u <;> exact id

theorem totalFits {A : Type} (k : Bag A) : fits (fun _ => True) k :=
  (fitsMembers _ k).mpr (fun _ _ => trivial)

theorem freeAll (m : Menu H) (b σ p) (v : fits (nothing _) (H.w.ty.arg p))
    (c : consistent H b (H.w.ty.result p) m.live) :
    interp m (.all b) σ p ↔ interp m b
      (front (least H m.live b (H.w.ty.result p)) σ) (H.w.ty.result p) := by
  constructor
  · intro h
    exact h _ _ (.inl ⟨rfl,fun _ k => Or.inl k⟩) v
  intro h L P u _
  exact weaker (belowEvery c (permitted u)) h

theorem fixedAll (m : Menu H) (b σ p) (v : ¬ fits (nothing _) (H.w.ty.arg p)) :
    interp m (.all b) σ p ↔ interp m b (front m.privateBit σ) (H.w.ty.result p) := by
  constructor
  · intro h
    exact h _ _ (.inr ⟨rfl,rfl⟩) (totalFits _)
  rintro h _ _ (⟨rfl,_⟩|⟨_,rfl⟩) k
  · exact False.elim (v k)
  exact h

end F17.MarkedObservations
