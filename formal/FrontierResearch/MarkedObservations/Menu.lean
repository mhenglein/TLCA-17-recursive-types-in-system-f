import FrontierResearch.ExactResources.Results

/-! Inactive heads pass even in the unrestricted choice at an
empty tag. Both slots preserve the head of the result. -/
namespace F17.MarkedObservations
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Assignment Value Env fits fitsAt
  fitsOne fitsEmpty supports offer present presented tag val raw table trace
  provided provides presentSupports offerSupport noneV nothing empty step init)
open ExactResources.Cost

structure Heads where
  w : Web
  name : w.D → Nat
  stamp : w.L
  onto : ∀ i, ∃ p, name p = i
  arr : ∀ p, name (w.tm.result p) = name p
  gen : ∀ p, name (w.ty.result p) = name p

variable {H : Heads}

structure Menu (H : Heads) where
  live : Nat → Prop
  privateBit : Pred H.w.D
  outside : ∀ p, ¬ live (H.name p) → privateBit p


def free (m : Menu H) (P : Pred H.w.D) :=
  ∀ p, ¬ m.live (H.name p) → P p
def Menu.permits (m : Menu H) (L : Pred H.w.L) (P : Pred H.w.D) :=
  (L = nothing _ ∧ free m P) ∨ (L = (fun _ => True) ∧ P = m.privateBit)
def ready (m : Menu H) (σ : Assignment H.w) := ∀ i, free m (σ i)

theorem readyAdd {m : Menu H} {σ P} (v : ready m σ) (k : free m P) :
    ready m (front P σ)
  | 0 => k
  | i+1 => v i

theorem permitted {m : Menu H} {L P} (h : m.permits L P) : free m P := by
  rcases h with ⟨_,u⟩|⟨_,rfl⟩
  · exact u
  exact m.outside

def interp (m : Menu H) : Ty → Assignment H.w → Pred H.w.D
  | .var i, σ => σ i
  | .arr a b, σ => fun p =>
      fits (interp m a σ) (H.w.tm.arg p) → interp m b σ (H.w.tm.result p)
  | .all b, σ => fun p => ∀ L P, m.permits L P → fits L (H.w.ty.arg p) →
      interp m b (front P σ) (H.w.ty.result p)

theorem weak (m : Menu H) (t k P σ) :
    interp m (Ty.liftAt k t) (add k P σ) = interp m t σ := by
  induction t generalizing k σ with
  | var i =>
    simp only [Ty.liftAt,interp,add]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | arr a b f g => simp only [Ty.liftAt,interp,f,g]
  | all b h => simp only [Ty.liftAt,interp,← next,h]

theorem substTy (m : Menu H) (t k u σ) :
    interp m (Ty.put k u t) σ = interp m t (add k (interp m u σ) σ) := by
  induction t generalizing k u σ with
  | var i =>
    by_cases h : i < k
    · simp [Ty.put,interp,add,h]
    by_cases e : i = k
    · subst i; simp [Ty.put,interp,add]
    simp [Ty.put,interp,add,h,e]
  | arr a b f g => simp only [Ty.put,interp,f,g]
  | all b h => simp only [Ty.put,interp,h,front,weak,← next]


theorem inactive {m : Menu H} {σ} (v : ready m σ) (u) :
    free m (interp m u σ) := by
  induction u generalizing σ with
  | var i => exact v i
  | arr _ _ _ k =>
    intro p l _
    exact k v _ (by rwa [H.arr])
  | all _ k =>
    intro p l L P h _
    exact k (readyAdd v (permitted h)) _ (by rwa [H.gen])

def origin (H : Heads) : Assignment H.w := fun _ _ => True
theorem initial (m : Menu H) : ready m (origin H) := fun _ _ _ => trivial

end F17.MarkedObservations
