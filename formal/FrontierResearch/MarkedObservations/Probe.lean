import FrontierResearch.MarkedObservations.Typing

/-! A token gives one new pair of private observations before an
arbitrary older one. The same injection will be used at each step. -/
namespace F17.MarkedObservations
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Assignment Value Env fits fitsAt
  fitsOne fitsEmpty supports offer present presented tag val raw table trace
  provided provides presentSupports offerSupport noneV nothing empty step init)
open ExactResources.Cost

variable {H : Heads}
open FiniteSpecialisation.Relative (T a b)


noncomputable def atom (H : Heads) (i) := Classical.choose (H.onto i)
theorem named (H : Heads) (i) : H.name (atom H i) = i :=
  Classical.choose_spec (H.onto i)

def guard (H : Heads) (z) := H.w.ty.code (single H.stamp) z
def skip (H : Heads) (z) := H.w.tm.code 0 z
def ask (H : Heads) (x z) := H.w.tm.code (single x) z

theorem guarded (m : Menu H) (t σ z) :
    interp m (.all t) σ (guard H z) ↔ interp m t (front m.privateBit σ) z := by
  simp only [guard,interp,H.w.ty.left,H.w.ty.right]
  constructor
  · intro h
    exact h (fun _ => True) _ (Or.inr ⟨rfl,rfl⟩) ((fitsOne _ _).mpr trivial)
  rintro h L P (⟨rfl,_⟩|⟨_,rfl⟩) k
  · exact False.elim ((fitsOne _ _).mp k)
  exact h

theorem skipped (m : Menu H) (a b σ z) :
    interp m (.arr a b) σ (skip H z) ↔ interp m b σ z := by
  simp only [skip,interp,H.w.tm.left,H.w.tm.right]
  exact ⟨fun h => h (fitsEmpty _),fun h _ => h⟩

theorem asked (m : Menu H) (a b σ x z) :
    interp m (.arr a b) σ (ask H x z) ↔ (interp m a σ x → interp m b σ z) := by
  simp only [ask,interp,H.w.tm.left,H.w.tm.right,fitsOne]

noncomputable def initialToken (H : Heads) : Ty → H.w.D
  | .var _ => atom H 0
  | .arr _ t => skip H (initialToken H t)
  | .all t => guard H (initialToken H t)

theorem leaf (m : Menu H) {t k} (o : Ty.ok k t) (σ : Assignment H.w)
    (v : ∀ i, i < k → σ i = m.privateBit) :
    interp m t σ (initialToken H t) ↔ m.privateBit (atom H 0) := by
  induction t generalizing k σ with
  | var i => rw [initialToken,interp,v i o]
  | arr _ _ _ h => rw [initialToken,skipped,h o.2 _ v]
  | all _ h =>
    rw [initialToken,guarded]
    apply h o
    rintro (_|i) l
    · rfl
    exact v i (by omega)

noncomputable def pair (H : Heads) (n : Nat) (p) :=
  guard H (ask H (guard H (ask H (skip H p) (skip H (skip H (atom H (2*n+1))))))
    (atom H (2*n+2)))

theorem pairAt (m : Menu H) (t σ n p) :
    interp m (T t) σ (pair H n p) ↔
    ((interp m t σ p → m.privateBit (atom H (2*n+1))) → m.privateBit (atom H (2*n+2))) := by
  rw [T,pair,guarded,asked,RAlg,guarded,asked,skipped,skipped,skipped,front,weak,weak]
  rfl

def play (m : Menu H) : Nat → Prop
  | 0 => m.privateBit (atom H 0)
  | n+1 => (play m n → m.privateBit (atom H (2*n+1))) → m.privateBit (atom H (2*n+2))

noncomputable def iterate (H : Heads) (t : Ty) (f : H.w.D → H.w.D) : Nat → H.w.D
  | 0 => initialToken H t
  | n+1 => f (pair H n (iterate H t f n))

theorem actual {t e d} (l : Embeds 0 (T t) t e d)
    {f : H.w.D → H.w.D} (k : ∀ p, trace H.w e d p (f p))
    (m : Menu H) (n) :
    interp m t (origin H) (iterate H t f n) ↔ play m n := by
  induction n with
  | zero => exact leaf m l.target _ (by intro i h;omega)
  | succ n h =>
    rw [iterate,play,← transport l (k _) m,pairAt,h]

end F17.MarkedObservations
