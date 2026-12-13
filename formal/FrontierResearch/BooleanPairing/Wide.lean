import FrontierResearch.Rectangles.Bound
import FrontierResearch.BooleanPairing.Empty

/-! Extend Rectangles to arbitrary binary relations containing both constant
pairs. The policy must be closed under all type instances. Finiteness is
needed only at the carrier. Adapted from Square.typing and Rectangles.Spine. -/
namespace F17.BooleanPairing.Wide
open Pure.Model Square Fibre Instances Rectangles
open Tags (val eval finVal change fixed closedVal tag codes cb bot ap)

structure Broad (c : Can) : Prop where
  high : c.holds (diag hi)
  transfer : ∀ {x y : Slot → D}, x Slot.a = y Slot.a → x Slot.b = y Slot.b → c.holds x → c.holds y

def W : Policy := fun i c => three i ∧ Broad c

theorem broad {c} (s : ready c) : Broad c := by
  obtain ⟨⟨R,_,u⟩,v⟩ := s
  refine ⟨v,?_⟩
  intro x y a b h
  apply (u _).mpr
  rw [← a,← b]
  exact (u _).mp h

theorem full (t : Ty) {ρ : Assignment} (s : ∀ j, Broad (ρ j)) :
    Broad (interp W t ρ) := by
  induction t generalizing ρ with
  | var i => exact s i
  | arr a b _ ih =>
    constructor
    · intro x g _
      rw [show act (diag hi) x = diag hi from funext fun j => hiAp (g j)]
      exact (ih s).high
    · intro x y u v h z g r
      exact (ih s).transfer (congrArg (fun f => ap f (z .a)) u)
        (congrArg (fun f => ap f (z .b)) v) (h z g r)
  | all b ih =>
    have go {c} (h : Broad c) := ih (ρ := extendAt 0 c ρ) (by
      intro j; cases j with
      | zero => exact h
      | succ j => exact s j)
    constructor
    · intro i c w
      rw [show act (diag hi) (diag (codes.get i)) = diag hi from
        funext fun _ => hiAp (codes.valid i)]
      exact (go w.2).high
    · intro x y u v h i c w
      exact (go w.2).transfer (congrArg (fun f => ap f (codes.get i)) u)
        (congrArg (fun f => ap f (codes.get i)) v) (h i c w)

theorem low : W 0 least := ⟨by unfold three; decide,broad readyLeast⟩

theorem allowed  {ξ σ} (l : compatible W ξ σ) (a) :
    ∃ i, W i (interp W a σ) ∧ tag a ξ = codes.get i := by
  cases a with
  | var j =>
    have e : interp W (.var j) σ = σ j := by
      unfold interp; cases h : σ j
      simp only [holds,h]
    rw [e]; exact l j
  | _ => exact ⟨0,⟨low.1, full _ (fun j => by obtain ⟨_,h,_⟩ := l j; exact h.2)⟩,rfl⟩

theorem typing {n Γ m t} (h : Has n Γ m t)  {ξ ρ σ} (g : Valid ξ) (r : ∀ j, Valid (ρ j))
    (l : compatible W ξ σ) (p : matchesEnv W σ Γ ρ) :
    holds W t σ (fun j => val m ξ (ρ j)) := by
  induction h generalizing ξ ρ σ with
  | var h => exact p _ _ h
  | app _ hx hf ih => exact hf g r l p _ (fun j => closedVal _ g (r j)) (ih g r l p)
  | @lam n Γ t u b _ _ hb =>
    intro X hx q
    have e : act (fun j => val (.lam t b) ξ (ρ j)) X =
        fun j => val b ξ (push (X j) (ρ j)) := by
      funext j; exact eval (finVal _ (fixed ξ) (change (ρ j))) (hx j)
    rw [e]
    apply hb g (fun j => (r j).pushD (hx j)) l
    intro i a hi
    cases i with
    | zero => simp at hi; subst a; exact q
    | succ j => exact p j a hi
  | @inst n Γ f a b hf _ ih =>
    obtain ⟨i,hi,eq⟩ := allowed l a
    simp only [val,eq,substitute]
    exact ih g r l p i _ hi
  | @gen n Γ b t _ hb =>
    intro i c hi
    have e : act (fun j => val (.gen b) ξ (ρ j)) (diag (codes.get i)) =
        fun j => val b (push (codes.get i) ξ) (ρ j) := by
      funext j; exact eval (finVal _ (change ξ) (fixed (ρ j))) (codes.valid i)
    rw [e]
    apply hb (g.pushD (codes.valid i)) r
    · intro j
      cases j with
      | zero => exact ⟨i,hi,rfl⟩
      | succ j => exact l j
    · intro j a hj
      rw [List.getElem?_map] at hj
      obtain ⟨b,hb',rfl⟩ := Option.map_eq_some_iff.mp hj
      rw [weaken]; exact p j b hb'

theorem remember {c d : Can} (s : Broad d) (a : subset c d) {x} (r : d.holds x) :
    subset (add c (x .a) (x .b)) d := by
  rintro y (h|⟨l,u⟩)
  · exact a _ h
  · exact s.transfer l.symm u.symm r

/-- Starting with the pairs already retained in c, up to m further
pairs from d suffice to test the body at d. The other variables,
including binders entered later, keep their assignments. -/
theorem cover {W : Policy} {m j t} (h : Spine m j t)
    {d : Can} (s : Broad d) {c} (a : subset c d) {ρ y}
    (tests : ∀ q, Extra m c q → subset q d → holds W t (extendAt j q ρ) y) :
    holds W t (extendAt j d ρ) y := by
  induction h generalizing c ρ y with
  | positive h =>
    exact (vary (W := W) a _ _ _ _).1 h (tests c (.stop _ _) a)
  | @take m j t _ ih =>
    intro x gx r
    have eq (q) : holds W (.var j) (extendAt j q ρ) x = q.holds x := by
      simp [holds,extendAt]
    rw [eq] at r
    apply ih (remember s a r)
    intro q e b
    apply tests _ (.more _ _ e) b x gx
    rw [eq]
    exact e.grows x (.inr ⟨rfl,rfl⟩)
  | @skip m j u t v _ ih =>
    intro x gx r
    apply ih a
    intro q e b
    exact tests q e b x gx ((vary (W := W) b u _ _ _).2 v r)
  | @enter m j t _ ih =>
    intro i q w
    rw [← next]
    apply ih a
    intro z e b
    rw [next]
    exact tests z e b i q w

/-- The same small tests justify the body at *any* ready relation,
even when no entry for the whole supplied instance is available. -/
theorem atReceiver {W : Policy} {m b} (h : receiver m b)
    {d : Can} (s : Broad d) {ρ y}
    (all : ∀ q, q = total ∨ Extra m least q → holds W b (extendAt 0 q ρ) y) :
    holds W b (extendAt 0 d ρ) y := by
  rcases h with neg|p
  · exact (vary (W := W) (c := d) (d := total) (fun _ _ => trivial) b _ _ _).2
      neg (all total (.inl rfl))
  · exact cover p s (by
      intro x h
      rcases h with ⟨u,v⟩|⟨u,v⟩
      · exact s.transfer u.symm v.symm d.base
      · exact s.transfer u.symm v.symm s.high)
      (fun q e _ => all q (.inr e))


theorem compare {m t} (h : stable m t) (ρ x) :
    holds (allow m first) t ρ x ↔ holds W t ρ x := by
  induction t generalizing ρ x with
  | var => rfl
  | arr a b ha hb => simp only [holds,ha h.1,hb h.2]
  | all b ih =>
    constructor
    · intro f i c w
      apply atReceiver h.1 w.2
      exact fun q a => (ih h.2 _ _).mp (f i q (smallTest firstOK w.1 a))
    · intro f i c w
      exact (ih h.2 _ _).mpr (f i c ⟨w.1,broad (entry firstOK w)⟩)

theorem passes {n e t} (h : Has n [] e t) : Passes W t e := by
  intro x hx
  exact typing h (fun _ => cb) (fun j _ => hx j)
    (fun _ => ⟨0,low,rfl⟩) (by intro i t v; simp at v)

theorem finite {m t} (h : stable m t) : ready (interp W t start) := by
  have e : interp W t start = interp (allow m first) t start := by
    unfold interp; congr 1; funext x; exact propext (compare h _ _).symm
  rw [e]
  exact complete firstOK t (fun _ => readyLeast)

end F17.BooleanPairing.Wide

namespace F17.BooleanPairing.Wide
open Pure.Model Square Fibre Instances Rectangles
open Tags (codes cb)

theorem tests : Tests W where
  low := low
  top := fun _ i => ⟨i,broad (firstOK.all _ firstOK.top)⟩
  only := fun _ _ a => a.1
  zero := fun _ _ a => ⟨low.1,a.2⟩

theorem noP {m n t c d} (s : stable m t) (h : Embeds n (P t) t c d) : False :=
  noCode tests (finite s) (passes h.code) (Instances.reflect (passes h.decode) h.left)

end F17.BooleanPairing.Wide
