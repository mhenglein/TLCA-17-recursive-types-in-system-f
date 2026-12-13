import FrontierResearch.Layered.Sound

/-! A lower predicate is named by an arbitrary type over one fixed
predicate. It can be passed through any number of impredicative instances. -/
namespace F17.Layered
open Pure.Model
open Tags (Can Assignment codes allTags extendAt ap bot apBot)
open Diagonal (code)

abbrev low := Tags.holds codes allTags
abbrev lowCan := Tags.interp codes allTags
def seed : Assignment := fun _ => Diagonal.answer
def name (a) := lowCan a seed

inductive Named : Assignment → Prop where
  | nil : Named seed
  | cons {π} : Named π → ∀ a, Named (extendAt 0 (name a) π)

theorem reindex {π} (ok : Named π) (a) : ∃ u, lowCan u π = name a := by
  induction ok with
  | nil => exact ⟨a,rfl⟩
  | cons h b ih =>
    obtain ⟨u,e⟩ := ih
    refine ⟨u.liftAt 0,Eq.trans ?_ e⟩
    unfold lowCan Tags.interp
    congr 1
    exact Tags.weaken _ _ _ _ _ _

theorem describe {π} (ok : Named π) (a) : ∃ u, name u = lowCan a π := by
  induction ok generalizing a with
  | nil => exact ⟨a,rfl⟩
  | cons h b ih =>
    obtain ⟨u,e⟩ := reindex h b
    obtain ⟨v,r⟩ := ih (Ty.put 0 u a)
    refine ⟨v,Eq.trans r ?_⟩
    rw [← e]
    unfold lowCan Tags.interp
    congr 1
    exact Tags.substitute _ _ _ _ _ _

/-- Closed structural tag, lower tag index, lower description, upper predicate. -/
abbrev Policy := Ty → Nat → Ty → Can → Prop

def holds (W : Policy) : Ty → Assignment → Assignment → D → Prop
  | .var i, σ, _, f => (σ i).holds f
  | .arr a b, σ, π, f => ∀ x, Closed x → low a π x → ∀ y, Closed y → holds W a σ π y →
      holds W b σ π (run f x y)
  | .all b, σ, π, f => ∀ t : Ty, t.ok 0 → ∀ i d q, W t i d q →
      holds W b (extendAt 0 q σ) (extendAt 0 (name d) π) (run f (codes.get i) (code t))

theorem basic (W t σ π) : holds W t σ π bot := by
  induction t generalizing σ π with
  | var i => exact (σ i).base
  | arr a b _ hb => intro x _ _ y _ _; rw [run,apBot,apBot]; exact hb _ _
  | all b hb => intro t _ i d q _; rw [run,apBot,apBot]; exact hb _ _

def pred (W : Policy) (t : Ty) (σ π : Assignment) : Can :=
  ⟨holds W t σ π, basic W t σ π⟩

theorem weaken (W t k c r σ π) :
    holds W (Ty.liftAt k t) (extendAt k c σ) (extendAt k r π) = holds W t σ π := by
  induction t generalizing k σ π with
  | var i =>
    funext f; simp only [Ty.liftAt,holds,extendAt]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | arr a b ha hb => simp only [Ty.liftAt,holds,low,Tags.weaken,ha,hb]
  | all b hb => simp only [Ty.liftAt,holds,← Tags.next,hb]

theorem substitute (W t k u σ π) :
    holds W (Ty.put k u t) σ π =
    holds W t (extendAt k (pred W u σ π) σ) (extendAt k (lowCan u π) π) := by
  induction t generalizing k σ π u with
  | var i =>
    funext f
    by_cases h : i < k
    · simp [Ty.put,holds,extendAt,h]
    · by_cases e : i = k
      · subst i; simp [Ty.put,holds,extendAt,pred]
      · simp [Ty.put,holds,extendAt,h,e]
  | arr a b ha hb => simp only [Ty.put,holds,low,lowCan,Tags.substitute,ha,hb]
  | all b ih =>
    have w (q r) : pred W (u.liftAt 0) (extendAt 0 q σ) (extendAt 0 r π) = pred W u σ π := by
      unfold pred; congr 1; exact weaken _ _ _ _ _ _ _
    have z (r) : lowCan (u.liftAt 0) (extendAt 0 r π) = lowCan u π := by
      unfold lowCan Tags.interp; congr 1; exact Tags.weaken _ _ _ _ _ _
    simp only [Ty.put,holds,ih,w,z,Tags.next]

end F17.Layered
