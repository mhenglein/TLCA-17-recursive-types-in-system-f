import FrontierResearch.CombinedCalls.Calls

/-! Simultaneous graph values. An arrow gets the *same* lower value
in its relation, its ordinary typing and every auxiliary row. -/
namespace F17.Layered.PairLaw
open Pure.Model
open Tags (Can Assignment codes extendAt ap bot apBot)
open Diagonal (code)

structure Binary where
  holds : D → D → Prop
  base : holds bot bot

abbrev Relations := Nat → Binary

def bind (k : Nat) (q : Binary) (σ : Relations) : Relations := fun i =>
  if i < k then σ i else if i = k then q else σ (i-1)

theorem shift (k c q σ) : bind (k+1) c (bind 0 q σ) = bind 0 q (bind k c σ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp [bind]
    split
    · rfl
    · split
      · rfl
      · cases i with
        | zero => omega
        | succ => simp

abbrev Row := Nat
abbrev Column := Row → Can
abbrev Table := Row → Assignment
abbrev init : Table := fun _ => seed
abbrev uniform (p : Can) : Column := fun _ => p
def insert (k : Nat) (c : Column) (δ : Table) : Table :=
  fun r => extendAt k (c r) (δ r)
abbrev more := insert 0

def interp (a : Ty) (δ : Table) : Column := fun r => lowCan a (δ r)
def test (a : Ty) (δ : Table) (x : D) := ∀ r, low a (δ r) x

theorem next (k c q δ) :
    insert (k+1) c (more q δ) = more q (insert k c δ) := by
  funext r
  exact Tags.next _ _ _ _

theorem lift (t k c δ) : test (Ty.liftAt k t) (insert k c δ) = test t δ := by
  funext x
  simp only [test,insert,low,Tags.weaken]

theorem put (t k u δ) :
    test (Ty.put k u t) δ = test t (insert k (interp u δ) δ) := by
  funext x
  simp only [test,insert,interp,low,lowCan,Tags.substitute]

abbrev Policy := Ty → Nat → Can → Column → Binary → Prop

def holds (W : Policy) : Ty → Relations → Assignment → Table → D → D → Prop
  | .var i, σ, _, _, h, f => (σ i).holds h f
  | .arr a b, σ, π, δ, h, f => ∀ x, Closed x → low a π x → test a δ x →
      ∀ y, Closed y → holds W a σ π δ x y →
      holds W b σ π δ (ap h x) (run f x y)
  | .all b, σ, π, δ, h, f => ∀ t : Ty, t.ok 0 → ∀ i d c q, W t i d c q →
      holds W b (bind 0 q σ) (extendAt 0 d π) (more c δ)
        (ap h (codes.get i)) (run f (codes.get i) (code t))

theorem basic (W t σ π δ) : holds W t σ π δ bot bot := by
  induction t generalizing σ π δ with
  | var i => exact (σ i).base
  | arr a b _ hb => intro x _ _ _ y _ _; simp only [run,apBot]; exact hb _ _ _
  | all b hb => intro t _ i d c q _; simp only [run,apBot]; exact hb _ _ _

def pred (W : Policy) (t : Ty) (σ : Relations) (π : Assignment) (δ : Table) : Binary :=
  ⟨holds W t σ π δ, basic W t σ π δ⟩

theorem weaken (W t k c r s σ π δ) :
    holds W (Ty.liftAt k t) (bind k c σ) (extendAt k r π) (insert k s δ) = holds W t σ π δ := by
  induction t generalizing k σ π δ with
  | var i =>
    funext h₀ f; simp only [Ty.liftAt,holds,bind]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | arr a b ha hb => simp only [Ty.liftAt,holds,low,Tags.weaken,lift,ha,hb]
  | all b hb => simp only [Ty.liftAt,holds,← shift,← Tags.next,← next,hb]

theorem substitute (W t k u σ π δ) :
    holds W (Ty.put k u t) σ π δ =
    holds W t (bind k (pred W u σ π δ) σ) (extendAt k (lowCan u π) π)
      (insert k (interp u δ) δ) := by
  induction t generalizing k σ π δ u with
  | var i =>
    funext h₀ f
    by_cases h : i < k
    · simp [Ty.put,holds,bind,h]
    · by_cases e : i = k
      · subst i; simp [Ty.put,holds,bind,pred]
      · simp [Ty.put,holds,bind,h,e]
  | arr a b ha hb => simp only [Ty.put,holds,low,lowCan,Tags.substitute,put,ha,hb]
  | all b ih =>
    have w (q r s) : pred W (u.liftAt 0) (bind 0 q σ) (extendAt 0 r π) (more s δ) = pred W u σ π δ := by
      unfold pred; congr 1; exact weaken _ _ _ _ _ _ _ _ _
    have z (π r) : lowCan (u.liftAt 0) (extendAt 0 r π) = lowCan u π := by
      unfold lowCan Tags.interp; congr 1; exact Tags.weaken _ _ _ _ _ _
    have e (s) : interp (u.liftAt 0) (more s δ) = interp u δ := by
      funext i
      exact z (δ i) (s i)
    simp only [Ty.put,holds,ih,w,z,e,shift,Tags.next,next]

end F17.Layered.PairLaw
