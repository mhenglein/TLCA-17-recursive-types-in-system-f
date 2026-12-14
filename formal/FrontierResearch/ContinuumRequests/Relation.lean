import FrontierResearch.StagedRequests.Split

/-! The static relation and marking proof of Rows.Relation and
Rows.Typing with an enlarged index type. Besides a main graph,
each closed graph has its own signature and flag coordinates.
Programs are evaluated separately at each coordinate. -/
namespace F17.ContinuumRequests
open Pure.Model
open Diagonal (code)
open Tags (bot ap apBot)

abbrev Index := {x : D // Closed x}
inductive Slot where
  | main
  | bit (r : Index)
  | flag (r : Index)

abbrev Row := Slot → D
def diag (x : D) : Row := fun _ => x
def good (x : Row) := ∀ j, Closed (x j)
def act (f x : Row) : Row := fun j => ap (f j) (x j)
theorem actBot (x) : act (diag bot) x = diag bot := funext fun _ => apBot _

structure Can where
  holds : Row → Prop
  base : holds (diag bot)

abbrev Assignment := Nat → Can

def extendAt (k : Nat) (c : Can) (σ : Assignment) : Assignment := fun i =>
  if i < k then σ i else if i = k then c else σ (i-1)

theorem next (k c q σ) : extendAt (k+1) c (extendAt 0 q σ) = extendAt 0 q (extendAt k c σ) := by
  funext i; cases i with
  | zero => rfl
  | succ i =>
    simp [extendAt]
    split
    · rfl
    · split
      · rfl
      · cases i with
        | zero => omega
        | succ => simp

abbrev Policy := Ty → Can → Prop

def holds (W : Policy) : Ty → Assignment → Row → Prop
  | .var i, σ, f => (σ i).holds f
  | .arr a b, σ, f => ∀ x, good x → holds W a σ x → holds W b σ (act f x)
  | .all b, σ, f => ∀ i : Ty, i.ok 0 → ∀ c, W i c → holds W b (extendAt 0 c σ) (act f (diag (code i)))

theorem basic (W t σ) : holds W t σ (diag bot) := by
  induction t generalizing σ with
  | var i => exact (σ i).base
  | arr a b _ hb => intro x _ _; rw [actBot]; exact hb _
  | all b hb => intro i _ c _; rw [actBot]; exact hb _

def interp (W : Policy) (t : Ty) (σ : Assignment) : Can := ⟨holds W t σ, basic W t σ⟩

theorem weaken (W t k c σ) :
    holds W (Ty.liftAt k t) (extendAt k c σ) = holds W t σ := by
  induction t generalizing k σ with
  | var i =>
    funext f; simp only [Ty.liftAt,holds,extendAt]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | arr a b ha hb => funext f; simp only [Ty.liftAt,holds,ha,hb]
  | all b hb => funext f; simp only [Ty.liftAt,holds,← next,hb]

theorem substitute (W t k u σ) :
    holds W (Ty.put k u t) σ = holds W t (extendAt k (interp W u σ) σ) := by
  induction t generalizing k σ u with
  | var i =>
    funext f
    by_cases h : i < k
    · simp [Ty.put,holds,extendAt,h]
    · by_cases e : i = k
      · subst i; simp [Ty.put,holds,extendAt,interp]
      · simp [Ty.put,holds,extendAt,h,e]
  | arr a b ha hb => funext f; simp only [Ty.put,holds,ha,hb]
  | all b hb =>
    have w (q) : interp W (u.liftAt 0) (extendAt 0 q σ) = interp W u σ := by
      unfold interp; congr 1; exact weaken _ _ _ _ _
    funext f; simp only [Ty.put,holds,hb,w,next]

def matchesEnv (W σ) (Γ : List Ty) (ρ : Slot → Env) :=
  ∀ (i : Nat) a, Γ[i]? = some a → holds W a σ (fun j => ρ j i)
open Pure.Model
open Diagonal (code fill legal raw base coded tag val legalBase envEq packed filledClosed
  valid finVal closedVal literal other differs)
open Finite (pick compound mark)
open Tags (ap cp eval bot)

def top : Can := ⟨fun _ => True,trivial⟩
def initial : Assignment := fun _ => top
def agrees (W : Policy) (τ : Diagonal.Assign) (σ : Assignment) :=
  ∀ i, W (τ i) (σ i)

theorem fixed {t : Ty} (h : t.ok 0) (W σ τ) : holds W t σ = holds W t τ := by
  suffices e : ∀ a d, Ty.ok d a → ∀ b c : Assignment, (∀ i, i < d → b i = c i) →
      holds W a b = holds W a c from e t 0 h σ τ (by intro i v; omega)
  intro a
  induction a with
  | var i => intro d o b c p; simp [holds,p i o]
  | arr a b u v => intro d o r s p; simp [holds,u d o.1 _ _ p,v d o.2 _ _ p]
  | all b p =>
    intro d o r s v
    have g (q) : holds W b (extendAt 0 q r) = holds W b (extendAt 0 q s) := by
      apply p _ o
      intro i m
      cases i with
      | zero => rfl
      | succ i => exact v i (Nat.lt_of_succ_lt_succ m)
    simp only [holds,g]


structure Ready (n : Ty) (W : Policy) : Prop where
  free : ∀ q, W (other n) q
  special : W n (interp W n initial)

theorem allowed {n W} (o : Ty.ok 0 n) (u : Ready n W)
    {τ σ} (l : legal τ) (h : agrees W τ σ) (a : Ty) :
    (fill τ (pick n a) 0).ok 0 ∧ W (fill τ (pick n a) 0) (interp W a σ) := by
  refine ⟨filledClosed l _ _,?_⟩
  by_cases v : ∃ j, a = Ty.var j
  · obtain ⟨i,rfl⟩ := v
    simpa [pick,interp,fill,holds] using h i
  rw [compound v]
  split
  · subst a
    rw [literal o,show interp W n σ = interp W n initial by
      unfold interp; congr 1; exact fixed o _ _ _]
    exact u.special
  · rw [literal (differs _).1]
    exact u.free _


theorem typing {n W} (o : Ty.ok 0 n) (u : Ready n W) {k Γ m t} (p : Has k Γ m t)
    {τ σ ρ} (l : legal τ) (h : agrees W τ σ) (r : ∀ j, Valid (ρ j)) (v : matchesEnv W σ Γ ρ) :
    holds W t σ (fun j => val (mark n m) (coded τ) (ρ j)) := by
  induction p generalizing τ σ ρ with
  | var e => exact v _ _ e
  | app _ _ a b => exact a l h r v _ (fun j => closedVal _ (valid τ) (r j)) (b l h r v)
  | @lam k Γ a b m _ _ ih =>
    intro x hx w
    have e : act (fun j => val (mark n (.lam a m)) (coded τ) (ρ j)) x =
        fun j => val (mark n m) (coded τ) (push (x j) (ρ j)) := by
      funext j; exact eval (finVal _ (Tags.fixed _) (Tags.change _)) (hx j)
    rw [e]
    apply ih l h (fun j => (r j).pushD (hx j))
    intro i t eq
    cases i with
    | zero => simp at eq; subst t; exact w
    | succ j => exact v _ _ eq
  | @inst k Γ f a b _ _ ih =>
    simp only [mark,val,packed l,substitute]
    have m := allowed o u l h a
    exact ih l h r v _ m.1 _ m.2
  | @gen k Γ m b _ ih =>
    intro i g c w
    have e : act (fun j => val (mark n (.gen m)) (coded τ) (ρ j)) (diag (code i)) =
        fun j => val (mark n m) (push (code i) (coded τ)) (ρ j) := by
      funext j; exact eval (finVal _ (Tags.change _) (Tags.fixed _)) (cp _)
    rw [e,envEq]
    apply ih _ _ r
    · intro j a s
      rw [List.getElem?_map] at s
      obtain ⟨b,x,y⟩ := Option.map_eq_some_iff.mp s
      subst a
      rw [weaken]; exact v j b x
    · intro j; cases j with
      | zero => exact g
      | succ j => exact l j
    · intro j; cases j with
      | zero => exact w
      | succ j => exact h j

theorem typed {n W m t} (o : Ty.ok 0 n) (u : Ready n W) (p : Has 0 [] m t) :
    holds W t initial (diag (raw n (mark n m))) :=
  typing o u p (legalBase n) (fun _ => u.free _)
    (fun _ => Stream.Raw.valid) (by intro i a e; simp at e)

end F17.ContinuumRequests
