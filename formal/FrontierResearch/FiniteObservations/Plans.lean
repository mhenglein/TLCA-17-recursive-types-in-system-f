import FrontierResearch.FiniteObservations.Bounds

/-! The paths and projection laws follow SwappedModels.Interpret.
The branching alphabet is arbitrary. Both binders now return
bounds, including at arbitrary compound instantiations. -/
namespace F17.FiniteObservations
open Pure.Model
open SwappedModels (Row valid zero vz fill fillValid fillFin copy act actValid actFin feed feedFin
  feedClosed feedBot same front add next EnvR good val lam gen validVal validTag tag empty clean
  mapTerm mappedValid inverse lit litValid)
open Tags (bot cb point cp)


abbrev Path (ι : Type) := List ι
abbrev Tree (ι : Type) := Path ι → Bound
abbrev Plan (ι : Type) := Path ι → Tree ι
abbrev Assign (ι : Type) := Nat → Tree ι
abbrev Meaning (ι : Type) := Nat → Plan ι → Assign ι → Bound

variable {ι : Type}

def sub {α : Type} (p : Path ι) (f : Path ι → α) := fun q => f (p ++ q)
def view (p : Path ι) (σ : Assign ι) : Assign ι := fun i => sub p (σ i)

def base : Tree ι := fun _ => total
def init : Assign ι := fun _ => base

def choice (n) (W : Plan ι) (x : Row) (q : Tree ι) :=
  same (n+1) x zero ∨ (same (n+1) x (lit n) ∧ q = W [])

def entire (n : Nat) (q : Tree ι) (x : Row) :=
  ∀ p : Path ι, p.length ≤ n → (q p).holds (x (n-p.length))

def build (u : Meaning ι) (n : Nat) (W : Plan ι) (σ : Assign ι) : Tree ι :=
  fun p => u (n-p.length) (sub p W) (view p σ)

def arrow (a b : Meaning ι) : Meaning ι := fun n W σ =>
  receives n (fun x c => valid x ∧ entire n (build a n W σ) x ∧ c = b n W σ)

def quant (b : Meaning ι) : Meaning ι := fun n W σ =>
  receives n (fun x c => valid x ∧ ∃ q, choice n W x q ∧ c = b n W (front q σ))

def atRoot : Ty → Meaning ι
  | .var i => fun _ _ σ => σ i []
  | .arr a b => arrow (atRoot a) (atRoot b)
  | .all b => quant (atRoot b)

abbrev interp (n) (W : Plan ι) (t σ) := build (atRoot t) n W σ
def pass (n) (W : Plan ι) (t σ x) := entire n (interp n W t σ) x
def top (n) (W : Plan ι) (t σ x) := (atRoot t n W σ).holds x

theorem subNil {α} (f : Path ι → α) : sub [] f = f := rfl
theorem viewNil (σ : Assign ι) : view [] σ = σ := rfl
theorem viewInit (p : Path ι) : view p init = init := rfl
theorem subSub {α} (f : Path ι → α) (p q) : sub p (sub q f) = sub (q++p) f :=
  funext fun _ => by simp [sub]
theorem viewView (σ : Assign ι) (p q) : view p (view q σ) = view (q++p) σ :=
  funext fun _ => subSub _ _ _
theorem viewAdd (p : Path ι) (k C σ) : view p (add k C σ) = add k (sub p C) (view p σ) := by
  funext i
  unfold view add
  split <;> first | rfl | (split <;> rfl)

theorem project (n) (W : Plan ι) (σ t p) :
    sub p (interp n W t σ) = interp (n-p.length) (sub p W) t (view p σ) := by
  funext q
  simp [sub,interp,build,viewView,Nat.sub_sub]
  exact congrArg (fun g => atRoot t _ g _) (subSub W q p).symm

theorem root {n} {W : Plan ι} {t σ x} (h : pass n W t σ x) : top n W t σ (x n) :=
  h [] (Nat.zero_le _)

theorem lower {n} {W : Plan ι} {t σ x} (h : pass n W t σ x) {p : Path ι} (l : p.length ≤ n) :
    pass (n-p.length) (sub p W) t (view p σ) x := by
  unfold pass
  rw [← project]
  intro q r
  have l' : (p++q).length ≤ n := by rw [List.length_append]; omega
  simpa only [sub,List.length_append,Nat.sub_sub] using h (p++q) l'

theorem allZero (n) (W : Plan ι) (t σ) : pass n W t σ zero := fun _ _ => Bound.base _

theorem changeBelow {n} {W : Plan ι} {t σ x y} (v : pass n W t σ x) (h : same (n+1) x y) :
    pass n W t σ y := by
  intro p l
  rw [← h _ (by omega)]
  exact v p l

theorem isolated {n} {W : Plan ι} {t σ y} (h : top n W t σ y) :
    pass n W t σ (fill zero n y) := by
  rintro (_|⟨b,p⟩) l
  · simpa [fill,interp,build,viewNil,subNil,top] using h
  have k : n-(b::p).length ≠ n := by simp only [List.length_cons] at l ⊢; omega
  rw [show fill zero n y (n-(b::p).length) = bot by simp only [fill,k,if_false,zero]]
  exact Bound.base _

theorem yes (n) (W : Plan ι) : choice n W (lit n) (W []) := Or.inr ⟨fun _ _ => rfl,rfl⟩
theorem any (n) (W : Plan ι) (C) : choice n W zero C := Or.inl fun _ _ => rfl

theorem choice.projected {n} {W : Plan ι} {x C} (v : choice n W x C) {p : Path ι} (hp : p.length ≤ n) :
    choice (n-p.length) (sub p W) x (sub p C) := by
  cases p with
  | nil => exact v
  | cons b p =>
    left
    intro i h
    have l : i < n := by simp at hp h; omega
    rcases v with s|⟨s,_⟩
    · exact s i (by omega)
    rw [s i (by omega)]
    simp [lit,fill,Nat.ne_of_lt l]


theorem arrAt {n} {W : Plan ι} {σ a b f} (c : Closed f) :
    top n W (.arr a b) σ f ↔
    ∀ x, valid x → pass n W a σ x → top n W b σ (feed (n+1) f x) := by
  rw [top,atRoot,arrow,receivesAt _ _ c]
  constructor
  · exact fun h x v p => h x _ ⟨v,p,rfl⟩
  · rintro h x _ ⟨v,p,rfl⟩
    exact h x v p

theorem allAt {n} {W : Plan ι} {σ a f} (c : Closed f) :
    top n W (.all a) σ f ↔
    ∀ x q, valid x → choice n W x q → top n W a (front q σ) (feed (n+1) f x) := by
  rw [top,atRoot,quant,receivesAt _ _ c]
  constructor
  · exact fun h x q v p => h x _ ⟨v,q,p,rfl⟩
  · rintro h x _ ⟨v,q,p,rfl⟩
    exact h x q v p

end F17.FiniteObservations
