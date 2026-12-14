import FrontierResearch.SwappedModels.Sound

/-! Every path of length at most n constrains one component. Operands
with the default tag can take arbitrary trees of predicates. -/
namespace F17.SwappedModels
open Pure.Model
open Tags (ap bot cb cp codes closedAp absD eval constFin closedAbs finAp Can)
open Tags.Boundary (finId)

abbrev Path := List Bool
abbrev Tree := Path → Can
abbrev Plan := Path → Tree
abbrev Assign := Nat → Tree

def sub {α : Type} (p : Path) (f : Path → α) := fun q => f (p ++ q)
def view (p : Path) (σ : Assign) : Assign := fun i => sub p (σ i)

def total : Can := ⟨fun _ => True,trivial⟩
def base : Tree := fun _ => total
def init : Assign := fun _ => base

def lit (n) := fill zero n (codes.get 1)
def choice (n) (W : Plan) (x : Row) (q : Tree) :=
  same (n+1) x zero ∨ (same (n+1) x (lit n) ∧ q = W [])

def entire (n : Nat) (q : Tree) (x : Row) :=
  ∀ p : Path, p.length ≤ n → (q p).holds (x (n-p.length))

abbrev Meaning := Nat → Plan → Assign → Can
def build (u : Meaning) (n : Nat) (W : Plan) (σ : Assign) : Tree :=
  fun p => u (n-p.length) (sub p W) (view p σ)

def arrow (a b : Meaning) : Meaning := fun n W σ =>
  ⟨fun f => ∀ x, valid x → entire n (build a n W σ) x →
    (b n W σ).holds (feed (n+1) f x),
    fun x _ _ => by rw [feedBot]; exact (b _ _ _).base⟩

def quant (b : Meaning) : Meaning := fun n W σ =>
  ⟨fun f => ∀ x q, valid x → choice n W x q →
    (b n W (front q σ)).holds (feed (n+1) f x),
    fun x q _ _ => by rw [feedBot]; exact (b _ _ _).base⟩

def atRoot : Ty → Meaning
  | .var i => fun _ _ σ => σ i []
  | .arr a b => arrow (atRoot a) (atRoot b)
  | .all b => quant (atRoot b)

abbrev interp (n W t σ) := build (atRoot t) n W σ
def pass (n W t σ x) := entire n (interp n W t σ) x
def top (n W t σ x) := (atRoot t n W σ).holds x

theorem subNil {α} (f : Path → α) : sub [] f = f := rfl
theorem viewNil (σ) : view [] σ = σ := rfl
theorem viewInit (p) : view p init = init := rfl
theorem subSub {α} (f : Path → α) (p q) : sub p (sub q f) = sub (q++p) f :=
  funext fun _ => by simp [sub]
theorem viewView (σ) (p q) : view p (view q σ) = view (q++p) σ :=
  funext fun _ => subSub _ _ _
theorem viewAdd (p k C σ) : view p (add k C σ) = add k (sub p C) (view p σ) := by
  funext i
  unfold view add
  split <;> first | rfl | (split <;> rfl)

theorem project (n W σ t p) :
    sub p (interp n W t σ) = interp (n-p.length) (sub p W) t (view p σ) := by
  funext q
  simp [sub,interp,build,viewView,Nat.sub_sub]
  exact congrArg (fun g => atRoot t _ g _) (subSub W q p).symm

theorem root {n W t σ x} (h : pass n W t σ x) : top n W t σ (x n) :=
  h [] (Nat.zero_le _)

theorem lower {n W t σ x} (h : pass n W t σ x) {p : Path} (l : p.length ≤ n) :
    pass (n-p.length) (sub p W) t (view p σ) x := by
  unfold pass
  rw [← project]
  intro q r
  have l' : (p++q).length ≤ n := by rw [List.length_append]; omega
  simpa only [sub,List.length_append,Nat.sub_sub] using h (p++q) l'

theorem allZero (n W t σ) : pass n W t σ zero := fun _ _ => Can.base _

theorem changeBelow {n W t σ x y} (v : pass n W t σ x) (h : same (n+1) x y) :
    pass n W t σ y := by
  intro p l
  rw [← h _ (by omega)]
  exact v p l

theorem isolated {n W t σ y} (h : top n W t σ y) :
    pass n W t σ (fill zero n y) := by
  rintro (_|⟨b,p⟩) l
  · simpa [fill,interp,build,viewNil,subNil,top] using h
  have k : n-(b::p).length ≠ n := by simp only [List.length_cons] at l ⊢; omega
  rw [show fill zero n y (n-(b::p).length) = bot by simp only [fill,k,if_false,zero]]
  exact Can.base _

theorem litValid (n) : valid (lit n) := fillValid vz _ (codes.valid 1)
theorem yes (n W) : choice n W (lit n) (W []) := Or.inr ⟨fun _ _ => rfl,rfl⟩
theorem any (n W C) : choice n W zero C := Or.inl fun _ _ => rfl

theorem choice.projected {n W x C} (v : choice n W x C) {p : Path} (hp : p.length ≤ n) :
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

end F17.SwappedModels
