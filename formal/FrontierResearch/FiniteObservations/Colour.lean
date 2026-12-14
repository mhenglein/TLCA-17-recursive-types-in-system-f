import FrontierResearch.FiniteObservations.Game

/-! One fixed type can express all the games, on every plan. A
single tree of bounds marks positions satisfying the implications
given by the starting and inductive rules. -/
namespace F17.FiniteObservations
open Pure.Model
open SwappedModels (Row valid zero vz fill fillValid fillFin copy act actValid actFin feed feedFin
  feedClosed feedBot same front add next EnvR good val lam gen validVal validTag tag empty clean
  mapTerm mappedValid inverse lit litValid)
open Tags (bot cb point cp)
open FiniteSpecialisation.Relative (a b T)

variable {ι : Type}


def O := Ty.all a
def G := Ty.all (.arr (.arr b a) a)
def I := Ty.all (.arr (.arr O a) (.arr (.arr G a) a))
def roundToken (n : Nat) :=
  privateTag (n+2) (arrowChild (n+1) [arrowChild n [.ground] .ground] .ground)

def seeds : Needs
  | 0 => [arrowHere 0 [privateTag 0 .ground] .ground]
  | _+1 => []

def steps : Needs
  | j+2 => [arrowHere (j+2) [roundToken j] .ground]
  | _ => []

def query (n : Nat) := openTag n (ask seeds (ask steps .ground (n+1)) (n+1))

def marked (y : Tree ι) (p) := (y p).label .ground
def begins : Nat → Plan ι → Tree ι → Prop
  | 0, W, y => result W → marked y []
  | _+1, _, _ => True
def advances : Nat → Plan ι → Tree ι → Prop
  | _+2, W, y =>
    (result W ∨ ∃ i, ¬ (W [] [i]).label .ground ∧ ∀ j, marked y [i,j]) → marked y []
  | _, _, _ => True

theorem seedAt (n) (W : Plan ι) (y) :
    Fits (atRoot (.arr O a) n W (front y init)).label (seeds n) ↔ begins n W y := by
  cases n with
  | zero =>
    rw [seeds,singleton,nowReq,singleton,O,privateTest]
    rfl
  | succ n => simp [seeds,begins,Fits]

theorem stepAt (n) (W : Plan ι) (y) :
    Fits (atRoot (.arr G a) n W (front y init)).label (steps n) ↔ advances n W y := by
  match n with
  | 0 | 1 => simp [steps,advances,Fits]
  | n+2 =>
    rw [steps,singleton,nowReq,singleton,G,roundToken,privateTest,childReq]
    simp only [singleton,childReq]
    let pred := fun i => ∀ j, marked y [i,j]
    have e : ((∀ i, pred i → (W [] [i]).label .ground) → result W) ↔
        (result W ∨ ∃ i, ¬ (W [] [i]).label .ground ∧ pred i) := by
      constructor
      · intro h
        by_cases q : result W
        · exact Or.inl q
        right
        apply Classical.byContradiction
        intro no
        apply q
        exact h (fun i v => Classical.byContradiction fun k => no ⟨i,k,v⟩)
      rintro (h|⟨i,k,v⟩) u
      · exact h
      exact False.elim (k (u i v))
    exact imp_congr_left e

def satisfies (n) (W : Plan ι) (y : Tree ι) :=
  ∀ p : Path ι, p.length ≤ n →
    begins (n-p.length) (sub p W) (sub p y) ∧ advances (n-p.length) (sub p W) (sub p y)

theorem controlTest (n) (W : Plan ι) :
    test n W I init (query n) ↔ ∀ y, satisfies n W y → marked y [] := by
  rw [I,query,allTest]
  simp only [arrowTest,requires,interp,build,front,viewAdd,viewInit]
  simp only [← show ∀ (x : Tree ι) σ, front x σ = add 0 x σ from fun _ _ => rfl,seedAt,stepAt]
  exact ⟨fun h y u => h y (fun p l => (u p l).1) (fun p l => (u p l).2),
    fun h y u v => h y (fun p l => ⟨u p l,v p l⟩)⟩


def won : Nat → Plan ι → Prop
  | 0, W => result W
  | 1, _ => False
  | k+2, W => result W ∨ ∃ i, ¬ (W [] [i]).label .ground ∧ ∀ j, won k (sub [i,j] W)

theorem rounds (k) (W : Plan ι) : won (2*k) W ↔ game k W := by
  induction k generalizing W with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,won,game]; simp only [ih]

theorem holdsBelow {n} {W : Plan ι} {y} (s : satisfies n W y) {p : Path ι}
    (l : p.length ≤ n) : satisfies (n-p.length) (sub p W) (sub p y) := by
  intro q u
  rw [subSub,subSub,Nat.sub_sub]
  simpa only [List.length_append] using s (p++q) (by rw [List.length_append];omega)

theorem forced (n) (W : Plan ι) (y) (h : satisfies n W y) (w : won n W) : marked y [] := by
  match n with
  | 0 => exact (h [] (by simp)).1 w
  | 1 => exact False.elim w
  | n+2 =>
    apply (h [] (by simp)).2
    rw [won] at w
    rcases w with r|⟨i,b,u⟩
    · exact Or.inl r
    refine .inr ⟨i,b,fun j => ?_⟩
    exact forced n (sub [i,j] W) (sub [i,j] y) (holdsBelow (p := [i,j]) h (by simp)) (u j)

def truth (p : Prop) : Bound := ⟨fun _ => p, fun _ _ _ h => h⟩
def winning (n : Nat) (W : Plan ι) : Tree ι := fun p => truth (won (n-p.length) (sub p W))

theorem restrict (n) (W : Plan ι) (p) :
    sub p (winning n W) = winning (n-p.length) (sub p W) := by
  funext q
  change winning n W (p++q) = _
  simp only [winning,List.length_append,Nat.sub_sub,subSub]

theorem least (n) (W : Plan ι) : satisfies n W (winning n W) := by
  intro p _
  rw [restrict]
  generalize n - p.length = k
  match k with
  | 0 => exact ⟨fun h => h,trivial⟩
  | 1 => exact ⟨trivial,trivial⟩
  | k+2 => exact ⟨trivial,fun h => h⟩

theorem allGames (k) (W : Plan ι) :
    test (2*k) W I init (query (2*k)) ↔ game k W := by
  rw [controlTest,← rounds]
  exact ⟨fun h => h _ (least _ _),fun h y v => forced _ _ _ v h⟩

end F17.FiniteObservations
