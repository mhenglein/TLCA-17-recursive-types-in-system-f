import FrontierResearch.FiniteObservations.Copy

/-! A single token can request finitely many facts about each
component of an argument. Interpret these requests without passing
through the syntax of a term. -/
namespace F17.FiniteObservations
open Pure.Model
open SwappedModels (Row valid zero vz fill fillValid fillFin copy act actValid actFin feed feedFin
  feedClosed feedBot same front add next EnvR good val lam gen validVal validTag tag empty clean
  mapTerm mappedValid inverse lit litValid)
open Tags (bot cb point cp)


abbrev Needs := Nat → List Tok
def ask (u : Needs) (a : Tok) : Nat → Tok
  | 0 => a
  | n+1 => .arr (u n) (ask u a n)

def meets (n : Nat) (u : Needs) (x : Row) :=
  ∀ j, j < n → Fits (x j) (u j)

theorem responds {n u x} (v : valid x) (a) (k : meets n u x) :
    feed n (point (ask u a n)) x = point a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ask,feed,Tags.supply _ _ (v _) (k n (by omega))]
    exact ih fun j h => k _ (by omega)

theorem refuses {n u x} (v : valid x) (a) (k : ¬ meets n u x) :
    feed n (point (ask u a n)) x = bot := by
  induction n with
  | zero => exact False.elim (k (by intro j h;omega))
  | succ n ih =>
    rw [ask,feed]
    by_cases h : Fits (x n) (u n)
    · rw [Tags.supply _ _ (v _) h]
      apply ih
      intro q
      apply k
      intro i hi
      by_cases e : i = n
      · subst i; exact h
      exact q i (by omega)
    rw [Tags.miss _ _ (v _) h,feedBot]

variable {ι : Type}

def test (n) (W : Plan ι) (t σ p) := (atRoot t n W σ).label p
def requires (n) (W : Plan ι) (t σ) (r : Needs) :=
  ∀ p : Path ι, p.length ≤ n → Fits (interp n W t σ p).label (r (n-p.length))

theorem arrowTest (n) (W : Plan ι) (s t σ r p) :
    test n W (.arr s t) σ (ask r p (n+1)) ↔
      (requires n W s σ r → test n W t σ p) := by
  unfold test
  rw [← belongs]
  change top _ _ _ _ _ ↔ _
  rw [arrAt (cp _)]
  constructor
  · intro h k
    let x := fun i => hull (r i)
    have a : pass n W s σ x := fun p l => hullBelow (interp n W s σ p).closed (k p l)
    have v : valid x := fun _ => closedHull _
    have y := h _ v a
    have m : meets (n+1) r x := fun _ _ _ l => member l
    rw [responds v _ m,top,belongs] at y
    exact y
  intro h x v k
  by_cases m : meets (n+1) r x
  · rw [responds v _ m,top,belongs]
    exact h (fun p l a u => k p l _ (m _ (by omega) a u))
  rw [refuses v _ m]
  exact Bound.base _

def free : Needs := fun _ => []
def here (n : Nat) (ts : List Tok) : Needs := fun i => if i = n then ts else []
def openTag (n) (p) := ask free p (n+1)
def privateTag (n) (p) := ask (here n [Tags.token 0]) p (n+1)

theorem allTest (n) (W : Plan ι) (s σ p) :
    test n W (.all s) σ (openTag n p) ↔
    ∀ q, test n W s (front q σ) p := by
  unfold test openTag
  rw [← belongs]
  change top _ _ _ _ _ ↔ _
  rw [allAt (cp _)]
  have k (x) : meets (n+1) free x := by simp [meets,free,Fits]
  constructor
  · intro h q
    have u := h _ _ vz (any n W q)
    rwa [responds vz _ (k _),top,belongs] at u
  intro h x q v _
  rw [responds v _ (k _),top,belongs]
  exact h q

theorem privateTest (n) (W : Plan ι) (s σ p) :
    test n W (.all s) σ (privateTag n p) ↔ test n W s (front (W []) σ) p := by
  unfold test privateTag
  rw [← belongs]
  change top _ _ _ _ _ ↔ _
  rw [allAt (cp _)]
  constructor
  · intro h
    have u := h _ _ (litValid n) (yes n W)
    have k : meets (n+1) (here n [Tags.token 0]) (lit n) := by
      intro j l a v
      by_cases e : j = n
      · subst j
        simp [here] at v
        subst a
        simp only [lit,fill,if_pos]
        exact Ent.refl
      simp [here,e] at v
    rwa [responds (litValid _) _ k,top,belongs] at u
  intro h x q v u
  by_cases m : meets (n+1) (here n [Tags.token 0]) x
  · rw [responds v _ m,top,belongs]
    rcases u with k|⟨_,rfl⟩
    · have a := m n (by omega) (Tags.token 0) (by simp [here])
      rw [k n (by omega)] at a
      exact False.elim a
    exact h
  rw [refuses v _ m]
  exact Bound.base _


def arrow0 (n : Nat) (p) := ask free p (n+1)
def arrowHere (n : Nat) (ts p) := ask (here n ts) p (n+1)
def arrowChild (n : Nat) (ts p) := ask (here n ts) p (n+2)

theorem noReq (n) (W : Plan ι) (s t σ p) :
    test n W (.arr s t) σ (arrow0 n p) ↔ test n W t σ p := by
  rw [arrow0,arrowTest]
  simp [requires,free,Fits]

theorem nowReq (n) (W : Plan ι) (s t σ ts p) :
    test n W (.arr s t) σ (arrowHere n ts p) ↔
      (Fits (atRoot s n W σ).label ts → test n W t σ p) := by
  rw [arrowHere,arrowTest]
  have a : requires n W s σ (here n ts) ↔ Fits (atRoot s n W σ).label ts := by
    constructor
    · intro h
      simpa [interp,build,subNil,viewNil,here] using h [] (by simp)
    intro h q l
    cases q with
    | nil => simpa [interp,build,subNil,viewNil,here] using h
    | cons i q =>
      have k : n-(i::q).length ≠ n := by simp at l ⊢;omega
      rw [here,if_neg k]; simp [Fits]
  rw [a]

theorem childReq (n) (W : Plan ι) (s t σ ts p) :
    test (n+1) W (.arr s t) σ (arrowChild n ts p) ↔
      ((∀ i : ι, Fits (atRoot s n (sub [i] W) (view [i] σ)).label ts) →
        test (n+1) W t σ p) := by
  rw [arrowChild,arrowTest]
  have a : requires (n+1) W s σ (here n ts) ↔
      ∀ i : ι, Fits (atRoot s n (sub [i] W) (view [i] σ)).label ts := by
    constructor
    · intro h i
      simpa [interp,build,here] using h [i] (by simp)
    intro h q l
    match q with
    | [] => simp [here,Fits]
    | [i] => simpa [interp,build,here] using h i
    | i::j::q =>
      have k : n+1-(i::j::q).length ≠ n := by simp at l ⊢;omega
      rw [here,if_neg k]; simp [Fits]
  rw [a]

theorem singleton (n) (W : Plan ι) (t σ p) :
    Fits (atRoot t n W σ).label [p] ↔ test n W t σ p := by simp [Fits,test]

theorem atV (n) (W : Plan ι) (i σ p) :
    test n W (.var i) σ p ↔ (σ i []).label p := Iff.rfl

end F17.FiniteObservations
