import FrontierResearch.FiniteObservations.Tests
import FrontierResearch.CarrierAmplification.Full

/-! Two domain steps give one move of an alternating game. The list
passed to the grandchildren can be the previous decoder certificate. -/
namespace F17.FiniteObservations
open Pure.Model
open SwappedModels (Row valid zero vz fill fillValid fillFin copy act actValid actFin feed feedFin
  feedClosed feedBot same front add next EnvR good val lam gen validVal validTag tag empty clean
  mapTerm mappedValid inverse lit litValid)
open Tags (bot cb point cp)
open FiniteSpecialisation.Relative (a b T)

variable {ι : Type}


def challenge (n : Nat) (ts : List Tok) :=
  openTag (n+1) (arrowChild n (ts.map (arrow0 n))
    (arrow0 (n+1) (arrow0 (n+1) .ground)))

def move (n : Nat) (ts : List Tok) :=
  privateTag (n+2) (arrowChild (n+1) [challenge n ts] .ground)

theorem requests (n) (W : Plan ι) (t ts X A σ) :
    Fits (atRoot (.arr (.var 0) ((Ty.liftAt 0 t).liftAt 0)) n W (front X (front A σ))).label
      (ts.map (arrow0 n)) ↔ Fits (atRoot t n W σ).label ts := by
  have v (p) :
      test n W (.arr (.var 0) ((Ty.liftAt 0 t).liftAt 0)) (front X (front A σ)) (arrow0 n p) ↔
      (atRoot t n W σ).label p := by
    rw [noReq,test,front,weakTop,weakTop]
  simp only [Fits,List.forall_mem_map,← show ∀ u p, test n W u (front X (front A σ)) p =
      (atRoot u n W (front X (front A σ))).label p from fun _ _ => rfl,v]

theorem localTest (n) (W : Plan ι) (t ts A σ) :
    test (n+1) W (RAlg (t.liftAt 0) a) (front A σ) (challenge n ts) ↔
      ((∀ i, Fits (atRoot t n (sub [i] W) (view [i] σ)).label ts) → (A []).label .ground) := by
  rw [challenge,RAlg,allTest]
  simp only [childReq,noReq,front,viewAdd]
  simp only [← show ∀ (x : Tree ι) σ, front x σ = add 0 x σ from fun _ _ => rfl,requests]
  exact ⟨fun h => h base,fun h _ => h⟩

def result (W : Plan ι) := (W [] []).label .ground

theorem moveWith (n) (W : Plan ι) (t ts σ) :
    test (n+2) W (T t) σ (move n ts) ↔
    (result W ∨ ∃ i, ¬ (W [] [i]).label .ground ∧ ∀ j, Fits (atRoot t n (sub [i,j] W) (view [i,j] σ)).label ts) := by
  rw [move,T,privateTest,childReq]
  simp only [front,viewAdd,singleton]
  simp only [← show ∀ (x : Tree ι) σ, front x σ = add 0 x σ from fun _ _ => rfl,localTest,subSub,viewView]
  change ((∀ i, ((∀ j, Fits (atRoot t n (sub [i,j] W) (view [i,j] σ)).label ts) → (W [] [i]).label .ground)) →
    result W) ↔ _
  constructor
  · intro h
    by_cases q : result W
    · exact Or.inl q
    right
    apply Classical.byContradiction
    intro no
    apply q
    apply h
    intro i u
    exact Classical.byContradiction (fun m => no ⟨i,m,u⟩)
  rintro (h|⟨i,m,u⟩) r
  · exact h
  exact False.elim (m (r i u))


theorem moveTest (n) (W : Plan ι) (t ts) :
    test (n+2) W (T t) init (move n ts) ↔
    (result W ∨ ∃ i, ¬ (W [] [i]).label .ground ∧ ∀ j, admits n (sub [i,j] W) t ts) := by
  exact moveWith n W t ts init

def leaf : Ty → Tok
  | .var _ => .ground
  | .arr _ b => arrow0 0 (leaf b)
  | .all b => privateTag 0 (leaf b)

theorem leafAt {t k} (o : Ty.ok k t) (W : Plan ι) (σ)
    (v : ∀ i, i < k → σ i = W []) :
    test 0 W t σ (leaf t) ↔ result W := by
  induction t generalizing k σ with
  | var i => rw [leaf,atV,v i o];rfl
  | arr a b _ h => rw [leaf,noReq,h o.2 _ v]
  | all b h =>
    rw [leaf,privateTest]
    apply h o
    rintro (_|i) l
    · rfl
    exact v i (by omega)

def game : Nat → Plan ι → Prop
  | 0, W => result W
  | k+1, W => result W ∨ ∃ i, ¬ (W [] [i]).label .ground ∧ ∀ j, game k (sub [i,j] W)

inductive track (t : Ty) (e d : Tm) : Nat → List Tok → Prop where
  | first : track t e d 0 [leaf t]
  | more {k ts qs} (h : track t e d k ts)
      (u : cert e d (2*k+2) [move (2*k) ts] qs)
      (c : ∃ q ∈ qs, copies e (2*k+2) (move (2*k) ts) q) :
      track t e d (k+1) qs

theorem tracked {t e d} (l : Embeds 0 (T t) t e d) (k) :
    ∃ ts, track t e d k ts := by
  induction k with
  | zero => exact ⟨_,.first⟩
  | succ k h =>
    obtain ⟨ts,v⟩ := h
    obtain ⟨qs,u,c,_⟩ := exactly l (2*k+2) (move (2*k) ts)
    exact ⟨_,.more v u c⟩

theorem matched {t e d k ts} (l : Embeds 0 (T t) t e d) (h : track t e d k ts)
    (W : Plan ι) : admits (2*k) W t ts ↔ game k W := by
  induction h generalizing W with
  | first =>
    rw [admits,singleton,game]
    exact leafAt l.target W _ (by intro i v; omega)
  | @more k ts qs h u _ ih =>
    rw [Nat.mul_succ,← iffAt l.code l.decode u W,admits,singleton,moveTest,game]
    simp only [ih]

theorem games {t e d} (l : Embeds 0 (T t) t e d) (k) :
    ∃ ts, track t e d k ts ∧ ∀ {ι : Type} (W : Plan ι), admits (2*k) W t ts ↔ game k W := by
  obtain ⟨ts,h⟩ := tracked l k
  exact ⟨ts,h,fun W => matched l h W⟩

end F17.FiniteObservations
