import FrontierResearch.Halving.Step

namespace F17.Halving
open Pure.Model Square
open Tags (bot cb ap codes closedAp absD closedAbs constFin finAp eval)
open Tags.Boundary (finId)
open Fibre (two goodTwo hi)
open Numerals (numeral loop countClosed computes)

/-- The entire System F test has just one instantiation, at a closed type. -/
def test := Tm.lam Six.natural (.inst (.var 0) (P Six.natural))
def testType :=
  let t := P Six.natural
  Ty.arr Six.natural (.arr (.arr t t) (.arr t t))

theorem typed : Has 0 [] test testType :=
  .lam Six.naturalOK (.inst (b := Six.numeral) (.var rfl) (Pok Six.naturalOK))

def pairRel (W : Policy) (x y : D) := NRel W (two x y)
def same (W : Policy) (i j : Nat) := pairRel W (numeral i) (numeral j)

variable {W : Policy} {i j : Nat}

theorem diagonal (W i) : same W i i := by
  have h : two (numeral i) (numeral i) = diag (numeral i) :=
    funext fun j => by cases j <;> rfl
  unfold same pairRel
  rw [h]
  exact self W i

theorem small (w : TagsOK W) (r : same W i j) (a : i ≤ 1) (b : j ≤ 1) : i = j := by
  have e : holds W (.arr (.var 0) (.var 0)) (extendAt 0 Instances.least Instances.start)
      (diag hi) := by
    intro x g _
    exact Or.inr ⟨Fibre.hiAp (g .a),Fibre.hiAp (g .b)⟩
  have k := r 0 Instances.least w.low (diag hi) (fun _ => Tags.cp _) e
    (diag bot) (fun _ => cb) Instances.least.base
  change Instances.basePair (ap (obs (numeral i) 0 hi) bot)
    (ap (obs (numeral j) 0 hi) bot) at k
  rw [computes i 0 (show Closed hi from Tags.cp _) cb,computes j 0 (show Closed hi from Tags.cp _) cb] at k
  have s : loop 1 hi bot = hi := Fibre.hiAp cb
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> try rfl
  all_goals simp [Instances.basePair,s,Instances.different,Ne.symm Instances.different,
    show loop 0 hi bot = bot from rfl] at k

theorem evaluate (v) {x} (h : Closed x) :
    ap (Fibre.run test v) x = ap x (codes.get 0) :=
  eval (finAp finId (constFin _)) h

theorem pairHalves (w : TagsOK W) (p : Instances.Passes W testType test) (r : same W i j) :
    same W (i/2) (j/2) ∧ same W ((i+1)/2) ((j+1)/2) := by
  let z := two (numeral i) (numeral j)
  have g : good z := goodTwo (countClosed _) (countClosed _)
  have q := p (diag bot) (fun _ => cb) z g r (diag step) (fun _ => stepClosed)
    (stepRel w) (diag seed) (fun _ => seedClosed) (seedRel W)
  have e : act (act (act (Fibre.program test (diag bot)) z) (diag step)) (diag seed) =
      two (loop i step seed) (loop j step seed) := by
    funext k
    change ap (ap (ap (Fibre.run test bot) (z k)) step) seed = _
    rw [evaluate _ (g k)]
    cases k <;> exact computes _ 0 stepClosed seedClosed
  rw [e] at q
  have project (k : Nat) (u : ∃ c, W k c) :
      pairRel W (obs (loop i step seed) k bot) (obs (loop j step seed) k bot) := by
    have t := readTag u q
    unfold pairRel
    have h : atTag (two (loop i step seed) (loop j step seed)) k (diag bot) =
        two (obs (loop i step seed) k bot) (obs (loop j step seed) k bot) :=
      funext fun l => by cases l <;> rfl
    rwa [h] at t
  have l := project 1 w.left
  have h := project 2 w.right
  rw [leftHalf,leftHalf] at l
  rw [rightHalf,rightHalf] at h
  exact ⟨l,h⟩

end F17.Halving
