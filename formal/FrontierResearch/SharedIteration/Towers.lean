import FrontierResearch.SharedIteration.Example
import FrontierResearch.PolymorphicMatching.MixedBoundary

/-! An iterator already prevents a bound on the actual repeated diagonal.
Use just the Boolean first projection and count the number of steps. -/
namespace F17.SharedIteration
open Tm Pure.Model Tags Height F17.Stream
open Tags.Boundary (finId)
open Paths.Descent (B F first firstAt firstClosed diag selected stage closedStages)
open Paths.Mixed.Boundary (tower heights strict)
open FiniteSpecialisation (a)

def Iter (t : Ty) :=
  Ty.all (.arr (FiniteSpecialisation.Binary.K a) (.arr (t.liftAt 0) a))
def call (r : Tm) := app (inst r a) (var 1)
def Law (t : Ty) (c r : Tm) :=
  Conv (app (call r) (app c (var 0)))
    (app (app (inst (var 1) t) (call r)) (var 0))

-- At the hidden type X, use p true : X in the recursive argument.
def next (r p : D) := node (ap r (ap p first))
def ask (r : D) := absD (next r)
def tick := absD fun _ => absD ask

theorem nodeFin : Tags.Fin node := Halving.packFin (constFin _) finId
theorem nextFin (r) : Tags.Fin (next r) :=
  Halving.packFin (constFin _) (finAp (constFin r) (finAp finId (constFin first)))
theorem askFin : Tags.Fin ask :=
  fun x b => Halving.packFin (constFin Fibre.hi)
    (finAp finId (constFin (ap (hull (dom b)) first))) x (cod b)
theorem closedTick : Closed tick :=
  closedAbs (constFin _) fun _ _ => closedAbs askFin fun _ h =>
    closedAbs (nextFin _) fun _ _ => Halving.packClosed (cp _) (closedAp h _)
theorem fire {t r p} (h : Closed t) (k : Closed r) (v : Closed p) :
    ap (ap (ap tick t) r) p = node (ap r (ap p first)) := by
  rw [tick,eval (constFin _) h,eval askFin k,ask,eval (nextFin _) v]
  rfl

variable {z : Codes} {W : World}

theorem firstOK (σ) : holds z W B σ first := by
  intro i _ s x h v y k _
  rwa [firstAt (z.valid i) h k]

def count (r : Tm) := ap (ap (Raw.value r) bot) tick

theorem finiteCount {t r x} (hr : Has 0 [] r (Iter t))
    (w : W 0) (cx : Closed x) (p : holds z W t initial x) :
    heights.holds (ap (count r) x) := by
  have typed := fundamental (z := z) (W := W) (σ := initial) hr w Raw.valid Raw.valid
    (fun _ => ⟨0,w,z.zero.symm⟩) (by intro i u e; simp at e)
  have get := typed 0 w heights
  rw [z.zero] at get
  apply get tick closedTick _ x cx
  · rw [weaken]; exact p
  intro i _ s f hf v q hq m
  rw [fire (z.valid i) hf hq]
  have out : heights.holds (ap f (ap q first)) :=
    v _ (closedAp hq _) (m first firstClosed (firstOK _))
  obtain ⟨j,h⟩ := out
  exact ⟨j+1,congrArg node h⟩

theorem expose {t c r p} (hc : Has 0 [] c (.arr (F t) t)) (hr : Has 0 [] r (Iter t))
    (law : Law t c r) (hp : Closed p) :
    ap (count r) (ap (Raw.value c) p) = node (ap (count r) (ap p first)) := by
  have eq := sound law Raw.valid ((Raw.valid.pushD closedTick).pushD hp)
  unfold call at eq
  simp only [val,Raw.ignore hr,Raw.ignore hc] at eq
  exact eq.trans (fire (closedTag t Raw.valid)
    (closedAp (closedAp (closedVal r Raw.valid Raw.valid) _) _) hp)

theorem lower {t c r} (hc : Has 0 [] c (.arr (F t) t)) (hr : Has 0 [] r (Iter t))
    (law : Law t c r) (i) : sub (tower i) (ap (count r) (stage (Raw.value c) i)) := by
  induction i with
  | zero => exact fun _ h => False.elim h
  | succ i ih =>
    rw [stage,Paths.Descent.grow,expose hc hr law (Paths.Descent.diagClosed _),
      selected (closedStages (show Closed (Raw.value c) from closedVal c Raw.valid Raw.valid) i),tower]
    exact fun _ h => nodeFin.mono ih h

theorem noBound {t c r x} (hc : Has 0 [] c (.arr (F t) t)) (hr : Has 0 [] r (Iter t))
    (law : Law t c r) (w : W 0) (cx : Closed x) (m : holds z W t initial x)
    (u : ∀ i, sub (stage (Raw.value c) i) x) : False := by
  obtain ⟨i,h⟩ := finiteCount hr w cx m
  have p := (lower hc hr law (i+1)).trans ((sub.refl _).app (u (i+1)))
  rw [h] at p
  exact strict i p

theorem stages {t c} (hc : Has 0 [] c (.arr (F t) t)) (w : W 0) (i) :
    holds z W t initial (stage (Raw.value c) i) := by
  induction i with
  | zero => exact basic _ _ _ _
  | succ i ih =>
    have u := fundamental (z := z) (W := W) (σ := initial) hc w Raw.valid Raw.valid
      (fun _ => ⟨0,w,z.zero.symm⟩) (by intro j v e; simp at e)
    apply u _ (Paths.Descent.diagClosed _)
    intro b k m
    rw [diag,eval (Paths.Descent.inside _) k]
    have h := closedStages (closedVal c Raw.valid Raw.valid) i
    have b0 := m 0 w (interp z W t initial)
    rw [z.zero] at b0
    exact b0 _ h ih _ h ih

open FiniteSpecialisation.Binary (N make runI decode)

theorem separated (k : Nat) :
    stage (Raw.value make) (k+1) ≠ stage (Raw.value make) k := by
  intro e
  have hc : Has 0 [] make (.arr (F N) N) := FiniteSpecialisation.Binary.types.1
  have hr : Has 0 [] runI (Iter N) := FiniteSpecialisation.Binary.types.2.2
  have h (i : Nat) : stage (Raw.value make) (k+i) = stage (Raw.value make) k := by
    induction i with
    | zero => rfl
    | succ i ih => rw [← Nat.add_assoc,stage,ih]; exact e
  apply noBound hc hr FiniteSpecialisation.Binary.iterateLaw (z := codes) (W := allTags)
    trivial (closedStages (show Closed (Raw.value make) from closedVal make Raw.valid Raw.valid) k)
    (stages hc trivial k)
  intro i
  have le := Paths.Descent.later (Raw.value make) (Nat.le_add_left i k)
  rwa [h i] at le

/-- One closed constructor, its fixed two projections, and its actual stages.
This does not assert the Mendler law with the map back into N. -/
theorem exampleStages (z : Codes) (W : World) (w : W 0) :
    BooleanPairing.Pair 0 N (BooleanPairing.pack N make)
      (BooleanPairing.proj N decode 1) (BooleanPairing.proj N decode 0) ∧
    Has 0 [] runI (Iter N) ∧ Law N make runI ∧
    (∀ i, Closed (stage (Raw.value make) i) ∧ holds z W N initial (stage (Raw.value make) i)) ∧
    ¬ ∃ x, Closed x ∧ holds z W N initial x ∧ ∀ i, sub (stage (Raw.value make) i) x := by
  have hc : Has 0 [] make (.arr (F N) N) := FiniteSpecialisation.Binary.types.1
  have hr : Has 0 [] runI (Iter N) := FiniteSpecialisation.Binary.types.2.2
  have law : Law N make runI := FiniteSpecialisation.Binary.iterateLaw
  refine ⟨FiniteSpecialisation.Binary.shared,hr,law,
    fun i => ⟨closedStages (closedVal make Raw.valid Raw.valid) i,stages hc w i⟩,?_⟩
  rintro ⟨x,h,m,u⟩
  exact noBound hc hr law w h m u

end F17.SharedIteration
