import FrontierResearch.Positions.Bound
import FrontierResearch.PositiveEncoding.Words

/-! A consequence of the finite rows of C022. Allow extra term variables,
including one of type P(O). A split endomorphism at the stated types must
preserve bottom when these variables denote bottom. For the application
only a case operation with the carrier itself as answer is needed. -/
namespace F17.ChildTransform
open Pure.Model F17.Stream Positions Tm PositiveEncoding
open Tags (bot cb ap closedAp closedVal)
open Continuation (identAp identClosed)

/-- Interpret any ambient term context at bottom, even an uninhabited one. -/
theorem atBottom {Γ m t} (h : Has 0 Γ m t) (extra) :
    holds extra t σ (Raw.value m) (Raw.value m) :=
  Positions.typing h Raw.valid Raw.valid Raw.valid Raw.valid
    (fun _ => (two extra).defaultTag _) (fun _ _ _ => basic _ _ _)

theorem mono {x y : D} (h : Square.subsetD x y) (f) :
    Square.subsetD (ap f x) (ap f y) := by
  rintro _ ⟨us,v,m⟩
  exact ⟨us,v,fun t a => h t (m t a)⟩

def Reflects (t : Ty) (s : Tm) :=
  ∀ x y, Closed x → Closed y →
    R t (ap (Raw.value s) x) (ap (Raw.value s) y) → R t x y

/-- Reflection alone suffices. No definable decoder is needed here. -/
theorem strictOfReflects {Γ t s} (p : Fibre.Body t) (a : Returning.endsAt 0 t = true)
    (hs : Has 0 Γ s (.arr (.all t) (.all t))) (rev : Reflects (.all t) s) :
    ap (Raw.value s) bot = bot := by
  have self (k) : R t (orbit s k) (orbit s k) := by
    induction k with
    | zero => exact basic _ _ _
    | succ k ih =>
      apply readPair
      apply atBottom hs True _ _ (closedMask (good s k)) (closedMask (good s k))
      exact combine p (safe a _ _) (by rw [back]; exact ih)
  have down {i j} (r : R t (orbit s (i+1)) (orbit s (j+1))) :
      R t (orbit s i) (orbit s j) := by
    have h := rev _ _ (closedMask (good s i)) (closedMask (good s j))
      (combine p (atBottom hs False _ _ (closedMask (good s i)) (closedMask (good s j))
        (safe a _ _)) r)
    have e := readPair h
    rwa [back,back] at e
  have descend (i j) (lt : i < j) (r : R t (orbit s i) (orbit s j)) :
      ap (Raw.value s) bot = bot := by
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => exact False.elim (Nat.lt_irrefl _ lt)
      | succ j =>
        have z : ap (Raw.value s) (mask (orbit s j)) = bot :=
          detect (closedAp (closedVal _ Raw.valid Raw.valid) _) (empty p (good s (j+1)) r)
        have h := mono (show Square.subsetD bot (mask (orbit s j)) from
          fun _ v => False.elim v) (Raw.value s)
        rw [z] at h
        exact funext fun _ => propext ⟨h _,False.elim⟩
    | succ i ih =>
      cases j with
      | zero => exact False.elim (Nat.not_lt_zero _ lt)
      | succ j => exact ih j (Nat.lt_of_succ_lt_succ lt) (down r)
  obtain ⟨i,j,lt,e⟩ := Fibre.repeatRow (few p) (orbit s)
  exact descend i j lt (by rw [e]; exact self j)

def raise : Nat → Tm → Tm
  | 0, m => m
  | k+1, m => (raise k m).liftAt 0

theorem raised (m x ρ) : Tags.val (m.liftAt 0) Raw.empty (push x ρ) =
    Tags.val m Raw.empty ρ := by
  rw [← insert_zero, Tags.upTm]

def chooseSelf (n : Ty) := Ty.arr n (.arr (.arr n n) (.arr n n))

/-- The contexts for the two raw equations are [a,f] ++ Γ and
[a,w,f] ++ Γ respectively. The answer type is n, not the cell E. -/
structure Cases (Γ : List Ty) (n : Ty) (z s h : Tm) : Prop where
  zero : Has 0 Γ z n
  step : Has 0 Γ s (.arr n n)
  choose : Has 0 Γ h (chooseSelf n)
  first : Conv (app (app (app (raise 2 h) (var 0)) (var 1)) (raise 2 z)) (var 0)
  next : Conv (app (app (app (raise 3 h) (var 0)) (var 2)) (app (raise 3 s) (var 1)))
    (app (var 2) (var 1))

variable {Γ : List Ty} {n : Ty} {z s h : Tm}

theorem lower {a f} (q : Cases Γ n z s h) (ca : Closed a) (cf : Closed f) :
    ap (ap (ap (Raw.value h) a) f) (Raw.value z) = a := by
  have e := Tags.sound q.first Raw.valid ((Raw.valid.pushD cf).pushD ca)
  simp only [raise,Tags.val,raised] at e
  exact e

theorem higher {a f w} (q : Cases Γ n z s h) (ca : Closed a) (cf : Closed f)
    (cw : Closed w) : ap (ap (ap (Raw.value h) a) f) (ap (Raw.value s) w) = ap f w := by
  have e := Tags.sound q.next Raw.valid (((Raw.valid.pushD cf).pushD cw).pushD ca)
  simp only [raise,Tags.val,raised] at e
  exact e

theorem casesReflect (q : Cases Γ n z s h) : Reflects n s := by
  intro x y cx cy r
  have id : R (.arr n n) Continuation.ident Continuation.ident := by
    intro x y cx cy v
    rwa [identAp cx,identAp cy]
  have cs : Closed (Raw.value s) := closedVal _ Raw.valid Raw.valid
  have a := atBottom q.choose True _ _ cb cb (basic _ _ _)
    _ _ identClosed identClosed id _ _ (closedAp cs _) (closedAp cs _) r
  rwa [higher q cb identClosed cx,higher q cb identClosed cy,identAp cx,identAp cy] at a

theorem noCases {t} (p : Fibre.Body t) (a : Returning.endsAt 0 t = true) :
    ¬ Cases Γ (.all t) z s h := by
  intro q
  have eq := strictOfReflects p a q.step (casesReflect q)
  have sub := mono (show Square.subsetD (ap (Raw.value s) bot) (Raw.value z) from by
    rw [eq]; exact fun _ e => False.elim e) (ap (ap (Raw.value h) bot) big)
  rw [higher q cb bigClosed cb,lower q cb bigClosed,bigAp] at sub
  exact sub .ground trivial

theorem noWordCases : ¬ Cases Γ W z s h :=
  noCases wordBodyOK rfl

end F17.ChildTransform
