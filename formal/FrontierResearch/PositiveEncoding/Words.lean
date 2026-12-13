import FrontierResearch.Continuation.Example
import FrontierResearch.Hidden.Test

/-! An impredicative word reader. Two tests on the *whole* word use equality
at the default tag. Finite rows are used later only on its private body. -/
namespace F17.PositiveEncoding
open Tm F17.Stream Pure.Model Positions
open Tags (ap absD bot cb val eval closedVal closedAp closedAbs constFin finAp point token cp)
open Tags.Boundary (finId)

def endo := Ty.arr (.var 0) (.var 0)
def wordBody := Ty.arr endo (.arr endo endo)
def W := Ty.all wordBody
def channel (q : Ty) := Ty.all (.arr (.arr (.var 0) (.var 1))
  (.arr (.arr (.var 0) q) (.arr (.var 0) (.var 1))))
def K := channel W
def N := Ty.all (.arr (.var 0) (.arr K (.var 0)))

theorem wordBodyOK : Fibre.Body wordBody :=
  .arr (.arr (.var 0) (.var 0)) (.arr (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0)))
theorem wOK : W.ok 0 := by simp [W,wordBody,endo,Ty.ok]
theorem nOK : N.ok 0 := by simp [N,K,channel,W,wordBody,endo,Ty.ok]

theorem constant {a} (v : Ty.ok 0 a) (c : Can) (ρ) :
    holds True a (insertAt 0 c ρ) = holds True a ρ := by
  have e := weaken (two True) a 0 c ρ
  rwa [liftClosed v] at e

/-- The word with i+1 right letters. -/
def word (i : Nat) := absD (fun _ => absD (fun _ => ap (Numerals.numeral (i+1)) bot))
theorem wordClosed (i) : Closed (word i) :=
  closedAbs (constFin _) (fun _ _ => closedAbs (constFin _)
    (fun _ _ => closedAp (Numerals.countClosed _) _))
theorem wordSelf (i) : R W (word i) (word i) := by
  intro j c _ l l' cl cl' _ r r' cr cr' rr x x' cx cx' xx
  have h := Continuation.Example.self (i+1) 0 c (Or.inl rfl)
    r r' cr cr' rr x x' cx cx' xx
  simp only [word,eval (constFin _) ((two True).validLeft j),
    eval (constFin _) ((two True).validRight j),eval (constFin _) cl,eval (constFin _) cl']
  exact h

def start := point (token 0)
def reset := absD (fun _ => start)
def inspect (w : D) := ap (ap (ap (ap w bot) reset) Numerals.step) start

theorem resetClosed : Closed reset := closedAbs (constFin _) (fun _ _ => cp _)
theorem inspectFin {f} (a : Tags.Fin f) : Tags.Fin (fun x => inspect (f x)) :=
  finAp (finAp (finAp (finAp a (constFin _)) (constFin _)) (constFin _)) (constFin _)

theorem inspectEq {x y} (h : R W x y) : inspect x = inspect y := by
  let eq : Can := ⟨Eq,rfl⟩
  exact h false eq (Or.inl rfl) _ _ resetClosed resetClosed
    (fun _ _ _ _ e => congrArg (ap reset) e) _ _ Numerals.stepClosed Numerals.stepClosed
    (fun _ _ _ _ e => congrArg (ap Numerals.step) e) _ _ (cp _) (cp _) rfl

def simple (x : D) := x = bot ∨ ∃ n, x = point (token n)

theorem simpleStep {x} (p : simple x) : simple (ap Numerals.step x) := by
  rcases p with rfl | ⟨n,rfl⟩
  · left
    rw [Numerals.step,eval Numerals.shiftFin cb]
    rfl
  · right
    refine ⟨n+1,?_⟩
    have e := Numerals.advances (n+1)
    rw [Numerals.loop,Numerals.advances n] at e
    exact e

/-- Inspecting a self-related word cannot certify two different lengths.
The default tag admits the candidate of single codes and bottom. -/
theorem simpleInspect {w} (h : R W w w) : simple (inspect w) := by
  let c : Can := ⟨fun x _ => simple x,Or.inl rfl⟩
  have a : Fibre.arrow c.rel c.rel reset reset := by
    intro x y cx _ _
    change simple (ap reset x)
    rw [reset,eval (constFin _) cx]
    exact Or.inr ⟨0,rfl⟩
  have b : Fibre.arrow c.rel c.rel Numerals.step Numerals.step := by
    intro x y _ _ p
    change simple (ap Numerals.step x)
    exact simpleStep p
  exact h false c (Or.inl rfl) _ _ resetClosed resetClosed a
    _ _ Numerals.stepClosed Numerals.stepClosed b start start (cp _) (cp _)
    (show simple (point (token 0)) from Or.inr ⟨0,rfl⟩)

theorem inspectWord (i) : inspect (word i) = point (token (i+1)) := by
  rw [inspect,word,eval (constFin _) cb,eval (constFin _) resetClosed]
  exact (Numerals.computes (i+1) 0 Numerals.stepClosed (cp _)).trans (Numerals.advances _)

/-- One handler for each right word. -/
def accepts (i : Nat) (w : D) := inspect w (token (i+1))
def testFn (i : Nat) (d x : D) : D := fun _ => accepts i (ap d x)
def handler (i : Nat) := absD (fun _ => absD (fun _ => absD (fun d => absD (testFn i d))))

theorem acceptFin (i) {f} (a : Tags.Fin f) (x : D) :
    FiniteAt x (fun u => accepts i (f u)) := inspectFin a x (token (i+1))

theorem testFin (i d) : Tags.Fin (testFn i d) :=
  fun x _ => acceptFin i (finAp (constFin d) finId) x
theorem handlerFin (i) : Tags.Fin (fun d => absD (testFn i d)) :=
  fun x a => acceptFin i (finAp finId (constFin (hull (dom a)))) x

theorem handlerClosed (i) : Closed (handler i) :=
  closedAbs (constFin _) (fun _ _ => closedAbs (constFin _) (fun _ _ =>
    closedAbs (handlerFin _) (fun d _ => closedAbs (testFin _ d) (fun _ _ _ _ _ h => h))))

def send (k tag r d x : D) := ap (ap (ap (ap k tag) r) d) x
theorem accepted {tag r d x} (i) (ct : Closed tag) (cr : Closed r) (cd : Closed d)
    (cx : Closed x) : send (handler i) tag r d x ≠ bot ↔ accepts i (ap d x) := by
  rw [send,handler,eval (constFin _) ct,eval (constFin _) cr,eval (handlerFin _) cd,
    eval (testFin _ _) cx]
  exact ⟨fun h => Classical.byContradiction (fun n => h (funext fun _ =>
    propext ⟨fun b => n b,False.elim⟩)),fun a h => show bot .ground from
      h ▸ (show testFn i d x .ground from a)⟩

abbrev KAt (c : Can) := holds True K (insertAt 0 c σ)
theorem handlerSelf (i) : KAt bit (handler i) (handler i) := by
  intro j c _ r r' cr cr' _ d d' cd cd' dd x y cx cy xy
  have w : holds True W (insertAt 0 c (insertAt 0 bit σ)) (ap d x) (ap d' y) :=
    dd _ _ cx cy xy
  rw [constant wOK,constant wOK] at w
  have flip {a b : Prop} (p : ¬a ↔ ¬b) : a ↔ b := by
    simpa only [Classical.not_not] using not_congr p
  change send (handler i) _ r d x = bot ↔ send (handler i) _ r' d' y = bot
  apply flip
  change send (handler i) ((two True).left j) r d x ≠ bot ↔
    send (handler i) ((two True).right j) r' d' y ≠ bot
  rw [accepted i ((two True).validLeft j) cr cd cx,accepted i ((two True).validRight j) cr' cd' cy]
  unfold accepts
  rw [inspectEq w]

end F17.PositiveEncoding
