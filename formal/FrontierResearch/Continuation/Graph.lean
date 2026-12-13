import FrontierResearch.Continuation.Response

/-! Use three of the six places. Place a activates an implication.
Testing the inner binder with equality compares the answers in b and c,
before choosing any tests that mention the actual callback. -/
namespace F17.Continuation
open Pure.Model F17.Stream
open Tags (ap bot cb codes)
open Positions (big bigClosed)
open Six (Simple row diag act good eq5)

def guarded (r : Fibre.Rel) : Six.Can where
  holds x := x .a ≠ bot → r (x .b) (x .c)
  base l := False.elim (l rfl)

def calls (k : D) := row big k ident ident ident ident
theorem callsGood {k} (c : Closed k) : good (calls k) := by
  intro j
  cases j <;> first | exact bigClosed | exact c | exact identClosed

theorem eqAt {b} (p : Simple b) {P u i} (cu : good u) (r : many P (.all b) u)
    (a : test P i eq5) : slice (u .b) i = slice (u .c) i := by
  have m := r i eq5 a
  rw [show Six.extendAt 0 eq5 Six.equality = Six.equality by
    funext j; cases j <;> rfl] at m
  exact ((p.equalityTest _ (Six.goodAct cu _)).mp m) .b .c (by decide) (by decide)

variable {b : Ty} {z s h} (q : Case (wrap (.all b)) (wrap (.all b)) z s h)
include q

/-- The input to this lemma may compare three different predecessors. -/
theorem extract {P r i k} (ck : Closed k) (a : test P i (guarded r))
    {u : Six.Row} (cu : good u) (w : many P (wrap (.all b)) u)
    (pass : ∀ d, good d → many P (.all b) d → r (ap k (d .b)) (d .c)) :
    r (ap (slice (step s (u .b)) i) k) (sample (step s (u .c)) i) := by
  have g := runSix q.step P u cu w
  refine (atWrap _ _ _).mp g i (guarded r) a (calls k) (callsGood ck) ?_ (response q _ _)
  intro d cd v _
  change r (ap k (d .b)) (ap ident (d .c))
  rw [identAp (cd _)]
  exact pass d cd v

def agrees (x y : D) := slice x 0 = slice y 0

/-- At a zero test all three inputs return bottom. At a private test
the first input returns bottom, so the guard on that test is inactive. -/
theorem fixed (p : Simple b) {x y} (cx : Closed x) (cy : Closed y)
    (ox : slice x 0 = bot) (oy : slice y 0 = bot) {i} (hi : i ≤ 1) :
    agrees (sample (step s x) i) (sample (step s y) i) := by
  let u := row bot x y bot bot bot
  let P := fun c => c = guarded agrees
  have cu : good u := by intro j; cases j <;> first | exact cb | exact cx | exact cy
  have hu : many P (wrap (.all b)) u := by
    intro j c a
    rcases a with rfl|⟨rfl,e⟩
    · have f : act u (diag (codes.get 0)) = diag bot := by
        funext l
        cases l <;> first | exact ox | exact oy | exact Tags.apBot _
      rw [f]
      exact Six.basic _ _ _
    · change c = guarded agrees at e
      subst c
      intro d _ _ ne
      exact False.elim (ne (by change ap (ap bot _) _ = bot; rw [Tags.apBot,Tags.apBot]))
  apply extract q identClosed (every (P := P) hi (show P (guarded agrees) from rfl)) cu hu
  intro d cd w
  rw [identAp (cd _)]
  exact eqAt p cd w (Or.inl rfl)

def Same (x y : D) := ∀ j, j ≤ 1 → slice x j = slice y j

def graph (k : D) (x y : D) :=
  ∃ u, Closed u ∧ x = ap k u ∧ Same u y

/-- Only the two tested observations of the representative are fixed.
The representative itself may depend on the callback. -/
theorem represent (p : Simple b) {x} (v : ValidAt (wrap (.all b)) x)
    {i} (hi : i ≤ 1) {k} (ck : Closed k) :
    graph k (ap (slice (step s x) i) k) (sample (step s x) i) := by
  let P := fun c => c = guarded (graph k) ∨ c = eq5
  have a : test P i (guarded (graph k)) := every hi (Or.inl rfl)
  apply extract q ck a (fun _ => v.closed) (v.six P)
  intro d cd r
  exact ⟨d .b,cd .b,rfl,fun _ l => eqAt p cd r (every l (Or.inr rfl))⟩

end F17.Continuation
