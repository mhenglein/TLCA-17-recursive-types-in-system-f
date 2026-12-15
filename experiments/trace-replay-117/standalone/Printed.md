# Test the statements and the worked example

[Argument](../../../notes/direct-word-proof.md) · [Audit](Audit.md) · [Source convention](../../../research/problem.md)

`transfer` takes only scope for the target, both closed typings, open conversion and a source word. It constructs the recorded execution internally. `noMendler` expands the open equation under one new type variable and two new term variables. The example distinguishes extending a word from increasing a letter. Both I and Z(I) have inhabitants. `direction` applies `transfer` to the wrong-way composite and computes a contradiction using only the two possible words at I.

````lean
import RuleTyping

namespace TLCA17
open F17 F17.Tm F17.CarrierAmplification.Continuation
open Cut17.Numbered.Shadow

/-- The transfer lemma as used in the mathematical argument. The closed
    typings already specify the source. No traversal is a hypothesis. -/
theorem transfer {u v : Ty} {e d : Tm} (target : v.ok 0)
    (enc : Has 0 [] e (.arr u v)) (dec : Has 0 [] d (.arr v u))
    (law : Conv (app d (app e (var 0))) (var 0))
    {w : List Nat} (word : Written u w) : ∃ a, Written v a ∧ w ≤ a :=
  transferAll (fromEquation target enc dec law) word

/-- Expand the open equation, including all weakenings. At the call
    site the result type is 0, the step is 1 and the input is 0. -/
theorem noMendler {n Γ s c r} (ok : Ty.ok n s) (wf : Open.wellFormed n Γ)
    (introTy : Has n Γ c (.arr (Z s) s))
    (recTy : Has n Γ r (Interaction.recursion s (Z (.var 0)))) :
    let carrier := s.liftAt 0
    let intro := ((c.liftTy 0).liftAt 0).liftAt 0
    let recursor := ((r.liftTy 0).liftAt 0).liftAt 0
    let call := app (inst recursor (.var 0)) (var 1)
    let atS := inst (var 1) carrier
    ¬ Conv (app call (app intro (var 0)))
      (app (app (app atS (inst ident carrier)) call) (var 0)) :=
  Open.noLaw ok wf introTy recTy

namespace Example

def I : Ty := .all (.arr (.var 0) (.var 0))

theorem one : Written I [1] := .single (x:=⟨I,0⟩) (.one .first)
theorem nested : Written (Z I) [1,1] := grow (by simp [I,Ty.ok]) one

private theorem child {k d} (h : Domain I k d) : d = Ty.var 0 := by
  cases h with
  | all e =>
    cases e with
    | here => rfl
    | arr e => cases e

private theorem inherited {x d i} (h : InScope x d i) (e : x.ty = I) : d = Ty.var 0 := by
  induction h with
  | fresh f _ => exact child (e ▸ f)
  | pass _ f ih => rw [ih] at f; cases f

private theorem height {x n} (h : Tall x n) (e : x.ty = I) : n = 1 := by
  induction h with
  | one => rfl
  | same f _ ih => cases f; exact ih e
  | down f _ _ =>
    cases f with
    | share a b _ _ => rw [inherited a e] at b; cases b

private theorem owned {x d} (h : Owns x d) (e : x.ty = I) : d = Ty.var 0 := by
  induction h with
  | child f _ => dsimp only at e; rw [e] at f; exact child f
  | same f _ ih => cases f; exact ih e

private theorem unitWords {d w} (h : Written d w) :
    (d = I → w = [] ∨ w = [1]) ∧ (d = .var 0 → w = []) := by
  induction h with
  | empty => exact ⟨fun _ => .inl rfl, fun _ => rfl⟩
  | inside f g ih =>
    cases f with
    | self => exact ih
    | step a sub =>
      constructor
      · intro e
        rw [e] at a
        have eq := child a
        rw [eq] at sub
        cases sub with
        | self => exact .inl (ih.2 rfl)
        | step b _ => cases b
      · intro e; rw [e] at a; cases a
  | single len =>
    refine ⟨fun e => .inr (by rw [height len e]), ?_⟩
    intro e; have b := len.bind; rw [e] at b; cases b
  | join len own _ ih =>
    refine ⟨fun e => .inr (by rw [ih.2 (owned own e), height len e]; rfl), ?_⟩
    intro e; have b := len.bind; rw [e] at b; cases b

theorem only {w} (h : Written I w) : w = [] ∨ w = [1] := (unitWords h).1 rfl

theorem fails : ¬ Written I [1,1] := by
  intro h
  rcases only h with a|a <;> cases a

-- ∀X.(∀Y.(X→Y)→Y)→X
def inner : Ty := .all (.arr (.arr (.var 1) (.var 0)) (.var 0))
def outer : Ty := .all (.arr inner (.var 0))

theorem vertical : Written outer [2] := by
  have a : InScope ⟨outer,0⟩ inner 0 := .fresh (.all .here) rfl
  have h : Vertical ⟨outer,0⟩ ⟨inner,0⟩ :=
    .share a (.all .here) (.inl rfl) ⟨0, rfl, .inr rfl⟩
  exact .single (.down h (.one .first))

-- Both types have closed inhabitants. The same two programs give a
-- left inverse with source I, but cannot give one with source Z(I).
open Exercise
theorem direction :
    Has 0 [] ident I ∧ Has 0 [] (app (send I) ident) (Z I) ∧
    Has 0 [] (send I) (.arr I (Z I)) ∧ Has 0 [] (run I) (.arr (Z I) I) ∧
    Conv (app (run I) (app (send I) (var 0))) (var 0) ∧
    ¬ Conv (app (send I) (app (run I) (var 0))) (var 0) := by
  have ty : Has 0 [] ident I := .gen (.lam (Nat.zero_lt_succ _) (.var rfl))
  have ok : I.ok 0 := by simp [I,Ty.ok]
  obtain ⟨sendTy,runTy,law⟩ := Exercise.reverse ok
  refine ⟨ty,.app sendTy ty,sendTy,runTy,law,?_⟩
  intro back
  obtain ⟨v,written,le⟩ := transfer ok runTy sendTy back nested
  rcases only written with rfl|rfl <;> exact absurd le (by decide)

end Example
end TLCA17
````
