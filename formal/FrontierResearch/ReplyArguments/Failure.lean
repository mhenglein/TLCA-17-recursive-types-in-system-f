import FrontierResearch.ReplyArguments.Operation

/-! No choice of S can restore the disjunction of sufficient tests
for this reply. The lower witness works at every S. -/
namespace F17.ReplyArguments
open Pure.Model
open Tags (ap bot cb cp codes closedAp absD eval constFin finAp closedVal closedAbs)
open Tags.Boundary (finId)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Layered (add name seed large low ΓD Good)
open Layered.Request
open Height (field node see)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
open ReplyRange (const cc kc finConst arg)
open Layered (constant constClosed readAt)
open Tm

open ReplyFinite (pulse active onTag off FiniteUse)
open Tags (point supply miss)

theorem constantBlind (w : D) : Blind (constant w) := by
  intro t f g l ct cf cg cl
  rw [constant,eval (constFin _) ct,eval (constFin _) cf,eval (constFin _) cg,
    eval (constFin _) cl,eval (constFin _) Joins.ci,eval (constFin _) Joins.ci,
    eval (constFin _) cb]

theorem pulseBlind (j) : Blind (pulse j) := by
  intro t f g l ct cf cg cl
  by_cases h : Fits t [Tags.token j]
  · rw [pulse,supply _ _ ct h,active,
      supply _ _ cf (by simp [Fits]),supply _ _ cg (by simp [Fits]),
      supply _ _ cl (by simp [Fits]),supply _ _ Joins.ci (by simp [Fits]),
      supply _ _ Joins.ci (by simp [Fits]),supply _ _ cb (by simp [Fits])]
  rw [pulse,miss _ _ ct h]
  simp only [Tags.apBot]

theorem bottom : ap actual bot = ap ReplyFinite.handler bot :=
  agrees cb (constantBlind bot)

theorem infinite : ¬ FiniteUse actual := by
  rintro ⟨indices,h⟩
  let j := indices.foldr Nat.max 0
  apply ReplyFinite.separates j
  rw [← agrees (q := pulse j) (cp _) (pulseBlind j),← bottom]
  apply h (pulse j) bot (cp _) cb
  intro i p
  have bound : i ≤ j := by
    unfold j
    clear h j
    induction indices with
    | nil => contradiction
    | cons a rest ih =>
      simp only [List.mem_cons] at p
      rcases p with rfl | p
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih p) (Nat.le_max_right _ _)
  rw [off (i := i) (j := j) (by omega),Tags.apBot]

theorem noneOfThree (t : Ty) :
    ¬ (FiniteUse actual ∨ ap actual bot = bot ∨ ReplyGrowth.Bounded t actual) := by
  intro h
  apply ReplyFinite.distinguishes (t := t) (m := ReplyFinite.handler) _ rfl
  rcases h with f | b | ⟨m,c,p,image⟩
  · exact False.elim (infinite f)
  · exact .inr (.inl (bottom.symm.trans b))
  refine .inr (.inr ⟨m,c,p,?_⟩)
  intro w cw pw
  rw [← agrees (constClosed cw) (constantBlind w)]
  exact image _ cw pw

open ReplyGrowth (tags)
theorem witness (t d : Ty) :
    Good (add (name (large t)) (add (name a) (add (name a) (add (name d) seed)))) ΓD tags env ∧
    tags 0 = codes.get 1 ∧
    ¬ (FiniteUse (Tags.val reply tags env) ∨ ap (Tags.val reply tags env) bot = bot ∨
      ReplyGrowth.Bounded t (Tags.val reply tags env)) :=
  ⟨good t d _ _,rfl,noneOfThree t⟩

end F17.ReplyArguments
