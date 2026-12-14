import FrontierResearch.ReplyFinite.Pointwise

/-! The new sample agrees with the previous one at every constant.
The admissible reason for inequality can vary with the environment. -/
namespace F17.ReplyFinite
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

open Layered (constant constClosed readAt)

theorem constants {w} (cw : Closed w) :
    ap handler (constant w) = ap ReplyGrowth.handler (constant w) := by
  apply ReplyRange.pointwise (closedAp closed _) (closedAp ReplyGrowth.closed _)
  intro x cx
  rw [applyAt (constClosed cw) cx,ReplyGrowth.applyAt (constClosed cw) cx,
    readAt cw,root,Diagonal.grow]
  apply congrArg node
  apply Tags.absEq
  intro t ct
  change ReplyRange.const (branch (constant w) x t) = ReplyRange.const (ap w x)
  rw [branch,constant,eval (constFin _) ct,eval (constFin _) Joins.ci,
    eval (constFin _) Joins.ci,eval (constFin _) cb]

theorem distinguishes {m t}
    (h : FiniteUse m ∨ ap m bot = bot ∨ ReplyGrowth.Bounded t m) : m ≠ handler := by
  rintro rfl
  rcases h with f | u
  · exact unbounded f
  apply ReplyGrowth.different (m := ReplyGrowth.handler) (t := t) _ rfl
  rcases u with e | ⟨b,c,p,image⟩
  · have e' : ap handler bot = ap ReplyGrowth.handler bot := constants cb
    exact .inl (e'.symm.trans e)
  refine .inr ⟨b,c,p,?_⟩
  intro w cw pw
  rw [← constants cw]
  exact image _ cw pw

def combined {m} (h : Has 4 ΓD m (H a)) (f : Ty → Ty)
    (fresh : ∀ d, d ≠ large (f d))
    (p : ∀ {d B Z ζ s}, Good (add (name (large (f d)))
      (add (name Z) (add (name B) (add (name d) seed)))) ΓD ζ s →
      ζ 0 = codes.get 1 →
      FiniteUse (Tags.val m ζ s) ∨ ap (Tags.val m ζ s) bot = bot ∨
        ReplyGrowth.Bounded (f d) (Tags.val m ζ s)) : Test m where
  sample := sample
  typed := h
  target := f
  fresh := fresh
  different := fun v hit => distinguishes (p v hit)

theorem pointwiseAtLarger {r} (hr : Has 0 [] r (RType N)) :
    ¬ Algebra.Law N ReplyRange.ctor r := by
  let c := ReplyGrowth.fixedMap ReplyFunctions.pointwise
  exact noRule (f := P a)
    (combined c.typed c.target c.fresh (fun v e => .inr (c.check v e))) hr

-- When S is A itself, D cannot even have the same predicate as A.
theorem unequal (d) : name d ≠ name (large d) := by
  intro e
  have f : Tags.Fin (ap Joins.identity) := finAp (constFin _) finId
  apply Layered.noSplit (t := d) Joins.ci f (fun _ _ => closedAp Joins.ci _)
  · intro x cx px
    rw [Joins.identity,eval finId cx,e]
    exact px
  · intro x cx px
    rw [Joins.identity,eval finId cx,← e]
    exact px
  intro x cx
  rw [Joins.identity,eval finId cx,eval finId cx]

end F17.ReplyFinite
