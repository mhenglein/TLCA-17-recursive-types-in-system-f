import FrontierResearch.ReplyArguments.Separate

/-! A quantifier check for every typed reply of the same constructor.
Choose the sample first. One earlier description must then work for
all private descriptions that avoid the direct call. -/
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

def Copies (m : Tm) (sample : Layered.Sample) (d t : Ty) : Prop :=
  ∃ B Z ζ s,
    Good (add (name (large t)) (add (name Z) (add (name B) (add (name d) seed)))) ΓD ζ s ∧
    ζ 0 = codes.get 1 ∧ Tags.val m ζ s = sample.value

theorem necessary {m r f}
    (ht : Has 4 ΓD m (H a)) (hr : Has 0 [] r (Interaction.recursion N f))
    (law : Algebra.Law N (ctor m) r) (sample : Layered.Sample) :
    ∃ d, ∀ t, d ≠ large t → Copies m sample d t := by
  apply Classical.byContradiction
  intro no
  have pick (d) : ∃ t, d ≠ large t ∧ ¬ Copies m sample d t := by
    apply Classical.byContradiction
    intro h
    apply no
    refine ⟨d,?_⟩
    intro t ne
    exact Classical.byContradiction (fun k => h ⟨t,ne,k⟩)
  let test : Test m := {
    sample := sample
    typed := ht
    target := fun d => Classical.choose (pick d)
    fresh := fun d => (Classical.choose_spec (pick d)).1
    different := by
      intro d B Z ζ s v hit eq
      exact (Classical.choose_spec (pick d)).2 ⟨B,Z,ζ,s,v,hit,eq⟩ }
  exact noRule test hr law

/-- The three-way disjunction always has a counterexample at a hit,
yet this reply cannot copy the sample there. -/
theorem gap (d t) :
    (∃ B Z ζ s, Good (add (name (large t)) (add (name Z) (add (name B) (add (name d) seed))))
      ΓD ζ s ∧ ζ 0 = codes.get 1 ∧
      ¬ (ReplyFinite.FiniteUse (Tags.val reply ζ s) ∨ ap (Tags.val reply ζ s) bot = bot ∨
        ReplyGrowth.Bounded t (Tags.val reply ζ s))) ∧
    ¬ Copies reply ReplyFinite.sample d t := by
  refine ⟨⟨a,a,ReplyGrowth.tags,env,witness t d⟩,?_⟩
  rintro ⟨B,Z,ζ,s,_,hit,eq⟩
  exact different hit s eq

theorem excludesAgain {r} (hr : Has 0 [] r (RType N)) : ¬ Algebra.Law N make r := by
  intro law
  obtain ⟨d,h⟩ := necessary (f := P a) typed hr law ReplyFinite.sample
  exact (gap d d).2 (h d (Layered.notLarge d))

end F17.ReplyArguments
