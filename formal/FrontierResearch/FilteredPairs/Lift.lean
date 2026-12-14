import FrontierResearch.FilteredPairs.Typing

namespace F17.Layered.PairLaw.Filtered
open Pure.Model
open Tags (Can Assignment codes ap bot cb cp)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Cofinal (total)

def lifted (j i : Nat) (p : Can) := if i = j+2 then total else p

theorem relax {i j p x} (hx : Can.holds p x) : (lifted j i p).holds x := by
  unfold lifted
  split
  · trivial
  exact hx

theorem liftChoice {c t i p e q} (hc : Has 0 [] c (.arr (P N) N)) (j)
    (h : policy c t i p e q) :
    allow c j t i p e (lifted j i p) p q := by
  refine ⟨⟨h.1,?_,?_⟩,?_⟩
  · rcases h.2.1 with z|⟨k,eq,m,d,r,f⟩
    · exact .inl z
    exact .inr ⟨k,eq,m,d,r,fun w ne => ⟨Can.base _,p.base,f w ne⟩⟩
  · intro eq
    rcases h.2.2 eq with ⟨rfl,rfl,v⟩|⟨k,u⟩
    · exact .inl ⟨rfl,rfl,relax (lowerInput hc),lowerInput hc,v⟩
    exact .inr ⟨k,Can.base _,p.base,u⟩
  · intro eq
    rcases h.2.1 with z|⟨k,_,_,d,_⟩
    · omega
    exact ⟨if_pos eq,d⟩

/-- Every old test of a reader lifts, using the original pair. -/
theorem readerBack {c j σ π δ μ ν x y} (hc : Has 0 [] c (.arr (P N) N))
    (h : holds c j (P a) σ π δ μ ν x y) :
    PairLaw.holds (policy c) (P a) σ π δ x y := by
  intro t ot i p e q w z cz pz ez v cv qv
  exact h t ot i p e _ _ q (liftChoice hc j w) z cz pz ez (relax pz) pz v cv qv

/-- At every type choice in the second interpretation the filtered
relation is available to the old iterator. Reader responses carry
the two additional lower tests because they hold even at All,All. -/
theorem iter {c j σ π δ μ ν x y} (hc : Has 0 [] c (.arr (P N) N))
    (h : PairLaw.holds (policy c) (FiniteSpecialisation.Joint.K a) σ π δ x y) :
    holds c j (FiniteSpecialisation.Joint.K a) σ π δ μ ν x y := by
  intro t ot i p e b d q w f cf pf ef _ _ g cg fg u cu pu eu bu du v cv uv
  refine h t ot i p e (filterPair b d q) w.1 f cf pf ef g cg ?_ u cu pu eu v cv ?_
  · intro z cz pz ez l cl hl
    exact fg z cz pz ez hl.1 hl.2.1 l cl hl.2.2
  intro s os k r a' z ok x cx rx ax y cy pxy
  refine ⟨bu k trivial total x cx trivial,
    du k total total (fun _ => rfl) x cx trivial trivial,?_⟩
  exact uv s os k r a' _ _ z (liftChoice hc j ok) x cx rx ax (relax rx) rx y cy pxy

end F17.Layered.PairLaw.Filtered
