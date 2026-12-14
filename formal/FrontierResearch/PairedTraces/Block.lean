import FrontierResearch.PairedTraces.Spine

/-! Two incompatible requests cannot occur together anywhere
on the output spine of a trace for this source. -/
namespace F17.PairedTraces
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost

variable {A B J K R S : Type} [Cost R] [Cost S]
open TraceRelabeling (imp Node leaf forest Link nextNode endAt ask start skip input output)
variable {w v : Web}
open MarkedObservations (member fitsMembers wants)
open ExactResources (fits fitsOne fitsEmpty fitsAt provides provided present offer presented offerSupport
  supports presentSupports supplyOf)

open TraceRelabeling (tm ty tmSlot tySlot size bottom require)

variable (k : Nat)

noncomputable def request (i : Nat) (z a : Node) := ask forest (require forest (single i) z) a

def hasBoth (q p r : Node) :=
  ∃ z, Down q z ∧ member p (tmSlot.arg z) ∧ member r (tmSlot.arg z)

theorem mustCompare {q a b z t i j}
    (h : validAt k q) (v : hasBoth q (request i z a) (request j t b))
    (m : i ≠ k ∨ j ≠ k) : (oneLabel k).term a b := by
  obtain ⟨r,w,x,y⟩ := v
  have o := (clique k (descend k h w)).1 _ x _ y
  rw [request,request,ask,ask,(oneLabel k).arrow,onSingles] at o
  exact o (mismatch k m _ _)

theorem validTrace {e d q p} (s : validAt k p) (h : trace forest e d p q) : validAt k q :=
  fun v => s ((compare (oneLabel k) h h).mpr v)

theorem impossible {e d q p a b z t i j} (s : validAt k p) (v : hasBoth q (request i z a)
    (request j t b)) (m : i ≠ k ∨ j ≠ k) (r : ¬ (oneLabel k).term a b) :
    ¬ trace forest e d p q :=
  fun h => r (mustCompare k (validTrace k s h) v m)

theorem noLeaf {e d q p b z t i j} {u : Nat} (l : u ≠ k) (x : Node) (y r : Nat)
    (v : hasBoth q (request i z (leaf r)) (request j t b)) (m : i ≠ k ∨ j ≠ k) :
    ¬ trace forest e d (nextNode forest (single k) (single u) x (leaf y) p) q :=
  impossible k (node k l x p y) v m (rejectsLeaf k r _)

theorem uniformWrap {e d q p a b z t i j c f b'} (s : validAt k p) (r : Nat)
    (v : hasBoth q (request i z a) (request j t b)) (m : i ≠ k ∨ j ≠ k)
    (x : trace forest c f (leaf r) a) (y : trace forest c f b' b) :
    ¬ trace forest e d p q :=
  impossible k s v m (fun l => rejectsLeaf k r _ ((compare (oneLabel k) x y).mpr l))

theorem two (a b last : Node) : hasBoth (endAt forest (single a + single b) last) b a := by
  unfold endAt
  have g := Down.type (Down.start (q := forest.ty.code 0 (forest.tm.code (single a + single b) last)))
  change Down _ (forest.ty.result _) at g
  rw [forest.ty.right] at g
  refine ⟨_,g,?_⟩
  change member _ (forest.tm.arg _) ∧ member _ (forest.tm.arg _)
  rw [forest.tm.left]
  exact ⟨⟨[a,b],rfl,by simp⟩,⟨[a,b],rfl,by simp⟩⟩

end F17.PairedTraces
