import FrontierResearch.LocalCharges.Controls

/-! A single binder has to pass both the isolated charge
and the entire family of tests with the same required key. -/
namespace F17.LocalCharges
open TraceRelabeling (forest Node leaf ask skip require)
open ExactResources (Bag single listRep bag fits fitsOne fitsEmpty table trace Value Env empty
  weight weightSum weightZero weightOne supply oneSupply addSupply zeroSupply noneV consB)
open SwappedModels (front)
open MarkerChanges (Place Input Bridge Change Visible Hidden count)
open MarkedObservations (member fitsMembers)
open scoped ChargedTests

open SwappedModels (add next)
open TraceSubsets (Select thin)
open SuccessorStep (Policy SetD SetL Test Assign base J arr call atType sub trial noLeaf interp trim trimmed enlarge)
open ProperArguments (AtArgument larger Rows allBad trials evenRow oddRow mixed weave
  addSame spans chooseOne Guided guided guidedFacts addresses Address several pack projections)
open FiniteSpecialisation.Relative (T)

variable {m M : Policy} {s t b : Ty} {e d : Tm} {x y : SetD} {σ τ : Assign}
  {k : Nat} {ρ : Nat → Nat} {D : Rows → Rows} {f : Node → Node} {r : Address}
  {U : Test} {F : Rows → SetD}

open ProperArguments (badProjection projectRow disjunction row)
open MarkerChanges (plus env Boundary Use Diff)
variable {z v : Node} {Y : Rows}

variable {u u' : Node} {l : Bag Node}


structure Match (t : Ty) (e d : Tm) (v q u u' : Node) (l : Bag Node)
    (b : Ty) (z : Node) (r : List Bool) : Prop where
  starts : trace forest e d (chosen t v 1) q
  bridge : Bridge 1 3 (T t) t e d (chosen t v 1) (chosen t v 3) q u u' l
  clear : clean t u
  place : Place b 0 z true t u u' r
  bill : ∀ h, localBill b z h = h key + h (tag v)
  useAll : ∀ f, Select e d f → ∀ m,
    let X := thin e f (rows t v)
    Diff true (J (active m t) t) X u u' ∧
    ∃ y τ L, Use (active m t) b 0 z y τ true t u u' r X base ∧
      Boundary (several m) (candidate m t) b 0 z y τ L ∧
      streams m t e d b τ (plus (atType y L) z)

theorem atRow (o : t.ok 0) (a : Embeds 0 (T t) t e d) (g : Ready t v) {q}
    (c : trace forest e d (chosen t v 1) q) :
    ∃ u u' l b z r, Match t e d v (wash.term q) u u' l b z r := by
  obtain ⟨i,j⟩ := paired o g
  obtain ⟨w,u,u',l,b,z,r,h,n,k,p⟩ := actual a i j (hereAt o v) c
  refine ⟨_,_,_,_,_,_,w,h,n,k,fun m => (p m).trans (billAt o v m),?_⟩
  intro f f' m
  have d : Diff true (J (active m t) (T t)) (rows t v) (chosen t v 1) (chosen t v 3) :=
    by simp only [Diff,if_true];exact ⟨rejects _ _ _,accepts _ _ _⟩
  have s := MarkerChanges.signal a f' h d
  obtain ⟨y,τ,L,r,j⟩ := MarkerChanges.route k (σ:=base) (m:=several m) (U:=candidate m t) s
  exact ⟨s,_,_,_,r,j,required a j⟩

def Requirement (t : Ty) (e d : Tm) :=
  (∃ v, Ready t v) ∧ (∃ f, Select e d f) ∧
  ∀ v, Ready t v → ∀ q, trace forest e d (chosen t v 1) q →
    ∃ u u' l b z r, Match t e d v (wash.term q) u u' l b z r

theorem split (o : t.ok 0) (a : Embeds 0 (T t) t e d) : Requirement t e d := by
  obtain ⟨f,_,w⟩ := ExactResources.embedding forest a
  exact ⟨existsReady o,⟨f,fun u => (w u).1⟩,fun _ g _ => atRow o a g⟩

open FiniteSpecialisation.Relative (a) in
theorem recursion (o : t.ok 0) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] d (Interaction.recursion t (T a))) (k : Algebra.Law t e d) :
    Requirement t e (CarrierAmplification.Full.decode t d) :=
  split o (CarrierAmplification.Full.split o c h k)

end F17.LocalCharges
