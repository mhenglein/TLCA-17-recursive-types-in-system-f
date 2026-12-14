import FrontierResearch.ChurchDepth.Fork

/-! An explicit trace sequence. Neither the type nor the two programs depend on the index. -/
namespace F17.ChurchDepth
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports oneSupply zeroSupply addSupply listRep)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open TraceRelabeling (require ask skip nextNode endAt forest Node Hom)
open FiniteSpecialisation.Relative (T a)
open FamilyTraces (makes)
open Tm
open ExactResources (push shift unroll liftV fresh freshCost)
open FamilyPrices.Fold (Event Many child pack count fires inverse returns free retH retB retD retC)
open PackageDepth.Body (D)
variable {R : Type} [Cost R] {W : Web}

open NestedChoices (sample F)
open EarlierChoice (box)

theorem maps : Maps (F (box church)) church enc dec := by
  rw [← PackageDepth.Body.closed ok]
  exact ⟨typed.1,typed.2⟩

structure Entry where
  body : Node
  requests : Bag Node

noncomputable def Entry.out (b : Entry) := endAt forest b.requests b.body

noncomputable def store (p z : Node) (k : Bag Node) : Entry := ⟨p,single (ask forest z p) + k⟩

noncomputable def advance (t : Nat) (b : Entry) :=
  store (source t b.out) (source t b.body) (b.requests + b.requests)

noncomputable def line : Nat → Entry
  | 0 => store sample sample 0
  | n + 1 => advance (level n) (line n)

noncomputable def output (n) := (line n).out

theorem first : ready forest (output 0) ∧ Link enc dec sample (output 0) :=
  roundTrip (seed _)

theorem advanceAt (t : Nat) (b : Entry) (h : ready forest b.out) :
    ready forest (advance t b).out ∧ Link enc dec (source t b.out) (advance t b).out := by
  have u : child forest (ready forest) b.out b.body b.requests := ⟨rfl,h⟩
  exact roundTrip (stepAt t u)

theorem stored (n) : ready forest (output n) := by
  induction n with
  | zero => exact first.1
  | succ n h => exact (advanceAt (level n) (line n) h).1

theorem links : Chain (Link enc dec) output :=
  ⟨first.2,fun n => (advanceAt (level n) (line n) (stored n)).2⟩

theorem traces : Chain (trace forest enc dec) output :=
  forget links (fun _ _ a => a.traced)

theorem occupied (n) : (line n).requests ≠ 0 := by
  cases n <;> exact fun h => ExactResources.singleNe _ (ExactResources.sumZero h).1

end F17.ChurchDepth
