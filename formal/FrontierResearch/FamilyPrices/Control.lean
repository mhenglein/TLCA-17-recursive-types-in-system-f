import FrontierResearch.FamilyPrices.Build

/-! One injection, chosen before all comparisons. On the generated trees every marked step is a trace. -/
namespace F17.FamilyPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports oneSupply zeroSupply addSupply listRep)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
open FamilyTraces (Terms Labels grid atEmpty atSingles)
variable {ι : Type} {V : Web} {w : ι → Web} {R : Type} [Cost R]
open scoped ChargedTests
variable {W : Web}

open TraceRelabeling (require ask skip nextNode endAt Jty Hom)
open FiniteSpecialisation.Relative (T)
open FamilyTraces (makes)
open Tm
open ExactResources (push shift unroll liftV fresh freshCost)
namespace Fold

theorem take {p} (s : allAt W (Tree W) p) :
    ∃ q, W.tm.result (W.ty.result q) = p ∧ Tree W q ∧ trace W enc dec p q := by
  obtain ⟨z,k,v⟩ := over s
  exact ⟨pack W p z k,by simp [pack,endAt,Slot.right],builds v,allTrees v⟩

/- Outside the tested domain use an arbitrary section of the result projection. -/
open Classical in
noncomputable def keep (W : Web) (p : W.D) :=
  if a : allAt W (Tree W) p then Classical.choose (take a) else endAt W 0 p

theorem see (W : Web) (p) : W.tm.result (W.ty.result (keep W p)) = p := by
  unfold keep
  split
  · exact (Classical.choose_spec (take ‹_›)).1
  simp [endAt,Slot.right]

theorem inject (W : Web) : Function.Injective (keep W) :=
  fun x y e => (see W x).symm.trans ((congrArg (fun q => W.tm.result (W.ty.result q)) e).trans
    (see W y))

theorem use {p : W.D} (h : allAt W (Tree W) p) :
    Tree W (keep W p) ∧ trace W enc dec p (keep W p) := by
  rw [keep,dif_pos h]
  exact (Classical.choose_spec (take h)).2

theorem last (W : Web) (l z) : allAt W (Tree W) (TraceRelabeling.start W l z) := by
  intro h m
  simp only [TraceRelabeling.start,require,skip,Slot.left,Slot.right] at m
  exact False.elim ((fitsMembers _ _).mp (fitsEmpty (nothing _)) _ m)

theorem more {q : W.D} (v : Tree W q) (k u x y) :
    allAt W (Tree W) (nextNode W k u x y q) := by
  simpa [allAt,nextNode,require,ask,skip,Slot.right,Slot.left,atOne] using v

theorem stages (W : Web) {l : Bag W.L} {paid} (hi : paid = true → l ≠ 0) (z n) :
    Level W enc dec paid n (same W (keep W) l z n) ∧ Tree W (same W (keep W) l z n) := by
  induction n with
  | zero =>
    have c := use (last W l z)
    exact ⟨.last hi c.2,c.1⟩
  | succ n ih =>
    have c := use (more ih.2 l l z z)
    exact ⟨.more hi hi c.2 ih.1,c.1⟩

open TraceRelabeling (forest leaf)

theorem covered : Covered Jty enc dec :=
  ⟨typed.1,typed.2,fun n =>
    ⟨_,(stages forest (l := single 0) (paid := true) (fun _ => ExactResources.singleNe _)
      (leaf 0) n).1⟩⟩

theorem big (k : Nat) :
    ∃ n, ∀ m, n ≤ m → ∀ (W : Web) z, Large W k Jty (same W (keep W) 0 z m) := by
  obtain ⟨n,j⟩ := eventually covered k
  exact ⟨n,fun m u W z => j m u _ _ (stages W (paid := false) (l := 0) (by simp) z m).1⟩

theorem through {p : V.D} {q : Terms w} (v : allAt V (Tree V) p)
    (h : ∀ i, allAt (w i) (Tree (w i)) (q i)) (m : Menu V w R) (σ r) :
    test m (T Jty) σ p q r ↔ test m Jty σ (keep V p) (fun i => keep (w i) (q i)) r :=
  compare typed.1 typed.2 (use v).2 (fun i => (use (h i)).2) m σ r

end Fold

end F17.FamilyPrices
