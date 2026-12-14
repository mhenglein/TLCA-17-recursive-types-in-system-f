import FrontierResearch.FamilyTraces.Exact
import FrontierResearch.FamilyTraces.Layer

/-! A token codes a Boolean function on paths. A family passes exactly when some path works in all trees. -/
namespace F17.FamilyTraces
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports)
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
variable {ι : Type} {A B R : ι → Type} [∀ i, Cost (R i)] {w : ι → Web}

open TraceRelabeling (ask skip require)

inductive Path : Nat → Type where
  | tip : Path 0
  | bit {n} : Bool → Path n → Path (n+1)
open Path

def bad (W : Web) (z : W.D) := require W 0 (skip W z)

theorem reject [Nonempty ι] (m : Menu w) (σ) (z : Terms w) :
    ¬test m I σ (fun i => bad (w i) (z i)) := by
  intro h
  have a := h _ _ (m.all (fun _ => False))
    (fun i => by simp only [bad,require,Slot.left]; exact fitsEmpty _)
  simp only [test,bad,require,skip,Slot.left,Slot.right,vacant,head,true_implies] at a

def bits (W : Web) (z : W.D) : (n : Nat) → (Path n → Bool) → W.D
  | 0, f => if f tip then ask W (bad W z) (bad W z) else skip W (bad W z)
  | n+1, f => fork W (bad W z)
    (bits W z n (fun p => f (bit false p))) (bits W z n (fun p => f (bit true p)))

theorem forkPass [Nonempty ι] (m : Menu w) (σ) (z x y : Terms w) (t) :
    test m (pair t) σ (fun i => fork (w i) (bad (w i) (z i)) (x i) (y i)) ↔
    test m t σ x ∨ test m t σ y := by
  simp only [pair,Kt,fork,ask,test,Slot.left,Slot.right,atSingles]
  have u := reject m σ z
  by_cases h : test m t σ x <;> by_cases g : test m t σ y <;> simp [h,g,u]

theorem common [Nonempty ι] (m : Menu w) (σ) (z : Terms w) (n : Nat) (g : ι → Path n → Bool) :
    test m (U n) σ (fun i => bits (w i) (z i) n (g i)) ↔
    ∃ p, ∀ i, g i p = true := by
  induction n with
  | zero =>
    by_cases a : ∀ i, g i tip = true
    · have v : test m (U 0) σ (fun i => bits (w i) (z i) 0 (g i)) := by
        simp only [U,Kt,bits,a,if_true,ask,test,Slot.left,Slot.right,atSingles]
        exact id
      exact ⟨fun _ => ⟨tip,a⟩,fun _ => v⟩
    obtain ⟨j,k⟩ := Classical.not_forall.mp a
    constructor
    · intro v
      have r := v (atEmpty j (by simp [bits,k,skip,Slot.left]))
      have e i : (w i).tm.result (bits (w i) (z i) 0 (g i)) = bad (w i) (z i) := by
        unfold bits
        split <;> simp only [ask,skip,Slot.right]
      simp only [e] at r
      exact False.elim (reject m σ z r)
    rintro ⟨p,v⟩
    cases p
    exact False.elim (a v)
  | succ n ih =>
    simp only [U,bits,forkPass,ih]
    constructor
    · rintro (⟨p,a⟩|⟨p,a⟩)
      · exact ⟨bit false p,a⟩
      exact ⟨bit true p,a⟩
    rintro ⟨p,a⟩
    cases p with
    | bit b q =>
      cases b
      · exact .inl ⟨q,a⟩
      exact .inr ⟨q,a⟩

end F17.FamilyTraces
