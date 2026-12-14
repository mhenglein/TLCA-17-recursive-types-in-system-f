import FrontierResearch.PredicateChoices.Controls
import FrontierResearch.Height.Chain

/-! Alternatives with one compulsory marker each. The bottom
payload is legal for every depth of dependent choices. -/
namespace F17.LimitChoices
open Pure.Model Diagonal
open Tags (Can ap absD closedAbs closedAp bot cb cp eval)
open ArbitraryCarrier (label lookup lookupFin)
open CarrierAmplification (request closedRequest invoke exceptAt)
open PredicateChoices (F)
open FiniteSpecialisation.Relative (a)

def options (W : Policy) (b : Ty) :=
  ∀ q, W b q ↔ ∃ i, q = PositiveRequests.one (label i)

def branch (xs) := absD (lookup xs)
def trial b xs := request b (branch xs) bot

theorem branchGood {xs} (h : ∀ i, Closed (xs i)) : Closed (branch xs) :=
  closedAbs (lookupFin xs) fun _ _ _ _ e ⟨i,k,t⟩ => ⟨i,k,h i e t⟩

theorem select (xs i) : ap (branch xs) (code (label i)) = xs i := by
  rw [branch,eval (lookupFin _) (show Closed (code (label i)) from cp _),
    ← ArbitraryCarrier.read _ _ cb,ArbitraryCarrier.select]

theorem base (xs) : ap (branch xs) bot = bot := by
  rw [branch,eval (lookupFin _) cb]
  funext u
  exact propext ⟨fun ⟨_,e,_⟩ => False.elim e,fun e => False.elim e⟩

def input (W : Policy) (m : Nat) (q : Can) (p : D) :=
  holds W (F m a) (Tags.extendAt 0 q Tags.initial) p

variable {W : Policy} {b : Ty} {xs : Nat → D}

theorem shape (o : b.ok 0) (w : options W b) (u : ∀ q, W vv q)
    (h : ∀ i, Closed (xs i)) (m n σ) :
    holds W (F m n) σ (trial b xs) ↔ ∃ i, holds W n σ (xs i) := by
  have cj := branchGood h
  constructor
  · intro t
    apply Classical.byContradiction
    intro bad
    have g := t _ validVV _ (u (exceptAt b (branch xs) bot)) _ ExactStep.closedStep
    have hitStep : (exceptAt b (branch xs) bot).holds
        (ap (ap (trial b xs) (code vv)) ExactStep.step) := by
      apply g
      intro i _ q p f cf hf v cv _ x cx _
      rw [ExactStep.run (show Closed (code i) from cp _) cf cv cx]
      intro eq
      obtain ⟨e,rfl,_,_⟩ := ExactStep.fields eq
      have same := PredicateChoices.inject e
      subst i
      obtain ⟨l,rfl⟩ := (w _).mp p
      have g' := hf _ (show Closed (code (label l)) from cp _) (Or.inr rfl)
      rw [weaken,weaken,select] at g'
      exact bad ⟨l,g'⟩
    rw [trial,CarrierAmplification.run _ _ _ _ ExactStep.closedStep,invoke,ExactStep.run
      (show Closed (code b) from cp _) cj cb cb] at hitStep
    exact hitStep rfl
  rintro ⟨i,t⟩ j _ q _ s cs hs
  rw [trial,CarrierAmplification.run _ _ _ _ cs]
  apply hs b o _ ((w _).mpr ⟨i,rfl⟩) _ cj _ bot cb (basic _ _ _) bot cb (basic _ _ _)
  intro x _ hx
  rw [weaken,weaken]
  rcases hx with rfl | rfl
  · rw [base]; exact basic _ _ _
  rwa [select]

end F17.LimitChoices
