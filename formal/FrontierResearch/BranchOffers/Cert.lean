import FrontierResearch.BranchOffers.Star

/-! One countable list of parameters and their H observations. Combine records only over tokens and worlds of a single star. -/
namespace F17.BranchOffers
open SwappedModels (add front next head tail)
open ExactResources (Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports supports offerSupport oneSupply zeroSupply addSupply)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M alg)
open ChoiceUnions (Tree World Tip Mark persistent Pair policy separate combine label
  reaches here below last chain ready later variance fromHere same included arr Policy test interp allT y d need use omitArg useAt key keyOK atLabel)
variable {p q : Pair} {R : Type} [Cost R]

open ExactResources (Counts naturals counted)
open ChoiceUnions (worlds nodes combined)
variable {A : Type} {U V : Pair → Prop}

abbrev ListV := Nat → Mark
def agrees (p q : Pair) (s : ListV) := ∀ i, ChoiceUnions.layer (star p) (s i) = ChoiceUnions.layer (star q) (s i)
def Cert (p : Pair) (U : Pair → Prop) := ∃ s, ∀ q, agrees p q s → U (combine p q)

theorem Cert.fixed (p) (c : ∀ q, U (combine p q)) : Cert p U :=
  ⟨fun _ => constant True,fun q _ => c q⟩

theorem Cert.map (v : Cert p U) (h : ∀ q, U (combine p q) → V (combine p q)) : Cert p V := by
  obtain ⟨s,w⟩ := v
  exact ⟨s,fun q e => h q (w q e)⟩

theorem Cert.both (u : Cert p U) (v : Cert p V) : Cert p (fun r => U r ∧ V r) := by
  obtain ⟨s,x⟩ := u
  obtain ⟨t,y⟩ := v
  refine ⟨fun i => if i % 2 = 0 then s (i/2) else t (i/2),fun q e => ⟨x q ?_,y q ?_⟩⟩
  · intro i
    simpa only [show (2*i)%2 = 0 by omega,if_true,show 2*i/2 = i by omega] using e (2*i)
  intro i
  simpa only [if_neg (show ¬ (2*i+1)%2 = 0 by omega),show (2*i+1)/2 = i by omega] using e (2*i+1)

theorem Cert.all (c : Counts A) {P : Pair → A → Prop} (h : ∀ a, Cert p (fun m => P m a)) :
    Cert p (fun m => ∀ a, P m a) := by
  let fs (a : A) := Classical.choose (h a)
  obtain ⟨code,inj⟩ := counted c naturals
  classical
  let s (n : Nat) := if e : ∃ t, code t = n then
      fs (Classical.choose e).1 (Classical.choose e).2 else constant True
  have v (a i) : s (code (a,i)) = fs a i := by
    have e : ∃ t, code t = code (a,i) := ⟨_,rfl⟩
    unfold s
    rw [dif_pos e,inj (Classical.choose_spec e)]
  refine ⟨s,fun q w a => Classical.choose_spec (h a) q ?_⟩
  intro i
  simpa only [v] using w (code (a,i))

theorem Cert.guard {P : Prop} (h : P → Cert p U) : Cert p (fun m => P → U m) := by
  by_cases t : P
  · exact (h t).map (fun _ x _ => x)
  exact .fixed _ (fun _ e => False.elim (t e))


theorem moreH (p X) :
    Cert p (fun r => fromHere none (ChoiceUnions.layer (star p) X) (ChoiceUnions.layer (star r) X)) := by
  refine ⟨fun _ => X,fun q v i _ z u => ?_⟩
  have e : ChoiceUnions.layer (star p) X = ChoiceUnions.layer (star q) X := v 0
  exact ChoiceUnions.merge (join p q) X i z u (by rw [← e];exact u)

end F17.BranchOffers
