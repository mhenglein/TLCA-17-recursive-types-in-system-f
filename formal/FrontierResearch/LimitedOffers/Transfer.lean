import FrontierResearch.LimitedOffers.Fork
import FrontierResearch.LimitedOffers.Stable

/-! The empty result path, prices and star tests must apply to the same token. Only three instances of the star tests are needed here. -/
namespace F17.LimitedOffers
open SwappedModels (front)
open ExactResources (Bag bag single Pred nothing fits fitsOne fitsEmpty trace)
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M)
open ChoiceUnions (Tree World Tip Mark persistent Policy label key keyOK base y d markedOK
  reaches here below last chain later variance fromHere same included arr allT layer handler
  payload test interp need use omitArg useAt atLabel)
open EarlierChoice (box)
variable {s : Ty} {i : Nat}

open EmptyPath (emptyPath requests)
open ChargedTests (rigid)
open NestedChoices (F)
variable {e r : Tm}

def Copies (s : Ty) :=
  ∀ z, rigid forest s z → ∃ q : Node, emptyPath q ∧ rigid forest s q ∧
    ∀ (m : Policy forest), EmptyPath.enabled m → ∀ i, test m s i q ↔ test m s i z

theorem copyF (u : Embeds 0 (F s) s e r) : Copies s := by
  intro z h
  obtain ⟨f,_,a,b,_⟩ := EmptyPath.general u
  exact ⟨_,(b z).1,ChargedTests.forces u (a _) (EmptyPath.retains h),(b z).2.1⟩

theorem okBox (o : s.ok 0) : (box s).ok 0 := by
  have h := Stream.larger (Stream.larger o)
  simp [box,EarlierChoice.block,T,a,FiniteSpecialisation.Relative.b,RAlg,P,Ty.ok,Ty.liftAt,h]

theorem target (o : s.ok 0) :
    rigid forest (box s) (fork (seed s)) ∧ distinguishes (box s) (fork (seed s)) :=
  ⟨ChargedTests.basic (forkGuarded _) (okBox o),seesEither _ _ (fun a => atBox a o)⟩

theorem needed (o : s.ok 0) (v : Copies (box s)) :
    ∃ q, emptyPath q ∧ rigid forest (box s) q ∧ distinguishes (box s) q := by
  obtain ⟨a,h⟩ := target o
  obtain ⟨q,p,k,b⟩ := v _ a
  have c (i) := b _ (LimitedOffers.enabled i) none
  exact ⟨q,p,k,(c 1).mpr h.1,(c 2).mpr h.2.1,fun g => h.2.2 ((c 0).mp g)⟩

end F17.LimitedOffers
