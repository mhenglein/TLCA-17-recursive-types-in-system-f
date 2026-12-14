import FrontierResearch.EarlierChoice.Hidden
import FrontierResearch.EarlierChoice.Private

/-! A map request with arguments all equal to the hidden child has an output that always passes later. Its current success can therefore be certified. -/
namespace F17.EarlierChoice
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
  reaches here below last chain ready later variance fromHere same included arr)
variable {p q : Pair} {R : Type} [Cost R]

open ChildRequests.Pack (record)
variable {s t : Ty} {z a : Node} {f : Tm}

def only (z : Node) : View := ⟨fun x => x = z,fun _ x => x = z⟩

theorem liveOnly (z) : Live (only z) :=
  ⟨fun _ _ h => h,fun _ h => h⟩

theorem fitOnly {P : Set} {l} (v : fits (only z).now l) (h : P z) : fits P l :=
  included (fun x e => by change x = z at e; rwa [e]) v

def Accept (t : Ty) (z a : Node) (p : Pair) :=
  (implies (only z) (see p t emptyV)).now a

theorem project (h : Simple t) (v : Hidden s z) (w : table forest f (forest.tm.result a)
    (forest.tm.arg a)) (c : Has 0 [] f (.arr s t)) (p : Pair) (e : separate p) :
    Cert p (Accept t z a) := by
  by_cases b : fits (only z).now (forest.tm.arg a)
  · have high (r) : ChoiceUnions.test (policy r) t none (forest.tm.result a) :=
      ChoiceUnions.transfer forest c _ _ w (fitOnly b (v.late r))
    have low : sees p t (forest.tm.result a) := transfer c p w (fitOnly b ((v.now p).mpr e))
    apply (h _ high _ low).map
    intro q u
    exact ⟨fun _ i _ => ChoiceUnions.later _ t (ChoiceUnions.initOK forest) i _ (high _),
      fun _ => u⟩
  exact .fixed _ (fun _ => ⟨fun _ _ u => False.elim (b u),fun u => False.elim (b u)⟩)

def available (s t : Ty) (a : Node) :=
  ∃ f, Has 0 [] f (.arr s t) ∧ table forest f (forest.tm.result a) (forest.tm.arg a)

theorem supplyMap {j} (c : Has 0 [] f (.arr s t)) (h : supply (raw forest f) j 0) :
    fits (available s t) j := by
  apply ExactResources.suppliesZero _ h
  intro a u
  exact ⟨f,c,by rwa [table,Slot.eta]⟩

theorem demands (h : Simple t) (v : Hidden s z) {j} (k : fits (available s t) j)
    (p) (e : separate p) :
    Cert p (fun r => fits (fun a => Accept t z a r) j) := by
  have u : Cert p (fun r => ∀ a, member a j → Accept t z a r) := by
    apply Cert.all ChoiceUnions.nodes
    intro a
    apply Cert.guard
    intro b
    obtain ⟨_,c,w⟩ := (fitsMembers _ _).mp k a b
    exact project h v w c p e
  exact u.map (fun _ x => (fitsMembers _ _).mpr x)

end F17.EarlierChoice
