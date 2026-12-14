import FrontierResearch.BranchOffers.Fallback

/-! The H layer does not gain a success under either extension with a fixed input view. This holds even for an assignment varying across branches. -/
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

variable {m : Nat} {U V X Y A : View} {L : Pred Nat}

theorem lower (m) (v : permit m L X) :
    ∃ Y, permit 0 L Y ∧ Incl Y X ∧
      ∀ z, (payload m X).now z → (payload 0 Y).now z := by
  by_cases k : permit 0 L X
  · exact ⟨X,k,sameV _,payloadDown _ _⟩
  rcases v with a|⟨i,rfl,b|⟨_,o,rfl⟩⟩
  · exact False.elim (k (.inl a))
  · exact False.elim (k (oldChoice _ b))
  exact ⟨_,fewer o,⟨fun _ z => z,fun _ _ _ _ z => False.elim z⟩,discard _⟩

theorem keepStep (m) (h : Incl U V) (A z) :
    (handle 0 V A).now z → (handle m U A).now z := by
  intro u
  have hi (p) : (handle m U A).high p none z :=
    ChoiceUnions.against (star p) (h.2 p) (A.high p) _ (here _) z (u.1 p)
  refine ⟨hi,fun L X v f => ?_⟩
  have k (p) := hi p L _ (remains p v) f
  refine ⟨k,fun j => ⟨?_,fun r => ⟨?_,fun b => ?_⟩⟩⟩
  · exact fun p => k p none (here _) (included (fun _ a => a.1 p) j)
  · exact fun p => k p none (here _) (included (fun _ a => a.1 p) j) none (here _)
      (included (fun _ a => a.1 p) r)
  obtain ⟨Y,g,e,t⟩ := lower _ v
  exact (((u.2 _ _ g f).2 (included (mapUp e h) j)).2
    (included (mapUp e (sameV A)) r)).2 (included t b)

theorem thin (m) (h : Incl U V) : Incl (layer m U) (layer 0 V) := by
  have a : preserves (layer m U) (layer 0 V) :=
    fun p => ChoiceUnions.monotone (star p) (h.2 p)
  refine ⟨fun z u => ⟨fun p => a p _ (here _) _ (u.1 p),?_⟩,a⟩
  intro L A v k
  have t := u.2 _ _ (keep m v) k
  refine ⟨fun p => ?_,fun c => t.2 (included (keepStep m h A) c)⟩
  exact a p _ (here _) _ (u.1 p) L _ (remains p v) k

end F17.BranchOffers
