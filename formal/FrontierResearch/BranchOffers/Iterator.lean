import FrontierResearch.BranchOffers.Answers

/-! Replace selection of the disjoint branches by selection with one overlap. All demands on the map into the same answer still pass there. -/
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

variable {Y X : View} {L : Pred Nat}

theorem selectUp (b : Pair) : Incl (select separate) (select (plus b)) :=
  ⟨fun _ h => h,fun _ _ _ _ e => Or.inl e⟩

theorem enlarge {b} (k : Live Y)
    (a : ∀ z, (∀ p, separate p → Y.high p none z) → Y.high b none z) (z)
    (v : (implies (select separate) Y).now z) :
    (implies (select (plus b)) Y).now z := by
  refine ⟨?_,v.2⟩
  intro p i f g
  by_cases e : p = b
  · subst p
    apply k.1 b f
    apply a
    intro q h
    exact v.1 q _ (here _) ((fitsMembers _ _).mpr (fun _ _ => h))
  exact v.1 p i f (included (fun _ t => Or.resolve_right (show plus b p from t) e) g)

theorem restore {m : Nat} {z : Node} (c : Live Y) (u : shares Y)
    (h : (fold 0 Y).now z) : (fold m Y).now z := by
  apply check h.1
  intro L X v f g
  have e (Z : View) (a : permit 0 L Z) (k : Incl X Z)
      (j : ∀ w, (implies X Y).now w → (implies Z Y).now w) : Y.now (ret z) :=
    fire (U := Y) (A := Y) (m := 0) h a f ⟨included j g.1,included (thin m k).1 g.2⟩
  rcases v with r|⟨i,rfl,o|⟨_,w,rfl⟩⟩
  · exact e _ (.inl r) (sameV _) (fun _ => id)
  · exact e _ (oldChoice _ o) (sameV _) (fun _ => id)
  obtain ⟨b,k,a⟩ := u
  exact e _ (moreAt _ w k) (selectUp _) (enlarge c a)

theorem noGain (m z) (h : sees m M z) : sees 0 M z := by
  change (see m M emptyV).now z at h
  change (see 0 M emptyV).now z
  rw [atIter] at h ⊢
  refine ⟨h.1,fun L Y v k => ⟨(h.2 _ _ (keep m v) k).1,?_⟩⟩
  intro g
  obtain ⟨Z,a,r,u,b⟩ := adjust v g
  rw [← r]
  exact (h.2 _ _ (keep m a) k).2 (included (fun _ => restore (permitLive a) u) b)

end F17.BranchOffers
