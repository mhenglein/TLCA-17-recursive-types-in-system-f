import FrontierResearch.PackageDepth.Floor

namespace F17.PackageDepth.Floor

open F17.BranchOffers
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
variable {m i : Nat} {L : Pred Nat} {V X Y A U : View} {z : Node}

theorem keepE (m) (v : offer 0 L V) : offer m L V := by
  rcases v with v|⟨i,hi,rfl,(rfl|rfl)⟩
  · exact .inl (keep m v)
  · exact .inr ⟨i,hi,rfl,.inl rfl⟩
  · exact .inr ⟨i,hi,rfl,.inr rfl⟩

theorem payloadEDown (m X z) :
    (payloadE m X).now z → (payloadE 0 X).now z := by
  intro h
  refine ⟨h.1,?_⟩
  intro L X v k
  exact h.2 _ _ (keepE m v) k

theorem emptyToEmpty {z : Node}
    (h : (implies (select emptyR) (select separate)).now z) :
    (implies (select emptyR) (select emptyR)).now z := by
  change (∀ p, arr forest ((select emptyR).high p) ((select emptyR).high p) none z) ∧
    (fits (select emptyR).now (forest.tm.arg z) →
      (select emptyR).now (forest.tm.result z))
  refine ⟨?_,?_⟩
  · intro p j e q
    exact False.elim (hits (h.1 bad j e q))
  · intro q
    exact False.elim (h.2 q)

theorem fullToEmpty {z : Node}
    (h : (implies full (select separate)).now z) :
    (implies full (select emptyR)).now z := by
  change (∀ p, arr forest (full.high p) ((select emptyR).high p) none z) ∧
    (fits full.now (forest.tm.arg z) →
      (select emptyR).now (forest.tm.result z))
  have b := h.1 bad
  change arr forest (full.high bad) ((select separate).high bad) none z at b
  refine ⟨?_,?_⟩
  · intro p j e q
    exact False.elim (hits (b j e q))
  · intro q
    exact False.elim (h.2 q)

theorem discardE (m z) (h : (payloadE m (select separate)).now z) :
    (payloadE 0 (select emptyR)).now z := by
  refine ⟨?_,?_⟩
  · intro p L Y v k w e d
    obtain ⟨Z,u,b⟩ := grows bad p L Y v
    exact False.elim (hits (h.1 bad L Z u k w e (included (b w) d)))
  intro L Z v k
  rcases v with v|⟨i,hi,rfl,(rfl|rfl)⟩
  · obtain ⟨W,u,w,b⟩ := coverage m v
    have j := h.2 _ _ (.inl u) k
    exact False.elim (hits (j.1 bad w (below _)
      ((fitsMembers _ _).mpr (fun x _ => b x))))
  · have j := h.2 _ _ (.inr ⟨i,hi,rfl,.inl rfl⟩) k
    exact emptyToEmpty j
  · have j := h.2 _ _ (.inr ⟨i,hi,rfl,.inr rfl⟩) k
    exact fullToEmpty j

theorem lowerE (m) (v : offer m L X) :
    ∃ Y, offer 0 L Y ∧ Incl Y X ∧
      ∀ z, (payloadE m X).now z → (payloadE 0 Y).now z := by
  by_cases k : offer 0 L X
  · exact ⟨X,k,sameV _,payloadEDown _ _⟩
  rcases v with v|⟨i,hi,rfl,(rfl|rfl)⟩
  · rcases v with a|⟨j,rfl,b|⟨_,o,rfl⟩⟩
    · exact False.elim (k (.inl (.inl a)))
    · exact False.elim (k (.inl (oldChoice 0 b)))
    · exact ⟨select emptyR,.inl (fewer o),
        ⟨fun _ z => z,fun _ _ _ _ z => False.elim z⟩,discardE _⟩
  · exact False.elim (k (.inr ⟨i,hi,rfl,.inl rfl⟩))
  · exact False.elim (k (.inr ⟨i,hi,rfl,.inr rfl⟩))

theorem keepStepE (m) (h : Incl U V) (A z) :
    (handleE 0 V A).now z → (handleE m U A).now z := by
  intro u
  have hi (p) : (handleE m U A).high p none z := by
    change ChoiceUnions.handler (star p) (U.high p) (A.high p) none z
    exact ChoiceUnions.against (star p) (h.2 p) (A.high p) _ (here _) z (u.1 p)
  refine ⟨hi,fun L X v f => ?_⟩
  have k (p) := hi p L _ (remainsE p v) f
  refine ⟨k,fun j => ⟨?_,fun r => ⟨?_,fun b => ?_⟩⟩⟩
  · exact fun p => k p none (here _) (included (fun _ a => a.1 p) j)
  · exact fun p => k p none (here _) (included (fun _ a => a.1 p) j) none (here _)
      (included (fun _ a => a.1 p) r)
  obtain ⟨Y,g,e,t⟩ := lowerE _ v
  exact (((u.2 _ _ g f).2 (included (mapUp e h) j)).2
    (included (mapUp e (sameV A)) r)).2 (included t b)

theorem thinE (m) (h : Incl U V) : Incl (layerE m U) (layerE 0 V) := by
  have a : preserves (layerE m U) (layerE 0 V) :=
    fun p => ChoiceUnions.monotone (star p) (h.2 p)
  refine ⟨fun z u => ⟨fun p => a p _ (here _) _ (u.1 p),?_⟩,a⟩
  intro L A v k
  have t := u.2 _ _ (keepE m v) k
  refine ⟨fun p => ?_,fun c => t.2 (included (keepStepE m h A) c)⟩
  exact a p _ (here _) _ (u.1 p) L _ (remainsE p v) k

end F17.PackageDepth.Floor
