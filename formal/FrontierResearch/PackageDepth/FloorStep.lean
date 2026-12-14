import FrontierResearch.PackageDepth.FloorThin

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

noncomputable def firstE (z : Node) := forest.tm.arg (forest.ty.result z)
noncomputable def secondE (z : Node) := forest.tm.arg (forest.tm.result (forest.ty.result z))
noncomputable def retE (z : Node) := forest.tm.result (forest.tm.result (forest.ty.result z))

def readyAtE (m : Nat) (U X : View) (z : Node) :=
  fits (implies X U).now (firstE z) ∧ fits (layerE m X).now (secondE z)

theorem fireE (h : (fieldE m U A).now z) (v : offer m L X)
    (k : fits L (forest.ty.arg z)) (w : readyAtE m U X z) : A.now (retE z) :=
  ((h.2 L X v k).2 w.1).2 w.2

theorem checkE (h : ∀ p, block p (U.high p) (A.high p) none z)
    (u : ∀ L X, offer m L X → fits L (forest.ty.arg z) →
      readyAtE m U X z → A.now (retE z)) :
    (fieldE m U A).now z := by
  refine ⟨h,fun L X v k => ⟨fun p => h p L _ (remainsE p v) k,?_⟩⟩
  intro g
  refine ⟨?_,fun d => u L X v k ⟨g,d⟩⟩
  intro p
  exact h p L _ (remainsE p v) k none (here _)
    (included (fun _ a => a.1 p) g)

theorem sharesEmpty : shares (select emptyR) := by
  refine ⟨bad,hits,fun _ h => False.elim (h cleanPair misses)⟩

theorem sharesFull : shares full :=
  ⟨bad,hits,fun _ _ => trivial⟩

theorem restoreE {m : Nat} {z : Node} (c : Live Y) (u : shares Y)
    (h : (foldE 0 Y).now z) : (foldE m Y).now z := by
  apply checkE h.1
  intro L X v f g
  have e (Z : View) (a : offer 0 L Z) (k : Incl X Z)
      (j : ∀ w, (implies X Y).now w → (implies Z Y).now w) : Y.now (retE z) :=
    fireE (U := Y) (A := Y) (m := 0) h a f
      ⟨included j g.1,included (thinE m k).1 g.2⟩
  rcases v with v|⟨i,hi,rfl,(rfl|rfl)⟩
  · rcases v with r|⟨i,rfl,o|⟨_,w,rfl⟩⟩
    · exact e _ (.inl (.inl r)) (sameV _) (fun _ => id)
    · exact e _ (.inl (oldChoice 0 o)) (sameV _) (fun _ => id)
    obtain ⟨b,k,a⟩ := u
    exact e _ (.inl (moreAt 0 w k)) (selectUp _) (enlarge c a)
  · exact e _ (.inr ⟨i,hi,rfl,.inl rfl⟩) (sameV _) (fun _ => id)
  · exact e _ (.inr ⟨i,hi,rfl,.inr rfl⟩) (sameV _) (fun _ => id)

theorem adjustCoreE (m) {l : Bag Node} {Y : View} (r : Live Y)
    (h : fits (foldE 0 Y).now l) :
    ∃ Z, Live Z ∧ Z.now = Y.now ∧ Incl Z Y ∧ shares Z ∧
      fits (foldE m Z).now l := by
  let Z := small l Y
  have cZ : Live Z := minimalView _ _
  have sZ : shares Z := by
    obtain ⟨b,n,e⟩ := extension l Y.now
    exact ⟨b,n,fun z a => e z a⟩
  have sub : Incl Z Y := by
    refine ⟨fun _ w => w,fun p => minimal l Y.now p (Y.high p)
      ⟨r.1 p,r.2 p,?_⟩⟩
    exact included (fun _ u => u.1 p) h
  have h0 : fits (foldE 0 Z).now l := by
    refine (fitsMembers _ _).mpr ?_
    intro z g
    have b := (fitsMembers _ _).mp h z g
    apply checkE
    · exact fun p => (fitsMembers _ _).mp (closed l Y.now p).2.2 z g
    intro K X a f t
    exact fireE (U := Y) (A := Y) (m := 0) b a f
      ⟨included (mapUp (sameV X) sub) t.1,t.2⟩
  have hm : fits (foldE m Z).now l := by
    refine (fitsMembers _ _).mpr ?_
    intro z g
    exact restoreE (c := cZ) (u := sZ) ((fitsMembers _ _).mp h0 z g)
  exact ⟨Z,cZ,rfl,sub,sZ,hm⟩

theorem adjustE (m) {l : Bag Node} (v : offer 0 L Y)
    (h : fits (foldE 0 Y).now l) :
    ∃ Z, offer 0 L Z ∧ Z.now = Y.now ∧ shares Z ∧
      fits (foldE m Z).now l := by
  have lift (Z : View) (c : Live Z) (u : shares Z)
      (hZ : fits (foldE 0 Z).now l) : fits (foldE m Z).now l := by
    refine (fitsMembers _ _).mpr ?_
    intro z g
    exact restoreE (c := c) (u := u) ((fitsMembers _ _).mp hZ z g)
  rcases v with v|⟨i,hi,rfl,(rfl|rfl)⟩
  · rcases v with ⟨rfl,r⟩|⟨i,rfl,o|⟨e,a,_⟩⟩
    · obtain ⟨Z,cZ,eZ,kZ,sZ,hZ⟩ := adjustCoreE m r h
      exact ⟨Z,.inl (.inl ⟨rfl,cZ⟩),eZ,sZ,hZ⟩
    · let c := permitLive (oldChoice 0 o)
      exact ⟨Y,.inl (oldChoice 0 o),rfl,guarded o,
        lift Y c (guarded o) h⟩
    · omega
  · exact ⟨_,.inr ⟨i,hi,rfl,.inl rfl⟩,rfl,sharesEmpty,
      lift _ (liveSelect _) sharesEmpty h⟩
  · have c : Live full := liveE (m := 0) (.inr ⟨i,hi,rfl,.inr rfl⟩)
    exact ⟨_,.inr ⟨i,hi,rfl,.inr rfl⟩,rfl,sharesFull,
      lift _ c sharesFull h⟩

theorem adjustHeld (m) {l : ExactResources.Bag Node} {Y : View} (r : Live Y)
    (h : fits (foldE 0 Y).now l) :
    ∃ Z, Live Z ∧ Z.now = Y.now ∧ Incl Z Y ∧
      fits (foldE m Z).now l := by
  obtain ⟨Z,cZ,eZ,kZ,_,hZ⟩ := adjustCoreE m r h
  exact ⟨Z,cZ,eZ,kZ,hZ⟩

theorem noGain (m z) (h : (mendE m).now z) : (mendE 0).now z := by
  refine ⟨h.1,?_⟩
  intro L Y v k
  refine ⟨(h.2 _ _ (keepE m v) k).1,?_⟩
  intro g
  obtain ⟨Z,a,r,u,b⟩ := adjustE m v g
  rw [← r]
  exact (h.2 _ _ (keepE m a) k).2 b

end F17.PackageDepth.Floor
