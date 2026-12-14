import FrontierResearch.BranchOffers.Fire

/-! If a type demand is covered initially, a single permitted assignment accepts every token somewhere on a branch with overlap. This rules out the new payload. -/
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

def bad : Pair := (fun _ => True,fun _ => True)
def cleanPair : Pair := ChoiceUnions.cut (fun _ => True)

theorem hits : ¬ separate bad := fun h => h (fun _ => True) trivial trivial
theorem misses : separate cleanPair := ChoiceUnions.clean _

variable {m i : Nat} {L : Pred Nat} {V X Y : View}

theorem oldChoice (m) (o : old i V) : permit m (label i) V := chosen (.inl o)

theorem fewer (b : i = 4 ∨ i = 5) : permit 0 (label i) (select emptyR) :=
  oldChoice _ (.inr (.inr (.inr ⟨b,.inl rfl⟩)))

theorem moreAt (m) (b : i = 4 ∨ i = 5) (h : ¬separate p) :
    permit m (label i) (select (plus p)) :=
  oldChoice _ (.inr (.inr (.inr ⟨b,.inr ⟨p,h,rfl⟩⟩)))

theorem singleAt (m p) : permit m (label 6) (select (one p)) :=
  oldChoice _ (.inr (.inr (.inl ⟨rfl,p,rfl⟩)))

theorem allAt (m) : permit m (label 7) (select allR) :=
  oldChoice _ (.inr (.inl ⟨rfl,rfl⟩))

theorem basicAt (m) : permit m (label 3) basic := oldChoice _ (.inl ⟨rfl,rfl⟩)

theorem coverage (m) (h : permit 0 L X) :
    ∃ Z, permit m L Z ∧ ∃ w, ∀ x, Z.high bad w x := by
  rcases h with ⟨rfl,_⟩|⟨j,rfl,v|⟨e,d,_⟩⟩
  · exact ⟨select allR,.inl ⟨rfl,liveSelect _⟩,none,fun _ => trivial⟩
  · rcases v with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨b,_⟩
    · exact ⟨basic,basicAt m,some (0,false),fun _ => rfl⟩
    · exact ⟨_,allAt m,none,fun _ => trivial⟩
    · exact ⟨_,singleAt m bad,none,fun _ => rfl⟩
    exact ⟨_,moreAt m b hits,none,fun _ => Or.inr rfl⟩
  omega

theorem payloadDown (m X z) : (payload m X).now z → (payload 0 X).now z :=
  fun h => ⟨h.1,fun _ _ v => h.2 _ _ (keep m v)⟩

theorem discard (m z) (h : (payload m (select separate)).now z) :
    (payload 0 (select emptyR)).now z := by
  refine ⟨?_,?_⟩
  · intro p L Y v k w e d
    obtain ⟨Z,u,b⟩ := grows bad p L Y v
    exact False.elim (hits (h.1 bad L Z u k w e (included (b w) d)))
  intro L Z v k
  obtain ⟨W,u,w,b⟩ := coverage m v
  have j := h.2 _ _ u k
  exact False.elim (hits (j.1 bad w (below _) ((fitsMembers _ _).mpr (fun x _ => b x))))

end F17.BranchOffers
