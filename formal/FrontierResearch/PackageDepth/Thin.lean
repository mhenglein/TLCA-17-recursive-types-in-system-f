import FrontierResearch.PackageDepth.Now

/-! A demanded type available in either copy is available in the other. There it can supply a whole bag at a later world. -/
namespace F17.PackageDepth
open SwappedModels (add front next head tail)
open ExactResources (Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports supports offerSupport oneSupply zeroSupply addSupply)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M alg)
open ChoiceUnions (label y d need use omitArg atLabel)
open EarlierChoice (box)
open NestedChoices (F)
open ChargedTests (rigid)
variable {A : Frame} {m k : Nat} {i j : Pt A} {U B X Y : Tab A} {L : Labels} {z : Node}

theorem common (m) (h : offers A 0 i L X) : offers A m i L X := by
  rcases i with _|⟨b,j⟩
  · rcases h with g|⟨k,rfl,f|⟨a,_⟩⟩
    · exact .inl g
    · exact .inr ⟨_,rfl,.inl f⟩
    simp [changeAt] at a
  exact h

theorem elsewhere (m) (h : offers A 0 i L X) :
    ∃ w U, offers A m (some (none,w)) L U ∧ ∀ z, U (some (none,w)) z := by
  have a : ∃ j V, A.permits 0 j L V := by
    rcases i with _|⟨b,j⟩
    · exact ⟨A.root,_,follow h none _⟩
    exact ⟨j,A.matchAt h.2 0⟩
  obtain ⟨_,_,v⟩ := a
  obtain ⟨w,P,_,b,g⟩ := A.cover v
  exact ⟨w,spread A P,⟨reachSpread (A.valid b),b⟩,g⟩

theorem discard (m z) (h : payload (step A) m (select A chosen) none z) :
    payload (step A) 0 (select A nilR) none z := by
  intro j e L X v f
  obtain ⟨w,U,u,b⟩ := elsewhere m v
  have t := h _ trivial _ _ u f _ ((step A).refl _) ((fitsMembers _ _).mpr (fun x _ => b x))
  exact False.elim (t rfl)

theorem payloadDown (m) (X : Tab A) :
    Inc (step A) (payload (step A) m X) (payload (step A) 0 X) :=
  fun _ _ h _ e _ _ v => h _ e _ _ (common m v)

theorem oldAt (m) (h : old A k X) : offers A m none (label k) X :=
  .inr ⟨k,rfl,.inl h⟩

theorem fewer (a : slot A k) : offers A 0 none (label k) (select A nilR) :=
  oldAt _ (.inr (.inl ⟨a,.inl rfl⟩))
theorem more (a : slot A k) : offers A 0 none (label k) (select A both) :=
  oldAt _ (.inr (.inl ⟨a,.inr rfl⟩))

theorem classify (v : offers A m i L X) :
    offers A 0 i L X ∨
      i = none ∧ ∃ k, L = label k ∧ changeAt A m k ∧ X = select A chosen := by
  rcases i with _|⟨b,j⟩
  · rcases v with a|⟨k,rfl,g|⟨a,t⟩⟩
    · exact .inl (.inl a)
    · exact .inl (oldAt _ g)
    exact .inr ⟨rfl,k,rfl,a,t⟩
  exact .inl v

theorem keepStep (m) (h : Inc (step A) U B) (W) :
    Inc (step A) (handle (step A) 0 B W) (handle (step A) m U W) := by
  intro i z g
  rw [handleAt] at g ⊢
  intro j e L X v f r
  rcases classify v with a|⟨rfl,k,rfl,u,rfl⟩
  · exact g j e _ _ a f ⟨includeBag (variance (same _ _) h j) r.1,r.2.1,
      includeBag (payloadDown _ _ _) r.2.2⟩
  have b : Inc (step A) (select A nilR) (select A chosen) := by
    rintro (_|⟨_,_⟩) _ w <;> exact False.elim w
  exact g _ e _ _ (fewer (u.imp And.right And.right)) f
    ⟨includeBag (variance b h _) r.1,includeBag (variance b (same _ _) _) r.2.1,
      includeBag (discard m) r.2.2⟩

theorem thin (m) (h : Inc (step A) U B) :
    Inc (step A) (layer (step A) m U) (layer (step A) 0 B) :=
  fun _ _ a _ e _ _ v f j k g => a _ e _ _ (common m v) f j k (includeBag (keepStep m h _ _) g)

end F17.PackageDepth
