import FrontierResearch.PackageDepth.Stable

/-! A closed type stable at successive levels yields a stable package at the upper level. With one request only the quiet change is needed. -/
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

variable {s : Ty}

theorem inheritStable (o : s.ok 0) (h : Stable A s) (hs : Stable (step A) s) :
    Stable (step A) (box s) := by
  intro m z v
  unfold sees at *
  rw [atBox _ _ o,packAt] at v ⊢
  exact fun j e _ _ k f g => v j e _ _ (common m k) f (includeBag (sameField h hs m _ j) g)

def quiet (A : Frame) (m : Nat) (x : Node) :=
  ∀ L X, allows A m L X → fits L (forest.ty.arg x) →
    ∃ K, allows A 0 K X ∧ fits K (forest.ty.arg x)

theorem eitherQuiet (A : Frame) (x : Node) : quiet A 4 x ∨ quiet A 5 x := by
  by_cases e : forest.ty.arg x = 0
  · exact .inl (fun _ _ v _ => ⟨_,.inl ⟨rfl,allowedOK v⟩,by rw [e];exact fitsEmpty _⟩)
  obtain ⟨j,b⟩ := ChoiceUnions.hasItem e
  have h (i : Nat) (a : ¬changeAt A i j) : quiet A i x := by
    intro L X u f
    rcases classify (i := none) (A := A) (m := i) u with q|⟨_,k,rfl,c,_⟩
    · exact ⟨_,q,f⟩
    have t : j = k := (fitsMembers _ _).mp f j b
    exact False.elim (a (t.symm ▸ c))
  by_cases r : changeAt A 4 j
  · exact .inr (h _ (by unfold changeAt at *;omega))
  exact .inl (h _ r)

theorem quietField (h : Stable (step A) s) {x} (v : quiet A m x)
    (b : field (step A) 0 (value (step A) 0 s) Y i x) :
    field (step A) m (value (step A) m s) Y i x := by
  rw [fieldAt] at b ⊢
  intro j e L X u f g
  have c : ∃ K, offers A 0 j K X ∧ fits K (forest.ty.arg x) := by
    rcases j with _|⟨_,_⟩
    · exact v _ _ u f
    exact ⟨_,u,f⟩
  obtain ⟨K,a,k⟩ := c
  exact b j e _ _ a k ⟨includeBag (variance (same _ _) (toBase h m) j) g.1,
    includeBag (thin m (same _ _) _) g.2⟩

theorem singleRead (o : s.ok 0) (h : Stable (step A) s) {x}
    (b : EmptyPath.requests forest z = single x) (v : quiet A m x)
    (w : sees (step A) m (box s) z) : sees (step A) 0 (box s) z := by
  unfold sees at *
  rw [atBox _ _ o,packAt,b] at w ⊢
  intro j e _ _ u f g
  exact w j e _ _ (common m u) f ((fitsOne _ _).mpr (quietField h v ((fitsOne _ _).mp g)))

theorem blocked (o : s.ok 0) (h : Stable (step A) s) (a : EmptyPath.emptyPath z)
    (k : rigid forest (box s) z) : ¬Fails (step A) (box s) z := by
  rintro ⟨r,l,n⟩
  obtain ⟨x,t,_⟩ := LimitedOffers.unique o (a _ .start) k
  rcases eitherQuiet A x with v|v
  · exact n (singleRead o h t v r)
  exact n (singleRead o h t v l)

end F17.PackageDepth
