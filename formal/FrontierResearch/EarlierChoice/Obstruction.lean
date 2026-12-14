import FrontierResearch.EarlierChoice.Demand

/-! A single semantic input works against every storage map and every decoder. Even a different program per map request cannot explain a trace of the stated form. -/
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
variable {s : Ty} {z t : Node} {e d r : Tm}

theorem accepted (o : s.ok 0) {j b} (p : Pair)
    (a : ChoiceUnions.test (policy p) (box s) none (record forest j (single (read t)) b))
    (w : fits (fun x => Accept s t x p) j) :
    sees p (box s) (record forest j (single (read t)) b) := by
  rw [← isOld,boxAt o] at a
  change (see p (box s) emptyV).now _
  rw [boxAt o]
  refine ⟨a,fun L X v h => ⟨a L X.thenAt (remains p v) h,?_⟩⟩
  simp only [record,require,ask,Slot.left,Slot.right,fitsOne]
  intro g
  have m := g.2 (nothing _) (only t) (.inl ⟨rfl,liveOnly t⟩)
    (by rw [Slot.left];exact fitsEmpty _)
  rw [Slot.right] at m
  have y := m.2 (by rw [Slot.left];exact w)
  rw [Slot.right] at y
  have k := y.2 (by rw [Slot.left,fitsOne,child _ _ _ (liveOnly t)]; rfl)
  rwa [Slot.right] at k

theorem obstruction (o : s.ok 0) (h : Simple s) (a : Hidden (box s) t)
    (c : Has 0 [] e (.arr (T (box s)) (box s))) (u : Has 0 [] d (.arr (box s) (T (box s))))
    (j b) (g : trace forest e d (read t) (record forest j (single (read t)) b)) :
    ¬fits (available (box s) s) j := by
  intro k
  have v := through (raise a) c u g
  apply noSmall
  intro p l
  exact (demands h a k p l).map fun q y => (v.now _).mp (accepted o _ (v.late _) y)

theorem noTrace (o : s.ok 0) (h : Simple s) (v : StarSignal s z)
    (f : Has 0 [] r (.arr (box s) s)) (u : Has 0 [] d (.arr (box s) (T (box s))))
    (q) : ¬trace forest (store s r) d (read (item z)) q := by
  intro a
  obtain ⟨j,b,rfl,k⟩ := (entry o f _ _ _).mp a.1
  exact obstruction o h (hide o v) (stored o f).2 u j b a (supplyMap f k)

theorem noSplit (o : s.ok 0) (h : Simple s) (v : StarSignal s z)
    (f : Has 0 [] r (.arr (box s) s)) : ¬Embeds 0 (T (box s)) (box s) (store s r) d := by
  intro u
  obtain ⟨q,k⟩ := ExactResources.existsTrace forest u (read (item z))
  exact noTrace o h v f u.decode q k

end F17.EarlierChoice
