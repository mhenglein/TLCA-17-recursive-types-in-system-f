import FrontierResearch.LimitedOffers.Menu

/-! At the world of the return, both maps can be retested. For the new option use the empty choice at the root and a matching constant at each tip. -/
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

variable {a : Nat}

theorem discard {i : World} (t : Tip) (w : reaches i (some t))
    (v : some t ≠ some (0,false)) (z) (p : payload (menu a) corner i z) :
    payload (menu 0) zero i z := by
  intro L Z g k
  obtain ⟨Q,u,b⟩ := totalTip (overlap a _ _ g) t
  have f := p _ _ u k _ w ((fitsMembers _ _).mpr (fun x _ => b x))
  exact False.elim (v f)

theorem replace {L X} (u : (menu a).permits L X) (i : World) :
    ∃ Y, (menu 0).permits L Y ∧ fromHere i Y X ∧
      ∀ z, payload (menu a) X i z → payload (menu 0) Y i z := by
  by_cases h : (menu 0).permits L X
  · exact ⟨X,h,same i X,fun _ p _ _ e => p _ _ (overlap a _ _ e)⟩
  rcases u with ⟨f,rfl|⟨j,rfl,e|⟨_,b,rfl⟩⟩⟩
  · exact False.elim (h ((menu 0).all _ f))
  · exact False.elim (h (chosen (.inl e)))
  have o : (menu 0).permits (label j) zero := chosen (.inl (.inr (.inr ⟨b,.inl rfl⟩)))
  have r : fromHere i zero corner := fun _ _ _ e => False.elim e
  cases i with
  | none => exact ⟨_,o,r,discard (0,true) (below _) (by decide)⟩
  | some t =>
    by_cases k : some t = some (0,false)
    · refine ⟨full,chosen (.inl (.inr (.inr ⟨b,.inr rfl⟩))),?_,?_⟩
      · intro p w _ _
        exact (last w).trans k
      exact fun _ _ _ _ _ _ _ _ _ => trivial
    exact ⟨_,o,r,discard t (here _) k⟩

theorem forward {X U : Mark} {k w} (e : reaches k w) (x) (g : arr forest X U k x) :
    arr forest X U w x := fun _ h => g _ (chain e h)

theorem rerun (a U A i) :
    fromHere i (handler (menu 0) U A) (handler (menu a) U A) := by
  intro j _ p h L X r t k x m l y n w e b
  obtain ⟨Y,v,g,f⟩ := replace r w
  have s := chain y e
  have m' := included (variance g (same w U) w (here _))
    (included (forward s) m)
  have n' := included (variance g (same w A) w (here _))
    (included (forward e) n)
  exact h _ _ v t w (chain x s) m' w (here _) n' w (here _) (included f b)

theorem thin (a X i) :
    fromHere i (layer (menu a) X) (layer (menu 0) X) := by
  intro j h z u L A v f
  exact variance (rerun a X A i) (same i A) j h _ (u L A (overlap a _ _ v) f)

end F17.LimitedOffers
