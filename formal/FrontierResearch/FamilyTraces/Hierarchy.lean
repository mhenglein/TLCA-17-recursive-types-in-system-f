import FrontierResearch.FamilyTraces.Program
import FrontierResearch.FamilyTraces.Uniform

/-! Every proper subfamily lies on a genuine involution. One typed encoder cannot realize even the forward table entries of the whole family. -/
namespace F17.FamilyTraces
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports)
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
variable {ι : Type} {A B R : ι → Type} [∀ i, Cost (R i)] {w : ι → Web}

def free (w : ι → Web) : Menu w where
  permits _ _ := True
  all _ := trivial

theorem impossible (n) (w : Fin (n+1) → Web) (z : Terms w) {e : Tm}
    (h : Has 0 [] e (.arr (U n) (U n)))
    (k : ∀ i, table (w i) e (exampleAt (w i) (z i) n i true)
      (single (exampleAt (w i) (z i) n i false))) : False := by
  let σ : Nat → Test w := fun _ _ => False
  apply oddNone n
  apply (common (free w) σ z n (row true n)).mp
  apply entry h (free w) σ _ _ k
  exact (atSingles _ _).mpr ((common (free w) σ z n (row false n)).mpr (evenAll n))

theorem proper {n} (i : Fin (n+1)) :
    ∃ f, Embeds 0 (U n) (U n) f f ∧ ∀ (W : Web) z j, i ≠ j →
      trace W f f (exampleAt W z n j false) (exampleAt W z n j true) :=
  ⟨_,involution n (if i.val = 0 then n else i.val-1),fun W z j => actual W z n i j⟩

theorem hierarchy (n) (W : Web) (z : W.D) :
    ∃ (a : Ty) (p q : Fin (n+1) → W.D),
      a.ok 0 ∧ (∃ v, Has 0 [] v a) ∧
      (∀ i, ∃ f, Embeds 0 a a f f ∧ ∀ j, i ≠ j → trace W f f (p j) (q j)) ∧
      ¬∃ e, Has 0 [] e (.arr a a) ∧ ∀ i, table W e (q i) (single (p i)) := by
  refine ⟨U n,fun i => exampleAt W z n i false,fun i => exampleAt W z n i true,
    uo n,inhabited n,?_,?_⟩
  · intro i
    obtain ⟨f,h,k⟩ := proper i
    exact ⟨f,h,k W z⟩
  rintro ⟨e,h,k⟩
  exact impossible n (fun _ => W) (fun _ => z) h k

end F17.FamilyTraces
