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

theorem omitted {k n : Nat} (a : k ≤ n) (f : Fin k → Fin (n+1)) :
    ∃ i, ∀ j, i ≠ f j := by
  apply Classical.byContradiction
  intro no
  have sub : List.finRange (n+1) ⊆ (List.finRange k).map f := by
    intro i _
    obtain ⟨j,h⟩ := Classical.not_forall.mp (fun s => no ⟨i,s⟩)
    exact List.mem_map.mpr ⟨j,List.mem_finRange _,(Classical.not_not.mp h).symm⟩
  have v := (List.nodup_finRange _).length_le_of_subset sub
  simp only [List.length_map,List.length_finRange] at v
  omega

/-- The list of tests may repeat rows. One program works on the entire list,
even if each occurrence chooses its own web and seed. -/
theorem smaller {k n : Nat} (a : k ≤ n) (f : Fin k → Fin (n+1)) :
    ∃ e, Embeds 0 (U n) (U n) e e ∧ ∀ (w : Fin k → Web) (z : Terms w) j,
      trace (w j) e e (exampleAt (w j) (z j) n (f j) false)
        (exampleAt (w j) (z j) n (f j) true) := by
  obtain ⟨i,g⟩ := omitted a f
  obtain ⟨e,h,m⟩ := proper i
  exact ⟨e,h,fun w z j => m _ _ _ (g j)⟩

end F17.FamilyTraces
