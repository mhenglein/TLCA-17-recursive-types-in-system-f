import FrontierResearch.Tags.Witness
import FrontierResearch.Split

namespace F17.Tags
open Pure.Model

theorem small (t : Ty) (us : List Nat) (size : us.length ≤ count t) :
    holds codes (fun i => i ∈ 0 :: us) (P t) initial (point (test (P t))) := by
  apply Classical.byContradiction
  intro e
  have h : List.range (count t + 2) ⊆ (0 :: us) := by
    intro j hj
    cases j with
    | zero => simp
    | succ i =>
      have hi := List.mem_range.mp hj
      exact needs _ _ e i (by simp [P,count]; omega)
  have le := List.nodup_range.length_le_of_subset h
  simp only [List.length_range,List.length_cons] at le
  omega

theorem closedMap {n t m} (h : Has n [] m t) {ρ} (r : Valid ρ) {W : World} (w : W 0) :
    holds codes W t initial (val m (fun _ => bot) ρ) :=
  fundamental h w (fun _ => cb) r (fun _ => ⟨0,w,rfl⟩) (by intro i a e; simp at e)

/-- Only the type of the carrier is restricted. The proposed programs
    can make arbitrary impredicative instantiations. -/
theorem noEmbedding {n t c d} (p : eligible t) (h : Embeds n (P t) t c d) : False := by
  let ρ : Env := fun _ => point (test (P t))
  let ξ : Env := fun _ => bot
  have r : Valid ρ := fun _ => cp _
  have g : Valid ξ := fun _ => cb
  have pass : holds codes allTags t initial (ap (val c ξ ρ) (ρ 0)) := by
    apply Classical.byContradiction
    intro e
    obtain ⟨us,le,k⟩ := support p e
    let W : World := fun i => i ∈ 0 :: us
    exact k W (fun i hi => List.mem_cons_of_mem _ hi)
      (closedMap h.code r (W := W) (by simp [W]) (ρ 0) (r 0) (small t us le))
  have out := closedMap h.decode r (W := allTags) trivial _
    (closedAp (closedVal c g r) (ρ 0)) pass
  have eq := sound h.left g r
  change ap (val d ξ ρ) (ap (val c ξ ρ) (ρ 0)) = ρ 0 at eq
  change holds codes allTags (P t) initial (ap (val d ξ ρ) (ap (val c ξ ρ) (ρ 0))) at out
  rw [eq] at out
  exact fails _ out

/-- Example with a negative inner quantifier. -/
theorem negativeArgument : eligible (.all (.arr I (.var 0))) := by
  simp [eligible, I, uniform]

/-- The first missing shape has a positive quantifier under two domains. -/
theorem nestedBoundary : ¬ eligible (.arr (.arr I (.var 0)) (.var 0)) := by
  simp [eligible, I, uniform]

end F17.Tags
