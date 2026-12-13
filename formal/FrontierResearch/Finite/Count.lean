import FrontierResearch.Finite.Family

/-! For each word use the greatest term inputs. Every key seen
on any other inputs is still present at those greatest inputs. -/
namespace F17.Finite
open Pure.Model Diagonal
open Tags (ap cp bot finAp constFin)
open Tags.Boundary (finId)
open Joins (palette omitOne)
open Fibre (hi)

theorem fewer {W U : Policy} (z : ∀ t p, U t p → W t p) {q d f}
    (h : accepts W q d f) : accepts U q d f := by
  induction d generalizing f with
  | zero => exact h
  | succ d ih => exact fun t o p v x c b => ih (h t o p (z _ _ v) x c b)

theorem remove {W k d f i} (a : Alphabet W k) (h : accepts W palette d f)
    (z : ∀ s ∈ words k d, ¬ read hi s f (key i)) :
    accepts W (omitOne i) d f := by
  induction d generalizing f with
  | zero =>
    change (omitOne i).holds f
    rcases (show palette.holds f from h) with rfl|⟨j,rfl⟩
    · exact .inl rfl
    exact .inr ⟨j,fun e => z vv (by simp [words]) ((hit j i).mpr e),rfl⟩
  | succ d ih =>
    intro t o p v x c b
    apply ih (h t o p v x c b)
    intro s m q
    apply z (.arr t s) (step.mpr ⟨t,a.only t p v,s,m,rfl⟩)
    exact (readFin hi s (finAp (constFin (ap f (code t))) finId)).mono
      (y := hi) (fun u _ => Square.greatest u) q

noncomputable def label (y : D) : Ty := by
  classical
  exact if h : ∃ j, y = code j then h.choose else vv

theorem uniqueLabel {y i} (p : palette.holds y) (h : y (key i)) : label y = i := by
  rcases p with rfl|⟨j,rfl⟩
  · exact False.elim h
  have b : ∃ t, code j = code t := ⟨j,rfl⟩
  rw [label,dif_pos b]
  apply (hit _ _).mp
  rw [← b.choose_spec]
  exact h

theorem spare {W k d f} (a : Alphabet W k) (u : k.Nodup) (m : k.length = 4)
    (h : accepts W palette d f) :
    ∃ i ∈ words k (d+1), accepts W (omitOne i) d f := by
  obtain ⟨i,v,g⟩ := missing u m d (fun s => label (read hi s f))
  refine ⟨i,v,remove a h ?_⟩
  intro s b e
  exact g (List.mem_map.mpr ⟨s,b,uniqueLabel (atWord a h b (show Closed hi from cp _)) e⟩)

end F17.Finite
