import FrontierResearch.Interaction.Live
import FrontierResearch.Axes.Programs
import FrontierResearch.Markers.Reflect

/-! A passing value can avoid any prescribed nonempty lower bound.
Use one type argument on the spine and one spare input position. -/
namespace F17.Interaction
open Pure.Model Tags Axes

theorem spare (a : Tok) : ∃ j, req j a = [] := by
  cases a with
  | ground => exact ⟨0,rfl⟩
  | arr _ b =>
    obtain ⟨j,h⟩ := spare b
    exact ⟨j+1,h⟩

theorem passesUnder {n i x} (h : binder n i) (u : Height.sub x (Axes.E i)) (ρ) :
    holds codes only n ρ x := by
  induction n generalizing i x ρ with
  | var _ => exact False.elim h
  | arr a b _ ih =>
    cases i with
    | zero => exact False.elim h
    | succ i =>
      intro y _ _
      apply ih h
      simpa only [skipAp] using u.app (.refl y)
  | all b ih =>
    cases i with
    | zero =>
      rintro _ (rfl : _ = 0) _
      have eq : ap x bot = bot := by
        apply eqOfBoth _ (fun _ e => False.elim e)
        have m := u.app (.refl bot)
        rwa [emptyAp] at m
      rw [codes.zero,eq]; exact basic _ _ _ _
    | succ i =>
      intro j _ c
      apply ih h
      simpa only [skipAp] using u.app (.refl (codes.get j))

theorem outside {n l} (ok : Ty.ok 0 n) (e : l ≠ bot) :
    ∃ x, Closed x ∧ Pass n x ∧ x ≠ bot ∧ ¬ Height.sub l x := by
  have a : ∃ t, l t := by
    apply Classical.byContradiction
    intro w
    exact e (funext fun t => propext ⟨fun h => False.elim (w ⟨t,h⟩),False.elim⟩)
  obtain ⟨t,m⟩ := a
  obtain ⟨j,v⟩ := spare t
  obtain ⟨i,g⟩ := List.exists_mem_of_ne_nil (l := slots n) (by
    intro a
    have b := Markers.positive ok
    rw [← Axes.length,a] at b
    contradiction)
  let x := Axes.cap (Axes.E i) (Axes.E j)
  have z : x (merge (token i) (token j)) := by
    constructor <;> simp [Axes.E,merged,single]
  exact ⟨x,Axes.closedCap (primeE i).closed (primeE j).closed,
    passesUnder ((index n i).mp g) (fun _ h => h.1) env,fun eq => show bot (merge (token i) (token j)) from eq ▸ z,
    fun h => (h _ m).2 v⟩

end F17.Interaction
