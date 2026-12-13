import FrontierResearch.Probes.Control

/-! Remove just one answer from a candidate. A binder with direct
inputs can force retention of at most one answer per such input. -/
namespace F17.Joins
open Pure.Model Diagonal
open Tags (Can bot ap extendAt next)
open Instances (sign)
open Probes (width)

def palette : Can := ⟨fun x => x = bot ∨ ∃ k, x = code k, .inl rfl⟩
def omitOne (i : Ty) : Can := ⟨fun x => x = bot ∨ ∃ k, k ≠ i ∧ x = code k, .inl rfl⟩

theorem subset (i x) (p : (omitOne i).holds x) : palette.holds x := by
  rcases p with e|⟨k,_,e⟩
  · exact .inl e
  · exact .inr ⟨k,e⟩

theorem absentKey {i x} (p : (omitOne i).holds x) : ¬ x (key i) := by
  rcases p with rfl|⟨k,z,rfl⟩
  · exact fun a => a
  · exact fun a => z ((hit k i).mp a)

theorem low {x} (p : palette.holds x) : ¬ x .ground := by
  rcases p with rfl|⟨k,rfl⟩
  · exact fun a => a
  · intro h
    have z : k = .var 0 := (hit _ _).mp (Ent.trans h (Square.greatest _))
    have u : k = .var 1 := (hit _ _).mp (Ent.trans h (Square.greatest _))
    rw [z] at u
    contradiction

def direct (j : Nat) : Ty → Prop
  | .var _ => True
  | .arr a b => (a = .var j ∨ sign false j a) ∧ direct j b
  | .all b => direct (j+1) b

theorem keepInput {W σ j x a} (k : a = Ty.var j ∨ sign false j a)
    (p : holds W a (extendAt j palette σ) x) :
    ∃ t, ∀ i, i ≠ t → holds W a (extendAt j (omitOne i) σ) x := by
  rcases k with rfl|s
  · simp only [holds,extendAt,Nat.lt_irrefl,↓reduceIte] at p ⊢
    rcases p with e|⟨t,e⟩
    · exact ⟨vv,fun _ _ => .inl e⟩
    · exact ⟨t,fun _ h => .inr ⟨t,Ne.symm h,e⟩⟩
  · exact ⟨vv,fun i _ => (vary (subset i) _ _ _ _).2 s p⟩

theorem failure {W σ j x t} (k : direct j t)
    (p : ¬ holds W t (extendAt j palette σ) x) :
    ∃ l : List Ty, l.length ≤ width t ∧
      ∀ i, i ∉ l → ¬ holds W t (extendAt j (omitOne i) σ) x := by
  induction t generalizing σ j x with
  | var n =>
    refine ⟨[],Nat.le_refl _,fun i _ q => p ?_⟩
    by_cases h : n = j
    · subst n
      simp only [holds,extendAt,Nat.lt_irrefl,↓reduceIte] at q ⊢
      exact subset i x q
    · simpa [holds,extendAt,h] using q
  | arr a b _ ih =>
    by_cases e : ∃ y, Closed y ∧ holds W a (extendAt j palette σ) y ∧
        ¬ holds W b (extendAt j palette σ) (ap x y)
    · obtain ⟨y,hy,u,v⟩ := e
      obtain ⟨r,g⟩ := keepInput k.1 u
      obtain ⟨l,d,z⟩ := ih k.2 v
      refine ⟨r::l,Nat.succ_le_succ d,?_⟩
      intro i m q
      exact z i (fun h => m (List.mem_cons_of_mem _ h))
        (q y hy (g i (fun h => m (List.mem_cons.mpr (.inl h)))))
    exact False.elim (p fun y v h => Classical.byContradiction (fun n => e ⟨y,v,h,n⟩))
  | all b ih =>
    by_cases e : ∃ s, Ty.ok 0 s ∧ ∃ c, W s c ∧
        ¬ holds W b (extendAt 0 c (extendAt j palette σ)) (ap x (code s))
    · obtain ⟨s,o,c,h,v⟩ := e
      rw [← next] at v
      obtain ⟨l,d,z⟩ := ih k v
      refine ⟨l,d,?_⟩
      intro i m q
      apply z i m
      rw [next]
      exact q s o c h
    exact False.elim (p fun s o c h => Classical.byContradiction (fun v => e ⟨s,o,c,h,v⟩))

theorem restore {W σ j x t l} (k : direct j t) (d : List.Nodup l) (n : width t < l.length)
    (p : ∀ i ∈ l, holds W t (extendAt j (omitOne i) σ) x) :
    holds W t (extendAt j palette σ) x := by
  apply Classical.byContradiction
  intro h
  obtain ⟨u,m,z⟩ := failure k h
  have e : l ⊆ u := fun {i} v => Classical.byContradiction (fun y => z i y (p i v))
  exact Nat.not_lt_of_ge (Nat.le_trans (d.length_le_of_subset e) m) n

end F17.Joins
