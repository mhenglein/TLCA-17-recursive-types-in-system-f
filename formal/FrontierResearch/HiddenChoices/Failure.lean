import FrontierResearch.HiddenChoices.Closure

namespace F17.HiddenChoices
open ContinuumRequests
open Instances (sign)
open Diagonal (code)

def domains (k d : Nat) : Ty → Prop
  | .var _ => True
  | .arr a b => (sign false k a ∨ operation k 0 d a) ∧ domains k d b
  | .all b => domains (k+1) (d+1) b

variable {W : Policy} {s u : Palette} {σ τ : Assignment} {k d : Nat}
  {b : Ty} {x : Row}

theorem update (g : follows d σ (extendAt k (allOf s) τ)) (j : k < d) (q) :
    follows d σ (extendAt k q τ) := by
  intro i
  have v := g i
  simp only [extendAt,if_neg (show ¬ i+d < k by omega),
    if_neg (show i+d ≠ k by omega)] at v ⊢
  exact v

theorem emptyStable (W σ t) : stable W σ [] t := by simp [stable]

theorem takeArg (w : prepared W) (g : follows d σ (extendAt k (allOf s) τ)) (j : k < d)
    (a : sign false k b ∨ operation k 0 d b) (c : good x)
    (h : holds W b (extendAt k (allOf s) τ) x) :
    ∃ l, stable W σ l s ∧ ∀ u, contains u s → stable W σ l u →
      holds W b (extendAt k (V s u) τ) x := by
  rcases a with n|r
  · refine ⟨[],emptyStable _ _ _,fun u m _ =>
      (vary (W:=W) (c:=V s u) (d:=allOf s) (fun _ v => enlarge m v) b τ k x).2 n h⟩
  have atK (q) : extendAt k q τ k = q := by simp [extendAt]
  exact ⟨[item b d k x c],captures w j r g (atK _) c h,fun _ m t =>
    keepItem r g (atK _) c h m t (update g j _) (atK _)⟩

theorem failure (w : prepared W) (g : follows d σ (extendAt k (allOf s) τ)) (j : k < d)
    (a : domains k d b) (p : ¬ holds W b (extendAt k (allOf s) τ) x) :
    ∃ l, stable W σ l s ∧ ∀ u, contains u s → stable W σ l u →
      ¬ holds W b (extendAt k (V s u) τ) x := by
  induction b generalizing k d τ x with
  | var i =>
    refine ⟨[],emptyStable _ _ _,fun _ m _ h => p ?_⟩
    by_cases e : i = k
    · subst i
      simp only [holds,extendAt,Nat.lt_irrefl,↓reduceIte] at h ⊢
      exact enlarge m h
    simpa [holds,extendAt,e] using h
  | arr a' b _ ih =>
    have v : ∃ y, good y ∧ holds W a' (extendAt k (allOf s) τ) y ∧
        ¬ holds W b (extendAt k (allOf s) τ) (act x y) := by
      apply Classical.byContradiction
      intro z
      exact p fun y c h => Classical.byContradiction fun f => z ⟨y,c,h,f⟩
    obtain ⟨y,c,h,f⟩ := v
    obtain ⟨l,u,r⟩ := takeArg w g j a.1 c h
    obtain ⟨m,e,z⟩ := ih g j a.2 f
    exact ⟨l++m,splitList.mpr ⟨u,e⟩,fun t s b h =>
      z t s (splitList.mp b).2 (h _ c (r t s (splitList.mp b).1))⟩
  | all b ih =>
    have v : ∃ i : Ty, i.ok 0 ∧ ∃ q, W i q ∧
        ¬ holds W b (extendAt 0 q (extendAt k (allOf s) τ)) (act x (diag (code i))) := by
      apply Classical.byContradiction
      intro z
      exact p fun i o q u => Classical.byContradiction fun f => z ⟨i,o,q,u,f⟩
    obtain ⟨i,o,q,u,f⟩ := v
    have h := follow g q
    rw [← next] at f h
    obtain ⟨l,e,z⟩ := ih h (Nat.succ_lt_succ j) a f
    exact ⟨l,e,fun t m r y => z t m r (by rw [next]; exact y i o q u)⟩

theorem restore (w : prepared W) (g : follows d σ τ) (a : domains 0 (d+1) b)
    (e : ¬ exceptional W σ s)
    (p : ∀ u, contains u s → u ≠ s → holds W b (extendAt 0 (V s u) τ) x) :
    holds W b (extendAt 0 (allOf s) τ) x := by
  apply Classical.byContradiction
  intro f
  obtain ⟨l,t,z⟩ := failure w (follow g _) (Nat.zero_lt_succ _) a f
  have v : contains (closure W σ l) s := fun _ h => h s t
  exact z _ v (closedUnder W σ l) (p _ v (fun b => e ⟨l,b⟩))

end F17.HiddenChoices
