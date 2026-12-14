import FrontierResearch.ContinuumRequests.Projection

/-! Extract a finite list from one failed test of the whole
binder body. Its actual arguments need to survive together. -/
namespace F17.ContinuumRequests
open Instances (sign)
open Diagonal (code)

theorem vary {W : Policy} {c d : Can} (sub : ∀ x, c.holds x → d.holds x)
    (t : Ty) (ρ j x) :
    (sign true j t → holds W t (extendAt j c ρ) x → holds W t (extendAt j d ρ) x) ∧
    (sign false j t → holds W t (extendAt j d ρ) x → holds W t (extendAt j c ρ) x) := by
  induction t generalizing ρ j x with
  | var i =>
    by_cases h : i = j
    · subst i
      simp only [sign,holds,extendAt,Nat.lt_irrefl,↓reduceIte]
      exact ⟨fun _ => sub _,fun s => False.elim (by have := s trivial; contradiction)⟩
    · simp [sign,holds,extendAt,h]
  | arr a b ha hb =>
    constructor
    · exact fun p f u g r => (hb _ _ _).1 p.2 (f u g ((ha _ _ _).2 p.1 r))
    · exact fun p f u g r => (hb _ _ _).2 p.2 (f u g ((ha _ _ _).1 p.1 r))
  | all b ih =>
    constructor
    · intro p f i a q l
      rw [← next]
      exact (ih _ _ _).1 p (by rw [next]; exact f i a q l)
    · intro p f i a q l
      rw [← next]
      exact (ih _ _ _).2 p (by rw [next]; exact f i a q l)

def domains (k d : Nat) : Ty → Prop
  | .var _ => True
  | .arr a b => (sign false k a ∨ reader k 0 d a) ∧ domains k d b
  | .all b => domains (k+1) (d+1) b

variable {k d : Nat} {σ τ : Assignment} {W : Policy} {s : Palette} {t : Ty} {x : Row}

theorem change (g : follows d σ (extendAt k (full s) τ)) (j : k < d) (q) :
    follows d σ (extendAt k q τ) := by
  intro i
  have v := g i
  simp only [extendAt,if_neg (show ¬ i+d < k by omega),
    if_neg (show i+d ≠ k by omega)] at v ⊢
  exact v

theorem argument (g : follows d σ (extendAt k (full s) τ)) (j : k < d)
    (a : sign false k t ∨ reader k 0 d t) (u : good x)
    (p : holds W t (extendAt k (full s) τ) x) :
    ∃ l, contains (cover W σ l) s ∧
      ∀ i, ¬ cover W σ l i → holds W t (extendAt k (minus s i) τ) x := by
  rcases a with n|r
  · refine ⟨[],fun _ h => ?_,fun i _ =>
      (vary (W:=W) (c:=minus s i) (fun _ v => included v) t τ k x).2 n p⟩
    obtain ⟨_,e,_⟩ := h; contradiction
  let w : Entry := (t,d,⟨x .main,u .main⟩)
  have atK (q) : extendAt k q τ k = q := by simp [extendAt]
  refine ⟨[w],?_,?_⟩
  · rintro i ⟨b,e,v⟩
    have h := List.mem_singleton.mp e
    subst b
    exact projection r (agreesAbove g) (atK _) p i v
  · intro i z
    exact retain r (agreesAbove g) (agreesAbove (change g j _)) (atK _) (atK _) p
      (fun v => z ⟨w,by simp,v⟩)

theorem failure (g : follows d σ (extendAt k (full s) τ)) (j : k < d)
    (a : domains k d t) (p : ¬ holds W t (extendAt k (full s) τ) x) :
    ∃ l, contains (cover W σ l) s ∧
      ∀ i, ¬ cover W σ l i → ¬ holds W t (extendAt k (minus s i) τ) x := by
  induction t generalizing k d τ x with
  | var m =>
    refine ⟨[],fun _ h => ?_,fun i _ h => p ?_⟩
    · obtain ⟨_,e,_⟩ := h; contradiction
    by_cases e : m = k
    · subst m
      simp only [holds,extendAt,Nat.lt_irrefl,↓reduceIte] at h ⊢
      exact included h
    simpa [holds,extendAt,e] using h
  | arr b t _ ih =>
    have v : ∃ y, good y ∧ holds W b (extendAt k (full s) τ) y ∧
        ¬ holds W t (extendAt k (full s) τ) (act x y) := by
      apply Classical.byContradiction
      intro z
      exact p fun y c h => Classical.byContradiction fun f => z ⟨y,c,h,f⟩
    obtain ⟨y,c,h,f⟩ := v
    obtain ⟨l,u,w⟩ := argument g j a.1 c h
    obtain ⟨m,e,z⟩ := ih g j a.2 f
    refine ⟨l++m,?_,?_⟩
    · rintro i ⟨r,q,b⟩
      exact (List.mem_append.mp q).elim (fun h => u i ⟨r,h,b⟩) (fun h => e i ⟨r,h,b⟩)
    · intro i out v
      apply z i _ (v y c (w i ?_))
      · exact fun ⟨r,q,b⟩ => out ⟨r,List.mem_append.mpr (.inr q),b⟩
      · exact fun ⟨r,q,b⟩ => out ⟨r,List.mem_append.mpr (.inl q),b⟩
  | all t ih =>
    have v : ∃ b : Ty, b.ok 0 ∧ ∃ q, W b q ∧
        ¬ holds W t (extendAt 0 q (extendAt k (full s) τ)) (act x (diag (code b))) := by
      apply Classical.byContradiction
      intro z
      exact p fun b o q u => Classical.byContradiction fun f => z ⟨b,o,q,u,f⟩
    obtain ⟨b,o,q,u,f⟩ := v
    have h := follow g q
    rw [← next] at f h
    obtain ⟨l,e,z⟩ := ih h (Nat.succ_lt_succ j) a f
    exact ⟨l,e,fun i r y => z i r (by rw [next]; exact y b o q u)⟩

theorem restore (g : follows d σ τ) (a : domains 0 (d+1) t) (e : ¬ exceptional W σ s)
    (p : ∀ i, s i → holds W t (extendAt 0 (minus s i) τ) x) :
    holds W t (extendAt 0 (full s) τ) x := by
  apply Classical.byContradiction
  intro f
  obtain ⟨l,u,z⟩ := failure (follow g _) (Nat.zero_lt_succ _) a f
  exact e ⟨l,funext fun i => propext ⟨u i,fun v => Classical.byContradiction
    fun n => z i n (p i v)⟩⟩

end F17.ContinuumRequests
