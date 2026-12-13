import FrontierResearch.Lattice.Selection

namespace F17.Square
open Pure.Model Tags
noncomputable section


/-- For a private selection, the lower test is the spike and the
    upper test is its complement on the two private tags. -/
structure Tests (U : World) (i : Nat) (lo hi : D) (f g : Nat → Nat) : Prop where
  valid : U i
  lower : chart U lo f
  upper : chart U hi g
  force : ∀ p, Closed p → bit (obs p i bot) = 1 → subsetD lo p
  cover : ∀ j, U j → j ≠ 0 → j ≠ i → g j = 1

theorem demand {p : D} (hp : Closed p) {i} (e : bit (obs p i bot) = 1)
    {a : Tok} (h : ∀ v, codes.get i v → Covers (dom a) v)
    (r : Ent (.arr [] .ground) (cod a)) : subsetD (point a) p := by
  obtain ⟨vs,⟨us,m,t⟩,b⟩ := bitOne.mp e
  have u : p a := hp (Ent.arrow (a := .arr us (.arr vs .ground)) (b := a)
    (fun v hv => h v (t v hv)) (Ent.trans (Ent.arrow (a := .arr vs .ground)
      (b := .arr [] .ground) (fun v hv => False.elim (b v hv)) Ent.refl) r)) m
  exact fun _ le => hp le u

theorem privateTests (n m : Nat) (e : n + m = 1) :
    Tests full (n+1) (pulse n) (pulse m) (delta n) (delta m) := by
  refine ⟨by unfold full; omega,spike n,spike m,?_,?_⟩
  · intro p hp b
    exact demand hp b (a := .arr [token n] (.arr [] .ground))
      (fun _ t => ⟨token n,by simp [dom],t⟩) Ent.refl
  · intro j hj z ne
    unfold full at hj
    simp only [delta]; split <;> omega

theorem defaultTests :
    Tests full 0 (point .ground) bothTags (fun _ => 1) (fun i => delta 0 i + delta 1 i) := by
  refine ⟨by unfold full; omega,high,paired,?_,?_⟩
  · intro p hp b
    exact demand hp b (a := .ground) (fun _ t => False.elim t)
      (Ent.arrow (by simp [dom]) Ent.refl)
  · intro j hj z _
    unfold full at hj
    simp only [delta]; split <;> split <;> omega

variable {U : World}

theorem enlarge {i lo hi f g} (t : Tests U i lo hi f g) {p}
    (hp : Closed p) (e : ∀ u, Closed u → bit (obs p i u) = 0) :
    chart U (joinD p hi) g := by
  refine ⟨cj hp t.upper.1,?_⟩
  intro j hj u hu
  rw [obsJoin,t.upper.2 j hj u hu]
  by_cases m : j = i
  · subst j; rw [e u hu]; omega
  by_cases n : j = 0
  · subst j
    have le : bit (obs p 0 u) ≤ bit (obs p i u) := by
      by_cases b : obs p 0 u .ground
      · obtain ⟨vs,⟨us,h,k⟩,m⟩ := b
        have a : obs p i u .ground :=
          ⟨vs,⟨us,h,fun v hv => False.elim (k v hv)⟩,m⟩
        rw [bitOne.mpr a]; exact bound _
      · rw [bitZero.mpr b]; omega
    rw [e u hu] at le; omega
  · rw [t.cover j hj n m]
    have := bound (obs p j u); omega

theorem preserve {k} (h : callback U k) {i lo hi f g} (t : Tests U i lo hi f g)
    (s : cut k lo hi) {W : World} (w : W i) : callback W k := by
  intro p hp r
  have loEq (j) : score k j lo = score k j (point .ground) := by
    have l := transfer h t.lower t.lower j
    have u := transfer h high high j
    have := s.1
    omega
  have step (j) : score k j (p j) =
      score k j bot + bit (obs (p j) i bot) * (score k .a (point .ground) - score k .a bot) := by
    have le (j p) : score k j bot ≤ score k j p :=
      monoArg (p := bot) (q := p) (fun _ b => False.elim b) _
    by_cases b : bit (obs (p j) i bot) = 1
    · have l : score k j lo ≤ score k j (p j) := monoArg (t.force _ (hp j) b) _
      have u : score k j (p j) ≤ score k j (point .ground) := monoArg (belowHigh _) _
      rw [b,Nat.one_mul]
      have := transfer h high high j
      have z := loEq j
      have y := le .a (point .ground)
      omega
    · have z : bit (obs (p j) i bot) = 0 := by have := bound (obs (p j) i bot); omega
      have v := enlarge t (hp j) (fun u hu => (stable r w j u hu).trans z)
      have l := le j (p j)
      have u : score k j (p j) ≤ score k j (joinD (p j) hi) :=
        monoArg (p := p j) (q := joinD (p j) hi) (fun _ a => Or.inl a) _
      have := transfer h v t.upper j
      have x := s.2
      rw [z,Nat.zero_mul]
      omega
  have base := table h flat flat flat flat (fun _ _ => rfl)
  have e := r i w (diag bot) (fun _ => cb)
  simp only [balance,atTag,diag] at e
  have eq := congrArg (fun n => n * (score k .a (point .ground) - score k .a bot)) e
  simp only [Nat.add_mul] at eq
  change score k .a (p .a) + score k .b (p .b) = score k .c (p .c) + score k .d (p .d)
  have a := step .a
  have b := step .b
  have c := step .c
  have d := step .d
  omega

theorem support {k} (h : callback full k) : callback (part 1) k ∨ callback (part 2) k := by
  rcases selectTag h with s|s|s
  · exact Or.inl (preserve h (privateTests 0 1 rfl) s (Or.inr rfl))
  · exact Or.inr (preserve h (privateTests 1 0 rfl) s (Or.inr rfl))
  · exact Or.inl (preserve h defaultTests s (Or.inl rfl))

end
end F17.Square
