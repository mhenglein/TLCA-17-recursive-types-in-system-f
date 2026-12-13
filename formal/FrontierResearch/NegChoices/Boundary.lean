import FrontierResearch.NegChoices.Sparse

/-! At ((∀Z.Z→B)→B)→B the unrestricted admission statement is
false. This concerns semantic arguments and the unchanged policies. -/
namespace F17.NegChoices.Boundary
open Pure.Model Arrays
open Probes (spike offTag)
open Tags (ap absD eval cp bot cb apBot)

variable {k : Lists} {p : Nat → Ty → Prop}

def colored (u : ∀ m, Matching (k m) (p m)) : Row
  | (_,none) => bot
  | (m,some j) => if j ∈ (u m).used then spike ((u m).color j) else bot

theorem goodColors (u : ∀ m, Matching (k m) (p m)) :
    good (colored u) := by
  rintro ⟨m,_|i⟩
  · exact cb
  · simp only [colored]; split
    · exact cp _
    exact cb

theorem fullColors {W} (a : Alphabet W k) (u : ∀ m, Matching (k m) (p m)) n :
    holds W S (env full) n (colored u) := by
  apply (testS a).mpr
  intro r _ t _ x _
  have d : isolated (fun m => (u m).slot (t m)) (act (colored u) (markTag t)) := by
    refine ⟨fun _ => apBot _,?_⟩
    intro m j v
    by_cases e : j ∈ (u m).used
    · have neq : t m ≠ (u m).color j := by
        intro h
        apply v
        change j = (u m).slot (t m)
        rw [h,(u m).recover j e]
      rw [act,colored,if_pos e]
      exact offTag neq
    rw [act,colored,if_neg e,apBot]
  exact (d.apply _).fullAt _

theorem fullAll {W} (a : Alphabet W k) (d : ∀ m, (k m).Nodup) (n) :
    holds W double (env full) n (allLetters k) := by
  intro r _ g c h
  let win := fun m i => ∀ t ∈ k m, ap (g (m,some i)) (spike t) .ground
  let u := fun m => Classical.choice (existsMatching (k m) (d m) (win m))
  obtain ⟨w,v⟩ := (h r (stay _) _ (goodColors u) (fullColors a u r)).2
  obtain ⟨b,lim⟩ := w.cost
  refine ⟨always ?_,w,?_⟩
  · intro m
    change (¬ ap bot _ .ground) ∧ ∀ i, ap bot _ _ → _
    rw [apBot]
    exact ⟨fun x => x,fun _ x => False.elim x⟩
  refine (v.and (show Soon (fun m => b ≤ m) from ⟨b,fun _ e => e⟩)).imp ?_
  intro m y i e z x
  have sub : (u m).used ⊆ w.sets m := by
    intro j v
    apply Classical.byContradiction
    intro notin
    apply y.1 j notin .ground
    rw [act,colored,if_pos v]
    exact (u m).hit j v _ ((u m).legal j v)
  have bnd : (u m).used.length ≤ b :=
    Nat.le_trans ((u m).distinct.length_le_of_subset sub) (by simpa using lim m)
  rcases (u m).maximal with eq|all
  · rw [eq,a.length] at bnd
    unfold size at bnd
    have := y.2
    omega
  apply e
  apply sub
  apply all i
  change ap (absD (each (k m))) (g (m,some i)) z at x
  rw [eval (eachFin _) (c _)] at x
  exact x

/-- The same closed input passes the full test at every stage
but fails at every offset, even if the offset has no rate bound. -/
theorem boundary {W} (a : Alphabet W k) (d : ∀ m, (k m).Nodup) :
    ∃ f, good f ∧ (∀ n, holds W double (env full) n f) ∧
      ∀ U, Alphabet U k → ∀ b n, ¬ holds U double (env (band b)) n f :=
  ⟨_,allGood k,fullAll a d,fun _ c => noBand c⟩

/-- Concrete policies of the preceding mixed test witness the hypotheses. -/
theorem concrete :
    ∃ f, good f ∧ (∀ n, holds (big [] (diag bot)) double (env full) n f) ∧
      ∀ b n, ¬ holds (big [] (diag bot)) double (env (band b)) n f :=
  ⟨_,allGood _,fullAll (allKeys _ _) (Arrays.distinct []),noBand (allKeys _ _)⟩

end F17.NegChoices.Boundary
