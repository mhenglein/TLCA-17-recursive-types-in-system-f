import FrontierResearch.Arrays.Control

/-! Match as many distinct successful coordinates as possible to
distinct letters. No finiteness premise on the success predicate. -/
namespace F17.NegChoices.Boundary
open Arrays

structure Matching (k : List Ty) (p : Ty → Prop) where
  used : List Ty
  color : Ty → Ty
  slot : Ty → Ty
  distinct : used.Nodup
  hit : ∀ i ∈ used, p i
  legal : ∀ i ∈ used, color i ∈ k
  recover : ∀ i ∈ used, slot (color i) = i
  maximal : used.length = k.length ∨ ∀ i, p i → i ∈ used

theorem existsMatching (k : List Ty) (d : k.Nodup) (p : Ty → Prop) :
    Nonempty (Matching k p) := by
  induction k generalizing p with
  | nil => exact ⟨⟨[],id,id,by simp,by simp,by simp,by simp,.inl rfl⟩⟩
  | cons a l ih =>
    by_cases yes : ∃ i, p i
    · obtain ⟨i,hit⟩ := yes
      obtain ⟨fresh,unique⟩ := List.nodup_cons.mp d
      obtain ⟨u⟩ := ih unique (fun j => p j ∧ j ≠ i)
      have ne (j) (h : j ∈ u.used) := (u.hit j h).2
      have off (j) (h : j ∈ u.used) : u.color j ≠ a :=
        fun e => fresh (e ▸ u.legal j h)
      refine ⟨⟨i :: u.used, fun j => if j = i then a else u.color j,
        fun t => if t = a then i else u.slot t,
        List.nodup_cons.mpr ⟨fun h => ne i h rfl,u.distinct⟩,?_,?_,?_,?_⟩⟩
      · intro j h
        rcases List.mem_cons.mp h with rfl|h
        · exact hit
        · exact (u.hit j h).1
      · intro j h
        rcases List.mem_cons.mp h with rfl|h
        · simp
        · rw [if_neg (ne j h)]
          exact List.mem_cons_of_mem _ (u.legal j h)
      · intro j h
        rcases List.mem_cons.mp h with rfl|h
        · simp
        · rw [if_neg (ne j h),if_neg (off j h),u.recover j h]
      · rcases u.maximal with e|e
        · exact .inl (by simp [e])
        · right
          intro j v
          by_cases b : j = i
          · exact List.mem_cons.mpr (.inl b)
          · exact List.mem_cons_of_mem _ (e j ⟨v,b⟩)
    · exact ⟨⟨[],id,id,by simp,by simp,by simp,by simp,
        .inr (fun i h => False.elim (yes ⟨i,h⟩))⟩⟩

theorem outside (l : List Ty) : ∃ i, i ∉ l := by
  apply Classical.byContradiction
  intro h
  have v : Arrays.keys [] l.length ⊆ l :=
    fun {i} _ => Classical.byContradiction (fun g => h ⟨i,g⟩)
  have b := (Arrays.distinct [] _).length_le_of_subset v
  rw [(allKeys [] (diag Tags.bot)).length] at b
  unfold size at b
  omega

end F17.NegChoices.Boundary
