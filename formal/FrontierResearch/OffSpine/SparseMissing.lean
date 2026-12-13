import FrontierResearch.OffSpine.SparseInput

/-! Select a moving pair after fixing the auxiliary bound. One letter
stays fixed at N. Vary only the coordinate the bound cannot see. -/
namespace F17.OffSpine.Sparse
open Pure.Model Arrays Transfer
open Tags (bot)
open Diagonal (key)
open Pairs (word)

theorem oneLimit {x} (h : sparse x) : ∃ b : Stage, limits b.sets x := by
  classical
  have pick (m) : ∃ i, (∃ j, x (m,some j) ≠ bot) → x (m,some i) ≠ bot := by
    by_cases a : ∃ j, x (m,some j) ≠ bot
    · obtain ⟨j,p⟩ := a; exact ⟨j,fun _ => p⟩
    exact ⟨N,fun v => False.elim (a v)⟩
  let i := fun m => Classical.choose (pick m)
  refine ⟨⟨fun m => [i m],1,fun _ => by simp⟩,h.imp ?_⟩
  intro m w j a t v
  have e : j = i m := w j _ (hot v) (Classical.choose_spec (pick m) ⟨j,hot v⟩)
  exact a (by simp [e])

def panel (l : Table) (k : Nat) (a c : Letters) : Table :=
  fun m => replace (l m) k (a m) (c m)
theorem legalPanel {l a c} (h : Legal l) (k) (u : legal a) (v : legal c) :
    Legal (panel l k a c) := by
  intro m j
  unfold panel replace put; split
  · exact (allTags N c v).1 m
  split
  · exact (allTags N a u).1 m
  exact h m j

theorem lineMiss (b : Stage) (k : Nat) (d : Nat → Nat) :
    ∃ a c, legal a ∧ legal c ∧
      (∀ l m, panel l k a c m (d m) = panel l k (fixed N) (fixed N) m (d m)) ∧
      Soon (fun m => word (a m) (c m) ∉ b.sets m) := by
  classical
  obtain ⟨n,t⟩ := b.cost
  let f := fun m z => if d m = k then word N z else word z N
  have p (m) : ∃ z ∈ keys m, n ≤ m → f m z ∉ b.sets m := by
    by_cases e : n ≤ m
    · apply Classical.byContradiction
      intro g
      have sub : (keys m).map (f m) ⊆ b.sets m := by
        intro i w
        obtain ⟨z,r,rfl⟩ := List.mem_map.mp w
        exact Classical.byContradiction fun o => g ⟨z,r,fun _ => o⟩
      have inj (x y) (v : f m x = f m y) : x = y := by
        unfold f word at v
        split at v <;> simp_all only [Ty.arr.injEq,true_and,and_true]
      have nd : ((keys m).map (f m)).Nodup := by
        rw [List.Nodup,List.pairwise_map]
        exact List.Pairwise.imp (fun {x y} ne q => ne (inj x y q)) (Pairs.distinct m)
      have len := Nat.le_trans (nd.length_le_of_subset sub) (t m)
      simp [keys,Probes.size] at len
      omega
    exact ⟨N,legalN m,fun o => False.elim (e o)⟩
  let z := fun m => Classical.choose (p m)
  have u (m) : z m ∈ keys m := (Classical.choose_spec (p m)).1
  refine ⟨fun m => if d m = k then N else z m,fun m => if d m = k then z m else N,
    ?_,?_,?_,n,?_⟩
  · intro m; dsimp only; split
    · exact legalN m
    exact u m
  · intro m; dsimp only; split
    · exact u m
    exact legalN m
  · intro l m
    by_cases v : d m = k <;> simp [panel,replace,put,v,fixed]
  intro m g
  have r : f m (z m) ∉ b.sets m := (Classical.choose_spec (p m)).2 g
  by_cases v : d m = k <;> simpa [f,v] using r

theorem missingOne {n x X b l} (v : Live one n x) (h : Mask n x X)
    (p : EnvOK one n b) (g : Legal l) (k) :
    ∃ a c, legal a ∧ legal c ∧ Soon fun m =>
      ¬Transfer.run x b (panel l k a c) (m,none) (key (word (a m) (c m))) := by
  let r := panel l k (fixed N) (fixed N)
  obtain ⟨s,y⟩ := oneLimit (h.ok n (stay _) b r p (legalPanel g k legalN legalN)).2
  obtain ⟨t,z⟩ := h.upper
  let d := fun m => Classical.choose (h.letter m)
  obtain ⟨a,c,u,w,e,j⟩ := lineMiss (join t s) k d
  refine ⟨a,c,u,w,?_⟩
  apply (((v n (stay _) b _ p (legalPanel g k u w)).1.and z).and (y.and j)).imp
  intro m q hit
  let i := word (a m) (c m)
  have r1 : i ∉ t.sets m := fun h => q.2.2 (List.mem_append_left _ h)
  have r2 : i ∉ s.sets m := fun h => q.2.2 (List.mem_append_right _ h)
  have f := q.1.2 i r1 (b (m,some i)) (panel l k a c m) (p.1 _) .ground (q.1.1.2 i hit)
  rw [Classical.choose_spec (h.letter m) i _ _ _ (e l m)] at f
  exact q.2.1 i r2 .ground f

theorem missing {i y q n x b l} (e : i ∈ privateTags)
    (v : big y (fixed i) q) (d : q ≠ top) (h : Safe q n x)
    (p : EnvOK q n b) (g : Legal l) (k) :
    ∃ a c, legal a ∧ legal c ∧ Soon fun m =>
      ¬Transfer.run x b (panel l k a c) (m,none) (key (word (a m) (c m))) := by
  rcases v.2.2.2 i e rfl with rfl|rfl|⟨s,f,rfl⟩
  · obtain ⟨X,u⟩ := h.2 rfl
    exact missingOne h.1 u p g k
  · contradiction
  obtain ⟨a,c,r,u,j⟩ := Pairs.miss (n := n) (f.up (by decide))
  exact ⟨a,c,r,u,(j.and (invisible (h.1 n (stay _) b _ p (legalPanel g k r u)))).imp
    fun m o => o.2 _ o.1⟩

end F17.OffSpine.Sparse
