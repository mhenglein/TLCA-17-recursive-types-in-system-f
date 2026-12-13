import FrontierResearch.Six.Guard

namespace F17.Six
open Pure.Model
open Tags (World codes bot cb ap apBot point cp absD closedAp)
open Square (bit bz bt bound monoArg joinD cj subsetD obs three)
noncomputable section

variable {U : Bundle} {k : Row}

def pulse (q : Nat) : Profile := fun i _ => if i = q+1 then 1 else 0
def without (q : Nat) : World := fun i => three i ∧ i ≠ q+1

theorem atCut (q) {i} (w : three i) : without q (cut q i) := by
  unfold cut; split
  · exact ⟨at0,by omega⟩
  · exact ⟨w,by assumption⟩

theorem spikes (q) : chart three U (spike q) (pulse q) :=
  ⟨spikeClosed _,fun i _ _ g _ j _ _ gu => readSpike q i gu (g j)⟩

theorem unused (h : callback three U bal k) :
    ∃ q, q ≤ 1 ∧ score k .b (spike q) = score k .b bot := by
  let combined := joinD (spike 0) (spike 1)
  have c : chart three U combined (fun i x => pulse 0 i x + pulse 1 i x) := by
    refine ⟨cj (spikeClosed _) (spikeClosed _),?_⟩
    intro i _ x gx _ j _ u gu
    rw [joinRead,readSpike _ _ gu (gx j),readSpike _ _ gu (gx j)]
    simp only [pulse]; split <;> split <;> omega
  have a := modular h (spikes 0) (spikes 1) c quiet (fun _ _ _ _ _ => rfl)
  have b : score k .b bot ≤ score k .b (spike 0) :=
    monoArg (p := bot) (fun _ y => False.elim y) _
  have d : score k .b bot ≤ score k .b (spike 1) :=
    monoArg (p := bot) (fun _ y => False.elim y) _
  have f : score k .b combined ≤ 1 := bound _
  by_cases t : score k .b (spike 0) = score k .b bot
  · exact ⟨0,by decide,t⟩
  · exact ⟨1,by decide,by omega⟩

theorem agree {q p V} (h : callback three U bal k)
    (inactive : score k .b (spike q) = score k .b bot)
    (c : chart (without q) U p V) (j : Slot) (nj : j ≠ .a) :
    score k j (lower q p) = score k j (upper q p) := by
  have a : chart three U (lower q p) (fun i x => V (cut q i) x) := by
    refine ⟨lowerClosed _ c.1,?_⟩
    intro i w x gx ux l nl u gu
    rw [readLow,c.2 _ (atCut q w) x gx ux l nl u gu]
  have b : chart three U (upper q p) (fun i x => if i = q+1 then 1 else V i x) := by
    refine ⟨upperClosed _ c.1,?_⟩
    intro i w x gx ux l nl u gu
    simp only [readUp _ _ _ gu (gx l)]
    split
    · rfl
    · exact c.2 _ ⟨w,by assumption⟩ x gx ux l nl u gu
  have d : chart three U (overlap q p) (fun i x => if i = q+1 then V 0 x else 0) := by
    refine ⟨overlapClosed _ c.1,?_⟩
    intro i _ x gx ux l nl u gu
    rw [readOverlap,c.2 0 ⟨at0,by omega⟩ x gx ux l nl u gu]
  have z := modular h a (spikes q) b d (by
    intro i _ x _ _
    simp only [cut,pulse]
    split <;> omega)
  have l := transfer h a j nj
  have r := transfer h b j nj
  have s : score k .b bot ≤ score k .b (overlap q p) :=
    monoArg (p := bot) (fun _ y => False.elim y) _
  have t : score k .b (overlap q p) ≤ score k .b (spike q) := monoArg (overlapLe _ _) _
  omega

theorem lowPass {q p} (a : passes (without q) U bal p) :
    passes three U bal (fun j => lower q (p j)) := by
  intro i w u gu x gx ux
  have r : sum (act (atTag p (cut q i) u) x) := a _ (atCut q w) _ gu _ gx ux
  change sum _
  have e (j) : bit (act (atTag (fun j => lower q (p j)) i u) x j) =
      bit (act (atTag p (cut q i) u) x j) := readLow _ _ _ _ _
  simpa only [sum,e] using r

theorem highPass {q p} (a : passes (without q) U bal p) :
    passes three U bal (fun j => upper q (p j)) := by
  intro i w u gu x gx ux
  change sum _
  have e (j) : bit (act (atTag (fun j => upper q (p j)) i u) x j) =
      if i = q+1 then 1 else bit (act (atTag p i u) x j) :=
    readUp _ _ _ (gu j) (gx j)
  by_cases b : i = q+1
  · simp only [sum,e,if_pos b]
  · simp only [sum,e,if_neg b]
    exact a _ ⟨w,b⟩ _ gu _ gx ux

/-- The sixth output bit is forced once the five protected bits agree. -/
theorem preserve {q} (m : mixed U) (h : callback three U bal k)
    (inactive : score k .b (spike q) = score k .b bot) :
    callback (without q) U bal k := by
  intro p g a
  have lo : sum (act k (fun j => lower q (p j))) :=
    h _ (fun j => lowerClosed _ (g j)) (lowPass a)
  have up : sum (act k (fun j => upper q (p j))) :=
    h _ (fun j => upperClosed _ (g j)) (highPass a)
  have five (j : Slot) (e : j ≠ .a) :
      score k j (lower q (p j)) = score k j (upper q (p j)) :=
    agree h inactive (component m g a e) j e
  have six (j : Slot) : score k j (lower q (p j)) = score k j (upper q (p j)) := by
    by_cases e : j = .a
    · subst j
      have b := five .b (by decide)
      have c := five .c (by decide)
      have d := five .d (by decide)
      have e := five .e (by decide)
      have f := five .f (by decide)
      simp only [sum,act,score] at lo up b c d e f ⊢
      omega
    · exact five j e
  have eq (j : Slot) : bit (act k p j) = bit (act k (fun j => lower q (p j)) j) := by
    have l : score k j (lower q (p j)) ≤ score k j (p j) := monoArg (lowerLe _ (g j)) _
    have u : score k j (p j) ≤ score k j (upper q (p j)) := monoArg (fun _ b => Or.inl b) _
    rw [← six j] at u
    exact Nat.le_antisymm u l
  change sum _
  simp only [sum,eq]
  exact lo

theorem dropTag (m : mixed U) (h : callback three U bal k) :
    ∃ q, q ≤ 1 ∧ callback (without q) U bal k := by
  obtain ⟨q,e,r⟩ := unused h
  exact ⟨q,e,preserve m h r⟩

end
end F17.Six
