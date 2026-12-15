import Base
open F17 FirstPass
namespace Cut17.Numbered.Shadow
set_option maxHeartbeats 2000000

variable {t : Ty} {hist : List Event} {n m keep limit : Nat} {b : Nat → Bool}

/-- Thin a test while fixing its prefix. P need only propagate from earlier to
later and within one demand. Old positives outside the retained suffix are ignored. -/
theorem sweep (f : Forest t n m hist) (valid : ClosedBits t hist keep b)
    {P : Nat → Prop} (seed : ∀ i, keep ≤ i → i < limit → b i = true → P i)
    (step : ∀ i j, keep ≤ i → keep ≤ j → Edge t hist i j →
      stamp hist i ≤ stamp hist j → P i → P j) :
    ∃ c, ClosedBits t hist keep c ∧ (∀ i, i < limit → c i = b i) ∧
      ∀ i, keep ≤ i → i < n → c i = true → b i = true ∧ P i := by
  classical
  induction f with
  | base => exact ⟨b,valid,fun _ _ => rfl,by intros; omega⟩
  | @add n m past j k g d s u l v z a forest gate op ih =>
    let e : Event := ⟨g,d,s,u,n,j,m,k⟩
    obtain ⟨old,ok,fixOld,good⟩ := ih (projectOld (fun _ _ => Born.prior) valid) (by
      rintro i h li lh ⟨_,_,w,x,y⟩ le
      apply step i h li lh ⟨_,_,.prior w,x,y⟩
      simp only [stamp,if_pos (atBound (scope forest w).2.1 x),
        if_pos (atBound (scope forest w).2.1 y),le])
    let on := ∃ i, keep ≤ i ∧ slotAt d g.slots i ∧ old i = true
    let c := fun i => if i < n then old i else
      if i < limit then b i else b i && decide (P i ∧ (n < limit ∨ on))
    -- A prefix may end mid-demand. Its prescribed positives already satisfy P.
    have fresh (i) (lo : n ≤ i) (hi : keep ≤ i) :
        c i = true ↔ b i = true ∧ P i ∧ (n < limit ∨ on) := by
      simp only [c,if_neg (Nat.not_lt_of_ge lo)]
      split
      · next lt => exact ⟨fun h => ⟨h,seed _ hi lt h,.inl (by omega)⟩,fun h => h.1⟩
      · simp
    have mixed (i h) (li : keep ≤ i) (lh : keep ≤ h) (edge : Edge t (e::past) i h)
        (eq : b i = b h) (lt : i < n) (ge : n ≤ h) (used : slotAt d g.slots i) :
        c i = c h := by
      apply Bool.eq_iff_iff.mpr
      rw [fresh h ge lh,show c i = old i from if_pos lt]
      constructor
      · intro hit
        obtain ⟨yes,p⟩ := good _ li lt hit
        refine ⟨eq ▸ yes,step _ _ li lh edge ?_ p,.inr ⟨i,li,used,hit⟩⟩
        simp only [stamp,if_pos lt,if_neg (Nat.not_lt_of_ge ge)]
        exact Nat.le_trans (stampLe _ _) (Nat.le_of_lt lt)
      · rintro ⟨yes,_,before|⟨x,lx,sx,hx⟩⟩
        · exact (fixOld i (by omega)).trans (eq.trans yes)
        · exact (ok _ _ gate _ _ li lx used sx).trans hx
    refine ⟨c,?_,fun i lt => by unfold c; split; exact fixOld i lt; rfl,?_⟩
    · intro a tag w i h li lh x y
      have eq := valid _ _ w i h li lh x y
      have edge : Edge t (e::past) i h := ⟨_,_,w,x,y⟩
      have inherited : ∀ r, r < n → slotAt a tag.slots r → n ≤ i ∨ n ≤ h →
          slotAt d g.slots r := by
        intro r lt sr anyNew
        cases w with
        | prior w =>
          have := atBound (scope forest w).2.1 x
          have := atBound (scope forest w).2.1 y
          omega
        | fresh w => exact olderSlot w lt sr
      by_cases lft : i < n
      · by_cases rgt : h < n
        · obtain ⟨_,_,born,x',y'⟩ := edge.shrink gate lft rgt
          exact (if_pos lft : c i = old i).trans
            ((ok _ _ born _ _ li lh x' y').trans (if_pos rgt : c h = old h).symm)
        exact mixed i h li lh edge eq lft (by omega) (inherited _ lft x (by omega))
      by_cases rgt : h < n
      · exact (mixed h i lh li edge.swap eq.symm rgt (by omega) (inherited _ rgt y (by omega))).symm
      have same : stamp (e::past) i = stamp (e::past) h := by simp [stamp,e,lft,rgt]
      have iffP := propext (Iff.intro (step i h li lh edge (Nat.le_of_eq same))
        (step h i lh li edge.swap (Nat.le_of_eq same.symm)))
      exact Bool.eq_iff_iff.mpr (by rw [fresh i (by omega) li,fresh h (by omega) lh,iffP,eq])
    · intro i lo _ hit
      by_cases lt : i < n
      · exact good i lo lt ((if_pos lt : c i = old i).symm.trans hit)
      exact ⟨((fresh _ (by omega) lo).mp hit).1,((fresh _ (by omega) lo).mp hit).2.1⟩

end Cut17.Numbered.Shadow
