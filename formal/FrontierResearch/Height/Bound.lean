import FrontierResearch.Height.Chain

namespace F17.Height
open Pure.Model Tags
open Tags.Boundary (finId)
open Square (obs)

variable {n : Nat} {t : Ty} {c r : Tm} {ξ ρ : Env} {z : Codes} {W : World} {σ : Assignment}

theorem noSelf {s : D → D → Prop} {u} (a : Acc s u) : ¬ s u u := by
  induction a with
  | intro x _ ih =>
    intro h
    exact ih x h h

/-- Even a subvalue of a passing value cannot be its own predecessor. -/
theorem noCycle {C x v} (a : Acc (below z W C) x) (w : W 0)
    (cv : Closed v) (l : sub v x) (p : sub (next C v) v) : False := by
  have h : sub v (see z (constP v) 0 bot) := by rw [constAt _ _ _ cb]; exact .refl _
  have step : below z W C v x := ⟨_,constClosed cv,p.trans l,0,w,_,cb,h⟩
  exact noSelf (a.inv step) ⟨_,constClosed cv,p,0,w,_,cb,h⟩

theorem noUpper {C y} (w : W 0) (g : Closed C) (a : Acc (below z W C) y)
    (u : ∀ i, sub (chain C i) y) : False := by
  have l : sub (limit C) y := by
    rintro b ⟨i,h⟩
    exact u i b h
  exact noCycle a w (limitClosed g) l (by rw [fixed]; exact .refl _)

/-- Every stage passes, and each step adds information. There is no
passing upper bound, even one larger than the union. -/
theorem obstruction (hc : Has n [] c (.arr (P t) t)) (hr : Has n [] r (RType t))
    (law : Algebra.Law t c r) (g : Valid ξ) (q : Valid ρ)
    (w : W 0) (l : Allowed z W ξ) (σ : Assignment) :
    let C := val c ξ ρ
    (∀ i, Closed (chain C i) ∧ holds z W t σ (chain C i) ∧
      sub (chain C i) (chain C (i+1)) ∧ ¬ sub (chain C (i+1)) (chain C i)) ∧
    ¬ ∃ y, Closed y ∧ holds z W t σ y ∧ ∀ i, sub (chain C i) y := by
  let C := val c ξ ρ
  have k : Closed C := closedVal c g q
  have u := fundamental (σ := σ) hc w g q l (by intro i a e; simp at e)
  constructor
  · intro i
    have m := chainPass u k i
    have h := chainClosed k i
    exact ⟨h,m,inc _ _,noCycle (accessible hr law g q w l h m) w h (.refl _)⟩
  · rintro ⟨y,b,m,o⟩
    exact noUpper w k (accessible hr law g q w l b m) o

/-- The recursor equation alone excludes a constructor mapping
bottom to bottom. No syntax or normalization argument is required. -/
theorem live (hr : Has n [] r (RType t)) (law : Algebra.Law t c r)
    (g : Valid ξ) (q : Valid ρ) : ap (val c ξ ρ) bot ≠ bot := by
  let z : Codes := ⟨fun i => if i = 0 then bot else ξ (i-1),
    fun i => by split; exact cb; exact g _,rfl⟩
  have l : Allowed z allTags ξ := fun i => ⟨i+1,trivial,rfl⟩
  have a := accessible hr law g q trivial l cb (basic _ _ _ initial)
  intro e
  have loop : below z allTags (val c ξ ρ) bot bot :=
    ⟨bot,cb,by rw [e]; exact .refl _,0,trivial,bot,cb,fun _ h => False.elim h⟩
  exact noSelf a loop

end F17.Height
