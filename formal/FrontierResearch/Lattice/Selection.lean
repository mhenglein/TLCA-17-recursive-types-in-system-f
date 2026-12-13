import FrontierResearch.Lattice.Profile

namespace F17.Square
open Pure.Model Tags
noncomputable section


def score (k : Row) (j : Slot) (p : D) := bit (ap (k j) p)

variable {W : World}

theorem table {k} (h : callback W k) {w x y z f g l m}
    (hw : chart W w f) (hx : chart W x g) (hy : chart W y l) (hz : chart W z m)
    (e : ∀ i, W i → f i + g i = l i + m i) :
    score k .a w + score k .b x = score k .c y + score k .d z := by
  apply h (row w x y z)
  · intro j; cases j
    exact hw.1
    exact hx.1
    exact hy.1
    exact hz.1
  · intro i hi u hu
    simp only [balance,atTag,row,hw.2 i hi _ (hu .a),hx.2 i hi _ (hu .b),
      hy.2 i hi _ (hu .c),hz.2 i hi _ (hu .d)]
    exact e i hi

/-- Equal profiles give equal changes from the bottom response. -/
theorem transfer {k} (h : callback W k) {p q f}
    (hp : chart W p f) (hq : chart W q f) (j) :
    score k j p + score k .a bot = score k j bot + score k .a q := by
  have b := table h flat flat flat flat (fun _ _ => rfl)
  have w := table h hq flat hq flat (fun _ _ => rfl)
  cases j with
  | a => have t := table h hp flat hq flat (fun _ _ => rfl); omega
  | b => have t := table h flat hp hq flat (fun _ _ => Nat.add_comm _ _); omega
  | c => have t := table h hq flat hp flat (fun _ _ => rfl); omega
  | d => have t := table h hq flat flat hp (fun _ _ => Nat.add_comm _ _); omega

theorem greatest : ∀ a : Tok, Ent .ground a
  | .ground => Ent.refl
  | .arr us v => Ent.arrow (a := .ground) (b := .arr us v) (by simp [dom]) (greatest v)

theorem belowHigh (p) : subsetD p (point .ground) := fun a _ => greatest a

def cut (k : Row) (lo hi : D) :=
  score k .a lo = score k .a (point .ground) ∧ score k .a hi = score k .a bot

theorem selectTag {k} (h : callback W k) :
    cut k (pulse 0) (pulse 1) ∨ cut k (pulse 1) (pulse 0) ∨
      cut k (point .ground) bothTags := by
  have t := table h (spike 0) (spike 1) paired flat (fun i _ => (Nat.add_zero _).symm)
  have s := transfer h (spike 1) (spike 1) .b
  have u := transfer h paired paired .c
  have b := table h flat flat flat flat (fun _ _ => rfl)
  have low (p) : score k .a bot ≤ score k .a p := monoArg (p := bot) (q := p) (fun _ h => False.elim h) _
  have high (p) : score k .a p ≤ score k .a (point .ground) :=
    monoArg (belowHigh p) _
  have b₁ := low (pulse 0)
  have b₂ := low (pulse 1)
  have a₁ := high (pulse 0)
  have a₂ := high (pulse 1)
  have z₀ := high bothTags
  have z : score k .a (point .ground) ≤ 1 := bound _
  unfold cut
  omega

end
end F17.Square
