import FrontierResearch.PositiveEncoding.Children

/-! The reader can depend on the original child as well as its argument.
The package builder may instantiate its abstract type without restrictions. -/
namespace F17.PositiveEncoding
open Tm F17.Stream Pure.Model Positions
open Tags (ap bot cb closedAp closedVal)

def reader (q : Ty) := Ty.arr N (.arr N q)
def package (q : Ty) := Ty.all (.arr (.arr (.var 0) q) (.arr (.var 0) N))
def packed (p d : Tm) :=
  lam N (app (app (inst p N) (app d (var 0))) (var 0))

variable (m : Cap)

def atChild (d : Tm) (i : Nat) := ap (Raw.value d) (child m i)
theorem atClosed (d i) : Closed (atChild m d i) :=
  closedAp (closedVal _ Raw.valid Raw.valid) _

def twins (q : Ty) (d : Tm) (i j : Nat) :=
  Fibre.arrow (Hidden.rect (child m i) (child m j)).rel (R q) (atChild m d i) (atChild m d j)

/-- The two rows are for the empty argument and the actual argument.
For each row only the private slice has to be counted. -/
theorem repeated {b d} (p : Fibre.Body b) (v : Has 0 [] d (reader (.all b))) :
    ∃ i j, i < j ∧ twins m (.all b) d i j := by
  let elem (i u : Nat) := ap (atChild m d i) (if u = 0 then bot else child m i)
  obtain ⟨i,j,lt,eq⟩ := Continuation.repeatFour (few p)
    (fun i u _ => read (elem i u))
  refine ⟨i,j,lt,?_⟩
  have bothRows (u) (small : u ≤ 1) : R (.all b) (elem i u) (elem j u) := by
    have weak : holds False (.all b) σ (elem i u) (elem j u) := by
      have a := program v False _ _ (childClosed m _) (childClosed m _) (childWeak m i j)
      unfold elem
      split
      · exact a _ _ cb cb (basic _ _ _)
      · exact a _ _ (childClosed m _) (childClosed m _) (childWeak m i j)
    have self : R (.all b) (elem j u) (elem j u) := by
      have a := program v True _ _ (childClosed m _) (childClosed m _) (childSelf m j)
      unfold elem
      split
      · exact a _ _ cb cb (basic _ _ _)
      · exact a _ _ (childClosed m _) (childClosed m _) (childSelf m j)
    apply combine p weak
    rw [eq u small 0 (Nat.zero_le _)]
    exact readPair self
  intro x y _ _ r
  rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact bothRows 0 (Nat.zero_le _)
  · exact bothRows 1 (Nat.le_refl _)

theorem packedAt {q p d} (a : Has 0 [] p (package q)) (v : Has 0 [] d (reader q)) (i) :
    ap (Raw.value (packed p d)) (child m i) =
      ap (ap (ap (Raw.value p) bot) (atChild m d i)) (child m i) := by
  unfold Raw.value packed
  rw [Tags.val,Tags.eval (Tags.finVal _ (Tags.fixed _) (Tags.change _)) (childClosed m i)]
  simp only [Tags.val,Raw.ignore a,Raw.ignore v]
  rfl

/-- No live call. Even an arbitrary builder p cannot recover the child
from its abstract type and one separately computed reader. -/
theorem noPacked {b p d h} (body : Fibre.Body b) (closedQ : Ty.ok 0 (.all b))
    (a : Has 0 [] p (package (.all b))) (v : Has 0 [] d (reader (.all b))) :
    ¬ Next (packed p d) h := by
  intro next
  let m : Cap := ⟨fun _ => bot,Tags.constFin _,fun _ _ _ => Iff.rfl,
    fun p _ => False.elim (p rfl)⟩
  obtain ⟨i,j,lt,row⟩ := repeated m body v
  apply reflectChild m next lt
  rw [packedAt m a v,packedAt m a v]
  let c := Hidden.rect (child m i) (child m j)
  have r : holds True (.arr (.var 0) (.all b)) (insertAt 0 c σ)
      (atChild m d i) (atChild m d j) := by
    intro x y cx cy r
    change holds True (.all b) _ _ _
    rw [constant closedQ]
    exact row _ _ cx cy r
  have z := program a True false c (Or.inl rfl)
    _ _ (atClosed m d i) (atClosed m d j) r _ _ (childClosed m i) (childClosed m j)
    (show c.rel (child m i) (child m j) from Or.inr ⟨rfl,rfl⟩)
  change holds True N (insertAt 0 c σ) _ _ at z
  rw [constant nOK] at z
  exact z

end F17.PositiveEncoding
