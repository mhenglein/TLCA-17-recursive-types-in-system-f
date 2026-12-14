import FrontierResearch.LocalCharges.Results

/-! Detect a change beneath a variable governed by a nonempty
type demand. Other edits do not affect this term bill. -/
namespace F17.KeyChanges
open TraceRelabeling (forest Node leaf ask skip require)
open ExactResources (Bag single listRep bag fits fitsOne fitsEmpty table trace Value Env empty
  weight weightSum weightZero weightOne supply oneSupply addSupply zeroSupply noneV consB)
open SwappedModels (front)
open MarkerChanges (count Change free strict)
open MarkedObservations (member fitsMembers)
open scoped ChargedTests
open ChargedTests (Rates standard bill amount zeros test interp rigid)
variable {s t a b : Ty} {e d : Tm} {p : Bool} {x y z u v q : Node}
  {k l : Bag Node} {w : Bag Nat} {r : List Bool} {α : Nat → Bag Nat}


def names (h : Node → Int) : Rates forest := ⟨fun _ => 0,h⟩
def blank : Nat → Bag Nat := fun _ => 0
noncomputable def prices (h : Node → Int) (α : Nat → Bag Nat) : ChargedTests.Prices forest :=
  by classical exact fun i => if α i = 0 then fun _ => 0 else h
noncomputable def cost (h : Node → Int) (α : Nat → Bag Nat) (t : Ty) :=
  bill (names h) t (standard _ _) (prices h α)
noncomputable def fee (h : Node → Int) (t : Ty) := cost h blank t

theorem feeEq (h t) : fee h t = amount (names h) t (standard _ _) := by
  have c : prices h blank = zeros forest := by
    funext i;unfold prices blank;rw [if_pos rfl];rfl
  rw [fee,cost,c];rfl

theorem term (h α a b z) :
    cost h α (.arr a b) z = cost h α b (forest.tm.result z) -
      weight (cost h α a) (forest.tm.arg z) := by rw [cost,bill];rfl

theorem poly (h α b z) :
    cost h α (.all b) z =
      cost h (front (forest.ty.arg z) α) b (forest.ty.result z) := by
  have c : prices h (front (forest.ty.arg z) α) =
      front (by classical exact if forest.ty.arg z = 0 then fun _ => 0 else h)
        (prices h α) := by
    funext i;cases i <;> rfl
  rw [cost,cost,bill,standard,c]
  split
  · rfl
  rw [names,ChargedTests.labelZero,Int.sub_zero]

inductive End (x y : Node) (w : Bag Nat) :
    Bool → (Nat → Bag Nat) → Ty → Node → Node → List Bool → Prop where
  | here {i α} : α i = w → w ≠ 0 → End x y w false α (.var i) x y []
  | left {p α a b u v r : _} (k z) : End x y w (!p) α a u v r →
      End x y w p α (.arr a b) (forest.tm.code (single u+k) z)
        (forest.tm.code (single v+k) z) (false::r)
  | right {p α a b u v r : _} (k) : End x y w p α b u v r →
      End x y w p α (.arr a b) (forest.tm.code k u) (forest.tm.code k v) (true::r)
  | poly {p α b u v r : _} (l) : End x y w p (front l α) b u v r →
      End x y w p α (.all b) (forest.ty.code l u) (forest.ty.code l v) (true::r)


theorem readEnd {h} (c : Change 1 3 p u v) (g : cost h α t u ≠ cost h α t v) :
    ∃ x y w s r d, Change 1 3 d x y ∧ End x y w s α t u v r := by
  classical
  induction t generalizing α p u v with
  | var i =>
    have n : α i ≠ 0 := by
      intro e
      simp only [cost,bill,prices,e,if_true,ne_eq] at g
      exact g trivial
    exact ⟨_,_,_,_,_,_,c,.here rfl n⟩
  | arr a b i j =>
    rw [term,term] at g
    rw [← forest.tm.eta u,← forest.tm.eta v]
    rcases MarkerChanges.termView c with ⟨e,f⟩|⟨⟨l,m,k,q,a,b⟩,z⟩
    · rw [e] at g ⊢
      obtain ⟨_,_,_,s,_,_,p,q⟩ := j f (fun w => g (by rw [w]))
      exact ⟨_,_,_,s,_,_,p,.right _ q⟩
    rw [a,b,z] at g ⊢
    rw [weightSum,weightSum,weightOne,weightOne] at g
    obtain ⟨_,_,_,s,_,_,p,w⟩ := i q (fun t => g (by rw [t]))
    exact ⟨_,_,_,!s,_,_,p,.left _ _ (by rw [Bool.not_not];exact w)⟩
  | all b i =>
    rw [poly,poly] at g
    rw [← forest.ty.eta u,← forest.ty.eta v]
    rcases MarkerChanges.typeView c with ⟨e,f⟩|⟨⟨l,m,k,⟨_,rfl,rfl⟩,a,b⟩,z⟩
    · rw [e] at g ⊢
      obtain ⟨_,_,_,_,_,_,p,q⟩ := i f g
      exact ⟨_,_,_,_,_,_,p,.poly _ q⟩
    have same : prices h (front (single 1+k) α) = prices h (front (single 3+k) α) := by
      have f (j : Nat) : single j+k ≠ 0 :=
        fun r => ExactResources.singleNe _ (ExactResources.sumZero r).1
      funext j
      cases j
      · unfold prices
        have l (m : Nat) : front (single m+k) α 0 ≠ 0 := f m
        rw [if_neg (l 1),if_neg (l 3)]
      rfl
    rw [a,b,z,cost,cost,same] at g
    exact False.elim (g rfl)

theorem difference (a : End x y w p α t u v r) (h : Node → Int) :
    cost h α t v - cost h α t u = if p then h x - h y else h y - h x := by
  induction a with
  | @here i α e n =>
    unfold cost
    rw [bill,bill,prices,e,if_neg n];rfl
  | poly l a i =>
    rw [poly,poly,forest.ty.left,forest.ty.left,forest.ty.right,forest.ty.right];exact i
  | right k a i =>
    rw [term,term,forest.tm.right,forest.tm.right,forest.tm.left,forest.tm.left];omega
  | @left p _ _ _ _ _ _ _ _ _ i =>
    rw [term,term,forest.tm.right,forest.tm.right,forest.tm.left,forest.tm.left,
      weightSum,weightSum,weightOne,weightOne]
    cases p <;> simp only [Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false] at i ⊢ <;> omega

end F17.KeyChanges
