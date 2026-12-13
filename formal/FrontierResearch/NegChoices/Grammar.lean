import FrontierResearch.NegChoices.Single

/-! Read the polarity from the root of an H argument. In each
ordinary domain every choice of type has to occur negatively. -/
namespace F17.NegChoices
open Pure.Model Arrays
open Diagonal (bare)

inductive Tree where
  | base
  | arr (s t : Tree)
  | poly (t : Tree)

def polar : Bool → Tree → Prop
  | _, .base => True
  | e, .arr s t => polar (!e) s ∧ polar e t
  | e, .poly t => e = false ∧ polar e t

abbrev Domain := { p : Tree // polar false p }

def typeAt : Tree → Nat → Ty
  | .base, j => .var j
  | .arr s t, j => .arr (typeAt s j) (typeAt t j)
  | .poly t, j => .all (.arr (.var 0) (typeAt t (j+1)))

theorem typeOk (p j k) : (typeAt p j).ok k ↔ j < k := by
  induction p generalizing j k <;> simp_all [Ty.ok,typeAt]

theorem typeBare (p j) : bare (typeAt p j) := by
  induction p generalizing j <;> simp_all [bare,typeAt,typeOk,Ty.ok]

def test (W : Policy) (q : Can) : Tree → Stage → Row → Prop
  | .base, n, f => q.holds n f
  | .arr s t, n, f => ∀ m, n ≤ m → ∀ x, good x → test W q s m x → test W q t m (act f x)
  | .poly t, n, f => ∀ m, n ≤ m → ∀ a, validTag a → ∀ r, W a r →
      ∀ l, m ≤ l → ∀ x, good x → r.holds l x → test W q t l (act (act f (markTag a)) x)

theorem semantics (W p j σ n f) :
    holds W (typeAt p j) σ n f ↔ test W (σ j) p n f := by
  induction p generalizing j σ n f with
  | base => rfl
  | arr _ _ l r => simp only [typeAt,holds,l,r,test]
  | poly p ih =>
    exact ⟨fun m r e a h q v d i x c g =>
      (ih _ (extendAt 0 q σ) _ _).mp (m r e a h q v d i x c g),
      fun m r e a h q v d i x c g =>
      (ih _ (extendAt 0 q σ) _ _).mpr (m r e a h q v d i x c g)⟩

theorem freeTerm {W k} (a : Alphabet W k) {q p n f} :
    test W q (.poly p) n f ↔ ∀ m, n ≤ m → ∀ t, over k t →
      ∀ x, good x → test W q p m (act (act f (markTag t)) x) := by
  constructor
  · intro h m e t v x c
    exact h m e t (a.valid _ v) _ (a.total _ v) m (stay _) x c trivial
  · intro h r e t _ u v m b x c _
    exact h m (move e b) t (a.only _ _ v) x c

theorem samePolicy {W U k} (a : Alphabet W k) (b : Alphabet U k) (q p n f) :
    test W q p n f ↔ test U q p n f := by
  induction p generalizing n f with
  | base => rfl
  | arr s t l r => simp only [test,l,r]
  | poly p ih =>
    rw [freeTerm a,freeTerm b]
    simp only [ih]

theorem fullTime {W p n m f} (v : test W full p n f) : test W full p m f := by
  induction p generalizing n m f with
  | base => exact v
  | arr s t l r => exact fun _ _ x c y => r (v _ (stay _) _ c (l y))
  | poly p ih =>
    intro _ _ t o q b j _ x c h
    -- The supplied candidate q may change with time. Move to a joint stage.
    exact ih (v _ (stay _) t o q b (join n j) (advance _ _) x c
      (q.later (show j ≤ join n j from fun _ _ w => List.mem_append_right _ w) h))

theorem emptyTest (W q p n) : test W q p n (diag Tags.bot) := by
  induction p generalizing n with
  | base => exact q.base n
  | arr _ _ _ ih => intro m _ x _ _; rw [actBot]; exact ih _
  | poly _ ih => intro _ _ _ _ _ _ m _ x _ _; rw [actBot,actBot]; exact ih _

end F17.NegChoices
