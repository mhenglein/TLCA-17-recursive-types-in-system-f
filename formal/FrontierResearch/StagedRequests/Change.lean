import FrontierResearch.StagedRequests.Transfer

/-! One change of menu at either sign. Reconstitute the missing
case in the *larger* policy, after transferring the body. -/
namespace F17.StagedRequests
open Growth
open Diagonal (code safe)
open Instances (sign)

def check (ok : Ty → Prop) (p : Bool) : Ty → Prop
  | .var _ => True
  | .arr a b => check ok (!p) a ∧ check ok p b
  | .all t => (p = false → ok t) ∧ check ok p t

structure Change (U W : Policy) (ok : Ty → Prop) : Prop where
  sub : ∀ i q, U i q → W i q
  restore : ∀ {t σ m y}, ok t → ∀ i, (∀ q, U i q → holds W t (extendAt 0 q σ) m y) →
    ∀ q, W i q → holds W t (extendAt 0 q σ) m y

variable {U W : Policy} {ok : Ty → Prop}

theorem move (a : Change U W ok) (t σ m y) :
    (check ok true t → holds W t σ m y → holds U t σ m y) ∧
    (check ok false t → holds U t σ m y → holds W t σ m y) := by
  induction t generalizing σ m y with
  | var => exact ⟨fun _ h => h,fun _ h => h⟩
  | arr _ _ p q =>
    constructor
    · exact fun t h r e x v u => (q _ _ _).1 t.2 (h r e _ v ((p _ _ _).2 t.1 u))
    · exact fun t h r e x v u => (q _ _ _).2 t.2 (h r e _ v ((p _ _ _).1 t.1 u))
  | all t ih =>
    constructor
    · exact fun g h r e i o q u => (ih _ _ _).1 g.2 (h r e i o q (a.sub _ _ u))
    · intro g h r e i o
      apply a.restore (g.1 rfl)
      exact fun q u => (ih _ _ _).2 g.2 (h r e i o q u)

def extra (x : Row) : Can where
  holds m y := full.holds m y ∨ y = x
  base m := Or.inl (full.base m)
  later _ h := h

theorem meet {u v} (e : u ≠ v) {k t} (s : safe k t) {σ m y}
    (a : holds W t (extendAt k (extra u) σ) m y)
    (b : holds W t (extendAt k (extra v) σ) m y) :
    holds W t (extendAt k full σ) m y := by
  induction t generalizing k σ m y with
  | var i =>
    by_cases i0 : i = k
    · subst i
      simp only [holds,extendAt,Nat.lt_irrefl,↓reduceIte,extra] at a b ⊢
      exact a.elim id (fun z => b.elim id (fun p => False.elim (e (z.symm.trans p))))
    · simpa [holds,extendAt,i0] using a
  | arr d t _ p =>
    intro r h x g f
    apply p s.2
    · exact a r h x g ((vary (d := extra u) (fun _ _ z => Or.inl z) d σ k r x).1 s.1 f)
    · exact b r h x g ((vary (d := extra v) (fun _ _ z => Or.inl z) d σ k r x).1 s.1 f)
  | all t p =>
    intro r h i o c l
    rw [← next]
    apply p s
    · rw [next]; exact a r h i o c l
    · rw [next]; exact b r h i o c l

def lower (t : Ty) := safe 0 t ∨ domains 0 t
def upper (t : Ty) := sign false 0 t ∨ domains 0 t

theorem remove {i} (o : ∀ q, W i q ↔ options q) : Change (small W i) W upper := by
  refine ⟨fun _ _ v => v.1,?_⟩
  intro t σ m y g j h q v
  by_cases z : j = i
  · subst j
    have use (c) (r : reduced c) := h c ⟨(o _).mpr (.inr r),fun _ => r⟩
    rcases (o _).mp v with rfl|p
    · rcases g with s|s
      · exact (vary (d := top) (fun _ _ _ => trivial) t σ 0 m y).2 s (use top (.inl rfl))
      exact bands s (fun b => use _ (.inr ⟨b,rfl⟩))
    exact use _ p
  exact h _ ⟨v,fun e => False.elim (z e)⟩

end F17.StagedRequests
