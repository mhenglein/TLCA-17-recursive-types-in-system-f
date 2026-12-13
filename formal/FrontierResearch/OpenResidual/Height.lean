import FrontierResearch.Height.Bound
import FrontierResearch.Stream.Case

/-! Test the final answer of a proposed carrier against the least candidate.
All arrow domains before its binder are unrestricted. -/
namespace F17.OpenResidual
open Pure.Model Tags Height

def lastVar : Ty → Nat → Prop
  | .var i, j => i = j
  | .arr _ b, j => lastVar b j
  | .all b, j => lastVar b (j+1)

inductive PositiveResult : Ty → Prop
  | here {b} : lastVar b 0 → Instances.sign true 0 b → PositiveResult (.all b)
  | arrow {a b} : PositiveResult b → PositiveResult (.arr a b)
  | quant {b} : PositiveResult b → PositiveResult (.all b)

private theorem vary {c : Can} (t : Ty) (σ j x) :
    (Instances.sign true j t →
      holds codes allTags t (extendAt j tiny σ) x → holds codes allTags t (extendAt j c σ) x) ∧
    (Instances.sign false j t →
      holds codes allTags t (extendAt j c σ) x → holds codes allTags t (extendAt j tiny σ) x) := by
  induction t generalizing σ j x with
  | var i =>
    by_cases h : i = j
    · subst i
      simp only [Instances.sign,holds,extendAt,Nat.lt_irrefl,↓reduceIte]
      constructor
      · intro _ e
        change x = bot at e
        exact e.symm ▸ c.base
      · intro p
        have := p trivial
        contradiction
    · simp [Instances.sign,holds,extendAt,h]
  | arr a b ha hb =>
    constructor
    · intro p f u g r
      exact (hb _ _ _).1 p.2 (f _ g ((ha _ _ _).2 p.1 r))
    · intro p f u g r
      exact (hb _ _ _).2 p.2 (f _ g ((ha _ _ _).1 p.1 r))
  | all b ih =>
    constructor
    · intro p f i w m
      rw [← Tags.next]
      exact (ih _ _ _).1 p (by rw [Tags.next]; exact f i w m)
    · intro p f i w m
      rw [← Tags.next]
      exact (ih _ _ _).2 p (by rw [Tags.next]; exact f i w m)

private def stable (t : Ty) (σ : Assignment) :=
  ∀ (u : Nat → D) (y : D), (∀ a, y a → ∃ n, u n a) →
    (∀ n, holds codes allTags t σ (u n)) → holds codes allTags t σ y

private theorem observe {u : Nat → D} {y : D} (h : ∀ a, y a → ∃ n, u n a) (x : D) :
    ∀ a, ap y x a → ∃ n, ap (u n) x a := by
  rintro a ⟨us,g,f⟩
  obtain ⟨n,k⟩ := h _ g
  exact ⟨n,us,k,f⟩

private theorem tinyLast (t : Ty) (σ j) (e : lastVar t j) :
    stable t (extendAt j tiny σ) := by
  induction t generalizing σ j with
  | var i =>
    change i = j at e
    subst i
    intro u y h f
    simp only [holds,extendAt,Nat.lt_irrefl,↓reduceIte,tiny] at f ⊢
    funext a
    apply propext
    constructor
    · intro b
      obtain ⟨n,k⟩ := h a b
      rwa [f n] at k
    · exact fun b => False.elim b
  | arr a b _ ih =>
    intro u y h f x g k
    exact ih _ _ e _ _ (observe h x) (fun n => f n x g k)
  | all b ih =>
    intro u y h f i w c
    rw [← Tags.next]
    exact ih _ _ e _ _ (observe h (codes.get i)) (fun n => by rw [Tags.next]; exact f n i w c)

private theorem stableResult {t} (p : PositiveResult t) (σ) : stable t σ := by
  induction p generalizing σ with
  | @here b e s =>
    intro u y h f i w c
    exact (vary b σ 0 _).1 s
      (tinyLast b σ 0 e _ _ (observe h (codes.get i)) (fun n => f n i w tiny))
  | arrow _ ih =>
    intro u y h f x g k
    exact ih _ _ _ (observe h x) (fun n => f n x g k)
  | quant _ ih =>
    intro u y h f i w c
    exact ih _ _ _ (observe h (codes.get i)) (fun n => f n i w c)

/-- The open rule requires a negative occurrence of the final bound
variable within its own body. -/
theorem noLaw {n t c r} (p : PositiveResult t)
    (hc : Has n [] c (.arr (P t) t)) (hr : Has n [] r (RType t))
    (law : Algebra.Law t c r) : False := by
  let ξ : Env := fun _ => bot
  have g : Valid ξ := fun _ => cb
  have l : Allowed codes allTags ξ := fun _ => ⟨0,trivial,rfl⟩
  obtain ⟨pass,bad⟩ := obstruction hc hr law g g trivial l initial
  let C := val c ξ ξ
  exact bad ⟨limit C,limitClosed (closedVal c g g),
    stableResult p initial (chain C) (limit C) (fun _ a => a) (fun i => (pass i).2.1),
    fun i _ a => ⟨i,a⟩⟩

theorem noBox {n t c r} (hc : Has n [] c (.arr (P (Stream.box t)) (Stream.box t)))
    (hr : Has n [] r (RType (Stream.box t))) (law : Algebra.Law (Stream.box t) c r) : False :=
  noLaw (t := Stream.box t) (.arrow (.here (b := .var 0) rfl (fun _ => rfl))) hc hr law

end F17.OpenResidual
