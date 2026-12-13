import FrontierResearch.Rectangles.Uniform

/-! At every tag, admit a short list of fixed relations, together
with the minimum enlarged by up to m independent pairs. -/
namespace F17.Rectangles
open Pure.Model Square Fibre Instances
open Tags (ap codes)

inductive Extra : Nat → Can → Can → Prop where
  | stop (m c) : Extra m c c
  | more {m c d} (x y) : Extra m (add c x y) d → Extra (m+1) c d

def allow (m : Nat) (l : List Can) : Policy :=
  fun i c => three i ∧ (c ∈ l ∨ Extra m least c)

variable {A : Type}

def Family (σ : A → A → Assignment) := ∀ n, Uniform (fun p q => σ p q n)

theorem Family.pull {B : Type} {σ : A → A → Assignment} (f : Family σ) (u v : B → A) :
    Family (fun p q => σ (u p) (v q)) := fun n => (f n).pull u v

theorem Family.push {σ : A → A → Assignment} (f : Family σ) {c : A → A → Can}
    (h : Uniform c) : Family (fun p q => extendAt 0 (c p q) (σ p q)) := by
  intro j
  cases j with
  | zero => exact h
  | succ j => exact f j

/-- Start with a uniform family. At a new pair, extend the left
parameter by the left value, and the right parameter by the right value. -/
theorem extraTests {W b} (i : Nat)
    (ih : ∀ {B : Type} {τ : B → B → Assignment}, Family τ →
      Uniform (fun p q => interp W b (τ p q)))
    (m : Nat) {σ : A → A → Assignment} (s : Family σ)
    {c : A → A → Can} (u : Uniform c) :
    ∃ R : A × D → A × D → Prop, FiniteRows R ∧
    ∀ p q x, (∀ d, Extra m (c p q) d →
      holds W b (extendAt 0 d (σ p q)) (act x (diag (codes.get i)))) ↔
        R (p,x .a) (q,x .b) := by
  induction m generalizing A with
  | zero =>
    obtain ⟨R,h,e⟩ := ih (s.push u)
    let f (p : A × D) := (p.1,ap p.2 (codes.get i))
    refine ⟨_,h.pull f f,fun p q x => ?_⟩
    constructor
    · intro t
      exact (e p q (act x (diag (codes.get i)))).mp (t _ (.stop _ _))
    · intro a d v
      cases v
      exact (e p q _).mpr a
  | succ m ind =>
    obtain ⟨R,h,e⟩ := ih (s.push u)
    let f (p : A × D) := (p.1,ap p.2 (codes.get i))
    obtain ⟨S,r,k⟩ := ind (s.pull Prod.fst Prod.fst) u.addPair
    let flip (z : (A × D) × D) := ((z.1.1,z.2),z.1.2)
    refine ⟨_,(h.pull f f).combine (r.pull flip flip).quantify And,fun p q x => ?_⟩
    constructor
    · intro t
      refine ⟨(e p q (act x (diag (codes.get i)))).mp (t _ (.stop _ _)),?_⟩
      intro a b
      exact (k (p,a) (q,b) x).mp (fun _ v => t _ (.more a b v))
    · rintro ⟨t,w⟩ d v
      cases v with
      | stop => exact (e p q _).mpr t
      | more a b h => exact (k (p,a) (q,b) x).mpr (w a b) _ h

end F17.Rectangles
