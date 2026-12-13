import FrontierResearch.Rectangles.Rows

/-! A family has finitely many rows even when each side supplies its
own parameter. Extending a relation by one independent pair preserves
this property. -/
namespace F17.Rectangles
open Pure.Model Square Fibre Instances
open Tags (ap)

variable {A B : Type}

def Uniform (f : A → A → Can) :=
  ∃ R : A × D → A × D → Prop, FiniteRows R ∧
    ∀ p q x, (f p q).holds x ↔ R (p,x .a) (q,x .b)

theorem fixed {c} (s : small c) : Uniform (fun _ _ : A => c) := by
  obtain ⟨R,r,e⟩ := s
  exact ⟨_,FiniteRows.pull (R := R) r Prod.snd Prod.snd,fun _ _ => e⟩

theorem Uniform.specialize {f : A → A → Can} (h : Uniform f) (p q : A) :
    small (f p q) := by
  obtain ⟨R,r,e⟩ := h
  exact ⟨_,r.pull (fun x => (p,x)) (fun y => (q,y)),e _ _⟩

theorem Uniform.pull {f : A → A → Can} (h : Uniform f) (u v : B → A) :
    Uniform (fun p q => f (u p) (v q)) := by
  obtain ⟨R,r,e⟩ := h
  exact ⟨_,r.pull (fun x => (u x.1,x.2)) (fun y => (v y.1,y.2)),fun _ _ => e _ _⟩

def add (c : Can) (x y : D) : Can :=
  ⟨fun z => c.holds z ∨ (z .a = x ∧ z .b = y),Or.inl c.base⟩

theorem Uniform.addPair {f : A → A → Can} (h : Uniform f) :
    Uniform (fun p q : A × D => add (f p.1 q.1) p.2 q.2) := by
  obtain ⟨R,r,e⟩ := h.pull (B := A × D) Prod.fst Prod.fst
  let eq (x : (A × D) × D) := x.2 = x.1.2
  refine ⟨_,r.combine (box eq eq) Or,fun p q x => ?_⟩
  exact or_congr (e _ _ _) Iff.rfl

def arrowCan (c d : Can) : Can := ⟨fun f => ∀ x, good x → c.holds x → d.holds (act f x),
  by intro x _ _; rw [actBot]; exact d.base⟩

theorem Uniform.arrow {f g : A → A → Can} (u : Uniform f) (v : Uniform g) :
    Uniform (fun p q => arrowCan (f p q) (g p q)) := by
  obtain ⟨R,r,e⟩ := u
  obtain ⟨S,s,d⟩ := v
  let a (x : (A × D) × D) := (x.1.1,x.2)
  let b (x : (A × D) × D) := (x.1.1,ap x.1.2 x.2)
  let use (x : (A × D) × D) := Closed x.2
  have both := (box use use).combine (r.pull a a) And
  refine ⟨_,(both.combine (s.pull b b) (fun P Q => P → Q)).quantify,fun p q x => ?_⟩
  constructor
  · intro h y z hz
    exact (d p q _).mp (h (two y z) (goodTwo hz.1.1 hz.1.2) ((e _ _ _).mpr hz.2))
  · intro h y gy t
    exact (d p q _).mpr (h (y .a) (y .b) ⟨⟨gy .a, gy .b⟩,(e _ _ _).mp t⟩)

end F17.Rectangles
