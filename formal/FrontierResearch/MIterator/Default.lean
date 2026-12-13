import FrontierResearch.MIterator.Inverse

namespace F17.MIterator
open Pure.Model Square Fibre Instances Rectangles
open Tags (codes ap bot cb apBot closedAp)

variable {A : Type} {ρ : A → A → Assignment} {b v : Ty}

abbrev unknown (t : Ty) (σ : Assignment) : Can :=
  ⟨fun f => ∀ c, holds full t (extendAt 0 c σ) f,fun _ => basic _ _ _⟩

/-- Finite rows at the default tag, even with *all* candidates.
Both functions are inputs, one on each side of the relation. -/
theorem arbitrary (n : sign false 0 v)
    (u : Uniform (fun p q => test b (ρ p q)))
    (w : Uniform (fun p q : A × D => test v
      (extendAt 0 (pre (test b (ρ p.1 q.1)) p.2 q.2) (ρ p.1 q.1)))) :
    Uniform (fun p q => unknown (stepBody b v) (ρ p q)) := by
  have e (p q) := eliminate (u.specialize p q) n
  obtain ⟨R,r,h⟩ := u
  obtain ⟨S,s,k⟩ := w
  let z (x : (A × D) × D) := (x.1.1,ap x.2 bot)
  let out (x : (A × D) × D) := ((x.1.1,x.2),ap x.1.2 x.2)
  let use (x : (A × D) × D) := Closed x.2
  have ok := (box use use).combine (r.pull z z) And
  refine ⟨_,(ok.combine (s.pull out out) (fun P Q => P → Q)).quantify,fun p q f => ?_⟩
  refine (e p q f).trans ?_
  constructor
  · intro check a b g
    apply (k (p,a) (q,b) (act f (two a b))).mp
    exact check (two a b) (goodTwo g.1.1 g.1.2)
      ((h p q (act (two a b) (diag bot))).mpr g.2)
  · intro check t g a
    exact (k (p,t .a) (q,t .b) (act f t)).mpr
      (check (t .a) (t .b) ⟨⟨g .a,g .b⟩,(h p q _).mp a⟩)

theorem bitsSmall : small bits := (Body.var 0).finite

/-- When the hidden relation is fixed, use the ordinary arrow twice. -/
theorem specified {c} (a : small c)
    (u : Uniform (fun p q => test b (ρ p q)))
    (w : Uniform (fun p q => test v (extendAt 0 c (ρ p q)))) :
    Uniform (fun p q => test (stepBody b v) (extendAt 0 c (ρ p q))) := by
  have m := ((Rectangles.fixed a).arrow u).arrow w
  obtain ⟨R,r,h⟩ := m
  refine ⟨_,r,fun p q f => ?_⟩
  refine Iff.trans ?_ (h p q f)
  simp only [test,interp,stepBody,holds,weaken]
  rfl

end F17.MIterator
