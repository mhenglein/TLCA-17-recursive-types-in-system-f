import FrontierResearch.MIterator.Default

namespace F17.MIterator
open Pure.Model Square Fibre Instances Rectangles
open Tags (codes ap bot cb apBot closedAp)

variable {A : Type} {ρ : A → A → Assignment} {b v : Ty}

theorem polyCount {a} (u : Uniform (fun p q => test a (ρ p q))) :
    Uniform (fun p q => test (P a) (ρ p q)) := by
  obtain ⟨R,r,h⟩ := u
  let z (x : (A × D) × D) := Closed x.2
  let read (i) (x : (A × D) × D) := (x.1.1,obs x.1.2 i x.2)
  let out (i) := ((box z z).combine (r.pull (read i) (read i)) (fun P Q => P → Q)).quantify
  refine ⟨_,allList (List.range 4) _ (fun i _ => out i),fun p q f => ?_⟩
  refine (polyTest True a (ρ p q) f).trans ?_
  constructor
  · intro tests i m x y g
    exact (h p q _).mp (tests i (Nat.le_of_lt_succ (List.mem_range.mp m))
      _ (goodTwo g.1 g.2))
  · intro tests i m x g
    exact (h p q _).mpr (tests i (List.mem_range.mpr (Nat.lt_succ_of_le m))
      (x .a) (x .b) ⟨g .a,g .b⟩)

/-- The default tag uses arbitrary candidates. At 1, 2 and 3 test
the total candidate, and at 3 also test bit agreement. -/
theorem together {t}
    (a : Uniform (fun p q => unknown t (ρ p q)))
    (u : Uniform (fun p q => test t (extendAt 0 total (ρ p q))))
    (v : Uniform (fun p q => test t (extendAt 0 bits (ρ p q)))) :
    Uniform (fun p q => test (.all t) (ρ p q)) := by
  obtain ⟨R,r,h⟩ := a
  obtain ⟨S,s,k⟩ := u
  obtain ⟨L,l,w⟩ := v
  let read (i) (x : A × D) := (x.1,ap x.2 (codes.get i))
  let all := allList (List.range 4) _ (fun i _ => s.pull (read i) (read i))
  refine ⟨_, (r.pull (read 0) (read 0)).combine
    (all.combine (l.pull (read 3) (read 3)) And) And,fun p q f => ?_⟩
  let app (i) := act f (diag (codes.get i))
  constructor
  · intro y
    refine ⟨(h p q (app 0)).mp (fun c => y 0 c (zero _ _)),?_,?_⟩
    · intro i m
      exact (k p q (app i)).mp (y i total
        ⟨Nat.le_of_lt_succ (List.mem_range.mp m),Or.inr (Or.inl rfl)⟩)
    · exact (w p q (app 3)).mp (y 3 bits
        ⟨Nat.le_refl _,Or.inr (Or.inr ⟨trivial,rfl,rfl⟩)⟩)
  · rintro ⟨a,b,g⟩ i c ⟨n,rfl|rfl|⟨_,rfl,rfl⟩⟩
    · exact (h p q (app 0)).mpr a c
    · exact (k p q (app i)).mpr (b i (List.mem_range.mpr (Nat.lt_succ_of_le n)))
    · exact (w p q (app 3)).mpr g

theorem count {t p} (h : Shape p t) (s : Family ρ) :
    Uniform (fun x y => test t (ρ x y)) := by
  induction h generalizing A with
  | var _ j => exact s j
  | arr _ _ a b => exact (a s).arrow (b s)
  | poly _ a => exact polyCount (a s)
  | call _ _ n b v =>
    apply together
    · exact arbitrary n (b s) (v ((s.pull Prod.fst Prod.fst).push (preUniform (b s))))
    · exact specified readyTotal.1 (b s) (v (s.push (Rectangles.fixed readyTotal.1)))
    · exact specified bitsSmall (b s) (v (s.push (Rectangles.fixed bitsSmall)))

end F17.MIterator
