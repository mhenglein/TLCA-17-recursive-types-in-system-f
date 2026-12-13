import FrontierResearch.Probes.Constructor

namespace F17.Probes
open Pure.Model Diagonal
open Tags (initial extendAt ap)
open Interaction (recursion)

theorem safeAt {n w l a t σ y i} (v : i ∈ l) (d : w ≠ spike i)
    (o : Ty.ok 0 a) (s : safe 0 t)
    (h : holds (big n w l) (.all t) σ y) (q) :
    holds (big n w l) t (extendAt 0 q σ) (ap y (code a)) :=
  meet d s (h a o _ (fun _ => .inl (.inr rfl)))
    (h a o _ (fun _ => .inr ⟨i,v,.inr rfl⟩))

theorem bigPermits {n w l i} (v : i ∈ l) (d : w ≠ spike i) (o : Ty.ok 0 n)
    (p : holds (big n w l) n initial w) : permits (big n w l) (critical n true) := by
  intro a b τ σ f h g no y
  by_cases t : safe 0 b
  · exact safeAt v d (filledClosed h _ _) t y _
  apply y _ (filledClosed h _ _)
  by_cases x : ∃ k, a = Ty.var k
  · obtain ⟨k,rfl⟩ := x
    simpa [interp,fill,holds] using g k
  intro u
  have z : a = n := Classical.byContradiction (fun e => no ⟨⟨x,τ,h,u⟩,fun _ => e,t⟩)
  subst a
  left
  change holds _ _ σ w
  rw [fixed o _ σ initial]
  exact p

theorem separate {b c w y i} (v : i ∈ tests (.all b) c)
    (p : holds (big (.all b) w (tests (.all b) c)) (.all b) initial y) : y ≠ spike i := by
  intro e
  rw [e] at p
  exact excludes (properties v).1 (properties v).2.2.2.1 p

theorem recursorPasses {b c r f} (o : Ty.ok 0 (.all b))
    (p : holds (big (.all b) (start (.all b) c) (tests (.all b) c)) (.all b) initial
      (start (.all b) c))
    (z : Has 0 [] r (recursion (.all b) f)) (m : ¬ atSite (.all b) true r) :
    holds (big (.all b) (start (.all b) c) (tests (.all b) c)) (recursion (.all b) f)
      initial (raw (.all b) r) := by
  let n := Ty.all b
  let i := spare (bound n c) 0
  have v : i ∈ tests n c := List.mem_map.mpr ⟨0,List.mem_range.mpr (Nat.zero_lt_succ _),rfl⟩
  exact typing (bigPermits v (separate v p) o p) z m (legalBase _) (fun _ e => False.elim ((differs _).2 e))
    Stream.Raw.valid (by intro j t k; simp at k)

end F17.Probes
