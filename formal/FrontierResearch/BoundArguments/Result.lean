import FrontierResearch.BoundArguments.Head

namespace F17.BoundArguments
open Pure.Model Diagonal Probes
open Tags (extendAt ap count initial bot cb)
open Returning (endsAt)
open Interaction (recursion)

theorem trace {U t σ x} (p : ¬ holds U t σ x) :
    ∃ l : List Ty, l.length ≤ count t ∧ ∀ i, i ∉ l → ¬ front U (exceptLabel U i) t σ x := by
  induction t generalizing x σ with
  | var => exact ⟨[],Nat.le_refl _,fun _ _ => p⟩
  | arr a b _ r =>
    have m : ∃ y, Closed y ∧ holds U a σ y ∧ ¬ holds U b σ (ap x y) :=
      Classical.byContradiction fun no => p (fun y c z =>
        Classical.byContradiction fun k => no ⟨y,c,z,k⟩)
    obtain ⟨y,c,z,k⟩ := m
    obtain ⟨l,d,h⟩ := r k
    exact ⟨l,d,fun i v w => h i v (w y c z)⟩
  | all t r =>
    have m : ∃ j, Ty.ok 0 j ∧ ∃ q, U j q ∧ ¬ holds U t (extendAt 0 q σ) (ap x (code j)) :=
      Classical.byContradiction fun no => p (fun j o q v =>
        Classical.byContradiction fun k => no ⟨j,o,q,v,k⟩)
    obtain ⟨j,o,q,v,k⟩ := m
    obtain ⟨l,d,h⟩ := r k
    refine ⟨j :: l,Nat.succ_le_succ d,fun i u w => h i (fun y => u (List.mem_cons_of_mem _ y)) ?_⟩
    exact w j o q ⟨v,fun e => u (by simp [e])⟩

theorem constructor {b c a w} (e : endsAt 0 b) (p : Form true 0 [] c (.arr a (.all b)))
    (quiet : ¬ exposed (.all b) 0 [] c) :
    holds (big (.all b) w (tests (.all b) c)) (.all b) initial (start (.all b) c) := by
  let n := Ty.all b
  apply Classical.byContradiction
  intro miss
  obtain ⟨l,d,y⟩ := trace miss
  have extra : ¬ tests n c ⊆ l := by
    intro sub
    have g := (Probes.distinct _ _).length_le_of_subset sub
    rw [size] at g
    exact Nat.not_succ_le_self _ (Nat.le_trans g d)
  apply extra
  intro i v
  apply Classical.byContradiction
  intro outside
  obtain ⟨_,r,lt,_,z⟩ := properties v
  have ok : agrees (big n w (tests n c)) (base n) initial :=
    fun _ eq => False.elim ((differs _).2 eq)
  cases p with
  | input _ len => simp at len
  | lam _ body =>
    apply y _ outside
    unfold start raw
    rw [val,Tags.eval (finVal _ (Tags.fixed _) (Tags.change _)) cb]
    apply beginAt e v r body rfl lt quiet (legalBase n) ok (fun _ _ eq => z eq.symm)
      (Stream.Raw.valid.pushD cb) ⟨0,rfl,rfl⟩
    intro j t g
    cases j with
    | zero => exact basic _ _ _
    | succ j => simp at g

/-- No shape test on the inputs of the carrier. A remaining alternative
is an unsafe proper match in the recursor, in the sense of C031. -/
theorem necessary {b c a r f} (o : Ty.ok 0 (.all b)) (e : endsAt 0 b)
    (p : Form true 0 [] c (.arr a (.all b))) (z : Has 0 [] r (recursion (.all b) f))
    (law : Algebra.Law (.all b) c r) :
    exposed (.all b) 0 [] c ∨ atSite (.all b) true r := by
  apply Classical.byContradiction
  intro no
  have h := constructor (w := start (.all b) c) e p (fun k => no (.inl k))
  exact noFix (accessible h (recursorPasses o h z (fun k => no (.inr k)))) (self o law)

theorem required {b c a r f} (o : Ty.ok 0 (.all b)) (e : endsAt 0 b) (u : bare (.all b))
    (p : Form true 0 [] c (.arr a (.all b))) (z : Has 0 [] r (recursion (.all b) f))
    (law : Algebra.Law (.all b) c r) : exposed (.all b) 0 [] c :=
  (necessary o e p z law).resolve_right (impossible (Diagonal.unique u) r 0 [])

end F17.BoundArguments
