import FrontierResearch.LinkedCalls.Policy

namespace F17.LinkedCalls
open Pure.Model Diagonal Probes BoundArguments
open Tags (Can extendAt next ap)
open Instances (sign)

def external (n : Ty) : Sites := fun a t => pattern n a ∧ ¬ internal a ∧ ¬ safe 0 t

theorem intersect {q : Can} {u v} (e : u ≠ v) {k t} (s : safe k t) {U V σ y}
    (a : side U V false t (extendAt k (extra q u) σ) y)
    (b : side U V false t (extendAt k (extra q v) σ) y) :
    side U V false t (extendAt k q σ) y := by
  induction t generalizing k σ y with
  | var i =>
    by_cases i0 : i = k
    · subst i
      simp only [side,extendAt,Nat.lt_irrefl,↓reduceIte,extra] at a b ⊢
      exact a.elim id (fun m => b.elim id (fun p => False.elim (e (m.symm.trans p))))
    · simpa [side,extendAt,i0] using a
  | arr d t _ p =>
    intro x g h
    apply p s.2
    · exact a x g ((mono (q := q) (r := extra q u) (fun _ z => Or.inl z) U V true d σ k x).1 s.1 h)
    · exact b x g ((mono (q := q) (r := extra q v) (fun _ z => Or.inl z) U V true d σ k x).1 s.1 h)
  | all t p =>
    intro i o c l
    rw [← next]
    apply p s
    · rw [next]; exact a i o c l
    · rw [next]; exact b i o c l


theorem applyAt {n w i a t τ σ f d} (e : w ≠ Fibre.hi) (v : Fresh n i)
    (o : legal τ) (h : agrees (main n w) τ σ) (u : avoids i d τ)
    (sz : width a < width i) (z : ∀ j, a = Ty.var j → j < d → sign false 0 t)
    (miss : ¬ external n a t)
    (p : side (main n w) (privateAt n w i) false (.all t) σ f) :
    side (main n w) (privateAt n w i) false (Ty.put 0 a t) σ
      (ap f (code (fill τ a 0))) := by
  let U := main n w
  let V := privateAt n w i
  let q := upper U V a σ
  have lo (x) : side U V true a σ x → q.holds x :=
    let m := sandwich (U := U) (V := V) (fun _ _ g => g.1) a σ x
    m.2 ∘ m.1
  apply (BoundArguments.substitute (U := U) (V := V) t 0 a σ _ lo (fun _ k => k)).2
  by_cases hit : fill τ a 0 = i
  · have g : ∃ j, a = Ty.var j := Classical.byContradiction fun no =>
      Nat.ne_of_lt sz (congrArg width (v.2.1 _ ⟨no,τ,o,hit⟩))
    obtain ⟨j,rfl⟩ := g
    have y : τ j = i := by simpa [fill] using hit
    have lt : j < d := Nat.lt_of_not_ge (fun k => u j k y)
    apply (mono (q := q) (r := top) (fun _ _ => trivial) U V false t σ 0 _).2 (z j rfl lt)
    exact p _ (filledClosed o _ _) top ⟨fun _ => .inl trivial,fun _ => rfl⟩
  have other (q : Can) : fill τ a 0 = i → q = top := fun y => False.elim (hit y)
  by_cases s : safe 0 t
  · exact intersect e s
      (p _ (filledClosed o _ _) _ ⟨fun _ => .inl (.inr rfl),other _⟩)
      (p _ (filledClosed o _ _) _ ⟨fun _ => .inr (.inl (.inr rfl)),other _⟩)
  apply p _ (filledClosed o _ _) q
  refine ⟨?_,other _⟩
  by_cases g : ∃ j, a = Ty.var j
  · obtain ⟨j,rfl⟩ := g
    simpa [q,upper,side,fill] using h j
  intro y
  have k : internal a := Classical.byContradiction fun no => miss ⟨⟨g,τ,o,y⟩,no,s⟩
  refine .inr (.inr ⟨i,v,?_⟩)
  rw [show mark i n = mark i a from y ▸ preserve o i a 0 k]
  exact markPass _ _ _ _ _

theorem recover (n w i t σ y) :
    (Probes.check true t → holds (main n w) t σ y → side (main n w) (privateAt n w i) true t σ y) ∧
    (Probes.check false t → side (main n w) (privateAt n w i) false t σ y → holds (main n w) t σ y) := by
  induction t generalizing σ y with
  | var _ => exact ⟨fun _ h => h,fun _ h => h⟩
  | arr a b p q =>
    constructor
    · intro t h x v u; exact (q _ _).1 t.2 (h _ v ((p _ _).2 t.1 u))
    · intro t h x v u; exact (q _ _).2 t.2 (h _ v ((p _ _).1 t.1 u))
  | all b p =>
    constructor
    · intro t h j o c k; exact (p _ _).1 t.2 (h j o c k)
    · intro t h j o c k
      apply (p _ _).2 t.2
      by_cases m : j = i
      · have a := h j o top ⟨fun _ => .inl trivial,fun _ => rfl⟩
        exact (mono (q := c) (r := top) (fun _ _ => trivial) _ _ false b σ 0 _).2 (t.1 rfl) a
      · exact h j o c ⟨k,fun e => False.elim (m e)⟩

end F17.LinkedCalls
