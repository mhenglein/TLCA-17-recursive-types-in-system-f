import FrontierResearch.SelectorReader.Traps

/-! Recover the negative tests at a safe binder by intersecting two
downward enlargements. Adapted from Diagonal.Receiver and ProperSubtree.Policy. -/
namespace F17.SelectorReader
open Pure.Model Instances
open Tags (Can extendAt next cb bot)
open Diagonal (safe check)
open ProperSubtree (covers)
open SelectorUnions (Increasing limit)

theorem vary {W : Policy} {c d : Can} (sub : ∀ x, c.holds x → d.holds x)
    (t : Ty) (ρ j x) :
    (sign true j t → holds W t (extendAt j c ρ) x → holds W t (extendAt j d ρ) x) ∧
    (sign false j t → holds W t (extendAt j d ρ) x → holds W t (extendAt j c ρ) x) := by
  induction t generalizing ρ j x with
  | var i =>
    by_cases h : i = j
    · subst i
      simp only [sign,holds,extendAt,Nat.lt_irrefl,↓reduceIte]
      exact ⟨fun _ => sub _,fun s => False.elim (by have := s trivial; contradiction)⟩
    · simp [sign,holds,extendAt,h]
  | arr a b ha hb =>
    constructor
    · intro p f u g r
      exact (hb _ _ _).1 p.2 (f _ g ((ha _ _ _).2 p.1 r))
    · intro p f u g r
      exact (hb _ _ _).2 p.2 (f _ g ((ha _ _ _).1 p.1 r))
  | all b ih =>
    constructor
    · intro p f i a m l
      rw [← next]
      exact (ih _ _ _).1 p (by rw [next]; exact f i a m l)
    · intro p f i a m l
      rw [← next]
      exact (ih _ _ _).2 p (by rw [next]; exact f i a m l)

def extra (q : Can) (x : D) : Can := ⟨fun y => q.holds y ∨ below y x,.inl q.base⟩

theorem extraGood {q : Can} {x} (g : Good q.holds) (h : Clean x) :
    Good (extra q x).holds :=
  ⟨fun _ _ a b => b.imp (g.down a) a.trans,
    fun _ c b => b.elim (g.cap c) (fun z => below.clean z h)⟩

theorem meet {q : Can} {u v} (gq : Good q.holds)
    (e : ∀ {x}, below x u → below x v → below x bot) {k t} (s : safe k t) {W σ y}
    (a : holds W t (extendAt k (extra q u) σ) y)
    (b : holds W t (extendAt k (extra q v) σ) y) :
    holds W t (extendAt k q σ) y := by
  induction t generalizing k σ y with
  | var i =>
    by_cases i0 : i = k
    · subst i
      simp only [holds,extendAt,Nat.lt_irrefl,↓reduceIte,extra] at a b ⊢
      exact a.elim id (fun m => b.elim id (fun p => gq.down (e m p) q.base))
    · simpa [holds,extendAt,i0] using a
  | arr d t _ p =>
    intro x g h
    apply p s.2
    · exact a x g ((vary (d := extra q u) (fun _ z => Or.inl z) d σ k x).1 s.1 h)
    · exact b x g ((vary (d := extra q v) (fun _ z => Or.inl z) d σ k x).1 s.1 h)
  | all t p =>
    intro i o c l
    rw [← next]
    apply p s
    · rw [next]; exact a i o c l
    · rw [next]; exact b i o c l

theorem move {n w} {k : Keys n} (d : Free n) (t σ x) :
    (check true t → holds policy t σ x → holds (after k w) t σ x) ∧
    (check false t → holds (after k w) t σ x → holds policy t σ x) := by
  induction t generalizing σ x with
  | var => exact ⟨fun _ y => y,fun _ y => y⟩
  | arr a b l r =>
    constructor
    · intro kSafe f y z v
      exact (r _ _).1 kSafe.2 (f y z ((l _ _).2 kSafe.1 v))
    · intro kSafe f y z v
      exact (r _ _).2 kSafe.2 (f y z ((l _ _).1 kSafe.1 v))
  | all b ih =>
    constructor
    · intro kSafe f i o q v
      exact (ih _ _).1 kSafe.2 (f i o q v.1)
    · intro kSafe f i o q v
      apply (ih _ _).2 kSafe.2
      by_cases a : i = n
      · subst i
        exact meet v.1 (separate k o) (kSafe.1 rfl)
          (f n o _ ⟨outside d (extraGood v.1 (cleanTrap k.a n)),
            fun _ => .inr (.inl (.inr (below.refl _)))⟩)
          (f n o _ ⟨outside d (extraGood v.1 (cleanTrap k.b n)),
            fun _ => .inr (.inr (.inr (below.refl _)))⟩)
      exact f i o q ⟨v,fun j => False.elim (a j)⟩

theorem guarded {n} (k : Keys n) (d : Free n) (w s f) :
    L s f ↔ holds (after k w) (ty s) initial f := by
  rw [original]
  have m := move (k := k) (w := w) d (ty s) initial f
  exact ⟨m.1 ((shape s).2 true),m.2 ((shape s).2 false)⟩

theorem recoveryBoth {n} (k : Keys n) (d : Free n) (w s) {f} (h : Closed f) :
    (holds policy (ty s) initial f ↔ holds (after k w) (ty s) initial f) ∧
    (holds policy (ty s) initial f → Increasing (fun m => cut m f) ∧
      limit (fun m => cut m f) = f ∧ ∀ m,
        holds policy (ty s) initial (cut m f) ∧
        holds (after k w) (ty s) initial (cut m f)) := by
  refine ⟨(original s f).symm.trans (guarded k d w s f),
    fun p => ⟨increasing h,recoverLimit h,?_⟩⟩
  intro m
  have v := approximation m h (inside s f ((original s f).mpr p))
  exact ⟨(original _ _).mp v,(guarded k d w _ _).mp v⟩

theorem complete {n w} {k : Keys n} (d : Free n) (o : n.ok 0) (z : covers scope true n)
    (p : holds (after k w) n initial w) : accepts (after k w) (after k w) := by
  intro τ σ l h a
  have y : agrees policy τ σ := fun j => (h j).1
  obtain ⟨ok,b⟩ := repair (afterSound k w) (guarded k d w)
  refine ⟨ok l y a,?_⟩
  by_cases v : ∃ i, a = Ty.var i
  · obtain ⟨i,rfl⟩ := v
    simpa [Diagonal.fill,interp,holds] using (h i).2
  intro u
  exact .inl (patternPasses b l y v u z p o)

theorem policies {n c a} (k : Keys n) (d : Free n) (o : n.ok 0)
    (g : check true n) (z : covers scope true n) (p : Has 0 [] c (.arr a n)) :
    accepts policy policy ∧
    holds (after k (start k.a c)) n initial (start k.a c) ∧
    accepts (after k (start k.a c)) (after k (start k.a c)) := by
  have v := typed before k.okA (outside k.freeA smallGood) p bot cb (basic _ _ _)
  have t := (move (k := k) (w := start k.a c) d n initial (start k.a c)).1 g v
  exact ⟨before,t,complete d o z t⟩

end F17.SelectorReader
