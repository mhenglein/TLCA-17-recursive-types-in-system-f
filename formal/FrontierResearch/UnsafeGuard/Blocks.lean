/- The semantic carrier here consists of closed values. Application is total
on it. No syntax or normalization hypotheses on those values are needed. -/
namespace F17.UnsafeGuard

inductive Simple where
  | base
  | arr (a b : Simple)

variable {D I : Type} (ap : D → D → D) (C : D → Prop)

/-- Two inputs agree on the base set, or respect agreement at arrows. -/
def rel : Simple → D → D → Prop
  | .base, x, y => C x ∧ x = y
  | .arr a b, f, g => ∀ x y, rel a x y → rel b (ap f x) (ap g y)

theorem partialEq (t : Simple) :
    (∀ x y, rel ap C t x y → rel ap C t y x) ∧
    (∀ x y z, rel ap C t x y → rel ap C t y z → rel ap C t x z) := by
  induction t with
  | base =>
    simp only [rel]
    constructor
    · rintro x y ⟨h,rfl⟩; exact ⟨h,rfl⟩
    · rintro x y z ⟨h,rfl⟩ ⟨_,rfl⟩; exact ⟨h,rfl⟩
  | arr a b ha hb =>
    simp only [rel]
    constructor
    · intro f g h x y p
      exact hb.1 _ _ (h y x (ha.1 _ _ p))
    · intro f g k h l x y p
      exact hb.2 _ _ _ (h x y p) (l y y (ha.2 _ _ _ (ha.1 _ _ p) p))

/-- Only base tests refer to the partition. Arrows test all passing tuples. -/
def holds (E : I → I → Prop) : Simple → (I → D) → Prop
  | .base, x => ∀ i j, E i j → C (x i) ∧ x i = x j
  | .arr a b, f => ∀ x, holds E a x → holds E b (fun i => ap (f i) (x i))

def Paired (E : I → I → Prop) := ∀ i, ∃ j, i ≠ j ∧ E i j

theorem blocks {E : I → I → Prop} (pair : Paired E) (t : Simple) (f : I → D) :
    holds ap C E t f ↔ ∀ i j, E i j → rel ap C t (f i) (f j) := by
  induction t generalizing f with
  | base => simp only [holds,rel]
  | arr a b ha hb =>
    rw [holds]
    constructor
    · intro h
      have different (i j) (ne : i ≠ j) (e : E i j) :
          rel ap C (.arr a b) (f i) (f j) := by
        rw [rel]
        intro x y p
        classical
        let xs := fun k => if k = i then x else y
        have good : holds ap C E a xs := by
          apply (ha xs).mpr
          intro k l _
          have s := partialEq ap C a
          have q := s.1 _ _ p
          unfold xs
          split <;> split
          · exact s.2 _ _ _ p q
          · exact p
          · exact q
          · exact s.2 _ _ _ q p
        have r := (hb _).mp (h xs good) i j e
        simpa only [xs, if_pos rfl, if_neg (Ne.symm ne)] using r
      intro i j e
      by_cases p : i = j
      · subst j
        obtain ⟨k,n,d⟩ := pair i
        have r := different i k n d
        have s := partialEq ap C (.arr a b)
        exact s.2 _ _ _ r (s.1 _ _ r)
      · exact different i j p e
    · intro h x hx
      apply (hb _).mpr
      intro i j e
      have q := h i j e
      rw [rel] at q
      exact q _ _ ((ha x).mp hx i j e)

theorem weaken {E : I → I → Prop} (pair : Paired E) (t : Simple) (f : I → D)
    (h : holds ap C (fun _ _ => True) t f) : holds ap C E t f := by
  have full : Paired (fun (_ _ : I) => True) := by
    intro i
    obtain ⟨j,n,_⟩ := pair i
    exact ⟨j,n,trivial⟩
  exact (blocks ap C pair t f).mpr fun i j _ => (blocks ap C full t f).mp h i j trivial

abbrev Four := Bool × Bool

def rows (i j : Four) := i.1 = j.1
def cols (i j : Four) := i.2 = j.2

theorem rowPair : Paired rows := by
  rintro ⟨a,b⟩
  exact ⟨(a,!b),by cases a <;> cases b <;> decide,rfl⟩

theorem colPair : Paired cols := by
  rintro ⟨a,b⟩
  exact ⟨(!a,b),by cases a <;> cases b <;> decide,rfl⟩

theorem four (t : Simple) (f : Four → D) :
    holds ap C (fun _ _ => True) t f ↔ holds ap C rows t f ∧ holds ap C cols t f := by
  constructor
  · intro h
    exact ⟨weaken ap C rowPair t f h, weaken ap C colPair t f h⟩
  · rintro ⟨hr,hc⟩
    have full : Paired (fun (_ _ : Four) => True) := by
      intro i
      obtain ⟨j,n,_⟩ := rowPair i
      exact ⟨j,n,trivial⟩
    apply (blocks ap C full t f).mpr
    intro i j _
    let k : Four := (i.1,j.2)
    exact (partialEq ap C t).2 _ _ _
      ((blocks ap C rowPair t f).mp hr i k rfl)
      ((blocks ap C colPair t f).mp hc k j rfl)

end F17.UnsafeGuard
