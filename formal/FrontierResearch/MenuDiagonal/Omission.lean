import FrontierResearch.MenuDiagonal.Loop

namespace F17.MenuDiagonal
open Pure.Model Diagonal CarrierAmplification FiniteSpecialisation.Relative
open Tags (Can ap closedAp eval initial)

def supports (W : Policy) (n b : Ty) (j p : D) (q : Can) :=
  W b q ∧ (∀ v, Closed v → q.holds v → J W n (ap j v)) ∧
    ∀ i : Ty, i.ok 0 → ∀ r, W i r → ∀ z, Closed z → r.holds z → q.holds (ap (ap p (code i)) z)

def avoids (w j : D) (q : Can) := ∀ v, Closed v → q.holds v → w ≠ ap j v
def supportedAt (W n a b f p w) := ∀ z, Closed z → covers W a z →
  fits W n b (run f w z) (run p w z)
def omittedAt (W n a b f p w) := ∀ z, Closed z → covers W a z →
  ∃ q, supports W n b (run f w z) (run p w z) q ∧ avoids w (run f w z) q

variable {W : Policy} {n a b c : Ty} {e d : Tm} {j f p w : D}
  (h : Embeds 0 (T n) n e d) (m : menu W e d)
  (o : c.ok 0) (k : separates W c)
include h m o k

theorem atCheck (u : Closed w) (v : Closed j) {y} (r : Closed y) :
    J W n (ap (check e c w j) y) ↔ J W n (ap j y) ∧ w ≠ ap j y := by
  rw [check,eval (checkInner _ _ _ _) r,
    conjunction h m o k (closedAp v _) (neClosed _ _ _ _),inequality h m o k u (closedAp v _)]

theorem branch (l : b.ok 0) (u : Closed w) (v : Closed j) (g : Closed p) :
    J W n (E e b (check e c w j) p) ↔ ∃ q, supports W n b j p q ∧ avoids w j q := by
  rw [exactAt h m l (checkGood _ _ _ _) g]
  constructor
  · rintro ⟨q,r,t,s⟩
    exact ⟨q,⟨r,fun y z i => ((atCheck h m o k u v z).mp (t y z i)).1,s⟩,
      fun y z i => ((atCheck h m o k u v z).mp (t y z i)).2⟩
  rintro ⟨q,⟨r,t,s⟩,a⟩
  exact ⟨q,r,fun y z i => (atCheck h m o k u v z).mpr ⟨t y z i,a y z i⟩,s⟩

theorem meaning (r : a.ok 0) (l : b.ok 0) (v : Closed f) (g : Closed p) :
    let x := witness e a b c f p
    J W n x ↔ omittedAt W n a b f p x := by
  let x := witness e a b c f p
  have u := fixpoint e a b c f p
  change J W n x ↔ omittedAt _ _ _ _ _ _ x
  apply Iff.trans (b := J W n (body e a b c f p x))
  · exact iff_of_eq (congrArg (J W n) u.2)
  rw [body,universal h m r (familyGood _ _ _ _ _ _)]
  constructor
  · intro t z y b'
    have e' := t z y b'
    rw [family,eval (familyInner _ _ _ _ _ _) y] at e'
    exact (branch h m o k l u.1 (closedAp (closedAp v _) _) (closedAp (closedAp g _) _)).mp e'
  intro t z y b'
  rw [family,eval (familyInner _ _ _ _ _ _) y]
  exact (branch h m o k l u.1 (closedAp (closedAp v _) _) (closedAp (closedAp g _) _)).mpr (t z y b')

theorem simultaneous (r : a.ok 0) (l : b.ok 0) (v : Closed f) (g : Closed p)
    (t : ∀ w, Closed w → ¬ J W n w → supportedAt W n a b f p w) :
    let x := witness e a b c f p
    Closed x ∧ J W n x ∧ omittedAt W n a b f p x := by
  let x := witness e a b c f p
  have u := (fixpoint e a b c f p).1
  have equiv := meaning h m o k r l v g
  have i : J W n x := by
    apply Classical.byContradiction
    intro bad
    apply bad
    apply equiv.mpr
    intro z y s
    obtain ⟨q,q',j,p'⟩ := t x u bad z y s
    refine ⟨q,⟨q',j,p'⟩,?_⟩
    intro a b c l
    exact bad ((congrArg (J W n) l).mpr (j a b c))
  exact ⟨u,i,equiv.mp i⟩

end F17.MenuDiagonal
