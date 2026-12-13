import FrontierResearch.Continuation.Graph

/-! On the inner type M = ∀B.S(B), use equality at 0 and the
emptiness bit at 1. Only the latter test has a finite count. -/
namespace F17.Continuation
open Pure.Model F17.Stream
open Six (Simple)
open Tags (ap bot codes closedAp)
open Positions (check σ bit insertAt)

theorem unchanged {b} (p : Simple b) {ι κ : Type}
    (w : Positions.Policy ι) (u : Positions.Policy κ) (ρ) :
    check w b ρ = check u b ρ := by
  induction p with
  | var => rfl
  | arr _ _ a c => rw [check,check,a,c]

def equal : Positions.Can := ⟨Eq,rfl⟩

theorem exactTest {b} (p : Simple b) (o : Ty.ok 1 b) {x y} (cx : Closed x) (cy : Closed y) :
    check (Markers.test (Markers.all 1)) b (insertAt 0 equal σ) x y ↔ x = y := by
  induction p generalizing x y with
  | var i =>
    change i < 1 at o
    have e : i = 0 := by omega
    subst i
    rfl
  | arr _ _ ih ig =>
    constructor
    · intro h
      rw [← Tags.eta cx,← Tags.eta cy]
      apply Tags.absEq
      intro u c
      exact (ig o.2 (closedAp cx u) (closedAp cy u)).mp
        (h u u c c ((ih o.1 c c).mpr rfl))
    · rintro rfl u v cu cv a
      rw [(ih o.1 cu cv).mp a]
      exact (ig o.2 (closedAp cx v) (closedAp cx v)).mpr rfl

theorem sameZero {b} (p : Simple b) (o : Ty.ok 1 b) {x y}
    (cx : Closed x) (cy : Closed y) (h : R (.all b) x y) :
    agrees x y :=
  (exactTest p o (sliceClosed cx 0) (sliceClosed cy 0)).mp (h 0 equal (.inl rfl))

theorem atOne {b} (p : Simple b) {x y} (h : R (.all b) x y) :
    Positions.R b (slice x 1) (slice y 1) := by
  have r := h 1 bit (Or.inr ⟨Nat.le_refl _,rfl⟩)
  rw [Markers.fresh,unchanged p _ (Positions.two True)] at r
  exact r

theorem rebuild {b} (p : Simple b) {x y} (self : R (.all b) y y)
    (a : agrees x y) (d : Positions.R b (slice x 1) (slice y 1)) :
    R (.all b) x y := by
  intro i c e
  change check _ _ _ (slice x i) (slice y i)
  rcases e with rfl|⟨le,rfl⟩
  · rw [show slice x 0 = slice y 0 from a]
    exact self 0 c (Or.inl rfl)
  · rcases Nat.eq_zero_or_pos i with rfl|hi
    · rw [show slice x 0 = slice y 0 from a]
      exact self 0 bit (Or.inl rfl)
    · have t : i = 1 := Nat.le_antisymm le hi
      subst i
      rw [Markers.fresh,unchanged p _ (Positions.two True)]
      exact d

theorem transfer {b x y u v} (p : R (.all b) x y) (a : Same u x) (d : Same v y) :
    R (.all b) u v := by
  intro i c e
  have l : i ≤ 1 := e.elim (by rintro rfl; decide) (fun q => q.1)
  change check _ _ _ (slice u i) (slice v i)
  rw [a _ l,d _ l]
  exact p i c e

/-- Add the entire M relation at 1. This keeps all instances available
at 0. The added candidate can only strengthen the test on the input M. -/
def extra (m : Ty) : Positions.Policy Nat where
  left := codes.get
  right := codes.get
  allow := fun i c => Markers.includeTag (Markers.all 1) i c ∨
    (i = 1 ∧ c = Positions.interp (Markers.test (Markers.all 1)) m σ)
  validLeft := codes.valid
  validRight := codes.valid
  defaultTag _ := ⟨0,Or.inl (Or.inl rfl),rfl,rfl⟩

theorem sampleSelf {b} (p : Simple b) {x} (v : ValidAt (wrap (.all b)) x)
    {i} (hi : i ≤ 1) : R (.all b) (sample x i) (sample x i) := by
  let c := Positions.interp (Markers.test (Markers.all 1)) (.all b) σ
  have a : (extra (.all b)).allow i c := by
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr ⟨rfl,rfl⟩
  have g := v.binary (extra (.all b)) rfl rfl (by
    rintro j _ ((e|⟨le,_⟩)|⟨e,_⟩)
    · exact Or.inl e
    · change j ≤ 1 at le
      omega
    · exact Or.inr e) (fun _ => Or.inl (Or.inl rfl)) i c a
  apply g ident ident identClosed identClosed
  intro u w cu cw h
  rw [identAp cu,identAp cw]
  rw [Positions.weaken] at h
  change R (.all b) u w
  intro j d l
  rw [unchanged p _ (extra (.all b))]
  exact h j d (.inl l)

end F17.Continuation
