import FrontierResearch.Six.Balance

namespace F17.Six
open Pure.Model
open Tags (World codes bot cb ap apBot point cp absD closedAp)
open Square (bit bz bt bound monoArg joinD cj subsetD obs three)
noncomputable section

open Tags (token privateToken)
open Fibre (hi guard guardClosed onTag offTag hiAp)

/-- Keep the principal private tags supplied by x, apart from q+1.
On the omitted tag the result is the default, which lies below it. -/
def trim (q : Nat) (x : D) : D := fun a =>
  ∃ n, n ≠ q ∧ x (token n) ∧ point (token n) a

theorem trimFinite (q) : Tags.Fin (trim q) := by
  rintro x a ⟨n,e,u,v⟩
  exact ⟨[token n],by simpa [Fits] using u,fun _ h => ⟨n,e,h _ (by simp),v⟩⟩

theorem trimLe (q) {x} (h : Closed x) : subsetD (trim q x) x := by
  rintro a ⟨_,_,u,v⟩
  exact h v u

def cut (q i : Nat) := if i = q+1 then 0 else i

theorem trimAt (q i) : trim q (codes.get i) = codes.get (cut q i) := by
  funext a; apply propext
  constructor
  · rintro ⟨n,ne,m,h⟩
    obtain rfl := privateToken m
    rw [cut,if_neg (show n+1 ≠ q+1 by omega)]
    exact h
  · unfold cut; split
    · exact False.elim
    · rename_i e
      cases i with
      | zero => exact False.elim
      | succ n => exact fun h => ⟨n,by omega,Ent.refl,h⟩

def lower (q : Nat) (p : D) := absD (fun x => ap p (trim q x))
def spike (q : Nat) := guard q hi
def upper (q : Nat) (p : D) := joinD p (spike q)
def overlap (q : Nat) (p : D) := guard q (ap p bot)

theorem lowerFin (p q) : Tags.Fin (fun x => ap p (trim q x)) :=
  Tags.finAp (Tags.constFin _) (trimFinite q)
theorem lowerClosed (q) {p} (h : Closed p) : Closed (lower q p) :=
  Tags.closedAbs (lowerFin p q) (fun _ _ => closedAp h _)
theorem spikeClosed (q) : Closed (spike q) := guardClosed _ (cp _)
theorem upperClosed (q) {p} (h : Closed p) : Closed (upper q p) :=
  cj h (spikeClosed _)
theorem overlapClosed (q) {p} (h : Closed p) : Closed (overlap q p) :=
  guardClosed _ (closedAp h _)

theorem lowerLe (q) {p} (h : Closed p) : subsetD (lower q p) p := by
  intro a ha
  have e : absD (ap p) a := by
    obtain ⟨us,m,hits⟩ := ha
    exact ⟨us,m,fun u hu => trimLe q (closedHull _) u (hits u hu)⟩
  rwa [Tags.eta h] at e
theorem overlapLe (q p) : subsetD (overlap q p) (spike q) :=
  fun _ e => ⟨e.1,Square.greatest _⟩

theorem readLow (q p i u x) : read (lower q p) i u x = read p (cut q i) u x := by
  simp only [read,obs,lower,Tags.eval (lowerFin p q) (codes.valid i),trimAt]

theorem readSpike (q i) {u x} (hu : Closed u) (hx : Closed x) :
    read (spike q) i u x = if i = q+1 then 1 else 0 := by
  unfold read obs spike
  split
  · subst i; rw [onTag,hiAp hu,hiAp hx]; exact bt
  · rename_i e; rw [offTag _ _ _ e,apBot,apBot,bz]

theorem readOverlap (q p i u x) : read (overlap q p) i u x =
    if i = q+1 then read p 0 u x else 0 := by
  unfold read obs overlap
  split
  · subst i; rw [onTag]; rfl
  · rename_i e; rw [offTag _ _ _ e,apBot,apBot,bz]

theorem joinRead (p v i u x) :
    read (joinD p v) i u x = max (read p i u x) (read v i u x) := by
  have app (x y z) : ap (joinD x y) z = joinD (ap x z) (ap y z) := by
    funext b; apply propext
    constructor
    · rintro ⟨us,p|q,f⟩
      · exact Or.inl ⟨us,p,f⟩
      · exact Or.inr ⟨us,q,f⟩
    · rintro (⟨us,p,f⟩|⟨us,q,f⟩)
      · exact ⟨us,Or.inl p,f⟩
      · exact ⟨us,Or.inr q,f⟩
  simp only [read,obs,app]
  unfold bit joinD
  split <;> split <;> split <;> simp_all

theorem readUp (q p i) {u x} (hu : Closed u) (hx : Closed x) :
    read (upper q p) i u x = if i = q+1 then 1 else read p i u x := by
  rw [upper,joinRead,readSpike _ _ hu hx]
  have e : read p i u x ≤ 1 := bound _
  split <;> omega

end
end F17.Six
