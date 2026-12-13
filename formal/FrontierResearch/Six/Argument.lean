import FrontierResearch.Six.Relation

namespace F17.Six
open Pure.Model
open Tags (World codes bot cb ap apBot point cp absD closedAp)
open Square (bit bz bt bound monoArg joinD cj subsetD obs three)
noncomputable section

def same (x : Row) := ∀ j l : Slot, j ≠ .a → l ≠ .a → x j = x l
def sum (x : Row) := bit (x .a) + bit (x .b) + bit (x .c) =
  bit (x .d) + bit (x .e) + bit (x .f)

def top : Can := ⟨fun _ => True,trivial⟩
def eq5 : Can := ⟨same,fun _ _ _ _ => rfl⟩
def bal : Can := ⟨sum,rfl⟩

def tests (W : World) (e : Prop) : Policy := fun i c =>
  W i ∧ (i = 0 ∨ c = top ∨ c = eq5 ∨ (e ∧ i = 3 ∧ c = bal))

theorem defaultOK {W : World} (a : W 0) (e c) : tests W e 0 c := ⟨a,Or.inl rfl⟩
theorem allOK {W : World} {i} (a : W i) (e) : tests W e i top := ⟨a,Or.inr (Or.inl rfl)⟩
theorem at3 : three 3 := Nat.le_refl 3
theorem at0 : three 0 := Nat.zero_le _
theorem at1 : three 1 := by unfold three; decide
theorem at2 : three 2 := by unfold three; decide

def tailAt (u : Row) (i : Nat) := act u (diag (codes.get i))
def atTag (u : Row) (i : Nat) (x : Row) := act (tailAt u i) x

theorem poly (W e t ρ p) : holds (tests W e) (P t) ρ p ↔
    ∀ i, W i → ∀ u, good u → holds (tests W e) t ρ (atTag p i u) := by
  constructor
  · intro h i m x hx
    have a := h i top (allOK m e) x hx trivial
    rw [weaken] at a
    exact a
  · intro h i c b x hx _
    rw [weaken]; exact h i b.1 _ hx

inductive Simple : Ty → Prop where
  | var (i : Nat) : Simple (.var i)
  | arr {a b} : Simple a → Simple b → Simple (.arr a b)

inductive Prenex : Ty → Prop where
  | done {a} : Simple a → Prenex a
  | all {a} : Prenex a → Prenex (.all a)

theorem goodAct {x} (h : good x) (y) : good (act x y) :=
  fun j => closedAp (h j) _

theorem Simple.fixed {t} (s : Simple t) {k} (ok : t.ok k)
    (M L : Policy) (ρ τ : Assignment) (eq : ∀ i, i < k → ρ i = τ i) (x) :
    holds M t ρ x ↔ holds L t τ x := by
  induction s generalizing x with
  | var i => simp only [holds,eq i ok]
  | arr _ _ ha hb => simp only [holds,ha ok.1,hb ok.2]

def equality : Assignment := fun _ => eq5

theorem Simple.equalityTest {t} (s : Simple t) (M) {x} (hx : good x) :
    holds M t equality x ↔ same x := by
  induction s generalizing x with
  | var => rfl
  | arr _ _ ha hb =>
    constructor
    · intro k j l hj hl
      rw [← Tags.eta (hx j),← Tags.eta (hx l)]
      apply Tags.absEq
      intro u hu
      have m : good (diag u) := fun _ => hu
      exact (hb (goodAct hx _)).mp (k _ m ((ha m).mpr (fun _ _ _ _ => rfl))) j l hj hl
    · intro k u hu q
      apply (hb (goodAct hx _)).mpr
      intro j l hj hl
      simp only [act,k j l hj hl,(ha hu).mp q j l hj hl]

def replace (x : Row) (j l : Slot) : Row := fun i => if i = j then x l else x i
theorem replaceGood {x} (h : good x) (j l) : good (replace x j l) := by
  intro i; unfold replace; split <;> exact h _

abbrev Bundle := Row → Prop
def mixed (U : Bundle) := ∀ x, good x → U x → ∀ j l, j ≠ .a → l ≠ .a → U (replace x j l)
def group (t : Ty) : Bundle := holds (tests three True) t equality

/-- A smaller set of allowed pairs gives a weaker test on a prenex type.
The two assignments only need to agree where the matrix can see them. -/
theorem Prenex.restrict {t} (s : Prenex t) {k} (ok : t.ok k) {M L : Policy}
    (sub : ∀ i c, L i c → M i c) {ρ τ : Assignment} (eq : ∀ i, i < k → ρ i = τ i)
    {x} (h : holds M t ρ x) : holds L t τ x := by
  induction s generalizing k ρ τ x with
  | done a => exact (a.fixed ok M L _ _ eq _).mp h
  | all _ ih =>
    intro i c hi
    refine ih (k := k+1) ok ?_ (h i c (sub i c hi))
    intro j hj
    cases j with
    | zero => rfl
    | succ j => exact eq j (Nat.lt_of_succ_lt_succ hj)

theorem smaller {s} (a : Prenex s) (ok : s.ok 0) {W : World} {e}
    (sub : ∀ i, W i → three i) {ρ x} (h : group s x) : holds (tests W e) s ρ x :=
  a.restrict ok (fun i c z => ⟨sub i z.1,z.2.imp_right (fun u =>
    u.imp_right (fun v => v.imp_right (fun w => ⟨trivial,w.2⟩)))⟩) (by intro i hi; omega) h

/-- At each fixed tag tuple, equality on the protected positions is an
allowed choice throughout the prefix. It lets us copy while retaining
the original tests for every candidate tuple at the very same tags. -/
theorem Prenex.copy {t} (s : Prenex t) {x} (hx : good x) (a : group t x)
    {ρ} (h : holds (tests three True) t ρ x) {j l} (hj : j ≠ .a) (hl : l ≠ .a) :
    holds (tests three True) t ρ (replace x j l) := by
  induction s generalizing ρ x with
  | done d =>
    have eq := (d.equalityTest _ hx).mp a
    have u : replace x j l = x := by
      funext i
      by_cases e : i = j
      · subst i; simp only [replace,if_true]; exact eq l j hl hj
      · exact if_neg e
    rwa [u]
  | all _ ih =>
    intro i c q
    have m := a i eq5 ⟨q.1,Or.inr (Or.inr (Or.inl rfl))⟩
    have ins : extendAt 0 eq5 equality = equality := by funext i; cases i <;> rfl
    rw [ins] at m
    have r : act (replace x j l) (diag (codes.get i)) =
        replace (act x (diag (codes.get i))) j l := by
      funext z; simp only [act,replace,diag]; split <;> rfl
    rw [r]; exact ih (goodAct hx _) m (h i c q)

theorem Prenex.mix {t} (s : Prenex t) : mixed (group t) :=
  fun _ g p _ _ hj hl => s.copy g p p hj hl

end
end F17.Six
