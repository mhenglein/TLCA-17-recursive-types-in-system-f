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
  W i ∧ (i = 0 ∨ c = top ∨ (i = 3 ∧ (c = eq5 ∨ e ∧ c = bal)))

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
  | var : Simple (.var 0)
  | arr {a b} : Simple a → Simple b → Simple (.arr a b)

theorem goodAct {x} (h : good x) (y) : good (act x y) :=
  fun j => closedAp (h j) _

theorem Simple.fixed {t} (s : Simple t) (M L : Policy) (ρ τ c x) :
    holds M t (extendAt 0 c ρ) x ↔ holds L t (extendAt 0 c τ) x := by
  induction s generalizing x with
  | var => rfl
  | arr _ _ ha hb => simp only [holds,ha,hb]

theorem Simple.total {t} (s : Simple t) (M ρ x) : holds M t (extendAt 0 top ρ) x := by
  induction s generalizing x with
  | var => exact trivial
  | arr _ _ _ ih => intro y _ _; exact ih _

theorem Simple.equality {t} (s : Simple t) (M ρ) {x} (hx : good x) :
    holds M t (extendAt 0 eq5 ρ) x ↔ same x := by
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
def group (s : Ty) : Bundle := holds (tests three True) (.all s) (fun _ => top)

theorem Simple.mix {t} (s : Simple t) : mixed (group t) := by
  intro x hx h j l hj hl i c q
  by_cases a : i = 0 ∨ i = 3
  · have ok : tests three True i eq5 :=
      ⟨q.1,a.imp_right (fun e => Or.inr ⟨e,Or.inl rfl⟩)⟩
    have eq := (s.equality _ _ (goodAct hx _)).mp (h i eq5 ok)
    have r : act (replace x j l) (diag (codes.get i)) = act x (diag (codes.get i)) := by
      funext position
      by_cases u : position = j
      · subst position
        simpa only [replace,if_true,act,diag] using eq l j hl hj
      · simp [replace,act,u]
    rw [r]; exact h i c q
  · rcases q.2 with z | rfl | ⟨z,_⟩
    · exact False.elim (a (Or.inl z))
    · exact s.total _ _ _
    · exact False.elim (a (Or.inr z))

/-- Neither ordinary private tag constrains a returning simple binder. -/
theorem Simple.reduced {t} (s : Simple t) {W : World} (sub : ∀ i, W i → three i)
    (z : W 0) (r : W 3) (ρ x) : holds (tests W True) (.all t) ρ x ↔ group t x := by
  constructor
  · intro h i c q
    by_cases m : W i
    · exact (s.fixed _ _ _ _ _ _).mp (h i c ⟨m,q.2⟩)
    · rcases q.2 with e|rfl|⟨e,_⟩
      · subst i; contradiction
      · exact s.total _ _ _
      · subst i; contradiction
  · intro h i c q
    exact (s.fixed _ _ _ _ _ _).mp (h i c ⟨sub _ q.1,q.2⟩)

theorem Simple.relax {t} (s : Simple t) {ρ x} (h : group t x) :
    holds (tests three False) (.all t) ρ x := by
  intro i c q
  apply (s.fixed _ _ _ _ _ _).mp (h i c ?_)
  exact ⟨q.1,q.2.imp_right (fun e => e.imp_right
    (fun u => ⟨u.1,u.2.imp_right (fun v => ⟨trivial,v.2⟩)⟩))⟩

end
end F17.Six
