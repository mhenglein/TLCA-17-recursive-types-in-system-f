import FrontierResearch.SelectedAnswers.Controls

/-! Candidates at stage n persist at all later stages. The common
    value v can enter a candidate arbitrarily late. -/
namespace F17.DelayedInput
open Pure.Model Tags

def v := point (token 0)
def gate := Tok.arr [token 0] .ground
def hval := point gate
def legal (i : Nat) := i = 0 ∨ i = 1

theorem topGate : Ent .ground gate :=
  Ent.arrow (a := .ground) (b := gate) (by simp [dom]) Ent.refl

theorem topValue : Ent .ground (token 0) :=
  Ent.arrow (a := .ground) (b := token 0) (by simp [dom]) Ent.refl

theorem clean : ¬ v gate := by
  intro e
  obtain ⟨t,m,f⟩ := (view e).1 .ground (by simp [token,dom])
  simp [gate,dom] at m
  subst t
  exact noGround 0 f

structure FamilyAt where
  mem : Nat → D → Prop
  up : ∀ {i j x}, i ≤ j → mem i x → mem j x
  base : ∀ i, mem i bot
  closed : ∀ {i x}, mem i x → Closed x
  avoid : ∀ {i x}, mem i x → ¬ x gate
  later : ∃ i, mem i v

def delay (k : Nat) : FamilyAt where
  mem i x := x = bot ∨ k ≤ i ∧ x = v
  up e m := m.imp_right (fun z => ⟨Nat.le_trans z.1 e,z.2⟩)
  base _ := .inl rfl
  closed := by
    rintro i x (rfl|⟨_,rfl⟩)
    · exact cb
    · exact cp _
  avoid := by
    rintro i x (rfl|⟨_,rfl⟩)
    · exact fun u => u
    · exact clean
  later := ⟨k,.inr ⟨Nat.le_refl _,rfl⟩⟩

theorem now {i x} (q : (delay (i+1)).mem i x) : x = bot :=
  q.resolve_right (fun e => Nat.not_succ_le_self i e.1)

theorem quiet {x} (cx : Closed x) (hx : ¬ x gate) : ap v x = bot := by
  apply miss [.ground] .ground cx
  exact fun q => hx (cx topGate (q .ground (by simp)))

theorem observed {x} (hx : x gate) : ap x v .ground :=
  ⟨[token 0],hx,fun u m => by rw [List.mem_singleton] at m; subst u; exact Ent.refl⟩

theorem codeSafe {i} (e : legal i) : ¬ codes.get i gate := by
  rcases e with rfl|rfl
  · exact fun u => u
  · exact clean

def arr (a b : FamilyAt) : FamilyAt where
  mem i f := Closed f ∧ ∀ j, i ≤ j → ∀ x, a.mem j x → b.mem j (ap f x)
  up e m := ⟨m.1,fun j g => m.2 j (Nat.le_trans e g)⟩
  base i := ⟨cb,fun j _ x _ => by rw [apBot]; exact b.base j⟩
  closed m := m.1
  avoid := by
    intro i f m fg
    obtain ⟨k,hk⟩ := a.later
    have p := m.2 (max i k) (Nat.le_max_left _ _) v (a.up (Nat.le_max_right _ _) hk)
    exact b.avoid p (closedAp m.1 v topGate (observed fg))
  later := by
    refine ⟨0,cp _,?_⟩
    intro j _ x hx
    rw [quiet (a.closed hx) (a.avoid hx)]
    exact b.base _

def all (b : FamilyAt → FamilyAt) : FamilyAt where
  mem i f := Closed f ∧ ∀ l, legal l → ∀ c, (b c).mem i (ap f (codes.get l))
  up e m := ⟨m.1,fun l hl c => (b c).up e (m.2 l hl c)⟩
  base i := ⟨cb,fun l _ c => by rw [apBot]; exact (b c).base _⟩
  closed m := m.1
  avoid := by
    intro i f m fg
    exact (b (delay 0)).avoid (m.2 1 (.inr rfl) (delay 0))
      (closedAp m.1 v topGate (observed fg))
  later := by
    refine ⟨0,cp _,?_⟩
    intro l hl c
    rw [quiet (codes.valid l) (codeSafe hl)]
    exact (b c).base _

end F17.DelayedInput
