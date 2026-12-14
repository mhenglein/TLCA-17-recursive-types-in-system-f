import FrontierResearch.RuleTests.Image

/-! The generators outside the image include an entire copy of the
closed graphs. They can all be invisible on every legal first input. -/
namespace F17.RuleTests.Seeds
open Pure.Model Diagonal Image
open Tags (ap absD closedAbs closedAp finAp constFin eval bot cb cp)
open Tags.Boundary (finId)
open Fibre (hi)

def guardValue (x y : D) : D := fun a => y .ground ∧ x a
def hide : Nat → D → D
  | 0, x => x
  | d+1, x => absD (guardValue (hide d x))
def see : Nat → D → D
  | 0, x => x
  | d+1, x => see d (ap x hi)

theorem guardFin (x) : Tags.Fin (guardValue x) := by
  intro y a h
  exact ⟨[.ground],by simpa [Fits] using h.1,fun _ u => ⟨u _ (by simp),h.2⟩⟩

theorem hideFin (d) : Tags.Fin (hide d) := by
  induction d with
  | zero => exact finId
  | succ d ih =>
    intro x a h
    obtain ⟨us,g,k⟩ := ih x (cod a) h.2
    exact ⟨us,g,fun y v => ⟨h.1,k y v⟩⟩

theorem seeFin (d) {f} (h : Tags.Fin f) : Tags.Fin (fun x => see d (f x)) := by
  induction d generalizing f with
  | zero => exact h
  | succ d ih => exact ih (finAp h (constFin _))

theorem hideClosed (d) {x} (h : Closed x) : Closed (hide d x) := by
  induction d with
  | zero => exact h
  | succ d ih =>
    exact closedAbs (guardFin _) fun _ _ _ _ e t => ⟨t.1,ih e t.2⟩

theorem seeClosed (d) {x} (h : Closed x) : Closed (see d x) := by
  induction d generalizing x with
  | zero => exact h
  | succ d ih => exact ih (closedAp h _)

theorem cancel (d x) : see d (hide d x) = x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have e : guardValue (hide d x) hi = hide d x :=
      funext fun _ => propext ⟨fun u => u.2,fun u => ⟨Ent.refl,u⟩⟩
    rw [hide,see,eval (guardFin _) (show Closed hi from cp _),e,ih]

theorem invisible (d x) {y} (h : Closed y) (u : y ≠ hi) :
    ap (hide (d+1) x) y = bot := by
  rw [hide,eval (guardFin _) h]
  apply funext
  intro a
  exact propext ⟨fun z => u (funext fun b => propext
    ⟨fun _ => Square.greatest b,fun v => h v z.1⟩),fun v => False.elim v⟩

theorem legal {W : Policy} {i n : Ty} (o : i.ok 0) (m : W i Tags.tiny)
    (s : n.ok 0) (d x) : carrier W n (hide (d+1) x) := by
  cases n with
  | var j => exact False.elim (Nat.not_lt_zero _ s)
  | arr a b =>
    intro y h p
    rw [invisible _ _ h (by rintro rfl; exact rejects o m _ p)]
    exact basic _ _ _
  | all b =>
    intro t _ _ _
    have k : code t ≠ hi := by
      intro e
      have y : code t (key (.arr t t)) := by rw [e]; exact Square.greatest _
      have l := (hit _ _).mp y
      have v := congrArg sizeOf l
      simp at v
    rw [invisible _ _ (show Closed (code t) from cp _) k]
    exact basic _ _ _

def depth : Tok → Nat
  | .ground => 0
  | .arr _ a => depth a + 1

theorem missing (a : Tok) (x) : ¬ hide (depth a + 1) x a := by
  induction a using depth.induct with
  | case1 =>
    intro h
    obtain ⟨_,k,_⟩ := h.1
    simp [dom] at k
  | case2 _ a ih => exact fun h => ih h.2

theorem avoid {n c} (h : ¬ imageOf n c bot) :
    ∃ d, ∀ x, ¬ imageOf n c (hide (d+1) x) := by
  have v : ∃ a, put n c bot a := by
    apply Classical.byContradiction
    intro no
    exact h ⟨bot,cb,funext fun a => propext
      ⟨fun f => False.elim f,fun u => no ⟨a,u⟩⟩⟩
  obtain ⟨a,k⟩ := v
  refine ⟨depth a,?_⟩
  rintro x ⟨p,_,e⟩
  apply missing a x
  rw [e]
  exact (Tags.finAp (constFin (raw n c)) finId).mono
    (x := bot) (y := p) (fun _ f => False.elim f) k

/-- The graph maps are chosen before the policy. Their section is
semantic. The decoder uses the greatest graph as its input. -/
theorem universal {n f c r} (o : Ty.ok 0 n) (u : Ty.ok 1 f) (law : Algebra.Law n c r)
    (hr : Has 0 [] r (Interaction.recursion n f)) :
    ∃ e d : D, Closed e ∧ Closed d ∧ ∀ x, Closed x →
      ap d (ap e x) = x ∧ ¬ imageOf n c (ap e x) ∧
      (∀ (W : Policy) i t, Ty.ok 0 i → W i Tags.tiny → Ty.ok 0 t → carrier W t (ap e x)) ∧
      (∀ y, Closed y → y ≠ hi → ap (ap e x) y = bot) := by
  have h : TestAt full n f c r :=
    TestAt.atMenu o u law hr (fun _ _ _ => trivial) (fun _ => trivial)
  obtain ⟨l,g⟩ := avoid (bottom h).2
  have a : Tags.Fin (see (l+1)) := seeFin _ finId
  refine ⟨absD (hide (l+1)),absD (see (l+1)),
    closedAbs (hideFin _) (fun _ => hideClosed _),
    closedAbs a (fun _ => seeClosed _),?_⟩
  intro x v
  rw [eval (hideFin _) v,eval a (hideClosed _ v)]
  exact ⟨cancel _ _,g _,fun _ _ _ z q t => legal z q t _ _,fun _ => invisible _ _⟩

end F17.RuleTests.Seeds
