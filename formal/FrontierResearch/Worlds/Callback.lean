import FrontierResearch.Worlds.Early

namespace F17.Stages
open Pure.Model Tags

/-- All occurrences of the designated variable have the given polarity.
    Absence satisfies both choices. -/
def polarity : Bool → Nat → Ty → Prop
  | p, j, .var i => i = j → p = true
  | p, j, .arr a b => polarity (!p) j a ∧ polarity p j b
  | p, j, .all b => polarity p (j+1) b

def grow (j : Nat) (σ τ : Assignment) :=
  (∀ i x, (σ i).holds x → (τ i).holds x) ∧ ∀ i, i ≠ j → σ i = τ i

theorem grow.next {j σ τ} (h : grow j σ τ) (d) :
    grow (j+1) (extendAt 0 d σ) (extendAt 0 d τ) := by
  constructor
  · intro i x; cases i with
    | zero => exact id
    | succ i => exact h.1 i x
  · intro i ne; cases i with
    | zero => rfl
    | succ i => exact h.2 i (fun e => ne (congrArg Nat.succ e))

theorem vary (t : Ty) {j σ τ} (g : grow j σ τ) (f : D) :
    (polarity true j t → late t σ f → late t τ f) ∧
    (polarity false j t → late t τ f → late t σ f) := by
  induction t generalizing j σ τ f with
  | var i =>
    refine ⟨fun _ => g.1 i f,fun p => ?_⟩
    change (τ i).holds f → (σ i).holds f
    rw [g.2 i (fun e => Bool.false_ne_true (p e))]
    exact id
  | arr a b ha hb =>
    constructor
    · intro p h x hx k
      exact (hb g _).1 p.2 (h x hx ((ha g _).2 p.1 k))
    · intro p h x hx k
      exact (hb g _).2 p.2 (h x hx ((ha g _).1 p.1 k))
  | all b hb =>
    constructor
    · intro p h i w c; exact (hb (g.next c) _).1 p (h i w c)
    · intro p h i w c; exact (hb (g.next c) _).2 p (h i w c)

def free : Assignment
  | 0 => ⟨fun _ => True,trivial⟩
  | _+1 => tiny

theorem answerGrows : grow 0 initial free := by
  constructor
  · intro i x; cases i with
    | zero => exact fun _ => trivial
    | succ => exact id
  · intro i h; cases i with
    | zero => exact False.elim (h rfl)
    | succ => rfl

def box (k : Ty) := Ty.arr (.arr k (.var 0)) (.var 0)
def input (k) := point (test (P (box k)))

/-- At the early tag the witness produces bottom. At all later tags,
    the answer variable ranges over the entire model. -/
theorem inputEarly (k : Ty) : early (P (box k)) initial free (input k) := by
  constructor
  · intro i _ c x _ _ f _ _
    exact trivial
  · intro c d
    have miss0 : ¬ Fits bot [token 0] := fun e => e (token 0) (by simp)
    have h : ap (input k) bot = bot :=
      miss [token 0] (.arr [] (test ((box k).liftAt 0))) cb miss0
    rw [h]
    exact ⟨basic _ _ _ _,base _ _ _⟩

/-- For negative K, an early K always passes the full test at the
    restricted answer candidate. No polarity restriction on binders in K. -/
theorem argument {k} (neg : polarity false 0 k) {f : D}
    (h : late (.arr k (.var 0)) initial f) :
    early (.arr k (.var 0)) initial free f := by
  constructor
  · intro u _ _; exact trivial
  · intro u hu p
    exact ⟨trivial,h u hu ((vary k answerGrows u).2 neg p.1)⟩

theorem pass {k} (neg : polarity false 0 k) {f : D} (h : early (box k) initial free f) :
    late (box k) initial f := by
  intro g hg p
  exact (h.2 g hg (argument neg p)).2

theorem exclude {n k c d} (neg : polarity false 0 k)
    (h : Embeds n (P (box k)) (box k) c d) : False := by
  let ρ : Env := fun _ => input k
  have r : Valid ρ := fun _ => cp _
  have g : Valid emptyTags := fun _ => cb
  have hc := typing h.code (σ := initial) (τ := free) r (by intro i a e; simp at e)
  have p := pass neg (hc.2 (input k) (cp _) (inputEarly k))
  have hd : late (.arr (box k) (P (box k))) initial (val d emptyTags ρ) :=
    closedMap h.decode r (W := allTags) trivial
  have out := hd _ (closedAp (closedVal c g r) (input k)) p
  have eq := sound h.left g r
  change ap (val d emptyTags ρ) (ap (val c emptyTags ρ) (input k)) = input k at eq
  rw [eq] at out
  exact fails (P (box k)) out

theorem noCallback {n c d} (h : Embeds n (P Boundary.carrier) Boundary.carrier c d) :
    False := exclude (k := I) (by simp [I,polarity]) h

theorem limit : ¬ polarity false 0 (P (.var 0)) := by
  simp [polarity,P,Ty.liftAt]

end F17.Stages
