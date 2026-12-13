import FrontierResearch.ProperSubtree.Bounds

/-! Positive closed components may be nested or repeated. Only negative
binders of N and positive binders inside the components must be safe. -/
namespace F17.ProperSubtree
open Pure.Model Diagonal
open Tags (initial)
open Interaction (recursion)

def upward (L : List Ty) : Scope := fun p t => p = true ∧ t ∈ L

structure Components (L : List Ty) : Prop where
  closed : ∀ t ∈ L, t.ok 0
  pos : ∀ t ∈ L, positive true t
  safe : ∀ t ∈ L, check false t
  parts : ∀ t ∈ L, covers (upward L) true t

def interprets (L : List Ty) (V : Policy) :=
  ∀ t ∈ L, ∀ x, (greatest L t).holds x ↔ holds V t initial x

theorem Components.original {L} (k : Components L) : interprets L (baseline L) :=
  fun t v x => ⟨(equilibrium k.pos).1 t v x,(equilibrium k.pos).2 t v x⟩

theorem Components.guarded {L n w} (k : Components L) (u : n ∉ L) (e : w ≠ Fibre.hi) :
    interprets L (add (baseline L) n w) := by
  intro t v x
  rw [k.original t v x]
  exact ⟨(restrict (fun _ _ (a : add (baseline L) n w _ _) => a.1) t initial x).1 (k.pos t v),
    (move (free u) e t initial x).2 (k.safe t v)⟩

theorem Components.repair {L V} (k : Components L) (d : interprets L V) :
    accepts (baseline L) V ∧ Bridge (upward L) (baseline L) V := by
  have b : Bridge (upward L) (baseline L) V :=
    ⟨fun {t q} s y x z => y s.2 x ((d t s.2 x).mpr z),fun s => by cases s.1⟩
  refine ⟨?_,b⟩
  intro τ σ l h a
  by_cases v : ∃ i, a = Ty.var i
  · obtain ⟨i,rfl⟩ := v
    simpa [interp,fill,holds] using h i
  intro m x z
  exact patternPasses b l h v rfl (k.parts _ m) ((d _ m x).mp z) (k.closed _ m)

theorem Components.ready {L n} (k : Components L) (u : n ∉ L)
    (r : covers (upward L) true n) : Ready (upward L) (baseline L) n :=
  ⟨r,free u,⟨greatest L (other n),fun _ _ x => x⟩,(k.repair k.original).1,
    fun _ e => k.repair (k.guarded u e)⟩

/-- No program shape or type application restriction. L lists the possible
closed strict subtrees. Their own strict closed subtrees must be listed too. -/
theorem positiveNoRule {L n c r a f} (k : Components L) (u : n ∉ L)
    (o : Ty.ok 0 n) (g : check true n) (z : covers (upward L) true n)
    (p : Has 0 [] c (.arr a n)) (v : Has 0 [] r (recursion n f)) : ¬ Algebra.Law n c r := by
  obtain ⟨t,y,m⟩ := spare (n :: L)
  rw [List.mem_cons,not_or] at m
  exact (k.ready u z).noRule o g y m.1 (free m.2) p v

end F17.ProperSubtree
