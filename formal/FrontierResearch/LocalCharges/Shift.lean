import FrontierResearch.LocalCharges.Same

/-! Propagate a one-sided price shift. A domain step swaps
the implication, while a result step keeps it. -/
namespace F17.LocalCharges
open TraceRelabeling (forest Node leaf ask skip require)
open ExactResources (Bag single listRep bag fits fitsOne fitsEmpty table trace Value Env empty
  weight weightSum weightZero weightOne supply oneSupply addSupply zeroSupply noneV consB)
open SwappedModels (front)
open MarkerChanges (Place Input Bridge Change Visible Hidden count)
open MarkedObservations (member fitsMembers)
open scoped ChargedTests
variable {s t b : Ty} {e d : Tm} {p : Bool} {u v x y z : Node} {r : List Bool}
  {w : Bag Nat} {k : Bag Node}

open ChargedTests (Menu interp rigid test priced fixed freeRates market moves zeros)
open MarkerChanges (free)
variable {h : Node → Int} {σ : Env Node Int} {c : Int}

abbrev Pay := Int → Prop
variable {P Q R S : Pay}


def shifted (p : Bool) (c : Int) (P Q : Pay) :=
  if p then ∀ i, Q i → P (i+c) else ∀ i, P i → Q (i+c)

theorem every {A : Type} {f g : A → Pay} (a : ∀ x, shifted p c (f x) (g x)) :
    shifted p c (fun i => ∀ x, f x i) (fun i => ∀ x, g x i) := by
  cases p <;> exact fun _ h x => a x _ (h x)

def implies (P Q : Pay) : Pay := fun i => ∀ j, P j → Q (i+j)

theorem onResult (m : ∀ i, P i ↔ Q i) (g : shifted p c R S) :
    shifted p c (implies P R) (implies Q S) := by
  cases p
  · intro i b j h; rw [Int.add_right_comm]
    exact g _ (b j ((m j).mpr h))
  intro i b j h; rw [Int.add_right_comm]
  exact g _ (b j ((m j).mp h))

theorem onDomain (m : ∀ i, R i ↔ S i) (g : shifted (!p) c P Q) :
    shifted p c (implies P R) (implies Q S) := by
  cases p
  · intro i b j h;rw [Int.add_right_comm,Int.add_assoc]
    exact (m _).mp (b _ (g _ h))
  intro i b j h;rw [Int.add_right_comm,Int.add_assoc]
  exact (m _).mpr (b _ (g _ h))

theorem bagShift {a d : Value Node Int}
    (f : ∀ q, member q k → ∀ i, a q i ↔ d q i) (g : shifted p c (a u) (d v)) :
    shifted p c (supply a (single u+k)) (supply d (single v+k)) := by
  have i := bagSame f
  cases p
  · intro r b
    obtain ⟨l,j,h,q,rfl⟩ := (addSupply _ _ _ _).mp b
    exact (addSupply _ _ _ _).mpr
      ⟨l+c,j,(oneSupply _ _ _).mpr (g l ((oneSupply _ _ _).mp h)),(i j).mp q,Int.add_right_comm ..⟩
  intro r b
  obtain ⟨l,j,h,q,rfl⟩ := (addSupply _ _ _ _).mp b
  exact (addSupply _ _ _ _).mpr
    ⟨l+c,j,(oneSupply _ _ _).mpr (g l ((oneSupply _ _ _).mp h)),(i j).mpr q,Int.add_right_comm ..⟩

theorem rewriteShift {f g : Pay} (a : ∀ i, P i ↔ f i) (b : ∀ i, Q i ↔ g i)
    (r : shifted p c f g) : shifted p c P Q := by
  rwa [show P = f from funext (fun i => propext (a i)),show Q = g from funext (fun i => propext (b i))]

theorem liftPoly {l} (m : clear l)
    (g : ∀ σ, shifted p c (interp free t σ x) (interp (menu h) t σ y)) :
    shifted p c (interp free (.all t) σ (forest.ty.code l x))
      (interp (menu h) (.all t) σ (forest.ty.code l y)) := by
  by_cases d : l = 0
  · apply rewriteShift (atEmpty _ (by rwa [forest.ty.left])) (atEmpty _ (by rwa [forest.ty.left]))
    rw [forest.ty.right,forest.ty.right]
    exact every (fun _ => g _)
  apply rewriteShift (atFree (by rwa [forest.ty.left]))
    (atPlain _ (by rwa [forest.ty.left]) (by rwa [forest.ty.left]))
  rw [forest.ty.right,forest.ty.right]
  exact g _

end F17.LocalCharges
