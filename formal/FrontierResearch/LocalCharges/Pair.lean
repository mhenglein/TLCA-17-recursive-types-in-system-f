import FrontierResearch.LocalCharges.Balance

/-! A common key and a different second key in each row.
Dropping the common key makes every set admissible. -/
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

variable {a : Ty} {u' v' q : Node} {l : List Bool}
open FiniteSpecialisation.Relative (T)
open MarkerChanges (dummy Station)

open SuccessorStep (Policy SetD SetL Test Assign base J arr call atType layerJ handler payload sub codeEq)
open MarkerChanges (env plus root answer leafDistinct miss)
open ChildChoices (copy low up outside)
variable {m : Policy} {U : Test} {i j : Nat} {X Y : SetD} {f : Node → Node}


abbrev key := leaf 0
def tag (v : Node) : Node := (v.1+1,v.2)
def project (X : SetD) : SetD := fun q => X (tag q)
def includeKey (X : SetD) : SetD := plus (ChildChoices.pushSet tag X) key
def guard (U : Test) : Test where
  holds X := X key → U.holds (project X)
  empty h := False.elim h
  smaller s h v := U.smaller (fun _ => s _) (h (s _ v))

theorem apart (v) : tag v ≠ key := by
  intro h
  have : v.1+1 = 0 := congrArg Prod.fst h
  omega

theorem inj {a b} (h : tag a = tag b) : a = b :=
  Prod.ext (Nat.succ.inj (congrArg Prod.fst h)) (show (tag a).2 = (tag b).2 from congrArg Prod.snd h)

theorem exactPair (X) : project (includeKey X) = X := by
  funext x;apply propext
  constructor
  · rintro (⟨w,e,k⟩|k)
    · exact inj k ▸ e
    exact False.elim (apart _ k)
  exact fun h => .inl ⟨_,h,rfl⟩

def pair (v : Node) := single key + single (tag v)
noncomputable def point (t : Ty) (v : Node) := forest.tm.code (pair v) (copy t v)
noncomputable def tail (t : Ty) (v : Node) :=
  ask forest (point t v) (skip forest (skip forest (answer v)))
noncomputable def gate (t : Ty) (v : Node) (l : Bag Nat) := require forest l (tail t v)
noncomputable def input (t : Ty) (v : Node) (l : Bag Nat) := root (gate t v l) (answer v)
noncomputable abbrev chosen (t v) (i : Nat) := input t v (single i)

theorem demands : fits X (pair v) ↔ X key ∧ project X v := by
  rw [pair,MarkerChanges.consFits,fitsOne];rfl

noncomputable def first (t : Ty) : SetD := fun z => ∃ v, z = point t v

theorem allowed (m t) :
    (arr (guard (J m t)) (J (env m (guard (J m t))) t)).holds (first t) := by
  intro S g
  by_cases h : S key
  · apply (J _ _).smaller _ ((MarkerChanges.independent m (guard (J m t)) t base _).mpr (g h))
    rintro z ⟨l,⟨i,e⟩,k⟩
    obtain ⟨rfl,r⟩ := codeEq forest.tm e
    exact ⟨i,(demands.mp k).2,r⟩
  apply (J _ _).smaller _ (J _ _).empty
  rintro z ⟨l,⟨i,e⟩,k⟩
  obtain ⟨rfl,_⟩ := codeEq forest.tm e
  exact False.elim (h (demands.mp k).1)

end F17.LocalCharges
