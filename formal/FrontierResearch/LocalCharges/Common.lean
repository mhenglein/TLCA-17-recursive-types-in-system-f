import FrontierResearch.LocalCharges.Family

/-! Fix the proper argument, then one address and one
injection of positions for every sequence of bad rows. -/
namespace F17.LocalCharges
open TraceRelabeling (forest Node leaf ask skip require)
open ExactResources (Bag single listRep bag fits fitsOne fitsEmpty table trace Value Env empty
  weight weightSum weightZero weightOne supply oneSupply addSupply zeroSupply noneV consB)
open SwappedModels (front)
open MarkerChanges (Place Input Bridge Change Visible Hidden count)
open MarkedObservations (member fitsMembers)
open scoped ChargedTests

open SwappedModels (add next)
open TraceSubsets (Select thin)
open SuccessorStep (Policy SetD SetL Test Assign base J arr call atType sub trial noLeaf interp trim trimmed enlarge)
open ProperArguments (AtArgument larger Rows allBad trials evenRow oddRow mixed weave
  addSame spans chooseOne Guided guided guidedFacts addresses Address several pack projections)
open FiniteSpecialisation.Relative (T)

variable {m M : Policy} {s t b : Ty} {e d : Tm} {x y : SetD} {σ τ : Assign}
  {k : Nat} {ρ : Nat → Nat} {D : Rows → Rows} {f : Node → Node} {r : Address}
  {U : Test} {F : Rows → SetD}


theorem distinctAt (h : record M m t U F b k σ x ρ) : Function.Injective ρ := by
  intro i j v
  let Y := fun n => trial (if n = i then 0 else 1)
  obtain ⟨_,u,_⟩ := h.2 Y (fun n p => noLeaf _ _ p _ rfl)
  by_cases eq : j = i
  · exact eq.symm
  have l := u i
  rw [v,u j] at l
  simp [Y,eq] at l
  have w : trial 0 (leaf 1) := l ▸ (show trial 1 (leaf 1) from rfl)
  have : (1:Nat) = 0 := congrArg Prod.fst (show leaf 1 = leaf 0 from w)
  contradiction


def passesAt (M : Policy) (U : Test) (F : Rows → SetD) (b k σ x r) (Z : Rows) :=
  ∃ W, Guided M W k false b r (add k (allow U F Z) σ) (add k U σ) x

structure Common (M m : Policy) (t : Ty) (U : Test) (F : Rows → SetD)
    (b : Ty) (k : Nat) (σ : Assign) (x : SetD) (ρ : Nat → Nat) (r : Address) : Prop where
  place : r ∈ addresses b
  separate : Function.Injective ρ
  admits : (interp M b (add k U σ)).holds x
  criterion : ∀ Y : Rows, (∃ i, (J m t).holds (Y i)) ↔ ∀ Z : Rows, (∀ i, Z (ρ i) = Y i) →
    (interp M b (add k (allow U F Z) σ)).holds x
  along : spans (J m t) (passesAt M U F b k σ x r) ρ

theorem common (a : Family m t U F) (h : record M m t U F b k σ x ρ) :
    ∃ φ r, Common M m t U F b k σ x φ r := by
  have p : spans (J m t) (fun Z => ∃ r ∈ addresses b, passesAt M U F b k σ x r Z) ρ := by
    intro Y u
    obtain ⟨Z,q,l⟩ := h.2 Y u
    exact ⟨Z,q,guided (m:=M) (t:=b) (x:=x) (p:=false) (larger k U (F Z) σ) ⟨h.1,l⟩⟩
  obtain ⟨r,q,ψ,v⟩ := chooseOne (R:=passesAt M U F b k σ x) p
  have l : record M m t U F b k σ x (ρ ∘ ψ) := by
    refine ⟨h.1,?_⟩
    intro Y u
    obtain ⟨Z,z,W,w⟩ := v Y u
    exact ⟨Z,z,(guidedFacts w).2.2.2⟩
  refine ⟨_,_,q,distinctAt l,h.1,?_,v⟩
  intro Y
  constructor
  · rintro ⟨i,c⟩ Z g
    have j := (a.passes Z).mpr ⟨_,by rwa [g i]⟩
    rw [allow,ProperArguments.fixed j]
    exact h.1
  intro z
  apply Classical.byContradiction
  intro n
  obtain ⟨Z,g,o⟩ := l.2 Y (fun i w => n ⟨i,w⟩)
  exact o (z Z g)

theorem inner (a : Family m t U F) (n : ¬ (interp M b (front U σ)).holds x)
    (h : ∀ X, ChildChoices.outside U X → (interp M b (front X σ)).holds x) :
    ∃ s j τ y φ r, AtArgument M U s j τ y b 0 σ x ∧ Common M m t U F s j τ y φ r := by
  have k := descendAt (M:=M) (b:=b) (k:=0) (x:=x) (σ:=σ) (D:=id) (ρ:=id) a (fun _ _ => rfl) n
  have u : ∀ Y, allBad (J m t) Y → ChildChoices.outside U (allow U F Y) := by
    intro Y g
    exact ⟨F Y,fun w => by
      obtain ⟨i,o⟩ := (a.passes Y).mp w
      exact g _ o,.inr (fun _ q => q)⟩
  obtain ⟨_,_,_,_,_,p,q⟩ := k (fun Y g => h _ (u Y g))
  obtain ⟨_,_,v⟩ := common a q
  exact ⟨_,_,_,_,_,_,p,v⟩

end F17.LocalCharges
