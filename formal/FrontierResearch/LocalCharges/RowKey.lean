import FrontierResearch.LocalCharges.Common

/-! The key used in the local charge must occur together
with failing subsets of every selected row. -/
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

open ProperArguments (badProjection projectRow disjunction row)
open MarkerChanges (plus env Boundary Use Diff)
variable {z v : Node} {Y : Rows}


noncomputable def candidate (m : Policy) (t : Ty) := guard (J (several m) t)
noncomputable def locked (t e f Y) := includeKey (pack t e f Y)
noncomputable def active (m t) := policy (several m) t

theorem dropKey (h : sub x (includeKey y)) : sub (project x) y := by
  have c : sub (project x) (project (includeKey y)) := fun _ => h _
  rwa [exactPair] at c

theorem extract (h : ¬ (guard U).holds x) : x key ∧ ¬ U.holds (project x) :=
  Classical.not_imp.mp h

theorem rowsFamily (a : Embeds 0 (T t) t e d) (g : Select e d f) (m) :
    Family m t (candidate m t) (locked t e f) := by
  constructor
  · intro Y
    rw [← disjunction a g m,locked]
    change (includeKey (pack t e f Y) key → (J (several m) t).holds (project (includeKey (pack t e f Y)))) ↔ _
    rw [exactPair]
    exact ⟨fun h => h (.inr rfl),fun h _ => h⟩
  intro A B i x l r p q
  apply Classical.byContradiction
  intro c
  obtain ⟨u,w⟩ := badProjection a g (dropKey p) (extract c).2 i
  have b := projectRow a g (dropKey q) i
  rw [l] at u
  rw [r] at b
  apply w
  apply (J m t).smaller _ (J m t).empty
  intro v e
  have eq := (show v = leaf 0 from u v e).symm.trans (b v e)
  have : (0:Nat) = 1 := congrArg Prod.fst eq
  contradiction

def combined (m : Policy) (t : Ty) (e f b k σ x) (ρ : Nat → Nat) (r : Address) :=
  ∀ Y, allBad (J m t) Y → ∃ Z W, (∀ i, Z (ρ i) = Y i) ∧
    Guided (active m t) W k false b r (add k (allow (candidate m t) (locked t e f) Z) σ)
      (add k (candidate m t) σ) x ∧
    W key ∧ sub W (locked t e f Z) ∧ sub (project W) (pack t e f Z) ∧
    ¬ (J (several m) t).holds (project W) ∧ projections m t f (project W) ρ Y

theorem sameKey (a : Embeds 0 (T t) t e d) (g : Select e d f)
    (c : Common (active m t) m t (candidate m t) (locked t e f) b k σ x ρ r) :
    combined m t e f b k σ x ρ r := by
  intro Y u
  obtain ⟨Z,z,W,w⟩ := c.along Y u
  obtain ⟨v,n⟩ := (guidedFacts w).2.1
  rw [addSame] at v n
  have s := Or.resolve_left v n
  obtain ⟨k,l⟩ := extract n
  have g' := dropKey s
  refine ⟨Z,W,z,w,k,s,g',l,fun i => ?_⟩
  obtain ⟨h,q⟩ := badProjection a g g' l (ρ i)
  rw [z] at h
  exact ⟨h,q,fun j => j.2 _ h q⟩

def streams (m : Policy) (t : Ty) (e d : Tm) (b : Ty) (σ : Assign) (x : SetD) :=
  ∀ f, Select e d f → ∃ s j τ y φ r,
    AtArgument (active m t) (candidate m t) s j τ y b 0 σ x ∧
    Common (active m t) m t (candidate m t) (locked t e f) s j τ y φ r ∧
    combined m t e f s j τ y φ r

theorem required (a : Embeds 0 (T t) t e d) {L}
    (h : Boundary (several m) (candidate m t) b 0 z x σ L) :
    streams m t e d b σ (plus (atType x L) z) := by
  intro f g
  obtain ⟨_,_,_,_,_,_,p,q⟩ := inner (M:=active m t) (σ:=σ) (b:=b) (x:=plus (atType x L) z)
    (rowsFamily a g m) h.bad h.other
  exact ⟨_,_,_,_,_,_,p,q,sameKey a g q⟩

end F17.LocalCharges
