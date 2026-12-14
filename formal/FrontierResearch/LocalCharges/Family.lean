import FrontierResearch.LocalCharges.Witness

/-! Abstract the stream proof of C131 over a family F.
Two disjoint trials only have to intersect in an admitted set. -/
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


structure Family (m : Policy) (t : Ty) (U : Test) (F : Rows → SetD) : Prop where
  passes : ∀ Y, U.holds (F Y) ↔ ∃ i, (J m t).holds (Y i)
  separate : ∀ A B i x, A i = trial 0 → B i = trial 1 → sub x (F A) → sub x (F B) → U.holds x

def allow (U : Test) (F : Rows → SetD) (Y) := enlarge U (F Y)

def record (M m : Policy) (t : Ty) (U : Test) (F : Rows → SetD)
    (b : Ty) (k : Nat) (σ : Assign) (x : SetD) (ρ : Nat → Nat) :=
  (interp M b (add k U σ)).holds x ∧
  ∀ Y, allBad (J m t) Y → ∃ Z, (∀ i, Z (ρ i) = Y i) ∧
    ¬ (interp M b (add k (allow U F Z) σ)).holds x

theorem noLast (a : Family m t U F) (c : ProperArguments.free D ρ)
    (n : ¬ U.holds x)
    (h : ∀ Y, allBad (J m t) Y → (allow U F (D Y)).holds x) : False := by
  have p (i : Nat) : sub x (F (D (fun _ => trial i))) :=
    Or.resolve_left (h _ (trials m t i)) n
  exact n (a.separate _ _ (ρ 0) _ (c (fun _ => trial 0) _) (c (fun _ => trial 1) _) (p 0) (p 1))

theorem descendAt (a : Family m t U F) (c : ProperArguments.free D ρ)
    (n : ¬ (interp M b (add k U σ)).holds x)
    (h : ∀ Y, allBad (J m t) Y →
      (interp M b (add k (allow U F (D Y)) σ)).holds x) :
    ∃ u j τ y φ, AtArgument M U u j τ y b k σ x ∧
      record M m t U F u j τ y φ := by
  induction b generalizing D ρ k σ x with
  | var i =>
    rw [interp] at n
    simp only [interp] at h
    by_cases v : i = k
    · subst i
      rw [addSame] at n
      simp only [addSame] at h
      exact False.elim (noLast a c n h)
    have l := h _ (trials m t 0)
    unfold allow at l
    rw [(larger k _ _ σ).1 i v] at l
    exact False.elim (n l)
  | all b ih =>
    rw [interp] at n
    obtain ⟨A,p⟩ := Classical.not_forall.mp n
    obtain ⟨X,q⟩ := Classical.not_forall.mp p
    obtain ⟨w,v⟩ := Classical.not_imp.mp q
    simp only [← next] at v
    obtain ⟨u,j,τ,y,φ,l,s⟩ := ih c v (fun Y r => by rw [next];exact h Y r _ _ w)
    exact ⟨u,j,τ,y,φ,.poly w l,s⟩
  | arr u b _ ih =>
    rw [interp] at n
    obtain ⟨y,p⟩ := Classical.not_forall.mp n
    obtain ⟨q,v⟩ := Classical.not_imp.mp p
    let z := trim x y
    have o := (interp _ _ _).smaller (x:=z) (fun _ e => e.1) q
    have l : ¬ (interp M b (add k U σ)).holds (call x z) :=
      by unfold z;rwa [trimmed]
    by_cases r : ∀ Y, allBad (J m t) Y → ∃ Z, allBad (J m t) Z ∧
        ¬ (interp M u (add k (allow U F (D (weave Y Z))) σ)).holds z
    · refine ⟨u,k,σ,z,fun i => ρ (2*i),.now (fun _ k => k.2) l,o,?_⟩
      intro Y good
      obtain ⟨Z,_,p⟩ := r Y good
      exact ⟨_,fun i => (c _ _).trans (evenRow Y Z i),p⟩
    obtain ⟨Y,w⟩ := Classical.not_forall.mp r
    obtain ⟨v',p'⟩ := Classical.not_imp.mp w
    have c' : ProperArguments.free (fun Z => D (weave Y Z)) (fun i => ρ (2*i+1)) :=
      fun Z i => (c _ _).trans (oddRow Y Z i)
    obtain ⟨d,j,τ,w,φ,l',s⟩ := ih c' l (fun Z b =>
      h _ (mixed v' b) _ (Classical.byContradiction (fun bad => p' ⟨Z,b,bad⟩)))
    exact ⟨d,j,τ,w,φ,.later (fun _ e => e.2) o l',s⟩
end F17.LocalCharges
