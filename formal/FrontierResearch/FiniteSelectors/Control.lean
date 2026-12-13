import FrontierResearch.FiniteSelectors.Programs
import FrontierResearch.FiniteSelectors.Sets
import FrontierResearch.FiniteSelectors.Boundary

/-! Four different arities, each at both signs in an actual
instantiation. Include the zero-argument selector and a ternary one. -/
namespace F17.FiniteSelectors.Control
open Pure.Model Diagonal ProperSubtree Carrier
open Tags (ap)

def sample := [0,1,2,3]
def hole := Ty.all (body (.arr (.var 1) (.arr (.var 2) (.arr (.var 3) (.arr (.var 4) (.var 0))))))
def τ : Assign := sel
def σ : Tags.Assignment := Q sample

theorem legalTags : legal τ := fun i => (shape i).1

theorem site :
    Has 4 [.all Pattern.B] (.inst (.var 0) hole) (Ty.put 0 hole Pattern.B) ∧
    critical (M sample) true hole Pattern.B ∧ fill τ hole 0 = M sample ∧
    (∀ i j, τ i = τ j → i = j) :=
  ⟨.inst (.var rfl) (by simp [hole,body,handler,payload,P,Ty.ok,Ty.liftAt]),
    ⟨⟨by simp [hole],τ,legalTags,rfl⟩,fun _ => by decide,
      by simp [safe,Pattern.B,Instances.sign]⟩,rfl,fun _ _ => injective⟩

def SiteAt (W : Policy) :=
  agrees W τ σ ∧ W (M sample) (interp W hole σ) ∧
    ∀ ρ, agrees W τ ρ → ∀ v, holds W (.all Pattern.B) ρ v →
      holds W (Ty.put 0 hole Pattern.B) ρ (ap v (tag hole (coded τ)))

theorem siteAt {W} (p : accepts W W) (u : agrees W τ σ) : SiteAt W :=
  ⟨u,p legalTags u hole,fun _ h _ v => SelectorUnions.instantiate p legalTags h v hole⟩

theorem checkedSite {c a} (p : Has 0 [] c (.arr a (M sample))) :
    SiteAt (policy sample) ∧ SiteAt (add (policy sample) (M sample) (start (M sample) c)) := by
  have s := policies (Carrier.valid sample) (freeM sample) (safeM sample) (covered sample) p
  have m : agrees (policy sample) τ σ := fun j => own sample j
  exact ⟨siteAt s.1 m,siteAt s.2.2 (fun j =>
    ⟨m j,fun e => False.elim (Carrier.distinct sample j e.symm)⟩)⟩

theorem activated :
    SiteAt (policy sample) ∧ SiteAt (add (policy sample) (M sample)
      (start (M sample) (Programs.codeM sample))) :=
  checkedSite (Programs.codeHas sample)

/-- This includes the earlier tests on the option body, where the
carrier itself must be checked independently of its two programs. -/
theorem outside :
    (∀ l, ¬ covers (upward l) true (M sample)) ∧
    (∀ t, ¬ covers (Exact.scope t) true (M sample)) ∧
    ¬ covers MixedSelectors.scope true (M sample) ∧ ¬ bare (M sample) ∧
    ¬ Returning.eligible (M sample) ∧ ¬ MIterator.Shape true (body (line sample 0)) ∧
    ¬ Fibre.Body (body (line sample 0)) := by
  obtain ⟨a,b,c,d⟩ := Carrier.outside (J := sample) (by decide) (by decide)
  have h : ¬ MIterator.Shape true (body (line sample 0)) := by
    intro p
    have k := Example.required p
    simp [sample,body,handler,payload,P,Ty.liftAt,line,sel,spine,
      Example.nonreturn,Returning.endsAt] at k
  refine ⟨a,b,c,d,?_,h,fun t => h (MIterator.simple t _)⟩
  simp [sample,M,body,handler,payload,P,Ty.liftAt,line,Returning.eligible,Returning.vary,
    Returning.endsAt]

theorem repeatTest :
    policy [3,0,3] = policy [0,3] ∧ (∀ n, cut [3,0,3] n = cut [0,3] n) ∧
      M [3,0,3] ≠ M [0,3] := by
  have h : ∀ j : Nat, j ∈ [3,0,3] ↔ j ∈ [0,3] := by intro j; simp; grind
  exact ⟨samePolicy h,sameCut h,by decide⟩

theorem zeroTest :
    (Q [0,3] 0).holds Boundary.pulse ∧ ¬ (Q [0] 0).holds Boundary.pulse ∧
    (Q [3] 0).holds Boundary.pulse ∧ ¬ (Q [] 0).holds Boundary.pulse :=
  ⟨(Boundary.cross _).1.mpr (by decide),fun p => (by decide : 3 ∉ ([0] : List Nat))
    ((Boundary.cross _).1.mp p),(Boundary.cross _).1.mpr (by decide),
    fun p => (by decide : 3 ∉ ([] : List Nat)) ((Boundary.cross _).1.mp p)⟩

/-- Reusing only the old O predicate at zero, even with the new
ternary predicate, prevents admission of the literal O. -/
def stale : Policy := fun t q =>
  (t = sel 0 → ∀ x, q.holds x ↔ Both.Q.holds x) ∧
  (t = sel 3 → ∀ x, q.holds x ↔ (Q [0,3] 3).holds x)

theorem staleFailure : ¬ accepts stale stale := by
  let v : Assign := fun _ => sel 3
  let a : Tags.Assignment := fun _ => Q [0,3] 3
  have o : legal v := fun _ => (shape 3).1
  have u : agrees stale v a :=
    fun _ => ⟨fun e => False.elim ((by decide : sel 3 ≠ sel 0) e),fun _ _ => Iff.rfl⟩
  have p : holds stale (sel 0) Tags.initial Boundary.pulse :=
    (Boundary.pulseTest _).mpr (fun _ k => (k.2 rfl _).mpr (Boundary.unionFailure _).1)
  intro h
  have m := (h o u (sel 0)).1 rfl Boundary.pulse
  rw [← fixed (shape 0).1 stale a Tags.initial] at p
  exact (Boundary.cross [0,3]).2 (m.mp p)

end F17.FiniteSelectors.Control
