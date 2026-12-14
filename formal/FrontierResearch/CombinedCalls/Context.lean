import FrontierResearch.CombinedCalls.Expression

namespace F17.Layered.CombinedCalls
open Pure.Model
open Tags (Can Assignment codes ap bot cb cp initial)
open Diagonal (Assign legal code coded base valid)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open F17.Layered.Rows

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- All lower arguments are typed. Only the upper child may fail its
type. Before it is supplied the missing index is past the last slot. -/
structure Context (out : D) (n : Nat) (Γ : List Ty) (τ : Assign) (ζ : Env)
    (σ π : Assignment) (δ : Table) (ρ s : Env) : Prop where
  legal : Diagonal.legal τ
  choices : Rows.choices (Rows.policy id out) τ ζ σ π δ
  named : Named π
  stable : Eventually π δ
  valid : Valid ρ
  lower : Both π δ Γ ζ s
  upper : ∀ i t, Γ[i]? = some t → i ≠ n → Rows.holds (Rows.policy id out) t σ π δ (ρ i)

namespace Context
open Stream.Raw (empty)
theorem startAt (out) :
    Context out 0 [] (base N) empty initial seed init empty empty :=
  ⟨Diagonal.legalBase _,fun _ => ⟨0,.var 0,rfl,rfl,Rows.other _ _ _⟩,.nil,⟨0,fun _ _ => rfl⟩,
    ce,⟨start,fun _ => start⟩,by intro i t e; simp at e⟩

variable {out n Γ τ ζ σ π δ ρ s} (c : Context out n Γ τ ζ σ π δ ρ s)
include c

theorem tm (t) {x y} (cx : Closed x) (p : low t π x) (q : test t δ x)
    (cy : Closed y) (h : Rows.holds (Rows.policy id out) t σ π δ y) :
    Context out (n+1) (t :: Γ) τ ζ σ π δ (push y ρ) (push x s) := by
  refine ⟨c.legal,c.choices,c.named,c.stable,c.valid.pushD cy,c.lower.tm t cx p q,?_⟩
  rintro (_|i) u e ne
  · simp at e; subst u; exact h
  exact c.upper _ _ e (by omega)

theorem skip (h : n = Γ.length) {y} (cy : Closed y) :
    Context out 0 (N :: Γ) τ ζ σ π δ (push y ρ) (push bot s) := by
  refine ⟨c.legal,c.choices,c.named,c.stable,c.valid.pushD cy,
    c.lower.tm N cb (Tags.basic _ _ _ _) (fun _ => Tags.basic _ _ _ _),?_⟩
  rintro (_|i) u e ne
  · contradiction
  have b : i < Γ.length := (List.getElem?_eq_some_iff.mp (show Γ[i]? = some u from e)).choose
  exact c.upper _ _ e (by omega)

theorem ty {t i d e q} (o : t.ok 0) (p : Rows.policy id out t i d e q) :
    Context out n (Γ.map (Ty.liftAt 0)) (Diagonal.extend t τ) (push (codes.get i) ζ)
      (add q σ) (add (name d) π) (more e δ) ρ s := by
  refine ⟨?_,?_,c.named.cons _,Rows.extend c.stable p.1,c.valid,c.lower.ty i d e,?_⟩
  · rintro (_|j)
    · exact o
    exact c.legal j
  · rintro (_|j)
    · exact ⟨i,d,rfl,rfl,p⟩
    exact c.choices j
  intro j a eq diff
  rw [List.getElem?_map] at eq
  obtain ⟨b,x,rfl⟩ := Option.map_eq_some_iff.mp eq
  rw [Rows.weaken]
  exact c.upper j b x diff
end Context
end F17.Layered.CombinedCalls
