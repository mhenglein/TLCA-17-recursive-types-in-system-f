import FrontierResearch.MenuDiagonal.Raw

/-! A least semantic carrier for every positive open body. -/
namespace F17.MenuDiagonal.Raw
open Pure.Model Diagonal
open Tags (Can Assignment extendAt initial ap bot cb cp closedAp)
open Joins (identity ci)
open Instances (sign)

def algebra (W : Policy) (F : Ty) (σ : Assignment) (q : Can) :=
  ∀ p, Closed p → holds W F (extendAt 0 q σ) p → q.holds (ap C p)
def least (W : Policy) (F : Ty) (σ : Assignment) : Can where
  holds x := ∀ q, algebra W F σ q → q.holds x
  base q _ := q.base
def env (W F σ) := extendAt 0 (least W F σ) σ

variable {W : Policy} {F i : Ty} {σ : Assignment} (s : sign true 0 F)
include s

theorem build : algebra W F σ (least W F σ) := by
  intro p u t q a
  apply a p u
  exact (vary (W := W) (c := least W F σ) (d := q) (fun _ h => h _ a) _ _ _ _).1 s t

theorem decode (W σ) : holds W (.arr (.var 0) F) (env W F σ) decoder := by
  let r : Can := ⟨fun x => (least W F σ).holds x ∧ holds W F (env W F σ) (ap decoder x),
    (least _ _ _).base,by rw [decoder,called _ cb,Tags.apBot]; exact basic _ _ _⟩
  intro x _ u
  change (least W F σ).holds x at u
  suffices a : algebra W F σ r from (u _ a).2
  intro p v h
  have k := (vary (W := W) (c := r) (d := least W F σ) (fun _ t => t.1) _ _ _ _).1 s h
  refine ⟨build s _ v k,?_⟩
  rw [read v]
  exact k

def recursor (F : Ty) := Interaction.recursion (.var 0) ((F.liftAt 1).liftAt 1)

theorem recurse (σ) (o : i.ok 0) (k : ∀ q, W i q) :
    holds W (recursor F) (env W F σ) (R i) := by
  intro y _ a _ g v t x _ u
  rw [result i (show Closed (code y) from cp _) v]
  change (least W F σ).holds x at u
  let r : Can := ⟨fun x => (least W F σ).holds x ∧ a.holds (ap (fold i g) x),
    (least _ _ _).base,by rw [fold,called _ cb,Tags.apBot]; exact a.base⟩
  suffices h : algebra W F σ r from (u _ h).2
  intro p w j
  have m := (vary (W := W) (c := r) (d := least W F σ) (fun _ t => t.1) _ _ _ _).1 s j
  refine ⟨build s _ w m,?_⟩
  rw [compute i w v]
  apply t i o r (k _) identity ci _ (fold i g) (callGood _) _ p w
  · rw [← Tags.next,weaken,env,← Tags.next,weaken]
    exact j
  · intro z b f
    rw [Joins.identity,Tags.eval Tags.Boundary.finId b]
    exact (show r.holds z from f).1
  · intro z _ f
    exact (show r.holds z from f).2

theorem typed (σ) (o : i.ok 0) (k : ∀ q, W i q) :
    Closed C ∧ Closed decoder ∧ Closed (R i) ∧
    holds W (.arr F (.var 0)) (env W F σ) C ∧
    holds W (.arr (.var 0) F) (env W F σ) decoder ∧
    holds W (recursor F) (env W F σ) (R i) :=
  ⟨cc,callGood _,rc _,build s,decode s W σ,recurse s σ o k⟩

omit s in
theorem exampleBody :
    let F := FiniteSpecialisation.Relative.T (.var 0)
    F.ok 1 ∧ sign true 0 F ∧ recursor F = Interaction.recursion (.var 0) F := by
  dsimp
  have a : (FiniteSpecialisation.Relative.T (.var 0)).ok 1 := by
    simp [FiniteSpecialisation.Relative.T,FiniteSpecialisation.Relative.a,RAlg,P,Ty.liftAt,Ty.ok]
  exact ⟨a,by simp [FiniteSpecialisation.Relative.T,FiniteSpecialisation.Relative.a,RAlg,P,
    Ty.liftAt,sign],by simp only [recursor,Stream.liftClosed a]⟩

end F17.MenuDiagonal.Raw
