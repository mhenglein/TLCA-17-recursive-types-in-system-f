import FrontierResearch.Cofinal.Bounds

namespace F17.Cofinal
open Pure.Model
open Tags (ap bot cb cp codes closedAp absD eval constFin finAp closedVal closedAbs
  Can Assignment extendAt allTags point)
open Tags.Boundary (finId)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Layered (add name seed large low ΓD Good)
open Height (field node see sub)
open ReplyRange (const cc kc finConst)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

/-! The same interpretation as Tags.Typing, except that the predicate
choice at one positive tag must be small. -/
open Tags (val finVal change fixed tag)

def holds (j : Nat) : Ty → Assignment → D → Prop
  | .var i, σ, f => (σ i).holds f
  | .arr a b, σ, f => ∀ x, Closed x → holds j a σ x → holds j b σ (ap f x)
  | .all b, σ, f => ∀ i c, (i = j+1 → Small c) →
      holds j b (add c σ) (ap f (codes.get i))

theorem basic (j t σ) : holds j t σ bot := by
  induction t generalizing σ with
  | var i => exact (σ i).base
  | arr a b _ hb => intro x _ _; rw [Tags.apBot]; exact hb _
  | all b hb => intro i c _; rw [Tags.apBot]; exact hb _

def interp (j : Nat) (t : Ty) (σ : Assignment) : Can := ⟨holds j t σ, basic j t σ⟩

theorem weaken (j t k c σ) :
    holds j (Ty.liftAt k t) (extendAt k c σ) = holds j t σ := by
  induction t generalizing k σ with
  | var i =>
    funext f; simp only [Ty.liftAt,holds,extendAt]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | arr a b ha hb => funext f; simp only [Ty.liftAt,holds,ha,hb]
  | all b hb => funext f; simp only [Ty.liftAt,holds,add,← Tags.next,hb]

theorem substitute (j t k u σ) :
    holds j (Ty.put k u t) σ = holds j t (extendAt k (interp j u σ) σ) := by
  induction t generalizing k σ u with
  | var i =>
    funext f
    by_cases h : i < k
    · simp [Ty.put,holds,extendAt,h]
    · by_cases e : i = k
      · subst i; simp [Ty.put,holds,extendAt,interp]
      · simp [Ty.put,holds,extendAt,h,e]
  | arr a b ha hb => funext f; simp only [Ty.put,holds,ha,hb]
  | all b hb =>
    have w (q) : interp j (u.liftAt 0) (extendAt 0 q σ) = interp j u σ := by
      unfold interp; congr 1; exact weaken _ _ _ _ _
    funext f; simp only [Ty.put,holds,add,hb,w,Tags.next]


def Agrees (j n : Nat) (ζ : Env) (σ : Assignment) :=
  ∀ i, i < n → ∃ l, ζ i = codes.get l ∧ (l = j+1 → Small (σ i))

theorem legal {j n ζ σ} (l : Agrees j n ζ σ) {t} (o : Ty.ok n t) :
    ∃ i, tag t ζ = codes.get i ∧ (i = j+1 → Small (interp j t σ)) := by
  cases t with
  | var i => exact l i o
  | _ => exact ⟨0,rfl,by intro h; contradiction⟩

def Matches (j σ) (Γ : List Ty) (ρ : Env) :=
  ∀ (i : Nat) a, Γ[i]? = some a → holds j a σ (ρ i)

theorem sound {n Γ m t j} (h : Has n Γ m t) {ξ ρ σ}
    (g : Valid ξ) (r : Valid ρ)
    (l : Agrees j n ξ σ) (p : Matches j σ Γ ρ) :
    holds j t σ (val m ξ ρ) := by
  induction h generalizing ξ ρ σ with
  | var h => exact p _ _ h
  | app _ hx hf ih => exact hf g r l p _ (closedVal _ g r) (ih g r l p)
  | lam _ _ hb =>
    intro X hx q
    rw [val, eval (finVal _ (fixed ξ) (change ρ)) hx]
    apply hb g (r.pushD hx) l
    intro i a hi
    cases i with
    | zero =>
      simp at hi; subst a; exact q
    | succ k => exact p k a hi
  | inst _ o ih =>
    obtain ⟨i,eq,hi⟩ := legal l o
    rw [val,eq,substitute]
    exact ih g r l p i _ hi
  | gen _ hb =>
    intro i c hi
    rw [val,eval (finVal _ (change ξ) (fixed ρ)) (codes.valid i)]
    apply hb (g.pushD (codes.valid i)) r
    · intro k b
      cases k with
      | zero => exact ⟨i,rfl,hi⟩
      | succ k => exact l k (by omega)
    · intro k a hj
      simp only [List.getElem?_map,Option.map_eq_some_iff] at hj
      obtain ⟨b,hb',rfl⟩ := hj
      rw [weaken]; exact p k b hb'

end F17.Cofinal
