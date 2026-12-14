import FrontierResearch.AllPredicates.Refine

namespace F17.Layered.Refine
open Pure.Model
open Tags (Can Assignment codes allTags extendAt ap bot cb cp closedAp)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint

def Compatible (j n : Nat) (ζ : Env) (π δ : Assignment) :=
  ∀ i, i < n → ∃ l, ζ i = codes.get l ∧ (l = j+1 → π i = δ i)

theorem permit {j n ζ π δ} (v : Compatible j n ζ π δ) {t} (o : Ty.ok n t) :
    ∃ i, Tags.tag t ζ = codes.get i ∧ (i = j+1 → lowCan t π = pred j t π δ) := by
  cases t with
  | var k =>
    obtain ⟨l,h,b⟩ := v k o
    refine ⟨l,h,fun e => ?_⟩
    exact b e
  | _ => exact ⟨0,rfl,by intro e; contradiction⟩

def Matches (j π δ) (Γ : List Ty) (s : Env) :=
  ∀ i a, Γ[i]? = some a → holds j a π δ (s i)

theorem typing {j n Γ m t ζ s π δ} (p : Has n Γ m t)
    (v : Good π Γ ζ s) (l : Compatible j n ζ π δ) (r : Matches j π δ Γ s) :
    holds j t π δ (Tags.val m ζ s) := by
  induction p generalizing ζ s π δ with
  | var e => exact r _ _ e
  | app _ hx a b =>
    exact a v l r _ (Tags.closedVal _ v.g v.r) (v.get _ _ _ hx) (b v l r)
  | lam _ _ a =>
    intro x cx px qx
    rw [ReplyRange.arg _ _ _ _ cx]
    apply a (v.tm _ cx px) l
    rintro (_|i) t e
    · simp at e; subst t; exact qx
    exact r _ _ e
  | inst _ o ih =>
    obtain ⟨i,e,w⟩ := permit l o
    rw [Tags.val,e,substitute]
    exact ih v l r i _ _ w
  | gen _ ih =>
    intro i X Y u
    rw [Tags.val,Tags.eval (Tags.finVal _ (Tags.change _) (Tags.fixed _)) (codes.valid i)]
    have g : Good (add X π) _ (push (codes.get i) ζ) s :=
      (BottomChild.Both.ty ⟨v,v⟩ i a X).right
    apply ih g
    · rintro (_|k) t
      · exact ⟨i,rfl,u⟩
      exact l k (by omega)
    intro k t e
    rw [List.getElem?_map] at e
    obtain ⟨b,x,rfl⟩ := Option.map_eq_some_iff.mp e
    rw [weaken]
    exact r k b x

end F17.Layered.Refine
