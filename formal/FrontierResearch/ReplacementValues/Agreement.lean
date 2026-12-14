import FrontierResearch.ReplacementValues.Transfer

/-! The ordinary mask is the case with constant bottom.
For active indices only the larger domain depths matter. -/
namespace F17.ReplacementValues
open SwappedModels ErasedArguments Pure.Model
open Tags (bot cb)


def lowerBlank (P : Rule) (r : Nat) :=
  ∀ t s i x, r < s → P.atGap t s i x = bot

def sameAt (P : Rule) (w : Window) (u r) :=
  ∀ i, on w r i → ∀ x, valid x → trans P w u r i (x i) = mask w r u x i

theorem allIndices {P w u r} (p : sameAt P w u r)
    (a : ∀ i x, P.atGap u r i x = bot) {x} (c : valid x) :
    change P w u r x = mask w r u x := by
  funext i
  by_cases h : on w r i
  · exact p _ h x c
  rw [change,dormant _ _ _ _ _ _ h,a,mask,keep,if_neg h]

theorem activeEq {P : Rule} (w u r) (a : lowerBlank P r) : sameAt P w u r := by
  induction u generalizing r with
  | var j =>
    intro i l x c
    rw [trans,if_pos l,maskV _ _ _ c,keep,if_pos l]
  | all b h =>
    intro i l x c
    change change P w (.all b) r x i = _
    apply applyExt _ (goodChange _ _ _ _ c) (masked _ _ _ _)
    intro y v
    rw [maskAll _ _ _ c v,act,change,applyAll _ _ v _ _ _ _ l]
    exact h _ a i l _ (actValid c _)
  | arr u b h z =>
    intro i l x c
    change change P w (.arr u b) r x i = _
    apply applyExt _ (goodChange _ _ _ _ c) (masked _ _ _ _)
    intro y v
    have b' : lowerBlank P (r+1) := fun t s j x l => a t s j x (by omega)
    have e := allIndices (h _ b') (fun _ _ => a _ _ _ _ (Nat.lt_succ_self _)) v
    rw [maskArr _ _ _ _ c v,act,change,applyArr _ _ v _ _ _ _ _ l,e]
    exact z _ a i l _ (actValid c _)

def blank : Rule := ⟨fun _ _ _ _ => bot,fun _ _ _ {_} _ => cb,fun _ _ _ {_} _ => Tags.constFin _⟩

theorem ordinary (w u r) {x} (c : valid x) :
    change blank w u r x = mask w r u x :=
  allIndices (activeEq w u r (fun _ _ _ _ _ => rfl)) (fun _ _ => rfl) c

end F17.ReplacementValues
