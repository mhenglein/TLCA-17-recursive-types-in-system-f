import FrontierResearch.ErasedArguments.Mask
import FrontierResearch.SwappedModels.Readers

/-! After masking the last field, the argument supplied to
the reader is invisible at a sufficiently early coordinate. -/
namespace F17.ErasedArguments
open SwappedModels Pure.Model
open Tags (bot cb)

open FiniteSpecialisation (a R bit)
open Tm (app var inst)

def early (w : Window) (x y : Row) := ∀ i, on w 5 i → x i = y i

theorem equalMask (w r t) {x y} (cx : valid x) (cy : valid y)
    (s : ∀ i, on w r i → x i = y i) :
    mask w r t x = mask w r t y := by
  induction t generalizing x y with
  | var j =>
    rw [maskV _ _ _ cx,maskV _ _ _ cy]
    funext i
    unfold keep
    split
    · exact s i (by assumption)
    rfl
  | all b h =>
    apply extR (masked _ _ _ _) (masked _ _ _ _)
    intro v c
    rw [maskAll _ _ _ cx c,maskAll _ _ _ cy c]
    apply h (actValid cx _) (actValid cy _)
    intro i l
    rw [act,act,s _ l]
  | arr a b _ h =>
    apply extR (masked _ _ _ _) (masked _ _ _ _)
    intro v c
    rw [maskArr _ _ _ _ cx c,maskArr _ _ _ _ cy c]
    apply h (actValid cx _) (actValid cy _)
    intro i l
    rw [act,act,s _ l]

def useReader (p : Bool) (f z : Row) := act (if p then act f zero else f) z

theorem atReader (w p) {x z z'} (u : valid x) (v : valid z) (v' : valid z')
    (l : early w z z') :
    useReader p (mask w 4 (R p a) x) z = useReader p (mask w 4 (R p a) x) z' := by
  cases p with
  | true =>
    simp only [useReader,R,if_true]
    rw [maskAll _ _ _ u vz,maskArr _ _ _ _ (actValid u _) v,maskArr _ _ _ _ (actValid u _) v',
      equalMask _ _ _ v v' l]
  | false =>
    simp only [useReader,R,Bool.false_eq_true,if_false]
    rw [maskArr _ _ _ _ u v,maskArr _ _ _ _ u v',equalMask _ _ _ v v' l]

def slot (p : Bool) (b : Ty) := Ty.arr (R p a) (.arr b a)
def getter (p : Bool) (b : Ty) := Tm.lam (R p a) (.lam b
  (app (if p then inst (var 1) (.var 1) else var 1) (var 4)))

def inCtx (q z : Row) (ρ : EnvR) := front q (front zero (front z ρ))

theorem getAt (p b q z ρ) {x y} (u : valid x) (v : valid y) :
    act (act (val (getter p b) empty (inCtx q z ρ)) x) y = useReader p x z := by
  rw [getter,lam _ _ _ _ u,lam _ _ _ _ v]
  cases p <;> rfl

theorem sameSlot (w p b) {z z'} (v : valid z) (v' : valid z') (l : early w z z')
    {q ρ} (cq : valid q) (g : good ρ) :
    mask w 3 (slot p b) (val (getter p b) empty (inCtx q z ρ)) =
    mask w 3 (slot p b) (val (getter p b) empty (inCtx q z' ρ)) := by
  have c : valid (val (getter p b) empty (inCtx q z ρ)) := validVal (getter p b) clean (((g.ext v).ext vz).ext cq)
  have d : valid (val (getter p b) empty (inCtx q z' ρ)) := validVal (getter p b) clean (((g.ext v').ext vz).ext cq)
  apply extR (masked _ _ _ _) (masked _ _ _ _)
  intro x cx
  apply extR (actValid (masked _ _ _ _) _) (actValid (masked _ _ _ _) _)
  intro y cy
  rw [slot,maskArr _ _ _ _ c cx,maskArr _ _ _ _ d cx,
      maskArr _ _ _ _ (actValid c _) cy,maskArr _ _ _ _ (actValid d _) cy,
      getAt _ _ _ _ _ (masked _ _ _ _) (masked _ _ _ _),
      getAt _ _ _ _ _ (masked _ _ _ _) (masked _ _ _ _),atReader _ _ cx v v' l]

end F17.ErasedArguments
