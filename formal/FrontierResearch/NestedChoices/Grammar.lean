import FrontierResearch.NestedChoices.Blocks

/-! Signs are from the current goal. The same finite grammar
allows arbitrarily many independent restarts. -/
namespace F17.NestedChoices
open ChoiceUnions
open ExactResources (Web Bag single trace fits fitsOne fitsEmpty nothing)
open FiniteSpecialisation.Relative (T a b)
open TraceRelabeling (forest Node leaf Jty Y)
open MarkedObservations (member fitsMembers)
open SwappedModels (front)
open ExactResources (Counts naturals counted)
variable {n : Nat} {s t : Ty} {d : Bool}

inductive Block : Nat → Bool → Ty → Prop where
  | var {n k : Nat} {d : Bool} : Block n d (.var k)
  | arr {n : Nat} {d : Bool} {s t : Ty} : Block n (!d) s → Block n d t → Block n d (.arr s t)
  | neg {n : Nat} {t : Ty} : Block (n+1) false t → Block n false (.all t)
  | pos {t : Ty} : Block 1 true t → Block 0 true (.all t)
  | reader {n : Nat} {t : Ty} : Block n true t → Block n true (P t)
  | lift {n : Nat} {d : Bool} {t : Ty} : Block n d t → Block (n+1) d (t.liftAt 0)

theorem sound (h : Block n d t) : uniform n d t := by
  induction h with
  | var => exact varOk _ _ _
  | arr _ _ x y => exact arrow x y
  | neg _ x => exact negative x
  | pos _ x => exact positive x
  | reader _ x => exact readerPos x
  | lift _ x => exact weaken x

theorem sufficient (h : uniform 0 true t) (σ) :
    stable (fun p => interp (policy p) t σ) := by
  obtain ⟨c,v⟩ := h σ
  exact ⟨c,fun p q e => v p q e _ .nil⟩

def ProdTy (s t : Ty) := Ty.all (.arr (.arr (s.liftAt 0) (.arr (t.liftAt 0) a)) a)
def W (s : Ty) := Ty.all (.arr (.arr (s.liftAt 0) a) a)

theorem prodBlock (hs : Block 0 true s) (ht : Block 0 true t) :
    Block 0 true (ProdTy s t) :=
  .pos (.arr (.arr (.lift hs) (.arr (.lift ht) .var)) .var)

theorem contBlock (h : Block 0 true t) : Block 0 true (W t) :=
  .pos (.arr (.arr (.lift h) .var) .var)

theorem hBlock (h : Block 0 true t) : Block 0 true (T t) :=
  .pos (.arr (.neg (.arr (.arr .var (.lift (.lift h)))
    (.arr (.arr .var .var) (.arr (.reader .var) .var)))) .var)

def repeatH : Nat → Ty → Ty
  | 0, x => x
  | m+1, x => T (repeatH m x)

theorem repeatBlock (h : Block 0 true t) (m) : Block 0 true (repeatH m t) := by
  induction m with
  | zero => exact h
  | succ m a => exact hBlock a

theorem noBlock {e r} (s : Embeds 0 (F t) t e r) : ¬ Block 0 true t := by
  obtain ⟨_,_,v⟩ := forced s
  exact fun h => cannot v (sufficient (sound h) _)

end F17.NestedChoices
