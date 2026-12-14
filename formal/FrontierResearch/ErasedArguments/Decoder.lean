import FrontierResearch.ErasedArguments.Fields

/-! The argument of each actual decoder is used by the same getter.
At the final test take bottom for the last two inputs. -/
namespace F17.ErasedArguments
open SwappedModels Pure.Model
open Tags (bot cb)

open FiniteSpecialisation (a R bit W diag proj)
open Tm (var inst app)

def branchCall (p b) :=
  app (app (app (inst (var 0) a) (diag a)) (proj a 0)) (getter p b)

def replying (p b q down) := Tm.lam q
  (app (app FiniteSpecialisation.pair (app (proj a 1) (branchCall p b)))
    (app (var 1) down))

theorem applyZero (x) : act zero x = zero := funext fun _ => feedBot _ _

theorem sameCall (w p b) {z z'} (v : valid z) (v' : valid z') (l : early w z z')
    {u ρ} (cu : valid u) (g : good ρ) :
    let q := mask w 2 (field (slot p b)) u
    val (branchCall p b) empty (inCtx q z ρ) =
    val (branchCall p b) empty (inCtx q z' ρ) := by
  let q := mask w 2 (field (slot p b)) u
  have cq : valid q := masked _ _ _ _
  let f := val (diag a) empty empty
  let j := val (proj a 0) empty empty
  have cf : valid f := validVal _ clean clean
  have cj : valid j := validVal _ clean clean
  have c : valid (val (getter p b) empty (inCtx q z ρ)) :=
    validVal _ clean (((g.ext v).ext vz).ext cq)
  have d : valid (val (getter p b) empty (inCtx q z' ρ)) :=
    validVal _ clean (((g.ext v').ext vz).ext cq)
  let runQ := fun x => act (act (act (act q zero) f) j) x
  change runQ (val (getter p b) empty (inCtx q z ρ)) =
    runQ (val (getter p b) empty (inCtx q z' ρ))
  have r (x) (cx : valid x) : runQ x =
      mask w 2 (.var 1) (act (act (act (act u zero)
        (mask w 3 (.arr a (.var 1)) f)) (mask w 3 (.arr (.var 1) a) j))
          (mask w 3 (slot p b) x)) := by
    unfold runQ q field
    rw [maskAll _ _ _ cu vz,maskArr _ _ _ _ (actValid cu _) cf,
      maskArr _ _ _ _ (actValid (actValid cu _) _) cj,
      maskArr _ _ _ _ (actValid (actValid (actValid cu _) _) _) cx]
  rw [r _ c,r _ d,sameSlot _ _ _ v v' l cq g]

def hand (p b) := Ty.arr (field (slot p b)) a
def respond (p b q down z ρ) := val (replying p b q down) empty (front zero (front z ρ))

theorem sameReply (w p b q down) {z z'} (v : valid z) (v' : valid z') (l : early w z z')
    {ρ} (g : good ρ) :
    mask w 1 (hand p b) (respond p b q down z ρ) =
    mask w 1 (hand p b) (respond p b q down z' ρ) := by
  have c : valid (respond p b q down z ρ) := validVal _ clean ((g.ext v).ext vz)
  have d : valid (respond p b q down z' ρ) := validVal _ clean ((g.ext v').ext vz)
  apply extR (masked _ _ _ _) (masked _ _ _ _)
  intro u cu
  rw [hand,maskArr _ _ _ _ c cu,maskArr _ _ _ _ d cu,respond,respond,replying,
    lam _ _ _ _ (masked _ _ _ _),lam _ _ _ _ (masked _ _ _ _)]
  have ends (s z) : val (.app (.var 1) down) empty (front s (front zero (front z ρ))) = zero :=
    applyZero _
  rw [val,ends,val,val,val,ends,val,val]
  have h := sameCall w p b v v' l cu g
  unfold inCtx at h
  rw [h]
  rfl

def N (p b) := Ty.all (.arr (hand p b) a)
def access (d y z : Row) (p) := act (act (useReader p (act d y) z) zero) zero
def sample (p b q down) := Tm.lam (N p b) (FiniteSpecialisation.readAt p
  (.gen (.lam (hand p b) (app (proj a 1) (app (inst (var 2) (W a)) (replying p b q down))))))

theorem noTags : front zero empty = empty := by funext i; cases i <;> rfl

def left : Row := val (.lam a (.lam a (.var 1))) empty empty

theorem accessSample (p b q down) {y z ρ} (v : valid y) (u : valid z) (g : good ρ) :
    access (val (sample p b q down) empty ρ) y z p =
      act (act (act y zero) (respond p b q down z (front y ρ))) left := by
  have endP (x : Row) (c : valid x) (η) :
      act (val (proj a 1) empty η) x = act x left := by
    rw [proj,lam _ _ _ _ c]; rfl
  cases p <;> simp only [sample,access,FiniteSpecialisation.readAt,useReader,
    Bool.false_eq_true,if_false,if_true,lam _ _ _ _ v,gen _ _ _ vz,noTags,
    lam _ _ _ _ u,lam _ _ _ _ vz]
  all_goals
    rw [val,endP _ (validVal _ clean (((g.ext v).ext u).ext vz))]
    rfl

theorem erased (w p b q down) {x z z' ρ} (c : valid x) (v : valid z) (v' : valid z')
    (l : early w z z') (g : good ρ) {i} (u : on w 0 i) :
    let y := alter w (N p b) x
    let d := val (sample p b q down) empty ρ
    access d y z p i = access d y z' p i := by
  let y := alter w (N p b) x
  have cy : valid y := runValid clean (argsGood _) _ _ _ _
  have changeTop : y i = mask w 0 (N p b) x i := by
    rw [mask,keep,if_pos u]
    rfl
  have call (j) (vj : valid j) :
      access (val (sample p b q down) empty ρ) y j p i =
      act (mask w 0 a (act (act x zero)
        (mask w 1 (hand p b) (respond p b q down j (front y ρ))))) left i := by
    have aj : valid (respond p b q down j (front y ρ)) :=
      validVal _ clean (((g.ext cy).ext vj).ext vz)
    rw [accessSample _ _ _ _ cy vj g]
    have replace (s : Row) : act (act (act y zero) s) left i =
        act (act (act (mask w 0 (N p b) x) zero) s) left i := by simp only [act,changeTop]
    rw [replace,N,maskAll _ _ _ c vz,maskArr _ _ _ _ (actValid c _) aj]
  dsimp only
  rw [call _ v,call _ v',sameReply _ _ _ _ _ v v' l (g.ext cy)]

end F17.ErasedArguments
