import FrontierResearch.ContinuumRequests.Controls

/-! The actual extra field at both recovery-and-iteration
packages can store the handler that separates the trials. -/
namespace F17.ContinuumRequests.Field
open Pure.Model FiniteSpecialisation
open Diagonal (code vv validVV)
open Tags (bot cb cp ap absD closedAp closedAbs finAp constFin eval)
open Tags.Boundary (finId)

def alg (p : Bool) := Ty.all (.arr (.arr a (.var 1)) (.arr (R p a) (.var 1)))
def slot (p : Bool) := Ty.arr (R p a) (.arr (.arr (alg p) a) a)
def inner : Row := fun j => absD fun _ => absD (consume j)
def store : Row := constant (fun j => absD fun g => ap g (inner j))
def read (r : Index) : Row := fun j => absD fun k =>
  ap (ap (ap k (code vv)) (constant (source r) j)) bot

theorem algClosed : good inner :=
  fun j => closedAbs (constFin _) fun _ _ => closedAbs (third j)
    fun _ _ => closedAbs (constFin _) fun _ _ => closedAp (goodTrans j) _

theorem storeClosed : good store :=
  goodConst fun j => closedAbs (finAp finId (constFin (inner j)))
    fun _ g => closedAp g _

theorem readFin (r j) : Tags.Fin (fun k =>
    ap (ap (ap k (code vv)) (constant (source r) j)) bot) :=
  finAp (finAp (finAp finId (constFin _)) (constFin _)) (constFin _)

theorem readClosed (r) : good (read r) :=
  fun j => closedAbs (readFin r j) fun _ g => closedAp (closedAp (closedAp g _) _) _

theorem applyStore {x g} (c : good x) (h : good g) : act (act store x) g = act g inner := by
  rw [store,value _ c]
  exact funext fun j => eval (finAp finId (constFin (inner j))) (h j)

theorem applyRead {k} (h : good k) (r) :
    act (read r) k = act (act (act k (diag (code vv))) (constant (source r))) (diag bot) :=
  funext fun j => eval (readFin r j) (h j)

theorem gives (i) {x y} (c : good x) (v : good y) :
    act (act (act inner (diag (code i))) x) y = act translate (act x (diag bot)) := by
  funext j
  simp only [act,inner,diag]
  rw [eval (constFin _) (show Closed (code i) from cp _),eval (third _) (c j),
    consume,eval (constFin _) (v j)]

variable {W : Policy} {s : Palette} {r : Index} {σ : Assignment}
theorem admitted (p) : holds W (slot p) (extendAt 0 (full s) σ) store := by
  intro x c _ g h v
  rw [applyStore c h]
  apply v _ algClosed
  intro i _ q _ y u m z b _
  rw [gives i u b]
  exact preserves (m _ goodBot q.base)

theorem lost (a : free W) (p) (v : s r) :
    ¬ holds W (slot p) (extendAt 0 (minus s r) σ) store := by
  intro k
  have h := k _ goodBot (basic _ _ _) _ (readClosed r) (by
    intro y u z
    rw [applyRead u]
    apply z vv validVV top (a.1 _) _ (goodConst (goodFlag src r)) _ _ goodBot (basic _ _ _)
    intro x c _
    rw [value _ c]
    exact Or.inr (.inl ⟨r,v,rfl⟩))
  rw [applyStore goodBot (readClosed r),applyRead algClosed,source,
    gives _ (goodConst (goodFlag src r)) goodBot,value _ goodBot,
    changes (by decide : src ≠ alarm)] at h
  exact (accepted.mp h).2 rfl

theorem both (a' : free W) (v : s r) :
    good store ∧
    (holds W (Joint.L a) (extendAt 0 (full s) σ) store ∧
      ¬ holds W (Joint.L a) (extendAt 0 (minus s r) σ) store) ∧
    (holds W (Binary.L a) (extendAt 0 (full s) σ) store ∧
      ¬ holds W (Binary.L a) (extendAt 0 (minus s r) σ) store) :=
  ⟨storeClosed,⟨admitted true,lost a' true v⟩,⟨admitted false,lost a' false v⟩⟩

end F17.ContinuumRequests.Field
