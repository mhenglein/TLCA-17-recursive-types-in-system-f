import FrontierResearch.HiddenChoices.Relabel

namespace F17.HiddenChoices.Counter
open Pure.Model ContinuumRequests
open Diagonal (code key vv validVV)
open Tags (ap absD bot cb cp finAp constFin closedAbs closedAp eval)
open Tags.Boundary (finId)
open Field (alg slot)

def atK (b : D) := ap (ap (ap b (code vv)) bot) bot
def useK (r : Index) : Row := fun j => absD fun b => ap (rename r j) (atK b)
def pureK (b) := constant (constant (constant b))

theorem useFin (r j) : Tags.Fin (fun b => ap (rename r j) (atK b)) :=
  finAp (constFin _) (finAp (finAp (finAp finId (constFin _)) (constFin _)) (constFin _))

theorem useGood (r) : good (useK r) :=
  fun j => closedAbs (useFin r j) fun _ _ => closedAp (renameGood _ j) _

theorem actGood {f} (c : good f) (x) : good (act f x) :=
  fun j => closedAp (c j) _

variable {s u : Palette} {r : Index} {x : Row} {W : Policy} {σ : Assignment}

theorem useAt {k} (r) (c : good k) :
    act (useK r) k =
      act (rename r) (act (act (act k (diag (code vv))) (diag bot)) (diag bot)) :=
  funext fun j => eval (useFin _ _) (c j)

theorem pureGood (g : good x) : good (pureK x) :=
  goodConst (goodConst (goodConst g))

theorem usePure (r) (g : good x) : act (useK r) (pureK x) = act (rename r) x := by
  rw [useAt _ (pureGood g),pureK,value _ (show good (diag (code vv)) from fun _ => cp _),
    value _ goodBot,value _ goodBot]

theorem usePass (a : free W) (v : s r) (p) :
    holds W (.arr (alg p) (.var 0)) (extendAt 0 (V s u) σ) (useK r) := by
  intro y c h
  rw [useAt _ c]
  apply preserves (actGood (actGood (actGood c _) _) _) _ v
  exact h vv validVV top (a.1 _) _ goodBot (basic _ _ _) _ goodBot (basic _ _ _)

theorem purePass (p) (v : Accepts s u x) :
    holds W (alg p) (extendAt 0 (V s u) σ) (pureK x) := by
  intro i _ q _ f g _ y c _
  rw [pureK,value _ (show good (diag (code i)) from fun _ => cp _),value _ g,value _ c]
  exact v

def stack (z : D) := fixD (fixD (fixD z))
def via (a : Index) (j : Slot) (g : D) :=
  absD fun x => ap g (stack (ap (entry a j) x))

def feed (a : Index) (g : Row) : Row := fun j => via a j (g j)
theorem stackFin {z} (v : Tags.Fin z) : Tags.Fin (fun x => stack (z x)) :=
  fun x t => v x (cod (cod (cod t)))

theorem viaFin (a j g) : Tags.Fin (fun x => ap g (stack (ap (entry a j) x))) :=
  finAp (constFin _) (stackFin (finAp (constFin _) finId))
theorem inputFin (a j) : Tags.Fin (via a j) :=
  fun x t => finAp finId (constFin (stack (ap (entry a j) (hull (dom t))))) x (cod t)
theorem feedGood (a) {g} (c : good g) : good (feed a g) :=
  fun j => closedAbs (viaFin _ _ _) fun _ _ => closedAp (c j) _

theorem feedAct (a g) (c : good x) :
    act (feed a g) x = act g (pureK (act (entry a) x)) :=
  funext fun j => eval (viaFin a j _) (c j)

end F17.HiddenChoices.Counter
