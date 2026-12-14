import FrontierResearch.LimitChoices.Branches

/-! A chain for any fixed closed constructor graph and sequence of
additional alternatives. Closure of the limit under entailment
is separate from membership in the carrier predicate. -/
namespace F17.LimitChoices
open Pure.Model Diagonal
open Tags (ap absD closedAbs closedAp bot cb cp eval constFin finAp)
open Tags.Boundary (finId)
open CarrierAmplification (request closedRequest)
open PredicateChoices (F)

def list (z : Nat → D) (x : D) : Nat → D
  | 0 => x
  | i+1 => z i

def make (e : D) (b : Ty) (z : Nat → D) (x : D) := ap e (trial b (list z x))

theorem listClosed {x z} (h : Closed x) (c : ∀ i, Closed (z i)) :
    ∀ i, Closed (list z x i)
  | 0 => h
  | i+1 => c i

theorem firstFin {u} (h : Tags.Fin u) (z) : Tags.Fin (fun x => branch (list z (u x))) := by
  rintro x a ⟨i,k,t⟩
  cases i with
  | zero =>
    obtain ⟨l,p,r⟩ := h x _ t
    exact ⟨l,p,fun y d => ⟨0,k,r y d⟩⟩
  | succ i => exact ⟨[],by simp [Fits],fun _ _ => ⟨i+1,k,t⟩⟩

theorem makeFin {u} (h : Tags.Fin u) (e b z) : Tags.Fin (fun x => make e b z (u x)) := by
  apply finAp (constFin _)
  intro x a
  exact finAp (finAp (finAp (constFin _) (firstFin h z)) (constFin _)) (constFin _)
    x (cod (cod a))

def wire (e b z) (p : D) := make e b z (ap (ap p bot) bot)
def source (e b z) := absD (wire e b z)
theorem wireFin (e b z) : Tags.Fin (wire e b z) :=
  makeFin (finAp (finAp finId (constFin _)) (constFin _)) e b z

variable {e : D} {b : Ty} {z : Nat → D}

theorem good (h : Closed e) (b z) : Closed (source e b z) :=
  closedAbs (wireFin _ _ _) fun _ _ => closedAp h _

theorem run (e b z) {x} (c : Closed x) :
    Height.next (source e b z) x = make e b z x := by
  rw [Height.next,source,eval (wireFin _ _ _) (Height.constClosed c),wire,Height.constP,
    eval (constFin _) cb,eval (constFin _) cb]

def seq (e b z) := Height.chain (source e b z)
def limit (e b z) := Height.limit (source e b z)

theorem finite (h : Closed e) (b z) (i) :
    seq e b z (i+1) = make e b z (seq e b z i) :=
  run _ _ _ (Height.chainClosed (good h _ _) _)

theorem equation (h : Closed e) (b z) :
    make e b z (limit e b z) = limit e b z :=
  (run _ _ _ (Height.limitClosed (good h _ _))).symm.trans (Height.fixed _)

theorem stages {W : Policy} {n : Ty} {m : Nat} (o : b.ok 0)
    (s : options W b) (u : ∀ q, W vv q) (h : Closed e)
    (t : holds W (.arr (F m n) n) Tags.initial e)
    (c : ∀ i, Closed (z i)) (i) :
    holds W n Tags.initial (seq e b z i) := by
  induction i with
  | zero => exact basic _ _ _
  | succ i ih =>
    rw [finite h]
    apply t _ (closedRequest _ _ _)
    exact (shape o s u (listClosed (Height.chainClosed (good h _ _) _) c) _ _ _).mpr ⟨0,ih⟩

end F17.LimitChoices
