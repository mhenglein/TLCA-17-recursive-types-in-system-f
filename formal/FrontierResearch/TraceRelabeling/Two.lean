import FrontierResearch.TraceRelabeling.Action

/-! Two distinct intermediate addresses really do preserve the
whole price set for every charged menu, before identification. -/
namespace F17.TraceRelabeling
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost

variable {A B J K R S : Type} [Cost R] [Cost S]
variable {w v : Web}
open FiniteSpecialisation.Relative (T)
open ExactResources (fits fitsOne fitsEmpty init Policy)

open ChargedTests (Menu interp test weak)

def input (w : Web) (k u x y i z) :=
  nextNode w k u x y (start w i z)

def output (w : Web) (k u x y i z a b) :=
  endAt w (single (ask w (start w i z) a) + single (ask w (nextNode w k u x y a) b)) b

variable (m : Menu w R)

theorem twoAt (k u x y i z a b r) :
    test m Jty (output w k u x y i z a b) r ↔
      ∀ P : Value w.D R, ∀ p q,
        imp (test m Jty (start w i z)) (P a) p →
        imp (action m k u x y (P a)) (P b) q → P b (r+(p+q)) := by
  let D := Ty.arr (T Y) Y
  let f := fun P => interp m D (front P (empty _ _))
  let first := ask w (start w i z) a
  let last := ask w (nextNode w k u x y a) b
  let bag := single first + single last
  have c : test m Jty (output w k u x y i z a b) r ↔
      ∀ P : Value w.D R, ∀ d, supply (f P) bag d → P b (r+d) := by
    unfold test Jty output endAt
    simp only [interp,w.ty.left,w.ty.right,w.tm.left,w.tm.right,zeroSupply,
      forall_eq,addZero]
    constructor
    · intro h P;exact h _ P (m.all P)
    intro h _ P _
    exact h P
  rw [c]
  have g (P) : f P first = imp (test m Jty (start w i z)) (P a) := by
    unfold f D first
    rw [priceAsk,initialAt];rfl
  have h (P) : f P last = imp (action m k u x y (P a)) (P b) := by
    unfold f D last
    rw [priceAsk,stepAt];rfl
  simp only [bag,addSupply,oneSupply,g,h]
  constructor
  · intro v P p q s t;exact v _ _ ⟨p,q,s,t,rfl⟩
  rintro v P _ ⟨p,q,s,t,rfl⟩
  exact v _ _ _ s t

theorem sameCost (k u x y i z) {a b : w.D} (e : a ≠ b) (r) :
    test m (T Jty) (input w k u x y i z) r ↔ test m Jty (output w k u x y i z a b) r := by
  classical
  let C := test m Jty (start w i z)
  let D := action m k u x y C
  rw [twoAt]
  unfold test input
  rw [stepAt]
  constructor
  · intro v P p q s t
    have h : extendsBy p C (P a) := s
    have j := t _ (positive m h k u x y _ v)
    rw [← assoc,comm q p,comm _ r] at j
    exact j
  intro v
  let P : Value w.D R := fun t => if t = a then C else D
  have j := v P 0 0
  have pa : P a = C := if_pos rfl
  have pb : P b = D := if_neg (Ne.symm e)
  rw [pa,pb,addZero,addZero] at j
  exact j (fun d h => by rwa [zeroAdd]) (fun d h => by rwa [zeroAdd])

end F17.TraceRelabeling
