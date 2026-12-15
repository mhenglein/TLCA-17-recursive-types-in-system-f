# Rule out an open left inverse in any finite context

Use the fresh probe at index zero. Instantiate the free type variables and supply each ambient term hypothesis from one fresh parameter. The resulting contradiction is [the shared-parameter theorem](../cert/Parameter.md).

````lean
import Renaming

namespace TLCA17.Open
open F17 Tm Algebra
open F17.CarrierAmplification.Continuation
open Cut17.Numbered.Shadow.Parameter

/-- Test at a fresh p, with all previous hypotheses shifted up once. -/
def inverse (e d : Tm) :=
  Conv (app (d.liftAt 0) (app (e.liftAt 0) (var 0))) (var 0)

def wellFormed (n : Nat) (Γ : List Ty) := ∀ t ∈ Γ, Ty.ok n t

theorem closeOne {m : Tm} {k} (b : m.bound (k+1)) :
    put k (var k) m = m := by
  induction m generalizing k with
  | var i =>
    have le : i ≤ k := Nat.le_of_lt_succ b
    rcases Nat.lt_or_eq_of_le le with h | rfl <;> simp_all [put]
  | app _ _ l r => simp [put,l b.1,r b.2]
  | inst _ _ ih => simp [put,ih b]
  | gen _ ih => simp [put,liftTy,ih b]
  | lam _ _ ih => simp [put,liftAt,ih b]

theorem wrap {m t} (h : Has 0 [O] m t) :
    Conv (app (lam O m) (var 1)) (m.liftAt 0) := by
  have a : Conv (app (lam O m) (var 0)) m := by
    have b := Conv.beta O m (var 0)
    rw [closeOne (k:=0) h.bound] at b
    exact b
  have w := raise a 0
  rw [liftAt,Stream.still (.lam okO h)] at w
  exact w

theorem one {s e d} (o : Ty.ok 0 s)
    (he : Has 0 [O] e (.arr (Z s) s)) (hd : Has 0 [O] d (.arr s (Z s))) :
    ¬ inverse e d := fun raw =>
  noParameter o (.lam okO he) (.lam okO hd)
    ((Conv.app (wrap hd) (.app (wrap he) .refl)).trans raw)

/-- With z at the far end of the context, z[T] replaces its head variable. -/
def supply (Γ : List Ty) (t : Ty) := inst (var Γ.length) t

theorem dropHead {Γ t m b} (o : Ty.ok 0 t)
    (h : Has 0 (t :: Γ ++ [O]) m b) :
    Has 0 (Γ ++ [O]) (put 0 (supply Γ t) m) b := by
  apply termStep h
  intro i a e
  cases i with
  | zero =>
    simp at e
    subst a
    have z : Has 0 (Γ ++ [O]) (var Γ.length) O := .var (by simp)
    exact Has.inst (b:=.var 0) z o
  | succ i => exact .var e

theorem withO {Γ s e d} (o : Ty.ok 0 s) (g : wellFormed 0 Γ)
    (he : Has 0 (Γ ++ [O]) e (.arr (Z s) s))
    (hd : Has 0 (Γ ++ [O]) d (.arr s (Z s))) : ¬ inverse e d := by
  induction Γ generalizing e d with
  | nil => exact one o he hd
  | cons t Γ ih =>
    intro raw
    have ok := g t List.mem_cons_self
    apply ih (fun u h => g u (List.mem_cons_of_mem _ h)) (dropHead ok he) (dropHead ok hd)
    have z := replaceOne raw (supply Γ t)
    simpa only [inverse,put,vv _ _ (Nat.le_refl 0),Nat.zero_lt_succ,if_true] using z

theorem noRetraction {n Γ s e d} (o : Ty.ok n s) (g : wellFormed n Γ)
    (he : Has n Γ e (.arr (Z s) s)) (hd : Has n Γ d (.arr s (Z s))) :
    ¬ inverse e d := by
  induction n generalizing Γ s e d with
  | zero => exact withO o g (he.append [O]) (hd.append [O])
  | succ n ih =>
    intro raw
    have ok : O.ok n := Nat.zero_lt_succ n
    have script := typeStep he rfl ok (Nat.zero_le n)
    have back := typeStep hd rfl ok (Nat.zero_le n)
    have z : Ty.put 0 O (Z s) = Z (Ty.put 0 O s) := by
      simp only [Z,Ty.put,putLift s O (Nat.le_refl 0)]
      rfl
    rw [Ty.put,z] at script back
    refine ih (putOK s o ok (Nat.zero_le n)) ?_ script back ?_
    · intro u hu
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hu
      exact putOK b (g b hb) ok (Nat.zero_le n)
    · have r := (Conv.betaTy _ O).symm.trans
        ((Conv.inst O (Conv.gen raw)).trans (Conv.betaTy _ O))
      simpa only [inverse,putTy,tv] using r

end TLCA17.Open
````
