import FrontierResearch.RigidAnswer.Mendler
import FrontierResearch.ProperSubtree.Identity

/-! Specialize the first free type while retaining the fresh answer Y
and the two open term variables of the computation rule. -/
namespace F17.RigidAnswer
open Tm

def atType (b : Ty) (m : Tm) := inst (gen m) b

theorem atHas {k b m a} (o : Ty.ok k b) (h : Has (k+1) [] m a) :
    Has k [] (atType b m) (Ty.put 0 b a) := .inst (.gen h) o

section
variable {b : Ty} (o : b.ok 0)
include o

theorem scopedB (k) : b.ok k := by
  induction k with
  | zero => exact o
  | succ _ h => exact Stream.larger h

theorem liftB (k) : b.liftAt k = b := Stream.liftClosed (scopedB o k)

theorem shiftType (n : Ty) (k) :
    Ty.put (k+1) b (n.liftAt k) = (Ty.put k b n).liftAt k := by
  induction n generalizing k with
  | var i =>
    by_cases l : i < k
    · simp [Ty.put,Ty.liftAt,l,show i < k + 1 by omega]
    by_cases e : i = k
    · subst i
      simp [Ty.put,Ty.liftAt,liftB o]
    simp [Ty.put,Ty.liftAt,l,e,show ¬ i-1 < k by omega,show (i-1)+1 = i by omega]
  | arr a c u v => simp only [Ty.put,Ty.liftAt,u,v]
  | all n u => simp only [Ty.put,Ty.liftAt,liftB o,u]

theorem shiftTerm (m : Tm) (k) :
    (m.liftTy k).putTy (k+1) b = (m.putTy k b).liftTy k := by
  induction m generalizing k <;> simp_all only [putTy,liftTy,liftB o,shiftType o]

theorem atRec {k n m f} (h : Has (k+1) [] m (Interaction.recursion n f)) :
    Has k [] (atType b m) (Interaction.recursion (Ty.put 0 b n) (Ty.put 2 b f)) := by
  have y := atHas (scopedB o k) h
  have z : Ty.put 2 b ((n.liftAt 0).liftAt 0) = ((Ty.put 0 b n).liftAt 0).liftAt 0 := by
    rw [Ty.liftLift,shiftType o,shiftType o,← Ty.liftLift]
  simpa [Interaction.recursion,Ty.put,liftB o,shiftType o,z] using y

theorem closeType {n : Ty} {k} (e : n.ok (k+1)) : (Ty.put k b n).ok k := by
  induction n generalizing k with
  | var i =>
    change i < k+1 at e
    by_cases l : i < k
    · simp [Ty.put,Ty.ok,l]
    simp [show i = k by omega,Ty.put,scopedB o]
  | arr a c u v => exact ⟨u e.1,v e.2⟩
  | all n u => rw [Ty.put,liftB o]; exact u e

theorem atLaw {n c r a f} (on : n.ok 1) (p : Has 1 [] c a) (v : Has 1 [] r f) (h : Algebra.Law n c r) :
    Algebra.Law (Ty.put 0 b n) (atType b c) (atType b r) := by
  have y := (Conv.betaTy _ b).symm.trans
    ((Conv.inst b (Conv.gen (Conv.gen h))).trans (Conv.betaTy _ b))
  have z := (Conv.betaTy _ (.var 0)).symm.trans
    ((Conv.inst (.var 0) y).trans (Conv.betaTy _ (.var 0)))
  have under {m t} (u : Has 1 [] m t) : Algebra.under m = m.liftTy 0 := by
    rw [Algebra.under,← Packing.apart,← Packing.apart,(Stream.closed u (Nat.zero_le 0)).1,
      (Stream.closed u (Nat.zero_le 0)).1]
  have atU {m t} (u : Has 1 [] m t) : Algebra.under (atType b m) = atType b m := by
    have e := atHas o u
    rw [Algebra.under,(Stream.typeFree e).1,Stream.still e,Stream.still e]
  have nn : (Ty.put 0 b n).liftAt 0 = Ty.put 0 b n := by
    apply Stream.liftClosed
    exact closeType o on
  simp [Algebra.foldAt,under p,under v,putTy,Ty.put,ident,liftB o,shiftTerm o,shiftType o] at z
  simp only [Algebra.Law,Algebra.foldAt,atU p,atU v,nn]
  have br := Conv.betaTy r b
  have bc := Conv.betaTy c b
  exact (Conv.app (Conv.app (Conv.inst _ br) .refl) (Conv.app bc .refl)).trans
    (z.trans (.app (.app .refl (.app (.inst _ br.symm) .refl)) .refl))

end
end F17.RigidAnswer
