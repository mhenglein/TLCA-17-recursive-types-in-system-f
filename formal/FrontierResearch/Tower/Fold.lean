import FrontierResearch.Tower.Pair

/-! A Church iterator with leaves in R. Fold has the two ordinary
computations. It has no uniqueness axiom or equation on a variable. -/
namespace F17.Tower
open Tm F17.Stream F17.Packing

variable (F : Action) (r : Ty)

def alg (x) := Ty.arr (F.obj x) x
def body := Ty.arr (.arr r (.var 0)) (.arr (alg F (.var 0)) (.var 0))
def U := Ty.all (body F r)

def leaf := lam r (gen (lam (.arr r (.var 0)) (lam (alg F (.var 0))
  (app (var 1) (var 2)))))

def fold (x l a) := lam (U F r) (app (app (inst (var 0) x) l) a)

def node := lam (F.obj (U F r)) (gen (lam (.arr r (.var 0)) (lam (alg F (.var 0))
  (app (var 0) (app (F.map (U F r) (.var 0) (fold F r (.var 0) (var 2) (var 1)))
    (var 2))))))

variable {r} (v : Ty.ok 0 r)
include v

theorem okU : Ty.ok 0 (U F r) := by
  have z : Ty.ok 1 (.var 0) := Nat.zero_lt_succ _
  exact ⟨⟨larger v,z⟩,⟨F.good z,z⟩,z⟩

theorem leafHas : Has 0 [] (leaf F r) (.arr r (U F r)) := by
  have z : Ty.ok 1 (.var 0) := Nat.zero_lt_succ _
  apply Has.lam v
  apply Has.gen
  simp only [List.map,liftClosed v]
  exact .lam ⟨larger v,z⟩ (.lam ⟨F.good z,z⟩ (.app (a := r) (.var rfl) (.var rfl)))

theorem useU {n Γ u x} (h : Has n Γ u (U F r)) (w : Ty.ok n x) :
    Has n Γ (inst u x) (.arr (.arr r x) (.arr (alg F x) x)) := by
  have d := Has.inst h w
  simpa [body,alg,Ty.put,putClosed v,F.replace] using d

theorem foldHas {x l a} (w : Ty.ok 0 x) (p : Has 0 [] l (.arr r x))
    (q : Has 0 [] a (alg F x)) : Has 0 [] (fold F r x l a) (.arr (U F r) x) :=
  .lam (okU F v) (.app (.app (useU F v (.var rfl) w) (p.append _)) (q.append _))

theorem nodeHas : Has 0 [] (node F r) (alg F (U F r)) := by
  have z : Ty.ok 1 (.var 0) := Nat.zero_lt_succ _
  have w := okU F v
  have m := F.good w
  apply Has.lam m
  apply Has.gen
  simp only [List.map,liftClosed m]
  apply Has.lam (show Ty.ok 1 (.arr r (.var 0)) from ⟨larger v,z⟩)
  apply Has.lam (show Ty.ok 1 (alg F (.var 0)) from ⟨F.good z,z⟩)
  apply Has.app (a := F.obj (.var 0)) (.var rfl)
  refine .app (.app ((F.typed (larger w) z).append _) ?_) (.var rfl)
  exact .lam (larger w) (.app (.app (useU F v (.var rfl) z) (.var rfl)) (.var rfl))

end F17.Tower
