import FrontierResearch.Growth.Step

namespace F17.Growth
open Pure.Model
open F17.Stream hiding code
open Diagonal
open Tags (ap bot cb token cp closedAp eval)
open Joins (identity ci)
open Tags.Boundary (finId)

def call (n c r) := ap (ap (raw n r) (code (other n))) (step n (start n c))

theorem self {n c r} (o : n.ok 0) (h : Algebra.Law n c r) :
    ap (call n c r) (start n c) = advance n (start n c) (code n) identity (call n c r) := by
  let w := start n c
  let g := step n w
  let t := code (other n)
  let ξ := push t (coded (base n))
  let ρ := push bot (push g Raw.empty)
  have vg : Closed g := stepClosed n w
  have ct : Closed t := cp _
  have e := sound h ((valid (base n)).pushD ct) ((Raw.valid.pushD vg).pushD cb)
  have lift (m) : val (Algebra.under m) ξ ρ = raw n m := by
    unfold Algebra.under raw ξ ρ
    rw [← insert_zero,← insert_zero,← insert_zero,upTm,upTm,upTy]
  have fr : val (Algebra.foldAt r) ξ ρ = call n c r := by
    simp only [Algebra.foldAt,val,lift]; rfl
  have tn : tag (n.liftAt 0) ξ = code n := by
    rw [show ξ = insert 0 t (coded (base n)) from (insert_zero _ _).symm,tagUp,
      packed (legalBase _),literal o]
  have idEq : val (.inst ident (n.liftAt 0)) ξ ρ = identity := by
    rw [val,tn]
    exact Tags.eval (Tags.constFin identity) (cp _)
  have cr : Closed (call n c r) := closedAp (closedAp (closedRaw _ _) _) _
  change ap (val (Algebra.foldAt r) ξ ρ) (ap (val (Algebra.under c) ξ ρ) bot) =
    ap (ap (ap (ap g (tag (n.liftAt 0) ξ)) (val (.inst ident (n.liftAt 0)) ξ ρ))
      (val (Algebra.foldAt r) ξ ρ)) bot at e
  rw [fr,lift,tn,idEq,runStep n w (show Closed (code n) from cp _) ci cr cb] at e
  exact e

theorem guardId (d) : guard identity d := by
  intro i _
  rw [identity,eval finId (probeClosed _ none)]
  exact succeeds _ _

theorem unbounded {n c r} (o : n.ok 0) (h : Algebra.Law n c r) :
    ¬ bounded (ap (call n c r) (start n c)) := by
  have all (d) : ap (call n c r) (start n c) (token d) := by
    induction d with
    | zero => rw [self o h];exact .inl Ent.refl
    | succ d ih => rw [self o h];exact .inr ⟨d,⟨Ent.refl,guardId d,ih⟩,Ent.refl⟩
  rintro ⟨b,e⟩
  exact e b (Nat.le_refl _) (all _)

end F17.Growth
