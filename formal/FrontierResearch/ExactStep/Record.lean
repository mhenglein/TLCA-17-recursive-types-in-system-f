import FrontierResearch.Joins.Criterion
import FrontierResearch.ProperSubtree.Policy

/-! A semantic step records exactly the four arguments of an open call.
It performs no comparison, finite or otherwise. -/
namespace F17.ExactStep
open Pure.Model Diagonal
open Tags (ap absD bot cb cp closedAp closedAbs constFin eval)
open Tags.Boundary (finId)
open Halving (pack packFin packClosed readPack)
open Joins (identity ci)

def record (t j u p : D) := pack (pack t j) (pack u p)
def step := absD fun t => absD fun j => absD fun u => absD (record t j u)

theorem finite {t j u p : D → D} (a : Tags.Fin t) (b : Tags.Fin j)
    (c : Tags.Fin u) (d : Tags.Fin p) :
    Tags.Fin (fun x => record (t x) (j x) (u x) (p x)) :=
  packFin (packFin a b) (packFin c d)

theorem first : Tags.Fin (fun t => absD fun j => absD fun u => absD (record t j u)) :=
  fun x a => finite finId (constFin _) (constFin _) (constFin _) x (cod (cod (cod a)))

theorem second t : Tags.Fin (fun j => absD fun u => absD (record t j u)) :=
  fun x a => finite (constFin t) finId (constFin _) (constFin _) x (cod (cod a))

theorem third t j : Tags.Fin (fun u => absD (record t j u)) :=
  fun x a => finite (constFin t) (constFin j) finId (constFin _) x (cod a)

theorem fourth t j u : Tags.Fin (record t j u) :=
  finite (constFin t) (constFin j) (constFin u) finId

theorem closedStep : Closed step := by
  apply closedAbs first
  intro t ct
  apply closedAbs (second _)
  intro j cj
  apply closedAbs (third _ _)
  intro u cu
  exact closedAbs (fourth _ _ _) (fun _ cp' => packClosed (packClosed ct cj) (packClosed cu cp'))

theorem run {t j u p} (a : Closed t) (b : Closed j) (c : Closed u) (d : Closed p) :
    ap (ap (ap (ap step t) j) u) p = record t j u p := by
  rw [step,eval first a,eval (second _) b,eval (third _ _) c,eval (fourth _ _ _) d]

theorem unpack {x y z w} (e : pack x y = pack z w) : x = z ∧ y = w := by
  have a := congrArg (fun q => Square.obs q 1 bot) e
  have b := congrArg (fun q => Square.obs q 2 bot) e
  simp only [readPack _ _ _ cb, if_true, show (2:Nat) ≠ 1 by decide, if_false] at a b
  exact ⟨a,b⟩

theorem fields {t j u p t' j' u' p'} (e : record t j u p = record t' j' u' p') :
    t = t' ∧ j = j' ∧ u = u' ∧ p = p' := by
  obtain ⟨h,k⟩ := unpack e
  exact ⟨(unpack h).1,(unpack h).2,unpack k⟩

theorem present (n j u p) : record (code n) j u p ≠ bot := by
  intro e
  have a := congrArg (fun q => Square.obs (Square.obs q 1 bot) 1 bot) e
  simp only [record, readPack _ _ _ cb, if_true] at a
  have b : code n = bot := by simpa only [Square.obs,Tags.apBot] using a
  exact (show bot (key n) from b ▸ (show code n (key n) from Ent.refl))

def call (n r) := ap (ap (raw n r) (code (other n))) step
def output (n r p) := record (code n) identity (call n r) p

theorem equation {n c r} (o : n.ok 0) (law : Algebra.Law n c r) {p} (h : Closed p) :
    ap (call n r) (ap (raw n c) p) = output n r p := by
  let ξ := push (code (other n)) (coded (base n))
  let ρ := push p (push step Stream.Raw.empty)
  have ct : Closed (code (other n)) := cp _
  have e := sound law ((valid (base n)).pushD ct) ((Stream.Raw.valid.pushD closedStep).pushD h)
  have lift (m) : val (Algebra.under m) ξ ρ = raw n m := by
    unfold Algebra.under raw ξ ρ
    rw [← insert_zero,← insert_zero,← insert_zero,upTm,upTm,upTy]
  have fr : val (Algebra.foldAt r) ξ ρ = call n r := by
    simp only [Algebra.foldAt,val,lift]; rfl
  have tn : tag (n.liftAt 0) ξ = code n := by
    rw [show ξ = insert 0 (code (other n)) (coded (base n)) from (insert_zero _ _).symm,
      tagUp,packed (legalBase _),literal o]
  have idEq : val (.inst ident (n.liftAt 0)) ξ ρ = identity := by
    rw [val,tn]
    exact eval (constFin identity) (cp _)
  have cr : Closed (call n r) := closedAp (closedAp (closedRaw _ _) _) _
  change ap (val (Algebra.foldAt r) ξ ρ) (ap (val (Algebra.under c) ξ ρ) p) =
    ap (ap (ap (ap step (tag (n.liftAt 0) ξ)) (val (.inst ident (n.liftAt 0)) ξ ρ))
      (val (Algebra.foldAt r) ξ ρ)) p at e
  rw [fr,lift,tn,idEq,run (show Closed (code n) from cp _) ci cr h] at e
  exact e

end F17.ExactStep
