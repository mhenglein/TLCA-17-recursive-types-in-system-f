import FrontierResearch.Layered.Typing

/-! Record the upper arguments, ignoring the lower ones. -/
namespace F17.Layered
open Pure.Model
open Tags (ap absD bot cb cp codes closedAp closedAbs constFin eval)
open Tags.Boundary (finId)
open Diagonal (coded code base other)
open Stream.Raw (empty)

def result (t j u : D) := absD (fun _ => absD (ExactStep.record t j u))
def stage (t j) := absD (fun _ => absD (result t j))
def offer (t) := absD (fun _ => absD (stage t))
def step := absD (fun _ => absD offer)

theorem fr (t j) : Tags.Fin (result t j) :=
  fun x a => ExactStep.finite (constFin t) (constFin j) finId (constFin _) x (cod (cod a))

theorem fs (t) : Tags.Fin (stage t) :=
  fun x a => ExactStep.finite (constFin t) finId (constFin _) (constFin _)
    x (cod (cod (cod (cod a))))

theorem fo : Tags.Fin offer :=
  fun x a => ExactStep.finite finId (constFin _) (constFin _) (constFin _)
    x (cod (cod (cod (cod (cod (cod a))))))

theorem cs : Closed step := by
  apply closedAbs (constFin _)
  intro _ _
  apply closedAbs fo
  intro t ct
  apply closedAbs (constFin _)
  intro _ _
  apply closedAbs (fs _)
  intro j cj
  apply closedAbs (constFin _)
  intro _ _
  apply closedAbs (fr _ _)
  intro u cu
  apply closedAbs (constFin _)
  intro _ _
  exact closedAbs (ExactStep.fourth _ _ _) (fun _ h =>
    Halving.packClosed (Halving.packClosed ct cj) (Halving.packClosed cu h))

theorem invoke {d t b j v u x p} (cd : Closed d) (ct : Closed t) (c : Closed b) (cj : Closed j)
    (cv : Closed v) (cu : Closed u) (cx : Closed x) (cp' : Closed p) :
    run (run (run (run step d t) b j) v u) x p = ExactStep.record t j u p := by
  unfold run
  rw [step,eval (constFin _) cd,eval fo ct,offer,eval (constFin _) c,eval (fs _) cj,
    stage,eval (constFin _) cv,eval (fr _ _) cu,result,eval (constFin _) cx,
    eval (ExactStep.fourth _ _ _) cp']

def identUp := absD (fun _ => Joins.identity)
theorem ci : Closed identUp := closedAbs (constFin _) (fun _ _ => Joins.ci)
theorem idAt {x y} (cx : Closed x) (cy : Closed y) : run identUp x y = y := by
  rw [run,identUp,eval (constFin _) cx,Joins.identity,eval finId cy]

def raw (n m) := val m (coded (base n)) empty empty empty
def lowerRaw (m) := Tags.val m empty empty
def input (n c) := run (raw n c) bot bot
def lowInput (c) := ap (lowerRaw c) bot
def call (n r) := run (run (raw n r) bot (code (other n))) bot step
def goal (n r) := ExactStep.record (code n) identUp (call n r) bot
def answer (n : Ty) (r : Tm) : Tags.Can :=
  ⟨fun x => x ≠ goal n r, (ExactStep.present _ _ _ _).symm⟩

theorem ce : Valid empty := Stream.Raw.valid
theorem cr (n m) : Closed (raw n m) := closed m (Diagonal.valid _) ce ce ce
theorem cl (m) : Closed (lowerRaw m) := Tags.closedVal m ce ce

theorem equation {n : Ty} {c r} (o : n.ok 0) (law : Algebra.Law n c r) :
    run (call n r) (lowInput c) (input n c) = goal n r := by
  let ξ := push (code (other n)) (coded (base n))
  let ζ := push bot empty
  let ρ := push bot (push step empty)
  let σ := push bot (push bot empty)
  have ct : Closed (code (other n)) := cp _
  have e := sound law ((Diagonal.valid (base n)).pushD ct) (ce.pushD cb)
    ((ce.pushD cs).pushD cb) ((ce.pushD cb).pushD cb)
  have up (m) : val (Algebra.under m) ξ ζ ρ σ = raw n m := by
    unfold Algebra.under raw ξ ζ ρ σ
    simp only [← insert_zero,upTm,upTy]
  have down (m) : Tags.val (Algebra.under m) ζ σ = lowerRaw m := by
    unfold Algebra.under lowerRaw ζ σ
    simp only [← insert_zero,Tags.upTm,Tags.upTy]
  have fr' : val (Algebra.foldAt r) ξ ζ ρ σ = call n r := by
    simp only [Algebra.foldAt,val,up,Tags.val]; rfl
  have tn : Diagonal.tag (n.liftAt 0) ξ = code n := by
    rw [show ξ = insert 0 (code (other n)) (coded (base n)) from (insert_zero _ _).symm,
      Diagonal.tagUp,Diagonal.packed (Diagonal.legalBase _),Diagonal.literal o]
  have ln : Tags.tag (n.liftAt 0) ζ = bot := by
    rw [show ζ = insert 0 bot empty from (insert_zero _ _).symm,Tags.tagUp]
    cases n <;> rfl
  have idEq : val (.inst ident (n.liftAt 0)) ξ ζ ρ σ = identUp := by
    rw [val,ln,tn]
    exact gen _ _ _ _ _ cb (show Closed (code n) from cp _)
  have f := Tags.closedVal (Algebra.foldAt r) (ce.pushD cb) ((ce.pushD cb).pushD cb)
  have k := Tags.closedVal (.inst ident (n.liftAt 0)) (ce.pushD cb) ((ce.pushD cb).pushD cb)
  have cc : Closed (call n r) := closedAp (closedAp (closedAp (closedAp (cr n r) _) _) _) _
  change run (val (Algebra.foldAt r) ξ ζ ρ σ) (ap (Tags.val (Algebra.under c) ζ σ) bot)
      (run (val (Algebra.under c) ξ ζ ρ σ) bot bot) =
    run (run (run (run step (Tags.tag (n.liftAt 0) ζ) (Diagonal.tag (n.liftAt 0) ξ))
      (Tags.val (.inst ident (n.liftAt 0)) ζ σ) (val (.inst ident (n.liftAt 0)) ξ ζ ρ σ))
      (Tags.val (Algebra.foldAt r) ζ σ) (val (Algebra.foldAt r) ξ ζ ρ σ)) bot bot at e
  rw [fr',up,down,ln,tn,idEq,invoke cb (show Closed (code n) from cp _) k ci f cc cb cb] at e
  exact e

end F17.Layered
