import FrontierResearch.FiniteSpecialisation.Descent
import FrontierResearch.BooleanPairing.Head.Law

/-! A finite list of identity tests at a rigid carrier. Then the joint
quantified reader, including a variant with two different child views. -/
namespace F17.FiniteWatch
open Diagonal ProperSubtree Pure.Model
open Tags (ap cb cp bot tiny finAp constFin initial eval)
open BooleanPairing.Head (pulse miss lit lights closedPulse)
open Joins (Observation identity)

def observe (l : List Ty) : Observation where
  test j := ∀ i ∈ l, lit i (ap j (pulse i))
  finite := by
    intro f p x
    exact Joins.every l (fun i y => lit i (ap (f y) (pulse i)))
      (fun i => finAp (finAp (finAp p (constFin (pulse i))) (constFin (code i)))
        (constFin bot) x .ground)

theorem signals (l) : (observe l).test identity := by
  intro i _
  rw [identity,eval Tags.Boundary.finId (closedPulse _)]
  exact lights i

def V (n : Ty) (l : List Ty) (w : D) : Policy :=
  fun t q => t = n → q.holds w ∨ ∃ i ∈ l, q.holds (pulse i)

theorem complete {n l w} (o : n.ok 0) (r : rigid n)
    (p : holds (V n l w) n initial w) : accepts (V n l w) (V n l w) := by
  intro τ σ legalτ h t e
  by_cases v : ∃ j, t = Ty.var j
  · obtain ⟨j,rfl⟩ := v
    exact h j e
  rw [r t ⟨v,τ,legalτ,e⟩]
  left
  change holds (V n l w) n σ w
  rw [fixed o _ _ initial]
  exact p

def form (h : Ty) := Ty.all (.arr h (.var 0))

theorem separates {h l w} (a : ∀ i ∈ l, Ty.ok 0 i ∧ i ≠ form h) :
    (observe l).separates (V (form h) l w) (form h) w := by
  intro q b j _ test m
  rcases b rfl with z|⟨i,u,z⟩
  · exact z
  obtain ⟨o,d⟩ := a i u
  have e : ap (ap (ap j (pulse i)) (code i)) bot = bot :=
    m _ (closedPulse i) z i o tiny (fun t => False.elim (d t)) bot cb (basic _ _ _)
  have signal := test i u
  rw [lit,e] at signal
  exact False.elim signal

/-- Necessary for the full law at each finite list of other closed types. -/
theorem fails {h c r f l}
    (o : (form h).ok 0) (u : rigid (form h))
    (a : ∀ i ∈ l, Ty.ok 0 i ∧ i ≠ form h)
    (hr : Has 0 [] r (Interaction.recursion (form h) f))
    (law : Algebra.Law (form h) c r) :
    ¬ holds (V (form h) l (start (form h) c)) (form h) initial (start (form h) c) := by
  intro p
  have avail : ∀ q, V (form h) l (start (form h) c) (other (form h)) q :=
    fun _ e => False.elim ((differs _).2 e)
  exact (observe l).criterion o (avail _) p
    (ProperSubtree.typed (complete o u p) (avail tiny) hr)
    (signals l) (separates a) law

end F17.FiniteWatch

namespace F17.FiniteSpecialisation.Joint.Probes
open Pure.Model Diagonal Tm FiniteWatch
open Tags (ap cb cp closedAp eval bot tiny initial)
open BooleanPairing.Head (pulse miss closedPulse)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def tests := [FiniteSelectors.sel 0,FiniteSelectors.sel 1,FiniteSelectors.sel 2]

theorem allowed : ∀ i ∈ tests, Ty.ok 0 i ∧ i ≠ N := by
  intro i u
  simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl|rfl|rfl
  · exact ⟨(FiniteSelectors.shape 0).1,by decide⟩
  · exact ⟨(FiniteSelectors.shape 1).1,by decide⟩
  · exact ⟨(FiniteSelectors.shape 2).1,by decide⟩

theorem spare (A B : Ty) : ∃ i ∈ tests, A ≠ i ∧ B ≠ i := by
  by_cases e : A = FiniteSelectors.sel 0
  · subst A
    by_cases d : B = FiniteSelectors.sel 1
    · exact ⟨FiniteSelectors.sel 2,by simp [tests],by decide,by rw [d]; decide⟩
    exact ⟨FiniteSelectors.sel 1,by simp [tests],by decide,d⟩
  by_cases d : B = FiniteSelectors.sel 0
  · subst B
    by_cases j : A = FiniteSelectors.sel 1
    · exact ⟨FiniteSelectors.sel 2,by simp [tests],by rw [j]; decide,by decide⟩
    exact ⟨FiniteSelectors.sel 1,by simp [tests],j,by decide⟩
  exact ⟨FiniteSelectors.sel 0,by simp [tests],e,d⟩

-- Under k,l,g,f,h,p and types B,A. A handler can use the child again.
def single (u : Tm) := lam N (app (var 3) (app (inst (var 0) (.var 1)) u))
def dual (s t : Tm) := lam N
  (app (app (var 2) (gen (lam a (app (inst (var 1) (.var 1)) s))))
    (lam (K a) (app (var 4) (app (inst (var 1) (.var 1)) t))))
def field (v : Tm) := lam (K a) (app (app (inst (var 0) N) v) (var 5))
def shell (v : Tm) := lam (P N) (gen (lam (H a) (app (var 0) (pack a
  (app (var 2) (app (app (var 0) keep) (field v)))))))

theorem original : shell (single (var 5)) = make := rfl

-- q,z,n,k,l,g,f,h,p and types Z,B,A. The nested handler also uses n.
def inner := lam (Q (.var 1)) (app (var 5) (app (inst (var 2) (.var 2)) (var 7)))
def second := shell (dual inner (var 6))
def read2 := app decode (app second (var 0))
def lhs2 := app foldI (app second (var 0))
theorem typed2 : Has 0 [] second (.arr (P N) N) := Check.sound rfl
theorem open2 : Has 0 [P N] read2 (P N) ∧ Has 1 [P N,K a] lhs2 a ∧
    Has 1 [P N,K a] rhs a := ⟨Check.sound rfl,Check.sound rfl,Check.sound rfl⟩
theorem split2 : Conv read2 (var 0) := by
  apply Conv.trans _ ((expandN (var 0)).property)
  exact (Check.norm 40 read2).property
theorem iterate2 : Conv lhs2 rhs := by
  apply Conv.trans (Check.norm 40 lhs2).property
  exact (Check.norm 40 rhs).property.symm

def unitTy := Ty.all (.arr a a)
def follow := gen (lam (.arr a (.var 1)) (lam (P a)
    (app (var 1) (app (inst (var 0) unitTy) (gen (lam a (var 0)))))))
def control := gen (lam (F17.RAlg N a) (lam N (app (app (inst runI a) follow) (var 0))))
theorem inhabited : Has 0 [] control (RType N) := Check.sound rfl

inductive Shape : Tm → Prop
  | one (u) : Shape (single u)
  | two (s t) : Shape (dual s t)

/-- Once both type applications vanish, the selected handler terms are irrelevant. -/
theorem images {w σ v} (hv : Shape v) (ξ ρ : Env)
    (t : Valid ξ) (r : Valid ρ)
    (g : (σ 0).holds (ap (ρ 2) bot))
    (l : holds (V N tests w) (L a) σ (ρ 1))
    {x} (cx : Closed x) (b : ap x (ξ 0) = bot) (d : ap x (ξ 1) = bot) :
    (σ 0).holds (ap (val v ξ ρ) x) := by
  cases hv with
  | one u =>
    rw [single,val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cx]
    simp only [val,tag,push,d,Tags.apBot]
    exact g
  | two u z =>
    rw [dual,val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cx,val,val,val]
    refine l _ (closedVal _ t (r.pushD cx)) ?_ _ (closedVal _ t (r.pushD cx)) ?_
    · intro Z _ _ _ y cy _
      have cz : Closed (code Z) := cp _
      rw [val,eval (finVal _ (Tags.change _) (Tags.fixed _)) cz,
        val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cy]
      simp only [val,tag,push,b,Tags.apBot]
      exact (σ 0).base
    intro k ck _
    rw [val,eval (finVal _ (Tags.fixed _) (Tags.change _)) ck]
    simp only [val,tag,push,d,Tags.apBot]
    exact g

theorem step {w σ v k} (hv : Shape v) (hk : holds (V N tests w) (K a) σ k)
    (ξ ρ : Env) (t : Valid ξ) (r : Valid ρ) {A B} (ea : ξ 1 = code A) (eb : ξ 0 = code B)
    (g : (σ 0).holds (ap (ρ 2) bot)) (l : holds (V N tests w) (L a) σ (ρ 1)) :
    (σ 0).holds (ap (ap (ap k (code N)) (val v ξ ρ)) bot) := by
  obtain ⟨i,u,d,b⟩ := spare A B
  let q := extra tiny (pulse i)
  have ok : V N tests w N q := fun _ => .inr ⟨i,u,.inr rfl⟩
  refine hk N closedN q ok _ (closedVal v t r) ?_ bot cb (basic _ _ _)
  intro x cx p
  apply images hv ξ ρ t r g l cx
  · rw [eb]
    change x = bot ∨ x = pulse i at p
    rcases p with rfl|rfl
    · exact Tags.apBot _
    · exact miss b
  rw [ea]
  change x = bot ∨ x = pulse i at p
  rcases p with rfl|rfl
  · exact Tags.apBot _
  · exact miss d

theorem passes {v} (hv : Shape v) (w) : holds (V N tests w) N initial (start N (shell v)) := by
  unfold shell
  rw [BooleanPairing.Unsafe.startLam]
  intro A o P _ h ch ph
  have ca : Closed (code A) := cp _
  rw [val,eval (finVal _ (Tags.change _) (Tags.fixed _)) ca,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) ch,val,val]
  have vr := (F17.Stream.Raw.valid.pushD cb).pushD ch
  have vt := (valid (base N)).pushD ca
  refine ph _ (closedVal _ vt vr) ?_
  intro X ox S _ f cf pf g cg pg l cl pl
  have cx : Closed (code X) := cp _
  unfold pack
  rw [val,eval (finVal _ (Tags.change _) (Tags.fixed _)) cx,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cf,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cg,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cl,val,val]
  let ξ := push (code X) (push (code A) (coded (base N)))
  let ρ := push l (push g (push f (push h (push bot F17.Stream.Raw.empty))))
  have vρ : Valid ρ := ((vr.pushD cf).pushD cg).pushD cl
  have vξ : Valid ξ := vt.pushD cx
  refine pf _ (closedVal _ vξ vρ) ?_
  rw [val,val,val]
  refine pl _ (closedVal _ vξ vρ) ?_ _ (closedVal _ vξ vρ) ?_
  · intro Z _ _ _ b cb' _
    have cz : Closed (code Z) := cp _
    rw [keep,val,eval (finVal _ (Tags.change _) (Tags.fixed _)) cz,
      val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cb']
    simp only [val,ρ,push,Tags.apBot]
    exact S.base
  intro k ck pk
  rw [field,val,eval (finVal _ (Tags.fixed _) (Tags.change _)) ck]
  have eq : tag N ξ = code N := by
    unfold ξ
    rw [envEq,envEq]
    have l : legal (extend X (extend A (base N))) := by
      rintro (_|_|i)
      · exact ox
      · exact o
      · exact legalBase N i
    rw [packed l,literal closedN]
  change S.holds (ap (ap (ap k (tag N ξ)) (val v ξ (push k ρ))) bot)
  rw [eq]
  exact step hv pk ξ (push k ρ) vξ (vρ.pushD ck) (A := A) (B := X) rfl rfl (pg bot cb P.base) pl

theorem sameStart {v c r f} (hv : Shape v) (e : start N c = start N (shell v))
    (hr : Has 0 [] r (Interaction.recursion N f)) : ¬ Algebra.Law N c r := by
  intro law
  apply FiniteWatch.fails (h := H a) closedN rigidN allowed hr law
  change holds (V N tests (start N c)) N initial (start N c)
  rw [e]
  exact passes hv _

theorem noRule {v r} (hv : Shape v) (hr : Has 0 [] r (RType N)) :
    ¬ Algebra.Law N (shell v) r := sameStart (f := P a) hv rfl hr

theorem noJoint {r} (hr : Has 0 [] r (RType N)) : ¬ Algebra.Law N make r :=
  noRule (.one (var 5)) hr

theorem noSecond {r} (hr : Has 0 [] r (RType N)) : ¬ Algebra.Law N second r :=
  noRule (.two inner (var 6)) hr

theorem separation :
    Has 0 [] second (.arr (P N) N) ∧ Has 0 [] decode (.arr N (P N)) ∧
    Has 0 [] runI (.all (.arr (K a) (.arr N a))) ∧
    Conv read2 (var 0) ∧ Conv lhs2 rhs ∧ Has 0 [] control (RType N) ∧
    ∀ r, Has 0 [] r (RType N) → ¬ Algebra.Law N make r ∧ ¬ Algebra.Law N second r :=
  ⟨typed2,types.2.1,types.2.2,split2,iterate2,inhabited,fun _ r => ⟨noJoint r,noSecond r⟩⟩

end F17.FiniteSpecialisation.Joint.Probes
