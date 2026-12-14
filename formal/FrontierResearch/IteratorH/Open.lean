import FrontierResearch.IteratorH.Base

/-! The ordinary K handler can itself be an open term at A. The
lower assignment here deliberately uses the code reserved by Refine. -/
namespace F17.Layered.IteratorH.Open
open Tm Pure.Model
open Tags (ap bot cb cp codes val)
open FiniteSpecialisation.Relative (b)

def useFirst := Tm.gen (Tm.lam (.arr a b) (Tm.lam (.arr a (.var 2)) (Tm.lam (P a)
  (app (var 4) (app (var 2) (app (inst (var 0) I) ident))))))

def term := Tm.gen (Tm.lam (.arr a b) (Tm.lam H (app (inst (var 0) b) useFirst)))

theorem typed : Has 1 [] term K := FiniteSpecialisation.Check.sound rfl

def tags := push (codes.get 1) Stream.Raw.empty
def subject := Tags.val term tags Stream.Raw.empty
theorem closed : Closed subject := Tags.closedVal _ (ce.pushD (codes.valid _)) ce

theorem ordinary (A π) : low K (add A π) subject := by
  have h : Good (add A π) [] tags Stream.Raw.empty :=
    ⟨ce.pushD (codes.valid _),ce,?_,by intro i a p; simp at p⟩
  · exact h.get _ _ _ typed
  intro i
  cases i with
  | zero => exact ⟨1,trivial,rfl⟩
  | succ => exact ⟨0,trivial,rfl⟩

theorem genAt (m ξ ρ) {x} (h : Closed x) :
    ap (Tags.val (.gen m) ξ ρ) x = Tags.val m (push x ξ) ρ :=
  Tags.eval (Tags.finVal _ (Tags.change _) (Tags.fixed _)) h

theorem useAt {i f p} (ci : Closed i) (cf : Closed f) (ch : Closed p) :
    ap (ap (ap subject i) f) p =
      ap (ap p (codes.get 1)) (Tags.val useFirst (push i tags) (push p (push f Stream.Raw.empty))) := by
  rw [subject,term,genAt _ _ _ ci,ReplyRange.arg _ _ _ _ cf,ReplyRange.arg _ _ _ _ ch]
  rfl

open Tags (closedAp eval finAp constFin closedAbs tiny)
open Tags.Boundary (finId)
open Fibre (hi)
open Cofinal (total)

def route (k) := ap (ap (ap (ap k bot) hi) bot) bot
def reply := Tags.absD route
def gate (i : D) : D := fun t => i (Tags.token 0) ∧ reply t
def payload := Tags.absD gate

theorem routeFin : Tags.Fin route :=
  finAp (finAp (finAp (finAp finId (constFin _)) (constFin _)) (constFin _)) (constFin _)
theorem rc : Closed reply :=
  closedAbs routeFin fun _ c => closedAp (closedAp (closedAp (closedAp c _) _) _) _
theorem gf : Tags.Fin gate := by
  intro i a v
  obtain ⟨u,g,f⟩ := finId i _ v.1
  exact ⟨u,g,fun y h => ⟨f y h,v.2⟩⟩
theorem pc : Closed payload :=
  closedAbs gf fun _ _ _ _ e t => ⟨t.1,rc e t.2⟩

theorem response (i) : ap payload (codes.get i) = if i = 1 then reply else bot := by
  rw [payload,eval gf (codes.valid _)]
  funext a
  split
  · next k => subst i; exact propext ⟨fun v => v.2,fun v => ⟨Ent.refl,v⟩⟩
  · next k => exact propext ⟨fun v => k (Tags.privateToken v.1),fun u => False.elim u⟩

theorem passes {k A π} (c : Closed k) (p : low S (add A (add total π)) k) :
    A.holds (ap reply k) := by
  rw [reply,eval routeFin c]
  exact p 0 trivial tiny hi (cp _) (by intro _ _ _; trivial)
    bot cb (Tags.basic _ _ _ _) bot cb (Tags.basic _ _ _ _)

theorem primary (μ) : low H (add total μ) payload := by
  intro i _ X k c p
  rw [response]
  split
  · exact passes c p
  rw [Tags.apBot]
  exact X.base

theorem refined (μ ν) : Refine.holds 0 H (add total μ) (add tiny ν) payload := by
  intro i X Y h k c p _
  rw [response]
  split
  · next a => rw [h a] at p; exact passes c p
  rw [Tags.apBot]
  exact Y.base

theorem fires : ap (ap (ap subject bot) Joins.identity) payload = hi := by
  have ck : Closed (Tags.val useFirst (push bot tags)
      (push payload (push Joins.identity Stream.Raw.empty))) :=
    Tags.closedVal _ ((ce.pushD (codes.valid _)).pushD cb) ((ce.pushD Joins.ci).pushD pc)
  rw [useAt cb Joins.ci pc,response,if_pos rfl,reply,eval routeFin ck,route,useFirst,
    genAt _ _ _ cb,ReplyRange.arg _ _ _ _ (show Closed hi from cp _),
    ReplyRange.arg _ _ _ _ cb,ReplyRange.arg _ _ _ _ cb]
  simp only [Tags.val,push,Tags.apBot]
  rw [Fibre.hiAp cb,Joins.identity,eval finId (show Closed hi from cp _)]

theorem fails (μ ν) : ¬ Refine.holds 0 K (add total μ) (add tiny ν) subject := by
  intro h
  have v : ap (ap (ap subject bot) Joins.identity) payload = bot :=
    h 0 total tiny (by intro n; contradiction) Joins.identity Joins.ci
      (by intro _ _ _; trivial) (by
        intro y cy _ q
        rw [Joins.identity,eval finId cy]
        exact q)
      payload pc (primary _) (refined _ _)
  rw [fires] at v
  exact (show bot .ground from v ▸ (show hi .ground from Ent.refl))

end F17.Layered.IteratorH.Open
