import FrontierResearch.BooleanPairing.Head.Policy
import FrontierResearch.BooleanPairing.Head.Reader

namespace F17.BooleanPairing.Head
open Pure.Model Diagonal Unsafe.Example
open Tags (ap bot cb cp closedAp eval initial tiny)
open Tm
open FiniteSpecialisation (a)

set_option maxRecDepth 6000

theorem two {w j σ} {X : Tags.Can} (p : holds (V w) (J a) σ j)
    (k : Pure.Model.D) (ck : Closed k) (e : ap k bot = bot)
    (u : ap k (pulse left) = bot ∨ ap k (pulse right) = bot)
    (h : σ 0 = X) :
    X.holds (ap (ap (ap j (code T)) k) bot) := by
  have aux (i) (v : i = left ∨ i = right) (d : ap k (pulse i) = bot) :
      X.holds (ap (ap (ap j (code T)) k) bot) := by
    let q := extra tiny (pulse i)
    have b : V w T q := by
      apply atT
      rcases v with rfl|rfl
      · exact .inr (.inl (.inr rfl))
      · exact .inr (.inr (.inr rfl))
    subst X
    refine p T ok q b k ck ?_ bot cb q.base
    intro x _ r
    rcases r with r|r
    · change x = bot at r
      rw [r,e]
      exact (σ 0).base
    · rw [r,d]
      exact (σ 0).base
  exact u.elim (aux left (.inl rfl)) (aux right (.inr rfl))

def cont (k : Tm) := lam T (app (inst (var 0) a) k)

theorem blind (k : Tm) (ξ ρ : Env) (t) (e : ξ 0 = code t) (v) (cv : Closed v)
    (d : ap v (code t) = bot) : ap (val (cont k) ξ ρ) v = bot := by
  rw [cont,val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cv]
  simp only [val,a,tag,push,e,d,Tags.apBot]

theorem passes (k : Tm) (w) :
    holds (V w) T initial (start T (shell (hole k))) := by
  unfold shell
  rw [Unsafe.startLam]
  intro A o P _ h ch ph
  have ca : Closed (code A) := cp _
  rw [val,eval (finVal _ (Tags.change _) (Tags.fixed _)) ca,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) ch,val,val]
  have vr := (F17.Stream.Raw.valid.pushD cb).pushD ch
  have vt := (valid (base T)).pushD ca
  refine ph _ (closedVal _ vt vr) ?_
  intro X ox R _ f cf pf g cg _ j cj pj b cB _
  have cx : Closed (code X) := cp _
  unfold package
  rw [val,eval (finVal _ (Tags.change _) (Tags.fixed _)) cx,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cf,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cg,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cj,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cB,val,val]
  let ξ := push (code X) (push (code A) (coded (base T)))
  let ρ := push b (push j (push g (push f (push h (push bot F17.Stream.Raw.empty)))))
  have vρ : Valid ρ := (((vr.pushD cf).pushD cg).pushD cj).pushD cB
  have vξ : Valid ξ := vt.pushD cx
  refine pf _ (closedVal _ vξ vρ) ?_
  have eq : tag T ξ = code T := by
    unfold ξ
    rw [envEq,envEq]
    have l : legal (extend X (extend A (base T))) := by
      rintro (_|_|i)
      · exact ox
      · exact o
      · exact legalBase T i
    rw [packed l,literal ok]
  change R.holds (ap (ap (ap j (tag T ξ)) (val (cont k) ξ ρ)) (ap bot b))
  rw [eq,Tags.apBot]
  refine two pj _ (closedVal _ vξ vρ) (blind k ξ ρ X rfl bot cb (Tags.apBot _)) ?_ rfl
  by_cases d : X = left
  · exact .inr (blind _ _ _ X rfl _ (closedPulse _) (miss (by rw [d]; decide)))
  exact .inl (blind _ _ _ X rfl _ (closedPulse _) (miss d))

end F17.BooleanPairing.Head
