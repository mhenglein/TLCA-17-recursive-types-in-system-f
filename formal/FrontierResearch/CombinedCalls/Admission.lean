import FrontierResearch.CombinedCalls.View

namespace F17.Layered.CombinedCalls
open Pure.Model
open Tags (Can Assignment codes ap bot cb cp initial)
open Diagonal (Assign legal code coded base valid)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open F17.Layered.Rows

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Family
open Paired (domain)
open Diagonal (envEq)
variable {m} (p : Expr m (.var 3))
include p

theorem passes : Rows.holds (Rows.policy id (output m)) N initial seed init (output m) := by
  conv =>
    arg 6
    rw [output,input,raw,ctor,Probes.shell,lam _ _ _ _ _ _ cb cb]
  intro A o i d α U perm h₀ ch₀ ph₀ qh₀ h ch ph
  have ca : Closed (code A) := cp _
  rw [gen _ _ _ _ _ (codes.valid i) ca,envEq,lam _ _ _ _ _ _ ch₀ ch,val,val]
  have vp := (Context.startAt (output m)).tm (P N) cb (Tags.basic _ _ _ _)
    (fun _ => Tags.basic _ _ _ _) cb (Rows.basic _ _ _ _ _)
  have va := (vp.ty o perm).tm (H a) ch₀ ph₀ qh₀ ch ph
  have ga := valid (Diagonal.extend A (base N))
  refine ph _ (Tags.closedVal _ va.lower.left.g va.lower.left.r)
    (va.lower.left.get 1 (Q a) _ (packageType p)) (va.lower.get 1 (Q a) _ (packageType p))
    _ (closed _ ga va.lower.left.g va.valid va.lower.left.r) ?_
  intro B o' j e β S permB f₀ cf₀ pf₀ qf₀ f cf pf g₀ cg₀ pg₀ qg₀ g cg pg l₀ cl₀ pl₀ ql₀ l cl pl
  have cB : Closed (code B) := cp _
  rw [pack,gen _ _ _ _ _ (codes.valid j) cB,envEq,lam _ _ _ _ _ _ cf₀ cf,
    lam _ _ _ _ _ _ cg₀ cg,lam _ _ _ _ _ _ cl₀ cl,val,val]
  let τ := Diagonal.extend B (Diagonal.extend A (base N))
  let ζ := push (codes.get j) (push (codes.get i) Stream.Raw.empty)
  let ρ := push l (push g (push f (push h (push bot Stream.Raw.empty))))
  let s := push l₀ (push g₀ (push f₀ (push h₀ (push bot Stream.Raw.empty))))
  have vb := (((va.ty o' permB).tm (.arr a (.var 1)) cf₀ pf₀ qf₀ cf pf).tm
    (.arr (.var 1) a) cg₀ pg₀ qg₀ cg pg).tm (FiniteSpecialisation.Joint.L a) cl₀ pl₀ ql₀ cl pl
  have gb := valid τ
  refine pf _ (Tags.closedVal _ vb.lower.left.g vb.lower.left.r) (vb.lower.left.get 2 a _ (contentType p))
    (vb.lower.get 2 a _ (contentType p))
    _ (closed _ gb vb.lower.left.g vb.valid vb.lower.left.r) ?_
  rw [val,val,val]
  refine pl _ (Tags.closedVal _ vb.lower.left.g vb.lower.left.r) (vb.lower.left.get 2 (P a) keep (FiniteSpecialisation.Check.sound rfl))
    (vb.lower.get 2 (P a) keep (FiniteSpecialisation.Check.sound rfl))
    _ (closed _ gb vb.lower.left.g vb.valid vb.lower.left.r) ?_ _ (Tags.closedVal _ vb.lower.left.g vb.lower.left.r)
    (vb.lower.left.get 2 (.arr (FiniteSpecialisation.Joint.K a) a) _ (fieldType p))
    (vb.lower.get 2 (.arr (FiniteSpecialisation.Joint.K a) a) _ (fieldType p))
    _ (closed _ gb vb.lower.left.g vb.valid vb.lower.left.r) ?_
  · intro Z _ m _ _ _ _ x₀ cx₀ _ _ x cx _
    have cz : Closed (code Z) := cp _
    rw [keep,gen _ _ _ _ _ (codes.valid m) cz,lam _ _ _ _ _ _ cx₀ cx]
    simp only [val,push,run,Tags.apBot]
    exact S.base
  intro k₀ ck₀ pk₀ qk₀ k ck pk
  rw [Probes.field,lam _ _ _ _ _ _ ck₀ ck]
  have vk := vb.tm (FiniteSpecialisation.Joint.K a) ck₀ pk₀ qk₀ ck pk
  have eq : Diagonal.tag N (coded τ) = code N := by
    rw [Diagonal.packed vk.legal,Diagonal.literal closedN]
  change S.holds (run (run (run k (codes.get 0) (Diagonal.tag N (coded τ)))
    (Tags.val (view m) ζ (push k₀ s)) (val (view m) (coded τ) ζ (push k ρ) (push k₀ s))) bot bot)
  rw [eq]
  -- One index for all calls. Only the two earlier tags need to be avoided.
  obtain ⟨bound,above⟩ := perm.1
  let r := bound + i + j
  have same : α (r+1,Cofinal.total) = name d := above _ (by dsimp [r]; omega)
  have second := vk.lower.get 2 (.arr N a) _ (viewType p)
  refine pk N closedN 0 N Rows.child (domain (trial r) 0) (Rows.allow (fits r) _ _)
    _ (Tags.closedVal _ vk.lower.left.g vk.lower.left.r)
    (vk.lower.left.get 2 (.arr N a) _ (viewType p))
    ?_ _ (closed _ gb vk.lower.left.g vk.valid vk.lower.left.r)
    ?_ bot cb (Tags.basic _ _ _ _) (fun _ => Tags.basic _ _ _ _) bot cb (Rows.basic _ _ _ _ _)
  · intro row y cy py
    apply second row y cy
    change (Rows.child row).holds y at py
    unfold Rows.child special at py
    split at py
    · change y = bot at py
      subst y
      exact Tags.basic _ _ _ _
    exact py
  intro x₀ cx₀ px₀ extra x cx z
  have zero : x₀ = bot := extra (0,Tags.tiny)
  subst x₀
  exact images p (j := r) (i := i) vk rfl same
    (earlier (i := j) (by unfold r; omega)) rfl (by unfold r; omega) cx z

theorem exclusion {r} (hr : Has 0 [] r (RType N)) : ¬ Algebra.Law N (ctor m) r :=
  Rows.criterion (f := P a) closedN hr (fun h => h.1) (Rows.readyAt (passes p)) (Rows.other id _)
    (lowerInput (ctorType p)) (passes p) (Rows.separatesAt (ctorType p))

end Family

theorem twoExcluded {r} (hr : Has 0 [] r (RType N)) : ¬ Algebra.Law N make r :=
  Family.exclusion two hr

end F17.Layered.CombinedCalls
