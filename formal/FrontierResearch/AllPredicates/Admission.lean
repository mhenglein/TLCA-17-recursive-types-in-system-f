import FrontierResearch.AllPredicates.View

namespace F17.Layered.Rows
open Pure.Model
open Paired (Trial domain unused)
open Tags (ap absD bot cb cp codes closedAp closedAbs constFin eval finAp initial Can extendAt)
open Tags.Boundary (finId)
open Diagonal (code key coded base valid)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Request (Shape Later query ask output ctor)
def Stops (R : Can → Can) (m : Tm) :=
  ∀ {d e ζ s}, Good (add (name e) (add (name d) seed)) ΓK ζ s →
    s 5 = bot → ∀ bound, ∃ u : Trial, bound ≤ u.index ∧ Fits R u ∧ Miss R m d e u ζ s

variable {m} {R : Can → Can} (test : Shape m)
include test

theorem passes (block : Stops R m) : holds (policy R (output m)) N initial seed init (output m) := by
  conv =>
    arg 6
    rw [output,input,raw,ctor,Probes.shell,lam _ _ _ _ _ _ cb cb]
  intro A o i d α U perm h₀ ch₀ ph₀ qh₀ h ch ph
  have ca : Closed (code A) := cp _
  rw [gen _ _ _ _ _ (codes.valid i) ca,lam _ _ _ _ _ _ ch₀ ch,val,val]
  have va : Both (add (name d) seed) (more α init) ΓA (push (codes.get i) Stream.Raw.empty)
      (push h₀ (push bot Stream.Raw.empty)) :=
    (((Both.mk (δ := init) start (fun _ => start)).tm (P N) cb (Tags.basic _ _ _ _) (fun _ => Tags.basic _ _ _ _)).ty i d α).tm
      (H a) ch₀ ph₀ qh₀
  have ga := (valid (base N)).pushD ca
  have ra := (ce.pushD cb).pushD ch
  refine ph _ (Tags.closedVal _ va.left.g va.left.r) (va.left.get 1 (Q a) _ test.packageType)
    (va.get 1 (Q a) _ test.packageType)
    _ (closed _ ga va.left.g ra va.left.r) ?_
  intro B o' j e β S _ f₀ cf₀ pf₀ qf₀ f cf pf g₀ cg₀ pg₀ qg₀ g cg pg l₀ cl₀ pl₀ ql₀ l cl pl
  have cB : Closed (code B) := cp _
  rw [pack,gen _ _ _ _ _ (codes.valid j) cB,lam _ _ _ _ _ _ cf₀ cf,
    lam _ _ _ _ _ _ cg₀ cg,lam _ _ _ _ _ _ cl₀ cl,val,val]
  let ξ := push (code B) (push (code A) (coded (base N)))
  let ζ := push (codes.get j) (push (codes.get i) Stream.Raw.empty)
  let ρ := push l (push g (push f (push h (push bot Stream.Raw.empty))))
  let s := push l₀ (push g₀ (push f₀ (push h₀ (push bot Stream.Raw.empty))))
  have vb : Both (add (name e) (add (name d) seed)) (more β (more α init)) ΓB ζ s :=
    (((va.ty j e β).tm (.arr a (.var 1)) cf₀ pf₀ qf₀).tm (.arr (.var 1) a) cg₀ pg₀ qg₀).tm
      (FiniteSpecialisation.Joint.L a) cl₀ pl₀ ql₀
  have gb : Valid ξ := ga.pushD cB
  have rb : Valid ρ := ((ra.pushD cf).pushD cg).pushD cl
  refine pf _ (Tags.closedVal _ vb.left.g vb.left.r) (vb.left.get 2 a _ test.contentType)
    (vb.get 2 a _ test.contentType)
    _ (closed _ gb vb.left.g rb vb.left.r) ?_
  rw [val,val,val]
  refine pl _ (Tags.closedVal _ vb.left.g vb.left.r) (vb.left.get 2 (P a) keep (FiniteSpecialisation.Check.sound rfl))
    (vb.get 2 (P a) keep (FiniteSpecialisation.Check.sound rfl))
    _ (closed _ gb vb.left.g rb vb.left.r) ?_ _ (Tags.closedVal _ vb.left.g vb.left.r)
    (vb.left.get 2 (.arr (FiniteSpecialisation.Joint.K a) a) _ test.fieldType)
    (vb.get 2 (.arr (FiniteSpecialisation.Joint.K a) a) _ test.fieldType)
    _ (closed _ gb vb.left.g rb vb.left.r) ?_
  · intro Z _ m _ _ _ _ x₀ cx₀ _ _ x cx _
    have cz : Closed (code Z) := cp _
    rw [keep,gen _ _ _ _ _ (codes.valid m) cz,lam _ _ _ _ _ _ cx₀ cx]
    simp only [val,ρ,push,run,Tags.apBot]
    exact S.base
  intro k₀ ck₀ pk₀ qk₀ k ck pk
  rw [Probes.field,lam _ _ _ _ _ _ ck₀ ck]
  have eq : Diagonal.tag N ξ = code N := by
    unfold ξ
    rw [Diagonal.envEq,Diagonal.envEq]
    have u : Diagonal.legal (Diagonal.extend B (Diagonal.extend A (base N))) := by
      rintro (_|_|u)
      · exact o'
      · exact o
      · exact Diagonal.legalBase N u
    rw [Diagonal.packed u,Diagonal.literal closedN]
  change S.holds (run (run (run k (codes.get 0) (Diagonal.tag N ξ))
    (Tags.val (Request.view m) ζ (push k₀ s)) (val (Request.view m) ξ ζ (push k ρ) (push k₀ s))) bot bot)
  rw [eq]
  have vk := vb.tm (FiniteSpecialisation.Joint.K a) ck₀ pk₀ qk₀
  have rk := rb.pushD ck
  obtain ⟨bound,above⟩ := perm.1
  obtain ⟨u,big,ok,miss⟩ := block vk.left rfl bound
  have same : ∀ X, α (u.index,X) = name d := fun X => above _ big
  obtain ⟨b,fresh⟩ := unused u.target A
  -- At index zero require bottom. At the other indices use N.
  have second := vk.get 2 (.arr N a) _ test.viewType
  refine pk N closedN 0 N child (domain u b) (allow ok _ _) _ (Tags.closedVal _ vk.left.g vk.left.r)
    (vk.left.get 2 (.arr N a) _ test.viewType)
    ?_ _ (closed _ gb vk.left.g rk vk.left.r)
    ?_ bot cb (Tags.basic _ _ _ _) (fun _ => Tags.basic _ _ _ _) bot cb (basic _ _ _ _ _)
  · intro r y cy py
    apply second r y cy
    change (child r).holds y at py
    unfold child special at py
    split at py
    · change y = bot at py
      subst y
      exact Tags.basic _ _ _ _
    exact py
  intro x₀ cx₀ px₀ extra x cx z
  have zero : Tags.tiny.holds x₀ := extra (0,Tags.tiny)
  exact images test (dB := e) (A := U) (B := S) same fresh miss gb vk rk rfl rfl ph pg pl cx₀ px₀ zero cx z

theorem noRule (block : Stops R m) {r f} (hr : Has 0 [] r (Interaction.recursion N f)) :
    ¬ Algebra.Law N (ctor m) r :=
  criterion closedN hr (fun h => h.1) (readyAt (passes test block)) (other R _) (lowerInput test.ctorType)
    (passes test block) (separatesAt test.ctorType)

end F17.Layered.Rows
