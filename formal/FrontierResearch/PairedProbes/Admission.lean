import FrontierResearch.PairedProbes.View

namespace F17.Layered.Paired
open Pure.Model
open Tags (ap absD bot cb cp codes closedAp closedAbs constFin eval finAp initial Can extendAt)
open Tags.Boundary (finId)
open Diagonal (code key coded base valid)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Request (Shape Later query ask output ctor)
def Stops (m : Tm) :=
  ∀ {d e ζ s}, Good (add (name e) (add (name d) seed)) ΓK ζ s →
    s 5 = bot → ∃ u, Miss m d e u ζ s

variable {m} (test : Shape m)
include test

theorem passes (block : Stops m) : holds (policy (output m)) N initial seed (output m) := by
  conv =>
    arg 5
    rw [output,input,raw,ctor,Probes.shell,lam _ _ _ _ _ _ cb cb]
  intro A o i d U _ h₀ ch₀ ph₀ h ch ph
  have ca : Closed (code A) := cp _
  rw [gen _ _ _ _ _ (codes.valid i) ca,lam _ _ _ _ _ _ ch₀ ch,val,val]
  have va : Good (add (name d) seed) ΓA (push (codes.get i) Stream.Raw.empty)
      (push h₀ (push bot Stream.Raw.empty)) :=
    ((start.tm (P N) cb (Tags.basic _ _ _ _)).ty i d).tm (H a) ch₀ ph₀
  have ga := (valid (base N)).pushD ca
  have ra := (ce.pushD cb).pushD ch
  refine ph _ (Tags.closedVal _ va.g va.r) (va.get 1 (Q a) _ test.packageType)
    _ (closed _ ga va.g ra va.r) ?_
  intro B o' j e S _ f₀ cf₀ pf₀ f cf pf g₀ cg₀ pg₀ g cg pg l₀ cl₀ pl₀ l cl pl
  have cB : Closed (code B) := cp _
  rw [pack,gen _ _ _ _ _ (codes.valid j) cB,lam _ _ _ _ _ _ cf₀ cf,
    lam _ _ _ _ _ _ cg₀ cg,lam _ _ _ _ _ _ cl₀ cl,val,val]
  let ξ := push (code B) (push (code A) (coded (base N)))
  let ζ := push (codes.get j) (push (codes.get i) Stream.Raw.empty)
  let ρ := push l (push g (push f (push h (push bot Stream.Raw.empty))))
  let s := push l₀ (push g₀ (push f₀ (push h₀ (push bot Stream.Raw.empty))))
  have vb : Good (add (name e) (add (name d) seed)) ΓB ζ s :=
    (((va.ty j e).tm (.arr a (.var 1)) cf₀ pf₀).tm (.arr (.var 1) a) cg₀ pg₀).tm
      (FiniteSpecialisation.Joint.L a) cl₀ pl₀
  have gb : Valid ξ := ga.pushD cB
  have rb : Valid ρ := ((ra.pushD cf).pushD cg).pushD cl
  refine pf _ (Tags.closedVal _ vb.g vb.r) (vb.get 2 a _ test.contentType)
    _ (closed _ gb vb.g rb vb.r) ?_
  rw [val,val,val]
  refine pl _ (Tags.closedVal _ vb.g vb.r) (vb.get 2 (P a) keep (FiniteSpecialisation.Check.sound rfl))
    _ (closed _ gb vb.g rb vb.r) ?_ _ (Tags.closedVal _ vb.g vb.r)
    (vb.get 2 (.arr (FiniteSpecialisation.Joint.K a) a) _ test.fieldType)
    _ (closed _ gb vb.g rb vb.r) ?_
  · intro Z _ m _ _ _ x₀ cx₀ _ x cx _
    have cz : Closed (code Z) := cp _
    rw [keep,gen _ _ _ _ _ (codes.valid m) cz,lam _ _ _ _ _ _ cx₀ cx]
    simp only [val,ρ,push,run,Tags.apBot]
    exact S.base
  intro k₀ ck₀ pk₀ k ck pk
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
  have vk := vb.tm (FiniteSpecialisation.Joint.K a) ck₀ pk₀
  have rk := rb.pushD ck
  obtain ⟨u,miss⟩ := block vk rfl
  obtain ⟨b,fresh⟩ := unused u.target A
  have lowerView := vk.get 2 (.arr N a) _ test.viewType
  refine pk N closedN 0 quiet (domain u b) (allow _ _ _) _ (Tags.closedVal _ vk.g vk.r)
    (fun y cy py => lowerView _ cy (atCarrier (silentOf py) _)) _ (closed _ gb vk.g rk vk.r)
    ?_ bot cb (Tags.basic _ _ _ _) bot cb (basic _ _ _ _)
  intro x₀ cx₀ px₀ x cx z
  exact images test (dB := e) (A := U) (B := S) fresh miss gb vk rk rfl rfl ph pg pl cx₀ px₀ cx z

theorem noRule (block : Stops m) {r f} (hr : Has 0 [] r (Interaction.recursion N f)) :
    ¬ Algebra.Law N (ctor m) r :=
  criterion closedN hr (readyAt (passes test block)) (other _) (lowerInput test.ctorType)
    (passes test block) (separatesAt test.ctorType)

end F17.Layered.Paired
