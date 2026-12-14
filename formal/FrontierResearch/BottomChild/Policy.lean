import FrontierResearch.BottomChild.Criterion

namespace F17.Layered.BottomChild
open Pure.Model
open Paired (Trial mark pair apart accepted domain reportAt distinct)
open Tags (ap absD bot cb cp codes closedAp closedAbs constFin eval finAp initial Can extendAt)
open Tags.Boundary (finId)
open Diagonal (code key coded base valid)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- A positive tag fixes both lower predicates to the original name.
At the structural code for N, the probe alternative leaves them free. -/
def policy (v : D) : Policy := fun t i d e q =>
  (i ≠ 0 → (∃ b, t = mark d b) ∧ e = name d ∧ ∀ w x, x ≠ w → q.holds (pair w x)) ∧
  (t = N → (name d = name N ∧ e = name N ∧ q.holds v) ∨
    ∃ (u : Trial) (b : Nat), q.holds (u.probe b))

theorem allow (v u b) : policy v N 0 N Tags.tiny (domain u b) :=
  ⟨fun e => (e rfl).elim,fun _ => .inr ⟨u,b,.inr rfl⟩⟩

theorem other (v q) : policy v (Diagonal.other N) 0 (.var 0) (name (.var 0)) q :=
  ⟨fun e => (e rfl).elim,fun e => False.elim ((Diagonal.differs N).2 e)⟩

theorem privateCase (v) (u : Trial) (b) :
    policy v (mark u.target b) (u.index+1) u.target (name u.target) apart :=
  ⟨fun _ => ⟨⟨b,rfl⟩,rfl,fun _ _ ne => accepted.mpr ne⟩,by intro e; contradiction⟩

theorem outside (v) (u : Trial) (b) :
    ¬ holds (policy v) N initial seed seed (u.probe b) := by
  intro h
  have bad := h _ (stampOk _) _ _ _ _ (privateCase v u b)
    _ u.legal u.passes u.passes bot cb (basic _ _ _ _ _)
  rw [Trial.picks,if_pos ⟨rfl,rfl⟩,reportAt u.legal cb] at bad
  exact accepted.mp bad rfl

theorem separatesAt {m t} (p : Has 0 [] m (.arr t N)) :
    separates (policy (input N m)) N m := by
  intro i d e q h sub
  rcases h.2 rfl with ⟨eq,eq',b⟩ | ⟨u,k,r⟩
  · rw [eq,eq']
    exact ⟨lowerInput p,lowerInput p,b⟩
  exact False.elim (outside _ u k (sub _ (u.closed k) r))

theorem readyAt {x} (pass : holds (policy x) N initial seed seed x) : ready (policy x) := by
  intro τ σ π δ l v t u
  obtain ⟨d,e⟩ := describe v t
  refine ⟨d,e,fun h => (h rfl).elim,?_⟩
  intro eq
  have et := rigidN t ⟨u,τ,l,eq⟩
  subst t
  -- Both interpretations of this particular closed N are independent
  -- of their assignments by reduction at its bound indices.
  exact .inl ⟨e.trans (lowFixed v),rfl,pass⟩

/-- The only exceptional response is a hit at the selected positive
tag, with the prescribed lower description. -/
theorem respond {u : Trial} {b x m d i t e q ξ ζ ρ s π}
    (perm : policy x t i d e q) (g : Valid ξ) (v : Good (add (name d) π) ΓD ζ s) (r : Valid ρ)
    (z : (domain u b).holds (ρ 4))
    (ne : i = u.index+1 → d = u.target → Tags.val m ζ s ≠ u.wanted) :
    q.holds (run (run (ρ 4) (codes.get i) (code t))
      (Tags.val m ζ s) (val m ξ ζ ρ s)) := by
  change ρ 4 = bot ∨ ρ 4 = u.probe b at z
  rcases z with e|e
  · simp only [e,run,Tags.apBot]; exact q.base
  rw [e,Trial.picks]
  split
  · next hit =>
    obtain ⟨⟨c,eq⟩,_,ok⟩ := perm.1 (hit.1.symm ▸ Nat.succ_ne_zero _)
    rw [reportAt (Tags.closedVal _ v.g v.r) (closed _ g v.g r v.r)]
    exact ok _ _ (ne hit.1 (distinct (eq.symm.trans hit.2)).1)
  simp only [run,Tags.apBot]
  exact q.base

end F17.Layered.BottomChild
