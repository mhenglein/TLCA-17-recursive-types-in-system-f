import FrontierResearch.PairedProbes.Record

namespace F17.Layered.Paired
open Pure.Model
open Tags (ap absD bot cb cp codes closedAp closedAbs constFin eval finAp initial Can extendAt)
open Tags.Boundary (finId)
open Diagonal (code key coded base valid)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- The lower domain for trials at the iterator field. -/
def quiet := Ty.all a

def Silent (n : D) := ∀ i, ap n (codes.get i) = bot

theorem silentOf {n} (h : (name quiet).holds n) : Silent n :=
  fun i => h i trivial Tags.tiny

theorem atCarrier {n} (h : Silent n) (π) : low N π n := by
  intro i _ X
  rw [h i]
  exact Tags.basic _ _ _ _

/-- A single policy, independent of which trial is selected at k[N].
The graph test never has to decide whether its arguments are equal. -/
def policy (v : D) : Policy := fun t i d q =>
  (i ≠ 0 → (∃ b, t = mark d b) ∧ ∀ w x, x ≠ w → q.holds (pair w x)) ∧
  (t = N → (name d = name N ∧ q.holds v) ∨ ∃ (u : Trial) (b : Nat), q.holds (u.probe b))

def domain (u : Trial) (b : Nat) := Diagonal.extra Tags.tiny (u.probe b)

theorem allow (v u b) : policy v N 0 quiet (domain u b) :=
  ⟨fun e => (e rfl).elim,fun _ => .inr ⟨u,b,.inr rfl⟩⟩

theorem other (v q) : policy v (Diagonal.other N) 0 (.var 0) q :=
  ⟨fun e => (e rfl).elim,fun e => False.elim ((Diagonal.differs N).2 e)⟩

theorem privateCase (v) (u : Trial) (b) :
    policy v (mark u.target b) (u.index+1) u.target apart :=
  ⟨fun _ => ⟨⟨b,rfl⟩,fun _ _ ne => accepted.mpr ne⟩,by intro e; contradiction⟩

theorem outside (v) (u : Trial) (b) :
    ¬ holds (policy v) N initial seed (u.probe b) := by
  intro h
  have bad := h _ (stampOk _) _ _ _ (privateCase v u b)
    _ u.legal u.passes bot cb (basic _ _ _ _)
  rw [Trial.picks,if_pos ⟨rfl,rfl⟩,reportAt u.legal cb] at bad
  exact accepted.mp bad rfl

theorem separatesAt {m t} (p : Has 0 [] m (.arr t N)) :
    separates (policy (input N m)) N m := by
  intro i d q h sub
  rcases h.2 rfl with ⟨e,b⟩ | ⟨u,k,r⟩
  · rw [e]
    exact ⟨lowerInput p,b⟩
  exact False.elim (outside _ u k (sub _ (u.closed k) r))

theorem readyAt {x} (pass : holds (policy x) N initial seed x) : ready (policy x) := by
  intro τ σ π l v t u
  obtain ⟨d,e⟩ := describe v t
  refine ⟨d,e,fun h => (h rfl).elim,?_⟩
  intro eq
  have et := rigidN t ⟨u,τ,l,eq⟩
  subst t
  refine .inl ⟨e.trans (lowFixed v),?_⟩
  change holds (policy x) N σ π x
  rw [fixed closedN (policy x) σ π initial seed]
  exact pass

/-- The only exceptional response is a hit at the selected positive
tag, with the prescribed lower description. -/
theorem respond {u : Trial} {b x m d i t q ξ ζ ρ s π}
    (perm : policy x t i d q) (g : Valid ξ) (v : Good (add (name d) π) ΓD ζ s) (r : Valid ρ)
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
    obtain ⟨⟨c,eq⟩,ok⟩ := perm.1 (hit.1.symm ▸ Nat.succ_ne_zero _)
    rw [reportAt (Tags.closedVal _ v.g v.r) (closed _ g v.g r v.r)]
    exact ok _ _ (ne hit.1 (distinct (eq.symm.trans hit.2)).1)
  simp only [run,Tags.apBot]
  exact q.base

end F17.Layered.Paired
