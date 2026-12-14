import FrontierResearch.AllPredicates.Criterion

namespace F17.Layered.Rows
open Pure.Model
open Paired (Trial mark pair apart accepted domain reportAt distinct)
open Tags (ap absD bot cb cp codes closedAp closedAbs constFin eval finAp initial Can extendAt)
open Tags.Boundary (finId)
open Diagonal (code key coded base valid)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Every row with the chosen index sees its own test predicate.
All other indices keep the named interpretation. -/
def special (p : Can) (j : Nat) (R : Can → Can) : Column :=
  fun r => if r.1 = j then R r.2 else p

theorem eventual (p j R) : Eventually p (special p j R) :=
  ⟨j+1,fun _ e => if_neg (by omega)⟩

def child := special (name N) 0 (fun _ => Tags.tiny)
def Fits (R : Can → Can) (u : Trial) :=
  ∀ X, low (H a) (add (R X) seed) u.wanted

def policy (R : Can → Can) (v : D) : Policy := fun t i d e q =>
  Eventually (name d) e ∧
  (∀ j, i = j+1 → (∃ b, t = mark d b) ∧ e = special (name d) j R ∧
    ∀ w x, x ≠ w → q.holds (pair w x)) ∧
  (t = N → (name d = name N ∧ e = uniform (name N) ∧ q.holds v) ∨
    ∃ (u : Trial) (b : Nat), Fits R u ∧ q.holds (u.probe b))

variable {R : Can → Can}
theorem allow {u} (ok : Fits R u) (v b) : policy R v N 0 N child (domain u b) :=
  ⟨eventual _ _ _,fun _ e => by contradiction,fun _ => .inr ⟨u,b,ok,.inr rfl⟩⟩

theorem other (R v q) : policy R v (Diagonal.other N) 0 (.var 0) (uniform (name (.var 0))) q :=
  ⟨⟨0,fun _ _ => rfl⟩,fun _ e => by contradiction,fun e => False.elim ((Diagonal.differs N).2 e)⟩

theorem privateCase (R v) (u : Trial) (b) :
    policy R v (mark u.target b) (u.index+1) u.target (special (name u.target) u.index R) apart := by
  refine ⟨eventual _ _ _,?_,by intro e; contradiction⟩
  intro i e
  cases e
  exact ⟨⟨b,rfl⟩,rfl,fun _ _ ne => accepted.mpr ne⟩

theorem outside {u} (ok : Fits R u) (v b) :
    ¬ holds (policy R v) N initial seed init (u.probe b) := by
  intro h
  have extra : test (H a) (more (special (name u.target) u.index R) init) u.wanted := by
    intro r
    change low (H a) (add (special (name u.target) u.index R r) seed) u.wanted
    unfold special
    split
    · exact ok _
    exact u.passes
  have bad := h _ (stampOk _) _ _ _ _ (privateCase R v u b)
    _ u.legal u.passes extra bot cb (basic _ _ _ _ _)
  rw [Trial.picks,if_pos ⟨rfl,rfl⟩,reportAt u.legal cb] at bad
  exact accepted.mp bad rfl

theorem separatesAt {m t} (p : Has 0 [] m (.arr t N)) :
    separates (policy R (input N m)) N m := by
  intro i d e q h sub
  rcases h.2.2 rfl with ⟨eq,eq',b⟩ | ⟨u,k,w,r⟩
  · rw [eq,eq']
    exact ⟨lowerInput p,fun _ => lowerInput p,b⟩
  exact False.elim (outside w _ k (sub _ (u.closed k) r))

theorem readyAt {x} (pass : holds (policy R x) N initial seed init x) :
    ready (policy R x) := by
  intro τ σ π δ l v ev t u
  obtain ⟨d,e⟩ := describe v t
  obtain ⟨i,h⟩ := ev
  refine ⟨d,e,⟨i,?_⟩,fun _ f => by contradiction,?_⟩
  · intro r b
    rw [e,interp,h r b]
  intro eq
  have et := rigidN t ⟨u,τ,l,eq⟩
  subst t
  exact .inl ⟨e.trans (lowFixed v),rfl,pass⟩

/-- The only exceptional response is a hit at the selected positive
tag, with the prescribed lower description. -/
theorem respond {u : Trial} {b x m d i t e q ξ ζ ρ s π}
    (perm : policy R x t i d e q) (g : Valid ξ) (v : Good (add (name d) π) ΓD ζ s) (r : Valid ρ)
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
    obtain ⟨⟨c,eq⟩,_,ok⟩ := perm.2.1 _ hit.1
    rw [reportAt (Tags.closedVal _ v.g v.r) (closed _ g v.g r v.r)]
    exact ok _ _ (ne hit.1 (distinct (eq.symm.trans hit.2)).1)
  simp only [run,Tags.apBot]
  exact q.base

end F17.Layered.Rows
