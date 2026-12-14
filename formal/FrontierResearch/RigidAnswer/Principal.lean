import FrontierResearch.RigidAnswer.Bounds

/-! Read token bounds back as predicates on closed graphs. Only
the uniform-binder fragment is asserted for unrestricted choices. -/
namespace F17.RigidAnswer.Bounds
open Pure.Model Diagonal
open Tags (Can Assignment ap bot cb cp closedAp extendAt initial)
open Instances (uniform)

def within (B : D) : Can := ⟨fun x => ∀ a, x a → B a,fun _ e => e.elim⟩

def policy (L : List Ty) : Policy := fun i q =>
  i ∈ L → ∀ x, Closed x → (q.holds x ↔ (within (bound L i)).holds x)

def represents (ξ : Env) (σ : Assignment) :=
  ∀ j x, Closed x → ((σ j).holds x ↔ (within (ξ j)).holds x)

theorem extendRep {ξ σ} (h : represents ξ σ) {P q}
    (v : ∀ x, Closed x → (Can.holds q x ↔ (within P).holds x)) :
    represents (push P ξ) (extendAt 0 q σ) := by
  intro j
  cases j with
  | zero => exact v
  | succ j => exact h j

theorem allowed (L i Z) : policy L i (within (pick L (bound L) i Z)) := by
  intro m x _
  rw [pick,if_pos m]

theorem project {f : D} {u : Tok} (c : Closed f) (m : f u)
    {X} (s : Fits X (dom u)) : ap f X (cod u) :=
  ⟨dom u,c (Ent.arrow (a := u) (b := .arr (dom u) (cod u)) (fun x h => ⟨x,h,.refl⟩) .refl) m,s⟩

theorem meaning {L : List Ty} {t} (p : uniform t) {ξ σ} (v : Valid ξ) (h : represents ξ σ)
    {x} (cx : Closed x) :
    holds (policy L) t σ x ↔ (within (read L (bound L) t ξ)).holds x := by
  induction t generalizing ξ σ x with
  | var i => exact h i x cx
  | arr a b l r =>
    have d := good (closed L) L a v
    constructor
    · intro y u m s
      have k := y _ d ((l p.1 v h d).mpr (fun _ z => z))
      exact (r p.2 v h (closedAp cx _)).mp k _ (project cx m s)
    · intro y g cg j
      have k := (l p.1 v h cg).mp j
      apply (r p.2 v h (closedAp cx g)).mpr
      rintro u ⟨us,m,s⟩
      exact y _ m (fun a z => k a (s a z))
  | all b ih =>
    constructor
    · intro y u m i o s Z c
      have k := y i o _ (allowed L i Z)
      have w : Closed (pick L (bound L) i Z) := by
        unfold pick; split
        · exact closed _ _
        exact c
      exact (ih p.2 (v.pushD w) (extendRep h (q := within _) (fun _ _ => Iff.rfl))
        (closedAp cx _)).mp k _ (project cx m s)
    · intro y i o q u
      have k (Z : D) (z : Closed Z) (d : Can)
          (l : ∀ f, Closed f → (d.holds f ↔ (within (pick L (bound L) i Z)).holds f)) :
          holds (policy L) b (extendAt 0 d σ) (ap x (code i)) := by
        have w : Closed (pick L (bound L) i Z) := by
          unfold pick; split
          · exact closed _ _
          exact z
        apply (ih p.2 (v.pushD w) (extendRep h l) (closedAp cx _)).mpr
        rintro a ⟨us,m,s⟩
        exact y _ m i o s Z z
      by_cases m : i ∈ L
      · apply k bot cb
        rw [pick,if_pos m]
        exact u m
      rcases p.1 with pos|neg
      · have y0 : sub (within bot) q := by
          intro f g
          have e : f = bot := funext fun a => propext ⟨g a,fun h => h.elim⟩
          rw [e]
          exact q.base
        apply (vary y0 b σ 0 _).1 pos
        apply k bot cb
        rw [pick,if_neg m]
        exact fun _ _ => Iff.rfl
      have y1 : sub q (within Fibre.hi) := fun _ _ a _ => Square.greatest a
      apply (vary y1 b σ 0 _).2 neg
      apply k _ (show Closed Fibre.hi from cp _)
      rw [pick,if_neg m]
      exact fun _ _ => Iff.rfl

theorem exactAt {t} (p : uniform t) (L) {x} (cx : Closed x) :
    holds (policy L) t initial x ↔ (within (bound L t)).holds x := by
  have base : represents (fun _ => bot) initial := by
    intro j z _
    change z = bot ↔ ∀ a, z a → bot a
    exact ⟨by rintro rfl; exact fun _ v => v,fun u => funext fun a =>
      propext ⟨u a,fun h => h.elim⟩⟩
  have eq : read L (bound L) t (fun _ => bot) = bound L t := congrFun (equation L).symm t
  rw [meaning p (fun _ => cb) base cx,eq]

end F17.RigidAnswer.Bounds
