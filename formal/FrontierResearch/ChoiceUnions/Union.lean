import FrontierResearch.ChoiceUnions.Shapes

/-! Unions of two menus act covariantly on the outer
choice and contravariantly on the handler choice. A payload
may test several tokens at once. -/
namespace F17.ChoiceUnions
open SwappedModels (add front next head tail)
open ExactResources (Web Bag bag single listRep Pred Value Env tag val table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB
  fits fitsOne fitsEmpty provides present supports presentSupports provided offer presented offerSupport)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open TraceRelabeling (forest Node leaf Jty Y nextNode skip ask require)

variable {w : Web} {R A B : Type} [Cost R]

def extendsBy (m n : Policy w) := ∀ L P, m.permits L P → n.permits L P

def covers (m n : Policy w) :=
  ∀ L P, n.permits L P → ∃ Q, m.permits L Q ∧ ∀ i x, P i x → Q i x

structure Combines (m n z : Policy w) : Prop where
  left : extendsBy m z
  right : extendsBy n z
  split : ∀ L P, z.permits L P → m.permits L P ∨ n.permits L P
  first : covers m z
  second : covers n z

theorem payloadKept {m n : Policy w} (c : covers m n) (i X) :
    fromHere i (payload m X) (payload n X) := by
  intro j _ p h L P a d
  obtain ⟨Q,v,b⟩ := c L P a
  exact variance (P := Q) (P' := P) (fun k _ => b k) (same j X) j (here _) _ (h L Q v d)

theorem bigger {m n : Policy w} (a : extendsBy m n) (c : covers m n) (i U A) :
    fromHere i (handler n U A) (handler m U A) := by
  intro j e p h L P v d
  exact variance (same i _) (variance (same i _) (variance (payloadKept c i P) (same i A)))
    _ e _ (h L P (a _ _ v) d)

theorem merge {m n z : Policy w} (s : Combines m n z) (U i p)
    (l : layer m U i p) (r : layer n U i p) : layer z U i p := by
  intro L A v d
  rcases s.split L A v with e|e
  · exact variance (bigger s.left s.first i U A) (same i A) i (here _) _ (l L A e d)
  exact variance (bigger s.right s.second i U A) (same i A) i (here _) _ (r L A e d)

def reflects (m n : Policy w) :=
  ∀ L P, n.permits L P → ∃ Q, m.permits L Q ∧ ∀ i, P (some i) = Q (some i)

theorem fitsIff {P Q : Pred A} (h : ∀ x, P x ↔ Q x) (k) : fits P k ↔ fits Q k :=
  ⟨included (fun x => (h x).mp),included (fun x => (h x).mpr)⟩

theorem atTip {m n : Policy w} (l : reflects m n) (r : reflects n m)
    (t : Ty) (i : Tip) {σ τ : Assignment w} (a : ∀ j, σ j (some i) = τ j (some i)) (p) :
    interp m t σ (some i) p ↔ interp n t τ (some i) p := by
  induction t generalizing σ τ p with
  | var j => rw [interp,interp,a]
  | arr s t ih jh =>
    rw [interp,interp]
    constructor
    · intro h j e b
      rw [last e] at b ⊢
      exact (jh a _).mp (h _ (here _) ((fitsIff (ih a) _).mpr b))
    intro h j e b
    rw [last e] at b ⊢
    exact (jh a _).mpr (h _ (here _) ((fitsIff (ih a) _).mp b))
  | all t h =>
    constructor
    · intro b L P e k
      obtain ⟨Q,o,f⟩ := l L P e
      have j : ∀ u, front Q σ u (some i) = front P τ u (some i) := by
        rintro (_|u)
        · exact (f i).symm
        exact a u
      exact (h j _).mp (b _ _ o k)
    intro b L P e k
    obtain ⟨Q,o,f⟩ := r L P e
    have j : ∀ u, front P σ u (some i) = front Q τ u (some i) := by
      rintro (_|u)
      · exact f i
      exact a u
    exact (h j _).mpr (b _ _ o k)

theorem laterSame {m n : Policy w} (l : reflects m n) (r : reflects n m)
    (P i p) : layer m P (some i) p ↔ layer n P (some i) p := by
  have h := atTip l r (T Y) i (σ := front P (init w)) (τ := front P (init w)) (fun _ => rfl) p
  rw [unfoldT,unfoldT] at h
  exact h

end F17.ChoiceUnions
