import FrontierResearch.SwappedModels.Operators

/-! A handler at the private choice is legal exactly when every
passing top graph of the original type is accepted there. -/
namespace F17.SwappedModels
open Pure.Model
open Tags (ap bot cb cp codes closedAp absD eval constFin closedAbs finAp Can)
open Tags.Boundary (finId)

open FiniteSpecialisation.Relative (T a)
abbrev step (t : Ty) := RAlg (t.liftAt 0) a
abbrev J (n W t) := top n W t init

def contains (n W t) (Q : Can) := ∀ z, Closed z → J n W t z → Q.holds z

def first (t : Ty) := Ty.arr a ((t.liftAt 0).liftAt 0)

theorem firstUse {n W t A X j}
    (p : pass n W (first t) (front X (front A init)) j) :
    J n W t (use n j) := by
  have v := applyAt p vz (allZero _ _ _ _)
  unfold pass front at v
  rw [weaken,weaken] at v
  exact root v

theorem give {n W t z} (A X) (h : J n W t z) :
    pass n W (first t) (front X (front A init)) (fill zero n (const n z)) := by
  apply isolated
  intro x cx _
  rw [constAt _ _ cx]
  rw [front,weakTop,weakTop]
  exact h

theorem detects (n W t) (A : Tree) :
    top n W (step t) (front A init) (handler n) ↔ contains n W t (A []) := by
  constructor
  · intro h z c p
    have v := h zero base vz (any _ _ _)
      _ (fillValid vz n (constClosed _ c)) (give A base p)
      zero vz (allZero _ _ _ _) zero vz (allZero _ _ _ _)
    change (A []).holds (run n (handler n) zero (fill zero n (const n z)) zero zero) at v
    rw [action _ vz (fillValid vz n (constClosed _ c)) vz vz,use,
      show fill zero n (const n z) n = const n z by simp [fill],constAt _ _ vz] at v
    exact v
  intro h x X cx _ j cj pj r cr _ p cp' _
  change (A []).holds (run n (handler n) x j r p)
  rw [action _ cx cj cr cp']
  exact h _ (feedClosed (cj n) _ _) (firstUse (t := t) pj)

def side (W : Plan) (b : Bool) := sub [b] W
def child (A : Tree) (b : Bool) := sub [b] A

theorem leftRight {n W t σ x} (b : Bool) (h : pass (n+1) W t σ x) :
    pass n (side W b) t (view [b] σ) x := lower h (p := [b]) (by simp)

theorem together {n W t σ x} (h : top (n+1) W t σ (x (n+1)))
    (k : ∀ b, pass n (side W b) t (view [b] σ) x) : pass (n+1) W t σ x := by
  rintro (_|⟨b,p⟩) l
  · exact h
  have v := k b p (by simp at l; omega)
  simp only [interp,build,side,viewView,subSub,List.singleton_append] at v
  simpa [interp,build] using v

theorem sideHandler {n W t A k} (u : pass (n+1) W (step t) (front A init) k)
    (e : k n = handler n) (b) : contains n (side W b) t (A [b]) := by
  have h := root (leftRight b u)
  rw [e,front,viewAdd,viewInit] at h
  exact (detects _ _ _ _).mp h

theorem bothHandlers {n W t A} (h : ∀ b, contains n (side W b) t (A [b])) :
    pass (n+1) W (step t) (front A init) (fill zero n (handler n)) := by
  apply together
  · rw [show fill zero n (handler n) (n+1) = bot by simp [fill,zero]]
    exact Can.base _
  intro b
  rw [front,viewAdd,viewInit]
  exact isolated ((detects _ _ _ _).mpr (h b))


def withoutGraph {z : D} (h : z ≠ bot) : Can := ⟨fun y => y ≠ z,h.symm⟩
def pair (q : Can) (f : Bool → Can) : Tree
  | [] => q
  | [b] => f b
  | _ => total

def branch (n : Nat) (R : Bool → Plan) (Q : Bool → Can) : Plan
  | [] => pair (withoutGraph (handlerLive n)) Q
  | b :: p => R b p

theorem sideBranch (n R Q b) : side (branch n R Q) b = R b := rfl

theorem observe (n t R Q) :
    J (n+1) (branch n R Q) (T t) (probe n) ↔ ¬ ∀ b, contains n (R b) t (Q b) := by
  constructor
  · intro h v
    let W := branch n R Q
    have a : ∀ b, contains n (side W b) t (W [] [b]) := v
    have e := h (lit (n+1)) _ (litValid _) (yes _ W) _ (fillValid vz n (handlerClosed n))
      (bothHandlers (A := W []) a)
    rw [opens _ (litValid _) (fun _ _ => rfl) (fillValid vz n (handlerClosed n)),
      show fill zero n (handler n) n = handler n by simp [fill]] at e
    exact e rfl
  intro b x A c g k ck h
  rcases g with s|⟨s,rfl⟩
  · rw [shuts _ c s]
    exact Can.base _
  rw [opens _ c s ck]
  exact fun e => b (sideHandler h e)

theorem amplifies {t e d} (p : Embeds 0 (T t) t e d) (n R Q) :
    J (n+1) (branch n R Q) t (mapTerm e (fill zero (n+1) (probe n)) (n+1)) ↔
    ¬ ∀ b, contains n (R b) t (Q b) :=
  (liftTest p (probeClosed n) _ _).trans (observe n t R Q)

end F17.SwappedModels
