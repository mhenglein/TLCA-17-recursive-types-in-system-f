import FrontierResearch.FamilyTraces.Stack

/-! Add one coordinate from the forest. The original tokens have no freshness or separation obligations. -/
namespace F17.FamilyTraces
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports)
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
variable {ι : Type} {A B R : ι → Type} [∀ i, Cost (R i)] {w : ι → Web}

open TraceRelabeling (forest leaf Node)
noncomputable section

def widen (w : ι → Web) : Option ι → Web
  | none => forest
  | some i => w i

def more (p : Terms w) (x : Node) : Terms (widen w)
  | none => x
  | some i => p i

def name (p : Names w) (x : Nat) : Names (widen w)
  | none => x
  | some i => p i

def extend (w : ι → Web) (f : ∀ i, (w i).D → (w i).D) (g : Node → Node) :
    ∀ i, (widen w i).D → (widen w i).D
  | none => g
  | some i => f i

open Classical in
def pad (s r : Row w) : Row (widen w) :=
  ⟨name r.k (if r = s then 1 else 2),name r.u 2,more r.x (leaf 0),more r.y (leaf 1)⟩

theorem padded (s r : Row w) : legal none (0 : Nat) (pad s s) (pad s r) := by
  classical
  by_cases a : r = s
  · subst r
    simp only [legal,pad,if_true,name]
    exact ⟨(by decide : (1 : Nat) ≠ 0),(by decide : (2 : Nat) ≠ 0),fun _ => trivial⟩
  simp only [legal,pad,if_neg a,if_true,name]
  refine ⟨(by decide : (2 : Nat) ≠ 0),(by decide : (2 : Nat) ≠ 0),fun b => False.elim ?_⟩
  exact (by decide : (2 : Nat) ≠ 1) (congrFun b none)

def forget (p : Terms (widen w)) : Terms w := fun i => p (some i)

theorem project {b n t} {x z : Terms (widen w)} (h : Visit (widen w) x b n t z) :
    Visit w (forget x) b n t (forget z) := by
  induction h with
  | hit => exact .hit
  | @arg p q _ _ _ _ d _ k => exact .arg (q := forget q) (fun i => d (some i)) k
  | ret _ k => exact .ret k
  | body _ k => exact .body k

theorem restrictSite {b t} {s : Row w} {p : Terms (widen w)}
    (h : Site (widen w) (pin _ (pad s s).k)
      (fun a z => Visit _ (pad s s).x false 0 a z ∧ Visit _ (pad s s).y true 0 a z) b t p) :
    Site w (pin w s.k)
      (fun a z => Visit w s.x false 0 a z ∧ Visit w s.y true 0 a z) b t (forget p) := by
  induction h with
  | found a k => exact .found (fun i => a (some i)) ⟨project k.1,project k.2⟩
  | @arg p q _ _ _ d _ k => exact .arg (q := forget q) (fun i => d (some i)) k
  | ret _ k => exact .ret k
  | body _ k => exact .body k

theorem shrink (f : ∀ i, (w i).D → (w i).D) (g) (p : Terms w) (z) (s : Row w) (l) :
    forget (stack (widen w) (extend w f g) (more p z) (l.map (pad s))) =
      stack w f p l := by
  induction l with
  | nil => rfl
  | cons r l h =>
    change (fun i => f i (layer r (forget
      (stack (widen w) (extend w f g) (more p z) (l.map (pad s)))) i)) = _
    rw [h]
    rfl

end

end F17.FamilyTraces
