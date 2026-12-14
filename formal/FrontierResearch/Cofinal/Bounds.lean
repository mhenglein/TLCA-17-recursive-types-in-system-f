import FrontierResearch.ReplyArguments.Necessary

namespace F17.Cofinal
open Pure.Model
open Tags (ap bot cb cp codes closedAp absD eval constFin finAp closedVal closedAbs
  Can Assignment extendAt allTags point)
open Tags.Boundary (finId)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Layered (add name seed large low ΓD Good)
open Height (field node see sub)
open ReplyRange (const cc kc finConst)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

/-- Only closed members participate in the arrow clause. -/
def Small (X : Can) :=
  ∃ ys : Nat → D, (∀ n, Closed (ys n) ∧ X.holds (ys n)) ∧
    ∀ y, Closed y → X.holds y → ∃ n, sub y (ys n)

def top : D := fun _ => True
def total : Can := ⟨fun _ => True,trivial⟩
theorem topClosed : Closed top := fun _ _ _ _ => trivial
theorem smallTotal : Small total :=
  ⟨fun _ => top,fun _ => ⟨topClosed,trivial⟩,fun _ _ _ => ⟨0,fun _ _ => trivial⟩⟩

/-- A tree that includes each member of the sequence as a child. -/
def fan (y : Nat → D) : D := fun t => ∃ i, Instances.input i (y i) t

theorem fanClosed {y} (c : ∀ i, Closed (y i)) : Closed (fan y) := by
  rintro a b e ⟨i,h⟩
  exact ⟨i, Instances.inputClosed _ (c i) e h⟩

theorem atFan (y i) {x} (cx : Closed x) :
    see codes (fan y) i x = if i = 0 then bot else y (i-1) := by
  have e : see codes (fan y) i x = fun a => ∃ j, Square.obs (Instances.input j (y j)) i x a := by
    funext a
    apply propext
    constructor
    · rintro ⟨u,⟨v,⟨j,p⟩,q⟩,r⟩
      exact ⟨j,u,⟨v,p,q⟩,r⟩
    rintro ⟨j,u,⟨v,p,q⟩,r⟩
    exact ⟨u,⟨v,⟨j,p⟩,q⟩,r⟩
  rw [e]
  simp only [Instances.atInput _ _ _ cx,Fibre.Window.select]
  cases i with
  | zero => simp [bot]; rfl
  | succ i =>
    funext a
    simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_one_sub_one,Nat.succ.injEq]
    exact propext ⟨by
      rintro ⟨j,h⟩
      split at h
      · next he => rwa [he]
      · contradiction,
      fun h => ⟨i,by simpa⟩⟩

theorem escapes (y : Nat → D) (c : ∀ i, Closed (y i))
    (p : ∀ i, Diagonal.answer.holds (y i)) :
    ∃ z, Closed z ∧ Diagonal.answer.holds z ∧ ∀ i, ¬ sub z (y i) := by
  have b : Diagonal.answer.holds (node (fan y)) := by
    apply Height.build
    intro i _ x cx
    rw [atFan _ _ cx]
    split
    · exact Height.bottom
    · exact p _
  refine ⟨_,Halving.packClosed (cp _) (fanClosed c),b,?_⟩
  intro i h
  apply Height.noSelf b
  refine ⟨Height.mark _,i+1,trivial,bot,cb,?_⟩
  rw [Height.project,atFan _ _ cb,if_neg (Nat.succ_ne_zero _),Nat.add_one_sub_one]
  exact h

/-- Even one output coordinate, observed at bottom, rules out a
factorization above the identity via any small predicate. -/
theorem noCover {t : Ty} {X : Can} {f g : D} (s : Small X) (cf : Closed f) (cg : Closed g)
    (pf : ∀ x, Closed x → X.holds x → (name (large t)).holds (ap f x))
    (pg : ∀ x, Closed x → (name (large t)).holds x → X.holds (ap g x))
    (dominates : ∀ a, ap (ap f (ap g (const (point a)))) bot a) : False := by
  obtain ⟨ys,c,b⟩ := s
  obtain ⟨z,cz,pz,miss⟩ := escapes (fun i => ap (ap f (ys i)) bot)
    (fun i => closedAp (closedAp cf _) _) (fun i => pf _ (c i).1 (c i).2 bot cb (name t).base)
  have v : (name (large t)).holds (const z) := by
    intro x cx _
    rw [kc cx]
    exact pz
  obtain ⟨i,h⟩ := b _ (closedAp cg _) (pg _ (cc cz) v)
  apply miss i
  intro a ha
  have j : sub (const (point a)) (const z) := fun _ e => cz e ha
  exact ((sub.refl f).app (((sub.refl g).app j).trans h) |>.app (.refl bot)) a (dominates a)

end F17.Cofinal
