import FrontierResearch.ReplyFinite.Handler

/-! Finite observations can be chosen after seeing the lower environment.
A fresh tag attached to a closed graph package defeats any such list. -/
namespace F17.ReplyFinite
open Pure.Model
open Tags (ap bot cb cp codes closedAp absD eval constFin finAp closedVal closedAbs)
open Tags.Boundary (finId)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Layered (add name seed large low ΓD Good)
open Layered.Request
open Height (field node see)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Tags (point token supply miss)

def active := Tok.arr [] (.arr [] (.arr [] (.arr [] .ground)))
def pulse (j) := point (.arr [token j] active)

theorem off {i j} (ne : i ≠ j+1) : ap (pulse j) (codes.get i) = bot :=
  miss _ _ (codes.valid i) (fun h => ne (Tags.privateToken (h _ (by simp))))

theorem onTag (j) : branch (pulse j) bot (codes.get (j+1)) = point .ground := by
  have h : Fits (codes.get (j+1)) [token j] := by
    intro a ha
    simp at ha
    subst a
    exact Ent.refl
  rw [branch,pulse,supply _ _ (codes.valid _) h,active,
    supply _ _ Joins.ci (by simp [Fits]),supply _ _ Joins.ci (by simp [Fits]),
    supply _ _ cb (by simp [Fits]),supply _ _ cb (by simp [Fits])]

theorem separates (j) : ap handler (pulse j) ≠ ap handler bot := by
  intro e
  have eq := (applyAt (q := pulse j) (cp _) cb).symm.trans
    ((congrArg (fun z => ap z bot) e).trans (applyAt cb cb))
  have p := child (pulse j) bot (j+1) cb
  rw [eq,child _ _ _ cb,onTag] at p
  simp only [branch,Tags.apBot] at p
  have v : point .ground .ground := Ent.refl
  rw [← p] at v
  exact v

def FiniteUse (m : D) : Prop :=
  ∃ indices : List Nat, ∀ q r, Closed q → Closed r →
    (∀ i ∈ indices, ap q (codes.get i) = ap r (codes.get i)) → ap m q = ap m r

theorem unbounded : ¬ FiniteUse handler := by
  rintro ⟨indices,h⟩
  let j := indices.foldr Nat.max 0
  apply separates j
  apply h (pulse j) bot (cp _) cb
  intro i p
  have bound : i ≤ j := by
    unfold j
    clear h j
    induction indices with
    | nil => contradiction
    | cons a rest ih =>
      simp only [List.mem_cons] at p
      rcases p with rfl | p
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih p) (Nat.le_max_right _ _)
  rw [off (i := i) (j := j) (by omega),Tags.apBot]

def finiteTest {m} (h : Has 4 ΓD m (H a))
    (p : ∀ {d B Z ζ s}, Good (add (name (large d))
      (add (name Z) (add (name B) (add (name d) seed)))) ΓD ζ s →
      ζ 0 = codes.get 1 → FiniteUse (Tags.val m ζ s)) : Test m where
  sample := sample
  typed := h
  target := id
  fresh := Layered.notLarge
  different := by
    intro d B Z ζ s v hit e
    change Tags.val m ζ s = handler at e
    exact unbounded (e ▸ p v hit)

theorem exclusion {m r body} (h : Has 4 ΓD m (H a))
    (p : ∀ {d B Z ζ s}, Good (add (name (large d))
      (add (name Z) (add (name B) (add (name d) seed)))) ΓD ζ s →
      ζ 0 = codes.get 1 → FiniteUse (Tags.val m ζ s))
    (hr : Has 0 [] r (Interaction.recursion N body)) : ¬ Algebra.Law N (ctor m) r :=
  noRule (finiteTest h p) hr

end F17.ReplyFinite
