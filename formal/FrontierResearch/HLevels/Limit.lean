import FrontierResearch.HLevels.Mixed

/-! Directed closure gives all least fixed points of operations
preserving these trees, including a nonempty self-reference. -/
namespace F17.HLevels.Mixed
open Pure.Model Diagonal
open Tags (ap absD bot cb eval constFin finAp closedAbs closedAp)
open Tags.Boundary (finId)
open LimitChoices.Iteration (M wrap)
open CarrierAmplification (request)
open Height (sub)

def approx (f : D → D) : Nat → D
  | 0 => bot
  | n+1 => f (approx f n)

def least (f) := union (approx f)

theorem increasing {f} (g : Tags.Fin f) : directed (approx f) := by
  have inc (n) : sub (approx f n) (approx f (n+1)) := by
    induction n with
    | zero => exact fun _ e => False.elim e
    | succ _ ih => exact fun _ h => g.mono ih h
  have le (n m) (h : n ≤ m) : sub (approx f n) (approx f m) := by
    induction h with
    | refl => exact .refl _
    | step _ ih => exact ih.trans (inc _)
  exact ⟨⟨0⟩,fun i j => ⟨max i j,le _ _ (Nat.le_max_left _ _),le _ _ (Nat.le_max_right _ _)⟩⟩

theorem equation {f} (g : Tags.Fin f) : f (least f) = least f := by
  apply Eq.trans (continuous (increasing g) g)
  funext a
  apply propext
  constructor
  · rintro ⟨i,e⟩
    exact ⟨i+1,e⟩
  rintro ⟨_|i,e⟩
  · exact False.elim e
  exact ⟨i,e⟩

theorem minimal {f} (g : Tags.Fin f) {y} (h : sub (f y) y) : sub (least f) y := by
  have u (n) : sub (approx f n) y := by
    induction n with
    | zero => exact fun _ e => False.elim e
    | succ _ ih => exact fun a e => h a (g.mono ih e)
  rintro a ⟨n,t⟩
  exact u n a t

theorem tree {f} (g : Tags.Fin f) (c : ∀ x, Tree x → Tree (f x)) : Tree (least f) := by
  apply Tree.limit _ (increasing g)
  intro n
  induction n with
  | zero => exact .bottom
  | succ _ ih => exact c _ ih

def reply (x : D) := absD fun _ => x
def ask (x) := request I (reply x) bot
def node (x) := ap (raw I wrap) (ask x)
def loop := least node

theorem finite : Tags.Fin node := by
  apply finAp (constFin _)
  have v : Tags.Fin reply := fun x a => finId x (cod a)
  intro x a
  exact finAp (finAp (finAp (constFin _) v) (constFin _)) (constFin _) x (cod (cod a))

theorem replies {x} (h : Tree x) : Closed (reply x) ∧ ∀ y, Closed y → Tree (ap (reply x) y) := by
  refine ⟨closedAbs (constFin _) (fun _ _ => (validTree h).1),?_⟩
  intro y c
  rwa [reply,eval (constFin _) c]

theorem loopTree : Tree loop :=
  tree finite fun _ h => Tree.node _ _ _ (replies h).1 cb (replies h).2

theorem readLoop : ap (raw I out) loop = ask loop :=
  (congrArg (ap (raw I out)) (equation finite).symm).trans
    (recover I (replies loopTree).1 cb (replies loopTree).2)

theorem notEmpty {x} (c : Closed x) : ap (raw I wrap) x ≠ bot := by
  intro h
  have v : Closed Fibre.hi := Tags.cp _
  have e := LimitChoices.Iteration.equationAt c Diagonal.validVV v
  change ap (ap (ap (raw I wrap) x) (code vv)) Fibre.hi = _ at e
  rw [h,Tags.apBot,Tags.apBot,Fibre.hiAp (show Closed (code M) from Tags.cp _),
    Fibre.hiAp (LimitChoices.Iteration.callClosed _ _),Fibre.hiAp c] at e
  exact (show bot .ground from e.symm ▸ (show Fibre.hi .ground from Ent.refl))

theorem nontrivial : loop ≠ bot :=
  fun h => notEmpty (CarrierAmplification.closedRequest _ _ _) ((equation finite).trans h)

end F17.HLevels.Mixed
