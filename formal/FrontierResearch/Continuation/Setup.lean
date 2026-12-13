import FrontierResearch.Markers.Reflect
import FrontierResearch.Six.Argument

/-! Two tags suffice. Tag zero admits every candidate in either arity.
The inner type is independent of the answer variable of the outer type. -/
namespace F17.Continuation
open Pure.Model F17.Stream
open Tags (ap absD eval bot cb codes closedAp closedVal)
open Positions (check σ bit)
open Six (diag holds good act)

def wrap (m : Ty) := Ty.all (.arr (.arr (m.liftAt 0) (.var 0)) (.var 0))
def slice (x : D) (i : Nat) := ap x (codes.get i)
def ident := absD (fun x => x)
def sample (x : D) (i : Nat) := ap (slice x i) ident
def step (s : Tm) (x : D) := ap (Raw.value s) x

theorem identClosed : Closed ident :=
  Tags.closedAbs Tags.Boundary.finId (fun _ h => h)
theorem identAp {x} (c : Closed x) : ap ident x = x :=
  eval Tags.Boundary.finId c
theorem sliceClosed {x} (c : Closed x) (i) : Closed (slice x i) := closedAp c _
theorem sampleClosed {x} (c : Closed x) (i) : Closed (sample x i) := closedAp (sliceClosed c i) _
theorem stepClosed (s x) : Closed (step s x) :=
  closedAp (closedVal _ Raw.valid Raw.valid) _

abbrev R := Markers.full 1
abbrev callback (m) (c : Positions.Can) := Fibre.arrow (R m) c.rel

theorem wrapTest (m x y) : R (wrap m) x y ↔
    ∀ i c, Markers.includeTag (Markers.all 1) i c →
      Fibre.arrow (callback m c) c.rel (slice x i) (slice y i) := by
  simp only [R,Markers.full,wrap,check,Positions.weaken,Positions.insertAt,
    callback,slice,Markers.test,Nat.lt_irrefl,↓reduceIte]

abbrev test (P : Six.Can → Prop) : Six.Policy :=
  fun i c => i = 0 ∨ (i = 1 ∧ P c)

theorem every {P : Six.Can → Prop} {c} {i : Nat} (h : i ≤ 1) (p : P c) : test P i c :=
  by rcases show i = 0 ∨ i = 1 by omega with e|e; exact .inl e; exact .inr ⟨e,p⟩

abbrev many (P : Six.Can → Prop) (t) := holds (test P) t Six.equality
def showAt (x : Six.Row) (i : Nat) : Six.Row := act x (diag (codes.get i))

theorem atWrap (P m x) : many P (wrap m) x ↔
    ∀ i c, test P i c → ∀ f, good f →
      (∀ u, good u → many P m u → c.holds (act f u)) →
        c.holds (act (showAt x i) f) := by
  simp only [many,wrap,holds,Six.weaken,Six.extendAt,showAt,Nat.lt_irrefl,↓reduceIte]

/-- This is diagonal membership under specified policies, with no
identification of model equality and object-language equality. -/
structure ValidAt (m : Ty) (x : D) : Prop where
  closed : Closed x
  binary : ∀ (p : Positions.Policy Nat), p.left = codes.get → p.right = codes.get →
    (∀ i c, p.allow i c → i = 0 ∨ i = 1) →
    (∀ c, p.allow 0 c) → check p m σ x x
  six : ∀ P, many P m (diag x)

theorem ValidAt.base (m) : ValidAt m bot :=
  ⟨cb,fun _ _ _ _ _ => Positions.bottom _ _ _,fun _ => Six.basic _ _ _⟩

theorem runSix {m s} (w : Has 0 [] s m) (P) : many P m (diag (Raw.value s)) :=
  Six.typing w (W := test P) (fun _ => Or.inl rfl) Raw.valid
    (ρ := fun _ => Raw.empty) (fun _ => Raw.valid)
    (fun _ => ⟨0,Or.inl rfl,rfl⟩) (fun _ _ e => by simp at e)

theorem ValidAt.step {x m s} (v : ValidAt m x) (w : Has 0 [] s (.arr m m)) :
    ValidAt m (step s x) where
  closed := stepClosed _ _
  binary p l r b d := Positions.run w p x x v.closed v.closed (v.binary p l r b d)
  six P := runSix w P (diag x) (fun _ => v.closed) (v.six P)

/-- Keep one slice, moving it to the private tag. -/
def store (x : D) (i : Nat) := Fibre.guard 0 (slice x i)

theorem privateSlice (x i) : slice (store x i) 1 = slice x i := Fibre.onTag 0 _
theorem defaultSlice (x i) : slice (store x i) 0 = bot :=
  Fibre.offTag 0 _ 0 (by decide)

theorem ValidAt.stored {m x i} (v : ValidAt (wrap m) x) (h : i ≤ 1) :
    ValidAt (wrap m) (store x i) := by
  refine ⟨Fibre.guardClosed _ (sliceClosed v.closed _),?_,?_⟩
  · intro p l r b d j c a
    rw [l,r]
    rcases b j c a with rfl|rfl
    · rw [show ap (store x i) (codes.get 0) = bot from defaultSlice _ _]
      exact Positions.bottom _ _ _
    · rw [show ap (store x i) (codes.get 1) = slice x i from privateSlice _ _]
      have u : p.allow i c := by
        rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
        · exact d c
        · exact a
      have g := v.binary p l r b d i c u
      rw [l,r] at g
      exact g
  · intro P j c a
    rcases a with rfl|⟨rfl,t⟩
    · rw [show act (diag (store x i)) (diag (codes.get 0)) = diag bot from
        funext fun _ => defaultSlice _ _]
      exact Six.basic _ _ _
    · rw [show act (diag (store x i)) (diag (codes.get 1)) = act (diag x) (diag (codes.get i))
          from funext fun _ => privateSlice _ _]
      exact v.six P i c (every h t)

end F17.Continuation
