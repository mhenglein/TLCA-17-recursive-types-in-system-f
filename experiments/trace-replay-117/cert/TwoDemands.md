# cert/TwoDemands.lean · conditional replay test

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import Components
open F17 FirstPass
namespace Cut17.Numbered.Shadow.Check

/-- The first demand introduces A. Its argument introduces B and
    emits A → B. They share that domain until A is omitted. -/
def dom := Ty.arr (.var 1) (.var 0)
def sub := Ty.all (.arr dom (.var 1))
def outer := Ty.all (.arr sub (.var 0))
def left := add base (.ext 1)
def right := add base (.rx 0 (.ext 1))
def g : Tag := ⟨1,[0],some 0,[0]⟩
def h : Tag := ⟨2,[0,0],some 1,[1,0]⟩
def e₀ : Event := ⟨rootTag,outer,base,base,0,1,1,2⟩
def e₁ : Event := ⟨g,sub,left,right,1,2,2,3⟩

theorem align : Aligned left right [0] :=
  reverseSides (extend (s:=base) (t:=base) (w:=[]) (by intro i; simp) 0 (.ext 1))

def x := V.ref 2 (at0 left sub)
def y := V.ref 4 (at0 (add right (.ext 3)) dom)
def one : Fs := [.inst (.rx 0 (.ext 1)),.arg (.gate sub left right x),.down 0]
def two : Fs := [.inst (.rx 1 (.ext 3)),
  .arg (.gate dom (add right (.ext 3)) (add left (.rx 1 (.ext 3))) y),.up 0]
def out₀ : Deck one := .inst (.arg (.gate g align (.ref 2)) (.down .nil))
def out₁ : Deck two := .inst (.arg
  (.gate h (reverseSides (extend align 1 (.ext 3))) (.ref 4)) (.up .nil))

theorem op₀ : Opening 0 [] outer base base [] 0 0 1 (entry base 1 outer) out₀ 1 2 :=
  .all (.arr (extend (by intro i; simp) _ _) (.stop .down))

theorem op₁ : Opening 1 [0] sub left right [0] 0 1 2 (entry right 3 sub) out₁ 2 3 :=
  .all (.arr (extend align _ _) (.stop (.up (.done trivial))))

theorem stock : Forest outer 2 3 [e₁,e₀] :=
  .add (.add (.base (by simp [outer,sub,dom,Ty.ok])) .root op₀) (.fresh (.all .here)) op₁

theorem tied : Connected outer [e₁,e₀] 0 0 1 := by
  have born : Born outer [e₁,e₀] dom h := .fresh (.all .here)
  have e : Edge outer [e₁,e₀] 0 1 :=
    ⟨_,_,born,.inl ⟨Nat.zero_le _,rfl⟩,.inr ⟨Nat.zero_le _,rfl⟩⟩
  exact e.connected (by decide) (by decide)

theorem separate : ¬ Connected outer [e₁,e₀] 1 0 1 := by
  intro e
  have v : ClosedBits outer [e₁,e₀] 1 (fun i => decide (1 ≤ i)) := by
    intro a g b i j l r _ _
    simp [l,r]
  cases e _ v

theorem second : Run (v:=.gate sub left right x) 1 2 [e₀] 2 3 [e₁,e₀]
    (.gate g align (.ref 2)) (entry right 3 sub) (.ref 2 : D x) out₁ := by
  have ls : Safe left := push safe (a:=.ext 1) trivial
  have rs : Safe right := push safe (a:=.rx 0 (.ext 1)) trivial
  have good : Good left right := rev (grow (s:=base) (t:=base) ⟨safe,safe,fun _ => .eq⟩
    (a:=.ext 1) trivial 0)
  have atoms : Atomic right := by rintro (_|i) <;> trivial
  have w : W x (at0 left sub) := .ref (well ls 0 _)
  have ready : Ready (.gate sub left right x) (enter right 3 sub) :=
    ⟨_,.gate good w,startFit _ rs atoms _ _⟩
  have fy : W y (at0 (add right (.ext 3)) dom) :=
    .ref (well (push rs (a:=.ext 3) trivial) 0 _)
  have f : Fit (at0 left sub) two := by
    refine .inst trivial ?_
    rw [openRead ls]
    exact .app (.gate (rev (grow good (a:=.ext 3) trivial 1)) fy)
      (.stop (.up (.done trivial)))
  exact .gate ready (.all (.arr (.done (.up (.done trivial))))) op₁ (.done ⟨_,w,f⟩)

theorem checked : ∃ next, First outer [e₁,e₀] 1 next ∧
    1 ≤ next ∧ next < 2 ∧ stamp [e₁,e₀] 0 < stamp [e₁,e₀] next ∧
    Forward outer [e₁,e₀] 0 0 next ∧ sumBits (part outer [e₁,e₀] 1 next) [1] = true := by
  have start : First outer [e₁,e₀] 0 0 := ⟨Nat.zero_le _,fun _ _ _ => Nat.zero_le _⟩
  exact strictPart second stock start (by decide) (w:=[1])
    ⟨Nat.le_refl _,Nat.lt_succ_self _,trivial⟩ (by simp [sumBits,part_on.mpr tied])

#print axioms checked
#print axioms separate
end Cut17.Numbered.Shadow.Check

````
