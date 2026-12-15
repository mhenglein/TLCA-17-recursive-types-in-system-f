import Pivot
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

/-- A repeated opening of the same root creates another reception at
the same written binder. It does not share the first two slots. -/
def again := add base (.rx 2 (.ext 1))
def repeatFrames : Fs := [.inst (.rx 2 (.ext 1)),.arg (.gate sub left again x),.down 2]
def repeatDeck : Deck repeatFrames := .inst (.arg
  (.gate ⟨3,[0],some 2,[2]⟩ (reverseSides (extend (by intro i; simp) 2 (.ext 1))) (.ref 2)) (.down .nil))
def lastEvent : Event := ⟨rootTag,outer,base,base,2,3,3,4⟩
def log3 := [lastEvent,e₁,e₀]

theorem stock3 : Forest outer 3 4 log3 := by
  have op : Opening 2 [] outer base base [] 0 2 3 (entry base 1 outer) repeatDeck 3 4 :=
    .all (.arr (extend (by intro i; simp) _ _) (.stop .down))
  exact .add stock (.prior (.prior .root)) op

theorem separate : ClosedBits outer log3 0 (fun i => decide (2 ≤ i)) := by
  intro a tag born i j _ _ hi hj
  cases born with
  | prior w =>
    have low := atBound (scope stock w).2.1 hi
    have low' := atBound (scope stock w).2.1 hj
    simp [Nat.not_le_of_gt low,Nat.not_le_of_gt low']
  | fresh w =>
    have high : ∀ k, slotAt a tag.slots k → 2 ≤ k := by
      intro k sk
      by_cases lt : k < 2
      · have old : slotAt outer [] k := olderSlot w lt sk
        have := atBound (n:=0) (w:=[]) ⟨.nil,by simp⟩ old
        omega
      omega
    simp [high _ hi, high _ hj]

/-- The earliest entries cancel. Every supported odd choice must use
the later copy. This is a forest test, with no source program assumed. -/
theorem cancellation :
    ∃ c, ClosedBits outer log3 0 c ∧ sumBits c [2,1,0] = true ∧
      ∀ i, i < 3 → c i = true → Forward outer log3 0 2 i := by
  have rng : RangeList 0 3 [2,1,0] := by simp [RangeList]
  obtain ⟨r,c,lt,_,valid,odd,reach⟩ := pivot stock3 (constBits true) rng rfl
  have born : Born outer log3 dom h := .prior (.fresh (.all .here))
  have eq : c 0 = c 1 := valid _ _ born 0 1 (by decide) (by decide)
    (.inl ⟨Nat.zero_le _,rfl⟩) (.inr ⟨Nat.zero_le _,rfl⟩)
  have yes : c 2 = true := by simpa [sumBits,eq] using odd
  have same : ∀ i, Forward outer log3 0 r i → decide (2 ≤ r) = decide (2 ≤ i) := by
    intro i path
    induction path with
    | refl => rfl
    | step _ _ edge _ ih =>
      obtain ⟨_,_,g,a,b⟩ := edge
      exact ih.trans (separate _ _ g _ _ (Nat.zero_le _) (Nat.zero_le _) a b)
  have ge := of_decide_eq_true (same 2 (reach 2 (by decide) yes))
  have : r = 2 := by omega
  subst r
  exact ⟨c,valid,odd,reach⟩

theorem shortcutFails : ¬ ClosedBits outer [e₁,e₀] 0 (fun i => decide (1 ≤ i)) := by
  intro valid
  have born : Born outer [e₁,e₀] dom h := .fresh (.all .here)
  have bad := valid _ _ born 0 1 (by decide) (by decide)
    (.inl ⟨Nat.zero_le _,rfl⟩) (.inr ⟨Nat.zero_le _,rfl⟩)
  contradiction

#print axioms cancellation
#print axioms shortcutFails
end Cut17.Numbered.Shadow.Check
