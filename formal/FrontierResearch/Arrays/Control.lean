import FrontierResearch.Arrays.Exclusion

/-! At F(X) = X every one of these carriers supports the two types
individually. A trivial constructor and a reader ignoring the step suffice. -/
namespace F17.Arrays
open Tm
open Interaction (recursion)

def alg (l) := Ty.all (.arr (.arr (.var 0) (N l)) (.arr (.arr (.var 0) (.var 1))
  (.arr (.var 0) (.var 1))))
def applyArg (l) := gen (lam (query l) (lam (.arr (.var 0) (.var 1)) (lam (.var 0)
  (app (var 1) (var 0)))))
def reader (l) := gen (lam (alg l) (lam (N l) (app (inst (var 0) (.var 0)) (applyArg l))))

theorem runN (l) {Γ m} (h : Has 1 Γ m (N l)) :
    Has 1 Γ (inst m (.var 0)) (.arr (.all (body l)) (.var 0)) := by
  have v := h.inst (show Ty.ok 1 (.var 0) from Nat.zero_lt_succ _)
  have q : (query l).ok 1 := by
    change (inputs l).ok 2
    clear v h
    induction l <;> simp_all [inputs,Ty.ok,familyOk]
  simpa [body,Ty.put,Ty.liftAt,Stream.putClosed q] using v

theorem readerHas (l) : Has 0 [] (reader l) (recursion (N l) (.var 0)) := by
  have o := (shape l).1
  have arg (Γ) : Has 1 Γ (applyArg l) (.all (body l)) :=
    .gen (.lam (form l).1 (.lam ⟨Nat.zero_lt_succ _,Nat.lt_succ_self _⟩
      (.lam (Nat.zero_lt_succ _) (.app (.var rfl) (.var rfl)))))
  have a : (alg l).ok 1 :=
    ⟨⟨Nat.zero_lt_succ _,Diagonal.larger o _⟩,⟨Nat.zero_lt_succ _,Nat.lt_succ_self _⟩,
      Nat.zero_lt_succ _,Nat.lt_succ_self _⟩
  simp only [recursion,Stream.liftClosed o]
  exact .gen (.lam a (.lam (Stream.larger o) (.app (runN l (.var rfl)) (arg _))))

theorem inhabited (l) :
    (∃ c r, Has 0 [] c (.arr (N l) (N l)) ∧ Has 0 [] r (recursion (N l) (.var 0))) ∧
    (∀ c r, Has 0 [] c (.arr (N l) (N l)) → Has 0 [] r (recursion (N l) (.var 0)) →
      ¬ Algebra.Law (N l) c r) :=
  ⟨⟨lam (N l) (var 0),reader l,.lam (shape l).1 (.var rfl),readerHas l⟩,
    fun _ _ p v => noRule p v⟩

/-- The first mixed example, with a higher-order input and a quantified one. -/
def pair : List Path := [.arg (.fn .atom .atom) .stop,.poly .stop]

theorem mixed :
    N pair = .all (.arr (.all (.arr
      (.all (.arr (.arr (.arr (.var 0) (.var 0)) (.var 0))
        (.arr (.all (.arr (.var 0) (.var 1))) (.arr (.var 1) (.var 0)))))
      (.arr (.arr (.var 0) (.var 1)) (.arr (.var 0) (.var 1))))) (.var 0)) ∧
    most pair = 1 := ⟨rfl,rfl⟩

def ofSimple : Growth.Form → Path
  | .atom => .stop
  | .fn s t => .arg s (ofSimple t)

def ofFirst : Rows.Path → Path
  | .stop => .stop
  | .arg p => .arg .atom (ofFirst p)
  | .poly p => .poly (ofFirst p)

theorem simpleType (p) : expr p 0 = Growth.expr p := by
  induction p <;> simp_all [expr,Growth.expr]

theorem simplePath (p) : family (ofSimple p) 0 = Growth.expr p := by
  induction p <;> simp_all [family,ofSimple,simpleType,Growth.expr]

theorem firstPath (p j) : family (ofFirst p) j = Rows.family p j := by
  induction p generalizing j <;> simp_all [family,ofFirst,Rows.family,expr]

theorem extendsSimple (l : List Growth.Form) : N (l.map ofSimple) = Growth.N l := by
  have e : inputs (l.map ofSimple) = Growth.inputs l := by
    induction l <;> simp_all [inputs,Growth.inputs,simplePath]
  simp [N,Growth.N,body,Growth.body,query,Growth.query,e]

theorem extendsFirst (l : List Rows.Path) : N (l.map ofFirst) = Rows.N l := by
  have e : inputs (l.map ofFirst) = Rows.inputs l := by
    induction l <;> simp_all [inputs,Rows.inputs,firstPath]
  simp [N,Rows.N,body,Rows.body,query,Rows.query,e]

end F17.Arrays
