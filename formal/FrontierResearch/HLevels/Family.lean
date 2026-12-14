import FrontierResearch.HLevels.Join

/-! A finite list of terms can have a different depth at every position.
Use one term at M, and a projection depending just on the index and
depth. The common prefix of all reads is out. -/
namespace F17.HLevels.Family
open Tm F17.Stream
open LimitChoices.Iteration (M ok)
open Layered.IteratorH (toEmpty)

abbrev Inputs := List (Nat × Tm)
def typed (Γ : List Ty) (xs : Inputs) :=
  ∀ u ∈ xs, Has 0 Γ u.2 (layer u.1)

def pushAll : Inputs → Tm → Tm
  | [], z => z
  | (n,x)::xs, z => joinM (app (store n) x) (pushAll xs z)

def fetch : Nat → Nat → Tm
  | 0, n => comp M (load n) left
  | i+1, n => comp M (fetch i n) right

theorem stores (n x) : kept (app (store n) x) := by
  have s := (levels n).2
  unfold stableAt at s
  simpa [kept,Tm.put,Stream.subst rebuildHas,Stream.subst (levels n).1.code]
    using s.replace (layer n) x

theorem fetchTyped (i n) : Has 0 [] (fetch i n) (.arr M (layer n)) := by
  induction i with
  | zero => exact compTyped ok (levels n).1.decode leftHas
  | succ _ ih => exact compTyped ok ih rightHas

theorem pushTyped {xs Γ z} (h : typed Γ xs) (p : Has 0 Γ z M) :
    Has 0 Γ (pushAll xs z) M := by
  induction xs with
  | nil => exact p
  | cons u xs ih =>
    obtain ⟨n,x⟩ := u
    exact joinHas (.app ((levels n).1.code.append Γ) (h _ List.mem_cons_self))
      (ih fun _ e => h _ (List.mem_cons_of_mem _ e))

theorem unchanged (xs) {z} (p : kept z) : kept (pushAll xs z) := by
  induction xs with
  | nil => exact p
  | cons u _ ih => exact joinStable (stores u.1 u.2) ih

theorem get {xs : Inputs} {i n : Nat} {x z} (e : xs[i]? = some (n,x)) (p : kept z) :
    Conv (app (fetch i n) (pushAll xs z)) x := by
  induction xs generalizing i with
  | nil => simp at e
  | cons u xs ih =>
    obtain ⟨m,y⟩ := u
    have k := projectJoin (stores m y) (unchanged xs p)
    cases i with
    | zero =>
      simp at e
      obtain ⟨rfl,rfl⟩ := e
      apply Conv.trans (compApply (levels m).1.decode.bound leftHas.bound _)
      exact (Conv.app .refl k.1).trans ((levels m).1.atTerm _)
    | succ i =>
      apply Conv.trans (compApply (fetchTyped i n).bound rightHas.bound _)
      exact (Conv.app .refl k.2).trans (ih (by simpa using e))

theorem together {Γ xs} (ne : xs ≠ []) (h : typed Γ xs) :
    ∃ m, Has 0 Γ m M ∧ kept m ∧ ∀ i n x, xs[i]? = some (n,x) →
      Conv (app (fetch i n) m) x := by
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ ne
  have k := stores a.1 a.2
  exact ⟨_, pushTyped h (.app ((levels a.1).1.code.append Γ) (h _ ha)),unchanged xs k,
    fun _ _ _ e => get e k⟩

-- A consumer can be any well-typed curried term.
def arity : Inputs → Ty
  | [] => M
  | (n,_)::xs => .arr (layer n) (arity xs)

def feed : Inputs → Tm → Tm
  | [], f => f
  | (_,x)::xs, f => feed xs (app f x)

def restore : Inputs → Tm → Tm → Tm
  | [], f, _ => f
  | (n,_)::xs, f, m => restore xs (app f (app (fetch 0 n) m)) (app right m)

theorem typing {xs f Γ m} (c : Has 0 Γ f (arity xs)) (p : Has 0 Γ m M) :
    Has 0 Γ (restore xs f m) M := by
  induction xs generalizing f m with
  | nil => exact c
  | cons u xs ih =>
    obtain ⟨n,x⟩ := u
    exact ih (.app c (.app ((fetchTyped 0 n).append Γ) p)) (.app (rightHas.append Γ) p)

theorem fill (xs f m v) :
    Tm.put 0 v (restore xs f m) = restore xs (Tm.put 0 v f) (Tm.put 0 v m) := by
  induction xs generalizing f m with
  | nil => rfl
  | cons u xs ih =>
    obtain ⟨n,x⟩ := u
    simp only [restore,ih,Tm.put,Stream.subst (fetchTyped 0 n),Stream.subst rightHas]

theorem applies (xs) {z f g m} (p : kept z) (h : Conv f g) (c : Conv m (pushAll xs z)) :
    Conv (restore xs f m) (feed xs g) := by
  induction xs generalizing f g m with
  | nil => exact h
  | cons u xs ih =>
    obtain ⟨n,x⟩ := u
    have k := projectJoin (stores n x) (unchanged xs p)
    have e := get (xs := (n,x)::xs) (i := 0) (x := x) (n := n) rfl p
    exact ih (.app h ((Conv.app .refl c).trans e)) ((Conv.app .refl c).trans k.2)

/-- No finite tuple of levels recovers a variable of M, even with
arbitrary open terms at each level and a joint decoder. -/
theorem noTuple {xs f} (t : typed [M] xs) (c : Has 0 [] f (arity xs)) :
    ¬ Conv (feed xs f) (var 0) := by
  intro bad
  let z := app (store 0) (app toEmpty (var 0))
  have k : kept z := stores 0 _
  have v : Has 0 [M] z M :=
    .app ((levels 0).1.code.append _) (.app (toEmptyHas.append _) (.var rfl))
  have e := Has.lam ok (pushTyped t v)
  have d := Has.lam ok (typing (c.append [M]) (Has.var (i := 0) (a := M) rfl))
  apply noFactor e d
  apply Conv.trans (Conv.app .refl (Conv.app .refl (Conv.beta _ _ _)))
  let decode := lam M (restore xs f (var 0))
  have r : Conv (app decode (app rebuild (pushAll xs z))) (var 0) := by
    apply Conv.trans (Conv.beta _ _ _)
    rw [fill,Stream.subst c]
    exact (applies xs k Conv.refl (unchanged xs k)).trans bad
  have h : Has 0 [] decode (.arr M M) := d
  simpa [Tm.put,Stream.subst h,Stream.subst rebuildHas] using r.replace M (var 0)

end F17.HLevels.Family
