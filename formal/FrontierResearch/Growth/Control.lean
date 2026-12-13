import FrontierResearch.Growth.Exclusion

/-! At F(X) = X every one of these carriers supports the two types
individually. A trivial constructor and a reader ignoring the step suffice. -/
namespace F17.Growth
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
    induction l <;> simp_all [inputs,Ty.ok,exprOk]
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

/-! A quantified input can emit every number at one stage. -/
open Pure.Model
open Diagonal (code)
open Tags (ap absD eval constFin closedAbs cp)

def poly := Ty.all (.arr (.var 0) (.var 1))
def enumerate : Row := fun j => absD (fun x => absD (fun _ => reply j x))

theorem finite (j) : Tags.Fin (fun x => absD (fun _ => reply j x)) :=
  fun x u => replyFin j x (cod u)

theorem enumGood : good enumerate := fun j =>
  closedAbs (finite _) (fun x _ => closedAbs (constFin _) (fun _ _ => replyGood x j))

theorem enumAt (t) {x} (u : good x) :
    act (act enumerate (diag (code t))) x = fun j => reply j (code t) := by
  funext j
  change ap (ap (absD (fun y => absD (fun _ => reply j y))) (code t)) (x j) = _
  rw [eval (finite _) (show Closed (code t) from cp _),eval (constFin _) (u j)]

theorem boundary {W : Policy} (a : ∀ t, W t top) :
    good enumerate ∧ (∀ n, holds W poly (fun _ => full) n enumerate) ∧
    ∀ b n, ¬ holds W poly (fun _ => band b) n enumerate := by
  refine ⟨enumGood,?_,?_⟩
  · intro n m _ t _ q _ k _ x u _
    rw [enumAt t u]; exact replyPasses t k
  intro b n h
  let i := n+b
  have p := h n (Nat.le_refl _) _ (allowedLetter i) top (a _)
    n (Nat.le_refl _) _ goodBot trivial
  rw [enumAt _ goodBot] at p
  exact p.2 i (Nat.le_refl _) .ground ⟨i,Ent.refl,rfl⟩

end F17.Growth
