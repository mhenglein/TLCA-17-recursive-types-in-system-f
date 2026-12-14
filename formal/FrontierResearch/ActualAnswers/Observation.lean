import FrontierResearch.SelectedAnswers.Controls

namespace F17.ActualAnswers
open Tm Pure.Model Tags Tags.Boundary
open SelectedCalls (zero unrestricted passes validZero allowedZero distinct)

theorem depends (m : Tm) {k} (hm : m.bound k) (ξ ρ σ : Env)
    (a : ∀ i, i < k → ρ i = σ i) : val m ξ ρ = val m ξ σ := by
  induction m generalizing k ξ ρ σ with
  | var i => exact a i hm
  | app f u hf hu => rw [val,val,hf hm.1 _ ρ σ a,hu hm.2 _ ρ σ a]
  | inst f t hf => rw [val,val,hf hm _ ρ σ a]
  | gen m h =>
    rw [val,val]
    exact congrArg absD (funext fun _ => h hm _ ρ σ a)
  | lam t m h =>
    rw [val,val]
    apply congrArg absD
    funext x
    apply h hm
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact a i (Nat.lt_of_succ_lt_succ hi)

def probe (t : Ty) := point (test (P t))
def index (t : Ty) := count (t.liftAt 0) + 1
def step (t : Ty) := Algebra.step (index t) Joins.identity bot
def call (t : Ty) (r : Tm) := Algebra.useR r (step t) bot
def input (c : Tm) (p : D) := Fibre.run (app c (var 0)) p

theorem stepClosed (t) : Closed (step t) := Algebra.stepGood _ _ Joins.ci
theorem callClosed (t r) : Closed (call t r) :=
  closedAp (closedAp (Fibre.okRun r _ cb) _) _

theorem callAt {n t c r} (hr : Has n [] r (RType t)) (law : Algebra.Law t c r)
    {p} (hp : Closed p) : ap (call t r) (input c p) = Square.obs p (index t) bot := by
  have e : Fibre.run r bot = Fibre.run r p :=
    depends r hr.bound zero _ _ (by simp)
  rw [call,Algebra.useR,e]
  refine (Algebra.lawValue law (index t) Joins.identity bot hp Joins.ci).trans ?_
  exact eval finId (closedAp (closedAp hp _) _)

theorem strict {n t c r} (hr : Has n [] r (RType t)) (law : Algebra.Law t c r) :
    ap (call t r) bot = bot := by
  have z := callAt hr law cb
  rw [Square.obs,apBot,apBot] at z
  funext a
  apply propext
  constructor
  · rintro ⟨us,h,k⟩
    have b : ap (call t r) (input c bot) a :=
      ⟨us,h,fun u m => False.elim (k u m)⟩
    rw [z] at b
    exact b
  · intro h; exact False.elim h

theorem visible {n t c r} (hr : Has n [] r (RType t)) (law : Algebra.Law t c r) :
    ap (call t r) (input c (probe t)) ≠ bot := by
  rw [callAt hr law (p := probe t) (cp _),Square.obs]
  let i := count (t.liftAt 0)
  have k : Fits (codes.get (index t)) [token i] := by
    intro u m
    rw [List.mem_singleton] at m
    subst u
    exact Ent.refl
  change ap (ap (point (.arr [token i] (.arr [] (test (t.liftAt 0)))))
    (codes.get (index t))) bot ≠ bot
  rw [supply _ _ (codes.valid _) k,supply _ _ cb (by simp [Fits])]
  exact distinct _

theorem admitted {n t c} (hc : Has n [] c (.arr (P t) t)) :
    holds codes onlyZero t unrestricted (input c (probe t)) := by
  have v : Valid (fun _ => probe t) := fun _ => cp _
  have m : Matches codes onlyZero unrestricted [] (fun _ => probe t) := by
    intro i a hi
    simp at hi
  exact fundamental hc (show onlyZero 0 from rfl) validZero v allowedZero m _ (cp _) (passes _)

end F17.ActualAnswers
