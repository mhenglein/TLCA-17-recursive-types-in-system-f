import FrontierResearch.Stream.Raw

/-! No choice of case operation works for the usual Church successor.
It fails injectivity in the raw model, even with all type tags retained. -/
namespace F17.Stream.Church
open Tm Pure.Model
open Tags (ap apBot absD val cp cb bot absEq closedAbs eval constFin)
open Fibre (hi hiAp)

def N := Ty.all (.arr (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0)))
def next := lam N (gen (lam (.arr (.var 0) (.var 0)) (lam (.var 0)
  (app (var 1) (app (app (inst (var 2) (.var 0)) (var 1)) (var 0))))))

theorem typed : Has 0 [] next (.arr N N) := by
  have a : Ty.ok 1 (.var 0) := Nat.zero_lt_succ 0
  have n : Has 1 [.var 0,.arr (.var 0) (.var 0),N] (var 2) N := .var rfl
  have e : Has 1 [.var 0,.arr (.var 0) (.var 0),N] (inst (var 2) (.var 0))
      (.arr (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0))) :=
    .inst (b := .arr (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0))) n a
  exact .lam (by simp [N,Ty.ok]) (.gen (.lam ⟨a,a⟩ (.lam a
    (.app (a := .var 0) (.var rfl) (.app (.app e (.var rfl)) (.var rfl))))))

def watch (g : D) : D := fun a => (∃ t, g t) ∧ hi a
def probe := absD (fun _ => absD watch)

theorem fin : Tags.Fin watch := by
  rintro _ _ ⟨⟨t,e⟩,h⟩
  exact ⟨[t],by simpa [Fits],fun _ m => ⟨⟨t,m _ (by simp)⟩,h⟩⟩

theorem good : Closed probe :=
  closedAbs (constFin _) (fun _ _ => closedAbs fin fun _ _ _ _ e a =>
    ⟨a.1,(cp .ground) e a.2⟩)

theorem differs : hi ≠ probe := by
  intro e
  have a : ap (ap hi bot) bot = ap (ap probe bot) bot := by rw [e]
  rw [hiAp cb,hiAp cb,probe,eval (constFin _) cb,eval fin cb] at a
  have g : hi .ground := Ent.refl
  rw [a] at g
  exact g.1.choose_spec

def run (n : D) := absD (fun b => absD (fun g => absD (fun x =>
  ap g (ap (ap (ap n b) g) x))))

theorem same : run hi = run probe := by
  apply absEq
  intro b hb
  apply absEq
  intro g hg
  by_cases e : ∃ t, g t
  · have a : watch g = hi := funext fun _ => propext (and_iff_right e)
    rw [hiAp hb,hiAp hg,probe,eval (constFin _) hb,eval fin hg,a]
  · have a : g = bot := funext fun t => propext ⟨fun u => False.elim (e ⟨t,u⟩),False.elim⟩
    apply absEq
    intro x _
    rw [a,apBot,apBot]

theorem applied {v} (c : Closed v) : ap (Raw.value next) v = run v := by
  unfold Raw.value next
  rw [val,eval (Tags.finVal _ (Tags.fixed _) (Tags.change _)) c]
  rfl

theorem impossible {z h} (q : Case N N z next h) : False := by
  apply differs
  have ch : Closed hi := cp .ground
  exact Raw.inject q ch good ((applied ch).trans (same.trans (applied good).symm))

end F17.Stream.Church
