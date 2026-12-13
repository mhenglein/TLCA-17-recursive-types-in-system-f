import FrontierResearch.Six.Probe

namespace F17.Six
open Pure.Model
open Tags (bot cb val closedVal closedAp sound)

theorem exclude {n s c d} (t : Prenex s) (ok : s.ok 0)
    (h : Embeds n (P (carrier s)) (carrier s) c d) : False := by
  let ξ : Env := fun _ => bot
  let ρ : Slot → Env := fun j _ => probe j
  let run := fun m j => val m ξ (ρ j)
  have g : Valid ξ := fun _ => cb
  have r (j) : Valid (ρ j) := fun _ => probeGood j
  have program {m b} (a : Has n [] m b) {W : Tags.World} {e} (w : W 0) :
      holds (tests W e) b env (run m) :=
    typing a (defaultOK w e) g r (fun _ => ⟨0,defaultOK w e _,rfl⟩)
      (by intro i b e; simp at e)
  have pass : holds (tests Square.three True) (carrier s) env (act (run c) probe) := by
    apply promote t ok
    · exact program h.code at0 probe probeGood (safe s (fun _ e => False.elim e))
    · intro q u
      have z : without q 0 := ⟨at0,by omega⟩
      exact program h.code z probe probeGood (safe s (by unfold without; omega))
  have out := program h.decode at0 (act (run c) probe)
    (fun j => closedAp (closedVal c g (r j)) _) pass
  have e : act (run d) (act (run c) probe) = probe :=
    funext fun j => sound h.left g (r j)
  rw [e] at out
  exact fails s out

def numeral := Ty.arr (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0))
def natural := Ty.all numeral
theorem prenexNat : Prenex natural :=
  .all (.done (.arr (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0))))

theorem naturalOK : natural.ok 0 := by
  simp [natural,numeral,Ty.ok]

theorem closedType {t : Ty} (ok : t.ok 0) : (carrier t).ok 0 := by
  have extend (u : Ty) {n} (h : u.ok n) : u.ok (n+1) := by
    induction u generalizing n with
    | var => exact Nat.lt_succ_of_lt h
    | arr _ _ a b => exact ⟨a h.1,b h.2⟩
    | all _ ih => exact ih (n := n+1) h
  have h : (response t).ok 1 := ⟨extend _ ok,Nat.zero_lt_succ _⟩
  exact ⟨⟨Pok h,Nat.zero_lt_succ _⟩,Nat.zero_lt_succ _⟩

end F17.Six
