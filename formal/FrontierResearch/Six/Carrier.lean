import FrontierResearch.Six.Drop

namespace F17.Six
open Pure.Model
open Tags (World codes bot cb ap apBot point cp absD closedAp)
open Square (bit bz bt bound monoArg joinD cj subsetD obs three)
noncomputable section

def response (s : Ty) := Ty.arr s (.var 0)
def body (s : Ty) := Ty.arr (.arr (P (response s)) (.var 0)) (.var 0)
def carrier (s : Ty) := Ty.all (body s)
def env : Assignment := fun _ => top

def inputTest (W : World) (e : Prop) (s : Ty) (c : Can) : Bundle :=
  holds (tests W e) s (extendAt 0 c env)

theorem checkBody (W e s c y) :
    holds (tests W e) (body s) (extendAt 0 c env) y ↔
      ∀ k, good k → callback W (inputTest W e s c) c k → c.holds (act y k) := by
  simp only [body,response,holds,poly]
  rfl

/-- For every restricted policy the test on N may admit more inputs.
A function passing that test therefore passes on the old inputs. -/
theorem fromGroup {s} (a : Prenex s) (ok : s.ok 0) {W : World}
    (sub : ∀ i, W i → three i) {e c k}
    (h : callback W (group s) c k) : callback W (inputTest W e s c) c k := by
  intro p gp r
  exact h p gp (fun i hi u gu x gx m => r i hi u gu x gx (smaller a ok sub m))

theorem upgrade {s c y} (a : Prenex s) (ok : s.ok 0)
    (b : holds (tests three False) (body s) (extendAt 0 c env) y) :
    holds (tests three True) (body s) (extendAt 0 c env) y := by
  rw [checkBody] at b ⊢
  intro k g h
  apply b k g
  apply fromGroup a ok (fun _ w => w)
  intro p gp r
  apply h p gp
  intro i hi u gu x gx m
  exact r i hi u gu x gx (a.restrict ok (fun _ _ z => z) (by intro i hi; omega) m)

theorem promote {s y} (a : Prenex s) (ok : s.ok 0) (base : holds (tests three False) (carrier s) env y)
    (sm : ∀ q, q ≤ 1 → holds (tests (without q) True) (carrier s) env y) :
    holds (tests three True) (carrier s) env y := by
  intro i c m
  by_cases w : tests three False i c
  · exact upgrade a ok (base i c w)
  rcases m with ⟨r,z|u|v|⟨_,rfl,rfl⟩⟩
  · exact False.elim (w ⟨r,Or.inl z⟩)
  · exact False.elim (w ⟨r,Or.inr (Or.inl u)⟩)
  · exact False.elim (w ⟨r,Or.inr (Or.inr (Or.inl v))⟩)
  rw [checkBody]
  intro k g h
  have h' : callback three (group s) bal k := by
    intro p gp r
    apply h p gp
    intro i hi u gu x gx m
    exact r i hi u gu x gx (a.restrict ok (fun _ _ z => z) (by intro i hi; omega) m)
  obtain ⟨q,b,t⟩ := dropTag a.mix h'
  have l : without q 3 := ⟨at3,by omega⟩
  have p := sm q b 3 bal ⟨l,Or.inr (Or.inr (Or.inr ⟨trivial,rfl,rfl⟩))⟩
  exact (checkBody _ _ _ _ _).mp p k g (fromGroup a ok (fun _ m => m.1) t)

end
end F17.Six
