import FrontierResearch.Six.Drop

namespace F17.Six
open Pure.Model
open Tags (World codes bot cb ap apBot point cp absD closedAp)
open Square (bit bz bt bound monoArg joinD cj subsetD obs three)
noncomputable section

def response (s : Ty) := Ty.arr (.all s) (.var 0)
def body (s : Ty) := Ty.arr (.arr (P (response s)) (.var 0)) (.var 0)
def carrier (s : Ty) := Ty.all (body s)
def env : Assignment := fun _ => top

def inputTest (W : World) (e : Prop) (s : Ty) (c : Can) : Bundle :=
  holds (tests W e) (.all s) (extendAt 0 c env)

theorem checkBody (W e s c y) :
    holds (tests W e) (body s) (extendAt 0 c env) y ↔
      ∀ k, good k → callback W (inputTest W e s c) c k → c.holds (act y k) := by
  simp only [body,response,holds,poly]
  rfl

theorem simpleBody {s} (a : Simple s) {W : World}
    (sub : ∀ i, W i → three i) (z : W 0) (r : W 3) (c y) :
    holds (tests W True) (body s) (extendAt 0 c env) y ↔
      ∀ k, good k → callback W (group s) c k → c.holds (act y k) := by
  have eq : inputTest W True s c = group s :=
    funext fun _ => propext (a.reduced sub z r _ _)
  rw [checkBody,eq]

/-- Shrinking the input test enlarges the functions on it. This in turn
shrinks the callbacks, so results of the outer arrow still pass. -/
theorem upgrade {s c y} (a : Simple s)
    (b : holds (tests three False) (body s) (extendAt 0 c env) y) :
    holds (tests three True) (body s) (extendAt 0 c env) y := by
  rw [simpleBody a (fun _ w => w) at0 at3]
  intro k g h
  apply (checkBody _ _ _ _ _).mp b k g
  intro p gp r
  exact h p gp (fun i hi u gu x gx m => r i hi u gu x gx (a.relax m))

theorem promote {s y} (a : Simple s) (base : holds (tests three False) (carrier s) env y)
    (sm : ∀ q, q ≤ 1 → holds (tests (without q) True) (carrier s) env y) :
    holds (tests three True) (carrier s) env y := by
  intro i c m
  by_cases w : tests three False i c
  · exact upgrade a (base i c w)
  rcases m with ⟨r,z|u|⟨rfl,v|⟨_,rfl⟩⟩⟩
  · exact False.elim (w ⟨r,Or.inl z⟩)
  · exact False.elim (w ⟨r,Or.inr (Or.inl u)⟩)
  · exact False.elim (w ⟨r,Or.inr (Or.inr ⟨rfl,Or.inl v⟩)⟩)
  rw [simpleBody a (fun _ k => k) at0 at3]
  intro k g h
  obtain ⟨q,b,t⟩ := dropTag a.mix h
  have z : without q 0 := ⟨at0,by omega⟩
  have l : without q 3 := ⟨at3,by omega⟩
  have p := sm q b 3 bal ⟨l,Or.inr (Or.inr ⟨rfl,Or.inr ⟨trivial,rfl⟩⟩)⟩
  exact (simpleBody a (fun _ m => m.1) z l _ _).mp p k g t

end
end F17.Six
