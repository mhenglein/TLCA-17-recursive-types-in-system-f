import FrontierResearch.SwappedModels.Typing
import FrontierResearch.CarrierAmplification.Full

/-! Compare one top value with the entire preceding component.
No inspection of negative information is used by an operator. -/
namespace F17.SwappedModels
open Pure.Model
open Tags (ap bot cb cp codes closedAp absD eval constFin closedAbs finAp Can)
open Tags.Boundary (finId)

def const (n) (z : D) := bind (n+1) (fun _ => z)
theorem constClosed (n) {z} (h : Closed z) : Closed (const n z) :=
  bindClosed (fun _ => constFin _) (fun _ _ => h) _
theorem constAt (n z) {x} (h : valid x) : feed (n+1) (const n z) x = z :=
  evalBind (fun _ => constFin _) h _
theorem constFinR {x} (h : Tags.Fin x) (n) : Tags.Fin (fun y => const n (x y)) :=
  bindFin (f := fun y _ => x y) _ (fun _ => h)

def use (n : Nat) (j : Row) := feed (n+1) (j n) zero
def takeJ (n) (j) := const n (const n (use n j))
def handler (n) := const n (bind (n+1) (takeJ n))

theorem takeFin (n) : continuous (takeJ n) :=
  fun h => constFinR (constFinR (feedFin (h n) (copy _) _) _) _
theorem handlerClosed (n) : Closed (handler n) :=
  constClosed n (bindClosed (takeFin n) (fun _ h =>
    constClosed n (constClosed n (feedClosed (h n) _ _))) _)

def run (n : Nat) (h : D) (X j r p : Row) :=
  feed (n+1) (feed (n+1) (feed (n+1) (feed (n+1) h X) j) r) p

theorem action (n) {X j r p} (a : valid X) (b : valid j) (c : valid r) (d : valid p) :
    run n (handler n) X j r p = use n j := by
  rw [run,handler,constAt _ _ a,evalBind (takeFin _) b,takeJ,constAt _ _ c,constAt _ _ d]
  simp [use,clip]

theorem handlerLive (n) : handler n ≠ bot := by
  intro e
  let j := fill zero n (const n (codes.get 1))
  have h := action n vz (j := j) (fillValid vz _ (constClosed _ (codes.valid _))) vz vz
  rw [e,run,feedBot,feedBot,feedBot,feedBot,use,show j n = const n (codes.get 1) by simp [j,fill],
    constAt _ _ vz] at h
  exact (show bot (Tags.token 0) from h.symm ▸ (show codes.get 1 (Tags.token 0) from Ent.refl))

def projectK (n : Nat) := bind (n+2) (fun r => r n)
theorem closedK (n) : Closed (projectK n) :=
  bindClosed (f := fun r => r n) (fun h => h n) (fun _ v => v n) _
theorem gets (n) {k} (v : valid k) : feed (n+2) (projectK n) k = k n := by
  rw [projectK,evalBind (f := fun r => r n) (fun h => h n) v]
  simp [clip]

def watch (n : Nat) (x : Row) : D := fun t => x (n+1) (Tags.token 0) ∧ projectK n t
def probe (n) := bind (n+2) (watch n)
theorem watchFin (n) : continuous (watch n) := by
  intro x f y a h
  obtain ⟨l,w,b⟩ := f (n+1) y _ h.1
  exact ⟨l,w,fun _ q => ⟨b _ q,h.2⟩⟩
theorem probeClosed (n) : Closed (probe n) :=
  bindClosed (watchFin n) (fun _ _ _ _ e h => ⟨h.1,closedK n e h.2⟩) _

theorem opens (n) {x k} (v : valid x) (s : same (n+2) x (lit (n+1))) (u : valid k) :
    feed (n+2) (feed (n+2) (probe n) x) k = k n := by
  rw [probe,evalBind (watchFin n) v]
  have a : clip (n+2) x (n+1) (Tags.token 0) := by
    rw [clip,if_pos (by omega),s _ (by omega),lit,fill,if_pos rfl]
    exact Ent.refl
  rw [show watch n (clip (n+2) x) = projectK n from funext fun _ =>
    propext ⟨fun h => h.2,fun h => ⟨a,h⟩⟩,gets _ u]

theorem shuts (n) {x k} (v : valid x) (s : same (n+2) x zero) :
    feed (n+2) (feed (n+2) (probe n) x) k = bot := by
  rw [probe,evalBind (watchFin n) v]
  have a : ¬ clip (n+2) x (n+1) (Tags.token 0) := by
    rw [clip,if_pos (by omega),s _ (by omega)]
    exact fun h => h
  rw [show watch n (clip (n+2) x) = bot from funext fun _ =>
    propext ⟨fun h => (a h.1).elim,fun h => (False.elim h)⟩,feedBot]

end F17.SwappedModels
