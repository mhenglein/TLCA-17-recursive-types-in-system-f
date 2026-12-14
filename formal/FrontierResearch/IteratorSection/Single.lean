import FrontierResearch.IteratorSection.Alternatives

/-! Even a fixed bottom-only menu can miss a bad child when
the handler itself activates it. -/
namespace F17.IteratorSection.Single
open Pure.Model Diagonal CarrierAmplification
open Tags (ap absD closedAbs closedAp eval bot cb cp initial constFin finAp absEq)
open Tags.Boundary (finId)
open Positions (big bigAp bigClosed)
open Alternatives (Private)
open LayerRecovery (constant constClosed)

def policy (b : Ty) : Policy := fun i q => i = b → q = Tags.tiny

def cut (b k) := ap (ap (ap k (code b)) bot) bot
def signal (b : Ty) (k : D) : D := fun t => cut b k .ground ∧ code I t
def alarm (b) := absD fun _ => absD (signal b)

theorem finite (b) : Tags.Fin (signal b) := fun k t =>
  both (finAp (finAp (finAp finId (constFin _)) (constFin _)) (constFin _) k .ground)
    (constFin (code I) k t)

theorem alarmClosed (b) : Closed (alarm b) :=
  closedAbs (constFin _) fun _ _ => closedAbs (finite _) fun _ _ _ _ v h =>
    ⟨h.1,(show Closed (code I) from cp _) v h.2⟩

theorem runAlarm (b t) {k} (c : Closed k) :
    ap (ap (alarm b) (code t)) k = signal b k := by
  rw [alarm,eval (constFin _) (show Closed (code t) from cp _),eval (finite _) c]

def tinyBig : Tags.Can := ⟨fun x => x = bot ∨ x = big,.inl rfl⟩

theorem wrong {b : Ty} (z : vv ≠ b) : ¬ holds (policy b) M initial (alarm b) := by
  intro u
  have p : tinyBig.holds (ap (ap (alarm b) (code vv)) big) := by
    apply u vv validVV tinyBig (fun e => False.elim (z e)) _ bigClosed
    intro _ _ _ _ _ _ _ _ _ _
    rw [bigAp,bigAp,bigAp]
    exact .inr rfl
  rw [runAlarm _ _ bigClosed] at p
  have a : signal b big (key I) := ⟨by rw [cut,bigAp,bigAp,bigAp]; trivial,Ent.refl⟩
  rcases p with p|p
  · exact show bot (key I) from p ▸ a
  have g : signal b big (key vv) := p.symm ▸ (show big (key vv) from trivial)
  exact (show I ≠ vv by decide) ((hit _ _).mp g.2)

variable {u b : Ty} {η π : Tm}

theorem available (h : Private u η π b) : menu (policy b) (encoder u η π) π :=
  fun _ v _ e => False.elim (v (e.symm ▸ h.legal))

def childMap (η b) := constant (ap (raw I η) (alarm b))
theorem closedMap (η b) : Closed (childMap η b) := constClosed (closedAp (closedRaw _ _) _)

variable (s : Embeds 0 M u η π)
include s

theorem refused (h : Private u η π b) :
    ¬ fits (policy b) u b (childMap η b) bot := by
  rintro ⟨q,_,j,_⟩
  have r := j _ cb q.base
  rw [childMap,constant,eval (constFin _) cb] at r
  have y := program (available h) (fun _ t => t.2.2.2) s.decode _
    (closedAp (closedRaw _ _) _) r
  rw [IteratorSection.inverse s (alarmClosed _)] at y
  exact wrong (fun e => Nat.not_lt_zero _ (show 1 < Probes.width vv from e.symm ▸ h.long)) y

theorem accepted (h : Private u η π b) :
    holds (policy b) u initial (image u η π (request b (childMap η b) bot)) := by
  apply (membership s (available h) (closedRequest _ _ _)).mpr
  intro t _ q _ k ck hk
  rw [runCore _ _ _ _ _ _ ck (closedMap _ _) cb]
  have v : q.holds (cut b k) := hk _ h.legal.1 Tags.tiny (fun _ => rfl)
    _ cb (basic _ _ _) _ cb (basic _ _ _)
  suffices e : ap (ap (ap k (code b)) (view π t k (childMap η b))) bot = cut b k by rwa [e]
  by_cases g : cut b k .ground
  · have f : Tags.Fin (fun x => ap (ap (ap k (code b)) x) bot) :=
      finAp (finAp (constFin _) finId) (constFin _)
    have c : Closed (cut b k) := closedAp (closedAp (closedAp ck _) _) _
    have z := f.mono (x := bot) (y := view π t k (childMap η b)) (fun _ w => False.elim w) g
    funext a
    exact propext ⟨fun _ => c (Square.greatest _) g,fun _ =>
      closedAp (closedAp (closedAp ck _) _) _ (Square.greatest _) z⟩
  have eq : view π t k (childMap η b) = bot := by
    apply Eq.trans _ (Tags.eta cb)
    apply absEq
    intro x cx
    rw [observe,childMap,constant,eval (constFin _) cx,IteratorSection.inverse s (alarmClosed _),
      runAlarm _ _ ck,Tags.apBot]
    funext a
    exact propext ⟨fun w => g w.1,fun w => False.elim w⟩
  rw [eq]
  rfl

end F17.IteratorSection.Single
