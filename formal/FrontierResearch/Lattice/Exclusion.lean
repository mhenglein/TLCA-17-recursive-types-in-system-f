import FrontierResearch.Lattice.Support

namespace F17.Square
open Pure.Model Tags
noncomputable section


def A := Ty.var 0
def carrier := Ty.arr (.arr (P A) A) A

theorem box (W p) : holds (anyAt W) carrier answers p ↔
    ∀ k, good k → callback W k → balance (act p k) := by
  have e (k) : holds (anyAt W) (.arr (P A) A) answers k ↔ callback W k := by
    simp only [holds,polyAny]
    rfl
  unfold carrier
  rw [holds]
  simp only [e]
  rfl

def arg := row (pulse 1) bot bot bot
theorem clean : good arg := by
  intro j; cases j
  exact cp _
  all_goals exact cb
theorem hidden : related (part 1) arg := by
  intro i hi x hx
  have t := (spike (W := full) 1).2 i (by unfold part at hi; unfold full; omega) _ (hx .a)
  have z : delta 1 i = 0 := by unfold part at hi; unfold delta; split <;> omega
  rw [z] at t
  have b (j) : bit (obs bot i (x j)) = 0 := by simp [obs]
  simp only [balance,atTag,arg,row,t,b]

def call (p k : D) := ap k p
theorem cf (p) : Tags.Fin (call p) := finAp Boundary.finId (constFin _)
def sendTo (p : D) := absD (fun _ => absD (call p))
theorem cs (p) : Closed (sendTo p) :=
  closedAbs (constFin _) (fun _ _ => closedAbs (cf p) (fun _ h => closedAp h p))
def gate (v x : D) : D := fun a => x (token 0) ∧ v a
theorem gf (v) : Tags.Fin (gate v) :=
  fun _ _ e => ⟨[token 0],by simpa [Fits] using e.1,fun _ h => ⟨h _ (by simp),e.2⟩⟩
def witness : Row := fun j => absD (gate (sendTo (arg j)))
theorem cw : good witness :=
  fun _ => closedAbs (gf _) (fun _ _ _ _ le r => ⟨r.1,cs _ le r.2⟩)

theorem off {i} (ne : i ≠ 1) (u) : atTag witness i u = diag bot := by
  funext j
  have e : gate (sendTo (arg j)) (codes.get i) = bot := by
    funext a; exact propext ⟨fun h => ne (privateToken h.1),False.elim⟩
  simp only [atTag,obs,witness,eval (gf _) (codes.valid i),e,apBot,diag]

theorem onAt {u k} (hu : good u) (hk : good k) :
    act (atTag witness 1 u) k = act k arg := by
  funext j
  have e : gate (sendTo (arg j)) (codes.get 1) = sendTo (arg j) :=
    funext fun _ => propext ⟨And.right,fun h => ⟨Ent.refl,h⟩⟩
  change ap (ap (ap (absD (gate (sendTo (arg j)))) (codes.get 1)) (u j)) (k j) = _
  rw [eval (gf _) (codes.valid 1),e,sendTo,eval (constFin _) (hu j),eval (cf _) (hk j)]
  rfl

theorem little (n) : holds (anyAt (part n)) (P carrier) answers witness := by
  rw [polyAny]
  intro i hi u hu
  by_cases e : i = 1
  · subst i
    have eq : n = 1 := by unfold part at hi; omega
    subst n
    rw [box]
    intro k hk h
    rw [onAt hu hk]
    exact h arg clean hidden
  · rw [off e]
    exact basic _ _ _

def look (p : D) := obs p 2 bot
theorem lf : Tags.Fin look := finAp (finAp Boundary.finId (constFin _)) (constFin _)
theorem cl : good (diag (absD look)) :=
  fun _ => closedAbs lf (fun _ h => closedAp (closedAp h _) _)
theorem reads {p} (hp : good p) :
    act (diag (absD look)) p = atTag p 2 (diag bot) :=
  funext fun j => eval lf (hp j)

theorem fails : ¬ holds (anyAt full) (P carrier) answers witness := by
  rw [polyAny]
  intro h
  have pass : callback full (diag (absD look)) := by
    intro p hp r
    rw [reads hp]
    exact r 2 (by unfold full; omega) _ (fun _ => cb)
  have b := (box _ _).mp (h 1 (by unfold full; omega) (diag bot) (fun _ => cb)) _ cl pass
  rw [onAt (u := diag bot) (fun _ => cb) cl,reads clean] at b
  have t := (spike (W := full) 1).2 2 (by unfold full; omega) bot cb
  have z : bit (obs bot 2 bot) = 0 := by simp [obs]
  simp only [balance,atTag,arg,row,diag,t,z] at b
  exact Nat.one_ne_zero b

theorem exclude {n c d} (h : Embeds n (P carrier) carrier c d) : False := by
  let ξ : Env := fun _ => bot
  let ρ : Slot → Env := fun j _ => witness j
  let run := fun m j => val m ξ (ρ j)
  have g : Valid ξ := fun _ => cb
  have r (j) : Valid (ρ j) := fun _ => cw j
  have program {m t} (a : Has n [] m t) {W : World} (w : W 0) :
      holds (anyAt W) t answers (run m) :=
    typing a (W := anyAt W) (fun _ => w) g r (fun _ => ⟨0,w,rfl⟩) (by intro i b e; simp at e)
  have pass : holds (anyAt full) carrier answers (act (run c) witness) := by
    rw [box]
    intro k hk p
    have z (i) :=
      (box (part i) _).mp (program h.code (W := part i) (Or.inl rfl) witness cw (little i)) k hk
    exact (support p).elim (z 1) (z 2)
  have out := program h.decode (W := full) (by unfold full; omega) _
    (fun j => closedAp (closedVal c g (r j)) _) pass
  have e : act (run d) (act (run c) witness) = witness :=
    funext fun j => sound h.left g (r j)
  change holds (anyAt full) (P carrier) answers (act (run d) (act (run c) witness)) at out
  rw [e] at out
  exact fails out

end
end F17.Square
