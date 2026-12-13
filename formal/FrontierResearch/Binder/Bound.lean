import FrontierResearch.Binder.Three

namespace F17.Square
open Pure.Model Tags
noncomputable section


def answer : Can := ⟨balance,rfl⟩
def tests (W : World) (extra : Prop) : Policy :=
  fun i c => W i ∧ (i = 0 ∨ c = total ∨ (extra ∧ i = 3 ∧ c = answer))

theorem anyZero {W : World} (w : W 0) (extra c) : tests W extra 0 c :=
  ⟨w,Or.inl rfl⟩

theorem testP (W extra t σ p) :
    holds (tests W extra) (P t) σ p ↔ ∀ i, W i → ∀ x, good x →
      holds (tests W extra) t σ (atTag p i x) :=
  poly W (fun _ h => ⟨h,Or.inr (Or.inl rfl)⟩) (fun _ _ h => h.1) t σ p

def boundBox := Ty.all carrier
def accepts (W : World) (c : Can) (k : Row) :=
  ∀ p, good p → (∀ i, W i → ∀ x, good x → c.holds (atTag p i x)) → c.holds (act k p)

theorem body (W extra c σ y) :
    holds (tests W extra) carrier (extendAt 0 c σ) y ↔
      ∀ k, good k → accepts W c k → c.holds (act y k) := by
  unfold carrier
  simp only [holds,testP]
  rfl

/-- A default instance may use an arbitrary answer relation. Its test
    stays the same when we enable balance at the third tag. -/
theorem promote {σ y} (base : holds (tests three False) boundBox σ y)
    (sm : ∀ i, i = 1 ∨ i = 2 → holds (tests (keep i) True) boundBox σ y) :
    holds (tests three True) boundBox σ y := by
  intro i c a
  rw [body]
  rcases a with ⟨hi,e|e|⟨_,rfl,rfl⟩⟩
  · exact (body _ _ _ _ _).mp (base i c ⟨hi,Or.inl e⟩)
  · subst c; intros; exact trivial
  · intro k hk p
    have z (n) (v : n = 1 ∨ n = 2) :=
      (body _ _ _ _ _).mp ((sm n v) 3 answer
        ⟨Or.inr rfl,Or.inr (Or.inr ⟨trivial,rfl,rfl⟩)⟩) k hk
    exact (retain p).elim (z 1 (Or.inl rfl)) (z 2 (Or.inr rfl))

def watch (n : Nat) (v x : D) : D := fun a => x (token n) ∧ v a
theorem watchFin (n v) : Tags.Fin (watch n v) :=
  fun _ _ e => ⟨[token n],by simpa [Fits] using e.1,fun _ h => ⟨h _ (by simp),e.2⟩⟩
def guardAt (n : Nat) (v : Row) : Row := fun j => absD (watch n (v j))
theorem guards {v} (hv : good v) (n) : good (guardAt n v) :=
  fun j => closedAbs (watchFin _ _) (fun _ _ _ _ le r => ⟨r.1,hv j le r.2⟩)
theorem hit (n v) : act (guardAt n v) (diag (codes.get (n+1))) = v := by
  funext j
  exact (eval (watchFin n (v j)) (codes.valid (n+1))).trans
    (funext fun _ => propext ⟨And.right,fun h => ⟨Ent.refl,h⟩⟩)
theorem skipAt (n v i) (ne : i ≠ n+1) :
    act (guardAt n v) (diag (codes.get i)) = diag bot := by
  funext j
  exact (eval (watchFin n (v j)) (codes.valid i)).trans
    (funext fun _ => propext ⟨fun h => ne (privateToken h.1),False.elim⟩)

def feed : Row := fun j => absD (call (arg j))
def branch := guardAt 2 feed
def probe : Row := guardAt 0 (fun j => absD (fun _ => branch j))

theorem branchGood : good branch :=
  guards (fun _ => closedAbs (cf _) (fun _ h => closedAp h _)) _
theorem probeGood : good probe :=
  guards (fun j => closedAbs (constFin _) (fun _ _ => branchGood j)) _

theorem feeds {k} (hk : good k) : act feed k = act k arg :=
  funext fun j => eval (cf _) (hk j)
theorem start {x} (hx : good x) : atTag probe 1 x = branch := by
  change act (act (guardAt 0 _) (diag (codes.get (0+1)))) x = _
  rw [hit]
  exact funext fun j => eval (constFin _) (hx j)

theorem quiet {W : World} (no : ¬ W 2) : related W arg := by
  intro i hi x hx
  have z : bit (obs (pulse 1) i (x .a)) = 0 := by
    rw [(spike (W := W) 1).2 i hi _ (hx .a)]
    unfold delta; split
    · rename_i e; subst i; exact False.elim (no hi)
    · rfl
  have b (j) : bit (obs bot i (x j)) = 0 := by simp [obs]
  simp only [balance,atTag,arg,row,z,b]

theorem safe {W : World} {extra : Prop} (h : W 1 → extra → ¬ W 2) :
    holds (tests W extra) (P boundBox) answers probe := by
  rw [testP]
  intro i hi x hx
  by_cases e : i = 1
  · subst i
    rw [start hx]
    intro j c m
    by_cases u : j = 3
    · subst j
      unfold branch
      rw [show 3 = 2+1 from rfl,hit,body]
      intro k hk p
      rcases m.2 with z | rfl | ⟨v,_,rfl⟩
      · contradiction
      · exact trivial
      · rw [feeds hk]; exact p arg clean (quiet (h hi v))
    · unfold branch
      rw [skipAt _ _ _ u]
      exact basic _ _ _
  · change holds _ _ _ (act (act (guardAt 0 _) (diag (codes.get i))) x)
    rw [skipAt _ _ _ e,actBot]
    exact basic _ _ _

theorem unsafeFull : ¬ holds (tests three True) (P boundBox) answers probe := by
  rw [testP]
  intro h
  have r := h 1 (by unfold three; omega) (diag bot) (fun _ => cb)
  rw [start (x := diag bot) (fun _ => cb)] at r
  have u := r (2+1) answer ⟨by unfold three; omega,Or.inr (Or.inr ⟨trivial,rfl,rfl⟩)⟩
  unfold branch at u
  rw [hit,body] at u
  have ok : accepts three answer (diag (absD look)) := by
    intro p hp m
    rw [reads hp]
    exact m 2 (by unfold three; omega) _ (fun _ => cb)
  have b : balance (act feed (diag (absD look))) := u _ cl ok
  rw [feeds cl,reads clean] at b
  have t := (spike (W := three) 1).2 2 (by unfold three; omega) bot cb
  have z : bit (obs bot 2 bot) = 0 := by simp [obs]
  simp only [balance,atTag,arg,row,diag,t,z] at b
  exact Nat.one_ne_zero b

theorem noBoundBox {n c d} (h : Embeds n (P boundBox) boundBox c d) : False := by
  let ξ : Env := fun _ => bot
  let ρ : Slot → Env := fun j _ => probe j
  let run := fun m j => val m ξ (ρ j)
  have g : Valid ξ := fun _ => cb
  have r (j) : Valid (ρ j) := fun _ => probeGood j
  have program {m t} (a : Has n [] m t) {W : World} {extra} (w : W 0) :
      holds (tests W extra) t answers (run m) :=
    typing a (anyZero w extra) g r (fun _ => ⟨0,anyZero w extra _,rfl⟩) (by intro i b e; simp at e)
  have pass : holds (tests three True) boundBox answers (act (run c) probe) := by
    apply promote
    · exact program h.code (W := three) (by unfold three; omega) probe probeGood
        (safe (fun _ v => False.elim v))
    · intro i hi
      exact program h.code (W := keep i) (Or.inl (Or.inl rfl)) probe probeGood
        (safe (by unfold keep part; omega))
  have out := program h.decode (W := three) (extra := True) (by unfold three; omega) _
    (fun j => closedAp (closedVal c g (r j)) _) pass
  have e : act (run d) (act (run c) probe) = probe :=
    funext fun j => sound h.left g (r j)
  change holds (tests three True) (P boundBox) answers (act (run d) (act (run c) probe)) at out
  rw [e] at out
  exact unsafeFull out

end
end F17.Square
