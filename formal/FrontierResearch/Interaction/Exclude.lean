import FrontierResearch.Interaction.Closed

/-! Even with a separate encoding for each depth, the open child
cannot be recovered by this readout. -/
namespace F17.Interaction
open Tm F17.Stream F17.Scott Pure.Model Tags
open Axes (act Pass)

def power (s : Tm) : Nat → Tm → Tm
  | 0, t => t
  | i+1, t => app s (power s i t)

theorem powerHas {s n Γ x} (u : Has 0 [] s (.arr n n)) (v : Has 0 Γ x n) (i) :
    Has 0 Γ (power s i x) n := by
  induction i with
  | zero => exact v
  | succ _ ih => exact .app (u.append Γ) ih

variable {n c d} (q : Embeds 0 (G n) n c d)
include q

theorem back {x} (u : Closed x) (i) :
    strip (pred n c d) i
      (val (power (succ n c) i (var 0)) Raw.empty (push x Raw.empty)) = x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [power,val,Raw.ignore (succHas q),strip]
    exact (congrArg (strip (pred n c d) i) (Scott.cancel q
      (closedVal (power (succ n c) i (var 0)) Raw.valid (Raw.valid.pushD u)))).trans ih

/-- Even arbitrary additional assumptions cannot help recover s^i x. -/
theorem missed (l : lower c ≠ bot) {k Γ m} (h : Has k (n :: Γ) m M) (i) :
    ¬ Conv (app (read n c) m) (power (succ n c) i (var 0)) := by
  obtain ⟨x,u,p,a,b⟩ := outside q.target l
  have e : Pass M (val m Raw.empty (push x Raw.empty)) := by
    apply fundamental (z := codes) (W := Axes.only) (σ := Axes.env) h rfl
      Raw.valid (Raw.valid.pushD u) (fun _ => ⟨0,rfl,rfl⟩)
    intro j y v
    cases j with
    | zero => simp at v; subst y; exact p
    | succ => exact basic _ _ _ _
  intro contradiction
  have w := sound ((readAt q.target q.code m).symm.trans contradiction)
    Raw.valid (Raw.valid.pushD u)
  simp only [val,tag0,Raw.ignore (algHas q.target q.code)] at w
  have t := readSafe q e i
  rw [Raw.value,w,back q u i] at t
  exact t.elim a b

omit q in
theorem fail {r k Γ m} (v : Rule n c r) (h : Has k (n :: Γ) m M) (i) :
    ¬ Conv (app (read n c) m) (power (succ n c) i (var 0)) :=
  missed (split v) (nonempty v) h i

omit q in
/-- Opposite direction. Even a typed left inverse
would have to recover a nonempty argument after testing its empty tag. -/
theorem noBack {n c e a} (o : Ty.ok 0 n) (t : Has 0 [] c (.arr (G n) n))
    (h : Has 0 [] e a) : ¬ LeftInv e (read n c) := by
  intro v
  have law := (Conv.app (Conv.refl (x := e)) (readAt o t (var 0))).symm.trans v
  have same {x} (u : Closed x) (k : ap x bot = bot) :
      ap (Raw.value e) bot = x := by
    have z := sound law Raw.valid (Raw.valid.pushD u)
    change ap (val e _ _) (ap (ap x (tag n Raw.empty)) _) = x at z
    rwa [Raw.ignore h,tag0,k,apBot] at z
  have f := (same (Axes.primeE 0).closed Axes.emptyAp).symm.trans (same cb (apBot _))
  obtain ⟨i,w⟩ := (Axes.primeE 0).live
  exact show bot i from f ▸ w

end F17.Interaction
