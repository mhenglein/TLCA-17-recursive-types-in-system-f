import FrontierResearch.Fibre.Window

namespace F17.Fibre
open Pure.Model Square
open Tags (codes bot cb ap apBot point cp absD closedAp val closedVal sound)

def run (m : Tm) (x : D) := val m (fun _ => bot) (fun _ => x)
def program (m : Tm) (x : Row) : Row := fun j => run m (x j)
theorem okRun (m x) (h : Closed x) : Closed (run m x) :=
  closedVal m (fun _ => cb) (fun _ => h)

theorem typed {m n a b} (h : Has n [] m (.arr a b))
    {e ρ x} (hx : good x) :
    holds (policy e) (.arr a b) ρ (program m x) :=
  typing h (zero e) (fun _ => cb) (fun j _ => hx j)
    (fun _ => ⟨0,zero e _,rfl⟩) (by intro i t v; simp at v)

namespace Window
variable {t : Ty} (w : Window t)

/-- Select the input at tag n+1. The term argument is not inspected. -/
def input (n : Nat) (v : D) := guard n (absD (fun _ => w.mask v))
def select (n : Nat) (v : D) (i : Nat) := if i = n+1 then v else bot

theorem inputClosed (n) {v} (h : Closed v) : Closed (w.input n v) :=
  guardClosed n (Tags.closedAbs (Tags.constFin _) (fun _ _ => w.maskClosed h))

theorem inputAt (n v i) {x} (h : Closed x) :
    obs (w.input n v) i x = w.mask (select n v i) := by
  unfold input obs select
  split
  · subst i
    rw [onTag]
    exact Tags.eval (Tags.constFin _) h
  · rename_i e
    rw [offTag _ _ _ e,apBot,w.empty]

def code (c : Tm) (n) (v) := w.read (run (.app c (.var 0)) (w.input n v))

theorem codeClosed (c n) {v} (h : Closed v) : Closed (w.code c n v) :=
  w.readClosed (okRun _ _ (w.inputClosed n h))

/-- Every pair of these inputs is related at the baseline, even when
the two private tags differ. -/
theorem baseline (n m v u) :
    holds (policy False) (P t) w.base (two (w.input n v) (w.input m u)) := by
  rw [polyTest]
  intro i _ x hx
  let r := two (select n v i) (select m u i)
  have e : atTag (two (w.input n v) (w.input m u)) i x = fun j => w.mask (r j) := by
    funext j
    cases j <;> exact w.inputAt _ _ i (hx _)
  rw [e]; exact w.safe r

theorem self {k c} (hc : Has k [] c (.arr (P t) t)) (n) {v}
    (hv : Closed v) (r : w.R v v) : w.R (w.code c n v) (w.code c n v) := by
  let z := two (w.input n v) (w.input n v)
  have g : good z := goodTwo (w.inputClosed n hv) (w.inputClosed n hv)
  have f : holds (policy True) (P t) σ z := by
    rw [polyTest]
    intro i _ x hx
    have a : atTag z i x = fun _ => w.mask (select n v i) := by
      funext j; cases j <;> exact w.inputAt _ _ _ (hx _)
    rw [a]
    by_cases e : i = n+1
    · simp only [select,if_pos e]
      apply (w.split _ (w.safe (diag v))).mpr
      change w.R (w.read (w.mask v)) (w.read (w.mask v))
      rwa [w.back]
    · simp only [select,if_neg e,w.empty]; exact basic _ _ _
  exact (w.split _ (typed hc g _ g (w.baseline n n v v))).mp (typed hc g _ g f)

/-- The only conversion here is the open equation for the proposed
maps. No rule reflects a successful semantic test back into syntax. -/
theorem reflect {k c d} (h : Embeds k (P t) t c d) {n m v u}
    (hv : Closed v) (hu : Closed u) (r : w.R (w.code c n v) (w.code c m u))
    (i) (hi : three i) : w.R (select n v i) (select m u i) := by
  let z := two (w.input n v) (w.input m u)
  have g : good z := goodTwo (w.inputClosed n hv) (w.inputClosed m hu)
  have b := typed h.code g _ g (w.baseline n m v u)
  have f : holds (policy True) t σ (act (program c z) z) := (w.split _ b).mpr r
  have out := typed h.decode g (act (program c z) z) (fun j => closedAp (okRun c _ (g j)) _) f
  have eq : act (program d z) (act (program c z) z) = z :=
    funext fun j => sound h.left (fun _ => cb) (fun _ => g j)
  rw [eq,polyTest] at out
  have rowTest := out i hi (diag bot) (fun _ => cb)
  have baseTest := (polyTest _ _ _ _).mp (w.baseline n m v u) i hi (diag bot) (fun _ => cb)
  have value := (w.split _ baseTest).mp rowTest
  change w.R (w.read (obs (w.input n v) i bot)) (w.read (obs (w.input m u) i bot)) at value
  rwa [w.inputAt _ _ _ cb,w.inputAt _ _ _ cb,w.back,w.back] at value

end Window
end F17.Fibre
