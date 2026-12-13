import FrontierResearch.Six.Argument

namespace F17.Six
open Pure.Model
open Tags (World codes bot cb ap apBot point cp absD closedAp)
open Square (bit bz bt bound monoArg joinD cj subsetD obs three)
noncomputable section

def read (p : D) (i : Nat) (u v : D) := bit (ap (obs p i u) v)
def passes (W : World) (U : Bundle) (c : Can) (p : Row) :=
  ∀ i, W i → ∀ u, good u → ∀ x, good x → U x → c.holds (act (atTag p i u) x)

def callback (W : World) (U : Bundle) (c : Can) (k : Row) :=
  ∀ p, good p → passes W U c p → c.holds (act k p)

abbrev Profile := Nat → Row → Nat
def profile (p : D) : Profile := fun i x => read p i bot (x .b)
def chart (W : World) (U : Bundle) (p : D) (f : Profile) :=
  Closed p ∧ ∀ i, W i → ∀ x, good x → U x → ∀ j, j ≠ Slot.a → ∀ u, Closed u →
    read p i u (x j) = f i x

variable {W : World} {U : Bundle} {p k : Row}

theorem single {y z : Row} (a : sum y) (b : sum z) (j : Slot)
    (eq : ∀ l, l ≠ j → y l = z l) : bit (y j) = bit (z j) := by
  unfold sum at a b
  cases j <;> simp (disch := decide) only [eq] at a <;> omega

/-- Only the protected coordinates can use this calculation. -/
theorem component (m : mixed U) (gp : good p) (h : passes W U bal p) {j : Slot}
    (nj : j ≠ .a) : chart W U (p j) (profile (p j)) := by
  refine ⟨gp j,?_⟩
  intro i wi x gx ux l nl u gu
  let a := replace x j l
  let b := replace x j .b
  let y := act (atTag p i (diag u)) a
  let v : Row := fun t => if t = j then bot else u
  let z := act (atTag p i v) b
  have gv : good v := by intro t; unfold v; split <;> first | exact gu | exact cb
  have ay : sum y := h i wi _ (fun _ => gu) a (replaceGood gx j l) (m x gx ux j l nj nl)
  have az : sum z := h i wi _ gv b (replaceGood gx j .b) (m x gx ux j .b nj (by decide))
  have eq (t : Slot) (ne : t ≠ j) : y t = z t := by
    simp only [y,z,a,b,atTag,act,diag,v,replace,if_neg ne]
  simpa only [read,profile,obs,y,z,a,b,atTag,tailAt,act,diag,v,replace,if_true] using
    single ay az j eq

def score (k : Row) (j : Slot) (p : D) := bit (ap (k j) p)
def zeroP : Profile := fun _ _ => 0
theorem quiet : chart W U bot zeroP :=
  ⟨cb,by intros; simp [read,obs,zeroP]⟩

theorem result (h : callback W U bal k) {b c d e f : D}
    {B C D' E F : Profile} (hb : chart W U b B) (hc : chart W U c C)
    (hd : chart W U d D') (he : chart W U e E) (hf : chart W U f F)
    (eq : ∀ i, W i → ∀ x, good x → U x → B i x + C i x = D' i x + E i x + F i x) :
    score k .a bot + score k .b b + score k .c c =
      score k .d d + score k .e e + score k .f f := by
  apply h (row bot b c d e f)
  · intro j; cases j
    · exact cb
    · exact hb.1
    · exact hc.1
    · exact hd.1
    · exact he.1
    · exact hf.1
  intro i wi u gu x gx ux
  change read bot i (u .a) (x .a) + read b i (u .b) (x .b) + read c i (u .c) (x .c) =
    read d i (u .d) (x .d) + read e i (u .e) (x .e) + read f i (u .f) (x .f)
  rw [hb.2 i wi x gx ux .b (by decide) _ (gu .b), hc.2 i wi x gx ux .c (by decide) _ (gu .c),
    hd.2 i wi x gx ux .d (by decide) _ (gu .d), he.2 i wi x gx ux .e (by decide) _ (gu .e),
    hf.2 i wi x gx ux .f (by decide) _ (gu .f)]
  simpa [read,obs] using eq i wi x gx ux

theorem transfer (h : callback W U bal k) {v V} (r : chart W U v V)
    (j : Slot) (nj : j ≠ .a) :
    score k j v + score k .b bot = score k j bot + score k .b v := by
  have o := result h quiet quiet quiet quiet quiet (by intros; rfl)
  have bd := result h r quiet r quiet quiet (by intros; simp [zeroP])
  cases j with
  | a => contradiction
  | b => omega
  | c =>
    have t := result h quiet r r quiet quiet (by intros; simp [zeroP])
    omega
  | d => omega
  | e =>
    have t := result h r quiet quiet r quiet (by intros; simp [zeroP])
    omega
  | f =>
    have t := result h r quiet quiet quiet r (by intros; simp [zeroP])
    omega

theorem modular (h : callback W U bal k) {b c d e B C D' E}
    (hb : chart W U b B) (hc : chart W U c C) (hd : chart W U d D') (he : chart W U e E)
    (eq : ∀ i, W i → ∀ x, good x → U x → B i x + C i x = D' i x + E i x) :
    score k .b b + score k .b c = score k .b d + score k .b e := by
  have o := result h quiet quiet quiet quiet quiet (by intros; rfl)
  have t := result h hb hc hd he quiet eq
  have u := transfer h hc .c (by decide)
  have v := transfer h hd .d (by decide)
  have w := transfer h he .e (by decide)
  omega

end
end F17.Six
