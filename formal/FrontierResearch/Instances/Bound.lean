import FrontierResearch.Instances.Program

namespace F17.Instances
open Pure.Model Square Fibre
open Tags (codes bot cb ap apBot point cp closedAp)
open Tags (sound)

def input (n : Nat) (v : D) := guard n (Tags.absD (fun _ => v))
def code (c : Tm) (n) (v) := run (.app c (.var 0)) (input n v)
def seq (c : Tm) : Nat → D
  | 0 => code c 1 hi
  | j+1 => code c 0 (seq c j)

theorem inputClosed (n) {v} (h : Closed v) : Closed (input n v) :=
  guardClosed n (Tags.closedAbs (Tags.constFin _) (fun _ _ => h))

theorem atInput (n v i) {x} (h : Closed x) :
    obs (input n v) i x = Window.select n v i := by
  unfold input obs Window.select
  split
  · subst i
    rw [onTag]
    exact Tags.eval (Tags.constFin _) h
  · rename_i e
    rw [offTag _ _ _ e,apBot]

theorem valid (c j) : Closed (seq c j) := by
  induction j with
  | zero => exact okRun _ _ (inputClosed _ (cp _))
  | succ _ ih => exact okRun _ _ (inputClosed _ ih)

/-- These assumptions concern the available tags and the minimum
and total relations. The family of relations need not be finite. -/
structure Tests (W : Policy) : Prop where
  low : W 0 least
  top : ∀ i, three i → W i total
  only : ∀ i c, W i c → three i
  zero : ∀ i c, W i c → W 0 c

variable {W : Policy} {t : Ty} {c d : Tm}

theorem pair (w : Tests W) (t x) :
    holds W (P t) start x ↔
    ∀ i, three i → ∀ u, good u → holds W t start (atTag x i u) :=
  poly three w.top w.only t start x

def Passes (W : Policy) (t : Ty) (c : Tm) :=
  ∀ x, good x → holds W t start (program c x)

def Reflects (W : Policy) (t : Ty) (c : Tm) :=
  ∀ x, good x → holds W t start (act (program c x) x) → holds W (P t) start x

theorem reflect (hd : Passes W (.arr t (P t)) d) (law : LeftInv d c) :
    Reflects W t c := by
  intro x g r
  have y := hd x g (act (program c x) x) (fun j => closedAp (okRun c _ (g j)) _) r
  have e : act (program d x) (act (program c x) x) = x :=
    funext fun j => sound law (fun _ => cb) (fun _ => g j)
  rwa [e] at y

theorem step (w : Tests W) (h : Passes W (.arr (P t) t) c)
    {v} (hv : Closed v) (r : holds W t start (two v v)) (j) :
    holds W t start (two (code c j v) (code c j v)) := by
  have g := goodTwo (inputClosed j hv) (inputClosed j hv)
  let z := two (input j v) (input j v)
  have a : two (code c j v) (code c j v) = act (program c z) z := by
    funext l; cases l <;> rfl
  rw [a]
  apply h z g _ g
  rw [pair w]
  intro i _ u gu
  have e : atTag (two (input j v) (input j v)) i u =
      two (Window.select j v i) (Window.select j v i) := by
    funext k; cases k <;> exact atInput _ _ _ (gu _)
  rw [e]
  unfold Window.select
  split
  · exact r
  · rw [show two bot bot = diag bot by funext j; cases j <;> rfl]
    exact basic _ _ _

theorem self (w : Tests W) (s : ready (interp W t start))
    (h : Passes W (.arr (P t) t) c) (j) :
    holds W t start (two (seq c j) (seq c j)) := by
  induction j with
  | zero =>
    have eq : two hi hi = diag hi := by funext j; cases j <;> rfl
    exact step w h (v := hi) (cp _) (by rw [eq]; exact s.2) 1
  | succ j ih => exact step w h (valid _ _) ih 0

theorem selected (w : Tests W) (p : Reflects W t c) {j k v u}
    (hv : Closed v) (hu : Closed u)
    (rel : holds W t start (two (code c j v) (code c k u))) (i) (a : three i) :
    holds W t start (two (Window.select j v i) (Window.select k u i)) := by
  let z := two (input j v) (input k u)
  have g : good z := goodTwo (inputClosed j hv) (inputClosed k hu)
  have e : act (program c z) z = two (code c j v) (code c k u) := by
    funext l; cases l <;> rfl
  have out := p z g (by rw [e]; exact rel)
  rw [pair w] at out
  have b : atTag z i (diag bot) = two (Window.select j v i) (Window.select k u i) := by
    funext l; cases l <;> exact atInput _ _ _ cb
  exact b ▸ out i a _ (fun _ => cb)

theorem separate (w : Tests W) (p : Reflects W t c) {i j} (e : i < j) :
    ¬ holds W t start (two (seq c i) (seq c j)) := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      intro r
      exact separates w.low t (selected w p (j := 1) (k := 0) (cp .ground) (valid c j) r 2
        (by unfold three; decide))
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      intro r
      exact ih (Nat.lt_of_succ_lt_succ e)
        (selected w p (j := 0) (k := 0) (valid c i) (valid c j) r 1
          (by unfold three; decide))

theorem noCode (w : Tests W) (s : ready (interp W t start))
    (h : Passes W (.arr (P t) t) c) (p : Reflects W t c) : False := by
  obtain ⟨R,f,b⟩ := s.1
  obtain ⟨i,j,e,a⟩ := repeatRow f (seq c)
  apply separate w p e
  apply (b _).mpr
  change R (seq c i) (seq c j)
  rw [a]
  exact (b _).mp (self w s h j)

theorem tableTests {l} (v : TableOK l) : Tests (table l) where
  low := ⟨by unfold three; decide,v.low⟩
  top := fun _ i => ⟨i,v.top⟩
  only := fun _ _ a => a.1
  zero := fun _ _ a => ⟨by unfold three; decide,a.2⟩

theorem runTyped {m n a us} (h : Has n [] m a) (p : uses us 0 m) :
    Passes (table (tests us)) a m := by
  intro x hx
  exact typing h p (fun _ => cb) (fun j _ => hx j)
    (fun _ => ⟨0,(tableTests (ok us)).low,rfl⟩) (fun _ _ => rfl)
    (by intro i t v; simp at v)

theorem exclude {n us} (hc : uses us 0 c) (hd : uses us 0 d) (h : Embeds n (P t) t c d) :
    False :=
  noCode (tableTests (ok us)) (readyType (ok us) t (fun _ => readyLeast))
    (runTyped h.code hc) (reflect (runTyped h.decode hd) h.left)

end F17.Instances
