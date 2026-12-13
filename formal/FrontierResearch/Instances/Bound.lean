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

theorem pair (us t x) :
    holds (table (tests us)) (P t) start x ↔
    ∀ i, three i → ∀ u, good u → holds (table (tests us)) t start (atTag x i u) :=
  poly three (fun _ h => ⟨h,(ok us).top⟩) (fun _ _ h => h.1) t start x

theorem runTyped {m n a b us} (h : Has n [] m (.arr a b)) (p : uses us 0 m)
    {x} (hx : good x) :
    holds (table (tests us)) (.arr a b) start (program m x) :=
  typing h p (fun _ => cb) (fun j _ => hx j)
    (fun _ => ⟨0,⟨by unfold three; decide,(ok us).low⟩,rfl⟩) (fun _ _ => rfl)
    (by intro i t v; simp at v)

variable {n : Nat} {t : Ty} {c d : Tm} {us : List Ty}

theorem step (h : Has n [] c (.arr (P t) t)) (p : uses us 0 c)
    {v} (hv : Closed v) (r : holds (table (tests us)) t start (two v v)) (j) :
    holds (table (tests us)) t start (two (code c j v) (code c j v)) := by
  have g := goodTwo (inputClosed j hv) (inputClosed j hv)
  let z := two (input j v) (input j v)
  have a : two (code c j v) (code c j v) = act (program c z) z := by
    funext l; cases l <;> rfl
  rw [a]
  apply runTyped h p g _ g
  rw [pair]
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

theorem self (h : Has n [] c (.arr (P t) t)) (p : uses us 0 c) (j) :
    holds (table (tests us)) t start (two (seq c j) (seq c j)) := by
  induction j with
  | zero =>
    have a := (readyType (ok us) t (ρ := start) (fun _ => readyLeast)).2
    have eq : two hi hi = diag hi := by funext j; cases j <;> rfl
    exact step h p (v := hi) (cp _) (by rw [eq]; exact a) 1
  | succ j ih => exact step h p (valid _ _) ih 0

theorem reflect (h : Embeds n (P t) t c d) (p : uses us 0 d) {j k v u}
    (hv : Closed v) (hu : Closed u)
    (r : holds (table (tests us)) t start (two (code c j v) (code c k u)))
    (i) (a : three i) :
    holds (table (tests us)) t start (two (Window.select j v i) (Window.select k u i)) := by
  let z := two (input j v) (input k u)
  have g : good z := goodTwo (inputClosed j hv) (inputClosed k hu)
  let y := act (program c z) z
  have gy : good y := fun l => closedAp (okRun c _ (g l)) _
  have yrel : holds (table (tests us)) t start y := by
    have e : y = two (code c j v) (code c k u) := by funext l; cases l <;> rfl
    rwa [e]
  have out := runTyped h.decode p g y gy yrel
  have eq : act (program d z) y = z :=
    funext fun l => sound h.left (fun _ => cb) (fun _ => g l)
  rw [eq,pair] at out
  have e : atTag z i (diag bot) = two (Window.select j v i) (Window.select k u i) := by
    funext l; cases l <;> exact atInput _ _ _ cb
  exact e ▸ out i a _ (fun _ => cb)

theorem separate (h : Embeds n (P t) t c d) (p : uses us 0 d) {i j} (e : i < j) :
    ¬ holds (table (tests us)) t start (two (seq c i) (seq c j)) := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      intro r
      exact separates (ok us) t (reflect h p (j := 1) (k := 0) (cp .ground) (valid c j) r 2
        (by unfold three; decide))
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      intro r
      exact ih (Nat.lt_of_succ_lt_succ e)
        (reflect h p (j := 0) (k := 0) (valid c i) (valid c j) r 1
          (by unfold three; decide))

theorem exclude (hc : uses us 0 c) (hd : uses us 0 d) (h : Embeds n (P t) t c d) : False := by
  obtain ⟨R,f,s⟩ := (readyType (ok us) t (ρ := start) (fun _ => readyLeast)).1
  obtain ⟨i,j,e,a⟩ := repeatRow f (seq c)
  apply separate h hd e
  apply (s _).mpr
  change R (seq c i) (seq c j)
  rw [a]
  exact (s _).mp (self h.code hc j)

end F17.Instances
