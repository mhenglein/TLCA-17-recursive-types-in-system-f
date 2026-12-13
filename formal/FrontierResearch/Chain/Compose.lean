import FrontierResearch.Binder.Bound

namespace F17.Chain
open Pure.Model Square
open Tags (World codes bot cb ap apBot point cp val closedAp absD eval closedAbs constFin finAp)
noncomputable section

def K := P (.arr A A)
def passes (W : World) (k : Row) :=
  holds (tests W True) (.arr K A) answers k

def fold : List Nat → D → D
  | [], _ => bot
  | i :: is, p => ap (obs p i bot) (fold is p)

def chain (is : List Nat) := diag (absD (fold is))

theorem foldFin (is) : Tags.Fin (fold is) := by
  induction is with
  | nil => exact constFin _
  | cons i is ih =>
    exact finAp (f := fun p => obs p i bot)
      (finAp (finAp Tags.Boundary.finId (constFin _)) (constFin _)) ih

theorem foldClosed (is) {p} (hp : Closed p) : Closed (fold is p) := by
  cases is with
  | nil => exact cb
  | cons => exact closedAp (closedAp (closedAp hp _) _) _

theorem valid (is) : good (chain is) :=
  fun _ => closedAbs (foldFin is) (fun _ => foldClosed is)

theorem compute (is) {p} (hp : good p) :
    act (chain is) p = fun j => fold is (p j) := funext fun j => eval (foldFin is) (hp j)

theorem full (is) : passes Tags.allTags (chain is) := by
  intro p hp h
  rw [compute is hp]
  unfold K at h
  rw [testP] at h
  induction is with
  | nil => exact (answers 0).base
  | cons i is ih =>
    exact h i trivial (diag bot) (fun _ => cb) (fun j => fold is (p j))
      (fun j => foldClosed is (hp j)) ih

def same := absD (fun _ => absD (fun _ => absD (fun x => x)))
theorem cs : Closed same :=
  closedAbs (constFin _) (fun _ _ => closedAbs (constFin _) (fun _ _ =>
    closedAbs Tags.Boundary.finId (fun _ h => h)))

theorem sameId (i) {x y} (hx : Closed x) (hy : Closed y) :
    ap (obs same i x) y = y := by
  rw [obs,same,eval (constFin _) (codes.valid i),eval (constFin _) hx,
    eval Tags.Boundary.finId hy]

theorem sameFold (is) : fold is same = bot := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [fold,ih,sameId i cb cb]

def first (n) := joinD same (pulse n)
def challenge (n) := row (first n) same same same
theorem closedFirst (n) : Closed (first n) := cj cs (cp _)
theorem clean (n) : good (challenge n) := by
  intro j; cases j
  exact closedFirst _
  all_goals exact cs

theorem hidden {n} {W : World} (e : ¬ W (n+1)) :
    holds (tests W True) K answers (challenge n) := by
  unfold K; rw [testP]
  intro i hi x hx y hy p
  have m : ¬ Fits (codes.get i) [Tags.token n] :=
    fun g => e ((Tags.privateToken (i := n) (g _ (by simp))) ▸ hi)
  have u : act (atTag (challenge n) i x) y = y := by
    funext j
    cases j with
    | a =>
      change ap (ap (ap (joinD same (pulse n)) (codes.get i)) (x .a)) (y .a) = _
      rw [combine,pulse,Tags.miss _ _ (codes.valid _) m,combine,apBot,combine,apBot]
      have z : joinD (y .a) bot = y .a := by funext v; simp [joinD,bot]
      exact (congrArg (fun t => joinD t bot) (sameId i (hx .a) (hy .a))).trans z
    | b => exact sameId i (hx .b) (hy .b)
    | c => exact sameId i (hx .c) (hy .c)
    | d => exact sameId i (hx .d) (hy .d)
  rw [u]; exact p

theorem visible {n is} (m : n+1 ∈ is) : fold is (first n) .ground := by
  induction is with
  | nil => contradiction
  | cons i is ih =>
    rw [fold,first,obs,combine,combine,combine]
    rcases List.mem_cons.mp m with rfl | u
    · apply Or.inr
      have g := bitOne.mp (show bit (obs (pulse n) (n+1) bot) = 1 from
        ((Square.spike (W := Tags.allTags) n).2 _ trivial bot cb).trans (by simp [delta]))
      exact ⟨[],(closedAp (closedAp (cp _) _) _) (Ent.arrow (a := .ground)
        (b := .arr [] .ground) (by simp [dom]) Ent.refl) g,by simp [Fits]⟩
    · apply Or.inl
      change ap (obs same i bot) (fold is (first n)) .ground
      rw [sameId i cb (foldClosed is (closedFirst _))]
      exact ih u

theorem requiresAll {is W} (h : passes W (chain is)) {n} (m : n+1 ∈ is) : W (n+1) := by
  apply Classical.byContradiction
  intro e
  have b : balance (act (chain is) (challenge n)) := h _ (clean n) (hidden e)
  rw [compute is (clean n)] at b
  simp [balance,challenge,row,sameFold,bitOne.mpr (visible m)] at b

end
end F17.Chain
