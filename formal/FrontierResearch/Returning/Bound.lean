import FrontierResearch.Returning.Spine

namespace F17.Returning
open Pure.Model Square
open Tags (World codes bot cb ap apBot point cp token supply miss privateToken val closedVal closedAp sound)


def test : Ty → Tok
  | .var _ => .ground
  | .arr _ b => .arr [] (test b)
  | .all b => .arr (if endsAt 0 b then [] else [token (cost b)]) (test b)

def attempt (t) := diag (point (test t))
def small : Can := ⟨fun p => p = diag bot,rfl⟩
def start : Assignment := fun _ => small
def finalSmall (t : Ty) (σ : Assignment) := ∀ j, endsAt j t = true → σ j = small

theorem nextSmall {b σ} (h : finalSmall (.all b) σ) {c} (e : endsAt 0 b = true → c = small) :
    finalSmall b (extendAt 0 c σ) := by
  intro i p
  cases i with
  | zero => exact e p
  | succ i => exact h i p

theorem emptyArgs (a) {u} (g : good u) :
    act (diag (point (.arr [] a))) u = diag (point a) :=
  funext fun j => supply [] a (g j) (by simp [Fits])

theorem missing (a i j) (e : j ≠ i+1) :
    act (diag (point (.arr [token i] a))) (diag (codes.get j)) = diag bot :=
  funext fun _ => miss _ _ (codes.valid j) (fun h => e (privateToken (h _ (by simp))))

theorem given (a i) :
    act (diag (point (.arr [token i] a))) (diag (codes.get (i+1))) = diag (point a) := by
  apply funext
  intro j
  apply supply _ _ (codes.valid _)
  simp only [Fits,List.mem_singleton]
  intro v hv; subst v; exact Ent.refl

theorem needs {W t σ} (h : ¬ check W t σ (attempt t)) :
    ∀ i, i < cost t → W (i+1) := by
  induction t generalizing σ with
  | var => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  | arr a b _ hb =>
    apply hb (σ := σ)
    intro p; apply h
    intro u hu _
    rw [attempt,test,emptyArgs _ hu]
    exact p
  | all b hb =>
    intro i hi
    by_cases r : endsAt 0 b = true
    · rw [cost,if_pos r] at hi
      apply Classical.byContradiction
      intro m; apply h
      intro j c _
      rw [attempt,test,if_pos r,emptyArgs _ (u := diag (codes.get j)) (fun _ => codes.valid _)]
      exact Classical.byContradiction (fun e => m (hb (σ := extendAt 0 c σ) e i hi))
    · rw [cost,if_neg r] at hi
      apply Classical.byContradiction
      intro m; apply h
      intro j c g
      rw [attempt,test,if_neg r]
      by_cases u : j = cost b + 1
      · subst j
        rw [given]
        by_cases z : i = cost b
        · subst i; exact False.elim (m g.1)
        · exact Classical.byContradiction
            (fun e => m (hb (σ := extendAt 0 c σ) e i (by omega)))
      · rw [missing _ _ _ u]
        exact Square.basic _ _ _

theorem fails {t σ} (h : finalSmall t σ) : ¬ check every t σ (attempt t) := by
  induction t generalizing σ with
  | var i =>
    change ¬ (σ i).holds _
    rw [h i (by simp [endsAt])]
    intro e
    have eq : point .ground = bot := congrFun (show attempt (.var i) = diag bot from e) .a
    have y : point .ground .ground := Ent.refl
    rw [eq] at y
    exact y
  | arr a b _ hb =>
    intro p
    have e := p (diag bot) (fun _ => cb) (Square.basic _ _ _)
    rw [attempt,test,emptyArgs _ (u := diag bot) (fun _ => cb)] at e
    exact hb h e
  | all b hb =>
    intro p
    by_cases r : endsAt 0 b = true
    · have e := p 0 small (anyZero (W := every) trivial _ _)
      rw [attempt,test,if_pos r,emptyArgs _ (u := diag (codes.get 0)) (fun _ => codes.valid _)] at e
      exact hb (nextSmall h (c := small) (fun _ => rfl)) e
    · have e := p (cost b + 1) total ⟨trivial,Or.inr (Or.inl rfl)⟩
      rw [attempt,test,if_neg r,given] at e
      exact hb (nextSmall h (c := total) (fun a => False.elim (r a))) e

theorem lower (t) (us : List Nat) (size : us.length ≤ cost t) :
    check (fun i => i ∈ 0 :: us) (P t) start (attempt (P t)) := by
  apply Classical.byContradiction
  intro e
  have h : List.range (cost t + 2) ⊆ (0 :: us) := by
    intro j hj
    cases j with
    | zero => simp
    | succ i =>
      have hi := List.mem_range.mp hj
      exact needs e i (by rw [costP]; omega)
  have le := List.nodup_range.length_le_of_subset h
  simp only [List.length_range,List.length_cons] at le
  omega

theorem exclude {n t c d} (p : eligible t) (h : Embeds n (P t) t c d) : False := by
  let ξ : Env := fun _ => bot
  let ρ : Slot → Env := fun j _ => attempt (P t) j
  let run := fun m j => val m ξ (ρ j)
  have g : Valid ξ := fun _ => cb
  have r (j) : Valid (ρ j) := fun _ => cp _
  have program {m u} (a : Has n [] m u) {W : World} (w : W 0) :
      check W u start (run m) :=
    typing a (anyZero w False) g r (fun _ => ⟨0,anyZero w False _,rfl⟩) (by intro i b e; simp at e)
  have pass : check every t start (act (run c) (attempt (P t))) := by
    apply Classical.byContradiction
    intro e
    obtain ⟨us,le,v⟩ := support p e
    let W : World := fun i => i ∈ 0 :: us
    exact v W (by simp [W]) (fun i x => List.mem_cons_of_mem _ x)
      (program h.code (W := W) (by simp [W]) _ (fun _ => cp _) (lower t us le))
  have out := program h.decode (W := every) trivial _
    (fun j => closedAp (closedVal c g (r j)) _) pass
  have e : act (run d) (act (run c) (attempt (P t))) = attempt (P t) :=
    funext fun j => sound h.left g (r j)
  change check every (P t) start (act (run d) (act (run c) (attempt (P t)))) at out
  rw [e] at out
  exact fails (fun _ _ => rfl) out

end F17.Returning
