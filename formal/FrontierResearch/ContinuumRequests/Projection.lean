import FrontierResearch.ContinuumRequests.Counting

/-! Observe at the main coordinate only. Keep all legal
instantiations and whole passing rows of independent inputs. -/
namespace F17.ContinuumRequests
open Pure.Model
open Tags (ap)
open Diagonal (code)

/-- Positions outside the intervening block. The low l variables
are bound locally, the high ones belong to a fixed environment. -/
def apart (l d : Nat) : Ty → Prop
  | .var i => i < l ∨ l+d ≤ i
  | .arr a b => apart l d a ∧ apart l d b
  | .all b => apart (l+1) d b

def equalAway (l d : Nat) (σ τ : Assignment) :=
  ∀ i, i < l ∨ l+d ≤ i → σ i = τ i

variable {l d k : Nat} {σ τ ρ : Assignment} {t : Ty} {W : Policy}

theorem under (h : equalAway l d σ τ) (q) :
    equalAway (l+1) d (extendAt 0 q σ) (extendAt 0 q τ) := by
  intro i v
  cases i with
  | zero => rfl
  | succ i => exact h i (by omega)

theorem unaffected (W) (u : apart l d t) (h : equalAway l d σ τ) :
    holds W t σ = holds W t τ := by
  induction t generalizing l σ τ with
  | var i => simp [holds,h i u]
  | arr _ _ a b => simp only [holds,a u.1 h,b u.2 h]
  | all _ b =>
    funext x
    simp only [holds,fun q => b (l:=l+1) u (under h q)]

def reader (k l d : Nat) : Ty → Prop
  | .var i => i = k
  | .arr a b => apart l d a ∧ reader k l d b
  | .all b => reader (k+1) (l+1) d b

def outcomes (W : Policy) : Ty → Assignment → D → Palette
  | .var _, _, x => fun r => x = out r
  | .arr a b, σ, x => fun r =>
    ∃ y, good y ∧ holds W a σ y ∧ outcomes W b σ (ap x (y .main)) r
  | .all b, σ, x => fun r =>
    ∃ i : Ty, i.ok 0 ∧ ∃ q, W i q ∧ outcomes W b (extendAt 0 q σ) (ap x (code i)) r

variable {s : Palette} {x : Row} {i : Index}

theorem projection (a : reader k l d t) (h : equalAway l d σ τ) (v : τ k = full s)
    (p : holds W t τ x) : contains (outcomes W t σ (x .main)) s := by
  intro r
  induction t generalizing k l σ τ x with
  | var j =>
    change j = k at a
    subst j; simp only [holds,v] at p
    exact inside p
  | arr b _ _ ih =>
    rintro ⟨y,g,z,u⟩
    rw [unaffected W a.1 h] at z
    exact ih a.2 h v (p y g z) u
  | all _ ih =>
    rintro ⟨j,o,q,g,u⟩
    exact ih (k:=k+1) (l:=l+1) a (under h q) v (p j o q g) u

theorem retain (a : reader k l d t) (h : equalAway l d σ τ) (b : equalAway l d σ ρ)
    (v : τ k = full s) (w : ρ k = minus s i)
    (p : holds W t τ x) (e : ¬ outcomes W t σ (x .main) i) : holds W t ρ x := by
  induction t generalizing k l σ τ ρ x with
  | var j =>
    change j = k at a
    subst j; simp only [holds,v,w] at p ⊢
    exact leftOver p e
  | arr _ _ _ ih =>
    intro y g z
    rw [← unaffected W a.1 b] at z
    have r := z
    rw [unaffected W a.1 h] at r
    exact ih a.2 h b v w (p y g r) (fun f => e ⟨y,g,z,f⟩)
  | all _ ih =>
    intro j o q g
    exact ih (k:=k+1) (l:=l+1) a (under h q) (under b q) v w
      (p j o q g) (fun f => e ⟨j,o,q,g,f⟩)

def mask (d : Nat) (σ : Assignment) : Assignment :=
  fun i => if i < d then top else σ (i-d)
def follows (d : Nat) (σ τ : Assignment) := ∀ i, τ (i+d) = σ i
theorem follow (g : follows d σ τ) (q) : follows (d+1) σ (extendAt 0 q τ) :=
  fun i => by rw [← Nat.add_assoc]; exact g i

theorem agreesAbove (g : follows d σ τ) : equalAway 0 d (mask d σ) τ := by
  intro i e
  unfold mask
  rw [if_neg (by omega),← g,Nat.sub_add_cancel (by omega)]

def reach (W : Policy) (σ : Assignment) (p : Entry) : Palette :=
  outcomes W p.1 (mask p.2.1 σ) p.2.2.val

def cover (W : Policy) (σ : Assignment) (l : List Entry) : Palette :=
  fun r => ∃ p ∈ l, reach W σ p r

def exceptional (W : Policy) (σ : Assignment) : Family := fun s => ∃ l, cover W σ l = s

theorem rare (W σ) : sparse (exceptional W σ) := enumerate _

end F17.ContinuumRequests
