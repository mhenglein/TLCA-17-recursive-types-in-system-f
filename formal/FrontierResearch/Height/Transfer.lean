import FrontierResearch.Height.Node

namespace F17.Height
open Pure.Model Tags
open Tags.Boundary (finId)
open Square (obs)

/-- v can be observed below a constructor already contained in u.
The predecessor p is any closed value, even one failing P(T). -/
def below (z : Codes) (W : World) (C : D) (v u : D) : Prop :=
  ∃ p, Closed p ∧ sub (ap C p) u ∧ ∃ i, W i ∧ ∃ b, Closed b ∧ sub v (see z p i b)

def observes (R : D) := ap (ap R bot) algebra

variable {n : Nat} {t : Ty} {c r : Tm} {ξ ρ : Env} {z : Codes} {W : World}

/-- Substitute arbitrary values for the two free term variables.
Keep the same environment under every occurrence of C and R. -/
theorem expose (law : Algebra.Law t c r) (g : Valid ξ) (q : Valid ρ)
    {p} (hp : Closed p) :
    let F := observes (val r ξ ρ)
    ap F (ap (val c ξ ρ) p) = node (branches F p) := by
  let ξ' := insert 0 bot ξ
  let ρ' := insert 0 p (insert 0 algebra ρ)
  have u : Valid ξ' := by rw [show ξ' = push bot ξ from insert_zero _ _]; exact g.pushD cb
  have v : Valid ρ' := by
    unfold ρ'
    rw [insert_zero,insert_zero]
    exact (q.pushD algebraClosed).pushD hp
  have e := sound law u v
  have lift (m) : val (Algebra.under m) ξ' ρ' = val m ξ ρ := by
    unfold Algebra.under ξ' ρ'
    rw [upTm,upTm,upTy]
  have eq : val (Algebra.foldAt r) ξ' ρ' = observes (val r ξ ρ) := by
    change ap (ap (val (Algebra.under r) ξ' ρ') bot) algebra = _
    rw [lift]; rfl
  change ap (val (Algebra.foldAt r) ξ' ρ') (ap (val (Algebra.under c) ξ' ρ') p) =
    ap (ap (ap (ap algebra (tag (t.liftAt 0) ξ')) (val (.inst ident (t.liftAt 0)) ξ' ρ'))
      (val (Algebra.foldAt r) ξ' ρ')) p at e
  rw [eq,lift] at e
  exact e.trans (run (closedTag _ u) (closedVal _ u v)
    (closedAp (closedAp (closedVal r g q) _) _) hp)

/-- A step below a code gives a step below its observation. -/
theorem mapped {C F : D}
    (eq : ∀ p, Closed p → ap F (ap C p) = node (branches F p))
    {a b} (s : below z W C a b) : edge z W (ap F a) (ap F b) := by
  obtain ⟨p,hp,l,i,w,x,hx,m⟩ := s
  have h : sub (node (branches F p)) (ap F b) := by
    rw [← eq p hp]
    exact (sub.refl F).app l
  refine ⟨h.look _ _ _ (mark _),i,w,x,hx,?_⟩
  have k : sub (branches F p) (field (ap F b)) := by
    have e : sub (field (node (branches F p))) (field (ap F b)) := h.look 2 bot
    rwa [project] at e
  refine (sub.trans ?_ (k.seeAt z i x))
  rw [atBranch _ _ _ _ hx]
  exact (sub.refl F).app m

theorem pull {F : D → D} {s h : D → D → Prop}
    (map : ∀ a b, s a b → h (F a) (F b)) {v} (a : Acc h v) :
    ∀ u, F u = v → Acc s u := by
  induction a with
  | intro x _ ih =>
    rintro u rfl
    exact .intro _ (fun y t => ih (F y) (map y u t) y rfl)

theorem accessible (hr : Has n [] r (RType t)) (law : Algebra.Law t c r)
    (g : Valid ξ) (q : Valid ρ) (w : W 0) (l : Allowed z W ξ)
    {σ y} (hy : Closed y) (ok : holds z W t σ y) :
    Acc (below z W (val c ξ ρ)) y := by
  have f := fundamental (σ := σ) hr w g q l (by intro i a e; simp at e)
  have h := f 0 w (trees z W) algebra algebraClosed (step z W t σ) y hy
    (by rw [weaken]; exact ok)
  rw [z.zero] at h
  exact pull (F := ap (observes (val r ξ ρ))) (h := edge z W)
    (fun _ _ a => mapped (fun _ hp => expose law g q hp) a) h y rfl

end F17.Height
