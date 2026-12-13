import FrontierResearch.BooleanPairing.Wide
import FrontierResearch.BooleanPairing.Orbit

namespace F17.BooleanPairing.Sites
open Pure.Model Square Fibre Instances Rectangles Orbit F17.Stream
open Tags (val closedVal ap bot cb)

def Pass (W : Policy) (Γ : List Ty) (p : Tm) (t : Ty) :=
  ∀ ρ : Slot → Env, (∀ j, Valid (ρ j)) → matchesEnv W start Γ ρ →
    holds W t start (fun j => val p Raw.empty (ρ j))

variable {p l r : Tm} {t : Ty} {W : Policy} {n : Nat}

structure Sound (W : Policy) (t : Ty) (p l r : Tm) : Prop where
  encode : Pass W [t,t] p t
  left : Pass W [] l (.arr t t)
  right : Pass W [] r (.arr t t)

def stream (p : Tm) : Nat → D
  | 0 => join p hi bot
  | k+1 => join p bot (stream p k)

theorem validStream (p k) : Closed (stream p k) := by
  induction k with
  | zero => exact Orbit.good _ (Tags.cp _) cb
  | succ _ ih => exact Orbit.good _ cb ih

theorem exactTest (h : Pair n t p l r) (s : Sound W t p l r)
    {x y u v} (a : Closed x) (b : Closed y) (c : Closed u) (d : Closed v) :
    holds W t start (two (join p x y) (join p u v)) ↔
    holds W t start (two x u) ∧ holds W t start (two y v) := by
  let ρ := fun j => Orbit.inputs (two x u j) (two y v j)
  have g : ∀ j, Valid (ρ j) := fun j => Orbit.valid (goodTwo a c j) (goodTwo b d j)
  let z := fun j => val p Raw.empty (ρ j)
  have eq : two (join p x y) (join p u v) = z := by funext j; cases j <;> rfl
  rw [eq]
  constructor
  · intro q
    have gz : Square.good z := fun j => closedVal p Raw.valid (g j)
    have i := s.left ρ g (by intro i t e; simp at e) z gz q
    have k := s.right ρ g (by intro i t e; simp at e) z gz q
    rw [show act (fun j => val l Raw.empty (ρ j)) z = two x u from
      funext fun j => Tags.sound h.fst Raw.valid (g j)] at i
    rw [show act (fun j => val r Raw.empty (ρ j)) z = two y v from
      funext fun j => Tags.sound h.snd Raw.valid (g j)] at k
    exact ⟨i,k⟩
  · intro q
    apply s.encode ρ g
    intro i w e
    match i with
    | 0 => simp at e; subst w; exact q.2
    | 1 => simp at e; subst w; exact q.1
    | j+2 => simp at e

theorem exclude (h : Pair n t p l r) (s : Sound W t p l r)
    (w : W 0 least) (a : ready (interp W t start)) : False := by
  have lo : holds W t start (two bot bot) := by
    rw [show two bot bot = diag bot by funext j; cases j <;> rfl]
    exact basic _ _ _
  have hiTest : holds W t start (two hi hi) := by
    rw [show two hi hi = diag hi by funext j; cases j <;> rfl]
    exact a.2
  have ch : Closed hi := Tags.cp _
  have self (k) : holds W t start (two (stream p k) (stream p k)) := by
    induction k with
    | zero => exact (exactTest h s ch cb ch cb).mpr ⟨hiTest,lo⟩
    | succ i ih => exact (exactTest h s cb (validStream p i) cb (validStream p i)).mpr ⟨lo,ih⟩
  have diff {i j} (lt : i < j) : ¬ holds W t start (two (stream p i) (stream p j)) := by
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => omega
      | succ j => exact fun q => separates w t ((exactTest h s ch cb cb (validStream p j)).mp q).1
    | succ i ih =>
      cases j with
      | zero => omega
      | succ j =>
        intro q
        exact ih (Nat.lt_of_succ_lt_succ lt)
          ((exactTest h s cb (validStream p i) cb (validStream p j)).mp q).2
  obtain ⟨R,f,e⟩ := a.1
  obtain ⟨i,j,lt,q⟩ := repeatRow f (stream p)
  apply diff lt
  apply (e _).mpr
  change R (stream p i) (stream p j)
  rw [q]
  exact (e _).mp (self j)

theorem allPass {Γ} (h : Has n Γ p t) : Pass Wide.W Γ p t :=
  fun _ g e => Wide.typing h Raw.valid g (fun _ => ⟨0,Wide.low,rfl⟩) e

theorem noStable {m} (s : stable m t) (h : Pair n t p l r) : False :=
  exclude h ⟨allPass h.pair,allPass h.left,allPass h.right⟩ Wide.low (Wide.finite s)

theorem eventuallyPass {Γ} (h : Has n Γ p t) (a : ¬ bad 0 n Γ p) :
    Eventually (fun m us => Pass (Rectangles.policy m us) Γ p t) := by
  apply (Rectangles.typing h a).map
  intro m us f ρ g e
  exact f _ _ _ Raw.valid g (fun _ => ⟨0,(validTests m us).low,rfl⟩) (fun _ _ => rfl) e

theorem site (h : Pair n t p l r) :
    bad 0 n [t,t] p ∨ bad 0 n [] l ∨ bad 0 n [] r := by
  apply Classical.byContradiction
  intro a
  obtain ⟨m,us,x,y,z⟩ := ((eventuallyPass h.pair (fun u => a (.inl u))).both
    ((eventuallyPass h.left (fun u => a (.inr (.inl u)))).both
      (eventuallyPass h.right (fun u => a (.inr (.inr u)))))).witness
  exact exclude h ⟨x,y,z⟩ (validTests m us).low
    (complete (entriesOK m us) t (fun _ => readyLeast))

end F17.BooleanPairing.Sites
