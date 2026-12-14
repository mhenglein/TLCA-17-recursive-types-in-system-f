import FrontierResearch.StagedRequests.Request

/-! The two-tag query observes a whole increasing relation from
the present stage onwards. No policy depends on the results. -/
namespace F17.StagedRequests
open Pure.Model Growth FiniteSpecialisation.Relative
open Diagonal (vv validVV code)
open Tags (bot cb cp ap absD closedAp closedAbs finAp constFin eval)
open CarrierAmplification (copy copyClosed copyAt copyFin echo echoClosed echoAt)

def covers (W : Policy) (c : Ty) (k : Nat) (x : Row) := ∃ q, W c q ∧ q.holds k x

def inner (e : Tm) (c : Ty) (x : D) :=
  ap (program e) (CarrierAmplification.request c bot (copy x))

theorem innerFin (e c) : Tags.Fin (inner e c) := by
  apply finAp (constFin _)
  intro y a
  exact finAp (constFin _) copyFin y (cod (cod a))

def judge (e c) := diag (absD (inner e c))
theorem goodJudge (e c) : good (judge e c) := fun _ =>
  closedAbs (innerFin _ _) fun _ _ => closedAp (Diagonal.closedRaw _ _) _

variable {n b c : Ty} {W : Policy} {e d : Tm} {m : Nat}

theorem recognizes (h : Embeds 0 (T n) n e d) (hc : c.ok 0) (a : free W)
    {x} (hx : good x) : holds W n initial m (act (judge e c) x) ↔ covers W c m x := by
  have u : act (judge e c) x = encode e (request c (diag bot) (fun j => copy (x j))) :=
    funext fun j => eval (innerFin _ _) (hx j)
  have v (i) {z} (hz : good z) : act (act (fun j => copy (x j)) (diag (code i))) z = x :=
    funext fun j => copyAt _ _ (hz j)
  rw [u,exactChoice h hc a goodBot (fun j => copyClosed (hx j))]
  constructor
  · rintro ⟨q,hq,_,p⟩
    have z := p m (Nat.le_refl _) vv validVV top (a.1 _) m (Nat.le_refl _) _ goodBot trivial
    rw [v _ goodBot] at z
    exact ⟨q,hq,z⟩
  · rintro ⟨q,hq,z⟩
    refine ⟨q,hq,?_,?_⟩
    · intro _ _ _ _ _
      rw [actBot]
      exact basic _ _ _ _
    · intro k l _ _ _ _ t r _ hz _
      rw [v _ hz]
      exact q.later (Nat.le_trans l r) z

def represented (W : Policy) (b c : Ty) (m : Nat) :=
  ∃ q, W b q ∧ ∀ k, m ≤ k → ∀ x, good x → (q.holds k x ↔ covers W c k x)

def query (e b c) := encode e (request b (judge e c) (diag (echo c)))

theorem echoed (c i) {z} (hz : good z) :
    act (act (diag (echo c)) (diag (code i))) z = if i = c then z else diag bot := by
  funext j
  change ap (ap (echo c) (code i)) (z j) = _
  rw [echoAt _ _ (hz j)]
  split <;> rfl

theorem observes (h : Embeds 0 (T n) n e d) (hb : b.ok 0) (hc : c.ok 0) (a : free W) :
    holds W n initial m (query e b c) ↔ represented W b c m := by
  rw [query,exactChoice h hb a (goodJudge _ _) (show good (diag (echo c)) from fun _ => echoClosed _)]
  constructor
  · rintro ⟨q,hq,j,p⟩
    refine ⟨q,hq,fun k l x hx => ⟨fun t => (recognizes h hc a hx).mp (j k l x hx t),?_⟩⟩
    rintro ⟨v,hv,t⟩
    have u := p k l c hc v hv k (Nat.le_refl _) x hx t
    rwa [echoed _ _ hx,if_pos rfl] at u
  · rintro ⟨q,hq,w⟩
    refine ⟨q,hq,fun k l x hx t => (recognizes h hc a hx).mpr ((w k l x hx).mp t),?_⟩
    intro k l i _ v hv r s x hx t
    rw [echoed _ _ hx]
    split
    · subst i
      exact (w r (Nat.le_trans l s) x hx).mpr ⟨v,hv,t⟩
    · exact q.base _

end F17.StagedRequests
