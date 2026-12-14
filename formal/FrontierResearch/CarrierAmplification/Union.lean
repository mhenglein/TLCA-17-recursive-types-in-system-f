import FrontierResearch.CarrierAmplification.Slot

/-! The two tags can coincide. The test graph does not depend on
either menu, which need not be inhabited or closed under unions. -/
namespace F17.CarrierAmplification
open Pure.Model Diagonal FiniteSpecialisation.Relative
open Tags (Can ap cb bot cp initial closedAp absD closedAbs finAp constFin eval)
open Tags.Boundary (finId)

def covers (W : Policy) (i : Ty) (x : D) := ∃ u, W i u ∧ u.holds x

def copy (x : D) := absD fun _ => absD fun _ => x
theorem copyClosed {x : D} (h : Closed x) : Closed (copy x) :=
  closedAbs (constFin _) fun _ _ => closedAbs (constFin _) fun _ _ => h
theorem copyFin : Tags.Fin copy := fun y a => finId y (cod (cod a))
theorem copyAt (x i) {z} (hz : Closed z) : ap (ap (copy x) (code i)) z = x := by
  rw [copy,eval (constFin _) (show Closed (code i) from cp _),eval (constFin _) hz]

def inner (e : Tm) (c : Ty) (x : D) := ap (raw I e) (request c bot (copy x))
theorem innerFin (e c) : Tags.Fin (inner e c) := by
  apply finAp (constFin _)
  intro y a
  exact finAp (constFin _) copyFin y (cod (cod a))

def judge (e c) := absD (inner e c)
theorem judgeClosed (e c) : Closed (judge e c) :=
  closedAbs (innerFin _ _) fun _ _ => closedAp (closedRaw _ _) _

variable {n b c : Ty} {e d : Tm} {W : Policy}

theorem recognizes (h : Embeds 0 (T n) n e d) (hc : wide e d c) (a : menu W e d)
    {x} (hx : Closed x) :
    holds W n initial (ap (judge e c) x) ↔ covers W c x := by
  rw [judge,eval (innerFin _ _) hx,inner,exactChoice h hc a cb (copyClosed hx)]
  constructor
  · rintro ⟨q,hq,_,p⟩
    have z := p vv validVV Tags.tiny (free a _) bot cb rfl
    rw [copyAt _ _ cb] at z
    exact ⟨q,hq,z⟩
  · rintro ⟨q,hq,u⟩
    refine ⟨q,hq,?_,?_⟩
    · intro _ _ _
      rw [Tags.apBot]
      exact basic _ _ _
    · intro i _ v _ z hz _
      rw [copyAt _ _ hz]
      exact u

def echo (c : Ty) := absD fun t => absD fun z a => t (key c) ∧ z a
theorem echoFin (c) : Tags.Fin (fun t => absD fun z a => t (key c) ∧ z a) := by
  intro x a
  exact both (finId x (key c)) (constFin (hull (dom a)) x (cod a))
theorem argFin (c) (t : D) : Tags.Fin (fun z a => t (key c) ∧ z a) :=
  fun x a => both (constFin t x (key c)) (finId x a)
theorem echoClosed (c) : Closed (echo c) :=
  closedAbs (echoFin _) fun _ _ => closedAbs (argFin _ _) fun _ hz _ _ h k =>
    ⟨k.1,hz h k.2⟩

theorem echoAt (c i) {z} (hz : Closed z) :
    ap (ap (echo c) (code i)) z = if i = c then z else bot := by
  rw [echo,eval (echoFin _) (show Closed (code i) from cp _),eval (argFin _ _) hz]
  funext a
  split <;> simp_all [bot]

def represented (W : Policy) (b c : Ty) :=
  ∃ q, W b q ∧ ∀ x, Closed x → (q.holds x ↔ covers W c x)

def query (e : Tm) (b c : Ty) := ap (raw I e) (request b (judge e c) (echo c))
theorem queryClosed (e b c) : Closed (query e b c) := closedAp (closedRaw _ _) _

/-- One fixed graph observes membership of the union at c in
the menu at b, with equality restricted to closed values. -/
theorem observes (h : Embeds 0 (T n) n e d) (hb : wide e d b) (hc : wide e d c)
    (a : menu W e d) : holds W n initial (query e b c) ↔ represented W b c := by
  rw [query,exactChoice h hb a (judgeClosed _ _) (echoClosed _)]
  constructor
  · rintro ⟨q,hq,j,p⟩
    refine ⟨q,hq,fun x hx => ⟨fun k => (recognizes h hc a hx).mp (j x hx k),?_⟩⟩
    rintro ⟨v,hv,t⟩
    have k := p c hc.1 v hv x hx t
    rwa [echoAt _ _ hx,if_pos rfl] at k
  · rintro ⟨q,hq,eq⟩
    refine ⟨q,hq,fun x hx k => (recognizes h hc a hx).mpr ((eq x hx).mp k),?_⟩
    intro i _ v hv x hx k
    rw [echoAt _ _ hx]
    split
    · subst i
      exact (eq _ hx).mpr ⟨v,hv,k⟩
    · exact q.base

end F17.CarrierAmplification
