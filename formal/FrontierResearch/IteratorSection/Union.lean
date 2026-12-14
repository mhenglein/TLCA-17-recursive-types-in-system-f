import FrontierResearch.IteratorSection.Record

namespace F17.IteratorSection
open Pure.Model Diagonal CarrierAmplification
open Tags (ap absD eval cb cp bot initial)
open FiniteSpecialisation.Relative (T)

def forbidden (W : Policy) (b c : Ty) (f : D) : Tags.Can where
  holds y :=
    (∀ x, Closed x → y = record (code c) bot (copy x) → covers W c x) ∧
    y ≠ record (code b) f (echo c)
  base := ⟨fun _ _ e => False.elim (ExactStep.present _ _ _ _ e.symm),
    fun e => ExactStep.present _ _ _ _ e.symm⟩

variable {u b c : Ty} {η π : Tm} {W : Policy}

def test (u η π c) := view π vv step (judge (encoder u η π) c)

theorem records (s : Embeds 0 M u η π) (hc : c.ok 0) (a : menu W (encoder u η π) π)
    (h : ¬ represented W b c) :
    holds W (FiniteSpecialisation.Joint.K (.var 0))
      (Tags.extendAt 0 (forbidden W b c (test u η π c)) initial) step := by
  intro i _ q v f cf hf p cp' hp
  rw [run (show Closed (code i) from cp _) cf cp']
  constructor
  · intro x cx e
    obtain ⟨rfl,_,rfl⟩ := fields e
    have r := hp vv validVV Tags.tiny (free a _) bot cb rfl
    rw [copyAt _ _ cb] at r
    exact ⟨q,v,r⟩
  intro e
  obtain ⟨rfl,rfl,rfl⟩ := fields e
  apply h
  refine ⟨q,v,fun x cx => ⟨fun w => ?_,?_⟩⟩
  · exact (hf _ cx w).1 x cx (child s _ cx)
  rintro ⟨r,k,z⟩
  have y := hp _ hc _ k _ cx z
  rwa [echoAt _ _ cx,if_pos rfl] at y

theorem required (s : Embeds 0 M u η π) (hc : c.ok 0) (a : menu W (encoder u η π) π)
    (v : holds W u initial (query (encoder u η π) b c)) : represented W b c := by
  apply Classical.byContradiction
  intro h
  have z := (membership s a (closedRequest b (judge (encoder u η π) c) (echo c))).mp v
  have y := z vv validVV _ (free a _) step stepClosed (records s hc a h)
  rw [runCore _ _ _ _ _ _ stepClosed (judgeClosed _ _) (echoClosed _),
    run (show Closed (code b) from cp _) (viewClosed _ _ _ _) (echoClosed _)] at y
  exact y.2 rfl

theorem enough {u e d} (v : Has 0 [] e (.arr (T u) u))
    (hb : b.ok 0) (hc : c.ok 0) (a : menu W e d) (r : represented W b c) :
    holds W u initial (query e b c) := by
  have up := program a (fun _ h => h.2.2.1) v
  apply up _ (closedRequest _ _ _)
  apply (access hb a (judgeClosed _ _) (echoClosed _)).mpr
  obtain ⟨q,hq,g⟩ := r
  refine ⟨q,hq,?_,?_⟩
  · intro x cx k
    rw [judge,eval (innerFin _ _) cx,CarrierAmplification.inner]
    apply up _ (closedRequest _ _ _)
    apply (access hc a cb (copyClosed cx)).mpr
    obtain ⟨w,hw,p⟩ := (g x cx).mp k
    refine ⟨w,hw,?_,?_⟩
    · intro _ _ _
      rw [Tags.apBot]
      exact basic _ _ _
    intro _ _ _ _ _ h _
    rwa [copyAt _ _ h]
  intro i _ v hv x cx k
  rw [echoAt _ _ cx]
  split
  · subst i
    exact (g _ cx).mpr ⟨v,hv,k⟩
  exact q.base

theorem observes (s : Embeds 0 M u η π) (hb : b.ok 0) (hc : c.ok 0)
    (a : menu W (encoder u η π) π) :
    holds W u initial (query (encoder u η π) b c) ↔ represented W b c :=
  ⟨required s hc a,enough (encoderHas s) hb hc a⟩

end F17.IteratorSection
