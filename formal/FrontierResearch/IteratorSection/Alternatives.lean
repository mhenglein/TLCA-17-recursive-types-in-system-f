import FrontierResearch.IteratorSection.Union

/-! Two bad iterator values. Each has one answer tag at which
it fails. The encoder can avoid either tag separately. -/
namespace F17.IteratorSection.Alternatives
open Pure.Model Diagonal CarrierAmplification
open Tags (ap absD closedAbs closedAp eval bot cb cp initial)
open Tags.Boundary (finId)
open PositiveRequests (one dispatch atCode atBot)
open Positions (big bigAp)

def policy (b : Ty) : Policy := fun i q => i = b → q = one vv ∨ q = one I

def bad (i : Ty) := absD fun t _ => t (key i)
theorem finite (i) : Tags.Fin (fun t _ => t (key i)) := fun t _ => finId t _
theorem good (i) : Closed (bad i) :=
  closedAbs (finite _) fun _ _ _ _ _ h => h

theorem inspect (i t k) : ap (ap (bad i) (code t)) k = if t = i then big else bot := by
  rw [bad,eval (finite _) (show Closed (code t) from cp _)]
  split
  · subst t
    have e : (fun _ : Tok => code i (key i)) = big :=
      funext fun _ => propext ⟨fun _ => trivial,fun _ => Ent.refl⟩
    rw [e,bigAp]
  · rename_i ne
    have e : (fun _ : Tok => code t (key i)) = bot :=
      funext fun _ => propext ⟨fun h => ne ((hit _ _).mp h),fun h => False.elim h⟩
    rw [e,Tags.apBot]

def send (η i) := ap (raw I η) (bad i)
def maps (η) := dispatch (send η)

theorem closedMaps (η) : Closed (maps η) :=
  PositiveRequests.closed fun _ => closedAp (closedRaw _ _) _

variable {b u : Ty} {η π : Tm}

structure Private (u : Ty) (η π : Tm) (b : Ty) : Prop where
  legal : wide (encoder u η π) π b
  long : 1 < Probes.width b

theorem chooseTag (u η π) : ∃ b, Private u η π b := by
  let e := encoder u η π
  let r := max 1 (max (Probes.limit e) (Probes.limit π))
  obtain ⟨o,f,w⟩ := Probes.fresh (show Probes.spare r 0 ∈ Probes.supply r 0 by simp [Probes.supply])
  have z := Nat.max_lt.mp w
  exact ⟨_,⟨o,f,(Nat.max_lt.mp z.2).1,(Nat.max_lt.mp z.2).2⟩,z.1⟩

theorem available (h : Private u η π b) : menu (policy b) (encoder u η π) π :=
  fun _ v _ e => False.elim (v (e.symm ▸ h.legal))

theorem rejected (h : Private u η π b) {i : Ty} (v : i = vv ∨ i = I) :
    ¬ holds (policy b) M initial (bad i) := by
  have o : i.ok 0 := by rcases v with rfl|rfl <;> simp [Ty.ok,vv,I]
  have l : Probes.width i ≤ 1 := by rcases v with rfl|rfl <;> decide
  have m : policy b i Tags.tiny :=
    fun e => False.elim (Nat.not_lt_of_ge l (e.symm ▸ h.long))
  intro k
  have q : ap (ap (bad i) (code i)) bot = bot := k i o _ m _ cb (basic _ _ _)
  rw [inspect,if_pos rfl] at q
  exact show bot .ground from q ▸ (show big .ground from trivial)

variable (s : Embeds 0 M u η π)
include s

theorem refused (h : Private u η π b) : ¬ fits (policy b) u b (maps η) bot := by
  rintro ⟨q,hq,j,_⟩
  have a : ∃ i, (i = vv ∨ i = I) ∧ q.holds (code i) := by
    rcases hq rfl with rfl|rfl
    · exact ⟨vv,.inl rfl,.inr rfl⟩
    · exact ⟨I,.inr rfl,.inr rfl⟩
  obtain ⟨i,v,r⟩ := a
  have t := j (code i) (cp _) r
  rw [maps,atCode] at t
  have z := program (available h) (fun _ u => u.2.2.2) s.decode _
    (closedAp (closedRaw I η) (bad i)) t
  rw [IteratorSection.inverse s (good i)] at z
  exact rejected h v z

theorem accepted (h : Private u η π b) :
    holds (policy b) u initial (image u η π (request b (maps η) bot)) := by
  apply (membership s (available h) (closedRequest _ _ _)).mpr
  intro t _ q _ k ck hk
  rw [runCore _ _ _ _ _ _ ck (closedMaps _) cb]
  have alt : ∃ i, (i = vv ∨ i = I) ∧ t ≠ i := by
    by_cases e : t = vv
    · exact ⟨I,.inr rfl,by rw [e]; decide⟩
    exact ⟨vv,.inl rfl,e⟩
  obtain ⟨i,v,w⟩ := alt
  have a : policy b b (one i) := fun _ => v.imp (congrArg one) (congrArg one)
  apply hk b h.legal.1 (one i) a _ (viewClosed _ _ _ _) _ bot cb (basic _ _ _)
  rintro _ cx (rfl|rfl)
  · rw [viewAt _ _ _ _ cx,maps,atBot,observe,strict s,Tags.apBot,Tags.apBot]
    exact q.base
  rw [viewAt _ _ _ _ cx,maps,atCode,observe,send,IteratorSection.inverse s (good i),
    inspect,if_neg w]
  exact q.base

theorem gap :
    ∃ b, wide (encoder u η π) π b ∧ menu (policy b) (encoder u η π) π ∧
      holds (policy b) u initial (image u η π (request b (maps η) bot)) ∧
      ¬ fits (policy b) u b (maps η) bot := by
  obtain ⟨b,h⟩ := chooseTag u η π
  exact ⟨b,h.legal,available h,accepted s h,refused s h⟩

theorem noDecoder {d} :
    ¬ Embeds 0 (FiniteSpecialisation.Relative.T u) u (encoder u η π) d := by
  intro z
  let e := encoder u η π
  let r := max 1 (max (Probes.limit e) (max (Probes.limit π) (Probes.limit d)))
  let b := Probes.spare r 0
  obtain ⟨o,f,w⟩ := Probes.fresh (show b ∈ Probes.supply r 0 by simp [b,Probes.supply])
  obtain ⟨l,k⟩ := Nat.max_lt.mp w
  obtain ⟨m,t⟩ := Nat.max_lt.mp k
  have h : Private u η π b := ⟨⟨o,f,m,(Nat.max_lt.mp t).1⟩,l⟩
  have a : wide e d b := ⟨o,f,m,(Nat.max_lt.mp t).2⟩
  have v : menu (policy b) e d := fun _ n _ eq => False.elim (n (eq.symm ▸ a))
  exact refused s h ((exactChoice z a v (closedMaps _) cb).mp (accepted s h))

end F17.IteratorSection.Alternatives
