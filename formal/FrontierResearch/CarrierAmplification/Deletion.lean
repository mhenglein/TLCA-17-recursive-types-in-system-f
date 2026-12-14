import FrontierResearch.CarrierAmplification.Union

/-! The lower policy omits just one predicate up to equality
on closed graphs. The upper one adds a representative of it.
The other tag names the predicate in both policies. -/
namespace F17.CarrierAmplification
open Pure.Model Diagonal FiniteSpecialisation.Relative
open Tags (Can bot cb cp ap initial)

def same (q r : Can) := ∀ x, Closed x → (q.holds x ↔ r.holds x)
def lower (b c : Ty) (r : Can) : Policy :=
  fun i q => (i = b → ¬ same q r) ∧ (i = c → q = r)
def upper (b c : Ty) (r : Can) : Policy :=
  fun i q => lower b c r i q ∨ (i = b ∧ q = r)

variable {n b c : Ty} {r q : Can} {e d : Tm}

theorem two (e d) : ∃ b c, wide e d b ∧ wide e d c ∧ b ≠ c := by
  obtain ⟨b,u⟩ := fresh e d
  let k := Probes.width b
  have p : Probes.spare k 0 ∈ Probes.supply k 0 := by simp [Probes.supply]
  obtain ⟨o,v,h⟩ := Probes.fresh p
  refine ⟨b,_,u,⟨o,v,Nat.lt_trans u.2.2.1 h,Nat.lt_trans u.2.2.2 h⟩,?_⟩
  intro eq
  exact (Nat.ne_of_lt h) (congrArg Probes.width eq)

theorem below (hb : wide e d b) (hc : wide e d c) : menu (lower b c r) e d :=
  fun _ z _ => ⟨fun h => False.elim (z (h.symm ▸ hb)),fun h => False.elim (z (h.symm ▸ hc))⟩

theorem above (hb : wide e d b) (hc : wide e d c) : menu (upper b c r) e d :=
  fun i h q => Or.inl (below hb hc i h q)

theorem absent (ne : b ≠ c) : ¬ represented (lower b c r) b c := by
  rintro ⟨q,hq,g⟩
  apply hq.1 rfl
  intro x hx
  rw [g x hx]
  constructor
  · rintro ⟨v,hv,z⟩
    rwa [← hv.2 rfl]
  · exact fun z => ⟨r,⟨fun h => False.elim (ne h.symm),fun _ => rfl⟩,z⟩

theorem present (ne : b ≠ c) : represented (upper b c r) b c := by
  refine ⟨r,Or.inr ⟨rfl,rfl⟩,fun _ _ => ⟨?_,?_⟩⟩
  · exact fun z => ⟨r,Or.inl ⟨fun h => False.elim (ne h.symm),fun _ => rfl⟩,z⟩
  · rintro ⟨v,(hv|hv),z⟩
    · rwa [← hv.2 rfl]
    · exact False.elim (ne hv.1.symm)

/-- The *same* closed graph distinguishes the two policies for
every predicate r. No dependency of the test on r is needed. -/
theorem deletion (h : Embeds 0 (T n) n e d) :
    ∃ b c, b ≠ c ∧ wide e d b ∧ wide e d c ∧ ∃ y, Closed y ∧ ∀ r,
      holds (upper b c r) n initial y ∧ ¬ holds (lower b c r) n initial y := by
  obtain ⟨b,c,hb,hc,ne⟩ := two e d
  refine ⟨b,c,ne,hb,hc,query e b c,queryClosed _ _ _,fun r => ?_⟩
  exact ⟨(observes h hb hc (above hb hc)).2 (present ne),
    fun k => absent ne ((observes h hb hc (below hb hc)).1 k)⟩

def dark : Can := ⟨fun x => ¬ x (key vv) ∧ ¬ x (key I),⟨id,id⟩⟩

/-- Use a type tree solely as an index for a finite application tree.
A universal stands for the empty graph. -/
def expr (xs : List D) : Ty → D
  | .var i => xs[i]?.getD bot
  | .all _ => bot
  | .arr s t => ap (expr xs s) (expr xs t)

def generated (xs : List D) (x : D) := ∃ t, expr xs t = x
def small (xs : List D) : Can := ⟨fun x => dark.holds x ∧ generated xs x,
  dark.base,vv,rfl⟩

theorem smallAp {xs x y} (a : generated xs x) (b : generated xs y) :
    generated xs (ap x y) := by
  obtain ⟨s,rfl⟩ := a
  obtain ⟨t,rfl⟩ := b
  exact ⟨.arr s t,rfl⟩

theorem seed {xs x} (a : x ∈ xs) : generated xs x := by
  obtain ⟨i,g⟩ := List.mem_iff_getElem?.mp a
  exact ⟨.var i,by simp [expr,g]⟩

def missing (xs : List D) : D :=
  fun a => ∃ t, ¬ expr xs t (key (.arr t t)) ∧ code (.arr t t) a

theorem closedMissing (xs) : Closed (missing xs) :=
  fun _ _ e ⟨t,h,k⟩ => ⟨t,h,cp _ e k⟩

theorem isDark (xs) : dark.holds (missing xs) := by
  constructor
  · rintro ⟨t,_,k⟩
    have e := (hit _ _).mp k
    contradiction
  · rintro ⟨t,_,k⟩
    have e := (hit _ _).mp k
    contradiction

theorem diagonal (xs) : ¬ same (small xs) dark := by
  intro h
  obtain ⟨t,e⟩ := ((h _ (closedMissing xs)).mpr (isDark xs)).2
  have off : ¬ expr xs t (key (.arr t t)) := by
    intro u
    rw [e] at u
    obtain ⟨v,r,k⟩ := u
    have eq : v = t := (Ty.arr.inj ((hit _ _).mp k)).1
    subst v
    exact r (e.symm ▸ (show missing xs (key (.arr t t)) from ⟨t,r,Ent.refl⟩))
  apply off
  rw [e]
  exact ⟨t,off,Ent.refl⟩

end F17.CarrierAmplification
