import FrontierResearch.HiddenChoices.Accept

namespace F17.HiddenChoices
open Pure.Model ContinuumRequests
open Growth (letter allowedLetter)
open Diagonal (vv)
open Tags (bot)
open FiniteSpecialisation.Relative

def selectAt (e : Tm) (q : Can) :=
  q = top ∨ ∃ s, q = ContinuumRequests.single (encode e (trial s))

def rules (e : Tm) : Policy := fun i q =>
  i ∈ labels ∧ (i = letter 0 → selectAt e q) ∧
  (i = letter 1 → atTrial q) ∧ (i = letter 2 → atHidden q)

theorem zeroAt (e q) : rules e (letter 0) q ↔ selectAt e q :=
  ⟨fun v => v.2.1 rfl,fun v => ⟨by simp [labels],fun _ => v,
    fun h => False.elim (by have := Growth.injective h; omega),
    fun h => False.elim (by have := Growth.injective h; omega)⟩⟩

theorem oneAt (e q) : rules e (letter 1) q ↔ atTrial q :=
  ⟨fun v => v.2.2.1 rfl,fun v => ⟨by simp [labels],
    fun h => False.elim (by have := Growth.injective h; omega),fun _ => v,
    fun h => False.elim (by have := Growth.injective h; omega)⟩⟩

theorem twoAt (e q) : rules e (letter 2) q ↔ atHidden q :=
  ⟨fun v => v.2.2.2 rfl,fun v => ⟨by simp [labels],
    fun h => False.elim (by have := Growth.injective h; omega),
    fun h => False.elim (by have := Growth.injective h; omega),fun _ => v⟩⟩

theorem available (e) : free (rules e) := by
  simp [free,rules,labels,letter,Probes.spare,Probes.line,vv,I]

def remove (W : Policy) (s : Palette) : Policy := fun i q =>
  W i q ∧ (i = letter 1 → q ≠ allOf s)

theorem fewer (e s) : free (remove (rules e) s) := by
  simp [free,remove,rules,labels,letter,Probes.spare,Probes.line,vv,I]

theorem normal (e) : finite (rules e) :=
  ⟨fun _ _ v => v.1,fun _ g =>
    ⟨g,fun _ => .inl rfl,fun _ => .inl rfl,fun _ => .inr (.inr rfl)⟩⟩

theorem equipped (e) : prepared (rules e) := by
  refine ⟨normal e,fun i => ?_⟩
  by_cases m : i = letter 2
  · subst i; exact Or.inr (Or.inr (Or.inl (twoAt e)))
  by_cases n : i = letter 1
  · subst i; exact Or.inr (Or.inr (Or.inr (oneAt e)))
  by_cases l : i = letter 0
  · subst i
    right; left
    intro q v
    rcases (zeroAt e _).mp v with rfl|⟨s,rfl⟩
    · exact topBound
    refine ⟨[encode e (trial s)],by simp,?_,?_⟩
    · intro _ u; rw [List.mem_singleton.mp u]; exact ⟨closed _ _,.inr rfl⟩
    rintro _ _ (rfl|rfl)
    · exact Or.inl rfl
    exact Or.inr ⟨_,by simp,refl _⟩
  by_cases r : i ∈ labels
  · exact Or.inl fun _ => ⟨r,fun h => False.elim (l h),fun h => False.elim (n h),
      fun h => False.elim (m h)⟩
  exact Or.inr (.inl fun _ v => False.elim (r v.1))

theorem forced {n e d} (o : Ty.ok 0 n) (h : Embeds 0 (T n) n e d) :
    ¬ holds (rules e) n initial (encode e (query (letter 0))) ∧
    ∀ s, holds (remove (rules e) s) n initial (encode e (query (letter 0))) := by
  constructor
  · intro p
    obtain ⟨q,v,g⟩ := (exactChoice h (allowedLetter _) (available e)).mp p
    rcases (zeroAt e _).mp v with rfl|⟨s,rfl⟩
    · exact forbidden (available e) o rfl (g _ goodBig trivial)
    have z := (reflect h (available e) (trialGood s)).mp (g _ (closed _ _) (Or.inr rfl))
    exact fails o (available e) (fun _ => (twoAt e _).mp)
      ((oneAt e _).mpr (.inr (.inr ⟨s,s,fun _ b => b,rfl⟩))) z
  intro s
  apply (exactChoice h (allowedLetter _) (fewer e s)).mpr
  refine ⟨ContinuumRequests.single (encode e (trial s)),
    ⟨(zeroAt _ _).mpr (.inr ⟨s,rfl⟩),fun y => False.elim (by have := Growth.injective y; omega)⟩,?_⟩
  rintro _ _ (rfl|rfl)
  · exact basic _ _ _
  apply (reflect h (fewer _ _) (trialGood _)).mpr
  exact survives ⟨(twoAt _ _).mpr (.inl rfl),fun y => False.elim (by have := Growth.injective y; omega)⟩
    (fun _ z => (oneAt _ _).mp z.1) (fun z => z.2 rfl rfl)

end F17.HiddenChoices
