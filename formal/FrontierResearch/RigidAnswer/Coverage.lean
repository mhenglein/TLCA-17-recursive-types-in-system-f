import FrontierResearch.RigidAnswer.Logic

/-! A universal can be eliminated when one fixed graph-indexed family
of candidates detects every failure, before the assignment is chosen. -/
namespace F17.RigidAnswer
open Pure.Model Diagonal
open Tags (Can Assignment extendAt bot cb ap cp)
open Instances (sign)
open Halving (pack readPack)

def fst (x : D) := Square.obs x 1 bot
def snd (x : D) := Square.obs x 2 bot
@[simp] theorem getFst (x y) : fst (pack x y) = x := by simp [fst,readPack _ _ _ cb]
@[simp] theorem getSnd (x y) : snd (pack x y) = y := by simp [snd,readPack _ _ _ cb]

def maps (f : D → D) := ∀ x, Closed x → Closed (f x)
theorem firstMaps : maps fst := fun _ h => Tags.closedAp (Tags.closedAp h _) _
theorem secondMaps : maps snd := fun _ h => Tags.closedAp (Tags.closedAp h _) _

/-- An arbitrary external environment and subject can depend on all of
the graph variables in scope. Only the answer a must be kept separate. -/
def readable (j : Nat) (t : Ty) :=
  ∀ (ρ : D → Assignment) (f : D → D), maps f →
    Formula (fun a x => holds full t (extendAt j a (ρ x)) (f x))

theorem decreasing {P : Family} (g : ∀ {a b}, sub a b → ∀ x, P b x → P a x) :
    Formula P := by
  have h : Formula (fun a x => ¬P a x) :=
    .atom fun {_ _} s x e y => e (g s x y)
  have k : Formula (fun _ _ => False) := .atom fun {_ _} _ _ p => p
  exact (h.imp k).equiv fun _ _ _ => Classical.not_not

theorem polar {j t} (s : sign true j t ∨ sign false j t) : readable j t := by
  intro ρ f _
  rcases s with p|q
  · exact .atom (fun {_ _} b x => (vary (W := full) b t (ρ x) j (f x)).1 p)
  · exact decreasing (fun {_ _} b x => (vary (W := full) b t (ρ x) j (f x)).2 q)

theorem functionType {j u v} (p : readable j u) (q : readable j v) :
    readable j (.arr u v) := by
  intro ρ f hf
  have l := p (fun z => ρ (fst z)) snd secondMaps
  have r := q (fun z => ρ (fst z)) (fun z => ap (f (fst z)) (snd z))
    (fun z hz => Tags.closedAp (hf _ (firstMaps _ hz)) _)
  exact ((l.imp r).all).equiv fun a x _ => by simp only [getFst,getSnd]; rfl

def coversBody (b : Ty) (choices : D → Can) :=
  ∀ (σ : Assignment) (x : D), Closed x →
    (∀ y, Closed y → holds full b (extendAt 0 (choices y) σ) x) →
    ∀ c, holds full b (extendAt 0 c σ) x

def small (b : Ty) := ∃ choices, coversBody b choices
def label (y : D) := ∃ t : Ty, t.ok 0 ∧ y = code t

theorem quantified {j b} (s : small b) (p : readable (j+1) b) :
    readable j (.all b) := by
  obtain ⟨choices,covers⟩ := s
  intro ρ f hf
  have l : Formula (fun _ z => label (snd z)) := .atom fun {_ _} _ _ h => h
  have r := p (fun z => extendAt 0 (choices (snd z)) (ρ (fst (fst z))))
    (fun z => ap (f (fst (fst z))) (snd (fst z)))
    (fun z hz => Tags.closedAp (hf _ (firstMaps _ (firstMaps _ hz))) _)
  apply ((l.imp r.all).all).equiv
  intro a x cx
  simp only [getFst,getSnd,Tags.next]
  constructor
  · intro h i hi c _
    exact covers _ _ (Tags.closedAp (hf x cx) _) (h (code i) (cp _) ⟨i,hi,rfl⟩) c
  · rintro h _ _ ⟨i,hi,rfl⟩ y _
    exact h i hi (choices y) trivial

def topCan : Can := ⟨fun _ => True,trivial⟩

/-- If each input on the result path increases with X, a counterexample
needs to omit at most one nonbottom graph from X. -/
def exceptOne (y : D) : Can := ⟨fun x => x = bot ∨ x ≠ y, .inl rfl⟩

theorem coatom {b j} (s : safe j b) (σ x) (cx : Closed x) (c : Can)
    (a : ∀ y, Closed y → ¬ c.holds y → holds full b (extendAt j (exceptOne y) σ) x)
    (t : holds full b (extendAt j topCan σ) x) :
    holds full b (extendAt j c σ) x := by
  induction b generalizing j σ x with
  | var i =>
    by_cases e : i = j
    · subst i
      simp only [holds,extendAt,Nat.lt_irrefl,↓reduceIte] at a ⊢
      apply Classical.byContradiction
      intro n
      exact n ((show x = bot ∨ x ≠ x from a x cx n).elim (fun v => v.symm ▸ c.base)
        (fun d => (d rfl).elim))
    · simpa [holds,extendAt,e] using t
  | arr u v _ ih =>
    intro z cz pass
    apply ih s.2 σ _ (Tags.closedAp cx z)
    · intro y cy bad
      exact a y cy bad z cz ((vary (d := exceptOne y)
        (fun k ok => Or.inr (fun eq => bad (eq ▸ ok))) u σ j z).1 s.1 pass)
    · exact t z cz ((vary (d := topCan) (fun _ _ => trivial) u σ j z).1 s.1 pass)
  | all v ih =>
    intro i hi q _
    rw [← Tags.next]
    apply ih s (extendAt 0 q σ) _ (Tags.closedAp cx _)
    · intro y cy bad
      rw [Tags.next]; exact a y cy bad i hi q trivial
    · rw [Tags.next]; exact t i hi q trivial

theorem safeSmall {b} (s : safe 0 b) : small b := by
  refine ⟨exceptOne,fun σ x cx h c => coatom s σ x cx c (fun y cy _ => h y cy) ?_⟩
  have e : exceptOne bot = topCan := by
    have v : (fun x => x = bot ∨ x ≠ bot) = (fun _ : D => True) := by
      funext x; exact propext (iff_true_intro (Classical.em _))
    unfold exceptOne topCan
    congr
  rw [← e]; exact h bot cb

theorem posSmall {b} (s : sign true 0 b) : small b := by
  refine ⟨fun _ => Tags.tiny,fun σ x _ h c => ?_⟩
  have u : sub Tags.tiny c := fun _ v => (show _ = bot from v).symm ▸ c.base
  exact (vary u b σ 0 x).1 s (h bot cb)

def singleSign (j : Nat) (t : Ty) := sign true j t ∨ sign false j t

/-- Descend through any number of small binders, retaining the same
distinguished free variable. -/
def covered (j : Nat) : Ty → Prop
  | .var _ => True
  | .arr u v => covered j u ∧ covered j v
  | .all b => singleSign (j+1) b ∨ small b ∧ covered (j+1) b

def detached (j : Nat) : Ty → Prop
  | .var _ => True
  | .arr u v => detached j u ∧ detached j v
  | .all b => singleSign (j+1) b ∨ (safe 0 b ∨ sign true 0 b) ∧ detached (j+1) b

theorem covers {j t} (s : detached j t) : covered j t := by
  induction t generalizing j with
  | var => trivial
  | arr u v f g => exact ⟨f s.1,g s.2⟩
  | all b f =>
    rcases s with p|⟨q,h⟩
    · exact .inl p
    exact .inr ⟨q.elim safeSmall posSmall,f h⟩

theorem readCovered {j t} (s : covered j t) : readable j t := by
  induction t generalizing j with
  | var i => exact polar (.inl (fun _ => rfl))
  | arr u v f g => exact functionType (f s.1) (g s.2)
  | all b f =>
    rcases s with p|⟨q,h⟩
    · exact polar p
    exact quantified q (f h)

theorem large_required {k n e d} (s : Embeds k (body n) n e d) : ¬ covered 0 n :=
  fun v => notFirstOrder s
    (readCovered v (fun _ => Tags.initial) (fun x => x) (fun _ h => h))

theorem linked_required {k n e d} (s : Embeds k (body n) n e d) : ¬ detached 0 n :=
  fun v => large_required s (covers v)

end F17.RigidAnswer
