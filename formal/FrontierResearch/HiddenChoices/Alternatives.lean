import FrontierResearch.HiddenChoices.Cloud

/-! Reproduce the observed coordinates of all legal K inputs,
including the genuinely hidden choice at k. -/
namespace F17.HiddenChoices
open Pure.Model ContinuumRequests
open Tags (bot)

variable {q : Can} {s u : Palette} {f p : Row} {W : Policy}

theorem competitorFew (b : competitor q) (h : related q f s u) : few q f u 7 := by
  obtain ⟨v,e,_,rfl⟩ := b
  have w : related v f s u := fun x c l => h x c (Or.inl l)
  apply addNull (smallSet e w)
  intro x c m
  rcases m with m|rfl
  · exact Or.inl m
  exact Or.inr ⟨rfl,traceOf (h _ c (Or.inr rfl))⟩

theorem inactive (h : related hidden f s u) (z : ¬ mark src (act f (diag bot) guard)) :
    few hidden f u 0 := by
  refine ⟨fun _ c v => traceOf (h _ c v),[],Nat.le_refl _,?_⟩
  intro x _ v i o
  have e : x guard = bot := by rcases v with rfl|⟨j,rfl⟩; rfl; exact edgeGuard _
  exact False.elim (z (by simpa only [act,diag,e] using o.1))

theorem active (a : finite W) (c : good p) (v : reads W hidden p)
    (h : related hidden f s u) (z : mark src (act f (diag bot) guard)) :
    ∃ q, competitor q ∧ reads W q p ∧ few q f u 7 := by
  obtain ⟨q,m,r⟩ := alternate a c v
  refine ⟨q,m,r,?_⟩
  obtain ⟨b,k,g,rfl⟩ := m
  have w : related b f s u := fun x e l => h x e (g x l)
  apply addNull (smallSet k w)
  intro x e l
  rcases l with v|rfl
  · exact Or.inl v
  have y := (h _ goodBot hidden.base).data z
  have t : mark src (act f extra guard) := upward (above (least extra) f _) z
  refine Or.inr ⟨rfl,⟨fun _ => ⟨?_,?_⟩,?_⟩⟩
  · intro r
    simpa only [act,extraAux,show extra .main = bot from rfl,diag] using y.1 r
  · rcases y.2 with w|⟨i,r,e,_⟩
    · exact Or.inl w
    exact Or.inr ⟨i,r,e⟩
  exact fun b => False.elim (doneSafe (b ▸ t))

def openAt (W : Policy) (i : Ty) := ∀ q, W i q
def menuAt (W : Policy) (i : Ty) := openAt W i ∨
  (∀ q, W i q → bounded 5 q) ∨ (∀ q, W i q ↔ atHidden q) ∨ (∀ q, W i q ↔ atTrial q)
def prepared (W : Policy) := finite W ∧ ∀ i, menuAt W i

def tested (W : Policy) (i : Ty) (s u : Palette) (f p : Row) :=
  ∃ q, W i q ∧ related q f s u ∧ reads W q p

theorem imitate {i} (a : prepared W) (c : good f) (g : good p) (h : tested W i s u f p) (t) :
    ∃ y, good y ∧ agrees f y ∧ tested W i t u y p := by
  obtain ⟨q,w,b,r⟩ := h
  have finish {q n} (v : W i q) (z : reads W q p) (k : few q f u n) (e : n ≤ 7) :
      ∃ y, good y ∧ agrees f y ∧ tested W i t u y p := by
    obtain ⟨y,j,d,o⟩ := replaceAt c k e t
    exact ⟨y,j,d,q,v,o,z⟩
  rcases a.2 i with m|m|m|m
  · have v : related (replies W p) f s u := fun x j z => b x j (restrict r z)
    exact finish (m _) (gives W p) (smallSet (capped a.1 g) v) (by decide)
  · exact finish w r (smallSet (m _ w) b) (by decide)
  · rcases (m q).mp w with rfl|k|rfl
    · by_cases z : mark src (act f (diag bot) guard)
      · obtain ⟨q,v,j,d⟩ := active a.1 g r b z
        exact finish ((m _).mpr (.inr (.inl v))) j d (by decide)
      exact finish w r (inactive b z) (by decide)
    · exact finish w r (competitorFew k b) (by decide)
    exact finish w r (smallSet topBound b) (by decide)
  rcases (m q).mp w with rfl|k|⟨s',u',_,rfl⟩
  · exact finish w r (smallSet topBound b) (by decide)
  · exact finish w r (cloudFew k b) (by decide)
  obtain ⟨q,v,j,d⟩ := asCloud a.1 g r b
  exact finish ((m _).mpr (.inr (.inl v))) j d (by decide)

end F17.HiddenChoices
