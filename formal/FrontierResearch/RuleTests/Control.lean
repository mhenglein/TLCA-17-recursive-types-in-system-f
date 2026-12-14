import FrontierResearch.RuleTests.Iteration

/-! One genuine H iterator. With two external values it accepts every
state although the least set is empty. Without external values it
also handles infinite and cyclic rule systems exactly. -/
namespace F17.RuleTests.Control
open Pure.Model Diagonal
open Tags (ap closedAp bot cb)
open LimitChoices.Iteration (M wrap iter ok typed typedIter law localize)
open CarrierAmplification (menu free wide closedRequest)
open FiniteSpecialisation.Relative (a)

theorem programs : Iteration.Programs M wrap iter := ⟨ok,typed,typedIter,law⟩

def options (x y : D) : Table :=
  fun _ N E => N = (fun _ => False) ∧ (E = (· = x) ∨ E = (· = y))

def pulse (t : Ty) := LimitChoices.Iteration.outsider t
def split := options (pulse vv) (pulse M)

theorem pulseClosed (t) : Closed (pulse t) :=
  MenuDiagonal.tagGood _ (Tags.closedAbs (Tags.constFin _) fun _ _ => Tags.cp _)

variable {W : Policy} {b : Ty}

theorem misses {t : Ty} (o : t.ok 0) (w : W t Tags.tiny) :
    ¬ carrier W M (pulse t) := by
  intro h
  have e : ap (ap (pulse t) (code t)) bot = bot := h t o _ w _ cb (basic _ _ _)
  rw [pulse,LimitChoices.Iteration.outsider,MenuDiagonal.atTag,PositiveRequests.atCode,
      if_pos rfl,Tags.eval (Tags.constFin _) cb] at e
  exact (show bot (key vv) from e ▸ (show code vv (key vv) from Ent.refl))

theorem skips (W t) : (LimitChoices.Iteration.skip W t).holds (pulse t) := by
  intro i _ e q _ s _ _
  change q.holds (ap (ap (pulse t) (code i)) s)
  rw [pulse,LimitChoices.Iteration.outsider,MenuDiagonal.atTag,PositiveRequests.atCode,
    if_neg e,Tags.apBot]
  exact q.base

theorem empty (u : W vv Tags.tiny) (v : W M Tags.tiny) (s) :
    ¬ least split (carrier W M) s := by
  intro h
  apply h (fun _ => False)
  rintro z _ ⟨_,E,⟨_,rfl|rfl⟩,_,vals⟩
  · exact misses validVV u (vals _ (pulseClosed vv) rfl)
  · exact misses ok v (vals _ (pulseClosed M) rfl)

theorem passes (o : b.ok 0) (m : encodes W b split)
    (u : ∀ q, W vv q) (v : ∀ q, W M q) {s} (h : Closed s) :
    accepts W M wrap b s := by
  unfold accepts
  rw [atState _ _ _ h]
  let g := states M wrap b
  have test (t : Ty) (k : t = vv ∨ t = M) :
      LimitChoices.input W 0 (LimitChoices.Iteration.skip W t) (payload b g s) := by
    apply (shape o m u (closed M wrap b) h a (Tags.extendAt 0 (LimitChoices.Iteration.skip W t) Tags.initial)).mpr
    refine ⟨fun _ => False,(· = pulse t),⟨rfl,?_⟩,fun _ _ y => False.elim y,?_⟩
    · rcases k with rfl|rfl
      · exact .inl rfl
      · exact .inr rfl
    · rintro _ _ rfl
      exact skips _ _
  intro i d
  by_cases e : i = vv
  · exact localize v d (L := LimitChoices.Iteration.skip W M) (fun _ _ h => h i d (by rw [e]; decide))
      (closedRequest _ _ _) (test _ (.inr rfl))
  exact localize v d (L := LimitChoices.Iteration.skip W vv) (fun _ _ h => h i d e)
    (closedRequest _ _ _) (test _ (.inl rfl))

/-- The same tag and graph of states handle every internal table
correctly, yet already two nullary rules with external premises suffice. -/
theorem separation :
    Iteration.Programs M wrap iter ∧
    ∃ b, wide wrap iter b ∧ b ≠ other M ∧ b ≠ M ∧
     (∀ R, Iteration.internal R (states M wrap b) → ∀ s, Closed s →
       (accepts (policy b R) M wrap b s ↔ least R (carrier (policy b R) M) s)) ∧
     ∀ s, Closed s → accepts (policy b split) M wrap b s ∧
       ¬ least split (carrier (policy b split) M) s := by
  obtain ⟨b,w,d,k⟩ := available M wrap iter
  have u := free (allows w split)
  have v : ∀ q, policy b split M q := fun _ e => False.elim (k e.symm)
  exact ⟨programs,b,w,d,k,
    fun R i _ h => Iteration.exact programs w.1 (codes _ _) (allows w R) (atOther d _) i h,
    fun _ h => ⟨passes w.1 (codes _ _) u v h,empty (u _) (v _) _⟩⟩

theorem noFull {r} : ¬ RuleTests.Programs M wrap r := by
  intro p
  obtain ⟨b,w,d,k⟩ := available M wrap r
  have u := free (allows w split)
  have v : ∀ q, policy b split M q := fun _ e => False.elim (k e.symm)
  exact empty (u _) (v _) bot
    ((characterization p w.1 (codes _ _) (allows w split) (atOther d _) cb).mp
      (passes w.1 (codes _ _) u v cb))

end F17.RuleTests.Control
