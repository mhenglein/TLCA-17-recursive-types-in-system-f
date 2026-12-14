import FrontierResearch.LimitedOffers.Strict
import FrontierResearch.LimitedOffers.Price
import FrontierResearch.LimitedOffers.Layer

/-! Every H or F split at the package requires a change in the verdict at an actual map return. The Church family admits no such changes. -/
namespace F17.LimitedOffers
open SwappedModels (front)
open ExactResources (Bag bag single Pred nothing fits fitsOne fitsEmpty trace)
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M)
open ChoiceUnions (Tree World Tip Mark persistent Policy label key keyOK base y d markedOK
  reaches here below last chain later variance fromHere same included arr allT layer handler
  payload test interp need use omitArg useAt atLabel)
open EarlierChoice (box)
variable {s : Ty} {i : Nat}

open EmptyPath (requests lastNode emptyPath)
open ChargedTests (rigid)
open NestedChoices (F)
variable {e r : Tm}

structure Witness (s : Ty) (q x : Node) : Prop where
  path : emptyPath q
  cost : rigid forest (box s) q
  only : requests forest q = single x
  sameReturn : ret x = lastNode forest q
  forked : distinguishes (box s) q
  change : ∀ i, (i = 1 ∨ i = 2) → quiet i x → uses i s x
  used : uses 1 s x ∨ uses 2 s x

theorem witness (o : s.ok 0) (v : Copies (box s)) : ∃ q x, Witness s q x := by
  obtain ⟨q,a,h,d⟩ := needed o v
  obtain ⟨x,k,b⟩ := unique o (a _ .start) h
  have c (i) (m : i = 1 ∨ i = 2) (f : quiet i x) : uses i s x := by
    have l : gain i (box s) q := by
      rcases m with rfl|rfl
      · exact ⟨d.1,d.2.2⟩
      exact d.2
    obtain ⟨y,t,g⟩ := cause o l
    rw [k,PairedTraces.atOne] at t
    subst y
    exact g.resolve_left (fun p => p f)
  exact ⟨_,_,a,h,k,b,d,c,(eitherQuiet x).imp (c 1 (.inl rfl)) (c 2 (.inr rfl))⟩

theorem necessary (o : s.ok 0)
    (v : Embeds 0 (T (box s)) (box s) e r ∨ Embeds 0 (F (box s)) (box s) e r) :
    ∃ q x, Witness s q x := witness o (v.elim copyH copyF)

theorem impossible (o : s.ok 0) (h : Stable s) : ¬ Copies (box s) := by
  intro v
  obtain ⟨q,a,b,k⟩ := needed o v
  obtain ⟨x,l,_⟩ := unique o (a _ .start) b
  exact needsTwo o h k x l

def Excluded (t : Ty) :=
  ∀ e r, (¬ Embeds 0 (T t) t e r) ∧ (¬ Embeds 0 (F t) t e r)

theorem excluded (o : s.ok 0) (h : Stable s) : Excluded (box s) :=
  fun _ _ => ⟨fun v => impossible o h (copyH v),fun v => impossible o h (copyF v)⟩

def NoLaw (t : Ty) :=
  ∀ c g, (Has 0 [] c (.arr (T t) t) → Has 0 [] g (Interaction.recursion t (T a)) →
      ¬ Algebra.Law t c g) ∧
    (Has 0 [] c (.arr (F t) t) → Has 0 [] g (Interaction.recursion t (F a)) →
      ¬ Algebra.Law t c g)

theorem noLaw (o : s.ok 0) (v : Excluded s) : NoLaw s :=
  fun c _ => ⟨fun h f l => (v c _).1 (CarrierAmplification.Full.split o h f l),
    fun h f l => (v c _).2 (NestedChoices.split o h f l)⟩

theorem result (o : s.ok 0) (h : Stable s) : Excluded (box s) ∧ NoLaw (box s) :=
  ⟨excluded o h,noLaw (okBox o) (excluded o h)⟩

theorem bySyntax (o : s.ok 0) (h : Safe true s) : Excluded (box s) ∧ NoLaw (box s) :=
  result o (stable h)

theorem atChurch : Excluded (box Jty) ∧ NoLaw (box Jty) :=
  result BinderPrices.jOK stableJ

theorem powersClosed (n) : Ty.ok 1 (NestedChoices.repeatH n a) := by
  induction n with
  | zero => simp [NestedChoices.repeatH,a,Ty.ok]
  | succ n h =>
    rw [NestedChoices.repeatH]
    exact LayerRecovery.good h

theorem family (n) :
    let s := NestedChoices.church (NestedChoices.repeatH n a)
    Excluded (box s) ∧ NoLaw (box s) := by
  apply result _ (stableFold n)
  exact ⟨⟨powersClosed n,by simp [a,Ty.ok]⟩,by simp [a,Ty.ok]⟩

end F17.LimitedOffers
