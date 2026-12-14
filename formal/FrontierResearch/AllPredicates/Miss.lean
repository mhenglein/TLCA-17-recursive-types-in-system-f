import FrontierResearch.AllPredicates.Context

namespace F17.Layered.Refine
open Pure.Model
open Tags (Can Assignment codes allTags extendAt ap bot cb cp closedAp)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint

open Cofinal (total top topClosed test signal probe on off fire pc stops runs escapes)
open Height (sub)
open Joins (identity ci)
open ReplyFinite (handler branch)

theorem bound {t f g} (cf : Closed f)
    (p : (name (large t)).holds (ap f (ap g top))) : ¬ ∀ a, test f g a := by
  intro all
  obtain ⟨z,_,_,miss⟩ := escapes (fun _ => ap (ap f (ap g top)) bot)
    (fun _ => closedAp (closedAp cf _) _) (fun _ => p bot cb (name t).base)
  apply miss 0
  intro a _
  have h : sub (ReplyRange.const (Tags.point a)) top := fun _ _ => trivial
  exact ((sub.refl f).app ((sub.refl g).app h) |>.app (.refl bot)) a (all a)

/-- The two maps need only one common value in the hidden predicates.
At the fresh tag g(top) is such a value. -/
theorem passes (j t π) :
    holds j (Q a) (add total π) (add (name (large t)) π) (Cofinal.probe j) := by
  intro i X Y permitted f cf _ pf g cg pg _ l cl _ _ x cx _
  by_cases e : i = j+1
  · subst i
    have gt := pg top topClosed trivial
    have h : Y.holds (ap g top) := permitted rfl ▸ (show X.holds (ap g top) from gt)
    rw [on,fire cf cg cl cx]
    exact stops (bound (t := t) cf (pf _ (closedAp cg _) gt h))
  rw [off e,Tags.apBot,Tags.apBot,Tags.apBot,Tags.apBot]
  exact Height.bottom

theorem fails (j t π) :
    ¬ holds j (H a) (add total π) (add (name (large t)) π) handler := by
  intro h
  have first : low (Q a) (add total π) (Cofinal.probe j) := by
    intro i _ X f cf pf g cg pg l cl pl
    trivial
  have ok : Diagonal.answer.holds (ap (ap handler (Cofinal.probe j)) bot) :=
    h _ (pc j) first (passes _ _ _) _ cb (name t).base
  rw [ReplyFinite.applyAt (pc _) cb] at ok
  have edge : Height.edge codes allTags (signal identity identity) (ReplyFinite.root (Cofinal.probe j) bot) := by
    refine ⟨Height.mark _,j+1,trivial,bot,cb,?_⟩
    rw [ReplyFinite.child _ _ _ cb,branch,on,fire Joins.ci Joins.ci cb cb]
    exact .refl _
  exact runs (Acc.inv ok edge)

theorem misses {t π ζ s m} (ht : Has 4 ΓD m (H a))
    (v : Good (add (name (large t)) π) ΓD ζ s) (f : TotalMap π s)
    (pn : s 10 = bot) (nn : s 4 = bot) :
    Tags.val m ζ s ≠ handler := by
  intro eq
  obtain ⟨j,r⟩ := Cofinal.chooseFresh v.l
  have p := typing ht (first v f) (δ := add (name (large t)) π) (j := j)
    (by
      intro i h
      obtain ⟨l,e,b⟩ := r i h
      exact ⟨l,e,fun u => False.elim (b u)⟩)
    (refineAt v pn nn _)
  rw [eq] at p
  exact fails _ _ _ p

end F17.Layered.Refine
