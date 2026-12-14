import FrontierResearch.AllPredicates.Exclusion

namespace F17.Layered.Rows
open Pure.Model
open Tags (Can ap bot cb cp codes)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Request (ctor)
open FixedPrefix

theorem projections {d s} (h : Extra id d s) :
    (∀ x, Closed x → (name d).holds (ap (s 2) x)) ∧
    (∀ x, Closed x → (name d).holds x → ap (s 1) x = bot) ∧
    (∀ X, low (FiniteSpecialisation.Joint.L a) (add X seed) (s 0)) :=
  ⟨fun x c => (h Cofinal.total).1 x c trivial,(h Tags.tiny).2.1,fun X => (h X).2.2⟩

/-- For a single-tag reader only D needs to avoid tag one. The
ordinary and extra predicates already agree on the other variables. -/
theorem single {m π ζ s t j} (ht : Has 4 ΓD m (H a))
    (v : Good (add (name (large t)) π) ΓD ζ s) (f : Refine.TotalMap π s)
    (pn : s 10 = bot) (nn : s 4 = bot) (tag : ζ 0 = codes.get (j+2)) :
    Tags.val m ζ s ≠ Separation.read := by
  intro eq
  have comp : Refine.Compatible 0 4 ζ (add Cofinal.total π) (add (name (large t)) π) := by
    rintro (_|i) _
    · exact ⟨j+2,tag,by intro e; omega⟩
    obtain ⟨k,_,e⟩ := v.l (i+1)
    exact ⟨k,e,fun _ => rfl⟩
  have p := Refine.typing ht (Refine.first v f) comp (Refine.refineAt v pn nn _)
  rw [eq] at p
  have first : low (Q a) (add Cofinal.total π) (Cofinal.probe 0) := by
    intro i _ X f cf pf g cg pg l cl pl
    trivial
  have bad : Diagonal.answer.holds (ap (ap Separation.read (Cofinal.probe 0)) bot) :=
    p _ (Cofinal.pc _) first (Refine.passes _ _ _) bot cb (name t).base
  rw [Separation.read, Tags.eval Separation.fin (Cofinal.pc _),Separation.out,
    Cofinal.on,Cofinal.fire Joins.ci Joins.ci cb cb] at bad
  exact Cofinal.runs bad

theorem allImpossible {m} (ht : Has 4 ΓD m (H a)) : ¬ Required id m := by
  rintro ⟨d,B,ζ,s,bound,_,zero,h⟩
  obtain ⟨Z,ζ',s',v,tag,later,child,extra,eq⟩ := h (large d) (bound+1) Separation.read
    (Nat.le_succ _) Separation.sample.legal (Separation.passes _ _) (fun _ => Separation.passes _ _)
  exact single ht v (projections extra).1 ((later.2 5).trans zero) child tag eq

theorem byOne {m r} (ht : Has 4 ΓD m (H a)) (hr : Has 0 [] r (RType N)) :
    ¬ Algebra.Law N (ctor m) r :=
  fun law => allImpossible ht (necessary (f := P a) id ht hr law)

end F17.Layered.Rows
