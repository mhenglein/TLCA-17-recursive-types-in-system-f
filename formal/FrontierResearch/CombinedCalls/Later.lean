import FrontierResearch.AllPredicates.Single

namespace F17.Layered.CombinedCalls
open Pure.Model
open Tags (Can ap bot cb codes)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open FixedPrefix

/-- In ΓD only z has a type mentioning Z. Change the ordinary test on Z alone. -/
theorem ordinaryZ {S T π ζ s} (v : Good (add S (add T π)) ΓD ζ s) :
    Good (add S (add Cofinal.total π)) ΓD ζ s := by
  refine ⟨v.g,v.r,v.l,?_⟩
  intro i t e
  have h := v.p _ _ e
  have b : i < 11 := (List.getElem?_eq_some_iff.mp e).choose
  match i with
  | 3 => cases e; trivial
  | 0 | 1 | 2 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => cases e; exact h

theorem extraZ {S T π ζ s} (v : Good (add S (add T π)) ΓD ζ s)
    (pn : s 10 = bot) (nn : s 4 = bot) :
    Refine.Matches 0 (add S (add Cofinal.total π)) (add S (add T π)) ΓD s := by
  intro i t e
  have h := v.p _ _ e
  have b : i < 11 := (List.getElem?_eq_some_iff.mp e).choose
  match i with
  | 0 | 6 => cases e; exact fun x cx p _ y cy q _ => h x cx p y cy q
  | 1 | 2 | 7 | 8 | 9 => cases e; exact fun x cx p _ => h x cx p
  | 3 => cases e; exact h
  | 4 => rw [nn]; exact Refine.basic _ _ _ _
  | 5 =>
    cases e
    exact Refine.iter (π := add (π 0) seed) (δ := add (π 0) seed) h
  | 10 => rw [pn]; exact Refine.basic _ _ _ _

/-- At the later variable Z, no tag restriction on D or extra map
hypothesis is needed. In particular D may have the same tag as Z. -/
theorem singleZ {m S π ζ s t j} (ht : Has 4 ΓD m (H (.var 1)))
    (v : Good (add S (add (name (large t)) π)) ΓD ζ s)
    (pn : s 10 = bot) (nn : s 4 = bot) (tag : ζ 1 = codes.get (j+2)) :
    Tags.val m ζ s ≠ Separation.read := by
  intro eq
  have comp : Refine.Compatible 0 4 ζ (add S (add Cofinal.total π))
      (add S (add (name (large t)) π)) := by
    rintro (_|(_|i)) _
    · obtain ⟨k,_,e⟩ := v.l 0
      exact ⟨k,e,fun _ => rfl⟩
    · exact ⟨j+2,tag,by intro e; omega⟩
    obtain ⟨k,_,e⟩ := v.l (i+2)
    exact ⟨k,e,fun _ => rfl⟩
  have p := Refine.typing ht (ordinaryZ v) comp (extraZ v pn nn)
  rw [eq] at p
  have first : low (Q a) (add Cofinal.total π) (Cofinal.probe 0) := by
    intro i _ X f cf pf g cg pg l cl pl
    trivial
  have bad : Diagonal.answer.holds (ap (ap Separation.read (Cofinal.probe 0)) bot) :=
    p _ (Cofinal.pc _) first (Refine.passes 0 t π) bot cb (name t).base
  rw [Separation.read, Tags.eval Separation.fin (Cofinal.pc _),Separation.out,
    Cofinal.on,Cofinal.fire Joins.ci Joins.ci cb cb] at bad
  exact Cofinal.runs bad

end F17.Layered.CombinedCalls
