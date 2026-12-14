import FrontierResearch.AllPredicates.Admission

namespace F17.Layered.Rows
open Pure.Model
open Tags (Can ap bot cb cp codes)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Paired (Trial)
open Request (ctor Later)

/-- One extension chosen before considering the individual values of X. -/
def Extension (R : Can → Can) (m : Tm) (d B : Ty) (ζ s : Env) (T : Ty) (j : Nat) (w : D) :=
  ∃ Z ζ' s', Good (add (name T) (add (name Z) (add (name B) (add (name d) seed)))) ΓD ζ' s' ∧
    ζ' 0 = codes.get (j+1) ∧ Later ζ s ζ' s' ∧ s' 4 = bot ∧
    Extra R d s' ∧ Tags.val m ζ' s' = w

def Required (R : Can → Can) (m : Tm) :=
  ∃ d B ζ s bound, Good (add (name B) (add (name d) seed)) ΓK ζ s ∧ s 5 = bot ∧
    ∀ T j w, bound ≤ j → Closed w → low (H a) (add (name T) seed) w →
      (∀ X, low (H a) (add (R X) seed) w) → Extension R m d B ζ s T j w

theorem necessary (R : Can → Can) {m r f} (ht : Has 4 ΓD m (H a))
    (hr : Has 0 [] r (Interaction.recursion N f)) (law : Algebra.Law N (ctor m) r) :
    Required R m := by
  apply Classical.byContradiction
  intro no
  have block : Stops R m := by
    intro d B ζ s v zero bound
    apply Classical.byContradiction
    intro e
    apply no
    refine ⟨d,B,ζ,s,bound,v,zero,fun T j w big cw pw ok => ?_⟩
    apply Classical.byContradiction
    intro gap
    apply e
    refine ⟨⟨T,j,w,cw,pw⟩,big,ok,?_⟩
    intro Z ζ' s' good tag later child extra eq
    exact gap ⟨Z,ζ',s',good,tag,later,child,extra,eq⟩
  exact noRule (m := m) ⟨reader,ht⟩ block hr law

theorem impossible {m} (ht : Has 4 ΓD m (H a)) :
    ¬ Required (fun _ => Cofinal.total) m := by
  rintro ⟨d,B,ζ,s,bound,_,zero,h⟩
  have ok (X : Can) : low (H a) (add Cofinal.total seed) ReplyFinite.handler := by
    intro q cq pq
    trivial
  obtain ⟨Z,ζ',s',v,_,later,child,extra,eq⟩ :=
    h (large d) bound _ (Nat.le_refl _) ReplyFinite.closed (ReplyFinite.allowed d) ok
  exact Refine.misses ht v (fun x c => (extra Tags.tiny).1 x c trivial)
    ((later.2 5).trans zero) child eq

theorem exclusion {m r} (ht : Has 4 ΓD m (H a)) (hr : Has 0 [] r (RType N)) :
    ¬ Algebra.Law N (ctor m) r :=
  fun law => impossible ht (necessary (f := P a) _ ht hr law)

end F17.Layered.Rows
