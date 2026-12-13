import FrontierResearch.Arrays.Bound

/-! A budget for the fixed tests suffices for all arguments at the
current and future stages. No assumption of term definability. -/
namespace F17.Arrays
open Pure.Model
open Diagonal (code)
open Growth (strict)
open Rows (Below apBelow same)
open Fibre (hi)

theorem fits.grow {k b p f u} (h : fits k b p f) (v : ∀ m, b m ⊆ u m) : fits k u p f :=
  h.imp fun m g i e => g i (fun z => e (v m z))

theorem fits.shift {k b p f} {n r : Stage} (h : fits k (plus b n.sets) p f)
    (e : n ≤ r) : fits k (plus b r.sets) p f :=
  h.grow (fun m _ g => List.mem_append.mpr ((List.mem_append.mp g).imp_right fun u => e m u))

theorem fits.arg {k b s p f x} (h : fits k b (.arg s p) f)
    (c : good x) (v : limits b (extract s x)) :
    fits k b p (act f x) := by
  refine (h.and v).imp (fun m u i e t w y z => u.1 i e t w y ?_)
  have g := strict (i := 0) (p := s) (c (m,some i)) (u.2 i e)
  exact runMono k p _ _ (apBelow (same (f (m,some i))) g) y z

theorem fits.neg {k b s p f x} (h : fits k b (.neg s p) f)
    (v : NegChoices.bounded k s.val b x) : fits k b p (act f x) := by
  refine (h.and v).imp (fun m u i e t w y z => u.1 i e t w y ?_)
  exact runMono k p _ _ (apBelow (same (f (m,some i))) (u.2 i e)) y z

theorem fits.poly {k b p f t} (h : fits k b (.poly p) f) (g : over k t) (x) :
    fits k b p (act (act f (markTag t)) x) := by
  refine h.imp fun m u i e s w y z => u i e (.arr (t m) s)
    (Finite.step.mpr ⟨_,g m,_,w,rfl⟩) y ?_
  have le : Below (x (m,some i)) hi := fun t _ => Square.greatest t
  exact runMono k p _ _ (apBelow (same (Tags.ap (f (m,some i)) (code (t m)))) le) y z

theorem admitInputs {k W U n b p f} (a : Alphabet W k) (d : Alphabet U k)
    (g : passes W full p n f) (h : fits k (plus b n.sets) p f) :
    passes U (band b) p n f := by
  induction p generalizing n f with
  | stop =>
    refine ⟨g,h.imp fun m v i e => ?_⟩
    exact v i e Diagonal.vv (by simp [depth,path,Rows.depth,Finite.words])
  | arg s p ih =>
    intro r e x c v
    have t := (compareAt s c).mp v
    exact ih (g r e x c t.1) ((h.shift e).arg c t.2)
  | neg s p ih =>
    intro r e x c v
    obtain ⟨u,y⟩ := NegChoices.domainTransfer a d s c v
    exact ih (g r e x c u) ((h.shift e).neg y)
  | poly p ih =>
    intro r e t o q v j l x c _
    have u := d.only t q v
    exact ih (g r e t o top (a.total _ u) j l x c trivial) ((h.shift (move e l)).poly u x)

theorem restrict {W U k} (a : Alphabet W k) (d : Alphabet U k) {n p f b}
    (h : passes W b p n f) : passes U b p n f := by
  induction p generalizing n f with
  | stop => exact h
  | arg s p ih => exact fun m e x c v => ih (h m e x c v)
  | neg s p ih =>
    intro m e x c v
    exact ih (h m e x c ((NegChoices.samePolicy a d _ _ _ _).mpr v))
  | poly p ih =>
    intro m e t o q v j u y c _
    exact ih (h m e t o top (a.total _ (d.only _ _ v)) j u y c trivial)

end F17.Arrays
