import FrontierResearch.IteratorH.Step

/-! Transfer all H inputs, then every K handler, without changing
either of the two graphs supplied by the caller. -/
namespace F17.Layered.IteratorH.Second
open Pure.Model PairLaw
open PairLaw.Filtered (filterPair)
open Tags (Can Assignment)
open Cofinal (total)

variable {W : PairLaw.Policy} {j i s : Nat} {t : Ty} {p b d A : Can}
  {e α : Column} {q r : Binary} {π μ ν : Assignment} {δ : Table} {σ : Relations} {x y : D}

theorem Rows.input (w : Rows W) (hx : allow W j t i p e b d q)
    (f : spare s) (g : e s = p)
    (h : holds W j H (PairLaw.bind 0 q σ) (add p π) (more e δ) (add b μ) (add d ν) x y) :
    PairLaw.holds W H (PairLaw.bind 0 (filterPair b d q) σ)
      (add p π) (more (edit i e s b) δ) x y := by
  intro T ot k P E R m u cu pu eu v cv z
  exact h T ot k P _ _ _ R (w.result m j f)
    u cu pu (w.toColumn m f g pu eu) (w.toPrimary hx m f pu eu)
    (w.toRefined hx f eu _) v cv (w.step hx f z)

theorem late (x : Eventually A α) (y : Eventually p e) : ∃ s, spare s ∧ e s = p ∧ α s = A := by
  obtain ⟨u,h⟩ := x
  obtain ⟨v,g⟩ := y
  exact ⟨2*(u+v)+1,by intro j; unfold row; omega,g _ (by omega),h _ (by omega)⟩

theorem Rows.handler (w : Rows W) (st : PairLaw.stable W)
    (a : Eventually A α) (h : PairLaw.holds W K σ (add A π) (more α δ) x y) :
    holds W j K σ (add A π) (more α δ) (add A μ) (add total ν) x y := by
  intro t ot i p e b d q m
    f cf pf ef bf df g cg fg
    z cz pz ez bz dz u cu zu
  obtain ⟨s,fresh,sp,sa⟩ := late a (st m.1)
  refine h t ot i p _ _ (w.first m s)
    f cf pf ?_ g cg ?_ z cz pz ?_ u cu (w.input m fresh sp zu)
  · intro k x cx vx
    change (α k).holds (Tags.ap f x)
    change (edit i e s b k).holds x at vx
    by_cases n : i = 0 ∧ k = s
    · rw [show edit i e s b k = b from if_pos n] at vx
      rw [n.2,sa]
      exact bf x cx vx
    rw [show edit i e s b k = e k from if_neg n] at vx
    exact ef k x cx vx
  · intro x cx px ex y cy v
    apply fg x cx px _ v.1 v.2.1 y cy v.2.2
    intro k
    by_cases n : k = s
    · change (e k).holds x
      rw [n,sp]
      exact px
    have y : (edit i e s b k).holds x := ex k
    rw [old n] at y
    exact y
  · intro k
    change low H (add (edit i e s b k) (more α δ k)) z
    by_cases n : i = 0 ∧ k = s
    · rw [show edit i e s b k = b from if_pos n]
      exact bz
    rw [show edit i e s b k = e k from if_neg n]
    exact ez k

theorem Rows.closedTerm (w : Rows W) (ok : Ready W j)
    (initW : W (Diagonal.other M) 0 (name a) (uniform (name a)) (upper Tags.tiny))
    {m t} (h : Has 0 [] m t) :
    holds W j t initial seed init seed seed (lowerRaw m) (raw M m) := by
  refine typing ok h (Diagonal.legalBase _) ?_ ⟨0,fun _ _ => rfl⟩ ce ⟨start,fun _ => start⟩
    start (by intro i a e; simp at e) (by intro i a e; simp at e)
  intro i
  have t := w.reuse initW j
  rw [reader,if_neg (by omega)] at t
  exact ⟨0,rfl,t⟩

theorem Rows.member (w : Rows W) (ok : ∀ j, Ready W j)
    (initW : W (Diagonal.other M) 0 (name a) (uniform (name a)) (upper Tags.tiny))
    {t c} (hc : Has 0 [] c (.arr t M)) :
    PairLaw.holds W M initial seed init (lowInput c) (Layered.input M c) := by
  intro T ot i A α q h x cx px ex y cy xy
  let j := i+1
  have a : i ≠ j+2 := by unfold j; omega
  have z := w.closedTerm (ok j) initW hc Tags.bot Tags.cb (Tags.basic _ _ _ _)
    (fun _ => Tags.basic _ _ _ _) (Tags.basic _ _ _ _) (Refine.basic _ _ _ _)
    Tags.bot Tags.cb (basic _ _ _ _ _ _ _ _)
    T ot i A α _ _ q (w.outer h a)
  refine z x cx px ex px ?_ y cy (w.handler (ok j).eventual ((ok j).eventual h) xy)
  intro z X Y _ f cf pf df u cu pu du
  trivial

end F17.Layered.IteratorH.Second
