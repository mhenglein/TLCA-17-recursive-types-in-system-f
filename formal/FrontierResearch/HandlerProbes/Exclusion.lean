import FrontierResearch.HandlerProbes.Path

/-! Two handler-sensitive probes suffice at any depth of Path. This
includes the exact term escaping every original pulse list. -/
namespace F17.FiniteSpecialisation.Joint.Active
open Diagonal Tm Pure.Model
open Tags (ap cb cp bot closedAp tiny initial eval extendAt)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def tests := [FiniteSelectors.sel 0,FiniteSelectors.sel 1]

theorem allowed : OpenQueries.good tests := by
  intro i u
  simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl|rfl
  · exact ⟨(FiniteSelectors.shape 0).1,by decide⟩
  · exact ⟨(FiniteSelectors.shape 1).1,by decide⟩

theorem spare (A : Ty) : ∃ i ∈ tests, A ≠ i := by
  by_cases e : A = FiniteSelectors.sel 0
  · exact ⟨FiniteSelectors.sel 1,by simp [tests],by rw [e]; decide⟩
  exact ⟨FiniteSelectors.sel 0,by simp [tests],e⟩

theorem images {m s w} (hm : Path 2 1 6 m) (hs : Path 1 1 6 s)
    (ξ ρ : Env) (t : Valid ξ) (r : Valid ρ) {P₀ S : Tags.Can}
    (h : holds (W tests w) (H a) (extendAt 0 P₀ initial) (ρ 4))
    (g : ∀ x, Closed x → P₀.holds x → S.holds (ap (ρ 2) x))
    (l : holds (W tests w) (L a) (extendAt 0 S (extendAt 0 P₀ initial)) (ρ 1))
    {x} (cx : Closed x) (u : weak x) (d : ap x (ξ 1) = bot) :
    S.holds (ap (val (view m s) ξ ρ) x) := by
  rw [view,val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cx,val,val,val]
  refine l _ (closedVal _ t (r.pushD cx)) ?_ _ (closedVal _ t (r.pushD cx)) ?_
  · intro Z _ _ _ z cz _
    have c : Closed (code Z) := cp _
    rw [left,val,eval (finVal _ (Tags.change _) (Tags.fixed _)) c,val,
      eval (finVal _ (Tags.fixed _) (Tags.change _)) cz,val,val]
    have tv := t.pushD c
    have rv := (r.pushD cx).pushD cz
    exact g _ (closedVal m tv rv) (travels hm tv rv d u h)
  intro k ck _
  rw [right,val,eval (finVal _ (Tags.fixed _) (Tags.change _)) ck,val,val]
  have rv := (r.pushD cx).pushD ck
  exact g _ (closedVal s t rv) (travels hs t rv d u h)

theorem passes {m s} (hm : Path 2 1 6 m) (hs : Path 1 1 6 s) (w) :
    holds (W tests w) N initial (start N (block m s)) := by
  unfold block Probes.shell
  rw [BooleanPairing.Unsafe.startLam]
  intro A o P _ h ch ph
  have ca : Closed (code A) := cp _
  rw [val,eval (finVal _ (Tags.change _) (Tags.fixed _)) ca,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) ch,val,val]
  have vr := (F17.Stream.Raw.valid.pushD cb).pushD ch
  have vt := (valid (base N)).pushD ca
  refine ph _ (closedVal _ vt vr) ?_
  intro X ox S _ f cf pf g cg pg l cl pl
  have cx : Closed (code X) := cp _
  unfold pack
  rw [val,eval (finVal _ (Tags.change _) (Tags.fixed _)) cx,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cf,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cg,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cl,val,val]
  let ξ := push (code X) (push (code A) (coded (base N)))
  let ρ := push l (push g (push f (push h (push bot F17.Stream.Raw.empty))))
  have vρ : Valid ρ := ((vr.pushD cf).pushD cg).pushD cl
  have vξ : Valid ξ := vt.pushD cx
  refine pf _ (closedVal _ vξ vρ) ?_
  rw [val,val,val]
  refine pl _ (closedVal _ vξ vρ) ?_ _ (closedVal _ vξ vρ) ?_
  · intro Z _ _ _ b cb' _
    have cz : Closed (code Z) := cp _
    rw [keep,val,eval (finVal _ (Tags.change _) (Tags.fixed _)) cz,
      val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cb']
    simp only [val,ρ,push,Tags.apBot]
    exact S.base
  intro k ck pk
  rw [Probes.field,val,eval (finVal _ (Tags.fixed _) (Tags.change _)) ck]
  have eq : tag N ξ = code N := by
    unfold ξ
    rw [envEq,envEq]
    have l : legal (extend X (extend A (base N))) := by
      rintro (_|_|i)
      · exact ox
      · exact o
      · exact legalBase N i
    rw [packed l,literal closedN]
  change S.holds (ap (ap (ap k (tag N ξ)) (val (view m s) ξ (push k ρ))) bot)
  rw [eq]
  obtain ⟨i,ui,d⟩ := spare A
  let q := extra tiny (beacon i)
  have ok : W tests w N q := fun _ => .inr ⟨i,ui,.inr rfl⟩
  refine pk N closedN q ok _ (closedVal _ vξ (vρ.pushD ck)) ?_ bot cb (basic _ _ _)
  intro x c z
  refine images hm hs ξ (push k ρ) vξ (vρ.pushD ck) (P₀ := P) (S := S) ph pg pl c ?_ ?_
  · intro j
    change x = bot ∨ x = beacon i at z
    rcases z with rfl|rfl
    · exact .inl (Tags.apBot _)
    by_cases e : j = i
    · exact .inr (by rw [e,listens])
    exact .inl (quiet e)
  change ap x (code A) = bot
  change x = bot ∨ x = beacon i at z
  rcases z with rfl|rfl
  · exact Tags.apBot _
  exact quiet d

theorem sameStart {m s c r f} (hm : Path 2 1 6 m) (hs : Path 1 1 6 s)
    (e : start N c = start N (block m s))
    (hr : Has 0 [] r (Interaction.recursion N f)) : ¬ Algebra.Law N c r := by
  intro law
  apply necessary allowed hr law
  rw [e]
  exact passes hm hs _

theorem noRule {r} (hr : Has 0 [] r (RType N)) : ¬ Algebra.Law N OpenQueries.ctor r :=
  sameStart (f := P a) pathFirst pathLast rfl hr

/-- Bounded examples do not witness the induction. Give separately
checked typings and open reductions at two successive depths. -/
def twice := next 2 1 6 (next 3 5 10 (finish 4 9 (var 14)))
def deeper := block twice last
def read2 := app decode (app deeper (var 0))
def fold2 := app foldI (app deeper (var 0))
theorem pathTwice : Path 2 1 6 twice := .again (.again (.stop _ _ _ _))

theorem deeperControl :
    Has 0 [] deeper (.arr (P N) N) ∧
    Has 0 [P N] read2 (P N) ∧ Has 1 [P N,K a] fold2 a ∧
    Conv read2 (var 0) ∧ Conv fold2 rhs ∧
    ∀ r, Has 0 [] r (RType N) → ¬ Algebra.Law N deeper r := by
  refine ⟨Check.sound rfl,Check.sound rfl,Check.sound rfl,?_,?_,fun _ hr =>
    sameStart (f := P a) pathTwice pathLast rfl hr⟩
  · apply Conv.trans _ ((expandN (var 0)).property)
    exact (Check.norm 40 read2).property
  apply Conv.trans (Check.norm 40 fold2).property
  exact (Check.norm 40 rhs).property.symm

end F17.FiniteSpecialisation.Joint.Active
