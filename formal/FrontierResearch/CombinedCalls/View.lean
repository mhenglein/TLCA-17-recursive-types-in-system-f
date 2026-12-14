import FrontierResearch.CombinedCalls.Family

namespace F17.Layered.CombinedCalls
open Pure.Model
open Tags (Can Assignment codes ap bot cb cp initial)
open Diagonal (Assign legal code coded base valid)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open F17.Layered.Rows

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Family
open Paired (domain)
open Diagonal (envEq)

variable {m} (p : Expr m (.var 3))
include p

/-- At the request binder the three new arguments are ordinary passing
values. Their resulting context gives the same choices to every leaf. -/
theorem queryOK {out Z τ ζ σ π δ ρ s j}
    (v : Context out 1 ΓZ τ ζ σ (add Z π) δ ρ s)
    (z : (domain (trial j) 0).holds (ρ 1))
    (pn : s 7 = bot) (nn : s 1 = bot)
    (same : δ (j+1,Cofinal.total) 2 = π 1)
    (oldB : ζ 1 ≠ codes.get (j+2)) (oldA : ζ 2 ≠ codes.get (j+2)) :
    Rows.holds (Rows.policy id out) (Q (.var 2)) σ (add Z π) δ
      (val (query m) (coded τ) ζ ρ s) := by
  intro t ot i d e q w f₀ cf₀ pf₀ qf₀ f cf pf b₀ cb₀ pb₀ qb₀ b cb' pb l₀ cl₀ pl₀ ql₀ l cl pl
  have ct : Closed (code t) := cp _
  rw [query,pack,gen _ _ _ _ _ (codes.valid i) ct,envEq,
      lam _ _ _ _ _ _ cf₀ cf,lam _ _ _ _ _ _ cb₀ cb',lam _ _ _ _ _ _ cl₀ cl]
  have u := (((v.ty ot w).tm (.arr a (.var 3)) cf₀ pf₀ qf₀ cf pf).tm
    (.arr (.var 3) a) cb₀ pb₀ qb₀ cb' pb).tm (FiniteSpecialisation.Joint.L a) cl₀ pl₀ ql₀ cl pl
  exact assemble p u.legal u.choices u.named u.stable u.valid u.lower u.upper
    (fun E m h t => allCalls u z pn nn same oldB oldA E m h t)

/-- The reader field can choose any Z. The direct field sees A,
whose lower tag is different from the tag of the trial. -/
theorem images {out τ ζ σ π δ ρ s j i}
    (v : Context out 6 ΓK τ ζ σ π δ ρ s)
    (pn : s 5 = bot) (same : δ (j+1,Cofinal.total) 1 = π 1)
    (oldB : ζ 0 ≠ codes.get (j+2)) (lo : ζ 1 = codes.get i) (oldA : i < j+2)
    {x} (cx : Closed x) (z : (domain (trial j) 0).holds x) :
    (σ 0).holds (run (val (view m) (coded τ) ζ ρ s) bot x) := by
  have vn := v.skip rfl cx
  have g := valid τ
  have pl := v.upper 1 (FiniteSpecialisation.Joint.L a) rfl (by decide)
  have pg := v.upper 2 (.arr (.var 1) a) rfl (by decide)
  have hh := v.upper 4 (H (.var 1)) rfl (by decide)
  rw [view,lam _ _ _ _ _ _ cb cx,val,val,val]
  refine pl _ (Tags.closedVal _ vn.lower.left.g vn.lower.left.r)
    (vn.lower.left.get 2 (P a) _ (askType p)) (vn.lower.get 2 (P a) _ (askType p))
    _ (closed _ g vn.lower.left.g vn.valid vn.lower.left.r) ?_
    _ (Tags.closedVal _ vn.lower.left.g vn.lower.left.r)
    (vn.lower.left.get 2 (.arr (FiniteSpecialisation.Joint.K a) a) Live.direct (FiniteSpecialisation.Check.sound rfl))
    (vn.lower.get 2 (.arr (FiniteSpecialisation.Joint.K a) a) Live.direct (FiniteSpecialisation.Check.sound rfl))
    _ (closed _ g vn.lower.left.g vn.valid vn.lower.left.r) ?_
  · intro Z oz k dZ γ q w z₀ cz₀ pz₀ qz₀ y cy py
    have cZ : Closed (code Z) := cp _
    have vz := (vn.ty oz w).tm a cz₀ pz₀ qz₀ cy py
    have gz := valid (Diagonal.extend Z τ)
    rw [ask,gen _ _ _ _ _ (codes.valid k) cZ,envEq,lam _ _ _ _ _ _ cz₀ cy,val,val]
    refine pg _ (Tags.closedVal _ vz.lower.left.g vz.lower.left.r)
      (vz.lower.left.get 3 (.var 2) _ (supplied p)) (vz.lower.get 3 (.var 2) _ (supplied p))
      _ (closed _ gz vz.lower.left.g vz.valid vz.lower.left.r) ?_
    rw [val,val]
    exact hh _ (Tags.closedVal _ vz.lower.left.g vz.lower.left.r)
      (vz.lower.left.get 3 (Q (.var 2)) _ (queryType p)) (vz.lower.get 3 (Q (.var 2)) _ (queryType p))
      _ (closed _ gz vz.lower.left.g vz.valid vz.lower.left.r)
      (queryOK p vz z pn rfl same oldB (fun e => earlier oldA (lo.symm.trans e)))
  intro k₀ ck₀ pk₀ qk₀ k ck pk
  have vk := vn.tm (FiniteSpecialisation.Joint.K a) ck₀ pk₀ qk₀ ck pk
  rw [Live.direct,OpenQueries.direct,lam _ _ _ _ _ _ ck₀ ck,val,val]
  refine pg _ (Tags.closedVal _ vk.lower.left.g vk.lower.left.r)
    (vk.lower.left.get 2 (.var 1) (.app (.inst (.var 1) (.var 1)) (.var 6)) (FiniteSpecialisation.Check.sound rfl))
    (vk.lower.get 2 (.var 1) (.app (.inst (.var 1) (.var 1)) (.var 6)) (FiniteSpecialisation.Check.sound rfl))
    _ (closed _ g vk.lower.left.g vk.valid vk.lower.left.r) ?_
  change (σ 1).holds (run (run x (ζ 1) (code (τ 1))) (s 4) (ρ 4))
  rw [lo,silent z (Nat.ne_of_lt oldA)]
  simp only [run,Tags.apBot]
  exact (σ 1).base
end Family
end F17.Layered.CombinedCalls
