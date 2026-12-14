import FrontierResearch.ReplyFunctions.Shell

/-! The two uses of the chosen domain inside the actual view. -/
namespace F17.Layered
open Pure.Model
open Tags (ap bot cb cp codes closedAp extendAt initial Can Assignment)
open Diagonal (code coded base valid)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev add := extendAt 0

namespace Request

/-- Keep the older arguments literally unchanged. In ΓD the two
additional type slots are D,Z. The five term slots are l',b,a,z,n. -/
def Later (ζ s ζ' s' : Env) :=
  (∀ i, ζ' (i+2) = ζ i) ∧ (∀ i, s' (i+5) = s i)

def Miss {m} (test : Shape m) (d dB target : Ty) (ζ s : Env) :=
  ∀ {dZ ζ' s'}, Good (add (name (large target)) (add (name dZ)
    (add (name dB) (add (name d) seed)))) ΓD ζ' s' →
    ζ' 0 = codes.get 1 → Later ζ s ζ' s' → Tags.val m ζ' s' ≠ test.sample.value

namespace Shape
variable {m} (test : Shape m)
include test

theorem queryOK {d dB dZ A ξ ζ ρ s target}
    (miss : Miss test d dB target (fun i => ζ (i+1)) (fun i => s (i+2)))
    (g : Valid ξ) (v : Good (add (name dZ) (add (name dB) (add (name d) seed))) ΓZ ζ s)
    (r : Valid ρ) (z : (chosen (target)).holds (ρ 1)) :
    holds test.world (Q a) (add A initial) (add (name d) seed) (val (query m) ξ ζ ρ s) := by
  intro t _ i D q perm f₀ cf₀ pf₀ f cf pf b₀ cb₀ pb₀ b cb' _ l₀ cl₀ pl₀ l cl _
  have ct : Closed (code t) := cp _
  rw [query,pack,gen _ _ _ _ _ (codes.valid i) ct,lam _ _ _ _ _ _ cf₀ cf,
      lam _ _ _ _ _ _ cb₀ cb',lam _ _ _ _ _ _ cl₀ cl,val,val]
  have vd : Good (add (name D) (add (name dZ) (add (name dB) (add (name d) seed)))) ΓD
      (push (codes.get i) ζ) (push l₀ (push b₀ (push f₀ s))) :=
    ((((v.ty i D).tm (.arr a (.var 3)) cf₀ pf₀).tm (.arr (.var 3) a) cb₀ pb₀).tm
      (FiniteSpecialisation.Joint.L a) cl₀ pl₀)
  have rd := ((r.pushD cf).pushD cb').pushD cl
  refine pf _ (Tags.closedVal _ vd.g vd.r)
    (vd.get 4 a _ test.callType)
    _ (closed _ (g.pushD ct) vd.g rd vd.r) ?_
  rw [val,val,val]
  apply respond (sample := test.sample) (d := target) perm (g.pushD ct) vd rd z
  intro hi e
  subst D
  subst i
  exact miss vd rfl ⟨fun _ => rfl,fun _ => rfl⟩

theorem images {d dB A B ξ ζ ρ s i t target}
    (fresh : d ≠ large target) (miss : Miss test d dB target ζ s)
    (perm : test.world t i d A) (g : Valid ξ)
    (v : Good (add (name dB) (add (name d) seed)) ΓK ζ s)
    (r : Valid ρ) (lo : ζ 1 = codes.get i) (hi : ξ 1 = code t)
    (hh : holds test.world (H a) (add A initial) (add (name d) seed) (ρ 4))
    (pg : holds test.world (.arr (.var 1) a) (add B (add A initial)) (add (name dB) (add (name d) seed)) (ρ 2))
    (pl : holds test.world (FiniteSpecialisation.Joint.L a) (add B (add A initial)) (add (name dB) (add (name d) seed)) (ρ 1))
    {x₀} (cx₀ : Closed x₀) (px₀ : low N (add (name dB) (add (name d) seed)) x₀)
    {x} (cx : Closed x) (z : (chosen (target)).holds x) :
    B.holds (run (val (view m) ξ ζ ρ s) x₀ x) := by
  have vn := v.tm N cx₀ px₀
  have rn := r.pushD cx
  rw [view,lam _ _ _ _ _ _ cx₀ cx,val,val,val]
  refine pl _ (Tags.closedVal _ vn.g vn.r) (vn.get 2 (P a) _ test.askType)
    _ (closed _ g vn.g rn vn.r) ?_ _ (Tags.closedVal _ vn.g vn.r)
    (vn.get 2 (.arr (FiniteSpecialisation.Joint.K a) a) Live.direct (FiniteSpecialisation.Check.sound rfl)) _ (closed _ g vn.g rn vn.r) ?_
  · intro Z _ j dZ q _ z₀ cz₀ pz₀ y cy _
    have cZ : Closed (code Z) := cp _
    have vz := (vn.ty j dZ).tm a cz₀ pz₀
    have gz := g.pushD cZ
    have rz := rn.pushD cy
    rw [ask,gen _ _ _ _ _ (codes.valid j) cZ,lam _ _ _ _ _ _ cz₀ cy,val,val]
    refine pg _ (Tags.closedVal _ vz.g vz.r)
      (vz.get 3 (.var 2) _ test.supplied)
      _ (closed _ gz vz.g rz vz.r) ?_
    rw [val,val]
    exact hh _ (Tags.closedVal _ vz.g vz.r)
      (vz.get 3 (Q (.var 2)) _ test.queryType) _ (closed _ gz vz.g rz vz.r)
      (queryOK test (d := d) (dB := dB) (dZ := dZ) miss gz vz rz z)
  intro k₀ ck₀ pk₀ k ck _
  have vk := vn.tm (FiniteSpecialisation.Joint.K a) ck₀ pk₀
  rw [Live.direct,OpenQueries.direct,lam _ _ _ _ _ _ ck₀ ck,val,val]
  refine pg _ (Tags.closedVal _ vk.g vk.r)
    (vk.get 2 (.var 1) (.app (.inst (.var 1) (.var 1)) (.var 6)) (FiniteSpecialisation.Check.sound rfl))
    _ (closed _ g vk.g (rn.pushD ck) vk.r) ?_
  change A.holds (run (run x (ζ 1) (ξ 1)) (s 4) (ρ 4))
  rw [lo,hi]
  change x = bot ∨ x = probe (target) at z
  rcases z with rfl|rfl
  · simp only [run,Tags.apBot]; exact A.base
  rw [test.sample.silent perm fresh]
  simp only [run,Tags.apBot]
  exact A.base

end Shape

variable {m} (test : Test m)
include test

theorem queryOK {d dB dZ A ξ ζ ρ s}
    (g : Valid ξ) (v : Good (add (name dZ) (add (name dB) (add (name d) seed))) ΓZ ζ s)
    (r : Valid ρ) (z : (chosen (test.target d)).holds (ρ 1)) :
    holds test.world (Q a) (add A initial) (add (name d) seed) (val (query m) ξ ζ ρ s) :=
  test.shape.queryOK (d := d) (dB := dB) (dZ := dZ)
    (fun w e _ => test.different w e) g v r z

theorem images {d dB A B ξ ζ ρ s i t}
    (perm : test.world t i d A) (g : Valid ξ)
    (v : Good (add (name dB) (add (name d) seed)) ΓK ζ s)
    (r : Valid ρ) (lo : ζ 1 = codes.get i) (hi : ξ 1 = code t)
    (hh : holds test.world (H a) (add A initial) (add (name d) seed) (ρ 4))
    (pg : holds test.world (.arr (.var 1) a) (add B (add A initial)) (add (name dB) (add (name d) seed)) (ρ 2))
    (pl : holds test.world (FiniteSpecialisation.Joint.L a) (add B (add A initial)) (add (name dB) (add (name d) seed)) (ρ 1))
    {x₀} (cx₀ : Closed x₀) (px₀ : low N (add (name dB) (add (name d) seed)) x₀)
    {x} (cx : Closed x) (z : (chosen (test.target d)).holds x) :
    B.holds (run (val (view m) ξ ζ ρ s) x₀ x) :=
  test.shape.images (dB := dB) (B := B) (test.fresh d)
    (fun w e _ => test.different w e) perm g v r lo hi hh pg pl cx₀ px₀ cx z

end Request

theorem queryOK {d dB dZ A ξ ζ ρ s}
    (g : Valid ξ) (v : Good (add (name dZ) (add (name dB) (add (name d) seed))) ΓZ ζ s)
    (r : Valid ρ) (z : (chosen d).holds (ρ 1)) :
    holds W (Q a) (add A initial) (add (name d) seed) (val Live.query ξ ζ ρ s) :=
  Request.queryOK Request.original (d := d) (dB := dB) (dZ := dZ) g v r z

theorem images {d dB A B ξ ζ ρ s i t}
    (perm : W t i d A) (g : Valid ξ)
    (v : Good (add (name dB) (add (name d) seed)) ΓK ζ s)
    (r : Valid ρ) (lo : ζ 1 = codes.get i) (hi : ξ 1 = code t)
    (hh : holds W (H a) (add A initial) (add (name d) seed) (ρ 4))
    (pg : holds W (.arr (.var 1) a) (add B (add A initial)) (add (name dB) (add (name d) seed)) (ρ 2))
    (pl : holds W (FiniteSpecialisation.Joint.L a) (add B (add A initial)) (add (name dB) (add (name d) seed)) (ρ 1))
    {x₀} (cx₀ : Closed x₀) (px₀ : low N (add (name dB) (add (name d) seed)) x₀)
    {x} (cx : Closed x) (z : (chosen d).holds x) :
    B.holds (run (val Live.view ξ ζ ρ s) x₀ x) :=
  Request.images Request.original (dB := dB) (B := B) perm g v r lo hi hh pg pl cx₀ px₀ cx z

end F17.Layered
