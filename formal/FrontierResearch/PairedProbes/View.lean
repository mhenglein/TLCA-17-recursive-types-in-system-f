import FrontierResearch.PairedProbes.Policy

namespace F17.Layered.Paired
open Pure.Model
open Tags (ap absD bot cb cp codes closedAp closedAbs constFin eval finAp initial Can extendAt)
open Tags.Boundary (finId)
open Diagonal (code key coded base valid)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Request (Shape Later query view ask output)

def Miss (m : Tm) (d dB : Ty) (u : Trial) (ζ s : Env) :=
  ∀ {dZ ζ' s'}, Good (add (name u.target) (add (name dZ)
    (add (name dB) (add (name d) seed)))) ΓD ζ' s' →
    ζ' 0 = codes.get (u.index+1) → Later ζ s ζ' s' → Silent (s' 4) →
      Tags.val m ζ' s' ≠ u.wanted

/- Only the typing projections of Shape are used. Its sample plays
no role in the policy or in the choice of trial. -/
variable {m} (test : Shape m)
include test

theorem queryOK {d dB dZ A ξ ζ ρ s} {u : Trial} {b}
    (miss : Miss m d dB u (fun i => ζ (i+1)) (fun i => s (i+2)))
    (g : Valid ξ) (v : Good (add (name dZ) (add (name dB) (add (name d) seed))) ΓZ ζ s)
    (r : Valid ρ) (silent : Silent (s 1)) (z : (domain u b).holds (ρ 1)) :
    holds (policy (output m)) (Q a) (add A initial) (add (name d) seed) (val (query m) ξ ζ ρ s) := by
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
  apply respond (u := u) perm (g.pushD ct) vd rd z
  intro hi e
  subst D
  subst i
  exact miss vd rfl ⟨fun _ => rfl,fun _ => rfl⟩ silent

theorem images {d dB A B ξ ζ ρ s i t} {u : Trial} {b}
    (fresh : t ≠ mark u.target b) (miss : Miss m d dB u ζ s)
    (g : Valid ξ)
    (v : Good (add (name dB) (add (name d) seed)) ΓK ζ s)
    (r : Valid ρ) (lo : ζ 1 = codes.get i) (hi : ξ 1 = code t)
    (hh : holds (policy (output m)) (H a) (add A initial) (add (name d) seed) (ρ 4))
    (pg : holds (policy (output m)) (.arr (.var 1) a) (add B (add A initial)) (add (name dB) (add (name d) seed)) (ρ 2))
    (pl : holds (policy (output m)) (FiniteSpecialisation.Joint.L a) (add B (add A initial)) (add (name dB) (add (name d) seed)) (ρ 1))
    {x₀} (cx₀ : Closed x₀) (px₀ : (name quiet).holds x₀)
    {x} (cx : Closed x) (z : (domain u b).holds x) :
    B.holds (run (val (view m) ξ ζ ρ s) x₀ x) := by
  have vn := v.tm N cx₀ (atCarrier (silentOf px₀) _)
  have rn := r.pushD cx
  rw [Request.view,lam _ _ _ _ _ _ cx₀ cx,val,val,val]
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
      (queryOK test (d := d) (dB := dB) (dZ := dZ) miss gz vz rz (silentOf px₀) z)
  intro k₀ ck₀ pk₀ k ck _
  have vk := vn.tm (FiniteSpecialisation.Joint.K a) ck₀ pk₀
  rw [Live.direct,OpenQueries.direct,lam _ _ _ _ _ _ ck₀ ck,val,val]
  refine pg _ (Tags.closedVal _ vk.g vk.r)
    (vk.get 2 (.var 1) (.app (.inst (.var 1) (.var 1)) (.var 6)) (FiniteSpecialisation.Check.sound rfl))
    _ (closed _ g vk.g (rn.pushD ck) vk.r) ?_
  change A.holds (run (run x (ζ 1) (ξ 1)) (s 4) (ρ 4))
  rw [lo,hi]
  change x = bot ∨ x = u.probe b at z
  rcases z with rfl|rfl
  · simp only [run,Tags.apBot]; exact A.base
  rw [u.silent b fresh]
  simp only [run,Tags.apBot]
  exact A.base

end F17.Layered.Paired
