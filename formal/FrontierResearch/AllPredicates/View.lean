import FrontierResearch.AllPredicates.Policy

namespace F17.Layered.Rows
open Pure.Model
open Paired (Trial mark domain)
open Tags (ap absD bot cb cp codes closedAp closedAbs constFin eval finAp initial Can extendAt)
open Tags.Boundary (finId)
open Diagonal (code key coded base valid)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Request (Shape Later query view ask output)

/-- The same three graph values must pass at every requested predicate.
No slot here mentions the later variable Z. -/
def Extra (R : Can → Can) (d : Ty) (s : Env) :=
  ∀ X, (∀ x, Closed x → (R X).holds x → (name d).holds (ap (s 2) x)) ∧
    (∀ x, Closed x → (name d).holds x → (R X).holds (ap (s 1) x)) ∧
    low (FiniteSpecialisation.Joint.L a) (add (R X) seed) (s 0)

def Miss (R : Can → Can) (m : Tm) (d dB : Ty) (u : Trial) (ζ s : Env) :=
  ∀ {dZ ζ' s'}, Good (add (name u.target) (add (name dZ)
    (add (name dB) (add (name d) seed)))) ΓD ζ' s' →
    ζ' 0 = codes.get (u.index+1) → Later ζ s ζ' s' → s' 4 = bot → Extra R d s' →
      Tags.val m ζ' s' ≠ u.wanted

/- Only the typing projections of Shape are used. Its sample plays
no role in the policy or in the choice of trial. -/
variable {m} {R : Can → Can} (test : Shape m)
include test

theorem queryOK {d dB dZ A} {α : Column} {β γ ξ ζ ρ s} {u : Trial} {b}
    (same : ∀ X, α (u.index,X) = name d)
    (miss : Miss R m d dB u (fun i => ζ (i+1)) (fun i => s (i+2)))
    (g : Valid ξ) (v : Both (add (name dZ) (add (name dB) (add (name d) seed)))
      (more γ (more β (more α init))) ΓZ ζ s)
    (r : Valid ρ) (silent : s 1 = bot) (z : (domain u b).holds (ρ 1)) :
    holds (policy R (output m)) (Q a) (add A initial) (add (name d) seed) (more α init)
      (val (query m) ξ ζ ρ s) := by
  intro t _ i D δ q perm f₀ cf₀ pf₀ qf₀ f cf pf b₀ cb₀ pb₀ qb₀ b cb' _ l₀ cl₀ pl₀ ql₀ l cl _
  have ct : Closed (code t) := cp _
  rw [query,pack,gen _ _ _ _ _ (codes.valid i) ct,lam _ _ _ _ _ _ cf₀ cf,
      lam _ _ _ _ _ _ cb₀ cb',lam _ _ _ _ _ _ cl₀ cl,val,val]
  have vd : Both (add (name D) (add (name dZ) (add (name dB) (add (name d) seed))))
      (more δ (more γ (more β (more α init)))) ΓD
      (push (codes.get i) ζ) (push l₀ (push b₀ (push f₀ s))) :=
    ((((v.ty i D δ).tm (.arr a (.var 3)) cf₀ pf₀ qf₀).tm (.arr (.var 3) a) cb₀ pb₀ qb₀).tm
      (FiniteSpecialisation.Joint.L a) cl₀ pl₀ ql₀)
  have rd := ((r.pushD cf).pushD cb').pushD cl
  refine pf _ (Tags.closedVal _ vd.left.g vd.left.r)
    (vd.left.get 4 a _ test.callType)
    (vd.get 4 a _ test.callType)
    _ (closed _ (g.pushD ct) vd.left.g rd vd.left.r) ?_
  rw [val,val,val]
  apply respond (u := u) perm (g.pushD ct) vd.left rd z
  intro hi e
  subst D
  subst i
  apply miss vd.left rfl ⟨fun _ => rfl,fun _ => rfl⟩ silent
  have ed := (perm.2.1 u.index rfl).2.1
  subst δ
  intro X
  have hit : special (name u.target) u.index R (u.index,X) = R X := if_pos rfl
  have fX : ∀ x, Closed x → (special (name u.target) u.index R (u.index,X)).holds x → (α (u.index,X)).holds (ap f₀ x) :=
    qf₀ (u.index,X)
  have bX : ∀ x, Closed x → (α (u.index,X)).holds x → (special (name u.target) u.index R (u.index,X)).holds (ap b₀ x) :=
    qb₀ (u.index,X)
  have lX : low (FiniteSpecialisation.Joint.L a)
      (add (special (name u.target) u.index R (u.index,X)) seed) l₀ := ql₀ (u.index,X)
  rw [same X,hit] at fX bX
  rw [hit] at lX
  exact ⟨fX,bX,lX⟩

theorem images {d dB A B} {α : Column} {β ξ ζ ρ s i t} {u : Trial} {b}
    (same : ∀ X, α (u.index,X) = name d)
    (fresh : t ≠ mark u.target b) (miss : Miss R m d dB u ζ s)
    (g : Valid ξ)
    (v : Both (add (name dB) (add (name d) seed)) (more β (more α init)) ΓK ζ s)
    (r : Valid ρ) (lo : ζ 1 = codes.get i) (hi : ξ 1 = code t)
    (hh : holds (policy R (output m)) (H a) (add A initial) (add (name d) seed) (more α init) (ρ 4))
    (pg : holds (policy R (output m)) (.arr (.var 1) a) (add B (add A initial)) (add (name dB) (add (name d) seed))
      (more β (more α init)) (ρ 2))
    (pl : holds (policy R (output m)) (FiniteSpecialisation.Joint.L a) (add B (add A initial)) (add (name dB) (add (name d) seed))
      (more β (more α init)) (ρ 1))
    {x₀} (cx₀ : Closed x₀) (px₀ : (name N).holds x₀) (zero : Tags.tiny.holds x₀)
    {x} (cx : Closed x) (z : (domain u b).holds x) :
    B.holds (run (val (view m) ξ ζ ρ s) x₀ x) := by
  have vn := v.tm N cx₀ px₀ (fun _ => px₀)
  have rn := r.pushD cx
  rw [Request.view,lam _ _ _ _ _ _ cx₀ cx,val,val,val]
  refine pl _ (Tags.closedVal _ vn.left.g vn.left.r) (vn.left.get 2 (P a) _ test.askType)
    (vn.get 2 (P a) _ test.askType)
    _ (closed _ g vn.left.g rn vn.left.r) ?_ _ (Tags.closedVal _ vn.left.g vn.left.r)
    (vn.left.get 2 (.arr (FiniteSpecialisation.Joint.K a) a) Live.direct (FiniteSpecialisation.Check.sound rfl))
    (vn.get 2 (.arr (FiniteSpecialisation.Joint.K a) a) Live.direct (FiniteSpecialisation.Check.sound rfl))
    _ (closed _ g vn.left.g rn vn.left.r) ?_
  · intro Z _ j dZ γ q _ z₀ cz₀ pz₀ qz₀ y cy _
    have cZ : Closed (code Z) := cp _
    have vz := (vn.ty j dZ γ).tm a cz₀ pz₀ qz₀
    have gz := g.pushD cZ
    have rz := rn.pushD cy
    rw [ask,gen _ _ _ _ _ (codes.valid j) cZ,lam _ _ _ _ _ _ cz₀ cy,val,val]
    refine pg _ (Tags.closedVal _ vz.left.g vz.left.r)
      (vz.left.get 3 (.var 2) _ test.supplied)
      (vz.get 3 (.var 2) _ test.supplied)
      _ (closed _ gz vz.left.g rz vz.left.r) ?_
    rw [val,val]
    exact hh _ (Tags.closedVal _ vz.left.g vz.left.r)
      (vz.left.get 3 (Q (.var 2)) _ test.queryType)
      (vz.get 3 (Q (.var 2)) _ test.queryType)
      _ (closed _ gz vz.left.g rz vz.left.r)
      (queryOK test (d := d) (dB := dB) (dZ := dZ) same miss gz vz rz zero z)
  intro k₀ ck₀ pk₀ qk₀ k ck _
  have vk := vn.tm (FiniteSpecialisation.Joint.K a) ck₀ pk₀ qk₀
  rw [Live.direct,OpenQueries.direct,lam _ _ _ _ _ _ ck₀ ck,val,val]
  refine pg _ (Tags.closedVal _ vk.left.g vk.left.r)
    (vk.left.get 2 (.var 1) (.app (.inst (.var 1) (.var 1)) (.var 6)) (FiniteSpecialisation.Check.sound rfl))
    (vk.get 2 (.var 1) (.app (.inst (.var 1) (.var 1)) (.var 6)) (FiniteSpecialisation.Check.sound rfl))
    _ (closed _ g vk.left.g (rn.pushD ck) vk.left.r) ?_
  change A.holds (run (run x (ζ 1) (ξ 1)) (s 4) (ρ 4))
  rw [lo,hi]
  change x = bot ∨ x = u.probe b at z
  rcases z with rfl|rfl
  · simp only [run,Tags.apBot]; exact A.base
  rw [u.silent b fresh]
  simp only [run,Tags.apBot]
  exact A.base

end F17.Layered.Rows
