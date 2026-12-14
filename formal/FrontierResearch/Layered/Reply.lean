import FrontierResearch.Layered.Lower

/-! Run the actual lower handler on a constant package. -/
namespace F17.Layered
open Pure.Model
open Tags (ap absD bot cb codes constFin finAp closedAbs closedAp eval extendAt)
open Tags.Boundary (finId)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint

set_option maxRecDepth 4096

theorem carried {ζ ρ : Env} (g : Valid ζ) (v : Valid ρ) {x} (cx : Closed x) :
    Tags.val Live.carry ζ (push (constant x) ρ) = constant (ap (ρ 2) x) := by
  rw [Live.carry,pack,Tags.val,constant]
  apply Tags.absEq
  intro e ce
  rw [Tags.val]
  apply Tags.absEq
  intro u cu
  rw [Tags.val]
  apply Tags.absEq
  intro w cw
  rw [Tags.val]
  apply Tags.absEq
  intro z cz
  let σ := push z (push w (push u (push (constant x) ρ)))
  have vs := (((v.pushD (constClosed cx)).pushD cu).pushD cw).pushD cz
  have p := Tags.closedVal Live.pre (g.pushD ce) vs
  have q := Tags.closedVal Live.post (g.pushD ce) vs
  change ap (ρ 2) (ap (ap (ap (ap (constant x) e)
      (Tags.val Live.pre (push e ζ) σ)) (Tags.val Live.post (push e ζ) σ)) z) = _
  rw [constant,eval (constFin _) ce,eval (constFin _) p,eval (constFin _) q,eval (constFin _) cz]

def decode (b h x : D) := ap b (ap h (constant x))

theorem decFin (b h) : Tags.Fin (decode b h) := by
  have p : Tags.Fin constant := fun x z => finId x (cod (cod (cod (cod z))))
  exact finAp (constFin _) (finAp (constFin _) p)

theorem decoded {ζ ρ : Env} (g : Valid ζ) (v : Valid ρ) {x} (cx : Closed x) :
    ap (Tags.val Live.reply ζ ρ) (constant x) = decode (ρ 1) (ρ 9) (ap (ρ 2) x) := by
  rw [Live.reply,Tags.val,eval (Tags.finVal _ (Tags.fixed _) (Tags.change _)) (constClosed cx),
      Tags.val,Tags.val,Tags.val,Tags.val,carried g v cx]
  rfl

/-- t describes the old return type. At the probe, position 2 is
D→A, 1 is A→D and 9 is the original outer handler. -/
theorem replyNe {ζ ρ : Env} (g : Valid ζ) (v : Valid ρ) {t : Ty} {π}
    (f : ∀ x, Closed x → (name (large t)).holds x → (name t).holds (ap (ρ 2) x))
    (b : ∀ x, Closed x → (name t).holds x → (name (large t)).holds (ap (ρ 1) x))
    (h : low (H a) (extendAt 0 (name t) π) (ρ 9)) :
    Tags.val Live.reply ζ ρ ≠ read := by
  intro e
  apply noSplit (v 2) (decFin (ρ 1) (ρ 9)) (fun x _ => closedAp (v 1) _) f
  · intro x cx px
    exact b _ (closedAp (v 9) _) (h _ (constClosed cx) (constPass px _))
  intro x cx
  rw [← decoded g v cx,e,readAt cx]

end F17.Layered
