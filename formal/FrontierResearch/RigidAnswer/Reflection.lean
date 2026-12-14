import FrontierResearch.MenuDiagonal.Loop

/-! A fixed free answer A at index zero. Its tag stays the same as
the predicate varies. Even the two maps may have extra type parameters. -/
namespace F17.RigidAnswer
open Pure.Model Diagonal
open Tags (Can ap bot cb absD closedAbs closedAp eval constFin initial extendAt)

def body (n : Ty) := Ty.arr (.arr n (.var 0)) (.var 0)
def env (a : Can) := extendAt 0 a initial
def test (a : Can) (n : Ty) := holds full n (env a)
def result (a : Can) (J : D → Prop) (p : D) :=
  ∀ k, Closed k → (∀ x, Closed x → J x → a.holds (ap k x)) → a.holds (ap p k)

theorem typed {k m t} (h : Has k [] m t) (a : Can) :
    test a t (raw I m) := by
  let s : Sites := fun _ _ => False
  have u : permits full s := fun l _ _ g => g _ (filledClosed l _ _) _ trivial
  refine typing u h ?_ (legalBase I) (fun _ => trivial) Stream.Raw.valid (by intro i b e; simp at e)
  suffices q : ∀ j Γ, ¬ contains s j Γ m from q k []
  clear h
  induction m <;> simp_all [contains,s]

structure Reflect (a : Can) (J : D → Prop) (E : D) : Prop where
  closed : Closed E
  base : J bot
  law : ∀ p, Closed p → (J (ap E p) ↔ result a J p)

theorem reflects {k n e d} (h : Embeds k (body n) n e d) (a : Can) :
    Reflect a (test a n) (raw I e) := by
  refine ⟨closedRaw _ _,basic _ _ _,fun p hp => ⟨fun j => ?_,typed h.code a p hp⟩⟩
  have l (m t) (v : Has k [] m t) :
      val m (coded (base I)) (push p Stream.Raw.empty) = raw I m := by
    have z := upTm m 0 p (coded (base I)) Stream.Raw.empty
    rw [(Stream.closed v (Nat.zero_le 0)).1,insert_zero] at z
    exact z
  have eq := sound h.left (valid (base I)) (Stream.Raw.valid.pushD hp)
  change ap (val d _ _) (ap (val e _ _) p) = p at eq
  rw [l _ _ h.decode,l _ _ h.code] at eq
  have s := typed h.decode a _ (closedAp (closedRaw I e) p) j
  rwa [eq] at s

theorem diagonal {J : D → Prop} {f : D} (u : Closed f)
    (neg : ∀ x, Closed x → (J (ap f x) ↔ ¬ J x)) : False := by
  obtain ⟨v,w⟩ := MenuDiagonal.raw (F := ap f)
    (Tags.finAp (constFin _) (Tags.finAp Tags.Boundary.finId Tags.Boundary.finId))
    (closedAp u)
  have h := neg _ v
  have k := (iff_of_eq (congrArg J w)).trans h
  exact (fun p => k.mp p p) (k.mpr (fun p => k.mp p p))

end F17.RigidAnswer
