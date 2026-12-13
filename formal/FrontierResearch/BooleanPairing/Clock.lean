import FrontierResearch.Positions.Mask

namespace F17.BooleanPairing.Clock
open Pure.Model F17.Positions Tags

def iter (f : D) : Nat → D → D
  | 0, x => x
  | n+1, x => ap f (iter f n x)

def tick : D := absD (fun x => absD (fun u => ap u x))

def identity : D := absD (fun x => x)

private theorem identityFin : Fin (fun x => x) :=
  Tags.Boundary.finId

private theorem identityClosed : Closed identity := by
  exact closedAbs identityFin (fun _ h => h)

private theorem tickFin : Fin (fun x => absD (fun u => ap u x)) := by
  intro X a h
  simp only [absD] at h ⊢
  change (∃ us, hull (dom a) (Tok.arr us (cod a)) ∧ Fits X us) at h
  rcases h with ⟨us, hu, hx⟩
  refine ⟨us, hx, ?_⟩
  intro Y hy
  exact ⟨us, hu, hy⟩

theorem tickClosed : Closed tick := by
  unfold tick
  exact closedAbs tickFin (fun x hx =>
    closedAbs (finAp identityFin (constFin x)) (fun _ hu => closedAp hu x))

private theorem tickApply {x} (hx : Closed x) :
    ap tick x = absD (fun u => ap u x) := by
  exact eval tickFin hx

private theorem identityApply {x} (hx : Closed x) : ap identity x = x :=
  eval identityFin hx

private theorem invert {x} (hx : Closed x) : ap (ap tick x) identity = x := by
  rw [tickApply hx, eval (finAp identityFin (constFin x)) identityClosed,
    identityApply hx]

private theorem orbitClosed {f} (hf : Closed f) {x} (hx : Closed x) :
    ∀ n, Closed (iter f n x)
  | 0 => hx
  | _n+1 => closedAp hf _

private theorem tickInjective {x y} (hx : Closed x) (hy : Closed y)
    (h : ap tick x = ap tick y) : x = y := by
  rw [← invert hx, ← invert hy, h]

private theorem tickNotBig {x} (hx : Closed x) : ap tick x ≠ big := by
  intro h
  have e := congrFun h .ground
  rw [tickApply hx,absD,ap] at e
  simp [hull,dom,big] at e

private theorem tickNotBot {x} (hx : Closed x) : ap tick x ≠ bot := by
  intro h
  have e := congrFun h (.arr [.ground] .ground)
  rw [tickApply hx,absD,ap,bot] at e
  have p : ∃ us, hull (dom (.arr [.ground] .ground))
      (Tok.arr us (cod (.arr [.ground] .ground))) ∧ Fits x us := by
    refine ⟨[], ?_, by simp [Fits]⟩
    change ∃ v ∈ [Tok.ground], Ent v (Tok.arr [] Tok.ground)
    refine ⟨Tok.ground, by simp, ?_⟩
    exact .arrow (by intro u hu; cases hu) .refl
  simp only [e] at p

private theorem seedClosed (x : Bool) :
    Closed (if x then big else bot) := by
  cases x <;> simp [bigClosed,cb]

private theorem baseDistinct (x y : Bool) (h :
    (if x then big else bot) = (if y then big else bot)) : x = y := by
  have bigNeBot : big ≠ bot := by
    intro q
    have r := congrFun q Tok.ground
    simp [big,bot] at r
  cases x <;> cases y <;> simp_all

theorem unique {i j : Nat} {x y : Bool}
    (e : iter tick i (if x then big else bot) =
      iter tick j (if y then big else bot)) : i = j ∧ x = y := by
  have allClosed (z : Bool) (n : Nat) :
      Closed (iter tick n (if z then big else bot)) :=
    orbitClosed tickClosed (seedClosed z) n
  have peel {m n : Nat} {u v : D} (hu : Closed u) (hv : Closed v)
      (h : iter tick (m+1) u = iter tick (n+1) v) :
      iter tick m u = iter tick n v := by
    change ap tick (iter tick m u) = ap tick (iter tick n v) at h
    exact tickInjective (orbitClosed tickClosed hu m)
      (orbitClosed tickClosed hv n) h
  have noCross (z w : Bool) (n : Nat) :
      iter tick (n+1) (if z then big else bot) ≠
        (if w then big else bot) := by
    intro h
    cases w with
    | false => exact tickNotBot (allClosed z n) h
    | true => exact tickNotBig (allClosed z n) h
  have go : ∀ i j : Nat, ∀ {x y : Bool},
      iter tick i (if x then big else bot) =
        iter tick j (if y then big else bot) → i = j ∧ x = y := by
    intro i
    induction i with
    | zero =>
      intro j
      cases j with
      | zero =>
        intro x y h
        exact ⟨rfl,baseDistinct x y h⟩
      | succ j =>
        intro x y h
        exact False.elim (noCross y x j h.symm)
    | succ i ih =>
      intro j
      cases j with
      | zero =>
        intro x y h
        exact False.elim (noCross x y i h)
      | succ j =>
        intro x y h
        have h' := peel (seedClosed x) (seedClosed y) h
        obtain ⟨hij,hxy⟩ := ih j h'
        exact ⟨congrArg Nat.succ hij,hxy⟩
  exact go i j e

end F17.BooleanPairing.Clock
