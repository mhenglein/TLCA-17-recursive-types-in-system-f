import FrontierResearch.OffSpine.Exclusion

/-! A branching positive spine defeats the one-letter upper bound.
The last theorem checks the source typing for the mixed attack. -/
namespace F17.OffSpine.Branching
open Pure.Model Arrays Transfer
open Diagonal (key code vv)
open Tags (ap absD bot cb cp closedAbs eval constFin)
open Tags.Boundary (finId)
open Growth (union unionFin)
open Ty (arr var)

def binary (b : Ty) := arr b (arr b b)
def merge := absD (fun x => absD (union x))
theorem first : Tags.Fin (fun x => absD (union x)) :=
  fun x u => unionFin finId (constFin (hull (dom u))) x (cod u)
theorem second (x) : Tags.Fin (union x) := unionFin (constFin x) finId
theorem closedMerge : Closed merge :=
  closedAbs first (fun x a => closedAbs (second x) (fun _ b _ _ h v => v.imp (a h) (b h)))
theorem both {x y} (a : Closed x) (b : Closed y) :
    ap (ap merge x) y = union x y := by rw [merge,eval first a,eval (second _) b]

theorem ordinary (W σ n) :
    holds W (binary (var 0)) (extendAt 0 full σ) n (diag merge) := by
  intro m _ x a b l h y c d
  have r : act (act (diag merge) x) y = add x y := funext fun j => both (a j) (c j)
  rw [r]
  exact fullStable.sum (full.later h b) d

def pick (k : Nat) : F := fun j _ l => Rows.paint (.arr (l k) vv) j.2
theorem paintClosed (a j) : Closed (Rows.paint (.arr a vv) j) := by
  rw [← letterAt j a cb]
  exact Tags.closedAp (Tags.closedAp (goodLetters _) _) _
theorem pickSound (q k) : sound (some q) (pick k) :=
  ⟨fun _ _ _ => paintClosed _ _, k+1,by simp,fun _ _ _ _ _ _ h => by
    unfold pick; rw [h k (Nat.lt_succ_self _)]⟩

theorem pickLive (n k) : live full n (pick k) := by
  intro m _ e l _ _
  let s := fun a => Ty.arr (l a k) vv
  let b : Stage := ⟨fun a => [s a],1,fun _ => by simp⟩
  change full.holds m (fun j => Rows.paint (s j.1) j.2)
  refine ⟨always (fun a => ⟨Rows.low (x := Rows.paint (s a)) (.inr ⟨_,rfl⟩),?_⟩),b,always ?_⟩
  · intro i v
    have p := (Diagonal.hit (s a) i).mp v
    subst i
    change Rows.paint (s a) (some (s a)) _
    simp only [Rows.paint,if_true]; exact Ent.refl
  · intro a i v t
    have h : i ≠ s a := by simpa [b] using v
    change ¬Rows.paint (s a) (some i) t
    simp only [Rows.paint,if_neg h]; exact fun h => h

theorem pickPass (n k) : safe full n (pick k) :=
  ⟨pickLive _ _,pick k,fun _ _ _ _ => paintClosed _ _,fun _ _ {_} _ => constFin _,
    ⟨k,fun _ _ _ _ h => by unfold pick; rw [h]⟩,fun _ _ _ _ => Rows.same _,pickLive _ _⟩

theorem fails (n) : ¬safe full n (app (app (lift (diag merge)) (pick 0)) (pick 1)) := by
  rintro ⟨_,x,g⟩
  let e : Inputs := fun _ => Stream.Raw.empty
  let l : Table := fun _ _ => N
  have u : envOK full n e := by
    refine ⟨fun _ => Stream.Raw.valid,?_⟩
    intro k t _ z _
    change full.holds n (act (act (diag bot) (markTag t)) z)
    rw [actBot,actBot]; exact full.base _
  have a := g.ok n (stay n) e l u (fun _ _ => legalN _)
  obtain ⟨s,z⟩ := a.2
  obtain ⟨b,h⟩ := s.cost
  obtain ⟨r,c⟩ := a.1.and z
  let m := r+b
  have v := c m (by unfold m; omega)
  obtain ⟨k,dep⟩ := g.one
  have all (t) : run x e l (m,none) (key (.arr t vv)) := by
    let d := if k = 0 then 1 else 0
    let l' := put (l m) d t
    have ne : k ≠ d := by unfold d; split <;> omega
    change x (m,none) (e (m,none)) (l m) _
    rw [dep _ _ _ l' (by simp [l',put,ne])]
    apply g.le _ _ _ Stream.Raw.valid
    change ap (ap merge (Rows.paint (.arr (l' 0) vv) none))
        (Rows.paint (.arr (l' 1) vv) none) _
    rw [both (paintClosed _ _) (paintClosed _ _)]
    by_cases hk : k = 0
    · right; simp only [l',d,hk,if_true,put,Rows.paint]; exact Ent.refl
    · left; simp only [l',d,if_neg hk,put,if_true,Rows.paint]; exact Ent.refl
  have sub : (keys m).map (fun t => Ty.arr t vv) ⊆ s.sets m := by
    intro i f
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp f
    exact Classical.byContradiction fun w => v.2 _ w .ground (v.1.2 _ (all t))
  have nd : ((keys m).map (fun t => Ty.arr t vv)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp (fun {x y} ne z => ne (Ty.arr.inj z).1) (Pairs.distinct m)
  have len := Nat.le_trans (nd.length_le_of_subset sub) (h m)
  simp [keys,Probes.size] at len
  unfold m at len
  omega

theorem noLift (y i σ n) :
    ¬rel (policy y i) (binary (var 0)) (ext 0 (B full) σ) (some full) n (lift (diag merge)) :=
  fun h => fails n (h _ (here _) _ (stay _) _ (pickSound _ _) (pickPass _ _)
    _ (here _) _ (stay _) _ (pickSound _ _) (pickPass _ _))

/- The mixed input list [H₀, B→B→B]. -/
def J2 (x : Ty) := Ty.all (arr (H (var 0)) (arr (binary (var 0))
    (arr (x.liftAt 0) (var 0))))
def V2 (d : Ty) := Ty.all (arr (J2 (var 0)) (arr (arr (var 0) (d.liftAt 0))
    (arr (var 0) (d.liftAt 0))))
def N2 := Ty.all (arr (V2 (var 0)) (var 0))

-- In the body of λs, the context is s, a, u, z, x, b, h.
def useC := Tm.app (.app (.app (.inst (.var 3) (var 1))
    (.lam (arr (S (var 1)) (var 1)) (.app (.var 0) (.var 1)))) (.var 5)) (.var 1)
def read2 := Tm.gen (.lam (J2 (var 0)) (.lam (arr (var 0) (var 1)) (.lam (var 0)
    (.app (.var 5) (.lam (S (var 1)) (.app (.app (.var 5)
      (.app (.inst (.var 0) (var 0)) (.var 1))) useC))))))
def ask2 := Tm.gen (.lam (H (var 0)) (.lam (binary (var 0)) (.lam N2
    (.app (.inst (.var 0) (var 0)) read2))))
def build2 := Tm.lam N2 (.gen (.lam (V2 (var 0))
  (.app (.app (.app (.inst (.var 0) N2) ask2)
    (.lam N2 (.app (.inst (.var 0) (var 0)) (.var 1)))) (.var 1))))

theorem well (n) : Ty.ok n N2 := by simp [N2,V2,J2,binary,H,S,Ty.ok,Ty.liftAt]

theorem readTyped {n Γ} :
    Has (n+1) (N2 :: binary (var 0) :: H (var 0) :: Γ) read2 (V2 (var 0)) := by
  refine Has.gen (Has.lam ?_ (Has.lam ?_ (Has.lam ?_ ?_)))
  · simp [J2,binary,H,S,Ty.ok,Ty.liftAt]
  · simp [Ty.ok]
  · simp [Ty.ok]
  refine Has.app (a := arr (S (var 1)) (var 1)) (Has.var rfl) (Has.lam ?_ ?_)
  · simp [S,Ty.ok,Ty.liftAt]
  refine Has.app (a := var 1) (Has.app (a := var 1) (Has.var rfl) ?_) ?_
  · exact Has.app (Has.inst (b := arr (var 0) (var 2)) (Has.var rfl)
      (by simp [Ty.ok])) (Has.var rfl)
  refine Has.app (a := var 0) (Has.app (a := binary (var 1))
    (Has.app (a := H (var 1)) ?_ ?_) (Has.var rfl)) (Has.var rfl)
  · exact Has.inst (b := arr (H (var 0)) (arr (binary (var 0)) (arr (var 1) (var 0))))
      (Has.var rfl) (by simp [Ty.ok])
  exact Has.lam (by simp [S,Ty.ok,Ty.liftAt]) (Has.app (a := S (var 1))
    (Has.var rfl) (Has.var rfl))

theorem askTyped {n Γ} : Has n Γ ask2 (J2 N2) := by
  refine Has.gen (Has.lam ?_ (Has.lam ?_ (Has.lam (well _) ?_)))
  · simp [H,S,Ty.ok,Ty.liftAt]
  · simp [binary,Ty.ok]
  exact Has.app (Has.inst (b := arr (V2 (var 0)) (var 0)) (Has.var rfl)
    (by simp [Ty.ok])) readTyped

theorem mixedTyped : Has 0 [] build2 (arr N2 N2) := by
  refine Has.lam (well _) (Has.gen (Has.lam ?_ ?_))
  · simp [V2,J2,binary,H,S,Ty.ok,Ty.liftAt]
  have hv : Has 1 [V2 (var 0), N2] (.var 0) (V2 (var 0)) := Has.var rfl
  have inst : Has 1 [V2 (var 0), N2] (.inst (.var 0) N2)
      (arr (J2 N2) (arr (arr N2 (var 0)) (arr N2 (var 0)))) := Has.inst hv (well _)
  refine Has.app (Has.app (Has.app inst askTyped) (Has.lam (well _) ?_)) (Has.var rfl)
  exact Has.app (Has.inst (b := arr (V2 (var 0)) (var 0)) (Has.var rfl)
    (by simp [Ty.ok])) (Has.var rfl)

end F17.OffSpine.Branching
