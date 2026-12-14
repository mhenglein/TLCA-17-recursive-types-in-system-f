import FrontierResearch.RigidAnswer.Logic

/-! An infinite expansion in the graph model. This concerns equality
of graphs on all tokens. It is not a conversion rule for System F. -/
namespace F17.RigidAnswer.Church
open Pure.Model Diagonal
open Tags (Can ap bot cb absD closedAbs closedAp eval constFin finAp)
open Tags.Boundary (finId)
open Joins (identity ci)

def passBack (r g k x : D) := ap k (ap (ap r x) g)
def layer (r t g k : D) := ap t (absD (passBack r g k))
def aux (r t g : D) := ap g (absD (layer r t g))
def unfoldL (r : D) := absD fun t => absD (aux r t)

theorem backFin {r g k x : D → D} (a : Tags.Fin r) (b : Tags.Fin g)
    (c : Tags.Fin k) (d : Tags.Fin x) :
    Tags.Fin (fun y => passBack (r y) (g y) (k y) (x y)) :=
  finAp c (finAp (finAp a d) b)
theorem layerFin {r t g k : D → D} (a : Tags.Fin r) (b : Tags.Fin t)
    (c : Tags.Fin g) (d : Tags.Fin k) :
    Tags.Fin (fun y => layer (r y) (t y) (g y) (k y)) :=
  finAp b fun y u => backFin a c d (constFin (hull (dom u))) y (cod u)
theorem auxFin {r t g : D → D} (a : Tags.Fin r) (b : Tags.Fin t) (c : Tags.Fin g) :
    Tags.Fin (fun y => aux (r y) (t y) (g y)) :=
  finAp c fun y u => layerFin a b c (constFin (hull (dom u))) y (cod u)
theorem outer (r) : Tags.Fin (fun t => absD (aux r t)) :=
  fun y u => auxFin (constFin _) finId (constFin (hull (dom u))) y (cod u)
theorem unfoldClosed (r) : Closed (unfoldL r) :=
  closedAbs (outer r) fun _ _ => closedAbs (auxFin (constFin _) (constFin _) finId)
    fun _ cg => closedAp cg _

def L := MenuDiagonal.loop unfoldL
def run (t g : D) := ap (ap L t) g
def expand (t : D) := run t identity

theorem fix : Closed L ∧ L = unfoldL L :=
  MenuDiagonal.raw (fun y u => auxFin (finAp finId finId)
    (constFin (hull (dom u))) (constFin (hull (dom (cod u)))) y (cod (cod u))) unfoldClosed
theorem runClosed (t g) : Closed (run t g) := closedAp (closedAp fix.1 _) _
theorem runEq {t g} (ct : Closed t) (cg : Closed g) :
    run t g = ap g (absD (layer L t g)) := by
  unfold run
  apply Eq.trans (congrArg (fun r => ap (ap r t) g) fix.2)
  dsimp only [unfoldL]
  rw [eval (outer L) ct,eval (auxFin (constFin _) (constFin _) finId) cg]
  rfl
theorem clayer {t} (ct : Closed t) (g) : Closed (absD (layer L t g)) :=
  closedAbs (layerFin (constFin _) (constFin _) (constFin _) finId) fun _ _ => closedAp ct _
theorem cback (g) {k} (ck : Closed k) : Closed (absD (passBack L g k)) :=
  closedAbs (backFin (constFin _) (constFin _) (constFin _) finId) fun _ _ => closedAp ck _

theorem expandEq {t k} (ct : Closed t) (ck : Closed k) :
    ap (expand t) k = ap t (absD (passBack L identity k)) := by
  rw [expand,runEq ct ci,show ap identity (absD (layer L t identity)) = absD (layer L t identity)
    from eval finId (clayer ct _),
    eval (layerFin (constFin _) (constFin _) (constFin _) finId) ck]
  rfl

/-- At a finitely generated graph it suffices to match the original
domain requests, rather than all the tokens entailed by the generators. -/
theorem applied (us : List Tok) (x : D) (cx : Closed x) (a : Tok) :
    ap (hull us) x a ↔ ∃ u ∈ us, Ent (cod u) a ∧ Fits x (dom u) := by
  constructor
  · rintro ⟨vs,⟨u,m,e⟩,p⟩
    exact ⟨u,m,(view e).2,fun v mv => extend cx p ((view e).1 v mv)⟩
  · rintro ⟨u,m,e,p⟩
    exact ⟨dom u,⟨u,m,.arrow (fun v mv => ⟨v,mv,.refl⟩) e⟩,p⟩

theorem smaller {u v} (e : u ∈ dom v) : sizeOf u < sizeOf v := by
  cases v with
  | ground => cases e
  | arr us w =>
    have h := List.sizeOf_lt_of_mem (show u ∈ us from e)
    simp only [Tok.arr.sizeOf_spec]
    omega

theorem expansion (a : Tok) (t : D) (ct : Closed t) : expand t a ↔ t a := by
  let k := hull (dom a)
  have ck : Closed k := closedHull _
  have agree : absD (passBack L identity k) = k := by
    apply Eq.trans _ (Tags.eta ck)
    apply Tags.absEq
    intro x cx
    change ap k (expand x) = ap k x
    funext b
    apply propext
    dsimp only [k,expand]
    rw [applied _ _ (runClosed _ _) _,applied _ _ cx _]
    refine exists_congr fun u => and_congr_right fun hu => and_congr_right fun _ => ?_
    exact forall_congr' fun v => forall_congr' fun hv => expansion v x cx
  have eq := expandEq ct ck
  rw [agree] at eq
  have left : expand t a = ap (expand t) k (cod a) :=
    congrFun (Tags.eta (runClosed _ _)).symm a
  have right : t a = ap t k (cod a) := congrFun (Tags.eta ct).symm a
  rw [left,right,eq]
termination_by sizeOf a
decreasing_by exact Nat.lt_trans (smaller hv) (smaller hu)

theorem identical {t} (ct : Closed t) : expand t = t :=
  funext fun a => propext (expansion a t ct)

end F17.RigidAnswer.Church
