import FrontierResearch.PredicateChoices.Choices

namespace F17.PredicateChoices
open Pure.Model Diagonal
open Tags (Can Assignment extendAt initial ap absD cp cb bot closedAbs closedAp eval constFin finAp)
open Tags.Boundary (finId)
open Joins (identity ci)
open MenuDiagonal (atTag tagged tagGood)
open PositiveRequests (atCode)

def ask (d r : Nat) (z s : D) :=
  ap (ap (ap (ap s (code (tag d r))) bot) identity) (payloadAt r z)

def query d r z := atTag (tag d (r+1)) (absD (ask d r z))

theorem askFin (d r z) : Tags.Fin (ask d r z) :=
  finAp (finAp (finAp (finAp finId (constFin _)) (constFin _)) (constFin _)) (constFin _)

theorem queryGood (d r z) : Closed (query d r z) :=
  tagGood _ (closedAbs (askFin _ _ _) fun _ a =>
    closedAp (closedAp (closedAp (closedAp a _) _) _) _)

theorem queryFin (d r) {z} (u : Tags.Fin z) : Tags.Fin (fun x => query d r (z x)) :=
  tagged _ fun x t =>
    finAp (constFin (ap (ap (ap (hull (dom t)) (code (tag d r))) bot) identity))
      (payloadFin r u) x (cod t)

def ignore (r z) := absD fun t => absD fun _ => absD fun f => absD (record r z t f)

theorem outerIgnore (r z) :
    Tags.Fin (fun t => absD fun _ => absD fun f => absD (record r z t f)) :=
  fun x u => outer r z x (cod u)

theorem ignoreGood (r) {z} (a : Closed z) : Closed (ignore r z) :=
  closedAbs (outerIgnore _ _) fun _ b => closedAbs (constFin _) fun _ _ =>
    closedAbs (middle _ _ _) fun _ c =>
      closedAbs (last _ _ _ _) fun _ e => good _ a b (Halving.packClosed c e)

theorem ignoreAt (r z) {t j f p} (a : Closed t) (b : Closed j) (c : Closed f) (e : Closed p) :
    ap (ap (ap (ap (ignore r z) t) j) f) p = record r z t f p := by
  rw [ignore,eval (outerIgnore _ _) a,eval (constFin _) b,eval (middle _ _ _) c,
    eval (last _ _ _ _) e]

variable {W : Policy} {K : Matrix} {d : Nat} (w : exactLabels W d K) (u : ∀ q, W vv q)
include w u

theorem universal (r n) (z : Value) (σ : Assignment) :
    holds W (F r n) σ (query d r z.1) ↔ demand K r z := by
  constructor
  · intro k A
    let v := U d (r+1) A
    let τ := extendAt 0 v σ
    apply (choices w u r A z τ).mp
    apply Classical.byContradiction
    intro g
    have p : holds W (step r n) τ (ignore r z.1) := by
      intro t _ q a j b _ f c y x e l
      rw [ignoreAt r _ (show Closed (code t) from cp _) b c e]
      apply (shape (z := z)).mpr
      rintro ⟨rfl,rfl,rfl⟩
      apply g
      refine ⟨q,a,?_,l⟩
      intro x b e
      have m := y x b e
      rw [Joins.identity,eval finId b] at m
      exact m
    have b := k _ (legal d (r+1)) v ((w _ _).mpr ⟨A,rfl⟩) _ (ignoreGood _ z.2) p
    rw [query,atTag,atCode,if_pos rfl,eval (askFin _ _ _) (ignoreGood _ z.2),ask,
      ignoreAt r _ (show Closed (code (tag d r)) from cp _) cb ci (payloadGood _ z.2)] at b
    exact misses d (r+1) A r z b
  intro g t _ v a s c l
  rw [query,atTag,atCode]
  split
  next h =>
    subst t
    obtain ⟨A,rfl⟩ := (w _ _).mp a
    obtain ⟨q,b,x,y⟩ := (choices w u r A z (extendAt 0 (U d (r+1) A) σ)).mpr (g A)
    rw [eval (askFin _ _ _) c]
    apply l _ (legal d r) q b bot cb (basic _ _ _) identity ci _ _ (payloadGood _ z.2) y
    intro j v f
    rw [Joins.identity,eval finId v]
    exact x _ v f
  rw [Tags.apBot]
  exact v.base

end F17.PredicateChoices
