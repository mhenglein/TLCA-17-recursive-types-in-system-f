import FrontierResearch.Cofinal.Bounds

namespace F17.Cofinal
open Pure.Model
open Tags (ap bot cb cp codes closedAp absD eval constFin finAp closedVal closedAbs
  Can Assignment extendAt allTags point)
open Tags.Boundary (finId)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Layered (add name seed large low ΓD Good)
open Height (field node see sub)
open ReplyRange (const cc kc finConst)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

/-! At depth n ask all demands in a finite list. The lists cover every
token. Only positive information is used to construct the signal. -/

def cons (x y : Tok) := Tok.arr (x :: dom y) (cod y)
def pool : Nat → List Tok
  | 0 => [.ground]
  | n+1 =>
    let u := pool n
    u ++ u.map (Tok.arr []) ++ u.flatMap (fun x => u.map (cons x))

theorem persists {a i j} (m : a ∈ pool i) (h : i ≤ j) : a ∈ pool j := by
  induction h with
  | refl => exact m
  | step _ ih => exact List.mem_append_left _ (List.mem_append_left _ ih)

theorem covered (a : Tok) : ∃ n, a ∈ pool n := by
  induction a using Tok.rec (motive_2 := fun xs => ∀ a i, a ∈ pool i → ∃ n, Tok.arr xs a ∈ pool n) with
  | ground => exact ⟨0,by simp [pool]⟩
  | arr xs a l h =>
    obtain ⟨i,m⟩ := h
    exact l _ _ m
  | nil a i m =>
    exact ⟨i+1,List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨a,m,rfl⟩))⟩
  | cons x xs ih h a i m =>
    obtain ⟨j,w⟩ := h a i m
    obtain ⟨k,v⟩ := ih
    refine ⟨max j k + 1,List.mem_append_right _ (List.mem_flatMap.mpr ?_)⟩
    exact ⟨x,persists v (Nat.le_max_right _ _),List.mem_map.mpr
      ⟨_,persists w (Nat.le_max_left _ _),rfl⟩⟩

def tower : Nat → D
  | 0 => bot
  | n+1 => Diagonal.grow (tower n)

theorem towerClosed (n) : Closed (tower n) := by
  induction n with
  | zero => exact cb
  | succ n ih => exact Halving.packClosed (cp _) (Height.constClosed ih)

theorem towerAcc (n) : Diagonal.answer.holds (tower n) := by
  induction n with
  | zero => exact Height.bottom
  | succ n ih => exact Diagonal.builds ih

theorem towerStep (n) : sub (tower n) (tower (n+1)) := by
  induction n with
  | zero => exact fun _ e => False.elim e
  | succ n h =>
    intro t p
    exact Or.imp_right (fun e => ⟨e.1,h _ e.2⟩) p

theorem towerLe {i j} (h : i ≤ j) : sub (tower i) (tower j) := by
  induction h with
  | refl => exact .refl _
  | step _ ih => exact ih.trans (towerStep _)

/-- The demand at a asks whether the two maps return at least a. -/
def test (f g : D) : D := fun a => ap (ap f (ap g (const (point a)))) bot a
def signal (f g : D) : D := fun a => ∃ n, Fits (test f g) (pool n) ∧ tower n a

theorem signalClosed (f g) : Closed (signal f g) := by
  rintro a b e ⟨n,v,w⟩
  exact ⟨n,v,towerClosed n e w⟩

theorem signalFin {f g} (h : Tags.Fin f) (k : Tags.Fin g) :
    Tags.Fin (fun z => signal (f z) (g z)) := by
  rintro x a ⟨n,p,w⟩
  have v : Tags.Fin (fun z => test (f z) (g z)) :=
    fun y u => finAp (finAp h (finAp k (constFin (const (point u))))) (constFin bot) y u
  obtain ⟨us,b,c⟩ := many (v x) _ p
  exact ⟨us,b,fun y e => ⟨n,c _ e,w⟩⟩

theorem stops {f g} (miss : ¬ ∀ a, test f g a) : Diagonal.answer.holds (signal f g) := by
  obtain ⟨a,p⟩ := Classical.not_forall.mp miss
  obtain ⟨n,m⟩ := covered a
  apply Height.smaller _ (towerAcc n)
  rintro b ⟨i,k,w⟩
  by_cases e : i ≤ n
  · exact towerLe e b w
  exact False.elim (p (k _ (persists m (by omega))))

open Joins (identity ci)
theorem runs : ¬ Diagonal.answer.holds (signal identity identity) := by
  have all : ∀ a, test identity identity a := by
    intro a
    rw [test,identity,eval finId (cc (cp _)),eval finId (cc (cp _)),kc cb]
    exact Ent.refl
  intro h
  apply Height.noSelf h
  have any (n) : sub (tower n) (signal identity identity) :=
    fun _ p => ⟨n,fun _ _ => all _,p⟩
  refine ⟨(any 1).look _ _ _ (Height.mark _),0,trivial,bot,cb,?_⟩
  rintro a ⟨n,_,p⟩
  have sub' := ((any (n+1)).look 2 bot).seeAt codes 0 bot
  have e : see codes (field (tower (n+1))) 0 bot = tower n := Diagonal.child _ _ cb
  exact sub' _ (e.symm ▸ p : see codes (field (tower (n+1))) 0 bot a)

end F17.Cofinal
