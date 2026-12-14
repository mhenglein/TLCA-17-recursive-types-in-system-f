import FrontierResearch.HiddenChoices.Alternatives
import FrontierResearch.Halving.Step

/-! The local observation asks for all eight pin tags and copies
only the first payload. The center never enters this graph. -/
namespace F17.HiddenChoices
open Pure.Model ContinuumRequests
open Diagonal (code key hit)
open Tags (ap absD cp cb bot finAp constFin closedAp)
open Halving (readPack)

def pick (x : D) (i : Colour) := ap x (code (tag i))
def success (x : D) := ∀ i, mark (tag i) (pick x i)
def observe (x : D) : D := fun u =>
  success x ∧ result (Square.obs (pick x first) 2 bot) u

theorem allFinite {x : D} {v : Colour → D → Prop} (h : ∀ i, FiniteAt x (v i)) :
    FiniteAt x (fun y => ∀ i, v i y) := by
  have g (l : List Colour) : FiniteAt x (fun y => ∀ i ∈ l, v i y) := by
    induction l with
    | nil => exact fun _ => ⟨[],by simp [Fits],by simp⟩
    | cons i l ih =>
      simpa only [List.forall_mem_cons] using both (h i) ih
  simpa using g (List.finRange 8)

theorem see {x} (h : Tags.Fin x) (i) : Tags.Fin (fun y => Square.obs (x y) i bot) :=
  finAp (finAp h (constFin _)) (constFin _)
theorem observeFin {x} (h : Tags.Fin x) : Tags.Fin (fun y => observe (x y)) := by
  have g (i) : Tags.Fin (fun y => pick (x y) i) := finAp h (constFin _)
  exact fun y u => both (allFinite (v:=fun i z => mark (tag i) (pick (x z) i))
    (fun i => see (g i) 1 y _)) (Halving.packFin (constFin (code I)) (see (g first) 2) y u)

theorem observeClosed {x} (c : Closed x) : Closed (observe x) := fun _ _ e h =>
  ⟨h.1,boxClosed _ (Halving.seeClosed 2 (closedAp c _)) e h.2⟩

theorem observeEq {x y} (h : ∀ i, pick x i = pick y i) : observe x = observe y := by
  funext u
  simp only [observe,success,h]

theorem hitAll {x} {r : Index} (h : ∀ i, pick x i = pin i r.val) :
    observe x = result r.val := by
  funext u
  simp [observe,success,h,pin,box,readPack _ _ _ cb,mark]

variable {s : Palette} {x z : D}

def lineup (s : Palette) (x z : D) := ∀ i, pick x i = bot ∨
  ∃ j, ∃ r : Index, pick x i = pin j r.val ∧ allows s z j r

theorem extract (h : lineup s x z) (v : success x) (i) :
    ∃ r : Index, pick x i = pin i r.val ∧ allows s z i r := by
  rcases h i with b|⟨j,r,b,p⟩
  · exact False.elim (noMark _ (b ▸ v i))
  have a : j = i := Fin.ext (Ty.var.inj ((marked _ _ _).mp (b ▸ v i)))
  subst j
  exact ⟨r,b,p⟩

theorem copies (h : lineup s x z) :
    observe x = bot ∨ ∃ r : Index, s r ∧ observe x = result r.val := by
  by_cases v : success x
  · obtain ⟨r,e,w⟩ := extract h v first
    right
    refine ⟨r,?_,?_⟩
    · rcases w with b|⟨i,rfl,_⟩
      · exact b.2
      obtain ⟨t,_,m⟩ := extract h v i
      rcases m with b|⟨j,a,p⟩
      · exact False.elim (skipNe i b.1)
      exact False.elim (p (skipEq a).symm)
    · funext u; simp [observe,v,e,pin,box,readPack _ _ _ cb]
  left
  funext u; simp [observe,v,bot]

end F17.HiddenChoices
