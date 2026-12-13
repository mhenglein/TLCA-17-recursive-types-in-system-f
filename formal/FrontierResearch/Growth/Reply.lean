import FrontierResearch.Growth.Transfer

/-! The handler ignores all term inputs. At its first type argument
it sends the corresponding number to the answer relation. -/
namespace F17.Growth
open Pure.Model
open Diagonal (key code hit)
open Tags (point token ap absD cp cb eval bot constFin closedAbs)
open Tags.Boundary (finId)

def letter (i : Nat) := Probes.spare 1 i

theorem allowedLetter (i) : (letter i).ok 0 := (Probes.shape _).1
theorem injective {i j} (u : letter i = letter j) : i = j := by
  have k := congrArg Probes.width u
  simp only [letter,Probes.spare,Probes.width,(Probes.shape _).2.2.2] at k
  omega

def singleton (i : Nat) : Row
  | none => point (token i)
  | some j => fun _ => i = j

theorem singleClosed (i) : good (singleton i) := by
  intro j; cases j with
  | none => exact cp _
  | some => exact fun _ _ _ h => h

def reply (j : Slot) (x : D) : D := fun u =>
  ∃ i, x (key (letter i)) ∧ singleton i j u

theorem replyFin (j) : Tags.Fin (reply j) := by
  rintro x u ⟨i,v,h⟩
  obtain ⟨l,e,g⟩ := finId x _ v
  exact ⟨l,e,fun _ b => ⟨i,g _ b,h⟩⟩

theorem replyGood (x) : good (fun j => reply j x) := by
  rintro j _ _ e ⟨i,v,h⟩
  exact ⟨i,v,singleClosed i j e h⟩

theorem replyPasses (t n) : full.holds n (fun j => reply j (code t)) := by
  constructor
  · rintro i ⟨u,v,h⟩
    exact ⟨u,v,Tags.unique h⟩
  by_cases a : ∃ u, t = letter u
  · obtain ⟨u,rfl⟩ := a
    refine ⟨u+1,?_⟩
    rintro i e _ ⟨j,b,h⟩
    have eq := injective ((hit _ _).mp b)
    change j = i at h
    omega
  refine ⟨0,?_⟩
  rintro _ _ _ ⟨j,b,_⟩
  exact a ⟨j,(hit _ _).mp b⟩

def tail (y : D) := absD (fun _ => absD (fun _ => absD (fun _ => y)))
def handler : Row := fun j => absD (fun x => tail (reply j x))

theorem tailFin (j) : Tags.Fin (fun x => tail (reply j x)) :=
  fun x u => replyFin j x (cod (cod (cod u)))

theorem handlerClosed : good handler :=
  fun j => closedAbs (tailFin j) (fun x _ => closedAbs (constFin _) (fun _ _ =>
    closedAbs (constFin _) (fun _ _ => closedAbs (constFin _) (fun _ _ => replyGood x j))))

theorem invoke (t j) {x y z} (u : Closed x) (v : Closed y) (w : Closed z) :
    ap (ap (ap (ap (handler j) (code t)) x) y) z = reply j (code t) := by
  rw [handler,eval (tailFin j) (show Closed (code t) from cp _),tail,
    eval (constFin _) u,eval (constFin _) v,eval (constFin _) w]

theorem handlerPasses (W l σ n) :
    holds W (.all (body l)) (extendAt 0 full σ) n handler := by
  intro m _ t _ _ _ r _ x c _ s _ y d _ k _ z h _
  have v : act (act (act (act handler (diag (code t))) x) y) z =
      fun j => reply j (code t) := funext fun j => invoke t j (c j) (d j) (h j)
  rw [v]; exact replyPasses t k

def ask (x : D) (i : Nat) := ap (ap (ap (ap x (code (letter i))) bot) bot) bot

theorem answers (i) : ask (handler none) i (token i) := by
  rw [ask,invoke _ _ cb cb cb]
  exact ⟨i,Ent.refl,Ent.refl⟩

end F17.Growth
