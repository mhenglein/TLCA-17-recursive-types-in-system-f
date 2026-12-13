import FrontierResearch.Growth.Reply

/-! Each token only asks for one successful input. The countable
union can therefore distinguish a fixed bound from arbitrary
finite answers without a test for infinitude. -/
namespace F17.Growth
open Pure.Model
open Diagonal (code key hit)
open Tags (ap absD cp cb bot token finAp constFin closedAp closedAbs eval)
open Tags.Boundary (finId)

def gather (i : Ty) (t x : D) : D := fun u => t (key i) ∧ ∃ n, ask x n u

def probe (i : Ty) : Row := diag (absD (fun t => absD (gather i t)))

theorem gatherFin (i) {t x} (h : Tags.Fin t) (p : Tags.Fin x) :
    Tags.Fin (fun y => gather i (t y) (x y)) := by
  rintro y u ⟨v,n,k⟩
  have g : Tags.Fin (fun r => ask (x r) n) :=
    finAp (finAp (finAp (finAp p (constFin _)) (constFin _)) (constFin _)) (constFin _)
  obtain ⟨l,e,s⟩ := both (h y _) (g y u) ⟨v,k⟩
  exact ⟨l,e,fun z a => ⟨(s z a).1,n,(s z a).2⟩⟩

theorem first (i) : Tags.Fin (fun t => absD (gather i t)) :=
  fun t u => gatherFin i finId (constFin (hull (dom u))) t (cod u)

theorem second (i t) : Tags.Fin (gather i t) :=
  gatherFin i (constFin t) finId

theorem probeClosed (i) : good (probe i) := by
  intro j
  apply closedAbs (first i)
  intro t _
  apply closedAbs (second i t)
  rintro x h _ _ e ⟨v,n,w⟩
  exact ⟨v,n,closedAp (closedAp (closedAp (closedAp h _) _) _) _ e w⟩

theorem inspect (i t j) {x} (c : Closed x) :
    ap (ap (probe i j) (code t)) x = gather i (code t) x := by
  change ap (ap (absD (fun y => absD (gather i y))) (code t)) x = _
  rw [eval (first _) (show Closed (code t) from cp _),eval (second _ _) c]

theorem probePasses {W : Policy} {i l σ n} (a : ∀ t, W t top) (r : ∀ q, W i q → reduced q) :
    holds W (N l) σ n (probe i) := by
  intro m _ t o q v k _ x c h
  have e : act (act (probe i) (diag (code t))) x = fun j => gather i (code t) (x j) :=
    funext fun j => inspect i t j (c j)
  rw [e]
  by_cases b : t = i
  · subst t
    rcases r _ v with rfl|⟨u,rfl⟩
    · trivial
    have z (d) : (band u).holds k (fun j => ask (x j) d) :=
      h k (Nat.le_refl _) _ (allowedLetter d) top (a _)
        k (Nat.le_refl _) _ goodBot (basic _ _ _ _)
        k (Nat.le_refl _) _ goodBot (basic _ _ _ _)
        k (Nat.le_refl _) _ goodBot trivial
    constructor
    · rintro d ⟨y,g,w⟩
      exact ⟨y,g,(z g).1 _ w⟩
    rintro d k' f ⟨_,g,w⟩
    exact (z g).2 d k' f w
  have eq : (fun j => gather i (code t) (x j)) = diag bot := by
    funext j u
    exact propext ⟨fun z => False.elim (b ((hit _ _).mp z.1)),fun y => False.elim y⟩
  rw [eq]
  exact q.base _

def seen (i x d) := ap (ap x (code i)) (handler none) (token d)

theorem succeeds (i d) : seen i (probe i none) d := by
  rw [seen,inspect i i none (handlerClosed none)]
  exact ⟨Ent.refl,d,answers d⟩

theorem finiteSeen {W : Policy} {i l σ n x} (o : Ty.ok 0 i) (a : W i full)
    (u : holds W (N l) σ n x) : ∃ b, ∀ d, b ≤ d → ¬ seen i (x none) d :=
  missing (u n (Nat.le_refl _) i o full a n (Nat.le_refl _) handler
    handlerClosed (handlerPasses _ _ _ _))

end F17.Growth
