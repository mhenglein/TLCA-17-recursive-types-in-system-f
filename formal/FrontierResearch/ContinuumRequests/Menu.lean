import FrontierResearch.ContinuumRequests.Request

/-! Every subset has its own relation. Removing one target keeps
all source rows and the signature condition unchanged. -/
namespace F17.ContinuumRequests
open Pure.Model
open Tags (bot cb cp)
open Diagonal (code key hit)
open Classical

abbrev Palette := Index → Prop
def contains (s t : Palette) := ∀ r, s r → t r
def without (s : Palette) (r : Index) : Palette := fun i => s i ∧ i ≠ r
def out (r : Index) := ExactStep.record (code I) r.val bot bot
theorem outClosed (r : Index) : Closed (out r) :=
  Halving.packClosed (Halving.packClosed (cp _) r.property) (Halving.packClosed cb cb)
theorem outInj {i j} (e : out i = out j) : i = j :=
  Subtype.ext (ExactStep.fields e).2.1

def flag (a : Ty) (r : Index) : Row
  | .main => out r
  | .bit _ => bot
  | .flag i => if i = r then code a else bot

def src := Ty.var 0
def tgt := Ty.var 1
def alarm := Ty.var 2
def source := flag src
def target := flag tgt
def paint (k : Palette) (r : Index) := if k r then code src else code tgt
def signal (k l : Palette) : Row
  | .main => bot
  | .bit r => paint k r
  | .flag r => if l r then code alarm else bot

theorem goodFlag (a r) : good (flag a r) := by
  intro j; cases j with
  | main => exact outClosed r
  | bit => exact cb
  | flag => simp only [flag]; split <;> first | exact cb | exact cp _

theorem nonemptyPaint (k r) : paint k r ≠ bot := by
  have p (a : Ty) (e : code a = bot) : False :=
    show bot (key a) from e ▸ (show code a (key a) from Ent.refl)
  unfold paint; split <;> exact p _

theorem samePaint {k l} (h : ∀ r, paint k r = paint l r) : k = l := by
  have u (s r) : paint s r (key src) ↔ s r := by
    unfold paint; split <;> simp_all [src,tgt]
  funext r
  exact propext (by rw [← u k, h,u])

def menu (s j : Palette) : Can :=
  ⟨fun x => x = diag bot ∨ (∃ i, s i ∧ x = source i) ∨
    (∃ i, j i ∧ x = target i) ∨
    ∃ k l, (k ≠ s ∨ ¬ contains s l) ∧ x = signal k l, Or.inl rfl⟩
def full (s) := menu s s
def minus (s i) := menu s (without s i)

theorem accepted {s j r} : (menu s j).holds (target r) ↔ j r := by
  constructor
  · rintro (u|⟨i,_,u⟩|⟨i,h,u⟩|⟨_,_,_,u⟩)
    · exact False.elim (ExactStep.present _ _ _ _ (congrFun u .main))
    · have e : r = i := outInj (congrFun u .main)
      subst i
      have v : source r (.flag r) (key tgt) := u ▸
        (show target r (.flag r) (key tgt) by simp [target,flag])
      simp [source,flag,src,tgt] at v
    · exact (outInj (congrFun u .main) : r = i).symm ▸ h
    · exact False.elim (ExactStep.present _ _ _ _ (congrFun u .main))
  · exact fun h => Or.inr (Or.inr (Or.inl ⟨r,h,rfl⟩))

theorem sees {s j r x} (h : (menu s j).holds x) (a : x (.flag r) (key tgt)) : j r := by
  rcases h with rfl|⟨i,_,rfl⟩|⟨i,u,rfl⟩|⟨k,l,_,rfl⟩
  · exact False.elim a
  · simp only [source,flag] at a; split at a <;> simp_all [src,tgt,bot]
  · simp only [target,flag] at a; split at a <;> simp_all [bot]
  · simp only [signal] at a; split at a <;> simp_all [alarm,tgt,bot]

theorem silent {s l} (p : contains s l) : ¬ (full s).holds (signal s l) := by
  let i : Index := ⟨bot,cb⟩
  rintro (h|⟨_,_,h⟩|⟨_,_,h⟩|⟨k,w,q,h⟩)
  · exact nonemptyPaint _ _ (congrFun h (.bit i))
  · exact nonemptyPaint _ _ (congrFun h (.bit i))
  · exact nonemptyPaint _ _ (congrFun h (.bit i))
  · have u : s = k := samePaint fun r => congrFun h (.bit r)
    subst k
    refine q.elim (fun e => e rfl) (fun e => e ?_)
    intro r v
    have a : signal s w (.flag r) (key alarm) := h ▸
      (show signal s l (.flag r) (key alarm) by simp [signal,p r v])
    simp only [signal] at a
    split at a <;> simp_all [bot]

theorem identified {s t} (e : full s = full t) : s = t := by
  funext r
  exact propext ((accepted (s:=s) (j:=s) (r:=r)).symm.trans
    ((show (full s).holds (target r) ↔ (full t).holds (target r) by rw [e]).trans accepted))

theorem inside {s x r} (h : (full s).holds x) (v : x .main = out r) : s r := by
  rcases h with rfl|⟨i,u,rfl⟩|⟨i,u,rfl⟩|⟨_,_,_,rfl⟩
  · exact False.elim (ExactStep.present _ _ _ _ v.symm)
  · exact (outInj v : i = r) ▸ u
  · exact (outInj v : i = r) ▸ u
  · exact False.elim (ExactStep.present _ _ _ _ v.symm)

theorem included {s x r} (h : (minus s r).holds x) : (full s).holds x := by
  rcases h with a|b|⟨i,u,v⟩|d
  · exact Or.inl a
  · exact Or.inr (.inl b)
  · exact Or.inr (.inr (.inl ⟨i,u.1,v⟩))
  · exact Or.inr (.inr (.inr d))

theorem leftOver {s x r} (h : (full s).holds x) (v : x .main ≠ out r) :
    (minus s r).holds x := by
  rcases h with a|b|⟨i,u,w⟩|d
  · exact Or.inl a
  · exact Or.inr (.inl b)
  · exact Or.inr (.inr (.inl ⟨i,⟨u,by rintro rfl; exact v (congrFun w .main)⟩,w⟩))
  · exact Or.inr (.inr (.inr d))

end F17.ContinuumRequests
