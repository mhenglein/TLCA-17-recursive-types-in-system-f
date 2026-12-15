import Printed

/-! Consequences of the word-transfer lemma for literal subexpressions. -/
namespace TLCA17.Subformula
open F17 F17.Tm Cut17 Cut17.Numbered.Shadow

/-- A new position at the beginning of an existing spine. -/
inductive Prefix where
  | binder
  | input (a : Ty)

def Prefix.apply : Prefix → Ty → Ty
  | .binder, t => .all t
  | .input a, t => .arr a t

def Prefix.shift (p : Prefix) (x : Site) : Site := ⟨p.apply x.ty, x.pos + 1⟩

variable (p : Prefix)

theorem domain {t k u} (h : Domain t k u) : Domain (p.apply t) (k+1) u := by
  cases p with
  | binder => exact .all h
  | input => exact .arr h

theorem wire {t} {k r i : Nat} (h : (wires t k)[r]? = some i) :
    (wires (p.apply t) (k+1))[r]? = some (i+1) := by
  obtain ⟨hr,_⟩ := List.getElem?_eq_some_iff.mp h
  cases p with
  | input => simp [Prefix.apply, wires, h]
  | binder =>
    simp only [Prefix.apply, wires]
    rw [List.getElem?_append_left (by simpa using hr)]
    simp [h]

theorem slot {t k u i} (h : LocalAt t k u i) :
    LocalAt (p.apply t) (k+1) u (i+1) := by
  obtain ⟨r,w,f⟩ := h
  exact ⟨r,wire p w,f⟩

theorem scope {x d r} (h : InScope x d r) : InScope (p.shift x) d r := by
  induction h with
  | fresh dom w => exact .fresh (domain p dom) (wire p w)
  | pass _ dom ih => exact .pass ih dom

theorem same {x y} (h : Horizontal x y) : Horizontal (p.shift x) (p.shift y) := by
  cases h with
  | share dom l r => exact .share (domain p dom) (slot p l) (slot p r)

/-- On moving down, only the source of the first edge shifts. The rest
    of the path lives entirely in a child that has not changed. -/
theorem growPath {x n} (h : Tall x n) : Tall (p.shift x) n := by
  induction h with
  | one b =>
    cases p with
    | binder => exact .one (.all b)
    | input => exact .one (.arr b)
  | same l _ ih => exact .same (same p l) ih
  | down e rest _ =>
    cases e with
    | share h dom f g => exact .down (.share (scope p h) dom f g) rest

theorem keepChild {x u} (h : Owns x u) : Owns (p.shift x) u := by
  induction h with
  | child d h => exact .child (domain p d) (slot p h)
  | same l _ ih => exact .same (same p l) ih

theorem addPrefix {t w} (h : Written t w) : Written (p.apply t) w := by
  induction h with
  | empty => exact .empty
  | inside sub word ih =>
    cases sub with
    | self => exact ih
    | step dom rest => exact .inside (.step (domain p dom) rest) word
  | single h => exact .single (growPath p h)
  | join t c w _ => exact .join (growPath p t) (keepChild p c) w

/-- A literal subtree, retaining all de Bruijn indices. In the applications
    S is closed, so passing external binders leaves it unchanged. -/
inductive Occurs (s : Ty) : Ty → Prop where
  | self : Occurs s s
  | left {b c} : Occurs s b → Occurs s (.arr b c)
  | right {b c} : Occurs s c → Occurs s (.arr b c)
  | body {b} : Occurs s b → Occurs s (.all b)

theorem inheritWord {s t w} (whereS : Occurs s t) (h : Written s w) : Written t w := by
  induction whereS with
  | self => exact h
  | left _ ih => exact .inside (.step .here .self) ih
  | right _ ih => exact addPrefix (.input _) ih
  | body _ ih => exact addPrefix .binder ih

/-- S occurs in a domain owned by a binder in the written source T. -/
def Below (s t : Ty) :=
  ∃ x u, Occurs x.ty t ∧ Binder x.ty x.pos ∧ Owns x u ∧ Occurs s u

theorem extend {s t w} (h : Below s t) (hS : Written s w) : Written t (w ++ [1]) := by
  obtain ⟨x,u,place,b,o,m⟩ := h
  exact inheritWord place (.join (x:=x) (.one b) o (inheritWord m hS))

theorem obstruction {s t e d} (ok : s.ok 0) (h : Below s t)
    (he : Has 0 [] e (.arr t s)) (hd : Has 0 [] d (.arr s t)) :
    ¬ Conv (app d (app e (var 0))) (var 0) := by
  intro inverse
  obtain ⟨w,yes,best⟩ := maximum s
  obtain ⟨v,good,gain⟩ := TLCA17.transfer ok he hd inverse (extend h yes)
  exact (List.le_trans gain (best v good)) (longer w 1)

/- These definitions use exactly the binders of C150 and C151. -/
namespace Guide
open F17.FiniteSpecialisation.Relative (a b)
open F17.Stream (liftClosed)
def P (s : Ty) := Ty.all (.arr a (s.liftAt 0))
def RAlg (t y : Ty) := Ty.all (.arr
    (.arr a (t.liftAt 0))
    (.arr (.arr a (y.liftAt 0)) (.arr (P a) (y.liftAt 0))))
def H (s : Ty) := Ty.all (.arr (RAlg (s.liftAt 0) a) a)
def F (s : Ty) := Ty.all (.arr (.arr (H a) (.arr (s.liftAt 0) a)) a)
def block (s : Ty) := Ty.all (.arr (.arr a s) (.arr (H a) b))
def N (s : Ty) := Ty.all (.arr (block ((s.liftAt 0).liftAt 0)) a)
def D (s : Ty) := F (N s)

private theorem owned {s u} (slot : UsesSlot u 0) (occ : Occurs s u) :
    Below s (.all (.arr u a)) :=
  ⟨⟨_,0⟩,u,.self,.first,.child (.all .here) ⟨0,rfl,slot⟩,occ⟩

theorem belowH {s} (o : s.ok 0) : Below s (H s) := by
  simp only [H,RAlg,liftClosed o]
  exact owned (.inr (.inr (.inr rfl))) (.body (.left (.right .self)))

theorem belowF {s} (o : s.ok 0) : Below s (F s) := by
  simp only [F,liftClosed o]
  exact owned (.inr (.inr rfl)) (.right (.left .self))

theorem belowN {s} (o : s.ok 0) : Below s (N s) := by
  simp only [N,liftClosed o]
  exact owned (.inr (.inr rfl)) (.body (.left (.right .self)))

private theorem okN {s} (o : s.ok 0) : (N s).ok 0 := by
  have o2 := Ty.up (Ty.up o 0) 0
  simp only [liftClosed o] at o2
  simp [N,block,liftClosed o,H,RAlg,P,a,b,Ty.liftAt,Ty.ok,o2]

theorem belowD {s} (o : s.ok 0) : Below s (D s) := by
  rw [D,F,liftClosed (okN o)]
  refine owned ?_ ?_
  · exact .inr (.inr rfl)
  simp only [N,liftClosed o]
  exact .right (.left (.body (.left (.body (.left (.right .self))))))

def Recovers (t s : Ty) :=
  ∃ e d, Has 0 [] e (.arr t s) ∧ Has 0 [] d (.arr s t) ∧
    Conv (app d (app e (var 0))) (var 0)

private theorem fails {s t} (o : s.ok 0) (h : Below s t) : ¬ Recovers t s := by
  rintro ⟨e,d,he,hd,eq⟩
  exact obstruction o h he hd eq

theorem earlier {s} (o : s.ok 0) :
    ¬ Recovers (H s) s ∧ ¬ Recovers (F s) s ∧ ¬ Recovers (N s) s ∧ ¬ Recovers (D s) s :=
  ⟨fails o (belowH o), fails o (belowF o), fails o (belowN o), fails o (belowD o)⟩

private theorem subSize {s t} (h : Occurs s t) : sizeOf s ≤ sizeOf t := by
  induction h <;> simp <;> omega

private theorem ownDomain {x u} (o : Owns x u) : ∃ k, Domain x.ty k u := by
  induction o with
  | child d _ => exact ⟨_, d⟩
  | same h _ ih => cases h; exact ih

/-- Occurrence in the result alone need not add a letter. -/
theorem reader {s} (o : s.ok 0) : Occurs s (P s) ∧ ¬ Below s (P s) := by
  simp only [P,liftClosed o]
  refine ⟨.body (.right .self), ?_⟩
  rintro ⟨⟨t,i⟩,u,place,_,own,m⟩
  have le := subSize m
  obtain ⟨k,d⟩ := ownDomain own
  change Domain t k u at d
  change Occurs t _ at place
  have no : ¬ Occurs s a := by
    intro h
    cases h
    exact Nat.lt_irrefl 0 o
  have top : ∀ {k}, Domain (.arr a s) k u → False := by
    intro k dom
    cases dom with
    | here => exact no m
    | arr e => exact Nat.not_le.mpr e.small le
  cases place with
  | self => cases d with | all e => exact top e
  | body q =>
    cases q with
    | self => exact top d
    | left q => cases q; cases d
    | right q => exact Nat.not_le.mpr (Nat.lt_of_lt_of_le d.small (subSize q)) le

open F17.CarrierAmplification.Continuation (Z)
open TLCA17.Example (I)

theorem control : Below I (Z I) ∧ Occurs I (P I) ∧ ¬ Below I (P I) := by
  have o : I.ok 0 := by simp [I,Ty.ok]
  refine ⟨?_, reader o⟩
  simp only [Z,liftClosed o]
  exact owned (.inr rfl) (.left .self)

end Guide
end TLCA17.Subformula
