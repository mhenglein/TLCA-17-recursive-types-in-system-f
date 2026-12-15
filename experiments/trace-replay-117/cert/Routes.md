# cert/Routes.lean · conditional replay test

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import Odd
open F17 FirstPass
namespace Cut17.Numbered.Shadow

/-- Outermost reception first. Each transfer preserves the complete
    old operand. Compound subterms contribute no bare transmissions. -/
def route : A → List Nat
  | .rx i a => i :: route a
  | _ => []

def RangeList (low : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | high, i::l => low ≤ i ∧ i < high ∧ RangeList low i l

def InPass (start low high : Nat) (a : A) := ∀ y, start ≤ y → full a = .ext y →
  RangeList low high (route a)

/-- Only code environments and actual pending type operands can
    supply a bare operand. A gate never consults its own assignment
    to invent a new argument. -/
def Available (P : A → Prop) : V → Prop
  | .ref .. => True
  | .code _ s e => En P s ∧ ∀ i, Available P (e i)
  | .gate _ _ _ x => Available P x

def OnStack (P : A → Prop) : Fs → Prop
  | [] => True
  | .arg x::l => Available P x ∧ OnStack P l
  | .inst a::l => P a ∧ OnStack P l
  | _::l => OnStack P l

variable {P Q : A → Prop} {low high j : Nat}

theorem relaxCode {v} (h : Available P v) (e : ∀ a, P a → Q a) : Available Q v := by
  induction v with
  | ref => trivial
  | code _ _ _ ih => exact ⟨fun i => e _ (h.1 i),fun i => ih i (h.2 i)⟩
  | gate _ _ _ _ ih => exact ih h

theorem raiseBound {k} (le : high ≤ k) (a) (h : InPass j low high a) : InPass j low k a := by
  intro y ge eq
  have t := h y ge eq
  cases e : route a with
  | nil => trivial
  | cons i l =>
    rw [e] at t
    exact ⟨t.1,Nat.lt_of_lt_of_le t.2.1 le,t.2.2⟩

theorem localRange {v l x u} (mv : Local v l x u)
    (a : Available (InPass j low high) v) (b : OnStack (InPass j low high) l) :
    Available (InPass j low high) x ∧ OnStack (InPass j low high) u := by
  cases mv with
  | fetch => exact ⟨a.2 _,b⟩
  | app => exact ⟨a,a,b⟩
  | lam =>
    refine ⟨⟨a.1,?_⟩,b.2⟩
    rintro (_|i)
    · exact b.1
    · exact a.2 i
  | @inst f d s e l =>
    refine ⟨a,?_,b⟩
    cases d with
    | var i => simpa [at0,FirstPass.read] using a.1 i
    | _ => intro y _ eq; cases eq
  | gen => exact ⟨⟨extendEnv a.1 b.1,a.2⟩,b.2⟩

theorem rangeTurn {a b l u} (e : Turn a b l u) (h : OnStack P l) :
    OnStack P u := by cases e <;> exact h

theorem raiseStack {l} (h : OnStack P l) (e : ∀ a, P a → Q a) : OnStack Q l := by
  induction l with
  | nil => trivial
  | cons f l ih =>
    cases f with
    | arg => exact ⟨relaxCode h.1 e,ih h.2⟩
    | inst => exact ⟨e _ h.1,ih h.2⟩
    | up | down => exact ih h

theorem rangeJump {d s t n l u} (h : Jump d s t n l high u)
    (le : low ≤ n) (e : OnStack (InPass j low n) l) :
    n ≤ high ∧ OnStack (InPass j low high) u := by
  induction h with
  | done t => exact ⟨Nat.le_refl _,rangeTurn t e⟩
  | arr _ ih =>
    obtain ⟨bound,stack⟩ := ih le e.2
    exact ⟨bound,relaxCode e.1 (raiseBound bound),stack⟩
  | all _ ih =>
    obtain ⟨bound,stack⟩ := ih (by omega) (raiseStack e.2 (raiseBound (Nat.le_succ _)))
    exact ⟨by omega,fun y lt eq => ⟨le,bound,e.1 y lt eq⟩,stack⟩

theorem rangeRun {v l n z f} (r : Exec v l n high z f) (le : low ≤ n)
    (a : Available (InPass j low n) v) (b : OnStack (InPass j low n) l) :
    OnStack (InPass j low high) f := by
  induction r with
  | done => exact b
  | step _ mv _ ih =>
    obtain ⟨c,d⟩ := localRange mv a b
    exact ih le c d
  | gate _ jp _ ih =>
    obtain ⟨lt,e⟩ := rangeJump jp le b
    exact ih (Nat.le_trans le lt) (relaxCode a (raiseBound lt)) e

theorem earlierCode {v} {seed : D v} (a : Early seed j) : Available (InPass j low low) v := by
  induction seed with
  | ref => trivial
  | code env ih =>
    refine ⟨?_,fun i => ih i (fun p q => (a p q).2 i)⟩
    intro i y le eq
    have h : y < j := (a allOn false).1 i y eq
    omega
  | gate g _ _ ih =>
    apply ih
    intro p q
    have sub := a p (q ^^ p.gate g.birth)
    simp only [Side,twice] at sub
    exact sub

theorem freshStack (d s k) : OnStack (InPass j low low) (enter s k d) := by
  induction d generalizing s k with
  | var => trivial
  | arr _ _ _ ih => exact ⟨trivial,ih _ _⟩
  | all _ ih => exact ⟨fun _ _ _ => trivial,ih _ _⟩

theorem actualRange {v s d m past x k hist l} {seed : D v} {z : D x} {deck : Deck l}
    (early : Early seed j) (r : Run low m past high k hist seed (entry s j d) z deck) :
    OnStack (InPass j low high) l :=
  rangeRun r.forget (Nat.le_refl _) (earlierCode early) (freshStack _ _ _)

/-- Position among both kinds of written eliminations. -/
inductive Binder : Ty → Nat → Prop where
  | first {d} : Binder (.all d) 0
  | all {d i} : Binder d i → Binder (.all d) (i+1)
  | arr {d a i} : Binder d i → Binder (.arr a d) (i+1)

def sumBits (b : Nat → Bool) (l : List Nat) := l.foldr (fun i r => b i ^^ r) false

theorem counted (p a) : flips p a = sumBits p.bit (route a) := by
  induction a with
  | rx i a ih => rw [flips,route,ih]; rfl
  | _ => rfl

theorem atBinder {p c d s l z i}
    (walk : Transfers p c d j s l z) (w : Binder d i) :
    ∃ a, l[i]? = some (.inst a) ∧ full a = .ext (j+i) ∧ sumBits p.bit (route a) = c := by
  induction walk generalizing i with
  | terminal => cases w
  | arg _ ih =>
    cases w with
    | arr h =>
      obtain ⟨a,e,f,b⟩ := ih h
      exact ⟨a,e,by rw [f];congr 1;omega,b⟩
  | inst eq col _ ih =>
    cases w with
    | first => exact ⟨_,rfl,eq,(counted _ _).symm.trans col⟩
    | all h =>
      obtain ⟨a,e,f,b⟩ := ih h
      exact ⟨a,e,by rw [f];congr 1;omega,b⟩

theorem pendingAt {l} {i : Nat} {a : A} (s : OnStack P l) (e : l[i]? = some (.inst a)) : P a := by
  induction l generalizing i with
  | nil => simp at e
  | cons f _ ih =>
    cases i with
    | zero => simp at e; subst f; exact s.1
    | succ i =>
      cases f with
      | arg | inst => exact ih s.2 e
      | up | down => exact ih s e

theorem onlyHere {i d s l z} (walk : Transfers allOn true d j s l z)
    (times : OnStack (InPass j low high) l) (w : Binder d i) :
    ∃ a, l[i]? = some (.inst a) ∧ full a = .ext (j+i) ∧
      RangeList low high (route a) ∧ sumBits (fun _ => true) (route a) = true := by
  obtain ⟨a,e,f,b⟩ := atBinder walk w
  exact ⟨a,e,f,pendingAt times e _ (by omega) f,b⟩

/-- A written domain at mixed position k sees this list of preceding
    universal positions in de Bruijn order. -/
def wires : Ty → Nat → List Nat
  | .all b, k+1 => (wires b k).map Nat.succ ++ [0]
  | .arr _ b, k+1 => (wires b k).map Nat.succ
  | _,_ => []

inductive Pin (d : Ty) (j : Nat) (s t : Env) (l : Fs) : Option Nat → Nat → A → A → Prop where
  | inherited (i) : Pin d j s t l none i (t i) (s i)
  | bound {i a r} : Binder d i → l[i]? = some (F.inst a) → full a = .ext (j+i) →
      Pin d j s t l (some i) r a (.ext (j+i))

theorem pins {d t l z p c k u g x}
    (walk : Transfers p c d j t l z) (pick : Pick (showEnv t) d (drop l) k u g x)
    (s : Env) (r : Nat) :
    Pin d j s t l (wires d k)[r]? (r-(wires d k).length)
      (through t l k r) (through s (enter s j d) k r) := by
  induction walk generalizing s k g with
  | terminal => cases pick
  | @arg a d j t y l z _ ih =>
    simp only [drop] at pick
    cases pick with
    | here => simp [wires,through]; exact .inherited _
    | @later _ _ _ _ _ k _ _ _ sub =>
      simp only [wires,List.getElem?_map,List.length_map,enter,through]
      generalize eq : (wires d k)[r]? = opt
      have w := ih sub s
      rw [eq] at w
      generalize r - (wires d k).length = pos at w ⊢
      generalize through t l k r = v at w ⊢
      generalize through s (FirstPass.enter s (j+1) d) k r = y' at w ⊢
      cases w with
      | inherited => exact .inherited _
      | @bound i b _ old slot bare =>
        rw [show j+1+i = j+(i+1) by omega] at bare ⊢
        exact .bound (.arr old) slot bare
  | @inst d j t a l z fr _ _ ih =>
    simp only [drop] at pick
    cases pick with
    | @all _ _ _ _ k _ _ _ _ sub =>
      rw [← pushEnv] at sub
      simp only [wires,enter,through,List.length_append,List.length_map,List.length_cons,List.length_nil]
      have w := ih sub (add s (.ext j))
      have hl := List.length_map (as:=wires d k) (f:=Nat.succ)
      by_cases e : r < (wires d k).length
      · rw [List.getElem?_append_left (by omega),List.getElem?_map]
        rw [List.getElem?_eq_getElem e] at w ⊢
        generalize eq : (wires d k)[r] = i at w ⊢
        generalize r - (wires d k).length = pos at w
        generalize through (add t a) l k r = v at w ⊢
        generalize through (add s (.ext j)) (enter (add s (.ext j)) (j+1) d) k r = y' at w ⊢
        cases w with
        | @bound _ b _ old slot bare =>
          rw [show j+1+i = j+(i+1) by omega] at bare ⊢
          exact .bound (.all old) slot bare
      · rw [List.getElem?_append_right (by omega),hl]
        rw [List.getElem?_eq_none (by omega)] at w
        generalize through (add t a) l k r = v at w ⊢
        generalize through (add s (.ext j)) (enter (add s (.ext j)) (j+1) d) k r = y' at w ⊢
        rw [show r-((wires d k).length+1) = r-(wires d k).length-1 by omega]
        generalize r - (wires d k).length = pos at w ⊢
        cases w
        cases pos with
        | zero => exact .bound .first rfl fr
        | succ i => simp only [List.getElem?_cons_succ,List.getElem?_nil]; exact .inherited _

theorem projected {d t l z p c k u g x r i}
    (walk : Transfers p c d j t l z) (pick : Pick (showEnv t) d (drop l) k u g x)
    (atWire : (wires d k)[r]? = some i) (s : Env) :
    Binder d i ∧ ∃ a, l[i]? = some (F.inst a) ∧ full a = .ext (j+i) ∧
      through t l k r = a ∧ through s (enter s j d) k r = .ext (j+i) := by
  have h := pins walk pick s r
  rw [atWire] at h
  generalize r-(wires d k).length = pos at h
  generalize through t l k r = a at h ⊢
  generalize through s (enter s j d) k r = b at h ⊢
  cases h with
  | bound old slot bare => exact ⟨old,_,slot,bare,rfl,rfl⟩

theorem retained {d t l z p c k u g x r}
    (walk : Transfers p c d j t l z) (pick : Pick (showEnv t) d (drop l) k u g x)
    (s : Env) : through t l k (r+(wires d k).length) = t r ∧
      through s (enter s j d) k (r+(wires d k).length) = s r := by
  have h := pins walk pick s (r+(wires d k).length)
  rw [List.getElem?_eq_none (by omega),Nat.add_sub_cancel] at h
  generalize through t l k (r+(wires d k).length) = a at h ⊢
  generalize through s (enter s j d) k (r+(wires d k).length) = b at h ⊢
  cases h
  exact ⟨rfl,rfl⟩

/-- A child relates all the new choices visible there to the same
    bit. Each earlier slot in this child is inherited with the sides
    exchanged. Both use the recorded stack at its actual positions. -/
theorem togetherAt {s t d l z k u g x p q} (le : low ≤ j)
    (walk : Transfers allOn true d j t l z) (pick : Pick (showEnv t) d (drop l) k u g x)
    (e : Coherent (through t l k) (through s (enter s j d) k) u low p q) :
    (∀ r i, UsesSlot u r → (wires d k)[r]? = some i →
      Binder d i ∧ ∃ a, l[i]? = some (F.inst a) ∧ sumBits p.bit (route a) = q) ∧
    (∀ r, UsesSlot u (r+(wires d k).length) → ∀ y, low ≤ y → full (t r) = .ext y →
       (flips p (s r) ^^ flips p (t r)) = q) := by
  constructor
  · intro r i used wire
    obtain ⟨h,a,atA,fresh,arrive,sent⟩ := projected walk pick wire s
    have eq := e r used (j+i) (by omega) (arrive ▸ fresh)
    refine ⟨h,a,atA,?_⟩
    rw [arrive,sent,show flips p (.ext (j+i)) = false from rfl,Bool.xor_false,counted] at eq
    exact eq
  · intro r used y ge bare
    obtain ⟨left,right⟩ := retained (r:=r) walk pick s
    have eq := e _ used y ge (left ▸ bare)
    rw [left,right,Bool.xor_comm] at eq
    exact eq

theorem localBits {a b t} {c p : Nat → Bool} (l : RangeList a b t)
    (h : ∀ i, a ≤ i → i < b → c i = p i) : sumBits c t = sumBits p t := by
  induction t generalizing b with
  | nil => rfl
  | cons i t ih =>
    obtain ⟨le,lt,r⟩ := l
    simp only [sumBits,List.foldr_cons,h i le lt]
    exact congrArg (fun z => p i ^^ z) (ih r (fun i le lt => h i le (by omega)))

#print axioms actualRange
#print axioms onlyHere
#print axioms togetherAt
end Cut17.Numbered.Shadow

````
