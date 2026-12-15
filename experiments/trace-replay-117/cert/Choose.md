# cert/Choose.lean · conditional replay test

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import Tied
namespace R2Split
open F17 F17.CutSub

-- Give every variable leaf its own row of the old context.
-- Bound occurrences are unchanged. Rows are allocated also for unused slots.
abbrev Route := Nat → Nat → Nat
def leaves : Tm → Nat
 | .var _ => 1
 | .app f x => leaves f + leaves x
 | .lam _ b | .inst b _ | .gen b => leaves b

def liftName (σ : Nat → Nat) : Nat → Nat
 | 0 => 0
 | i+1 => σ i + 1

def number : Tm → Route → Nat → Tm
 | .var i, r, a => .var (r a i)
 | .app f x, r, a => .app (number f r a) (number x r (a+leaves f))
 | .lam t b, r, a => .lam t (number b (fun j => liftName (r j)) a)
 | .inst f u, r, a => .inst (number f r a) u
 | .gen b, r, a => .gen (number b r a)

theorem typeNumber {n Γ m t} (h : Has n Γ m t) {Δ : List Ty} {r : Route} {a}
 (f : ∀ j, a ≤ j → j < a + leaves m → ∀ i b, Γ[i]? = some b → Δ[r j i]? = some b) :
 Has n Δ (number m r a) t := by
 induction h generalizing Δ r a with
 | var e => exact .var (f a (Nat.le_refl _) (by simp [leaves]) _ _ e)
 | app _ _ u v =>
   simp only [leaves] at f
   exact .app (u (fun j p q => f j p (by omega))) (v (fun j p q => f j (by omega) (by omega)))
 | inst _ o u => exact .inst (u f) o
 | lam o _ u =>
   apply Has.lam o
   apply u
   intro j p q i b g
   cases i with
   | zero => exact g
   | succ i => exact f j p q i b g
 | gen _ u =>
   apply Has.gen
   apply u
   intro j p q i b g
   rw [List.getElem?_map] at g ⊢
   obtain ⟨c,y,rfl⟩ := Option.map_eq_some_iff.mp g
   simp [f j p q i c y]

theorem undoNumber {m k} (h : Tm.bound k m) {r : Route} {σ}
 (f : ∀ j i, i < k → σ (r j i) = i) (a) :
 subst Ty.var (names σ) (number m r a) = m := by
 induction m generalizing k a r σ with
 | var i => simp only [number,subst,names,f _ _ h]
 | app u v x y => simp only [number,subst,x h.1 f,y h.2 f]
 | inst u t x => simp only [number,subst,x h f,idTy]
 | lam t m x =>
   have e : keepTm (names σ) = names (liftName σ) := by funext i; cases i <;> rfl
   simp only [number,subst,idTy,e]
   apply congrArg (Tm.lam _)
   apply x h
   intro j i l
   cases i with
   | zero => rfl
   | succ i => exact congrArg Nat.succ (f j i (by omega))
 | gen m x =>
   have e : keepTy Ty.var = Ty.var := by funext i; cases i <;> rfl
   have u : across (names σ) = names σ := rfl
   simp only [number,subst,e,u,x h f]

theorem onceNumber {m k} (h : Tm.bound k m) {r : Route} {j b}
 (f : ∀ l i, i < k → r l i = j → l = b) (a) :
 count j (number m r a) ≤ 1 ∧
 (0 < count j (number m r a) → a ≤ b ∧ b < a+leaves m) := by
 induction m generalizing k a r j with
 | var i =>
   by_cases e : r a i = j
   · have p := f a i h e
     subst a; simp [number,count,e,leaves]
   · simp [number,count,e]
 | app m u l v =>
   obtain ⟨d,g⟩ := l h.1 f a
   obtain ⟨p,q⟩ := v h.2 f (a+leaves m)
   simp only [number,count,leaves]
   omega
 | inst m t l | gen m l => exact l h f a
 | lam t m l =>
   have g : ∀ y i, i < k+1 → liftName (r y) i = j+1 → y = b := by
     intro y i w v
     cases i with
     | zero => cases v
     | succ i => exact f y i (by omega) (Nat.succ.inj v)
   exact l h g a

def row (k : Nat) : Route := fun j i => i + k*j
def merge (k : Nat) : Nat → Nat := fun i => i % k
def rows (Γ : List Ty) (n : Nat) :=
 (List.range (Γ.length*n)).map fun i => Γ[merge Γ.length i]?.getD (.all (.var 0))

theorem rowType {n Γ x t} (h : Has n Γ x t) :
 Has n (rows Γ (leaves x)) (number x (row Γ.length) 0) t := by
 apply typeNumber h
 intro j _ b i u p
 have e := (List.getElem?_eq_some_iff.mp p).choose
 simp only [Nat.zero_add] at b
 have l : i + Γ.length*j < Γ.length * leaves x := by
   have m := Nat.mul_le_mul_left Γ.length b
   rw [Nat.mul_succ] at m
   omega
 simp only [rows,row,List.getElem?_map,List.getElem?_range l,Option.map_some,merge,
   Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt e,p,Option.getD_some]

theorem rowMerge {m k} (h : Tm.bound k m) :
 subst Ty.var (names (merge k)) (number m (row k) 0) = m := by
 apply undoNumber h
 intro j i g
 simp [merge,row,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt g]

theorem rowCount {m k} (h : Tm.bound k m) (j) : count j (number m (row k) 0) ≤ 1 ∧
 (0 < count j (number m (row k) 0) → j / k < leaves m) := by
 have f : ∀ l i, i < k → row k l i = j → l = j/k := by
   intro l i g e
   subst j
   simp [row,Nat.add_mul_div_left _ _ (show 0 < k by omega),Nat.div_eq_of_lt g]
 obtain ⟨p,z⟩ := onceNumber h f 0
 exact ⟨p,fun a => by simpa using (z a).2⟩

end R2Split
namespace R2Split
open F17 F17.CutSub

-- Index a position in the original syntax, left to right from zero.
inductive Leaf : Tm → Nat → Nat → Prop where
 | var {i} : Leaf (.var i) 0 i
 | left {u v j i} : Leaf u j i → Leaf (.app u v) j i
 | right {u v j i} : Leaf v j i → Leaf (.app u v) (leaves u+j) i
 | lam {t u j i} : Leaf u j (i+1) → Leaf (.lam t u) j i
 | inst {u t j i} : Leaf u j i → Leaf (.inst u t) j i
 | gen {u j i} : Leaf u j i → Leaf (.gen u) j i

theorem locate {m k} (h : Tm.bound k m) {r : Route} {j a}
 (v : 0 < count j (number m r a)) :
 ∃ l i, Leaf m l i ∧ i < k ∧ r (a+l) i = j := by
 induction m generalizing r k a j with
 | var i =>
   by_cases e : r a i = j
   · exact ⟨_,_,.var,h,e⟩
   · simp [number,count,e] at v
 | app m n f g =>
   simp only [number,count] at v
   by_cases l : 0 < count j (number m r a)
   · obtain ⟨_,_,y,z,e⟩ := f h.1 l
     exact ⟨_,_,.left y,z,e⟩
   · obtain ⟨b,i,y,z,e⟩ := g h.2 (r:=r) (a:=a+leaves m) (j:=j) (by omega)
     exact ⟨_,_,.right y,z,by simpa [Nat.add_assoc] using e⟩
 | inst m t f =>
   obtain ⟨_,_,y,z,e⟩ := f h (r:=r) (j:=j) (a:=a) v
   exact ⟨_,_,.inst y,z,e⟩
 | gen m f =>
   obtain ⟨_,_,y,z,e⟩ := f h (r:=r) (j:=j) (a:=a) v
   exact ⟨_,_,.gen y,z,e⟩
 | lam t m f =>
   obtain ⟨b,i,y,z,e⟩ := f (k:=k+1) h (r:=fun l => liftName (r l)) (j:=j+1) (a:=a) v
   cases i with
   | zero => cases e
   | succ i => exact ⟨_,_,.lam y,by omega,Nat.succ.inj e⟩

theorem original {m k j} (h : Tm.bound k m) (p : 0 < count j (number m (row k) 0)) :
 Leaf m (j/k) (merge k j) := by
 obtain ⟨b,i,y,l,e⟩ := locate h p
 subst j
 simpa [row,merge,Nat.add_mul_div_left _ _ (show 0 < k by omega),Nat.div_eq_of_lt l,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l] using y

end R2Split
namespace R2Split
open F17 F17.CutSub Pure.Model17 R2Head FirstPass

-- A second replay need not itself be a typed split with a raw answer.
-- Forget types here only, after selecting a particular occurrence.
def flat : P → D
 | .ref i => N i []
 | .code m _ e => sem (F17.erase m) (fun i => flat (e i))
def args : Qs → List D
 | [] => []
 | .arg p::l => flat p :: args l
 | .inst _::l => args l
def useArgs (x : D) (l : Qs) := (args l).foldl Tags17.ap x

theorem flatClosed (p) : Closed (flat p) := by
 induction p with
 | ref => exact nClosed _ _
 | code m _ _ f => exact Pure.Model17.closed (F17.erase m) f

theorem flatPush (e : Nat → P) (x) :
 (fun i => flat (add e x i)) = push (flat x) (fun i => flat (e i)) := by
 funext i; cases i <;> rfl

theorem flatStep {p l y u} (t : tick p l = some (y,u)) :
 useArgs (flat p) l = useArgs (flat y) u := by
 cases p with
 | ref => cases t
 | code m s e =>
   cases m with
   | var | app | inst => cases t; rfl
   | gen b =>
     cases l with
     | nil => cases t
     | cons q l => cases q <;> cases t <;> rfl
   | lam a b =>
     cases l with
     | nil => cases t
     | cons q l =>
       cases q with
       | inst => cases t
       | arg x =>
         simp only [tick,Option.some.injEq,Prod.mk.injEq] at t
         obtain ⟨rfl,rfl⟩ := t
         simp only [useArgs,args,List.foldl_cons,flat,F17.erase,flatPush]
         exact congrArg (fun v => (args l).foldl Tags17.ap v)
          (funext fun a => propext (betaSem _ _ (flatClosed x) a))

theorem flatHit {p l i z} (h : Hit p l i z) :
 useArgs (flat p) l = useArgs (flat (.ref i)) z := by
 induction h with
 | done => rfl
 | more e _ f => exact (flatStep e).trans f

theorem flatFields (i xs l) :
 useArgs (N i xs) l = N i ((args l).reverse ++ xs) := by
 induction l generalizing xs with
 | nil => rfl
 | cons q l ih =>
   cases q with
   | inst => exact ih xs
   | arg p =>
     change useArgs (Tags17.ap (N i xs) (flat p)) l = _
     rw [nApp (flatClosed p),ih]
     simp [args]

theorem flatSub (m : Tm) (τ ρ) (r : Pure.Model17.Env) :
 sem (F17.erase (subst τ ρ m)) r =
 sem (F17.erase m) (fun i => sem (F17.erase (ρ i)) r) := by
 induction m generalizing τ ρ r with
 | var => rfl
 | app _ _ f g => simp only [subst,F17.erase,sem,f,g]
 | inst _ _ f => exact f _ _ _
 | gen b f =>
   simp only [subst,F17.erase,f,across,erase_liftTy]
 | lam t b f =>
   have v (x : D) : (fun i => sem (F17.erase (keepTm ρ i)) (push x r)) =
     push x (fun i => sem (F17.erase (ρ i)) r) := by
     funext i
     cases i with
     | zero => rfl
     | succ i =>
       simp only [keepTm,erase_lift]
       exact shift0 _ _ _
   funext a
   simp only [subst,F17.erase,sem,f,v]

theorem flatRead {p x} (u : Unpack p x) :
 sem (F17.erase x) (fun i => N i []) = flat p := by
 induction u with
 | ref => rfl
 | @code m s e a r _ f =>
   have q : (fun i => sem (F17.erase (r i)) (fun i => N i [])) = fun i => flat (e i) :=
     funext f
   rw [flatSub,q]
   rfl

theorem replay {m i σ p x l j z} (winner : Conv m (.var i)) (read : Unpack p x)
 (same : Pure.Conv (F17.erase x) (F17.erase (subst Ty.var (names σ) m)))
 (run : Hit p l j z) : j = σ i ∧ args z = args l := by
 have e := Pure.Model17.sound same (ρ:=fun i => N i []) (fun _ => nClosed _ _)
 rw [flatRead read,flatSub] at e
 have w := Pure.Model17.sound (erase_conv winner) (ρ:=fun i => N (σ i) [])
   (fun _ => nClosed _ _)
 have k : flat p = N (σ i) [] := e.trans w
 have a := flatHit run
 rw [k,flat,flatFields,flatFields] at a
 obtain ⟨r,q⟩ := nInj a
 exact ⟨r.symm,by simpa using congrArg List.reverse q.symm⟩

#print axioms replay
end R2Split
namespace R2Split
open F17 F17.CutSub FirstPass

theorem eraseExec {v l n j x u i a} (e : Exec v l n j x u)
 (q : x = .ref i a) : Hit (FirstPass.erase v) (drop l) i (drop u) := by
 induction e with
 | done => subst_vars; exact .done
 | step _ f _ g => exact .more (eraseStep f) (g q)
 | gate _ f _ g => rw [eraseJump f]; exact g q

def selected (Γ : List Ty) (x : Tm) := number x (row Γ.length) 0

-- No assumptions about the colors or the number of gates on a second run.
def SameWinner (m : Tm) (k : Nat) := ∀ {σ v y l n j i a z},
 Unpack (FirstPass.erase v) y →
 Pure.Conv (F17.erase y) (F17.erase (subst Ty.var (names σ) m)) →
 Exec v l n j (.ref i a) z → i = σ k

theorem sameWinner {m i} (c : Conv m (.var i)) : SameWinner m i := by
 intro σ v x l n j b a z q y e
 exact (replay c q y (eraseExec e rfl)).1

theorem select {n Γ m t i} (h : Has n Γ m t) (c : Conv m (.var i)) :
 let x := selected Γ m
 let Δ := rows Γ (leaves m)
 Has n Δ x t ∧ subst Ty.var (names (merge Γ.length)) x = m ∧
 ∃ k, merge Γ.length k = i ∧ Leaf m (k / Γ.length) i ∧ count k x = 1 ∧
   Δ[k]? = some t ∧ Conv x (.var k) ∧ (∀ l, Conv x (.var l) → l = k) ∧
   (∀ j, Δ.length ≤ j → Visit t (.code x A.ext P.ref) k j) ∧ SameWinner x k := by
 have f := rowType h
 have g := rowMerge h.bound
 have q : Conv (subst Ty.var (names (merge Γ.length)) (selected Γ m)) (.var i) := by
   unfold selected; rw [g]; exact c
 obtain ⟨k,a,b,e,v,u,z⟩ := contributing f q (fun j => (rowCount h.bound j).1)
 have y := original h.bound (j:=k) (by omega)
 rw [a] at y
 exact ⟨f,g,k,a,y,e,b,v,u,z,sameWinner v⟩

theorem actualLeaf {d p i j Γ x t} (a : Actual d p i j Γ x t) :
 ∃ k, Leaf x (k / Γ.length) i ∧ count k (selected Γ x) = 1 ∧
     Conv (selected Γ x) (.var k) ∧ SameWinner (selected Γ x) k := by
 cases a with
 | node _ h _ _ _ c _ _ _ _ _ _ _ _ _ _ _ _ _ =>
   obtain ⟨_,_,k,_,l,r,_,v,_,_,e⟩ := select h c
   exact ⟨k,l,r,v,e⟩

#print axioms select
#print axioms actualLeaf
end R2Split
namespace R2Checks
open F17 F17.CutSub FirstPass R2Split R2Head

def I := Ty.all (.arr (.var 0) (.var 0))
def X := Ty.var 0
def xx := Ty.arr X X
def f := Tm.var 0

-- Type annotations mention X until an inner beta step.
def buried := Tm.gen (.lam X (.app (.inst
   (.app (.lam xx (.var 2)) (.lam X (.var 0))) X) (.var 0)))
theorem buriedTyped : Has 0 [I] buried I := by
 have ox : Ty.ok 1 X := Nat.lt_succ_self 0
 have w : Has 1 [X,I] (.app (.lam xx (.var 2)) (.lam X (.var 0))) I :=
   .app (.lam ⟨ox,ox⟩ (.var rfl)) (.lam ox (.var rfl))
 have use : Has 1 [X,I] (.inst (.app (.lam xx (.var 2)) (.lam X (.var 0))) X) xx :=
   .inst w ox
 exact .gen (.lam ox (.app use (.var rfl)))

theorem buriedEq : Conv buried f := by
 have b : Conv (.app (.lam xx (.var 2)) (.lam X (.var 0))) (.var 1) := .beta _ _ _
 have q : Conv (.lam X (.app (.inst (.var 1) X) (.var 0))) (.inst f X) :=
   .eta X (.inst f X)
 exact .trans (.gen (.trans (.lam X (.app (.inst X b) .refl)) q)) (.etaTy f)

-- The identity is instantiated at its own polymorphic type.
def detour := Tm.app (.inst (.gen (.lam X (.var 0))) I) buried
theorem detourTyped : Has 0 [I] detour I := by
 have b : Has 0 [I] (.gen (.lam X (.var 0))) I := .gen (.lam (Nat.lt_succ_self 0) (.var rfl))
 have a : Has 0 [I] (.inst (.gen (.lam X (.var 0))) I) (.arr I I) := .inst b (show Ty.ok 0 I from ⟨Nat.lt_succ_self 0,Nat.lt_succ_self 0⟩)
 exact .app a buriedTyped
theorem detourEq : Conv detour f := by
 have a : Conv (.inst (.gen (.lam X (.var 0))) I) (.lam I (.var 0)) := .betaTy _ _
 exact .trans (.app a .refl) (.trans (.beta _ _ _) buriedEq)

-- An actual untypable intermediate is permitted in Conv.
def ill := Tm.app (.lam (.arr I I) (.var 1)) f
theorem badType {t} : ¬ Has 0 [I] ill t := by
 intro h
 cases h with
 | app g v =>
   cases g with
   | lam _ _ =>
     cases v with
     | var e => simp [I] at e

theorem illEq : Conv ill f := .beta _ _ _
theorem positive :
 Actual I (.code detour A.ext P.ref) 0 1 [I] detour I :=
 openActual rfl (pad detourTyped (Nat.zero_le 1) (fun _ _ g => g)) (detourEq.trans (illEq.symm.trans illEq))

-- The two merged answers coincide. Their contributing leaves differ.
def choose (k : Nat) := Tm.app (.app (.lam I (.lam I (.var k))) f) f
theorem chooseT (k : Nat) (e : k = 0 ∨ k = 1) : Has 0 [I] (choose k) I := by
 have w : Has 0 [I,I,I] (.var k) I := by rcases e with rfl | rfl <;> exact .var rfl
 have o : Ty.ok 0 I := ⟨Nat.lt_succ_self 0,Nat.lt_succ_self 0⟩
 exact .app (.app (.lam o (.lam o w)) (.var rfl)) (.var rfl)

theorem firstE : Conv (selected [I] (choose 1)) (.var 1) := by
 have a : Conv (.app (.lam I (.lam I (.var 1))) (.var 1)) (.lam I (.var 2)) := .beta _ _ _
 exact .trans (.app a (.refl (x:=.var 2))) (.beta _ _ _)
theorem lastE : Conv (selected [I] (choose 0)) (.var 2) := by
 have a : Conv (.app (.lam I (.lam I (.var 0))) (.var 1)) (.lam I (.var 0)) := .beta _ _ _
 exact .trans (.app a (.refl (x:=.var 2))) (.beta _ _ _)
theorem projected : Conv (choose 1) f ∧ Conv (choose 0) f ∧
  (∀ i, Conv (selected [I] (choose 1)) (.var i) → i = 1) ∧
  (∀ i, Conv (selected [I] (choose 0)) (.var i) → i = 2) ∧
  Leaf (choose 1) 1 0 ∧ Leaf (choose 0) 2 0 := by
 have a : Conv (.app (.lam I (.lam I (.var 1))) f) (.lam I (.var 1)) := .beta _ _ _
 have b : Conv (.app (.lam I (.lam I (.var 0))) f) (.lam I (.var 0)) := .beta _ _ _
 exact ⟨.trans (.app a (.refl (x:=f))) (.beta _ _ _),
    .trans (.app b (.refl (x:=f))) (.beta _ _ _),
    fun _ q => oneName q firstE,fun _ q => oneName q lastE,
    .left (.right .var),.right .var⟩

-- Arbitrary type substitution and two different open declarations.
def discard := Tm.app (.lam (.var 1) (.var 1)) (.var 1)
theorem typedDiscard : Has 2 [.var 0,.var 1] discard (.var 0) :=
 .app (.lam (Nat.lt_succ_self 1) (.var rfl)) (.var rfl)
theorem merged : Conv (subst (fun _ => I) (names (fun _ => 0)) discard) (.var 0) :=
 .beta _ _ _
theorem selectedDiscard : ∃ i : Nat, [.var 0,.var 1][i]? = some (Ty.var 0) ∧
   Conv discard (.var i) ∧ i = 0 := by
 obtain ⟨i,_,a,e,_,_⟩ := R2Split.split typedDiscard merged
 exact ⟨i,a,e,oneName e (.beta _ _ _)⟩

-- A vacuous universal. Pure erasure and typing do not enforce type eta.
def unused := Ty.all (.var 1)
def wrong := Tm.gen (.inst f (.var 1))
theorem distinguish : ¬ Conv (.inst f (.var 0)) (.inst f (.var 1)) := by
 intro c
 have v := vEq (r:=tags) c
 change Tags17.ap (N 0 []) (Tags17.tag (.var 0) (tyE tags)) =
   Tags17.ap (N 0 []) (Tags17.tag (.var 1) (tyE tags)) at v
 rw [tagVar,tagVar,nApp (nClosed _ _),nApp (nClosed _ _)] at v
 have bad := (nInj (List.cons.inj (nInj v).2).1).1
 contradiction
theorem negative : Has 2 [unused] wrong unused ∧ F17.erase wrong = F17.erase f ∧ ¬ Conv wrong f := by
 have b : Has 3 [.all (.var 2)] f (.all (.var 2)) := .var rfl
 have v : Has 3 [.all (.var 2)] (.inst f (.var 1)) (.var 1) := .inst b (show 1 < 3 by decide)
 refine ⟨.gen v,rfl,?_⟩
 intro e
 have a : Conv (.inst wrong (.var 1)) (.inst f (.var 0)) := .betaTy _ _
 exact distinguish (a.symm.trans (.inst _ e))

theorem noUnprobedHit {i z} : ¬ Hit (.code buried A.ext P.ref) [] i z := by
 intro h
 cases h with | more t _ => cases t

#print axioms positive
#print axioms projected
#print axioms selectedDiscard
#print axioms negative
end R2Checks

````
