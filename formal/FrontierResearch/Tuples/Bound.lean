import FrontierResearch.Tuples.Remove

namespace F17.Words
open Pure.Model Square
open Tags (World codes bot cb ap apBot point cp token supply miss privateToken val closedVal closedAp sound)
noncomputable section


open Tags (absD closedAbs eval constFin finAp)
abbrev all := Tags.allTags
def trail (n : Nat) := List.range' 5 n

theorem distinct (n) : (4 :: trail n).Nodup := by
  change (List.range' 4 (n+1)).Nodup
  exact List.nodup_range' _ (by decide)

theorem long (n) : n < (4 :: trail n).length := by simp [trail]
theorem far {i n} (h : i ∈ 4 :: trail n) : i ≥ 4 := by
  simp [trail,List.mem_range'] at h; omega
theorem pos (n) : 0 ∉ 4 :: trail n := fun m => by have := far m; omega

theorem promote {n σ y} (base : holds (tests all False) (carrier n) σ y)
    (sm : ∀ i ∈ 4 :: trail n, holds (tests (without i) True) (carrier n) σ y) :
    holds (tests all True) (carrier n) σ y := by
  intro i c a
  rw [bodyTest]
  rcases a with ⟨hi,e|e|⟨_,rfl,rfl⟩⟩
  · exact (bodyTest _ _ _ _ _ _).mp (base i c ⟨hi,Or.inl e⟩)
  · subst c; intros; exact trivial
  · intro k hk p
    obtain ⟨q,m,h⟩ := unused p (pos n) (distinct n) (long n)
    have l := far m
    have a := (sm q m) 3 answer
      ⟨by unfold without; omega,Or.inr (Or.inr ⟨trivial,rfl,rfl⟩)⟩
    exact (bodyTest _ _ _ _ _ _).mp a k hk (remove p (by omega) h)

def arg (n) := row (point (spike (trail n))) bot bot bot
theorem clean (n) : good (arg n) := by
  intro j; cases j
  exact cp _
  all_goals exact cb

theorem quiet {q n} (h : q ∈ trail n) : inputs (without q) n answer (arg n) := by
  intro w l u x v
  have ne : ¬ below (trail n) w := by
    intro b
    have f := far (n := n) (List.mem_cons_of_mem 4 h)
    exact u _ (occurs (by omega) b h) rfl
  have z := bitZero.mpr (fun e =>
    ne ((observe (s := trail n) (t := w) (by simp [trail,l]) (v .a)).mp e))
  change balance (run (arg n) w x)
  simp [balance,run,arg,row,z,readBot]

def serve (n : Nat) : Row := fun j => absD (call (arg n j))
def branch (n) := guardAt 2 (serve n)
def probe (n : Nat) : Row := guardAt 3 (fun j => absD (fun _ => branch n j))

theorem branchGood (n) : good (branch n) :=
  guards (fun _ => closedAbs (cf _) (fun _ h => closedAp h _)) _
theorem probeGood (n) : good (probe n) :=
  guards (fun j => closedAbs (constFin _) (fun _ _ => branchGood n j)) _

theorem feeds {k} (hk : good k) (n) : act (serve n) k = act k (arg n) :=
  funext fun j => eval (cf _) (hk j)
theorem start {x} (hx : good x) (n) : atTag (probe n) 4 x = branch n := by
  change act (act (guardAt 3 _) (diag (codes.get (3+1)))) x = _
  rw [hit]
  exact funext fun j => eval (constFin _) (hx j)

theorem safe {W : World} {extra : Prop} {n}
    (h : W 4 → extra → inputs W n answer (arg n)) :
    holds (tests W extra) (P (carrier n)) answers (probe n) := by
  rw [testP]
  intro i hi x hx
  by_cases e : i = 4
  · subst i
    rw [start hx]
    intro j c m
    by_cases u : j = 3
    · subst j
      unfold branch
      rw [show 3 = 2+1 from rfl,hit,bodyTest]
      intro k hk p
      rcases m.2 with z | rfl | ⟨v,_,rfl⟩
      · contradiction
      · exact trivial
      · rw [feeds hk]; exact p _ (clean n) (h hi v)
    · unfold branch
      rw [skipAt _ _ _ u]
      exact basic _ _ _
  · change holds _ _ _ (act (act (guardAt 3 _) (diag (codes.get i))) x)
    rw [skipAt _ _ _ e,actBot]
    exact basic _ _ _

def look (s : Word) (p : D) := read s p empty

theorem finiteRead {f : D → D} (hf : Tags.Fin f) (s) :
    Tags.Fin (fun x => read s (f x) empty) := by
  induction s generalizing f with
  | nil => exact hf
  | cons i s ih =>
    exact ih (f := fun x => obs (f x) i bot) (finAp (finAp hf (constFin _)) (constFin _))

theorem closedRead {p} (hp : Closed p) (s) : Closed (read s p empty) := by
  induction s generalizing p with
  | nil => exact hp
  | cons i s ih => exact ih (p := obs p i bot) (closedAp (closedAp hp _) _)

def query (s) := diag (absD (look s))
theorem cq (s) : good (query s) :=
  fun _ => closedAbs (finiteRead Tags.Boundary.finId s) (fun _ h => closedRead h s)

theorem queryAt (s) {p} (hp : good p) :
    act (query s) p = run p s (fun _ => empty) :=
  funext fun j => eval (finiteRead Tags.Boundary.finId s) (hp j)

theorem unsafeFull (n) : ¬ holds (tests all True) (P (carrier n)) answers (probe n) := by
  rw [testP]
  intro h
  have r := h 4 trivial (diag bot) (fun _ => cb)
  rw [start (x := diag bot) (fun _ => cb)] at r
  have u := r (2+1) answer ⟨trivial,Or.inr (Or.inr ⟨trivial,rfl,rfl⟩)⟩
  unfold branch at u
  rw [hit,bodyTest] at u
  have ok : callbacks all n answer (query (trail n)) := by
    intro p hp m
    rw [queryAt _ hp]
    exact m _ (by simp [trail]) (fun _ _ => trivial) _ (fun _ => ve)
  have b : balance (act (serve n) (query (trail n))) := u _ (cq _) ok
  rw [feeds (cq _),queryAt _ (clean n)] at b
  have t := bitOne.mpr ((observe rfl ve).mpr (self (trail n)))
  simp [balance,run,arg,row,readBot,t] at b

theorem exclude {m n c d} (h : Embeds m (P (carrier n)) (carrier n) c d) : False := by
  let ξ : Env := fun _ => bot
  let ρ : Slot → Env := fun j _ => probe n j
  let value := fun t j => val t ξ (ρ j)
  have g : Valid ξ := fun _ => cb
  have r (j) : Valid (ρ j) := fun _ => probeGood n j
  have program {f t} (a : Has m [] f t) {W : World} {extra} (w : W 0) :
      holds (tests W extra) t answers (value f) :=
    typing a (anyZero w extra) g r (fun _ => ⟨0,anyZero w extra _,rfl⟩) (by intro i b e; simp at e)
  have pass : holds (tests all True) (carrier n) answers (act (value c) (probe n)) := by
    apply promote
    · exact program h.code (W := all) trivial _ (probeGood n) (safe (fun _ v => False.elim v))
    · intro i hi
      have l := far hi
      exact program h.code (W := without i) (by unfold without; omega) _ (probeGood n)
        (safe (fun e _ => quiet ((List.mem_cons.mp hi).resolve_left (Ne.symm e))))
  have out := program h.decode (W := all) (extra := True) trivial _
    (fun j => closedAp (closedVal c g (r j)) _) pass
  have e : act (value d) (act (value c) (probe n)) = probe n :=
    funext fun j => sound h.left g (r j)
  change holds (tests all True) (P (carrier n)) answers (act (value d) (act (value c) (probe n))) at out
  rw [e] at out
  exact unsafeFull n out

end
end F17.Words
