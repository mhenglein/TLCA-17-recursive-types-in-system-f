import FrontierResearch.Cofinal.Example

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

namespace Example
open Tm
open Tags (val absEq)
open ReplyGrowth (tags valid)
open ReplyRange (arg)
open ReplyArguments (atTag makeTree offer evaluate treeFin Blind inspect ic)
theorem ve : Valid env := (good a a).r
def inside (q) := push bot (push q env)
def atFirst (q t) := val first (push t tags) (inside q)
def actual := val reply tags env
def yes := const (point .ground)
theorem cy : Closed yes := cc (cp _)
theorem controlled (h : D) (ch : Closed h) :
    ap (ap value (codes.get 1)) h = ap h bot := by
  rw [value,kc (codes.valid _),run,eval vf ch]

theorem readFirst {q t x} (cq : Closed q) (ct : Closed t) (cx : Closed x) :
    ap (atFirst q t) x = ap (ap (select x) (codes.get 1))
      (val (lam (Q (.var 1)) tail) (push t tags) (push bot (push x (inside q)))) := by
  have v : Valid (push x (inside q)) := ((ve.pushD cq).pushD cb).pushD cx
  have c := valid.pushD ct
  rw [atFirst,first,arg _ _ _ _ cx,val,val]
  change ap (ap value (codes.get 1)) _ = _
  rw [controlled _ (closedVal _ c v),arg _ _ _ _ cb,read,val,val,val,val]
  change ap (ap (ap (ap supplied t) x) _) _ = _
  rw [supplied,kc ct,eval sf cx]
  rfl

theorem lowFirst {q t} (cq : Closed q) (ct : Closed t) :
    ap (atFirst q t) bot = bot := by
  rw [readFirst cq ct cb]
  have e : select bot = bot := by
    funext a
    simp [select,bot,ap]
  rw [e,Tags.apBot,Tags.apBot]

theorem highFirst {q t} (cq : Closed q) (ct : Closed t) :
    ap (atFirst q t) yes = marker := by
  have v : Valid (push bot (push yes (inside q))) := (((ve.pushD cq).pushD cb).pushD cy).pushD cb
  have c := valid.pushD ct
  have p : ap yes bot .ground := by rw [yes,kc cb]; exact Ent.refl
  have e : select yes = value := funext fun _ => propext (and_iff_right p)
  rw [readFirst cq ct cy,e,controlled _ (closedVal _ c v),arg _ _ _ _ cb,tail,val,val]
  change ap (const marker) (ap bot _) = _
  rw [Tags.apBot,kc cb]

theorem evaluateAt {q x} (cq : Closed q) (cx : Closed x) :
    ap (ap actual q) x = makeTree (val reader tags (push q env)) x := by
  have v := ve.pushD cq
  rw [actual,reply,arg _ _ _ _ cq,val,val]
  change ap (ap (ap ReplyArguments.op _) _) _ = _
  rw [evaluate (closedVal _ valid v) (closedVal _ valid v),offer,eval (treeFin (constFin _) finId) cx]

theorem childAt {q t} (ct : Closed t) (x) :
    atTag (val reader tags (push q env)) x t =
      ap (ap (ap (ap (ap q t) (atFirst q t)) (const bot)) (const (const bot))) x := by
  rw [atTag,reader,val,eval (Tags.finVal _ (Tags.change _) (Tags.fixed _)) ct,
    arg _ _ _ _ cb,use,call]
  rfl

theorem cf {q t} (cq : Closed q) (ct : Closed t) : Closed (atFirst q t) :=
  closedVal _ (valid.pushD ct) ((ve.pushD cq).pushD cb)

theorem agrees {q} (cq : Closed q) (blind : Blind q) :
    ap actual q = ap ReplyFinite.handler q := by
  apply ReplyRange.pointwise (closedAp (closedVal _ valid ve) _) (closedAp ReplyFinite.closed _)
  intro x cx
  change ap (ap actual q) x = _
  rw [evaluateAt cq cx,ReplyFinite.applyAt cq cx]
  apply congrArg node
  apply absEq
  intro t ct
  apply congrArg const
  rw [childAt ct,blind _ _ _ _ ct (cf cq ct) (cc cb) (cc (cc cb))]
  rfl

theorem atTwo (v : D) :
    see codes (field (ap (ap actual (inspect v)) bot)) 2 bot =
    ap (ap (atFirst (inspect v) (codes.get 2)) v) bot := by
  have c := codes.valid 2
  rw [evaluateAt (ic _) cb,makeTree,Height.project,see,ReplyArguments.branches,
    eval (ReplyArguments.branchFin _ _) c,kc cb,childAt c,
    ReplyArguments.hit c (show codes.get 2 (Tags.token 1) from Ent.refl),ReplyArguments.action,
    eval (ReplyArguments.af _) (cf (ic _) c),kc (cc cb),kc (cc (cc cb))]

theorem distinguishes : ap actual (inspect bot) ≠ ap actual (inspect yes) := by
  intro e
  have u := atTwo bot
  rw [e,atTwo yes,lowFirst (ic _) (codes.valid _),highFirst (ic _) (codes.valid _),
    marker,kc cb,Tags.apBot] at u
  exact Diagonal.noFix Height.bottom u.symm

open ReplyArguments (constantBlind pulseBlind)
open ReplyFinite (pulse FiniteUse)
theorem none (t) :
    ¬ (FiniteUse actual ∨ ap actual bot = bot ∨ ReplyGrowth.Bounded t actual) := by
  have b : ap actual bot = ap ReplyFinite.handler bot := agrees cb (constantBlind bot)
  intro h
  apply ReplyFinite.distinguishes (t := t) (m := ReplyFinite.handler) _ rfl
  rcases h with ⟨is,u⟩ | h | ⟨f,c,p,image⟩
  · let j := is.foldr Nat.max 0
    exfalso
    apply ReplyFinite.separates j
    rw [← agrees (q := pulse j) (cp _) (pulseBlind j),← b]
    apply u (pulse j) bot (cp _) cb
    intro i hi
    have le : i ≤ j := by
      unfold j
      clear u j
      induction is with
      | nil => contradiction
      | cons k l ih =>
        simp only [List.mem_cons] at hi
        rcases hi with rfl|e
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih e) (Nat.le_max_right _ _)
    rw [ReplyFinite.off (i := i) (j := j) (by omega),Tags.apBot]
  · exact .inr (.inl (b.symm.trans h))
  refine .inr (.inr ⟨f,c,p,?_⟩)
  intro w cw pw
  rw [← agrees (Layered.constClosed cw) (constantBlind w)]
  exact image _ cw pw

end Example

end F17.Cofinal
