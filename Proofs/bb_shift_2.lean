import Bounds.Statements
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases
open LeapsInBounds.BusyBeaver
set_option maxRecDepth 100000
set_option Elab.async false
set_option maxHeartbeats 0
namespace BeaverWindow
private abbrev Q := Fin 2
private abbrev Tab := Q → Bool → Option (Bool × Bool × Q)
private def table (M : Machine 2) : Tab := fun q h =>
  let (w,d,n) := M.δ q h
  n.map (fun q' => (w,d,q'))

private structure Box where
  q : Q
  left : Bool
  center : Bool
  right : Bool
  openL : Bool
  openR : Bool
  deriving DecidableEq

private def blank (q : Q) : Box := ⟨q,false,false,false,false,false⟩
private def covers (b : Box) (c : Config 2) : Prop :=
  c.state=some b.q ∧ c.tape (c.head-1)=b.left ∧ c.tape c.head=b.center ∧
  c.tape (c.head+1)=b.right ∧
  (b.openL=false → ∀ j < c.head-1, c.tape j=false) ∧
  (b.openR=false → ∀ j>c.head+1, c.tape j=false)

private def fringe : Bool → List Bool
  | false => [false]
  | true => [false,true]
private theorem in_fringe (o b : Bool) (h : o=false → b=false) : b ∈ fringe o := by
  cases o <;> cases b <;> simp_all [fringe]

private def next (t : Tab) (b : Box) : List Box :=
  match t b.q b.center with
  | none => []
  | some (w,true,q) => (fringe b.openR).map fun v =>
    ⟨q,w,b.right,v,b.openL || b.left,b.openR⟩
  | some (w,false,q) => (fringe b.openL).map fun v =>
    ⟨q,v,b.left,w,b.openL,b.openR || b.right⟩

private theorem model (M : Machine 2) (b : Box) (c : Config 2) (cov : covers b c)
    (alive : (M.step c).state ≠ none) :
    ∃ b' ∈ next (table M) b, covers b' (M.step c) := by
  rcases cov with ⟨hs,hl,hc,hr,hL,hR⟩
  generalize ht : M.δ b.q b.center = tr
  obtain ⟨w,dir,n⟩ := tr
  cases n with
  | none => simp [Machine.step,hs,hc,ht] at alive
  | some q =>
    cases dir with
    | true =>
      let v := c.tape (c.head+2)
      have mem := in_fringe b.openR v (fun h => hR h _ (by omega))
      refine ⟨⟨q,w,b.right,v,b.openL || b.left,b.openR⟩,?_,?_⟩
      · simp [next,table,ht,mem]
      · simp only [covers,Machine.step,hs,hc,ht,ite_true,Int.add_sub_cancel,
          Function.update_self, true_and, Bool.or_eq_false_iff]
        refine ⟨?_,?_,?_,?_⟩
        · simpa [Function.update_of_ne (show c.head+1≠c.head by omega)] using hr
        · change Function.update c.tape c.head w (c.head+1+1)=v
          rw [Function.update_of_ne (by omega)]
          dsimp [v]; congr 1; omega
        · intro ⟨o,l⟩ j hj
          rw [Function.update_of_ne (by omega)]
          by_cases e : j=c.head-1
          · simpa [e,l] using hl
          · exact hL o j (by omega)
        · intro o j hj
          rw [Function.update_of_ne (by omega)]
          exact hR o j (by omega)
    | false =>
      let v := c.tape (c.head-2)
      have mem := in_fringe b.openL v (fun h => hL h _ (by omega))
      refine ⟨⟨q,v,b.left,w,b.openL,b.openR || b.right⟩,?_,?_⟩
      · simp [next,table,ht,mem]
      · simp only [covers,Machine.step,hs,hc,ht,Bool.false_eq_true,ite_false,
          Int.sub_add_cancel,Function.update_self, true_and, Bool.or_eq_false_iff]
        refine ⟨?_,?_,?_,?_⟩
        · change Function.update c.tape c.head w (c.head-1-1)=v
          rw [Function.update_of_ne (by omega)]
          dsimp [v]; congr 1; omega
        · simpa [Function.update_of_ne (show c.head-1≠c.head by omega)] using hl
        · intro o j hj
          rw [Function.update_of_ne (by omega)]
          exact hL o j (by omega)
        · intro ⟨o,l⟩ j hj
          rw [Function.update_of_ne (by omega)]
          by_cases e : j=c.head+1
          · simpa [e,l] using hr
          · exact hR o j (by omega)

private theorem running (M : Machine 2) (b : Box) (c : Config 2) (cov : covers b c)
    (h : (table M b.q b.center).isSome = true) : (M.step c).state ≠ none := by
  rcases cov with ⟨hs,_,hc,_,_,_⟩
  generalize ht : M.δ b.q b.center = tr
  obtain ⟨w,d,n⟩ := tr
  cases n <;> simp_all [table,Machine.step]

private def frontier (t : Tab) (q : Q) : Nat → List Box
  | 0 => [blank q]
  | i+1 => ((frontier t q i).flatMap (next t)).eraseDups

private def close (t : Tab) : Nat → List Box → List Box
  | 0, bs => bs
  | i+1, bs =>
    let more := (bs ++ bs.flatMap (next t)).eraseDups
    if more.length = bs.length then bs else close t i more

private def check (t : Tab) (q : Q) : Bool :=
  let start := frontier t q 6
  let inv := close t 5 start
  start.all (fun b => inv.contains b) &&
    inv.all (fun b => (t b.q b.center).isSome && (next t b).all (fun z => inv.contains z))

private abbrev Act := Option (Bool × Bool × Q)
private def entries (a b c d : Act) : Tab := fun q s =>
  if q.val=0 then (if s then b else a) else (if s then d else c)
private def complete (t : Tab) := (t 0 false).isSome && (t 0 true).isSome && (t 1 false).isSome && (t 1 true).isSome
private theorem total_runs (M : Machine 2) (q : Q) (h : complete (table M)=true) (k : Nat) :
    (M.run q k).state ≠ none := by
  have all (u : Q) (b : Bool) : (table M u b).isSome = true := by
    simp only [complete,Bool.and_eq_true] at h
    fin_cases u <;> cases b <;> tauto
  induction k with
  | zero => simp [Machine.run]
  | succ k ih =>
    rw [show M.run q (k+1)=M.step (M.run q k) from Function.iterate_succ_apply' _ _ _]
    generalize conf : M.run q k = cfg at *
    rcases cfg with ⟨state,head,tape⟩
    cases state with
    | none => exact False.elim (ih rfl)
    | some u =>
      have ok := all u (tape head)
      generalize he : M.δ u (tape head)=tr at *
      obtain ⟨w,dir,n⟩ := tr
      cases n <;> simp_all [table,Machine.step]
private theorem row0 : ∀ (b c d : Act) (q : Q), let t := entries none b c d; (complete t || check t q) = true := by decide +kernel
private theorem row1 : ∀ (b c d : Act) (q : Q), let t := entries (some (false,false,(0:Q))) b c d; (complete t || check t q) = true := by decide +kernel
private theorem row2 : ∀ (b c d : Act) (q : Q), let t := entries (some (false,false,(1:Q))) b c d; (complete t || check t q) = true := by decide +kernel
private theorem row3 : ∀ (b c d : Act) (q : Q), let t := entries (some (false,true,(0:Q))) b c d; (complete t || check t q) = true := by decide +kernel
private theorem row4 : ∀ (b c d : Act) (q : Q), let t := entries (some (false,true,(1:Q))) b c d; (complete t || check t q) = true := by decide +kernel
private theorem row5 : ∀ (b c d : Act) (q : Q), let t := entries (some (true,false,(0:Q))) b c d; (complete t || check t q) = true := by decide +kernel
private theorem row6 : ∀ (b c d : Act) (q : Q), let t := entries (some (true,false,(1:Q))) b c d; (complete t || check t q) = true := by decide +kernel
private theorem row7 : ∀ (b c d : Act) (q : Q), let t := entries (some (true,true,(0:Q))) b c d; (complete t || check t q) = true := by decide +kernel
private theorem row8 : ∀ (b c d : Act) (q : Q), let t := entries (some (true,true,(1:Q))) b c d; (complete t || check t q) = true := by decide +kernel
private theorem checked (t : Tab) (q : Q) : (complete t || check t q)=true := by
  have allRows (a b c d : Act) : complete (entries a b c d) || check (entries a b c d) q := by
    cases a with
    | none => exact row0 _ _ _ _
    | some tr =>
      obtain ⟨w,dir,u⟩ := tr
      cases w <;> cases dir <;> fin_cases u
      · exact row1 b c d q
      · exact row2 b c d q
      · exact row3 b c d q
      · exact row4 b c d q
      · exact row5 b c d q
      · exact row6 b c d q
      · exact row7 b c d q
      · exact row8 b c d q
  have e : entries (t 0 false) (t 0 true) (t 1 false) (t 1 true) = t := by
    funext u v
    fin_cases u <;> cases v <;> rfl
  have res := allRows (t 0 false) (t 0 true) (t 1 false) (t 1 true)
  rw [e] at res
  exact res
private theorem persist (M : Machine 2) (good : List Box)
    (closed : ∀ b ∈ good, (table M b.q b.center).isSome=true ∧ ∀ z ∈ next (table M) b, z ∈ good)
    (c : Config 2) (start : ∃ b ∈ good, covers b c) (j : Nat) :
    ∃ b ∈ good, covers b (M.step^[j] c) := by
  induction j with
  | zero => exact start
  | succ j ih =>
    obtain ⟨y,hy,cy⟩ := ih
    have both := closed y hy
    have live := running M y (M.step^[j] c) cy both.1
    obtain ⟨z,hz,cz⟩ := model M y _ cy live
    rw [Function.iterate_succ_apply']
    exact ⟨z,both.2 z hz,cz⟩

private theorem upper : ShiftUpperBound 2 6 := by
  intro M q k halt
  by_contra! big
  have succRun (i : Nat) : M.run q (i+1)=M.step (M.run q i) := Function.iterate_succ_apply' _ _ _
  let t := table M
  let inv := close t 5 (frontier t q 6)
  have accepted := checked t q
  rw [Bool.or_eq_true] at accepted
  rcases accepted with total | partialCert
  · exact (total_runs M q total k) halt.1
  have analytic : ((frontier t q 6).all (fun b => inv.contains b) &&
      inv.all (fun b => (t b.q b.center).isSome && (next t b).all (fun z => inv.contains z))) = true :=
    partialCert
  have verified : (∀ b ∈ frontier t q 6, b ∈ inv) ∧
      (∀ b ∈ inv, (t b.q b.center).isSome = true ∧ ∀ z ∈ next t b, z ∈ inv) := by
    simpa only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] using analytic
  have front (i : Nat) (hi : i≤6) : ∃ b ∈ frontier t q i, covers b (M.run q i) := by
    induction i with
    | zero => exact ⟨blank q,by simp [frontier],rfl,rfl,rfl,rfl,by simp [Machine.run],by simp [Machine.run]⟩
    | succ i ih =>
      obtain ⟨b,hb,bc⟩ := ih (by omega)
      have live := halt.2 (i+1) (by omega)
      rw [succRun] at live ⊢
      obtain ⟨z,hz,model'⟩ := model M b _ bc live
      exact ⟨z,by simpa [frontier] using List.mem_flatMap.mpr ⟨b,hb,hz⟩,model'⟩
  obtain ⟨b,hb,bc⟩ := front 6 le_rfl
  have base : ∃ y ∈ inv, covers y (M.run q 6) := ⟨b,verified.1 b hb,bc⟩
  obtain ⟨z,_,cz⟩ := persist M inv verified.2 (M.run q 6) base (k-6)
  have equal : M.step^[k-6] (M.run q 6) = M.run q k := by
    unfold Machine.run
    rw [←Function.iterate_add_apply]
    rw [show k-6+6=k by omega]
  have dead := cz.1
  rw [equal,halt.1] at dead
  exact (Option.some_ne_none _) dead.symm
end BeaverWindow

theorem Bounds.bb_shift_2 : Bounds.bb_shift_2.Statement := BeaverWindow.upper
