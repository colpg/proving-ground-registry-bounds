import Bounds.Statements
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Perm

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open LeapsInBounds.Folding
namespace FoldCertificate
private abbrev Cell := Fin 3 × Fin 3
private abbrev Quad := Cell × Cell × Cell × Cell
private def edges : List Quad := [((0, 0), (1, 0), (0, 1), (1, 1)), ((0, 0), (1, 0), (0, 2), (1, 2)), ((0, 1), (1, 1), (0, 2), (1, 2)), ((1, 0), (2, 0), (1, 1), (2, 1)), ((1, 0), (2, 0), (1, 2), (2, 2)), ((1, 1), (2, 1), (1, 2), (2, 2)), ((0, 0), (0, 1), (1, 0), (1, 1)), ((0, 0), (0, 1), (2, 0), (2, 1)), ((0, 1), (0, 2), (1, 1), (1, 2)), ((0, 1), (0, 2), (2, 1), (2, 2)), ((1, 0), (1, 1), (2, 0), (2, 1)), ((1, 1), (1, 2), (2, 1), (2, 2))]
private def valid (e : Quad) : Prop :=
  let (a,b,c,d) := e
  (b.1.val = a.1.val+1 ∧ b.2=a.2 ∧ d.1.val=c.1.val+1 ∧ d.2=c.2 ∧ a.1.val%2=c.1.val%2) ∨
  (b.2.val = a.2.val+1 ∧ b.1=a.1 ∧ d.2.val=c.2.val+1 ∧ d.1=c.1 ∧ a.2.val%2=c.2.val%2)
private instance (e : Quad) : Decidable (valid e) := by unfold valid; infer_instance
private theorem admissible : ∀ e ∈ edges, valid e := by decide +kernel
private instance (a b c d : Nat) : Decidable (Cross a b c d) := by unfold Cross; infer_instance
private def prev (f : Nat → Nat) : Nat → List Nat
  | 0 => []
  | i+1 => f i :: prev f i
private theorem seen (f : Nat → Nat) (i j : Nat) (h : j < i) :
    (prev f i)[i-1-j]? = some (f j) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases eq : j=i
    · simp [eq,prev]
    · have off : i+1-1-j = (i-1-j)+1 := by omega
      rw [off]
      exact ih (by omega)

private def lists (ok : Nat → List Nat → Bool) : Nat → Nat → List Nat → List Nat → List (List Nat)
  | 0, _, hist, _ => [hist]
  | k+1, i, hist, avail => avail.flatMap fun x =>
    if ok i (x::hist) then lists ok k (i+1) (x::hist) (avail.erase x) else []
private def countAll (ok : Nat → List Nat → Bool) : Nat → Nat → List Nat → List Nat → Nat
  | 0, _, _, _ => 1
  | k+1, i, hist, avail => (avail.map fun x =>
    if ok i (x::hist) then countAll ok k (i+1) (x::hist) (avail.erase x) else 0).sum
private theorem sameCount (ok : Nat → List Nat → Bool) (k i : Nat) (hist avail : List Nat) :
    (lists ok k i hist avail).length = countAll ok k i hist avail := by
  induction k generalizing i hist avail with
  | zero => rfl
  | succ k ih =>
    simp only [lists,countAll,List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro a _
    split <;> simp [ih]
private theorem every (ok : Nat → List Nat → Bool) (f : Nat → Nat) (N : Nat)
    (test : ∀ i < N, ok i (prev f (i+1))=true)
    (inj : ∀ i < N, ∀ j < N, f i=f j → i=j)
    (k i : Nat) (len : i+k=N) (avail : List Nat) (remains : ∀ j, i ≤ j → j < N → f j ∈ avail) :
    prev f N ∈ lists ok k i (prev f i) avail := by
  induction k generalizing i avail with
  | zero => simpa [lists,←len]
  | succ k ih =>
    apply List.mem_flatMap.mpr
    refine ⟨f i,remains i le_rfl (by omega),?_⟩
    change prev f N ∈ (if ok i (prev f (i+1)) then _ else [])
    rw [if_pos (test i (by omega))]
    apply ih (i+1) (by omega) (avail.erase (f i))
    intro j h₁ h₂
    apply (List.mem_erase_of_ne ?_).mpr (remains j (by omega) h₂)
    · intro h
      have := inj j h₂ i (by omega) h
      omega


private def stages : List (List Quad) := [[], [], [], [], [((0,0),(1,0),(0,1),(1,1)), ((0,0),(0,1),(1,0),(1,1))], [((0,0),(1,0),(0,2),(1,2)), ((0,1),(1,1),(0,2),(1,2)), ((0,1),(0,2),(1,1),(1,2))], [], [((1,0),(2,0),(1,1),(2,1)), ((0,0),(0,1),(2,0),(2,1)), ((1,0),(1,1),(2,0),(2,1))], [((1,0),(2,0),(1,2),(2,2)), ((1,1),(2,1),(1,2),(2,2)), ((0,1),(0,2),(2,1),(2,2)), ((1,1),(1,2),(2,1),(2,2))]]
private def index (c : Cell) : Nat := (finProdFinEquiv c).val
private theorem named : ∀ i : Fin 9, ∀ e ∈ stages[i.val]?.getD [], valid e ∧
    index e.1 ≤ i.val ∧ index e.2.1 ≤ i.val ∧ index e.2.2.1 ≤ i.val ∧ index e.2.2.2 ≤ i.val := by decide +kernel
private def slow (i : Nat) (hist : List Nat) : Bool :=
  (stages[i]?.getD []).all fun e =>
    let atCell := fun c => (hist[i-index c]?).getD 0
    decide (¬Cross (atCell e.1) (atCell e.2.1) (atCell e.2.2.1) (atCell e.2.2.2))
private def good (i : Nat) (hist : List Nat) : Bool :=
  match i with
  | 0 => true
  | 1 => true
  | 2 => true
  | 3 => true
  | 4 => decide (¬ Cross (hist[4]?.getD 0) (hist[1]?.getD 0) (hist[3]?.getD 0) (hist[0]?.getD 0)) && (decide (¬ Cross (hist[4]?.getD 0) (hist[3]?.getD 0) (hist[1]?.getD 0) (hist[0]?.getD 0)) && (true))
  | 5 => decide (¬ Cross (hist[5]?.getD 0) (hist[2]?.getD 0) (hist[3]?.getD 0) (hist[0]?.getD 0)) && (decide (¬ Cross (hist[4]?.getD 0) (hist[1]?.getD 0) (hist[3]?.getD 0) (hist[0]?.getD 0)) && (decide (¬ Cross (hist[4]?.getD 0) (hist[3]?.getD 0) (hist[1]?.getD 0) (hist[0]?.getD 0)) && (true)))
  | 6 => true
  | 7 => decide (¬ Cross (hist[4]?.getD 0) (hist[1]?.getD 0) (hist[3]?.getD 0) (hist[0]?.getD 0)) && (decide (¬ Cross (hist[7]?.getD 0) (hist[6]?.getD 0) (hist[1]?.getD 0) (hist[0]?.getD 0)) && (decide (¬ Cross (hist[4]?.getD 0) (hist[3]?.getD 0) (hist[1]?.getD 0) (hist[0]?.getD 0)) && (true)))
  | 8 => decide (¬ Cross (hist[5]?.getD 0) (hist[2]?.getD 0) (hist[3]?.getD 0) (hist[0]?.getD 0)) && (decide (¬ Cross (hist[4]?.getD 0) (hist[1]?.getD 0) (hist[3]?.getD 0) (hist[0]?.getD 0)) && (decide (¬ Cross (hist[7]?.getD 0) (hist[6]?.getD 0) (hist[1]?.getD 0) (hist[0]?.getD 0)) && (decide (¬ Cross (hist[4]?.getD 0) (hist[3]?.getD 0) (hist[1]?.getD 0) (hist[0]?.getD 0)) && (true))))
  | _ => true
private theorem eqSlow (i : Fin 9) (h : List Nat) : good i.val h = slow i.val h := by
  fin_cases i <;> rfl
private theorem countP01 : countAll good 7 2 [1,0] [2,3,4,5,6,7,8] = 39 := by
  decide +kernel
private theorem countP02 : countAll good 7 2 [2,0] [1,3,4,5,6,7,8] = 12 := by
  decide +kernel
private theorem countP03 : countAll good 7 2 [3,0] [1,2,4,5,6,7,8] = 14 := by
  decide +kernel
private theorem countP04 : countAll good 7 2 [4,0] [1,2,3,5,6,7,8] = 11 := by
  decide +kernel
private theorem countP05 : countAll good 7 2 [5,0] [1,2,3,4,6,7,8] = 11 := by
  decide +kernel
private theorem countP06 : countAll good 7 2 [6,0] [1,2,3,4,5,7,8] = 14 := by
  decide +kernel
private theorem countP07 : countAll good 7 2 [7,0] [1,2,3,4,5,6,8] = 12 := by
  decide +kernel
private theorem countP08 : countAll good 7 2 [8,0] [1,2,3,4,5,6,7] = 39 := by
  decide +kernel
private theorem countP0 : countAll good 8 1 [0] [1,2,3,4,5,6,7,8] = 152 := by
  exact (congrArg₂ Nat.add countP01 (congrArg₂ Nat.add countP02 (congrArg₂ Nat.add countP03 (congrArg₂ Nat.add countP04 (congrArg₂ Nat.add countP05 (congrArg₂ Nat.add countP06 (congrArg₂ Nat.add countP07 (congrArg₂ Nat.add countP08 (rfl : (0:Nat)=0))))))))).trans (by decide)
private abbrev Stack := { f : Cell ≃ Fin (3*3) // IsFolding f }
private def lev (f : Stack) (i : Nat) : Nat :=
  (f.val (finProdFinEquiv.symm ⟨i%9,Nat.mod_lt _ (by decide)⟩)).val
private theorem levelAt (f : Stack) (c : Cell) : lev f (index c)=(f.val c).val := by
  unfold lev index
  simp only [Nat.mod_eq_of_lt (finProdFinEquiv c).isLt,Fin.eta,Equiv.symm_apply_apply]
private theorem permitted (f : Stack) (i : Nat) (hi : i < 9) : good i (prev (lev f) (i+1))=true := by
  rw [show good i (prev (lev f) (i+1))=slow i (prev (lev f) (i+1)) from eqSlow ⟨i,hi⟩ _]
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨ok,ha,hb,hc,hd⟩ := named ⟨i,hi⟩ e he
  obtain ⟨a,b,c,d⟩ := e
  have read (z : Cell) (hz : index z ≤ i) :
      ((prev (lev f) (i+1))[i-index z]?).getD 0=(f.val z).val := by
    have w := seen (lev f) (i+1) (index z) (by omega)
    simpa [levelAt] using congrArg (fun t : Option Nat => t.getD 0) w
  change decide (¬Cross _ _ _ _) = true
  simp only [read a ha,read b hb,read c hc,read d hd,decide_eq_true_eq]
  rcases ok with ⟨h₁,h₂,h₃,h₄,h₅⟩ | ⟨h₁,h₂,h₃,h₄,h₅⟩
  · exact f.property.1 a b c d h₁ h₂ h₃ h₄ h₅
  · exact f.property.2 a b c d h₁ h₂ h₃ h₄ h₅
private def center (f : Stack) : Fin 9 := f.val (finProdFinEquiv.symm 0)
private def rot (b : Fin 9) : Fin 9 ≃ Fin 9 where
  toFun x := x-b
  invFun y := y+b
  left_inv _ := sub_add_cancel ..
  right_inv _ := add_sub_cancel_right ..
private theorem crosses (b a c d e : Fin 9) : ¬Cross a c d e →
    ¬Cross (rot b a) (rot b c) (rot b d) (rot b e) := by
  revert a c d e
  fin_cases b <;> decide +kernel
private def normalized (f : Stack) : Stack := by
  refine ⟨f.val.trans (rot (center f)),?_,?_⟩
  · intro a b c d e₁ e₂ e₃ e₄ e₅
    exact crosses _ _ _ _ _ (f.property.1 a b c d e₁ e₂ e₃ e₄ e₅)
  · intro a b c d e₁ e₂ e₃ e₄ e₅
    exact crosses _ _ _ _ _ (f.property.2 a b c d e₁ e₂ e₃ e₄ e₅)
private theorem firstZero (f : Stack) : lev (normalized f) 0=0 := by
  change ((center f-center f : Fin 9)).val=0
  simp
private theorem levInj (f : Stack) {i j : Nat} (hi : i < 9) (hj : j < 9)
    (eq : lev f i=lev f j) : i=j := by
  simp only [lev,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at eq
  exact congrArg Fin.val (finProdFinEquiv.symm.injective (f.val.injective (Fin.ext eq)))
end FoldCertificate
open FoldCertificate
theorem Bounds.map_3_3 : Bounds.map_3_3.Statement := by
  let avail := (List.range 9).erase 0
  let out := lists good 8 1 [0] avail
  let encode (f : Stack) : Fin 9 × out.toFinset := by
    let g := normalized f
    refine ⟨center f,prev (lev g) 9,List.mem_toFinset.mpr ?_⟩
    have known : prev (lev g) 1=[0] := by simp [prev,g,firstZero]
    change prev (lev g) 9 ∈ lists good 8 1 [0] avail
    rw [←known]
    apply every good (lev g) 9 (permitted g) (fun i hi j hj => levInj g hi hj) 8 1 rfl avail
    intro j lower hj
    apply (List.mem_erase_of_ne ?_).mpr
    · exact List.mem_range.mpr (g.val _).isLt
    · intro eq
      have same : lev g j=lev g 0 := eq.trans (firstZero f).symm
      have := levInj g hj (by decide : 0 < 9) same
      omega
  have inject : Function.Injective encode := by
    intro f g h
    have base : center f=center g := congrArg Prod.fst h
    apply Subtype.ext
    apply Equiv.ext
    intro c
    have eq := congrArg (fun v : Fin 9 × out.toFinset => v.2.val[9-1-index c]?) h
    change (prev (lev (normalized f)) 9)[9-1-index c]?=(prev (lev (normalized g)) 9)[9-1-index c]? at eq
    have hidx : index c < 9 := (finProdFinEquiv c).isLt
    rw [seen _ _ _ hidx,seen _ _ _ hidx,levelAt,levelAt] at eq
    have same : (f.val c-center f : Fin 9)=g.val c-center g := Fin.ext (Option.some.inj eq)
    rw [base] at same
    exact sub_left_inj.mp same
  have upper := Nat.card_le_card_of_injective encode inject
  change Nat.card Stack ≤ 1368
  apply upper.trans
  have size : out.toFinset.card ≤ out.length := List.toFinset_card_le _
  rw [show out.length=countAll good 8 1 [0] avail from sameCount ..] at size
  have bnd := size.trans (Nat.le_of_eq countP0)
  have product : Nat.card (Fin 9 × out.toFinset) = 9*out.toFinset.card := by
    rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=Fin 9),Fintype.card_fin,Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [product]
  omega
