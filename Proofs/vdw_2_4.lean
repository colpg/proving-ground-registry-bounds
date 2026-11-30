import Bounds.Statements
import Mathlib.Tactic.FinCases
set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace ProgressionCertificate
private def past (c : Nat → Nat) : Nat → List Nat
  | 0 => []
  | i+1 => c i :: past c i

private theorem lookup_past (c : Nat → Nat) (i j : Nat) (h : j < i) :
    (past c i)[j]? = some (c (i-1-j)) := by
  induction i generalizing j with
  | zero => omega
  | succ i ih =>
    cases j with
    | zero => simp [past]
    | succ j =>
      simp only [past,List.getElem?_cons_succ]
      rw [ih j (by omega)]
      congr 2
      omega

private def bad (k i col : Nat) (xs : List Nat) : Bool :=
  (List.range (i+1)).any fun d => decide (0<d ∧ (k-1)*d ≤ i) &&
    (List.range (k-1)).all fun j => xs[((k-1)-j)*d-1]? == some col

private def tree (r k : Nat) : Nat → Nat → List Nat → Bool
  | 0, _, _ => true
  | t+1, i, xs => (List.range r).any fun col =>
    !(bad k i col xs) && tree r k t (i+1) (col::xs)

private theorem avoids (r k n : Nat) (hk : 1<k) (c : Nat → Fin r)
    (no : ¬ LeapsInBounds.VanDerWaerden.HasMonoAP r k n c)
    (i : Nat) (hi : i<n) : bad k i (c i).val (past (fun a => (c a).val) i) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [bad,List.any_eq_true, Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range, beq_iff_eq] at h
  obtain ⟨d,_,⟨hd,bound⟩,hm⟩ := h
  let a := i-(k-1)*d
  have endpt : a + (k-1)*d=i := Nat.sub_add_cancel bound
  have allc (j : Nat) (hj : j<k) : c (a+j*d) = c i := by
    by_cases he : j=k-1
    · simpa [he,endpt]
    · have hj' : j<k-1 := by omega
      have pos := Nat.mul_pos (show 0<k-1-j by omega) hd
      have split : ((k-1)-j)*d + j*d = (k-1)*d := by
        rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
      have e := hm j hj'
      rw [lookup_past _ _ _ (by omega)] at e
      apply Fin.ext
      have off : i-1-(((k-1)-j)*d-1)=a+j*d := by omega
      simpa [off] using e
  apply no
  refine ⟨a,d,hd,by omega,fun j hj => ?_⟩
  have h0 := allc 0 (by omega)
  simp at h0
  exact (allc j hj).trans h0.symm

private theorem realizes (r k n : Nat) (hk : 1<k) (c : Nat → Fin r)
    (no : ¬ LeapsInBounds.VanDerWaerden.HasMonoAP r k n c)
    (t i : Nat) (sz : t+i=n) :
    tree r k t i (past (fun a => (c a).val) i) = true := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [tree,List.any_eq_true,List.mem_range,Bool.and_eq_true]
    exact ⟨(c i).val,(c i).isLt,by simp [avoids r k n hk c no i (by omega)],ih (i+1) (by omega)⟩
end ProgressionCertificate

open ProgressionCertificate
private theorem divideSearch (k n i : Nat) (p : List Nat)
    (h : ∀ col : Fin 2, bad k i col.val p=false → tree 2 k n (i+1) (col.val::p)=false) :
    tree 2 k (n+1) i p=false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  simp only [tree,List.any_eq_true,List.mem_range,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨c,hc,hb,tail⟩ := ok
  have dead := h ⟨c,hc⟩ hb
  exact Bool.noConfusion (tail.symm.trans dead)
private theorem noLeaf000100 : tree 2 4 29 6 [0,0,1,0,0,0]=false := by
  decide +kernel
private theorem noLeaf000101 : tree 2 4 29 6 [1,0,1,0,0,0]=false := by
  decide +kernel
private theorem noLeaf00010 : tree 2 4 30 5 [0,1,0,0,0]=false := by
  apply divideSearch 4 29 5 [0,1,0,0,0]
  intro col allowed
  fin_cases col
  · exact noLeaf000100
  · exact noLeaf000101
private theorem noLeaf000110 : tree 2 4 29 6 [0,1,1,0,0,0]=false := by
  decide +kernel
private theorem noLeaf000111 : tree 2 4 29 6 [1,1,1,0,0,0]=false := by
  decide +kernel
private theorem noLeaf00011 : tree 2 4 30 5 [1,1,0,0,0]=false := by
  apply divideSearch 4 29 5 [1,1,0,0,0]
  intro col allowed
  fin_cases col
  · exact noLeaf000110
  · exact noLeaf000111
private theorem noLeaf0001 : tree 2 4 31 4 [1,0,0,0]=false := by
  apply divideSearch 4 30 4 [1,0,0,0]
  intro col allowed
  fin_cases col
  · exact noLeaf00010
  · exact noLeaf00011
private theorem noLeaf000 : tree 2 4 32 3 [0,0,0]=false := by
  apply divideSearch 4 31 3 [0,0,0]
  intro col allowed
  fin_cases col
  · exact False.elim ((by decide : bad 4 3 0 [0,0,0] ≠ false) allowed)
  · exact noLeaf0001
private theorem noLeaf001000 : tree 2 4 29 6 [0,0,0,1,0,0]=false := by
  decide +kernel
private theorem noLeaf001001 : tree 2 4 29 6 [1,0,0,1,0,0]=false := by
  decide +kernel
private theorem noLeaf00100 : tree 2 4 30 5 [0,0,1,0,0]=false := by
  apply divideSearch 4 29 5 [0,0,1,0,0]
  intro col allowed
  fin_cases col
  · exact noLeaf001000
  · exact noLeaf001001
private theorem noLeaf001010 : tree 2 4 29 6 [0,1,0,1,0,0]=false := by
  decide +kernel
private theorem noLeaf001011 : tree 2 4 29 6 [1,1,0,1,0,0]=false := by
  decide +kernel
private theorem noLeaf00101 : tree 2 4 30 5 [1,0,1,0,0]=false := by
  apply divideSearch 4 29 5 [1,0,1,0,0]
  intro col allowed
  fin_cases col
  · exact noLeaf001010
  · exact noLeaf001011
private theorem noLeaf0010 : tree 2 4 31 4 [0,1,0,0]=false := by
  apply divideSearch 4 30 4 [0,1,0,0]
  intro col allowed
  fin_cases col
  · exact noLeaf00100
  · exact noLeaf00101
private theorem noLeaf001100 : tree 2 4 29 6 [0,0,1,1,0,0]=false := by
  decide +kernel
private theorem noLeaf001101 : tree 2 4 29 6 [1,0,1,1,0,0]=false := by
  decide +kernel
private theorem noLeaf00110 : tree 2 4 30 5 [0,1,1,0,0]=false := by
  apply divideSearch 4 29 5 [0,1,1,0,0]
  intro col allowed
  fin_cases col
  · exact noLeaf001100
  · exact noLeaf001101
private theorem noLeaf001110 : tree 2 4 29 6 [0,1,1,1,0,0]=false := by
  decide +kernel
private theorem noLeaf00111 : tree 2 4 30 5 [1,1,1,0,0]=false := by
  apply divideSearch 4 29 5 [1,1,1,0,0]
  intro col allowed
  fin_cases col
  · exact noLeaf001110
  · exact False.elim ((by decide : bad 4 5 1 [1,1,1,0,0] ≠ false) allowed)
private theorem noLeaf0011 : tree 2 4 31 4 [1,1,0,0]=false := by
  apply divideSearch 4 30 4 [1,1,0,0]
  intro col allowed
  fin_cases col
  · exact noLeaf00110
  · exact noLeaf00111
private theorem noLeaf001 : tree 2 4 32 3 [1,0,0]=false := by
  apply divideSearch 4 31 3 [1,0,0]
  intro col allowed
  fin_cases col
  · exact noLeaf0010
  · exact noLeaf0011
private theorem noLeaf00 : tree 2 4 33 2 [0,0]=false := by
  apply divideSearch 4 32 2 [0,0]
  intro col allowed
  fin_cases col
  · exact noLeaf000
  · exact noLeaf001
private theorem noLeaf010001 : tree 2 4 29 6 [1,0,0,0,1,0]=false := by
  decide +kernel
private theorem noLeaf01000 : tree 2 4 30 5 [0,0,0,1,0]=false := by
  apply divideSearch 4 29 5 [0,0,0,1,0]
  intro col allowed
  fin_cases col
  · exact False.elim ((by decide : bad 4 5 0 [0,0,0,1,0] ≠ false) allowed)
  · exact noLeaf010001
private theorem noLeaf010010 : tree 2 4 29 6 [0,1,0,0,1,0]=false := by
  decide +kernel
private theorem noLeaf010011 : tree 2 4 29 6 [1,1,0,0,1,0]=false := by
  decide +kernel
private theorem noLeaf01001 : tree 2 4 30 5 [1,0,0,1,0]=false := by
  apply divideSearch 4 29 5 [1,0,0,1,0]
  intro col allowed
  fin_cases col
  · exact noLeaf010010
  · exact noLeaf010011
private theorem noLeaf0100 : tree 2 4 31 4 [0,0,1,0]=false := by
  apply divideSearch 4 30 4 [0,0,1,0]
  intro col allowed
  fin_cases col
  · exact noLeaf01000
  · exact noLeaf01001
private theorem noLeaf010100 : tree 2 4 29 6 [0,0,1,0,1,0]=false := by
  decide +kernel
private theorem noLeaf010101 : tree 2 4 29 6 [1,0,1,0,1,0]=false := by
  decide +kernel
private theorem noLeaf01010 : tree 2 4 30 5 [0,1,0,1,0]=false := by
  apply divideSearch 4 29 5 [0,1,0,1,0]
  intro col allowed
  fin_cases col
  · exact noLeaf010100
  · exact noLeaf010101
private theorem noLeaf010110 : tree 2 4 29 6 [0,1,1,0,1,0]=false := by
  decide +kernel
private theorem noLeaf010111 : tree 2 4 29 6 [1,1,1,0,1,0]=false := by
  decide +kernel
private theorem noLeaf01011 : tree 2 4 30 5 [1,1,0,1,0]=false := by
  apply divideSearch 4 29 5 [1,1,0,1,0]
  intro col allowed
  fin_cases col
  · exact noLeaf010110
  · exact noLeaf010111
private theorem noLeaf0101 : tree 2 4 31 4 [1,0,1,0]=false := by
  apply divideSearch 4 30 4 [1,0,1,0]
  intro col allowed
  fin_cases col
  · exact noLeaf01010
  · exact noLeaf01011
private theorem noLeaf010 : tree 2 4 32 3 [0,1,0]=false := by
  apply divideSearch 4 31 3 [0,1,0]
  intro col allowed
  fin_cases col
  · exact noLeaf0100
  · exact noLeaf0101
private theorem noLeaf011000 : tree 2 4 29 6 [0,0,0,1,1,0]=false := by
  decide +kernel
private theorem noLeaf011001 : tree 2 4 29 6 [1,0,0,1,1,0]=false := by
  decide +kernel
private theorem noLeaf01100 : tree 2 4 30 5 [0,0,1,1,0]=false := by
  apply divideSearch 4 29 5 [0,0,1,1,0]
  intro col allowed
  fin_cases col
  · exact noLeaf011000
  · exact noLeaf011001
private theorem noLeaf011010 : tree 2 4 29 6 [0,1,0,1,1,0]=false := by
  decide +kernel
private theorem noLeaf011011 : tree 2 4 29 6 [1,1,0,1,1,0]=false := by
  decide +kernel
private theorem noLeaf01101 : tree 2 4 30 5 [1,0,1,1,0]=false := by
  apply divideSearch 4 29 5 [1,0,1,1,0]
  intro col allowed
  fin_cases col
  · exact noLeaf011010
  · exact noLeaf011011
private theorem noLeaf0110 : tree 2 4 31 4 [0,1,1,0]=false := by
  apply divideSearch 4 30 4 [0,1,1,0]
  intro col allowed
  fin_cases col
  · exact noLeaf01100
  · exact noLeaf01101
private theorem noLeaf011100 : tree 2 4 29 6 [0,0,1,1,1,0]=false := by
  decide +kernel
private theorem noLeaf011101 : tree 2 4 29 6 [1,0,1,1,1,0]=false := by
  decide +kernel
private theorem noLeaf01110 : tree 2 4 30 5 [0,1,1,1,0]=false := by
  apply divideSearch 4 29 5 [0,1,1,1,0]
  intro col allowed
  fin_cases col
  · exact noLeaf011100
  · exact noLeaf011101
private theorem noLeaf0111 : tree 2 4 31 4 [1,1,1,0]=false := by
  apply divideSearch 4 30 4 [1,1,1,0]
  intro col allowed
  fin_cases col
  · exact noLeaf01110
  · exact False.elim ((by decide : bad 4 4 1 [1,1,1,0] ≠ false) allowed)
private theorem noLeaf011 : tree 2 4 32 3 [1,1,0]=false := by
  apply divideSearch 4 31 3 [1,1,0]
  intro col allowed
  fin_cases col
  · exact noLeaf0110
  · exact noLeaf0111
private theorem noLeaf01 : tree 2 4 33 2 [1,0]=false := by
  apply divideSearch 4 32 2 [1,0]
  intro col allowed
  fin_cases col
  · exact noLeaf010
  · exact noLeaf011
private theorem noLeaf0 : tree 2 4 34 1 [0]=false := by
  apply divideSearch 4 33 1 [0]
  intro col allowed
  fin_cases col
  · exact noLeaf00
  · exact noLeaf01
private theorem noLeaf100010 : tree 2 4 29 6 [0,1,0,0,0,1]=false := by
  decide +kernel
private theorem noLeaf100011 : tree 2 4 29 6 [1,1,0,0,0,1]=false := by
  decide +kernel
private theorem noLeaf10001 : tree 2 4 30 5 [1,0,0,0,1]=false := by
  apply divideSearch 4 29 5 [1,0,0,0,1]
  intro col allowed
  fin_cases col
  · exact noLeaf100010
  · exact noLeaf100011
private theorem noLeaf1000 : tree 2 4 31 4 [0,0,0,1]=false := by
  apply divideSearch 4 30 4 [0,0,0,1]
  intro col allowed
  fin_cases col
  · exact False.elim ((by decide : bad 4 4 0 [0,0,0,1] ≠ false) allowed)
  · exact noLeaf10001
private theorem noLeaf100100 : tree 2 4 29 6 [0,0,1,0,0,1]=false := by
  decide +kernel
private theorem noLeaf100101 : tree 2 4 29 6 [1,0,1,0,0,1]=false := by
  decide +kernel
private theorem noLeaf10010 : tree 2 4 30 5 [0,1,0,0,1]=false := by
  apply divideSearch 4 29 5 [0,1,0,0,1]
  intro col allowed
  fin_cases col
  · exact noLeaf100100
  · exact noLeaf100101
private theorem noLeaf100110 : tree 2 4 29 6 [0,1,1,0,0,1]=false := by
  decide +kernel
private theorem noLeaf100111 : tree 2 4 29 6 [1,1,1,0,0,1]=false := by
  decide +kernel
private theorem noLeaf10011 : tree 2 4 30 5 [1,1,0,0,1]=false := by
  apply divideSearch 4 29 5 [1,1,0,0,1]
  intro col allowed
  fin_cases col
  · exact noLeaf100110
  · exact noLeaf100111
private theorem noLeaf1001 : tree 2 4 31 4 [1,0,0,1]=false := by
  apply divideSearch 4 30 4 [1,0,0,1]
  intro col allowed
  fin_cases col
  · exact noLeaf10010
  · exact noLeaf10011
private theorem noLeaf100 : tree 2 4 32 3 [0,0,1]=false := by
  apply divideSearch 4 31 3 [0,0,1]
  intro col allowed
  fin_cases col
  · exact noLeaf1000
  · exact noLeaf1001
private theorem noLeaf101000 : tree 2 4 29 6 [0,0,0,1,0,1]=false := by
  decide +kernel
private theorem noLeaf101001 : tree 2 4 29 6 [1,0,0,1,0,1]=false := by
  decide +kernel
private theorem noLeaf10100 : tree 2 4 30 5 [0,0,1,0,1]=false := by
  apply divideSearch 4 29 5 [0,0,1,0,1]
  intro col allowed
  fin_cases col
  · exact noLeaf101000
  · exact noLeaf101001
private theorem noLeaf101010 : tree 2 4 29 6 [0,1,0,1,0,1]=false := by
  decide +kernel
private theorem noLeaf101011 : tree 2 4 29 6 [1,1,0,1,0,1]=false := by
  decide +kernel
private theorem noLeaf10101 : tree 2 4 30 5 [1,0,1,0,1]=false := by
  apply divideSearch 4 29 5 [1,0,1,0,1]
  intro col allowed
  fin_cases col
  · exact noLeaf101010
  · exact noLeaf101011
private theorem noLeaf1010 : tree 2 4 31 4 [0,1,0,1]=false := by
  apply divideSearch 4 30 4 [0,1,0,1]
  intro col allowed
  fin_cases col
  · exact noLeaf10100
  · exact noLeaf10101
private theorem noLeaf101100 : tree 2 4 29 6 [0,0,1,1,0,1]=false := by
  decide +kernel
private theorem noLeaf101101 : tree 2 4 29 6 [1,0,1,1,0,1]=false := by
  decide +kernel
private theorem noLeaf10110 : tree 2 4 30 5 [0,1,1,0,1]=false := by
  apply divideSearch 4 29 5 [0,1,1,0,1]
  intro col allowed
  fin_cases col
  · exact noLeaf101100
  · exact noLeaf101101
private theorem noLeaf101110 : tree 2 4 29 6 [0,1,1,1,0,1]=false := by
  decide +kernel
private theorem noLeaf10111 : tree 2 4 30 5 [1,1,1,0,1]=false := by
  apply divideSearch 4 29 5 [1,1,1,0,1]
  intro col allowed
  fin_cases col
  · exact noLeaf101110
  · exact False.elim ((by decide : bad 4 5 1 [1,1,1,0,1] ≠ false) allowed)
private theorem noLeaf1011 : tree 2 4 31 4 [1,1,0,1]=false := by
  apply divideSearch 4 30 4 [1,1,0,1]
  intro col allowed
  fin_cases col
  · exact noLeaf10110
  · exact noLeaf10111
private theorem noLeaf101 : tree 2 4 32 3 [1,0,1]=false := by
  apply divideSearch 4 31 3 [1,0,1]
  intro col allowed
  fin_cases col
  · exact noLeaf1010
  · exact noLeaf1011
private theorem noLeaf10 : tree 2 4 33 2 [0,1]=false := by
  apply divideSearch 4 32 2 [0,1]
  intro col allowed
  fin_cases col
  · exact noLeaf100
  · exact noLeaf101
private theorem noLeaf110001 : tree 2 4 29 6 [1,0,0,0,1,1]=false := by
  decide +kernel
private theorem noLeaf11000 : tree 2 4 30 5 [0,0,0,1,1]=false := by
  apply divideSearch 4 29 5 [0,0,0,1,1]
  intro col allowed
  fin_cases col
  · exact False.elim ((by decide : bad 4 5 0 [0,0,0,1,1] ≠ false) allowed)
  · exact noLeaf110001
private theorem noLeaf110010 : tree 2 4 29 6 [0,1,0,0,1,1]=false := by
  decide +kernel
private theorem noLeaf110011 : tree 2 4 29 6 [1,1,0,0,1,1]=false := by
  decide +kernel
private theorem noLeaf11001 : tree 2 4 30 5 [1,0,0,1,1]=false := by
  apply divideSearch 4 29 5 [1,0,0,1,1]
  intro col allowed
  fin_cases col
  · exact noLeaf110010
  · exact noLeaf110011
private theorem noLeaf1100 : tree 2 4 31 4 [0,0,1,1]=false := by
  apply divideSearch 4 30 4 [0,0,1,1]
  intro col allowed
  fin_cases col
  · exact noLeaf11000
  · exact noLeaf11001
private theorem noLeaf110100 : tree 2 4 29 6 [0,0,1,0,1,1]=false := by
  decide +kernel
private theorem noLeaf110101 : tree 2 4 29 6 [1,0,1,0,1,1]=false := by
  decide +kernel
private theorem noLeaf11010 : tree 2 4 30 5 [0,1,0,1,1]=false := by
  apply divideSearch 4 29 5 [0,1,0,1,1]
  intro col allowed
  fin_cases col
  · exact noLeaf110100
  · exact noLeaf110101
private theorem noLeaf110110 : tree 2 4 29 6 [0,1,1,0,1,1]=false := by
  decide +kernel
private theorem noLeaf110111 : tree 2 4 29 6 [1,1,1,0,1,1]=false := by
  decide +kernel
private theorem noLeaf11011 : tree 2 4 30 5 [1,1,0,1,1]=false := by
  apply divideSearch 4 29 5 [1,1,0,1,1]
  intro col allowed
  fin_cases col
  · exact noLeaf110110
  · exact noLeaf110111
private theorem noLeaf1101 : tree 2 4 31 4 [1,0,1,1]=false := by
  apply divideSearch 4 30 4 [1,0,1,1]
  intro col allowed
  fin_cases col
  · exact noLeaf11010
  · exact noLeaf11011
private theorem noLeaf110 : tree 2 4 32 3 [0,1,1]=false := by
  apply divideSearch 4 31 3 [0,1,1]
  intro col allowed
  fin_cases col
  · exact noLeaf1100
  · exact noLeaf1101
private theorem noLeaf111000 : tree 2 4 29 6 [0,0,0,1,1,1]=false := by
  decide +kernel
private theorem noLeaf111001 : tree 2 4 29 6 [1,0,0,1,1,1]=false := by
  decide +kernel
private theorem noLeaf11100 : tree 2 4 30 5 [0,0,1,1,1]=false := by
  apply divideSearch 4 29 5 [0,0,1,1,1]
  intro col allowed
  fin_cases col
  · exact noLeaf111000
  · exact noLeaf111001
private theorem noLeaf111010 : tree 2 4 29 6 [0,1,0,1,1,1]=false := by
  decide +kernel
private theorem noLeaf111011 : tree 2 4 29 6 [1,1,0,1,1,1]=false := by
  decide +kernel
private theorem noLeaf11101 : tree 2 4 30 5 [1,0,1,1,1]=false := by
  apply divideSearch 4 29 5 [1,0,1,1,1]
  intro col allowed
  fin_cases col
  · exact noLeaf111010
  · exact noLeaf111011
private theorem noLeaf1110 : tree 2 4 31 4 [0,1,1,1]=false := by
  apply divideSearch 4 30 4 [0,1,1,1]
  intro col allowed
  fin_cases col
  · exact noLeaf11100
  · exact noLeaf11101
private theorem noLeaf111 : tree 2 4 32 3 [1,1,1]=false := by
  apply divideSearch 4 31 3 [1,1,1]
  intro col allowed
  fin_cases col
  · exact noLeaf1110
  · exact False.elim ((by decide : bad 4 3 1 [1,1,1] ≠ false) allowed)
private theorem noLeaf11 : tree 2 4 33 2 [1,1]=false := by
  apply divideSearch 4 32 2 [1,1]
  intro col allowed
  fin_cases col
  · exact noLeaf110
  · exact noLeaf111
private theorem noLeaf1 : tree 2 4 34 1 [1]=false := by
  apply divideSearch 4 33 1 [1]
  intro col allowed
  fin_cases col
  · exact noLeaf10
  · exact noLeaf11
private theorem noLeaf : tree 2 4 35 0 []=false := by
  apply divideSearch 4 34 0 []
  intro col allowed
  fin_cases col
  · exact noLeaf0
  · exact noLeaf1
theorem Bounds.vdw_2_4 : Bounds.vdw_2_4.Statement := by
  intro c
  by_contra absent
  have e := realizes 2 4 35 (by decide) c absent 35 0 rfl
  change tree 2 4 35 0 [] = true at e
  rw [noLeaf] at e
  contradiction
