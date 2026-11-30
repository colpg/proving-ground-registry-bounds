import Bounds.Statements
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open LeapsInBounds.CapSet
namespace CapCertificate
private def search (third : Nat → Nat → Nat) : Nat → List Nat → List Nat → Bool
  | 0, _, _ => true
  | k+1, choices, hist =>
    decide (k+1 ≤ choices.length) && choices.any fun x =>
    search third k (choices.filter (fun y => decide (x<y) && hist.all (fun z => decide (third z x ≠ y)))) (x::hist)

private theorem realizes (third : Nat → Nat → Nat) (carrier : Nat → Prop)
    (cap : ∀ x, carrier x → ∀ y, carrier y → ∀ z, carrier z → x<y → y<z → third x y ≠ z)
    (xs : List Nat) (choices hist : List Nat)
    (sorted : xs.Pairwise (· < ·)) (avail : xs ⊆ choices)
    (member : ∀ x ∈ xs, carrier x) (previous : ∀ z ∈ hist, carrier z)
    (order : ∀ z ∈ hist, ∀ x ∈ xs, z<x) :
    search third xs.length choices hist = true := by
  induction xs generalizing hist choices with
  | nil => rfl
  | cons x xs ih =>
    have h := List.pairwise_cons.mp sorted
    have nd : (x::xs).Nodup := sorted.imp (fun a => Nat.ne_of_lt a)
    simp only [List.length_cons,search,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true]
    refine ⟨nd.length_le_of_subset avail,x,avail (by simp),?_⟩
    apply ih _ _ h.2
    · intro y hy
      apply List.mem_filter.mpr
      refine ⟨avail (by simp [hy]),?_⟩
      simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
      exact ⟨h.1 y hy,fun z hz => cap z (previous z hz) x (member x (by simp)) y
        (member y (by simp [hy])) (order z hz x (by simp)) (h.1 y hy)⟩
    · exact fun y hy => member y (by simp [hy])
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact member _ (by simp)
      · exact previous z hz
    · intro z hz y hy
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h.1 y hy
      · exact order z hz y (by simp [hy])

private abbrev Pt := Fin 3 → ZMod 3
private def num (v : Pt) : Nat := 1*(v 0).val+3*(v 1).val+9*(v 2).val
private def third (x y : Nat) := ((0x1ac66929deb6418e2004a3245f05a54e63719d4a74adae63a00110c857c22952d8d767589d256bd4e830440214708bd4b4b5cca4a77adb58c880128c8831d695398d8be129d2b6be33a00443214c74254b635cf8467495af5ceb011008519d0652d2d732117deb6d633494ca3220c71002e6362f82d2aadaf8cea53a0c8531d000898d73e114a976bd73ac4e922146741822035cc845ea5a5063880128c917c1695398dd633494ef5b18e800443215f08a54b635d8cea53a56d73a0c1100851c22f52d2d7333ac4e92b5ea2004a3220c75a54e6362f85253bd6dac640110c8531d0952d8d73e1194e95b5f19d0440214674194b4b5cc845f3a4ad7ae75828c8831c400b98d8be0b4aaf5b6b19a4a63214c740022635cf8452a5d6d7c67529d08519d060880d732117a969b5eb9d6274945f05a54e63758cd253bd6c831c40094647c22952d8d7633a94e95b5cc740022190b08bd4b4b5ccceb13a4ad7a9d060880428d695398d8be1494ef5b6b1910025191063a54b635cf84653a56d7c674008864298e852d2d732117ce92b5eb9d6022010a33a0ce6362f82d2abd6dac669299464418e20058d73e114a975b5f19d4a74190a63a001135cc845ea5a6d7ae7589d24428ce830440 : Nat) >>> (5*(27*x+y))) &&& 31
private theorem bounds : ∀ x : Pt, num x < 27 := by decide +kernel
private theorem inj : ∀ x y : Pt, num x = num y → x=y := by decide +kernel
private theorem pairCode : ∀ x y : Pt, third (num x) (num y) = num (-(x+y)) := by decide +kernel
private theorem completion (x y z : Pt) (h : third (num x) (num y)=num z) : x+y+z=0 := by
  rw [pairCode] at h
  have hz := inj _ _ h
  rw [←hz,add_neg_cancel]
private theorem splitPoints (k : Nat) (choices hist : List Nat)
    (children : ∀ i : Fin choices.length, let x := choices[i.val]
      search third k (choices.filter (fun y => decide (x < y) && hist.all (fun z => decide (third z x ≠ y)))) (x::hist)=false) :
    search third (k+1) choices hist=false := by
  apply Bool.eq_false_iff.mpr
  intro live
  simp only [search,Bool.and_eq_true,List.any_eq_true] at live
  obtain ⟨_,x,hx,tail⟩ := live
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hx
  subst x
  exact Bool.noConfusion (tail.symm.trans (children ⟨j,hj⟩))
private theorem allBranches_0_0 : search third 8 [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [1,0]=false := by
  decide +kernel
private theorem allBranches_0_1 : search third 8 [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [2,0]=false := by
  decide +kernel
private theorem allBranches_0_2 : search third 8 [4,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [3,0]=false := by
  decide +kernel
private theorem allBranches_0_3 : search third 8 [5,6,7,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [4,0]=false := by
  decide +kernel
private theorem allBranches_0_4 : search third 8 [6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [5,0]=false := by
  decide +kernel
private theorem allBranches_0_5 : search third 8 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [6,0]=false := by
  decide +kernel
private theorem allBranches_0_6 : search third 8 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [7,0]=false := by
  decide +kernel
private theorem allBranches_0_7 : search third 8 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [8,0]=false := by
  decide +kernel
private theorem allBranches_0_8 : search third 8 [10,11,12,13,14,15,16,17,19,20,21,22,23,24,25,26] [9,0]=false := by
  decide +kernel
private theorem allBranches_0_9 : search third 8 [11,12,13,14,15,16,17,18,19,21,22,23,24,25,26] [10,0]=false := by
  decide +kernel
private theorem allBranches_0_10 : search third 8 [12,13,14,15,16,17,18,20,21,22,23,24,25,26] [11,0]=false := by
  decide +kernel
private theorem allBranches_0_11 : search third 8 [13,14,15,16,17,18,19,20,21,22,23,25,26] [12,0]=false := by
  decide +kernel
private theorem allBranches_0_12 : search third 8 [14,15,16,17,18,19,20,21,22,23,24,25] [13,0]=false := by
  decide +kernel
private theorem allBranches_0_13 : search third 8 [15,16,17,18,19,20,21,22,23,24,26] [14,0]=false := by
  decide +kernel
private theorem allBranches_0_14 : search third 8 [16,17,18,19,20,22,23,24,25,26] [15,0]=false := by
  decide +kernel
private theorem allBranches_0_15 : search third 8 [17,18,19,20,21,22,24,25,26] [16,0]=false := by
  decide +kernel
private theorem allBranches_0_16 : search third 8 [18,19,20,21,23,24,25,26] [17,0]=false := by
  decide +kernel
private theorem allBranches_0_17 : search third 8 [19,20,21,22,23,24,25,26] [18,0]=false := by
  decide +kernel
private theorem allBranches_0_18 : search third 8 [20,21,22,23,24,25,26] [19,0]=false := by
  decide +kernel
private theorem allBranches_0_19 : search third 8 [21,22,23,24,25,26] [20,0]=false := by
  decide +kernel
private theorem allBranches_0_20 : search third 8 [22,23,24,25,26] [21,0]=false := by
  decide +kernel
private theorem allBranches_0_21 : search third 8 [23,24,25,26] [22,0]=false := by
  decide +kernel
private theorem allBranches_0_22 : search third 8 [24,25,26] [23,0]=false := by
  decide +kernel
private theorem allBranches_0_23 : search third 8 [25,26] [24,0]=false := by
  decide +kernel
private theorem allBranches_0_24 : search third 8 [26] [25,0]=false := by
  decide +kernel
private theorem allBranches_0_25 : search third 8 [] [26,0]=false := by
  decide +kernel
private theorem allBranches_0 : search third 9 [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [0]=false := by
  apply splitPoints 8 [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [0]
  intro i
  fin_cases i
  · exact allBranches_0_0
  · exact allBranches_0_1
  · exact allBranches_0_2
  · exact allBranches_0_3
  · exact allBranches_0_4
  · exact allBranches_0_5
  · exact allBranches_0_6
  · exact allBranches_0_7
  · exact allBranches_0_8
  · exact allBranches_0_9
  · exact allBranches_0_10
  · exact allBranches_0_11
  · exact allBranches_0_12
  · exact allBranches_0_13
  · exact allBranches_0_14
  · exact allBranches_0_15
  · exact allBranches_0_16
  · exact allBranches_0_17
  · exact allBranches_0_18
  · exact allBranches_0_19
  · exact allBranches_0_20
  · exact allBranches_0_21
  · exact allBranches_0_22
  · exact allBranches_0_23
  · exact allBranches_0_24
  · exact allBranches_0_25
private theorem allBranches_1_0 : search third 8 [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [2,1]=false := by
  decide +kernel
private theorem allBranches_1_1 : search third 8 [4,5,6,7,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [3,1]=false := by
  decide +kernel
private theorem allBranches_1_2 : search third 8 [5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [4,1]=false := by
  decide +kernel
private theorem allBranches_1_3 : search third 8 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [5,1]=false := by
  decide +kernel
private theorem allBranches_1_4 : search third 8 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [6,1]=false := by
  decide +kernel
private theorem allBranches_1_5 : search third 8 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [7,1]=false := by
  decide +kernel
private theorem allBranches_1_6 : search third 8 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [8,1]=false := by
  decide +kernel
private theorem allBranches_1_7 : search third 8 [10,11,12,13,14,15,16,17,18,19,21,22,23,24,25,26] [9,1]=false := by
  decide +kernel
private theorem allBranches_1_8 : search third 8 [11,12,13,14,15,16,17,18,20,21,22,23,24,25,26] [10,1]=false := by
  decide +kernel
private theorem allBranches_1_9 : search third 8 [12,13,14,15,16,17,19,20,21,22,23,24,25,26] [11,1]=false := by
  decide +kernel
private theorem allBranches_1_10 : search third 8 [13,14,15,16,17,18,19,20,21,22,23,24,25] [12,1]=false := by
  decide +kernel
private theorem allBranches_1_11 : search third 8 [14,15,16,17,18,19,20,21,22,23,24,26] [13,1]=false := by
  decide +kernel
private theorem allBranches_1_12 : search third 8 [15,16,17,18,19,20,21,22,23,25,26] [14,1]=false := by
  decide +kernel
private theorem allBranches_1_13 : search third 8 [16,17,18,19,20,21,22,24,25,26] [15,1]=false := by
  decide +kernel
private theorem allBranches_1_14 : search third 8 [17,18,19,20,21,23,24,25,26] [16,1]=false := by
  decide +kernel
private theorem allBranches_1_15 : search third 8 [18,19,20,22,23,24,25,26] [17,1]=false := by
  decide +kernel
private theorem allBranches_1_16 : search third 8 [19,20,21,22,23,24,25,26] [18,1]=false := by
  decide +kernel
private theorem allBranches_1_17 : search third 8 [20,21,22,23,24,25,26] [19,1]=false := by
  decide +kernel
private theorem allBranches_1_18 : search third 8 [21,22,23,24,25,26] [20,1]=false := by
  decide +kernel
private theorem allBranches_1_19 : search third 8 [22,23,24,25,26] [21,1]=false := by
  decide +kernel
private theorem allBranches_1_20 : search third 8 [23,24,25,26] [22,1]=false := by
  decide +kernel
private theorem allBranches_1_21 : search third 8 [24,25,26] [23,1]=false := by
  decide +kernel
private theorem allBranches_1_22 : search third 8 [25,26] [24,1]=false := by
  decide +kernel
private theorem allBranches_1_23 : search third 8 [26] [25,1]=false := by
  decide +kernel
private theorem allBranches_1_24 : search third 8 [] [26,1]=false := by
  decide +kernel
private theorem allBranches_1 : search third 9 [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [1]=false := by
  apply splitPoints 8 [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [1]
  intro i
  fin_cases i
  · exact allBranches_1_0
  · exact allBranches_1_1
  · exact allBranches_1_2
  · exact allBranches_1_3
  · exact allBranches_1_4
  · exact allBranches_1_5
  · exact allBranches_1_6
  · exact allBranches_1_7
  · exact allBranches_1_8
  · exact allBranches_1_9
  · exact allBranches_1_10
  · exact allBranches_1_11
  · exact allBranches_1_12
  · exact allBranches_1_13
  · exact allBranches_1_14
  · exact allBranches_1_15
  · exact allBranches_1_16
  · exact allBranches_1_17
  · exact allBranches_1_18
  · exact allBranches_1_19
  · exact allBranches_1_20
  · exact allBranches_1_21
  · exact allBranches_1_22
  · exact allBranches_1_23
  · exact allBranches_1_24
private theorem allBranches_2_0 : search third 8 [4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [3,2]=false := by
  decide +kernel
private theorem allBranches_2_1 : search third 8 [5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [4,2]=false := by
  decide +kernel
private theorem allBranches_2_2 : search third 8 [6,7,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [5,2]=false := by
  decide +kernel
private theorem allBranches_2_3 : search third 8 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [6,2]=false := by
  decide +kernel
private theorem allBranches_2_4 : search third 8 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [7,2]=false := by
  decide +kernel
private theorem allBranches_2_5 : search third 8 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [8,2]=false := by
  decide +kernel
private theorem allBranches_2_6 : search third 8 [10,11,12,13,14,15,16,17,18,20,21,22,23,24,25,26] [9,2]=false := by
  decide +kernel
private theorem allBranches_2_7 : search third 8 [11,12,13,14,15,16,17,19,20,21,22,23,24,25,26] [10,2]=false := by
  decide +kernel
private theorem allBranches_2_8 : search third 8 [12,13,14,15,16,17,18,19,21,22,23,24,25,26] [11,2]=false := by
  decide +kernel
private theorem allBranches_2_9 : search third 8 [13,14,15,16,17,18,19,20,21,22,23,24,26] [12,2]=false := by
  decide +kernel
private theorem allBranches_2_10 : search third 8 [14,15,16,17,18,19,20,21,22,23,25,26] [13,2]=false := by
  decide +kernel
private theorem allBranches_2_11 : search third 8 [15,16,17,18,19,20,21,22,23,24,25] [14,2]=false := by
  decide +kernel
private theorem allBranches_2_12 : search third 8 [16,17,18,19,20,21,23,24,25,26] [15,2]=false := by
  decide +kernel
private theorem allBranches_2_13 : search third 8 [17,18,19,20,22,23,24,25,26] [16,2]=false := by
  decide +kernel
private theorem allBranches_2_14 : search third 8 [18,19,20,21,22,24,25,26] [17,2]=false := by
  decide +kernel
private theorem allBranches_2_15 : search third 8 [19,20,21,22,23,24,25,26] [18,2]=false := by
  decide +kernel
private theorem allBranches_2_16 : search third 8 [20,21,22,23,24,25,26] [19,2]=false := by
  decide +kernel
private theorem allBranches_2_17 : search third 8 [21,22,23,24,25,26] [20,2]=false := by
  decide +kernel
private theorem allBranches_2_18 : search third 8 [22,23,24,25,26] [21,2]=false := by
  decide +kernel
private theorem allBranches_2_19 : search third 8 [23,24,25,26] [22,2]=false := by
  decide +kernel
private theorem allBranches_2_20 : search third 8 [24,25,26] [23,2]=false := by
  decide +kernel
private theorem allBranches_2_21 : search third 8 [25,26] [24,2]=false := by
  decide +kernel
private theorem allBranches_2_22 : search third 8 [26] [25,2]=false := by
  decide +kernel
private theorem allBranches_2_23 : search third 8 [] [26,2]=false := by
  decide +kernel
private theorem allBranches_2 : search third 9 [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [2]=false := by
  apply splitPoints 8 [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [2]
  intro i
  fin_cases i
  · exact allBranches_2_0
  · exact allBranches_2_1
  · exact allBranches_2_2
  · exact allBranches_2_3
  · exact allBranches_2_4
  · exact allBranches_2_5
  · exact allBranches_2_6
  · exact allBranches_2_7
  · exact allBranches_2_8
  · exact allBranches_2_9
  · exact allBranches_2_10
  · exact allBranches_2_11
  · exact allBranches_2_12
  · exact allBranches_2_13
  · exact allBranches_2_14
  · exact allBranches_2_15
  · exact allBranches_2_16
  · exact allBranches_2_17
  · exact allBranches_2_18
  · exact allBranches_2_19
  · exact allBranches_2_20
  · exact allBranches_2_21
  · exact allBranches_2_22
  · exact allBranches_2_23
private theorem allBranches_3_0 : search third 8 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [4,3]=false := by
  decide +kernel
private theorem allBranches_3_1 : search third 8 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [5,3]=false := by
  decide +kernel
private theorem allBranches_3_2 : search third 8 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [6,3]=false := by
  decide +kernel
private theorem allBranches_3_3 : search third 8 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [7,3]=false := by
  decide +kernel
private theorem allBranches_3_4 : search third 8 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [8,3]=false := by
  decide +kernel
private theorem allBranches_3_5 : search third 8 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26] [9,3]=false := by
  decide +kernel
private theorem allBranches_3_6 : search third 8 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25] [10,3]=false := by
  decide +kernel
private theorem allBranches_3_7 : search third 8 [12,13,14,15,16,17,18,19,20,21,22,23,24,26] [11,3]=false := by
  decide +kernel
private theorem allBranches_3_8 : search third 8 [13,14,15,16,17,18,19,20,22,23,24,25,26] [12,3]=false := by
  decide +kernel
private theorem allBranches_3_9 : search third 8 [14,15,16,17,18,19,20,21,22,24,25,26] [13,3]=false := by
  decide +kernel
private theorem allBranches_3_10 : search third 8 [15,16,17,18,19,20,21,23,24,25,26] [14,3]=false := by
  decide +kernel
private theorem allBranches_3_11 : search third 8 [16,17,19,20,21,22,23,24,25,26] [15,3]=false := by
  decide +kernel
private theorem allBranches_3_12 : search third 8 [17,18,19,21,22,23,24,25,26] [16,3]=false := by
  decide +kernel
private theorem allBranches_3_13 : search third 8 [18,20,21,22,23,24,25,26] [17,3]=false := by
  decide +kernel
private theorem allBranches_3_14 : search third 8 [19,20,21,22,23,24,25,26] [18,3]=false := by
  decide +kernel
private theorem allBranches_3_15 : search third 8 [20,21,22,23,24,25,26] [19,3]=false := by
  decide +kernel
private theorem allBranches_3_16 : search third 8 [21,22,23,24,25,26] [20,3]=false := by
  decide +kernel
private theorem allBranches_3_17 : search third 8 [22,23,24,25,26] [21,3]=false := by
  decide +kernel
private theorem allBranches_3_18 : search third 8 [23,24,25,26] [22,3]=false := by
  decide +kernel
private theorem allBranches_3_19 : search third 8 [24,25,26] [23,3]=false := by
  decide +kernel
private theorem allBranches_3_20 : search third 8 [25,26] [24,3]=false := by
  decide +kernel
private theorem allBranches_3_21 : search third 8 [26] [25,3]=false := by
  decide +kernel
private theorem allBranches_3_22 : search third 8 [] [26,3]=false := by
  decide +kernel
private theorem allBranches_3 : search third 9 [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [3]=false := by
  apply splitPoints 8 [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [3]
  intro i
  fin_cases i
  · exact allBranches_3_0
  · exact allBranches_3_1
  · exact allBranches_3_2
  · exact allBranches_3_3
  · exact allBranches_3_4
  · exact allBranches_3_5
  · exact allBranches_3_6
  · exact allBranches_3_7
  · exact allBranches_3_8
  · exact allBranches_3_9
  · exact allBranches_3_10
  · exact allBranches_3_11
  · exact allBranches_3_12
  · exact allBranches_3_13
  · exact allBranches_3_14
  · exact allBranches_3_15
  · exact allBranches_3_16
  · exact allBranches_3_17
  · exact allBranches_3_18
  · exact allBranches_3_19
  · exact allBranches_3_20
  · exact allBranches_3_21
  · exact allBranches_3_22
private theorem allBranches_4_0 : search third 8 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [5,4]=false := by
  decide +kernel
private theorem allBranches_4_1 : search third 8 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [6,4]=false := by
  decide +kernel
private theorem allBranches_4_2 : search third 8 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [7,4]=false := by
  decide +kernel
private theorem allBranches_4_3 : search third 8 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [8,4]=false := by
  decide +kernel
private theorem allBranches_4_4 : search third 8 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25] [9,4]=false := by
  decide +kernel
private theorem allBranches_4_5 : search third 8 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,26] [10,4]=false := by
  decide +kernel
private theorem allBranches_4_6 : search third 8 [12,13,14,15,16,17,18,19,20,21,22,23,25,26] [11,4]=false := by
  decide +kernel
private theorem allBranches_4_7 : search third 8 [13,14,15,16,17,18,19,20,21,22,24,25,26] [12,4]=false := by
  decide +kernel
private theorem allBranches_4_8 : search third 8 [14,15,16,17,18,19,20,21,23,24,25,26] [13,4]=false := by
  decide +kernel
private theorem allBranches_4_9 : search third 8 [15,16,17,18,19,20,22,23,24,25,26] [14,4]=false := by
  decide +kernel
private theorem allBranches_4_10 : search third 8 [16,17,18,19,21,22,23,24,25,26] [15,4]=false := by
  decide +kernel
private theorem allBranches_4_11 : search third 8 [17,18,20,21,22,23,24,25,26] [16,4]=false := by
  decide +kernel
private theorem allBranches_4_12 : search third 8 [19,20,21,22,23,24,25,26] [17,4]=false := by
  decide +kernel
private theorem allBranches_4_13 : search third 8 [19,20,21,22,23,24,25,26] [18,4]=false := by
  decide +kernel
private theorem allBranches_4_14 : search third 8 [20,21,22,23,24,25,26] [19,4]=false := by
  decide +kernel
private theorem allBranches_4_15 : search third 8 [21,22,23,24,25,26] [20,4]=false := by
  decide +kernel
private theorem allBranches_4_16 : search third 8 [22,23,24,25,26] [21,4]=false := by
  decide +kernel
private theorem allBranches_4_17 : search third 8 [23,24,25,26] [22,4]=false := by
  decide +kernel
private theorem allBranches_4_18 : search third 8 [24,25,26] [23,4]=false := by
  decide +kernel
private theorem allBranches_4_19 : search third 8 [25,26] [24,4]=false := by
  decide +kernel
private theorem allBranches_4_20 : search third 8 [26] [25,4]=false := by
  decide +kernel
private theorem allBranches_4_21 : search third 8 [] [26,4]=false := by
  decide +kernel
private theorem allBranches_4 : search third 9 [5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [4]=false := by
  apply splitPoints 8 [5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [4]
  intro i
  fin_cases i
  · exact allBranches_4_0
  · exact allBranches_4_1
  · exact allBranches_4_2
  · exact allBranches_4_3
  · exact allBranches_4_4
  · exact allBranches_4_5
  · exact allBranches_4_6
  · exact allBranches_4_7
  · exact allBranches_4_8
  · exact allBranches_4_9
  · exact allBranches_4_10
  · exact allBranches_4_11
  · exact allBranches_4_12
  · exact allBranches_4_13
  · exact allBranches_4_14
  · exact allBranches_4_15
  · exact allBranches_4_16
  · exact allBranches_4_17
  · exact allBranches_4_18
  · exact allBranches_4_19
  · exact allBranches_4_20
  · exact allBranches_4_21
private theorem allBranches_5_0 : search third 8 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [6,5]=false := by
  decide +kernel
private theorem allBranches_5_1 : search third 8 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [7,5]=false := by
  decide +kernel
private theorem allBranches_5_2 : search third 8 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [8,5]=false := by
  decide +kernel
private theorem allBranches_5_3 : search third 8 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26] [9,5]=false := by
  decide +kernel
private theorem allBranches_5_4 : search third 8 [11,12,13,14,15,16,17,18,19,20,21,22,23,25,26] [10,5]=false := by
  decide +kernel
private theorem allBranches_5_5 : search third 8 [12,13,14,15,16,17,18,19,20,21,22,23,24,25] [11,5]=false := by
  decide +kernel
private theorem allBranches_5_6 : search third 8 [13,14,15,16,17,18,19,20,21,23,24,25,26] [12,5]=false := by
  decide +kernel
private theorem allBranches_5_7 : search third 8 [14,15,16,17,18,19,20,22,23,24,25,26] [13,5]=false := by
  decide +kernel
private theorem allBranches_5_8 : search third 8 [15,16,17,18,19,20,21,22,24,25,26] [14,5]=false := by
  decide +kernel
private theorem allBranches_5_9 : search third 8 [16,17,18,20,21,22,23,24,25,26] [15,5]=false := by
  decide +kernel
private theorem allBranches_5_10 : search third 8 [17,19,20,21,22,23,24,25,26] [16,5]=false := by
  decide +kernel
private theorem allBranches_5_11 : search third 8 [18,19,21,22,23,24,25,26] [17,5]=false := by
  decide +kernel
private theorem allBranches_5_12 : search third 8 [19,20,21,22,23,24,25,26] [18,5]=false := by
  decide +kernel
private theorem allBranches_5_13 : search third 8 [20,21,22,23,24,25,26] [19,5]=false := by
  decide +kernel
private theorem allBranches_5_14 : search third 8 [21,22,23,24,25,26] [20,5]=false := by
  decide +kernel
private theorem allBranches_5_15 : search third 8 [22,23,24,25,26] [21,5]=false := by
  decide +kernel
private theorem allBranches_5_16 : search third 8 [23,24,25,26] [22,5]=false := by
  decide +kernel
private theorem allBranches_5_17 : search third 8 [24,25,26] [23,5]=false := by
  decide +kernel
private theorem allBranches_5_18 : search third 8 [25,26] [24,5]=false := by
  decide +kernel
private theorem allBranches_5_19 : search third 8 [26] [25,5]=false := by
  decide +kernel
private theorem allBranches_5_20 : search third 8 [] [26,5]=false := by
  decide +kernel
private theorem allBranches_5 : search third 9 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [5]=false := by
  apply splitPoints 8 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [5]
  intro i
  fin_cases i
  · exact allBranches_5_0
  · exact allBranches_5_1
  · exact allBranches_5_2
  · exact allBranches_5_3
  · exact allBranches_5_4
  · exact allBranches_5_5
  · exact allBranches_5_6
  · exact allBranches_5_7
  · exact allBranches_5_8
  · exact allBranches_5_9
  · exact allBranches_5_10
  · exact allBranches_5_11
  · exact allBranches_5_12
  · exact allBranches_5_13
  · exact allBranches_5_14
  · exact allBranches_5_15
  · exact allBranches_5_16
  · exact allBranches_5_17
  · exact allBranches_5_18
  · exact allBranches_5_19
  · exact allBranches_5_20
private theorem allBranches_6_0 : search third 8 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [7,6]=false := by
  decide +kernel
private theorem allBranches_6_1 : search third 8 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [8,6]=false := by
  decide +kernel
private theorem allBranches_6_2 : search third 8 [10,11,12,13,14,15,16,17,18,19,20,22,23,24,25,26] [9,6]=false := by
  decide +kernel
private theorem allBranches_6_3 : search third 8 [11,12,13,14,15,16,17,18,19,20,21,22,24,25,26] [10,6]=false := by
  decide +kernel
private theorem allBranches_6_4 : search third 8 [12,13,14,15,16,17,18,19,20,21,23,24,25,26] [11,6]=false := by
  decide +kernel
private theorem allBranches_6_5 : search third 8 [13,14,15,16,17,19,20,21,22,23,24,25,26] [12,6]=false := by
  decide +kernel
private theorem allBranches_6_6 : search third 8 [14,15,16,17,18,19,21,22,23,24,25,26] [13,6]=false := by
  decide +kernel
private theorem allBranches_6_7 : search third 8 [15,16,17,18,20,21,22,23,24,25,26] [14,6]=false := by
  decide +kernel
private theorem allBranches_6_8 : search third 8 [16,17,18,19,20,21,22,23,25,26] [15,6]=false := by
  decide +kernel
private theorem allBranches_6_9 : search third 8 [17,18,19,20,21,22,23,24,25] [16,6]=false := by
  decide +kernel
private theorem allBranches_6_10 : search third 8 [18,19,20,21,22,23,24,26] [17,6]=false := by
  decide +kernel
private theorem allBranches_6_11 : search third 8 [19,20,21,22,23,24,25,26] [18,6]=false := by
  decide +kernel
private theorem allBranches_6_12 : search third 8 [20,21,22,23,24,25,26] [19,6]=false := by
  decide +kernel
private theorem allBranches_6_13 : search third 8 [21,22,23,24,25,26] [20,6]=false := by
  decide +kernel
private theorem allBranches_6_14 : search third 8 [22,23,24,25,26] [21,6]=false := by
  decide +kernel
private theorem allBranches_6_15 : search third 8 [23,24,25,26] [22,6]=false := by
  decide +kernel
private theorem allBranches_6_16 : search third 8 [24,25,26] [23,6]=false := by
  decide +kernel
private theorem allBranches_6_17 : search third 8 [25,26] [24,6]=false := by
  decide +kernel
private theorem allBranches_6_18 : search third 8 [26] [25,6]=false := by
  decide +kernel
private theorem allBranches_6_19 : search third 8 [] [26,6]=false := by
  decide +kernel
private theorem allBranches_6 : search third 9 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [6]=false := by
  apply splitPoints 8 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [6]
  intro i
  fin_cases i
  · exact allBranches_6_0
  · exact allBranches_6_1
  · exact allBranches_6_2
  · exact allBranches_6_3
  · exact allBranches_6_4
  · exact allBranches_6_5
  · exact allBranches_6_6
  · exact allBranches_6_7
  · exact allBranches_6_8
  · exact allBranches_6_9
  · exact allBranches_6_10
  · exact allBranches_6_11
  · exact allBranches_6_12
  · exact allBranches_6_13
  · exact allBranches_6_14
  · exact allBranches_6_15
  · exact allBranches_6_16
  · exact allBranches_6_17
  · exact allBranches_6_18
  · exact allBranches_6_19
private theorem allBranches_7_0 : search third 8 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [8,7]=false := by
  decide +kernel
private theorem allBranches_7_1 : search third 8 [10,11,12,13,14,15,16,17,18,19,20,21,22,24,25,26] [9,7]=false := by
  decide +kernel
private theorem allBranches_7_2 : search third 8 [11,12,13,14,15,16,17,18,19,20,21,23,24,25,26] [10,7]=false := by
  decide +kernel
private theorem allBranches_7_3 : search third 8 [12,13,14,15,16,17,18,19,20,22,23,24,25,26] [11,7]=false := by
  decide +kernel
private theorem allBranches_7_4 : search third 8 [13,14,15,16,17,18,19,21,22,23,24,25,26] [12,7]=false := by
  decide +kernel
private theorem allBranches_7_5 : search third 8 [14,15,16,17,18,20,21,22,23,24,25,26] [13,7]=false := by
  decide +kernel
private theorem allBranches_7_6 : search third 8 [15,16,17,19,20,21,22,23,24,25,26] [14,7]=false := by
  decide +kernel
private theorem allBranches_7_7 : search third 8 [16,17,18,19,20,21,22,23,24,25] [15,7]=false := by
  decide +kernel
private theorem allBranches_7_8 : search third 8 [17,18,19,20,21,22,23,24,26] [16,7]=false := by
  decide +kernel
private theorem allBranches_7_9 : search third 8 [18,19,20,21,22,23,25,26] [17,7]=false := by
  decide +kernel
private theorem allBranches_7_10 : search third 8 [19,20,21,22,23,24,25,26] [18,7]=false := by
  decide +kernel
private theorem allBranches_7_11 : search third 8 [20,21,22,23,24,25,26] [19,7]=false := by
  decide +kernel
private theorem allBranches_7_12 : search third 8 [21,22,23,24,25,26] [20,7]=false := by
  decide +kernel
private theorem allBranches_7_13 : search third 8 [22,23,24,25,26] [21,7]=false := by
  decide +kernel
private theorem allBranches_7_14 : search third 8 [23,24,25,26] [22,7]=false := by
  decide +kernel
private theorem allBranches_7_15 : search third 8 [24,25,26] [23,7]=false := by
  decide +kernel
private theorem allBranches_7_16 : search third 8 [25,26] [24,7]=false := by
  decide +kernel
private theorem allBranches_7_17 : search third 8 [26] [25,7]=false := by
  decide +kernel
private theorem allBranches_7_18 : search third 8 [] [26,7]=false := by
  decide +kernel
private theorem allBranches_7 : search third 9 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [7]=false := by
  apply splitPoints 8 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [7]
  intro i
  fin_cases i
  · exact allBranches_7_0
  · exact allBranches_7_1
  · exact allBranches_7_2
  · exact allBranches_7_3
  · exact allBranches_7_4
  · exact allBranches_7_5
  · exact allBranches_7_6
  · exact allBranches_7_7
  · exact allBranches_7_8
  · exact allBranches_7_9
  · exact allBranches_7_10
  · exact allBranches_7_11
  · exact allBranches_7_12
  · exact allBranches_7_13
  · exact allBranches_7_14
  · exact allBranches_7_15
  · exact allBranches_7_16
  · exact allBranches_7_17
  · exact allBranches_7_18
private theorem allBranches_8_0 : search third 8 [10,11,12,13,14,15,16,17,18,19,20,21,23,24,25,26] [9,8]=false := by
  decide +kernel
private theorem allBranches_8_1 : search third 8 [11,12,13,14,15,16,17,18,19,20,22,23,24,25,26] [10,8]=false := by
  decide +kernel
private theorem allBranches_8_2 : search third 8 [12,13,14,15,16,17,18,19,20,21,22,24,25,26] [11,8]=false := by
  decide +kernel
private theorem allBranches_8_3 : search third 8 [13,14,15,16,17,18,20,21,22,23,24,25,26] [12,8]=false := by
  decide +kernel
private theorem allBranches_8_4 : search third 8 [14,15,16,17,19,20,21,22,23,24,25,26] [13,8]=false := by
  decide +kernel
private theorem allBranches_8_5 : search third 8 [15,16,17,18,19,21,22,23,24,25,26] [14,8]=false := by
  decide +kernel
private theorem allBranches_8_6 : search third 8 [16,17,18,19,20,21,22,23,24,26] [15,8]=false := by
  decide +kernel
private theorem allBranches_8_7 : search third 8 [17,18,19,20,21,22,23,25,26] [16,8]=false := by
  decide +kernel
private theorem allBranches_8_8 : search third 8 [18,19,20,21,22,23,24,25] [17,8]=false := by
  decide +kernel
private theorem allBranches_8_9 : search third 8 [19,20,21,22,23,24,25,26] [18,8]=false := by
  decide +kernel
private theorem allBranches_8_10 : search third 8 [20,21,22,23,24,25,26] [19,8]=false := by
  decide +kernel
private theorem allBranches_8_11 : search third 8 [21,22,23,24,25,26] [20,8]=false := by
  decide +kernel
private theorem allBranches_8_12 : search third 8 [22,23,24,25,26] [21,8]=false := by
  decide +kernel
private theorem allBranches_8_13 : search third 8 [23,24,25,26] [22,8]=false := by
  decide +kernel
private theorem allBranches_8_14 : search third 8 [24,25,26] [23,8]=false := by
  decide +kernel
private theorem allBranches_8_15 : search third 8 [25,26] [24,8]=false := by
  decide +kernel
private theorem allBranches_8_16 : search third 8 [26] [25,8]=false := by
  decide +kernel
private theorem allBranches_8_17 : search third 8 [] [26,8]=false := by
  decide +kernel
private theorem allBranches_8 : search third 9 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [8]=false := by
  apply splitPoints 8 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [8]
  intro i
  fin_cases i
  · exact allBranches_8_0
  · exact allBranches_8_1
  · exact allBranches_8_2
  · exact allBranches_8_3
  · exact allBranches_8_4
  · exact allBranches_8_5
  · exact allBranches_8_6
  · exact allBranches_8_7
  · exact allBranches_8_8
  · exact allBranches_8_9
  · exact allBranches_8_10
  · exact allBranches_8_11
  · exact allBranches_8_12
  · exact allBranches_8_13
  · exact allBranches_8_14
  · exact allBranches_8_15
  · exact allBranches_8_16
  · exact allBranches_8_17
private theorem allBranches_9_0 : search third 8 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [10,9]=false := by
  decide +kernel
private theorem allBranches_9_1 : search third 8 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [11,9]=false := by
  decide +kernel
private theorem allBranches_9_2 : search third 8 [13,14,16,17,18,19,20,21,22,23,24,25,26] [12,9]=false := by
  decide +kernel
private theorem allBranches_9_3 : search third 8 [14,15,16,18,19,20,21,22,23,24,25,26] [13,9]=false := by
  decide +kernel
private theorem allBranches_9_4 : search third 8 [15,17,18,19,20,21,22,23,24,25,26] [14,9]=false := by
  decide +kernel
private theorem allBranches_9_5 : search third 8 [16,17,18,19,20,21,22,23,24,25,26] [15,9]=false := by
  decide +kernel
private theorem allBranches_9_6 : search third 8 [17,18,19,20,21,22,23,24,25,26] [16,9]=false := by
  decide +kernel
private theorem allBranches_9_7 : search third 8 [18,19,20,21,22,23,24,25,26] [17,9]=false := by
  decide +kernel
private theorem allBranches_9_8 : search third 8 [19,20,21,22,23,24,25,26] [18,9]=false := by
  decide +kernel
private theorem allBranches_9_9 : search third 8 [20,21,22,23,24,25,26] [19,9]=false := by
  decide +kernel
private theorem allBranches_9_10 : search third 8 [21,22,23,24,25,26] [20,9]=false := by
  decide +kernel
private theorem allBranches_9_11 : search third 8 [22,23,24,25,26] [21,9]=false := by
  decide +kernel
private theorem allBranches_9_12 : search third 8 [23,24,25,26] [22,9]=false := by
  decide +kernel
private theorem allBranches_9_13 : search third 8 [24,25,26] [23,9]=false := by
  decide +kernel
private theorem allBranches_9_14 : search third 8 [25,26] [24,9]=false := by
  decide +kernel
private theorem allBranches_9_15 : search third 8 [26] [25,9]=false := by
  decide +kernel
private theorem allBranches_9_16 : search third 8 [] [26,9]=false := by
  decide +kernel
private theorem allBranches_9 : search third 9 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [9]=false := by
  apply splitPoints 8 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [9]
  intro i
  fin_cases i
  · exact allBranches_9_0
  · exact allBranches_9_1
  · exact allBranches_9_2
  · exact allBranches_9_3
  · exact allBranches_9_4
  · exact allBranches_9_5
  · exact allBranches_9_6
  · exact allBranches_9_7
  · exact allBranches_9_8
  · exact allBranches_9_9
  · exact allBranches_9_10
  · exact allBranches_9_11
  · exact allBranches_9_12
  · exact allBranches_9_13
  · exact allBranches_9_14
  · exact allBranches_9_15
  · exact allBranches_9_16
private theorem allBranches_10_0 : search third 8 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [11,10]=false := by
  decide +kernel
private theorem allBranches_10_1 : search third 8 [13,14,15,16,18,19,20,21,22,23,24,25,26] [12,10]=false := by
  decide +kernel
private theorem allBranches_10_2 : search third 8 [14,15,17,18,19,20,21,22,23,24,25,26] [13,10]=false := by
  decide +kernel
private theorem allBranches_10_3 : search third 8 [16,17,18,19,20,21,22,23,24,25,26] [14,10]=false := by
  decide +kernel
private theorem allBranches_10_4 : search third 8 [16,17,18,19,20,21,22,23,24,25,26] [15,10]=false := by
  decide +kernel
private theorem allBranches_10_5 : search third 8 [17,18,19,20,21,22,23,24,25,26] [16,10]=false := by
  decide +kernel
private theorem allBranches_10_6 : search third 8 [18,19,20,21,22,23,24,25,26] [17,10]=false := by
  decide +kernel
private theorem allBranches_10_7 : search third 8 [19,20,21,22,23,24,25,26] [18,10]=false := by
  decide +kernel
private theorem allBranches_10_8 : search third 8 [20,21,22,23,24,25,26] [19,10]=false := by
  decide +kernel
private theorem allBranches_10_9 : search third 8 [21,22,23,24,25,26] [20,10]=false := by
  decide +kernel
private theorem allBranches_10_10 : search third 8 [22,23,24,25,26] [21,10]=false := by
  decide +kernel
private theorem allBranches_10_11 : search third 8 [23,24,25,26] [22,10]=false := by
  decide +kernel
private theorem allBranches_10_12 : search third 8 [24,25,26] [23,10]=false := by
  decide +kernel
private theorem allBranches_10_13 : search third 8 [25,26] [24,10]=false := by
  decide +kernel
private theorem allBranches_10_14 : search third 8 [26] [25,10]=false := by
  decide +kernel
private theorem allBranches_10_15 : search third 8 [] [26,10]=false := by
  decide +kernel
private theorem allBranches_10 : search third 9 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [10]=false := by
  apply splitPoints 8 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [10]
  intro i
  fin_cases i
  · exact allBranches_10_0
  · exact allBranches_10_1
  · exact allBranches_10_2
  · exact allBranches_10_3
  · exact allBranches_10_4
  · exact allBranches_10_5
  · exact allBranches_10_6
  · exact allBranches_10_7
  · exact allBranches_10_8
  · exact allBranches_10_9
  · exact allBranches_10_10
  · exact allBranches_10_11
  · exact allBranches_10_12
  · exact allBranches_10_13
  · exact allBranches_10_14
  · exact allBranches_10_15
private theorem allBranches_11_0 : search third 8 [13,14,15,17,18,19,20,21,22,23,24,25,26] [12,11]=false := by
  decide +kernel
private theorem allBranches_11_1 : search third 8 [14,16,17,18,19,20,21,22,23,24,25,26] [13,11]=false := by
  decide +kernel
private theorem allBranches_11_2 : search third 8 [15,16,18,19,20,21,22,23,24,25,26] [14,11]=false := by
  decide +kernel
private theorem allBranches_11_3 : search third 8 [16,17,18,19,20,21,22,23,24,25,26] [15,11]=false := by
  decide +kernel
private theorem allBranches_11_4 : search third 8 [17,18,19,20,21,22,23,24,25,26] [16,11]=false := by
  decide +kernel
private theorem allBranches_11_5 : search third 8 [18,19,20,21,22,23,24,25,26] [17,11]=false := by
  decide +kernel
private theorem allBranches_11_6 : search third 8 [19,20,21,22,23,24,25,26] [18,11]=false := by
  decide +kernel
private theorem allBranches_11_7 : search third 8 [20,21,22,23,24,25,26] [19,11]=false := by
  decide +kernel
private theorem allBranches_11_8 : search third 8 [21,22,23,24,25,26] [20,11]=false := by
  decide +kernel
private theorem allBranches_11_9 : search third 8 [22,23,24,25,26] [21,11]=false := by
  decide +kernel
private theorem allBranches_11_10 : search third 8 [23,24,25,26] [22,11]=false := by
  decide +kernel
private theorem allBranches_11_11 : search third 8 [24,25,26] [23,11]=false := by
  decide +kernel
private theorem allBranches_11_12 : search third 8 [25,26] [24,11]=false := by
  decide +kernel
private theorem allBranches_11_13 : search third 8 [26] [25,11]=false := by
  decide +kernel
private theorem allBranches_11_14 : search third 8 [] [26,11]=false := by
  decide +kernel
private theorem allBranches_11 : search third 9 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [11]=false := by
  apply splitPoints 8 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [11]
  intro i
  fin_cases i
  · exact allBranches_11_0
  · exact allBranches_11_1
  · exact allBranches_11_2
  · exact allBranches_11_3
  · exact allBranches_11_4
  · exact allBranches_11_5
  · exact allBranches_11_6
  · exact allBranches_11_7
  · exact allBranches_11_8
  · exact allBranches_11_9
  · exact allBranches_11_10
  · exact allBranches_11_11
  · exact allBranches_11_12
  · exact allBranches_11_13
  · exact allBranches_11_14
private theorem allBranches_12_0 : search third 8 [15,16,17,18,19,20,21,22,23,24,25,26] [13,12]=false := by
  decide +kernel
private theorem allBranches_12_1 : search third 8 [15,16,17,18,19,20,21,22,23,24,25,26] [14,12]=false := by
  decide +kernel
private theorem allBranches_12_2 : search third 8 [16,17,18,19,20,21,22,23,24,25,26] [15,12]=false := by
  decide +kernel
private theorem allBranches_12_3 : search third 8 [17,18,19,20,21,22,23,24,25,26] [16,12]=false := by
  decide +kernel
private theorem allBranches_12_4 : search third 8 [18,19,20,21,22,23,24,25,26] [17,12]=false := by
  decide +kernel
private theorem allBranches_12_5 : search third 8 [19,20,21,22,23,24,25,26] [18,12]=false := by
  decide +kernel
private theorem allBranches_12_6 : search third 8 [20,21,22,23,24,25,26] [19,12]=false := by
  decide +kernel
private theorem allBranches_12_7 : search third 8 [21,22,23,24,25,26] [20,12]=false := by
  decide +kernel
private theorem allBranches_12_8 : search third 8 [22,23,24,25,26] [21,12]=false := by
  decide +kernel
private theorem allBranches_12_9 : search third 8 [23,24,25,26] [22,12]=false := by
  decide +kernel
private theorem allBranches_12_10 : search third 8 [24,25,26] [23,12]=false := by
  decide +kernel
private theorem allBranches_12_11 : search third 8 [25,26] [24,12]=false := by
  decide +kernel
private theorem allBranches_12_12 : search third 8 [26] [25,12]=false := by
  decide +kernel
private theorem allBranches_12_13 : search third 8 [] [26,12]=false := by
  decide +kernel
private theorem allBranches_12 : search third 9 [13,14,15,16,17,18,19,20,21,22,23,24,25,26] [12]=false := by
  apply splitPoints 8 [13,14,15,16,17,18,19,20,21,22,23,24,25,26] [12]
  intro i
  fin_cases i
  · exact allBranches_12_0
  · exact allBranches_12_1
  · exact allBranches_12_2
  · exact allBranches_12_3
  · exact allBranches_12_4
  · exact allBranches_12_5
  · exact allBranches_12_6
  · exact allBranches_12_7
  · exact allBranches_12_8
  · exact allBranches_12_9
  · exact allBranches_12_10
  · exact allBranches_12_11
  · exact allBranches_12_12
  · exact allBranches_12_13
private theorem allBranches_13_0 : search third 8 [15,16,17,18,19,20,21,22,23,24,25,26] [14,13]=false := by
  decide +kernel
private theorem allBranches_13_1 : search third 8 [16,17,18,19,20,21,22,23,24,25,26] [15,13]=false := by
  decide +kernel
private theorem allBranches_13_2 : search third 8 [17,18,19,20,21,22,23,24,25,26] [16,13]=false := by
  decide +kernel
private theorem allBranches_13_3 : search third 8 [18,19,20,21,22,23,24,25,26] [17,13]=false := by
  decide +kernel
private theorem allBranches_13_4 : search third 8 [19,20,21,22,23,24,25,26] [18,13]=false := by
  decide +kernel
private theorem allBranches_13_5 : search third 8 [20,21,22,23,24,25,26] [19,13]=false := by
  decide +kernel
private theorem allBranches_13_6 : search third 8 [21,22,23,24,25,26] [20,13]=false := by
  decide +kernel
private theorem allBranches_13_7 : search third 8 [22,23,24,25,26] [21,13]=false := by
  decide +kernel
private theorem allBranches_13_8 : search third 8 [23,24,25,26] [22,13]=false := by
  decide +kernel
private theorem allBranches_13_9 : search third 8 [24,25,26] [23,13]=false := by
  decide +kernel
private theorem allBranches_13_10 : search third 8 [25,26] [24,13]=false := by
  decide +kernel
private theorem allBranches_13_11 : search third 8 [26] [25,13]=false := by
  decide +kernel
private theorem allBranches_13_12 : search third 8 [] [26,13]=false := by
  decide +kernel
private theorem allBranches_13 : search third 9 [14,15,16,17,18,19,20,21,22,23,24,25,26] [13]=false := by
  apply splitPoints 8 [14,15,16,17,18,19,20,21,22,23,24,25,26] [13]
  intro i
  fin_cases i
  · exact allBranches_13_0
  · exact allBranches_13_1
  · exact allBranches_13_2
  · exact allBranches_13_3
  · exact allBranches_13_4
  · exact allBranches_13_5
  · exact allBranches_13_6
  · exact allBranches_13_7
  · exact allBranches_13_8
  · exact allBranches_13_9
  · exact allBranches_13_10
  · exact allBranches_13_11
  · exact allBranches_13_12
private theorem allBranches_14_0 : search third 8 [16,17,18,19,20,21,22,23,24,25,26] [15,14]=false := by
  decide +kernel
private theorem allBranches_14_1 : search third 8 [17,18,19,20,21,22,23,24,25,26] [16,14]=false := by
  decide +kernel
private theorem allBranches_14_2 : search third 8 [18,19,20,21,22,23,24,25,26] [17,14]=false := by
  decide +kernel
private theorem allBranches_14_3 : search third 8 [19,20,21,22,23,24,25,26] [18,14]=false := by
  decide +kernel
private theorem allBranches_14_4 : search third 8 [20,21,22,23,24,25,26] [19,14]=false := by
  decide +kernel
private theorem allBranches_14_5 : search third 8 [21,22,23,24,25,26] [20,14]=false := by
  decide +kernel
private theorem allBranches_14_6 : search third 8 [22,23,24,25,26] [21,14]=false := by
  decide +kernel
private theorem allBranches_14_7 : search third 8 [23,24,25,26] [22,14]=false := by
  decide +kernel
private theorem allBranches_14_8 : search third 8 [24,25,26] [23,14]=false := by
  decide +kernel
private theorem allBranches_14_9 : search third 8 [25,26] [24,14]=false := by
  decide +kernel
private theorem allBranches_14_10 : search third 8 [26] [25,14]=false := by
  decide +kernel
private theorem allBranches_14_11 : search third 8 [] [26,14]=false := by
  decide +kernel
private theorem allBranches_14 : search third 9 [15,16,17,18,19,20,21,22,23,24,25,26] [14]=false := by
  apply splitPoints 8 [15,16,17,18,19,20,21,22,23,24,25,26] [14]
  intro i
  fin_cases i
  · exact allBranches_14_0
  · exact allBranches_14_1
  · exact allBranches_14_2
  · exact allBranches_14_3
  · exact allBranches_14_4
  · exact allBranches_14_5
  · exact allBranches_14_6
  · exact allBranches_14_7
  · exact allBranches_14_8
  · exact allBranches_14_9
  · exact allBranches_14_10
  · exact allBranches_14_11
private theorem allBranches_15_0 : search third 8 [18,19,20,21,22,23,24,25,26] [16,15]=false := by
  decide +kernel
private theorem allBranches_15_1 : search third 8 [18,19,20,21,22,23,24,25,26] [17,15]=false := by
  decide +kernel
private theorem allBranches_15_2 : search third 8 [19,20,21,22,23,24,25,26] [18,15]=false := by
  decide +kernel
private theorem allBranches_15_3 : search third 8 [20,21,22,23,24,25,26] [19,15]=false := by
  decide +kernel
private theorem allBranches_15_4 : search third 8 [21,22,23,24,25,26] [20,15]=false := by
  decide +kernel
private theorem allBranches_15_5 : search third 8 [22,23,24,25,26] [21,15]=false := by
  decide +kernel
private theorem allBranches_15_6 : search third 8 [23,24,25,26] [22,15]=false := by
  decide +kernel
private theorem allBranches_15_7 : search third 8 [24,25,26] [23,15]=false := by
  decide +kernel
private theorem allBranches_15_8 : search third 8 [25,26] [24,15]=false := by
  decide +kernel
private theorem allBranches_15_9 : search third 8 [26] [25,15]=false := by
  decide +kernel
private theorem allBranches_15_10 : search third 8 [] [26,15]=false := by
  decide +kernel
private theorem allBranches_15 : search third 9 [16,17,18,19,20,21,22,23,24,25,26] [15]=false := by
  apply splitPoints 8 [16,17,18,19,20,21,22,23,24,25,26] [15]
  intro i
  fin_cases i
  · exact allBranches_15_0
  · exact allBranches_15_1
  · exact allBranches_15_2
  · exact allBranches_15_3
  · exact allBranches_15_4
  · exact allBranches_15_5
  · exact allBranches_15_6
  · exact allBranches_15_7
  · exact allBranches_15_8
  · exact allBranches_15_9
  · exact allBranches_15_10
private theorem allBranches_16_0 : search third 8 [18,19,20,21,22,23,24,25,26] [17,16]=false := by
  decide +kernel
private theorem allBranches_16_1 : search third 8 [19,20,21,22,23,24,25,26] [18,16]=false := by
  decide +kernel
private theorem allBranches_16_2 : search third 8 [20,21,22,23,24,25,26] [19,16]=false := by
  decide +kernel
private theorem allBranches_16_3 : search third 8 [21,22,23,24,25,26] [20,16]=false := by
  decide +kernel
private theorem allBranches_16_4 : search third 8 [22,23,24,25,26] [21,16]=false := by
  decide +kernel
private theorem allBranches_16_5 : search third 8 [23,24,25,26] [22,16]=false := by
  decide +kernel
private theorem allBranches_16_6 : search third 8 [24,25,26] [23,16]=false := by
  decide +kernel
private theorem allBranches_16_7 : search third 8 [25,26] [24,16]=false := by
  decide +kernel
private theorem allBranches_16_8 : search third 8 [26] [25,16]=false := by
  decide +kernel
private theorem allBranches_16_9 : search third 8 [] [26,16]=false := by
  decide +kernel
private theorem allBranches_16 : search third 9 [17,18,19,20,21,22,23,24,25,26] [16]=false := by
  apply splitPoints 8 [17,18,19,20,21,22,23,24,25,26] [16]
  intro i
  fin_cases i
  · exact allBranches_16_0
  · exact allBranches_16_1
  · exact allBranches_16_2
  · exact allBranches_16_3
  · exact allBranches_16_4
  · exact allBranches_16_5
  · exact allBranches_16_6
  · exact allBranches_16_7
  · exact allBranches_16_8
  · exact allBranches_16_9
private theorem allBranches_17_0 : search third 8 [19,20,21,22,23,24,25,26] [18,17]=false := by
  decide +kernel
private theorem allBranches_17_1 : search third 8 [20,21,22,23,24,25,26] [19,17]=false := by
  decide +kernel
private theorem allBranches_17_2 : search third 8 [21,22,23,24,25,26] [20,17]=false := by
  decide +kernel
private theorem allBranches_17_3 : search third 8 [22,23,24,25,26] [21,17]=false := by
  decide +kernel
private theorem allBranches_17_4 : search third 8 [23,24,25,26] [22,17]=false := by
  decide +kernel
private theorem allBranches_17_5 : search third 8 [24,25,26] [23,17]=false := by
  decide +kernel
private theorem allBranches_17_6 : search third 8 [25,26] [24,17]=false := by
  decide +kernel
private theorem allBranches_17_7 : search third 8 [26] [25,17]=false := by
  decide +kernel
private theorem allBranches_17_8 : search third 8 [] [26,17]=false := by
  decide +kernel
private theorem allBranches_17 : search third 9 [18,19,20,21,22,23,24,25,26] [17]=false := by
  apply splitPoints 8 [18,19,20,21,22,23,24,25,26] [17]
  intro i
  fin_cases i
  · exact allBranches_17_0
  · exact allBranches_17_1
  · exact allBranches_17_2
  · exact allBranches_17_3
  · exact allBranches_17_4
  · exact allBranches_17_5
  · exact allBranches_17_6
  · exact allBranches_17_7
  · exact allBranches_17_8
private theorem allBranches_18 : search third 9 [19,20,21,22,23,24,25,26] [18]=false := by
  decide +kernel
private theorem allBranches_19 : search third 9 [20,21,22,23,24,25,26] [19]=false := by
  decide +kernel
private theorem allBranches_20 : search third 9 [21,22,23,24,25,26] [20]=false := by
  decide +kernel
private theorem allBranches_21 : search third 9 [22,23,24,25,26] [21]=false := by
  decide +kernel
private theorem allBranches_22 : search third 9 [23,24,25,26] [22]=false := by
  decide +kernel
private theorem allBranches_23 : search third 9 [24,25,26] [23]=false := by
  decide +kernel
private theorem allBranches_24 : search third 9 [25,26] [24]=false := by
  decide +kernel
private theorem allBranches_25 : search third 9 [26] [25]=false := by
  decide +kernel
private theorem allBranches_26 : search third 9 [] [26]=false := by
  decide +kernel
private theorem allBranches : search third 10 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] []=false := by
  apply splitPoints 9 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] []
  intro i
  fin_cases i
  · exact allBranches_0
  · exact allBranches_1
  · exact allBranches_2
  · exact allBranches_3
  · exact allBranches_4
  · exact allBranches_5
  · exact allBranches_6
  · exact allBranches_7
  · exact allBranches_8
  · exact allBranches_9
  · exact allBranches_10
  · exact allBranches_11
  · exact allBranches_12
  · exact allBranches_13
  · exact allBranches_14
  · exact allBranches_15
  · exact allBranches_16
  · exact allBranches_17
  · exact allBranches_18
  · exact allBranches_19
  · exact allBranches_20
  · exact allBranches_21
  · exact allBranches_22
  · exact allBranches_23
  · exact allBranches_24
  · exact allBranches_25
  · exact allBranches_26
private theorem exhausted : search third 10 (List.range 27) [] = false := allBranches
end CapCertificate
open CapCertificate
theorem Bounds.cap_3 : Bounds.cap_3.Statement := by
  classical
  intro s hs
  by_contra! h
  let carrier := s.image num
  have card : carrier.card=s.card := Finset.card_image_of_injective _ (fun _ _ => inj _ _)
  obtain ⟨t,sub,ct⟩ := Finset.exists_subset_card_eq (s:=carrier) (show 10≤carrier.card by omega)
  have legal (x) (hx : x ∈ carrier) (y) (hy : y ∈ carrier) (z) (hz : z ∈ carrier)
      (xy : x<y) (yz : y<z) : third x y ≠ z := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    have neq (a b : Pt) (lt : num a<num b) : a≠b := fun e => lt.ne (congrArg _ e)
    exact fun e => hs _ hu _ hv _ hw (neq _ _ xy) (neq _ _ (xy.trans yz)) (neq _ _ yz) (completion _ _ _ e)
  have ok := realizes third (fun z => z ∈ carrier) legal (t.sort (· ≤ ·)) (List.range 27) []
    t.sortedLT_sort.pairwise (by
      intro v hv
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp (sub ((t.mem_sort (· ≤ ·)).mp hv))
      exact List.mem_range.mpr (bounds p))
    (fun _ h => sub ((t.mem_sort (· ≤ ·)).mp h)) (by simp) (by simp)
  rw [Finset.length_sort,ct,exhausted] at ok
  contradiction

open LeapsInBounds.CapSet
namespace SpaceFour
private abbrev F := ZMod 3
private abbrev P := Fin 4 → F
private abbrev D := Fin 40
private def vec (n : Nat) : P := fun i => ((n / 3^i.val : Nat) : F)
private def num (v : P) : Fin 81 := ⟨((v 0).val + 3*(v 1).val + 9*(v 2).val + 27*(v 3).val)%81,Nat.mod_lt _ (by decide)⟩
private theorem decode : ∀ v : P, vec (num v).val=v := by decide +kernel
private def normals : Array Nat := #[1,3,4,7,9,10,12,13,16,19,21,22,25,27,28,30,31,34,36,37,39,40,43,46,48,49,52,55,57,58,61,63,64,66,67,70,73,75,76,79]
private def pivots : Array (Fin 4) := #[0,1,0,0,2,0,1,0,0,0,1,0,0,3,0,1,0,0,2,0,1,0,0,0,1,0,0,0,1,0,0,2,0,1,0,0,0,1,0,0]

private def lvl (d : D) (v : P) : F := ∑ i : Fin 4, vec (normals[d.val]!) i * v i
private theorem lvl_add (d : D) (x y : P) : lvl d (x+y) = lvl d x + lvl d y := by simp [lvl,mul_add,Finset.sum_add_distrib]
private theorem lvl_sub (d : D) (x y : P) : lvl d (x-y) = lvl d x - lvl d y := by simp [lvl,mul_sub,Finset.sum_sub_distrib]
private def project (d : D) (v : P) : Fin 3 → F := fun i => v ((pivots[d.val]!).succAbove i)
private theorem ker : ∀ d : D, ∀ v : P, lvl d v=0 → project d v=0 → v=0 := by decide +kernel
private theorem char (x : F) : x+x+x=0 := by revert x; decide +kernel
private theorem charV (x : P) : x+x+x=0 := funext fun i => char (x i)
private def slice (s : Finset P) (d : D) (c : F) := s.filter fun v => lvl d v=c
private theorem sliceBound (s : Finset P) (cap : IsCap s) (d : D) (c : F) : (slice s d c).card ≤ 9 := by
  let t := slice s d c
  have projected : IsCap (t.image (project d)) := by
    intro a ha b hb e he ab ae be zero
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨xs,xl⟩ := Finset.mem_filter.mp hx
    obtain ⟨ys,yl⟩ := Finset.mem_filter.mp hy
    obtain ⟨zs,zl⟩ := Finset.mem_filter.mp hz
    apply cap x xs y ys z zs (fun e => ab (congrArg (project d) e)) (fun e => ae (congrArg (project d) e)) (fun e => be (congrArg (project d) e))
    apply ker d (x+y+z)
    · rw [lvl_add,lvl_add,xl,yl,zl,char]
    · exact zero
  have inj : Set.InjOn (project d) (t : Set P) := by
    intro x hx y hy eq
    apply sub_eq_zero.mp
    apply ker d (x-y)
    · rw [lvl_sub,(Finset.mem_filter.mp hx).2,(Finset.mem_filter.mp hy).2,sub_self]
    · change project d x - project d y=0
      rw [eq,sub_self]
  have h := Bounds.cap_3 (t.image (project d)) projected
  rwa [Finset.card_image_of_injOn inj] at h
private def annih (v : P) : Finset D := Finset.univ.filter fun d => lvl d v=0
private def buckets : Array (Finset D) := #[{0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39},{1,4,6,10,13,15,18,20,24,28,31,33,37},{1,4,6,10,13,15,18,20,24,28,31,33,37},{0,4,5,9,13,14,18,19,23,27,31,32,36},{3,4,8,12,13,17,18,22,26,30,31,35,39},{2,4,7,11,13,16,18,21,25,29,31,34,38},{0,4,5,9,13,14,18,19,23,27,31,32,36},{2,4,7,11,13,16,18,21,25,29,31,34,38},{3,4,8,12,13,17,18,22,26,30,31,35,39},{0,1,2,3,13,14,15,16,17,27,28,29,30},{1,9,11,12,13,15,23,25,26,28,36,38,39},{1,5,7,8,13,15,19,21,22,28,32,34,35},{0,8,10,11,13,14,22,24,25,27,35,37,38},{3,7,9,10,13,17,21,23,24,30,34,36,37},{2,5,10,12,13,16,19,24,26,29,32,37,39},{0,6,7,12,13,14,20,21,26,27,33,34,39},{2,6,8,9,13,16,20,22,23,29,33,35,36},{3,5,6,11,13,17,19,20,25,30,32,33,38},{0,1,2,3,13,14,15,16,17,27,28,29,30},{1,5,7,8,13,15,19,21,22,28,32,34,35},{1,9,11,12,13,15,23,25,26,28,36,38,39},{0,6,7,12,13,14,20,21,26,27,33,34,39},{3,5,6,11,13,17,19,20,25,30,32,33,38},{2,6,8,9,13,16,20,22,23,29,33,35,36},{0,8,10,11,13,14,22,24,25,27,35,37,38},{2,5,10,12,13,16,19,24,26,29,32,37,39},{3,7,9,10,13,17,21,23,24,30,34,36,37},{0,1,2,3,4,5,6,7,8,9,10,11,12},{1,4,6,10,27,29,30,32,34,35,36,38,39},{1,4,6,10,14,16,17,19,21,22,23,25,26},{0,4,5,9,17,22,26,28,29,33,34,37,38},{3,4,8,12,16,21,25,27,28,32,33,36,37},{2,4,7,11,14,19,23,28,30,33,35,37,39},{0,4,5,9,15,16,20,21,24,25,30,35,39},{2,4,7,11,15,17,20,22,24,26,27,32,36},{3,4,8,12,14,15,19,20,23,24,29,34,38},{0,1,2,3,23,24,25,26,31,32,33,34,35},{1,9,11,12,19,21,22,24,27,29,30,31,33},{1,5,7,8,14,16,17,24,31,33,36,38,39},{0,8,10,11,17,20,21,23,28,29,31,32,39},{3,7,9,10,16,19,20,26,27,28,31,35,38},{2,5,10,12,14,20,22,25,28,30,31,34,36},{0,6,7,12,15,16,22,23,30,31,32,37,38},{2,6,8,9,15,17,19,25,27,31,34,37,39},{3,5,6,11,14,15,21,26,29,31,35,36,37},{0,1,2,3,18,19,20,21,22,36,37,38,39},{1,5,7,8,18,20,23,25,26,27,29,30,37},{1,9,11,12,14,16,17,18,20,32,34,35,37},{0,6,7,12,17,18,19,24,25,28,29,35,36},{3,5,6,11,16,18,22,23,24,27,28,34,39},{2,6,8,9,14,18,21,24,26,28,30,32,38},{0,8,10,11,15,16,18,19,26,30,33,34,36},{2,5,10,12,15,17,18,21,23,27,33,35,38},{3,7,9,10,14,15,18,22,25,29,32,33,39},{0,1,2,3,4,5,6,7,8,9,10,11,12},{1,4,6,10,14,16,17,19,21,22,23,25,26},{1,4,6,10,27,29,30,32,34,35,36,38,39},{0,4,5,9,15,16,20,21,24,25,30,35,39},{3,4,8,12,14,15,19,20,23,24,29,34,38},{2,4,7,11,15,17,20,22,24,26,27,32,36},{0,4,5,9,17,22,26,28,29,33,34,37,38},{2,4,7,11,14,19,23,28,30,33,35,37,39},{3,4,8,12,16,21,25,27,28,32,33,36,37},{0,1,2,3,18,19,20,21,22,36,37,38,39},{1,9,11,12,14,16,17,18,20,32,34,35,37},{1,5,7,8,18,20,23,25,26,27,29,30,37},{0,8,10,11,15,16,18,19,26,30,33,34,36},{3,7,9,10,14,15,18,22,25,29,32,33,39},{2,5,10,12,15,17,18,21,23,27,33,35,38},{0,6,7,12,17,18,19,24,25,28,29,35,36},{2,6,8,9,14,18,21,24,26,28,30,32,38},{3,5,6,11,16,18,22,23,24,27,28,34,39},{0,1,2,3,23,24,25,26,31,32,33,34,35},{1,5,7,8,14,16,17,24,31,33,36,38,39},{1,9,11,12,19,21,22,24,27,29,30,31,33},{0,6,7,12,15,16,22,23,30,31,32,37,38},{3,5,6,11,14,15,21,26,29,31,35,36,37},{2,6,8,9,15,17,19,25,27,31,34,37,39},{0,8,10,11,17,20,21,23,28,29,31,32,39},{2,5,10,12,14,20,22,25,28,30,31,34,36},{3,7,9,10,16,19,20,26,27,28,31,35,38}]
private def opposite : Array (Fin 81) := #[0,2,1,6,8,7,3,5,4,18,20,19,24,26,25,21,23,22,9,11,10,15,17,16,12,14,13,54,56,55,60,62,61,57,59,58,72,74,73,78,80,79,75,77,76,63,65,64,69,71,70,66,68,67,27,29,28,33,35,34,30,32,31,45,47,46,51,53,52,48,50,49,36,38,37,42,44,43,39,41,40]
private def bucket (i : Fin 81) := buckets[i.val]!
private theorem negPoint : ∀ i : Fin 81, vec (opposite[i.val]!).val = -vec i.val := by decide +kernel
private theorem readBucket : ∀ i : Fin 81, annih (vec i.val)=bucket i := by decide +kernel
private theorem pairCounts : ∀ i : Fin 81, i≠0 → (bucket i).card=13 := by decide +kernel
private theorem rank1 : ∀ j : Fin 81, j≠0 → j≠1 → j≠opposite[1]! → ((bucket 1) ∩ bucket j).card=4 := by decide +kernel
private theorem rank2 : ∀ j : Fin 81, j≠0 → j≠2 → j≠opposite[2]! → ((bucket 2) ∩ bucket j).card=4 := by decide +kernel
private theorem rank3 : ∀ j : Fin 81, j≠0 → j≠3 → j≠opposite[3]! → ((bucket 3) ∩ bucket j).card=4 := by decide +kernel
private theorem rank4 : ∀ j : Fin 81, j≠0 → j≠4 → j≠opposite[4]! → ((bucket 4) ∩ bucket j).card=4 := by decide +kernel
private theorem rank5 : ∀ j : Fin 81, j≠0 → j≠5 → j≠opposite[5]! → ((bucket 5) ∩ bucket j).card=4 := by decide +kernel
private theorem rank6 : ∀ j : Fin 81, j≠0 → j≠6 → j≠opposite[6]! → ((bucket 6) ∩ bucket j).card=4 := by decide +kernel
private theorem rank7 : ∀ j : Fin 81, j≠0 → j≠7 → j≠opposite[7]! → ((bucket 7) ∩ bucket j).card=4 := by decide +kernel
private theorem rank8 : ∀ j : Fin 81, j≠0 → j≠8 → j≠opposite[8]! → ((bucket 8) ∩ bucket j).card=4 := by decide +kernel
private theorem rank9 : ∀ j : Fin 81, j≠0 → j≠9 → j≠opposite[9]! → ((bucket 9) ∩ bucket j).card=4 := by decide +kernel
private theorem rank10 : ∀ j : Fin 81, j≠0 → j≠10 → j≠opposite[10]! → ((bucket 10) ∩ bucket j).card=4 := by decide +kernel
private theorem rank11 : ∀ j : Fin 81, j≠0 → j≠11 → j≠opposite[11]! → ((bucket 11) ∩ bucket j).card=4 := by decide +kernel
private theorem rank12 : ∀ j : Fin 81, j≠0 → j≠12 → j≠opposite[12]! → ((bucket 12) ∩ bucket j).card=4 := by decide +kernel
private theorem rank13 : ∀ j : Fin 81, j≠0 → j≠13 → j≠opposite[13]! → ((bucket 13) ∩ bucket j).card=4 := by decide +kernel
private theorem rank14 : ∀ j : Fin 81, j≠0 → j≠14 → j≠opposite[14]! → ((bucket 14) ∩ bucket j).card=4 := by decide +kernel
private theorem rank15 : ∀ j : Fin 81, j≠0 → j≠15 → j≠opposite[15]! → ((bucket 15) ∩ bucket j).card=4 := by decide +kernel
private theorem rank16 : ∀ j : Fin 81, j≠0 → j≠16 → j≠opposite[16]! → ((bucket 16) ∩ bucket j).card=4 := by decide +kernel
private theorem rank17 : ∀ j : Fin 81, j≠0 → j≠17 → j≠opposite[17]! → ((bucket 17) ∩ bucket j).card=4 := by decide +kernel
private theorem rank18 : ∀ j : Fin 81, j≠0 → j≠18 → j≠opposite[18]! → ((bucket 18) ∩ bucket j).card=4 := by decide +kernel
private theorem rank19 : ∀ j : Fin 81, j≠0 → j≠19 → j≠opposite[19]! → ((bucket 19) ∩ bucket j).card=4 := by decide +kernel
private theorem rank20 : ∀ j : Fin 81, j≠0 → j≠20 → j≠opposite[20]! → ((bucket 20) ∩ bucket j).card=4 := by decide +kernel
private theorem rank21 : ∀ j : Fin 81, j≠0 → j≠21 → j≠opposite[21]! → ((bucket 21) ∩ bucket j).card=4 := by decide +kernel
private theorem rank22 : ∀ j : Fin 81, j≠0 → j≠22 → j≠opposite[22]! → ((bucket 22) ∩ bucket j).card=4 := by decide +kernel
private theorem rank23 : ∀ j : Fin 81, j≠0 → j≠23 → j≠opposite[23]! → ((bucket 23) ∩ bucket j).card=4 := by decide +kernel
private theorem rank24 : ∀ j : Fin 81, j≠0 → j≠24 → j≠opposite[24]! → ((bucket 24) ∩ bucket j).card=4 := by decide +kernel
private theorem rank25 : ∀ j : Fin 81, j≠0 → j≠25 → j≠opposite[25]! → ((bucket 25) ∩ bucket j).card=4 := by decide +kernel
private theorem rank26 : ∀ j : Fin 81, j≠0 → j≠26 → j≠opposite[26]! → ((bucket 26) ∩ bucket j).card=4 := by decide +kernel
private theorem rank27 : ∀ j : Fin 81, j≠0 → j≠27 → j≠opposite[27]! → ((bucket 27) ∩ bucket j).card=4 := by decide +kernel
private theorem rank28 : ∀ j : Fin 81, j≠0 → j≠28 → j≠opposite[28]! → ((bucket 28) ∩ bucket j).card=4 := by decide +kernel
private theorem rank29 : ∀ j : Fin 81, j≠0 → j≠29 → j≠opposite[29]! → ((bucket 29) ∩ bucket j).card=4 := by decide +kernel
private theorem rank30 : ∀ j : Fin 81, j≠0 → j≠30 → j≠opposite[30]! → ((bucket 30) ∩ bucket j).card=4 := by decide +kernel
private theorem rank31 : ∀ j : Fin 81, j≠0 → j≠31 → j≠opposite[31]! → ((bucket 31) ∩ bucket j).card=4 := by decide +kernel
private theorem rank32 : ∀ j : Fin 81, j≠0 → j≠32 → j≠opposite[32]! → ((bucket 32) ∩ bucket j).card=4 := by decide +kernel
private theorem rank33 : ∀ j : Fin 81, j≠0 → j≠33 → j≠opposite[33]! → ((bucket 33) ∩ bucket j).card=4 := by decide +kernel
private theorem rank34 : ∀ j : Fin 81, j≠0 → j≠34 → j≠opposite[34]! → ((bucket 34) ∩ bucket j).card=4 := by decide +kernel
private theorem rank35 : ∀ j : Fin 81, j≠0 → j≠35 → j≠opposite[35]! → ((bucket 35) ∩ bucket j).card=4 := by decide +kernel
private theorem rank36 : ∀ j : Fin 81, j≠0 → j≠36 → j≠opposite[36]! → ((bucket 36) ∩ bucket j).card=4 := by decide +kernel
private theorem rank37 : ∀ j : Fin 81, j≠0 → j≠37 → j≠opposite[37]! → ((bucket 37) ∩ bucket j).card=4 := by decide +kernel
private theorem rank38 : ∀ j : Fin 81, j≠0 → j≠38 → j≠opposite[38]! → ((bucket 38) ∩ bucket j).card=4 := by decide +kernel
private theorem rank39 : ∀ j : Fin 81, j≠0 → j≠39 → j≠opposite[39]! → ((bucket 39) ∩ bucket j).card=4 := by decide +kernel
private theorem rank40 : ∀ j : Fin 81, j≠0 → j≠40 → j≠opposite[40]! → ((bucket 40) ∩ bucket j).card=4 := by decide +kernel
private theorem rank41 : ∀ j : Fin 81, j≠0 → j≠41 → j≠opposite[41]! → ((bucket 41) ∩ bucket j).card=4 := by decide +kernel
private theorem rank42 : ∀ j : Fin 81, j≠0 → j≠42 → j≠opposite[42]! → ((bucket 42) ∩ bucket j).card=4 := by decide +kernel
private theorem rank43 : ∀ j : Fin 81, j≠0 → j≠43 → j≠opposite[43]! → ((bucket 43) ∩ bucket j).card=4 := by decide +kernel
private theorem rank44 : ∀ j : Fin 81, j≠0 → j≠44 → j≠opposite[44]! → ((bucket 44) ∩ bucket j).card=4 := by decide +kernel
private theorem rank45 : ∀ j : Fin 81, j≠0 → j≠45 → j≠opposite[45]! → ((bucket 45) ∩ bucket j).card=4 := by decide +kernel
private theorem rank46 : ∀ j : Fin 81, j≠0 → j≠46 → j≠opposite[46]! → ((bucket 46) ∩ bucket j).card=4 := by decide +kernel
private theorem rank47 : ∀ j : Fin 81, j≠0 → j≠47 → j≠opposite[47]! → ((bucket 47) ∩ bucket j).card=4 := by decide +kernel
private theorem rank48 : ∀ j : Fin 81, j≠0 → j≠48 → j≠opposite[48]! → ((bucket 48) ∩ bucket j).card=4 := by decide +kernel
private theorem rank49 : ∀ j : Fin 81, j≠0 → j≠49 → j≠opposite[49]! → ((bucket 49) ∩ bucket j).card=4 := by decide +kernel
private theorem rank50 : ∀ j : Fin 81, j≠0 → j≠50 → j≠opposite[50]! → ((bucket 50) ∩ bucket j).card=4 := by decide +kernel
private theorem rank51 : ∀ j : Fin 81, j≠0 → j≠51 → j≠opposite[51]! → ((bucket 51) ∩ bucket j).card=4 := by decide +kernel
private theorem rank52 : ∀ j : Fin 81, j≠0 → j≠52 → j≠opposite[52]! → ((bucket 52) ∩ bucket j).card=4 := by decide +kernel
private theorem rank53 : ∀ j : Fin 81, j≠0 → j≠53 → j≠opposite[53]! → ((bucket 53) ∩ bucket j).card=4 := by decide +kernel
private theorem rank54 : ∀ j : Fin 81, j≠0 → j≠54 → j≠opposite[54]! → ((bucket 54) ∩ bucket j).card=4 := by decide +kernel
private theorem rank55 : ∀ j : Fin 81, j≠0 → j≠55 → j≠opposite[55]! → ((bucket 55) ∩ bucket j).card=4 := by decide +kernel
private theorem rank56 : ∀ j : Fin 81, j≠0 → j≠56 → j≠opposite[56]! → ((bucket 56) ∩ bucket j).card=4 := by decide +kernel
private theorem rank57 : ∀ j : Fin 81, j≠0 → j≠57 → j≠opposite[57]! → ((bucket 57) ∩ bucket j).card=4 := by decide +kernel
private theorem rank58 : ∀ j : Fin 81, j≠0 → j≠58 → j≠opposite[58]! → ((bucket 58) ∩ bucket j).card=4 := by decide +kernel
private theorem rank59 : ∀ j : Fin 81, j≠0 → j≠59 → j≠opposite[59]! → ((bucket 59) ∩ bucket j).card=4 := by decide +kernel
private theorem rank60 : ∀ j : Fin 81, j≠0 → j≠60 → j≠opposite[60]! → ((bucket 60) ∩ bucket j).card=4 := by decide +kernel
private theorem rank61 : ∀ j : Fin 81, j≠0 → j≠61 → j≠opposite[61]! → ((bucket 61) ∩ bucket j).card=4 := by decide +kernel
private theorem rank62 : ∀ j : Fin 81, j≠0 → j≠62 → j≠opposite[62]! → ((bucket 62) ∩ bucket j).card=4 := by decide +kernel
private theorem rank63 : ∀ j : Fin 81, j≠0 → j≠63 → j≠opposite[63]! → ((bucket 63) ∩ bucket j).card=4 := by decide +kernel
private theorem rank64 : ∀ j : Fin 81, j≠0 → j≠64 → j≠opposite[64]! → ((bucket 64) ∩ bucket j).card=4 := by decide +kernel
private theorem rank65 : ∀ j : Fin 81, j≠0 → j≠65 → j≠opposite[65]! → ((bucket 65) ∩ bucket j).card=4 := by decide +kernel
private theorem rank66 : ∀ j : Fin 81, j≠0 → j≠66 → j≠opposite[66]! → ((bucket 66) ∩ bucket j).card=4 := by decide +kernel
private theorem rank67 : ∀ j : Fin 81, j≠0 → j≠67 → j≠opposite[67]! → ((bucket 67) ∩ bucket j).card=4 := by decide +kernel
private theorem rank68 : ∀ j : Fin 81, j≠0 → j≠68 → j≠opposite[68]! → ((bucket 68) ∩ bucket j).card=4 := by decide +kernel
private theorem rank69 : ∀ j : Fin 81, j≠0 → j≠69 → j≠opposite[69]! → ((bucket 69) ∩ bucket j).card=4 := by decide +kernel
private theorem rank70 : ∀ j : Fin 81, j≠0 → j≠70 → j≠opposite[70]! → ((bucket 70) ∩ bucket j).card=4 := by decide +kernel
private theorem rank71 : ∀ j : Fin 81, j≠0 → j≠71 → j≠opposite[71]! → ((bucket 71) ∩ bucket j).card=4 := by decide +kernel
private theorem rank72 : ∀ j : Fin 81, j≠0 → j≠72 → j≠opposite[72]! → ((bucket 72) ∩ bucket j).card=4 := by decide +kernel
private theorem rank73 : ∀ j : Fin 81, j≠0 → j≠73 → j≠opposite[73]! → ((bucket 73) ∩ bucket j).card=4 := by decide +kernel
private theorem rank74 : ∀ j : Fin 81, j≠0 → j≠74 → j≠opposite[74]! → ((bucket 74) ∩ bucket j).card=4 := by decide +kernel
private theorem rank75 : ∀ j : Fin 81, j≠0 → j≠75 → j≠opposite[75]! → ((bucket 75) ∩ bucket j).card=4 := by decide +kernel
private theorem rank76 : ∀ j : Fin 81, j≠0 → j≠76 → j≠opposite[76]! → ((bucket 76) ∩ bucket j).card=4 := by decide +kernel
private theorem rank77 : ∀ j : Fin 81, j≠0 → j≠77 → j≠opposite[77]! → ((bucket 77) ∩ bucket j).card=4 := by decide +kernel
private theorem rank78 : ∀ j : Fin 81, j≠0 → j≠78 → j≠opposite[78]! → ((bucket 78) ∩ bucket j).card=4 := by decide +kernel
private theorem rank79 : ∀ j : Fin 81, j≠0 → j≠79 → j≠opposite[79]! → ((bucket 79) ∩ bucket j).card=4 := by decide +kernel
private theorem rank80 : ∀ j : Fin 81, j≠0 → j≠80 → j≠opposite[80]! → ((bucket 80) ∩ bucket j).card=4 := by decide +kernel
private theorem triCounts (i j : Fin 81) (iz : i≠0) (jz : j≠0) (diff : j≠i) (opp : j≠opposite[i.val]!) :
    ((bucket i) ∩ bucket j).card=4 := by
  fin_cases i
  · exact False.elim (iz rfl)
  · exact rank1 j jz diff opp
  · exact rank2 j jz diff opp
  · exact rank3 j jz diff opp
  · exact rank4 j jz diff opp
  · exact rank5 j jz diff opp
  · exact rank6 j jz diff opp
  · exact rank7 j jz diff opp
  · exact rank8 j jz diff opp
  · exact rank9 j jz diff opp
  · exact rank10 j jz diff opp
  · exact rank11 j jz diff opp
  · exact rank12 j jz diff opp
  · exact rank13 j jz diff opp
  · exact rank14 j jz diff opp
  · exact rank15 j jz diff opp
  · exact rank16 j jz diff opp
  · exact rank17 j jz diff opp
  · exact rank18 j jz diff opp
  · exact rank19 j jz diff opp
  · exact rank20 j jz diff opp
  · exact rank21 j jz diff opp
  · exact rank22 j jz diff opp
  · exact rank23 j jz diff opp
  · exact rank24 j jz diff opp
  · exact rank25 j jz diff opp
  · exact rank26 j jz diff opp
  · exact rank27 j jz diff opp
  · exact rank28 j jz diff opp
  · exact rank29 j jz diff opp
  · exact rank30 j jz diff opp
  · exact rank31 j jz diff opp
  · exact rank32 j jz diff opp
  · exact rank33 j jz diff opp
  · exact rank34 j jz diff opp
  · exact rank35 j jz diff opp
  · exact rank36 j jz diff opp
  · exact rank37 j jz diff opp
  · exact rank38 j jz diff opp
  · exact rank39 j jz diff opp
  · exact rank40 j jz diff opp
  · exact rank41 j jz diff opp
  · exact rank42 j jz diff opp
  · exact rank43 j jz diff opp
  · exact rank44 j jz diff opp
  · exact rank45 j jz diff opp
  · exact rank46 j jz diff opp
  · exact rank47 j jz diff opp
  · exact rank48 j jz diff opp
  · exact rank49 j jz diff opp
  · exact rank50 j jz diff opp
  · exact rank51 j jz diff opp
  · exact rank52 j jz diff opp
  · exact rank53 j jz diff opp
  · exact rank54 j jz diff opp
  · exact rank55 j jz diff opp
  · exact rank56 j jz diff opp
  · exact rank57 j jz diff opp
  · exact rank58 j jz diff opp
  · exact rank59 j jz diff opp
  · exact rank60 j jz diff opp
  · exact rank61 j jz diff opp
  · exact rank62 j jz diff opp
  · exact rank63 j jz diff opp
  · exact rank64 j jz diff opp
  · exact rank65 j jz diff opp
  · exact rank66 j jz diff opp
  · exact rank67 j jz diff opp
  · exact rank68 j jz diff opp
  · exact rank69 j jz diff opp
  · exact rank70 j jz diff opp
  · exact rank71 j jz diff opp
  · exact rank72 j jz diff opp
  · exact rank73 j jz diff opp
  · exact rank74 j jz diff opp
  · exact rank75 j jz diff opp
  · exact rank76 j jz diff opp
  · exact rank77 j jz diff opp
  · exact rank78 j jz diff opp
  · exact rank79 j jz diff opp
  · exact rank80 j jz diff opp

private theorem base : vec 0=0 := by decide +kernel
private theorem numInj : Function.Injective num := by
  intro x y eq
  rw [←decode x,←decode y,eq]
private theorem numNonzero (x : P) (hx : x≠0) : num x≠0 := by
  intro e
  exact hx ((decode x).symm.trans (by rw [e]; exact base))
private theorem oneRank (x : P) (hx : x≠0) : (annih x).card=13 := by
  have eq := readBucket (num x)
  rw [decode] at eq
  exact (congrArg Finset.card eq).trans (pairCounts (num x) (numNonzero x hx))
private theorem twoRank (x y : P) (hx : x≠0) (hy : y≠0) (ne : y≠x) (hn : y≠-x) :
    ((annih x) ∩ annih y).card=4 := by
  have ex := readBucket (num x)
  have ey := readBucket (num y)
  rw [decode] at ex ey
  rw [ex,ey]
  apply triCounts _ _ (numNonzero x hx) (numNonzero y hy) (fun h => ne (numInj h))
  intro eq
  apply hn
  calc y = vec (num y).val := (decode y).symm
       _ = vec (opposite[(num x).val]!).val := by rw [eq]
       _ = -x := by rw [negPoint,decode]
private def hits (d : D) (c : F) (t : Finset P) := ∀ v ∈ t, lvl d v=c
private instance (d : D) (c : F) (t : Finset P) : Decidable (hits d c t) := by unfold hits; infer_instance
private def incidence (t : Finset P) := ∑ d : D, ∑ c : F, if hits d c t then 1 else 0
private theorem countBySets (s : Finset P) (m : Nat) :
    (∑ d : D, ∑ c : F, (slice s d c).card.choose m) = ∑ t ∈ s.powersetCard m, incidence t := by
  have localCount (d : D) (c : F) : (slice s d c).card.choose m =
      ∑ t ∈ s.powersetCard m, if hits d c t then 1 else 0 := by
    rw [←Finset.card_powersetCard,←Finset.card_filter]
    congr 1
    ext t
    simp only [Finset.mem_powersetCard,Finset.mem_filter]
    constructor
    · rintro ⟨inc,len⟩
      exact ⟨⟨fun x hx => (Finset.mem_filter.mp (inc hx)).1,len⟩,fun x hx => (Finset.mem_filter.mp (inc hx)).2⟩
    · rintro ⟨⟨inc,len⟩,h⟩
      exact ⟨fun x hx => Finset.mem_filter.mpr ⟨inc hx,h x hx⟩,len⟩
  simp_rw [localCount]
  calc _ = ∑ d : D, ∑ t ∈ s.powersetCard m, ∑ c : F, if hits d c t then 1 else 0 := by
             apply Finset.sum_congr rfl
             intro d _
             rw [Finset.sum_comm]
       _ = _ := Finset.sum_comm
private theorem incidPair (x y : P) (xy : x≠y) : incidence {x,y}=13 := by
  have tab : ∀ a b : F, (∑ c : F, if a=c ∧ b=c then 1 else 0) =
       (if b=a then 1 else 0 : Nat) := by decide +kernel
  unfold incidence
  simp only [hits,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq,tab]
  rw [←Finset.card_filter]
  have eq : Finset.univ.filter (fun d => lvl d y=lvl d x) = annih (y-x) := by
    ext d
    simp [annih,lvl_sub,sub_eq_zero]
  rw [eq]
  exact oneRank _ (sub_ne_zero.mpr xy.symm)
private theorem incidTriple (x y z : P) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (off : x+y+z≠0) : incidence {x,y,z}=4 := by
  have tab : ∀ a b e : F, (∑ c : F, if a=c ∧ b=c ∧ e=c then 1 else 0) =
       (if b=a ∧ e=a then 1 else 0 : Nat) := by decide +kernel
  unfold incidence
  simp only [hits,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq,tab]
  rw [←Finset.card_filter]
  have eq : Finset.univ.filter (fun d => lvl d y=lvl d x ∧ lvl d z=lvl d x) = annih (y-x) ∩ annih (z-x) := by
    ext d
    simp [annih,lvl_sub,sub_eq_zero]
  rw [eq]
  apply twoRank _ _ (sub_ne_zero.mpr xy.symm) (sub_ne_zero.mpr xz.symm) (fun h => yz (sub_left_inj.mp h).symm)
  intro h
  apply off
  calc x+y+z = (z-x)+(y-x)+(x+x+x) := by abel
       _ = 0 := by rw [h,charV]; simp
private theorem twoSum (s : Finset P) :
    (∑ d : D, ∑ c : F, (slice s d c).card.choose 2) = s.card.choose 2 * 13 := by
  rw [countBySets,←Finset.card_powersetCard]
  calc _ = ∑ _t ∈ s.powersetCard 2, 13 := by
             apply Finset.sum_congr rfl
             intro t ht
             obtain ⟨x,y,ne,rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp ht).2
             exact incidPair x y ne
       _ = _ := by simp
private theorem threeSum (s : Finset P) (cap : IsCap s) :
    (∑ d : D, ∑ c : F, (slice s d c).card.choose 3) = s.card.choose 3 * 4 := by
  rw [countBySets,←Finset.card_powersetCard]
  calc _ = ∑ _t ∈ s.powersetCard 3, 4 := by
             apply Finset.sum_congr rfl
             intro t ht
             obtain ⟨incl,len⟩ := Finset.mem_powersetCard.mp ht
             obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := Finset.card_eq_three.mp len
             exact incidTriple x y z xy xz yz (cap x (incl (by simp)) y (incl (by simp)) z (incl (by simp)) xy xz yz)
       _ = _ := by simp
private theorem addThree (f : F → Nat) : (∑ i : F, f i) = f 0+f 1+f 2 := by
  rw [show (Finset.univ : Finset F)={0,1,2} from by decide]
  simp [Nat.add_assoc,show (0:F)≠1 from by decide,show (0:F)≠2 from by decide,show (1:F)≠2 from by decide]
private theorem smallCases : ∀ a b c : Fin 10, a.val+b.val+c.val=21 →
  let p := a.val.choose 2 + b.val.choose 2 + c.val.choose 2
  let t := a.val.choose 3 + b.val.choose 3 + c.val.choose 3
  16*p ≤ 3*t+693 ∧ (16*p=3*t+693 → p=63 ∨ p=75) := by decide +kernel
private theorem impossible (s : Finset P) (cap : IsCap s) (len : s.card=21) : False := by
  let p (d : D) := ∑ c : F, (slice s d c).card.choose 2
  let t (d : D) := ∑ c : F, (slice s d c).card.choose 3
  have ps : (∑ d : D, p d)=2730 := (twoSum s).trans (by rw [len]; decide)
  have ts : (∑ d : D, t d)=5320 := (threeSum s cap).trans (by rw [len]; decide)
  have test (d : D) : 16*p d ≤ 3*t d+693 ∧ (16*p d=3*t d+693 → p d=63 ∨ p d=75) := by
    have total : s.card = ∑ c : F, (slice s d c).card := Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    rw [len,addThree] at total
    let val (c : F) : Fin 10 := ⟨(slice s d c).card,Nat.lt_succ_of_le (sliceBound s cap d c)⟩
    have ok := smallCases (val 0) (val 1) (val 2) total.symm
    simpa only [p,t,addThree,val] using ok
  have eqsum : (∑ d : D, 16 * p d) = ∑ d : D, (3*t d+693) := by
    rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,ps,ts]
    decide
  have classes (d : D) : p d=63 ∨ p d=75 := by
    apply (test d).2
    apply le_antisymm (test d).1
    by_contra! strict
    have hlt := Finset.sum_lt_sum (s:=Finset.univ) (fun e _ => (test e).1) ⟨d,Finset.mem_univ d,strict⟩
    omega
  have express (d : D) : p d=63+12*(if p d=75 then 1 else 0) := by
    rcases classes d with h | h <;> rw [h] <;> decide
  have rewriteSum : (∑ d : D, p d) = ∑ d : D, (63+12*(if p d=75 then 1 else 0)) :=
    Finset.sum_congr rfl (fun d _ => express d)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,ps] at rewriteSum
  have constant : (∑ _d : D, (63:Nat))=2520 := by decide
  rw [constant] at rewriteSum
  omega
end SpaceFour
open SpaceFour
theorem Bounds.cap_4 : Bounds.cap_4.Statement := by
  intro s cap
  by_contra! large
  obtain ⟨t,sub,len⟩ := Finset.le_card_iff_exists_subset_card.mp (show 21≤s.card by omega)
  exact impossible t (fun x hx y hy z hz => cap x (sub hx) y (sub hy) z (sub hz)) len
