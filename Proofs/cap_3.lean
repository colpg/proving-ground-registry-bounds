import Bounds.Statements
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
