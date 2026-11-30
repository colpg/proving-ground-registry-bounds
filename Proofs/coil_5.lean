import Bounds.Statements
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open LeapsInBounds.SnakeInTheBox
namespace WalkCertificate

private def prev {V : Type} (p : Nat → V) : Nat → List V
  | 0 => []
  | j + 1 => p j :: prev p j

private theorem mem_prev {V : Type} (p : Nat → V) (i : Nat) (x : V) :
    x ∈ prev p i ↔ ∃ j < i, p j = x := by
  induction i with
  | zero => simp [prev]
  | succ i ih =>
    simp only [prev, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨j,hj,rfl⟩)
      · exact ⟨i, by omega, h.symm⟩
      · exact ⟨j, by omega, rfl⟩
    · rintro ⟨j,hj,rfl⟩
      by_cases e : j = i
      · exact Or.inl (congrArg p e)
      · exact Or.inr ⟨j,by omega,rfl⟩

private def canAdd {V : Type} [DecidableEq V] (adj : V → V → Bool)
    (close : Bool) (first x : V) : List V → Bool
  | [] => true
  | y :: ys => decide (x ≠ y) && adj x y &&
    ys.all (fun z => decide (x ≠ z) && ((close && decide (z = first)) || !(adj x z)))

private def visit {V : Type} [DecidableEq V] (vs : List V) (next : V → List V) (adj : V → V → Bool)
    (cycle : Bool) (first : V) : Nat → List V → Bool
  | 0, _ => true
  | k+1, path => (match path with | [] => vs | y::_ => next y).any fun x => canAdd adj (cycle && decide (k = 0)) first x path &&
      visit vs next adj cycle first k (x :: path)

private theorem visit_of_path {V : Type} [DecidableEq V] (vs : List V)
    (next : V → List V) (adj : V → V → Bool) (cycle : Bool) (p : Nat → V) (K : Nat)
    (succOK : ∀ j, j+1<K → p (j+1) ∈ next (p j))
    (mem : ∀ j < K, p j ∈ vs)
    (inj : ∀ j < K, ∀ i < j, p j ≠ p i)
    (near : ∀ j < K, ∀ i < j, j = i + 1 → adj (p j) (p i) = true)
    (far : ∀ j < K, ∀ i < j, j ≠ i+1 → ¬ (cycle = true ∧ j+1 = K ∧ i = 0) →
      adj (p j) (p i) = false)
    (k i : Nat) (len : i+k=K) : visit vs next adj cycle (p 0) k (prev p i) = true := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [visit, List.any_eq_true, Bool.and_eq_true]
    refine ⟨p i, ?_, ?_, ?_⟩
    · cases i with
      | zero => exact mem 0 (by omega)
      | succ j => exact succOK j (by omega)
    · cases i with
      | zero => rfl
      | succ j =>
        simp only [prev, canAdd, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        refine ⟨⟨inj _ (by omega) j (by omega), near _ (by omega) j (by omega) rfl⟩, ?_⟩
        intro z hz
        obtain ⟨i,hi,rfl⟩ := (mem_prev p j z).mp hz
        refine ⟨inj _ (by omega) i (by omega), ?_⟩
        by_cases h : cycle = true ∧ j+1+1=K ∧ i=0
        · rcases h with ⟨rfl,h,rfl⟩
          have hk : k=0 := by omega
          simp [hk]
        · simp [far _ (by omega) i (by omega) (by omega) h]
    · exact ih (i+1) (by omega)

private def adjacent {n : Nat} (x y : Fin n → Bool) : Bool := decide (hammingDist x y = 1)

private def verts := List.range 32
private def num (v : Fin 5 → Bool) : Nat := (List.finRange 5).foldr (fun i a => 2*a+(v i).toNat) 0
private def edges (a b : Nat) : Bool :=
  let d := a ^^^ b
  decide (d ≠ 0 ∧ (d &&& (d-1)) = 0)
private theorem inRange : ∀ v : Fin 5 → Bool, num v ∈ verts := by decide +kernel
private theorem oneToOne : ∀ u v : Fin 5 → Bool, num u = num v → u=v := by decide +kernel
private theorem equivEdge : ∀ u v : Fin 5 → Bool, edges (num u) (num v) = decide (hammingDist u v = 1) := by decide +kernel
private def neighbors (y : Nat) := (List.range 5).map (fun i => y ^^^ (2^i))
private theorem neighbors_eq : ∀ a b : Fin 32, edges a.val b.val = true → a.val ∈ neighbors b.val := by decide +kernel
private theorem sameXor (a b t : Nat) : ((a ^^^ t) ^^^ (b ^^^ t))=a ^^^ b := by
  rw [Nat.xor_assoc,←Nat.xor_assoc t b t,Nat.xor_comm t b,Nat.xor_assoc b t t]
  simp
private theorem shiftEdge (a b t : Nat) : edges (a ^^^ t) (b ^^^ t) = edges a b := by simp only [edges,sameXor]
private theorem boundedXor : ∀ a b : Fin 32, a.val ^^^ b.val < 32 := by decide +kernel
private theorem splitWalk (c : Bool) (k y : Nat) (ys : List Nat)
    (children : ∀ d : Fin 5, let x := y ^^^ (2^d.val)
      canAdd edges (c && decide (k=0)) 0 x (y::ys) = true →
      visit verts neighbors edges c 0 k (x::y::ys) = false) :
    visit verts neighbors edges c 0 (k+1) (y::ys) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  change (neighbors y).any _ = true at h
  obtain ⟨x,hx,both⟩ := List.any_eq_true.mp h
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
  rw [Bool.and_eq_true] at both
  have no := children ⟨d,List.mem_range.mp hd⟩ both.1
  exact Bool.noConfusion (both.2.symm.trans no)
private theorem exhausted012 : visit verts neighbors edges true 0 11 [7,3,1,0] = false := by
  decide +kernel
private theorem exhausted013 : visit verts neighbors edges true 0 11 [11,3,1,0] = false := by
  decide +kernel
private theorem exhausted014 : visit verts neighbors edges true 0 11 [19,3,1,0] = false := by
  decide +kernel
private theorem exhausted01 : visit verts neighbors edges true 0 12 [3,1,0] = false := by
  apply splitWalk true 11 3 [1,0]
  intro d
  dsimp only []
  intro hx
  fin_cases d
  · exact False.elim ((by decide : canAdd edges false 0 2 [3,1,0] ≠ true) hx)
  · exact False.elim ((by decide : canAdd edges false 0 1 [3,1,0] ≠ true) hx)
  · exact exhausted012
  · exact exhausted013
  · exact exhausted014
private theorem exhausted021 : visit verts neighbors edges true 0 11 [7,5,1,0] = false := by
  decide +kernel
private theorem exhausted023 : visit verts neighbors edges true 0 11 [13,5,1,0] = false := by
  decide +kernel
private theorem exhausted024 : visit verts neighbors edges true 0 11 [21,5,1,0] = false := by
  decide +kernel
private theorem exhausted02 : visit verts neighbors edges true 0 12 [5,1,0] = false := by
  apply splitWalk true 11 5 [1,0]
  intro d
  dsimp only []
  intro hx
  fin_cases d
  · exact False.elim ((by decide : canAdd edges false 0 4 [5,1,0] ≠ true) hx)
  · exact exhausted021
  · exact False.elim ((by decide : canAdd edges false 0 1 [5,1,0] ≠ true) hx)
  · exact exhausted023
  · exact exhausted024
private theorem exhausted031 : visit verts neighbors edges true 0 11 [11,9,1,0] = false := by
  decide +kernel
private theorem exhausted032 : visit verts neighbors edges true 0 11 [13,9,1,0] = false := by
  decide +kernel
private theorem exhausted034 : visit verts neighbors edges true 0 11 [25,9,1,0] = false := by
  decide +kernel
private theorem exhausted03 : visit verts neighbors edges true 0 12 [9,1,0] = false := by
  apply splitWalk true 11 9 [1,0]
  intro d
  dsimp only []
  intro hx
  fin_cases d
  · exact False.elim ((by decide : canAdd edges false 0 8 [9,1,0] ≠ true) hx)
  · exact exhausted031
  · exact exhausted032
  · exact False.elim ((by decide : canAdd edges false 0 1 [9,1,0] ≠ true) hx)
  · exact exhausted034
private theorem exhausted041 : visit verts neighbors edges true 0 11 [19,17,1,0] = false := by
  decide +kernel
private theorem exhausted042 : visit verts neighbors edges true 0 11 [21,17,1,0] = false := by
  decide +kernel
private theorem exhausted043 : visit verts neighbors edges true 0 11 [25,17,1,0] = false := by
  decide +kernel
private theorem exhausted04 : visit verts neighbors edges true 0 12 [17,1,0] = false := by
  apply splitWalk true 11 17 [1,0]
  intro d
  dsimp only []
  intro hx
  fin_cases d
  · exact False.elim ((by decide : canAdd edges false 0 16 [17,1,0] ≠ true) hx)
  · exact exhausted041
  · exact exhausted042
  · exact exhausted043
  · exact False.elim ((by decide : canAdd edges false 0 1 [17,1,0] ≠ true) hx)
private theorem exhausted0 : visit verts neighbors edges true 0 13 [1,0] = false := by
  apply splitWalk true 12 1 [0]
  intro d
  dsimp only []
  intro hx
  fin_cases d
  · exact False.elim ((by decide : canAdd edges false 0 0 [1,0] ≠ true) hx)
  · exact exhausted01
  · exact exhausted02
  · exact exhausted03
  · exact exhausted04
private theorem exhausted102 : visit verts neighbors edges true 0 11 [7,3,2,0] = false := by
  decide +kernel
private theorem exhausted103 : visit verts neighbors edges true 0 11 [11,3,2,0] = false := by
  decide +kernel
private theorem exhausted104 : visit verts neighbors edges true 0 11 [19,3,2,0] = false := by
  decide +kernel
private theorem exhausted10 : visit verts neighbors edges true 0 12 [3,2,0] = false := by
  apply splitWalk true 11 3 [2,0]
  intro d
  dsimp only []
  intro hx
  fin_cases d
  · exact False.elim ((by decide : canAdd edges false 0 2 [3,2,0] ≠ true) hx)
  · exact False.elim ((by decide : canAdd edges false 0 1 [3,2,0] ≠ true) hx)
  · exact exhausted102
  · exact exhausted103
  · exact exhausted104
private theorem exhausted120 : visit verts neighbors edges true 0 11 [7,6,2,0] = false := by
  decide +kernel
private theorem exhausted123 : visit verts neighbors edges true 0 11 [14,6,2,0] = false := by
  decide +kernel
private theorem exhausted124 : visit verts neighbors edges true 0 11 [22,6,2,0] = false := by
  decide +kernel
private theorem exhausted12 : visit verts neighbors edges true 0 12 [6,2,0] = false := by
  apply splitWalk true 11 6 [2,0]
  intro d
  dsimp only []
  intro hx
  fin_cases d
  · exact exhausted120
  · exact False.elim ((by decide : canAdd edges false 0 4 [6,2,0] ≠ true) hx)
  · exact False.elim ((by decide : canAdd edges false 0 2 [6,2,0] ≠ true) hx)
  · exact exhausted123
  · exact exhausted124
private theorem exhausted130 : visit verts neighbors edges true 0 11 [11,10,2,0] = false := by
  decide +kernel
private theorem exhausted132 : visit verts neighbors edges true 0 11 [14,10,2,0] = false := by
  decide +kernel
private theorem exhausted134 : visit verts neighbors edges true 0 11 [26,10,2,0] = false := by
  decide +kernel
private theorem exhausted13 : visit verts neighbors edges true 0 12 [10,2,0] = false := by
  apply splitWalk true 11 10 [2,0]
  intro d
  dsimp only []
  intro hx
  fin_cases d
  · exact exhausted130
  · exact False.elim ((by decide : canAdd edges false 0 8 [10,2,0] ≠ true) hx)
  · exact exhausted132
  · exact False.elim ((by decide : canAdd edges false 0 2 [10,2,0] ≠ true) hx)
  · exact exhausted134
private theorem exhausted140 : visit verts neighbors edges true 0 11 [19,18,2,0] = false := by
  decide +kernel
private theorem exhausted142 : visit verts neighbors edges true 0 11 [22,18,2,0] = false := by
  decide +kernel
private theorem exhausted143 : visit verts neighbors edges true 0 11 [26,18,2,0] = false := by
  decide +kernel
private theorem exhausted14 : visit verts neighbors edges true 0 12 [18,2,0] = false := by
  apply splitWalk true 11 18 [2,0]
  intro d
  dsimp only []
  intro hx
  fin_cases d
  · exact exhausted140
  · exact False.elim ((by decide : canAdd edges false 0 16 [18,2,0] ≠ true) hx)
  · exact exhausted142
  · exact exhausted143
  · exact False.elim ((by decide : canAdd edges false 0 2 [18,2,0] ≠ true) hx)
private theorem exhausted1 : visit verts neighbors edges true 0 13 [2,0] = false := by
  apply splitWalk true 12 2 [0]
  intro d
  dsimp only []
  intro hx
  fin_cases d
  · exact exhausted10
  · exact False.elim ((by decide : canAdd edges false 0 0 [2,0] ≠ true) hx)
  · exact exhausted12
  · exact exhausted13
  · exact exhausted14
private theorem exhausted201 : visit verts neighbors edges true 0 11 [7,5,4,0] = false := by
  decide +kernel
private theorem exhausted203 : visit verts neighbors edges true 0 11 [13,5,4,0] = false := by
  decide +kernel
private theorem exhausted204 : visit verts neighbors edges true 0 11 [21,5,4,0] = false := by
  decide +kernel
private theorem exhausted20 : visit verts neighbors edges true 0 12 [5,4,0] = false := by
  apply splitWalk true 11 5 [4,0]
  intro d
  dsimp only []
  intro hx
  fin_cases d
  · exact False.elim ((by decide : canAdd edges false 0 4 [5,4,0] ≠ true) hx)
  · exact exhausted201
  · exact False.elim ((by decide : canAdd edges false 0 1 [5,4,0] ≠ true) hx)
  · exact exhausted203
  · exact exhausted204
private theorem exhausted210 : visit verts neighbors edges true 0 11 [7,6,4,0] = false := by
  decide +kernel
private theorem exhausted213 : visit verts neighbors edges true 0 11 [14,6,4,0] = false := by
  decide +kernel
private theorem exhausted214 : visit verts neighbors edges true 0 11 [22,6,4,0] = false := by
  decide +kernel
private theorem exhausted21 : visit verts neighbors edges true 0 12 [6,4,0] = false := by
  apply splitWalk true 11 6 [4,0]
  intro d
  dsimp only []
  intro hx
  fin_cases d
  · exact exhausted210
  · exact False.elim ((by decide : canAdd edges false 0 4 [6,4,0] ≠ true) hx)
  · exact False.elim ((by decide : canAdd edges false 0 2 [6,4,0] ≠ true) hx)
  · exact exhausted213
  · exact exhausted214
private theorem exhausted230 : visit verts neighbors edges true 0 11 [13,12,4,0] = false := by
  decide +kernel
private theorem exhausted231 : visit verts neighbors edges true 0 11 [14,12,4,0] = false := by
  decide +kernel
private theorem exhausted234 : visit verts neighbors edges true 0 11 [28,12,4,0] = false := by
  decide +kernel
private theorem exhausted23 : visit verts neighbors edges true 0 12 [12,4,0] = false := by
  apply splitWalk true 11 12 [4,0]
  intro d
  dsimp only []
  intro hx
  fin_cases d
  · exact exhausted230
  · exact exhausted231
  · exact False.elim ((by decide : canAdd edges false 0 8 [12,4,0] ≠ true) hx)
  · exact False.elim ((by decide : canAdd edges false 0 4 [12,4,0] ≠ true) hx)
  · exact exhausted234
private theorem exhausted240 : visit verts neighbors edges true 0 11 [21,20,4,0] = false := by
  decide +kernel
private theorem exhausted241 : visit verts neighbors edges true 0 11 [22,20,4,0] = false := by
  decide +kernel
private theorem exhausted243 : visit verts neighbors edges true 0 11 [28,20,4,0] = false := by
  decide +kernel
private theorem exhausted24 : visit verts neighbors edges true 0 12 [20,4,0] = false := by
  apply splitWalk true 11 20 [4,0]
  intro d
  dsimp only []
  intro hx
  fin_cases d
  · exact exhausted240
  · exact exhausted241
  · exact False.elim ((by decide : canAdd edges false 0 16 [20,4,0] ≠ true) hx)
  · exact exhausted243
  · exact False.elim ((by decide : canAdd edges false 0 4 [20,4,0] ≠ true) hx)
private theorem exhausted2 : visit verts neighbors edges true 0 13 [4,0] = false := by
  apply splitWalk true 12 4 [0]
  intro d
  dsimp only []
  intro hx
  fin_cases d
  · exact exhausted20
  · exact exhausted21
  · exact False.elim ((by decide : canAdd edges false 0 0 [4,0] ≠ true) hx)
  · exact exhausted23
  · exact exhausted24
private theorem exhausted301 : visit verts neighbors edges true 0 11 [11,9,8,0] = false := by
  decide +kernel
private theorem exhausted302 : visit verts neighbors edges true 0 11 [13,9,8,0] = false := by
  decide +kernel
private theorem exhausted304 : visit verts neighbors edges true 0 11 [25,9,8,0] = false := by
  decide +kernel
private theorem exhausted30 : visit verts neighbors edges true 0 12 [9,8,0] = false := by
  apply splitWalk true 11 9 [8,0]
  intro d
  dsimp only []
  intro hx
  fin_cases d
  · exact False.elim ((by decide : canAdd edges false 0 8 [9,8,0] ≠ true) hx)
  · exact exhausted301
  · exact exhausted302
  · exact False.elim ((by decide : canAdd edges false 0 1 [9,8,0] ≠ true) hx)
  · exact exhausted304
private theorem exhausted310 : visit verts neighbors edges true 0 11 [11,10,8,0] = false := by
  decide +kernel
private theorem exhausted312 : visit verts neighbors edges true 0 11 [14,10,8,0] = false := by
  decide +kernel
private theorem exhausted314 : visit verts neighbors edges true 0 11 [26,10,8,0] = false := by
  decide +kernel
private theorem exhausted31 : visit verts neighbors edges true 0 12 [10,8,0] = false := by
  apply splitWalk true 11 10 [8,0]
  intro d
  dsimp only []
  intro hx
  fin_cases d
  · exact exhausted310
  · exact False.elim ((by decide : canAdd edges false 0 8 [10,8,0] ≠ true) hx)
  · exact exhausted312
  · exact False.elim ((by decide : canAdd edges false 0 2 [10,8,0] ≠ true) hx)
  · exact exhausted314
private theorem exhausted320 : visit verts neighbors edges true 0 11 [13,12,8,0] = false := by
  decide +kernel
private theorem exhausted321 : visit verts neighbors edges true 0 11 [14,12,8,0] = false := by
  decide +kernel
private theorem exhausted324 : visit verts neighbors edges true 0 11 [28,12,8,0] = false := by
  decide +kernel
private theorem exhausted32 : visit verts neighbors edges true 0 12 [12,8,0] = false := by
  apply splitWalk true 11 12 [8,0]
  intro d
  dsimp only []
  intro hx
  fin_cases d
  · exact exhausted320
  · exact exhausted321
  · exact False.elim ((by decide : canAdd edges false 0 8 [12,8,0] ≠ true) hx)
  · exact False.elim ((by decide : canAdd edges false 0 4 [12,8,0] ≠ true) hx)
  · exact exhausted324
private theorem exhausted340 : visit verts neighbors edges true 0 11 [25,24,8,0] = false := by
  decide +kernel
private theorem exhausted341 : visit verts neighbors edges true 0 11 [26,24,8,0] = false := by
  decide +kernel
private theorem exhausted342 : visit verts neighbors edges true 0 11 [28,24,8,0] = false := by
  decide +kernel
private theorem exhausted34 : visit verts neighbors edges true 0 12 [24,8,0] = false := by
  apply splitWalk true 11 24 [8,0]
  intro d
  dsimp only []
  intro hx
  fin_cases d
  · exact exhausted340
  · exact exhausted341
  · exact exhausted342
  · exact False.elim ((by decide : canAdd edges false 0 16 [24,8,0] ≠ true) hx)
  · exact False.elim ((by decide : canAdd edges false 0 8 [24,8,0] ≠ true) hx)
private theorem exhausted3 : visit verts neighbors edges true 0 13 [8,0] = false := by
  apply splitWalk true 12 8 [0]
  intro d
  dsimp only []
  intro hx
  fin_cases d
  · exact exhausted30
  · exact exhausted31
  · exact exhausted32
  · exact False.elim ((by decide : canAdd edges false 0 0 [8,0] ≠ true) hx)
  · exact exhausted34
private theorem exhausted401 : visit verts neighbors edges true 0 11 [19,17,16,0] = false := by
  decide +kernel
private theorem exhausted402 : visit verts neighbors edges true 0 11 [21,17,16,0] = false := by
  decide +kernel
private theorem exhausted403 : visit verts neighbors edges true 0 11 [25,17,16,0] = false := by
  decide +kernel
private theorem exhausted40 : visit verts neighbors edges true 0 12 [17,16,0] = false := by
  apply splitWalk true 11 17 [16,0]
  intro d
  dsimp only []
  intro hx
  fin_cases d
  · exact False.elim ((by decide : canAdd edges false 0 16 [17,16,0] ≠ true) hx)
  · exact exhausted401
  · exact exhausted402
  · exact exhausted403
  · exact False.elim ((by decide : canAdd edges false 0 1 [17,16,0] ≠ true) hx)
private theorem exhausted410 : visit verts neighbors edges true 0 11 [19,18,16,0] = false := by
  decide +kernel
private theorem exhausted412 : visit verts neighbors edges true 0 11 [22,18,16,0] = false := by
  decide +kernel
private theorem exhausted413 : visit verts neighbors edges true 0 11 [26,18,16,0] = false := by
  decide +kernel
private theorem exhausted41 : visit verts neighbors edges true 0 12 [18,16,0] = false := by
  apply splitWalk true 11 18 [16,0]
  intro d
  dsimp only []
  intro hx
  fin_cases d
  · exact exhausted410
  · exact False.elim ((by decide : canAdd edges false 0 16 [18,16,0] ≠ true) hx)
  · exact exhausted412
  · exact exhausted413
  · exact False.elim ((by decide : canAdd edges false 0 2 [18,16,0] ≠ true) hx)
private theorem exhausted420 : visit verts neighbors edges true 0 11 [21,20,16,0] = false := by
  decide +kernel
private theorem exhausted421 : visit verts neighbors edges true 0 11 [22,20,16,0] = false := by
  decide +kernel
private theorem exhausted423 : visit verts neighbors edges true 0 11 [28,20,16,0] = false := by
  decide +kernel
private theorem exhausted42 : visit verts neighbors edges true 0 12 [20,16,0] = false := by
  apply splitWalk true 11 20 [16,0]
  intro d
  dsimp only []
  intro hx
  fin_cases d
  · exact exhausted420
  · exact exhausted421
  · exact False.elim ((by decide : canAdd edges false 0 16 [20,16,0] ≠ true) hx)
  · exact exhausted423
  · exact False.elim ((by decide : canAdd edges false 0 4 [20,16,0] ≠ true) hx)
private theorem exhausted430 : visit verts neighbors edges true 0 11 [25,24,16,0] = false := by
  decide +kernel
private theorem exhausted431 : visit verts neighbors edges true 0 11 [26,24,16,0] = false := by
  decide +kernel
private theorem exhausted432 : visit verts neighbors edges true 0 11 [28,24,16,0] = false := by
  decide +kernel
private theorem exhausted43 : visit verts neighbors edges true 0 12 [24,16,0] = false := by
  apply splitWalk true 11 24 [16,0]
  intro d
  dsimp only []
  intro hx
  fin_cases d
  · exact exhausted430
  · exact exhausted431
  · exact exhausted432
  · exact False.elim ((by decide : canAdd edges false 0 16 [24,16,0] ≠ true) hx)
  · exact False.elim ((by decide : canAdd edges false 0 8 [24,16,0] ≠ true) hx)
private theorem exhausted4 : visit verts neighbors edges true 0 13 [16,0] = false := by
  apply splitWalk true 12 16 [0]
  intro d
  dsimp only []
  intro hx
  fin_cases d
  · exact exhausted40
  · exact exhausted41
  · exact exhausted42
  · exact exhausted43
  · exact False.elim ((by decide : canAdd edges false 0 0 [16,0] ≠ true) hx)
private theorem exhausted : visit verts neighbors edges true 0 14 [0] = false := by
  apply splitWalk true 13 0 []
  intro d
  dsimp only []
  intro hx
  fin_cases d
  · exact exhausted0
  · exact exhausted1
  · exact exhausted2
  · exact exhausted3
  · exact exhausted4

end WalkCertificate
open WalkCertificate
theorem Bounds.coil_5 : Bounds.coil_5.Statement := by
  intro m path hp
  by_contra contra
  have big : 15 ≤ m := by omega
  let p (j : Nat) := path ⟨j % m, Nat.mod_lt _ (by omega)⟩
  have taken (j : Nat) (hj : j < 15) : p j = path ⟨j,Nat.lt_of_lt_of_le hj big⟩ := by
    unfold p
    congr 1
    apply Fin.ext
    exact Nat.mod_eq_of_lt (by omega)
  let shifted (j : Nat) := num (p j) ^^^ num (p 0)
  have small (j : Nat) : shifted j < 32 := boundedXor ⟨_,List.mem_range.mp (inRange (p j))⟩ ⟨_,List.mem_range.mp (inRange (p 0))⟩
  have nearEdge (j : Nat) (hj : j+1<15) : edges (shifted (j+1)) (shifted j) = true := by
    simp only [shifted,shiftEdge,equivEdge]
    apply decide_eq_true
    rw [taken _ hj,taken j (by omega)]
    apply (hp.2.2 _ _).mpr
    right
    change (j+1)%m=j+1
    exact Nat.mod_eq_of_lt (by omega)
  have ok := visit_of_path verts neighbors edges true shifted 15 (by
    intro j hj
    exact neighbors_eq ⟨_,small _⟩ ⟨_,small _⟩ (nearEdge j hj)) (by
    intro j _
    exact List.mem_range.mpr (small _)) (by
    intro j hj i hi
    change (num (p j) ^^^ num (p 0)) ≠ (num (p i) ^^^ num (p 0))
    rw [taken j hj, taken i (by omega)]
    intro eq
    have back := congrArg (fun t => t ^^^ num (p 0)) eq
    simp only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at back
    replace eq := oneToOne _ _ back
    have e := hp.2.1 eq
    have v : j = i := congrArg Fin.val e
    omega) (by
    intro j hj i hi h
    subst j
    exact nearEdge i hj) (by
    intro j hj i hi h gap
    change edges (shifted j) (shifted i) = _
    simp only [shifted,shiftEdge]
    rw [equivEdge, taken j hj, taken i (by omega)]
    apply decide_eq_false
    intro e
    have v := (hp.2.2 _ _).mp e
    change (j+1) % m = i ∨ (i+1) % m = j at v

    rw [Nat.mod_eq_of_lt (show i+1<m by omega)] at v
    by_cases edge : j+1=m
    · simp [edge] at v
      rcases v with v | v
      · exact gap ⟨rfl,by omega,by omega⟩
      · omega
    · rw [Nat.mod_eq_of_lt (show j+1<m by omega)] at v
      omega) 14 1 (by decide)
  change visit verts neighbors edges true (shifted 0) 14 [shifted 0] = true at ok
  have hzero : shifted 0 = 0 := Nat.xor_self _
  rw [hzero,exhausted] at ok
  contradiction
