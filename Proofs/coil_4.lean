import Bounds.Statements
import Mathlib.Data.Fintype.Pi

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

private def visit {V : Type} [DecidableEq V] (vs : List V) (adj : V → V → Bool)
    (cycle : Bool) (first : V) : Nat → List V → Bool
  | 0, _ => true
  | k+1, path => vs.any fun x => canAdd adj (cycle && decide (k = 0)) first x path &&
      visit vs adj cycle first k (x :: path)

private theorem visit_of_path {V : Type} [DecidableEq V] (vs : List V)
    (adj : V → V → Bool) (cycle : Bool) (p : Nat → V) (K : Nat)
    (mem : ∀ j < K, p j ∈ vs)
    (inj : ∀ j < K, ∀ i < j, p j ≠ p i)
    (near : ∀ j < K, ∀ i < j, j = i + 1 → adj (p j) (p i) = true)
    (far : ∀ j < K, ∀ i < j, j ≠ i+1 → ¬ (cycle = true ∧ j+1 = K ∧ i = 0) →
      adj (p j) (p i) = false)
    (k i : Nat) (len : i+k=K) : visit vs adj cycle (p 0) k (prev p i) = true := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [visit, List.any_eq_true, Bool.and_eq_true]
    refine ⟨p i, mem i (by omega), ?_, ?_⟩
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

private def verts := List.range 16
private def num (v : Fin 4 → Bool) : Nat := (List.finRange 4).foldr (fun i a => 2*a+(v i).toNat) 0
private def edges (a b : Nat) : Bool :=
  let d := a ^^^ b
  decide (d ≠ 0 ∧ (d &&& (d-1)) = 0)
private theorem inRange : ∀ v : Fin 4 → Bool, num v ∈ verts := by decide +kernel
private theorem oneToOne : ∀ u v : Fin 4 → Bool, num u = num v → u=v := by decide +kernel
private theorem equivEdge : ∀ u v : Fin 4 → Bool, edges (num u) (num v) = decide (hammingDist u v = 1) := by decide +kernel
private theorem exhausted : ∀ first : Fin 16, visit verts edges true first.val 8 [first.val] = false := by decide +kernel
end WalkCertificate
open WalkCertificate
theorem Bounds.coil_4 : Bounds.coil_4.Statement := by
  intro m path hp
  by_contra contra
  have big : 9 ≤ m := by omega
  let p (j : Nat) := path ⟨j % m, Nat.mod_lt _ (by omega)⟩
  have taken (j : Nat) (hj : j < 9) : p j = path ⟨j,Nat.lt_of_lt_of_le hj big⟩ := by
    unfold p
    congr 1
    apply Fin.ext
    exact Nat.mod_eq_of_lt (by omega)
  have ok := visit_of_path verts edges true (fun j => num (p j)) 9 (by
    intro j _
    exact inRange _) (by
    intro j hj i hi
    change num (p j) ≠ num (p i)
    rw [taken j hj, taken i (by omega)]
    intro eq
    replace eq := oneToOne _ _ eq
    have e := hp.2.1 eq
    have v : j = i := congrArg Fin.val e
    omega) (by
    intro j hj i hi h
    change edges (num (p j)) (num (p i)) = _
    rw [equivEdge, taken j hj, taken i (by omega)]
    apply decide_eq_true
    apply (hp.2.2 _ _).mpr
    right
    change (i+1) % m = j
    rw [Nat.mod_eq_of_lt (by omega)]
    omega) (by
    intro j hj i hi h gap
    change edges (num (p j)) (num (p i)) = _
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
      omega) 8 1 (by decide)
  change visit verts edges true (num (p 0)) 8 [num (p 0)] = true at ok
  have inB := List.mem_range.mp (inRange (p 0))
  rw [exhausted ⟨_,inB⟩] at ok
  contradiction
