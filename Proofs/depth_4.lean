import Bounds.Statements
import Mathlib.Algebra.Order.BigOperators.Group.Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open LeapsInBounds.SortingNetwork
namespace DepthCertificate
private abbrev Wire := Nat → Nat
private abbrev Comp := Nat × Nat
private def tick (t : Wire) (c : Comp) (j : Nat) :=
  if j=c.1 ∨ j=c.2 then max (t c.1) (t c.2)+1 else t j
private theorem tick_mono (t : Wire) (c : Comp) (j : Nat) : t j ≤ tick t c j := by
  unfold tick
  split
  · rename_i h
    rcases h with rfl | rfl <;> omega
  · rfl
private theorem after_mono (cs : List Comp) (t : Wire) (j : Nat) : t j ≤ cs.foldl tick t j := by
  induction cs generalizing t with
  | nil => rfl
  | cons c cs ih => exact (tick_mono t c j).trans (ih (tick t c))
private def choices (n : Nat) : List Comp :=
  (List.range n).flatMap (fun i => ((List.range n).filter (· != i)).map (fun j => (i,j)))
private def sorted (n : Nat) (vs : List Wire) : Bool := vs.all fun v =>
  (List.range n).all fun i => (List.range n).all fun j => decide (i≤j → v i≤v j)
private def search (n d : Nat) : Nat → Wire → List Wire → Bool
  | 0, _, vs => sorted n vs
  | k+1, t, vs => sorted n vs || (choices n).any fun c =>
    decide (max (t c.1) (t c.2)+1 ≤ d) &&
    search n d k (tick t c) (vs.map (fun v => applyComparator v c))
private theorem volume (n : Nat) (cs : List Comp) (t : Wire) (net : IsNetwork n cs) :
    cs.length + ∑ j ∈ Finset.range n, t j ≤ ∑ j ∈ Finset.range n, cs.foldl tick t j := by
  induction cs generalizing t with
  | nil => simp
  | cons c cs ih =>
    have legal := net c (by simp)
    have more : ∑ j ∈ Finset.range n, t j < ∑ j ∈ Finset.range n, tick t c j :=
      Finset.sum_lt_sum (fun j _ => tick_mono t c j) ⟨c.1,Finset.mem_range.mpr legal.1,by
        simp [tick]⟩
    have tail := ih (tick t c) (fun z hz => net z (by simp [hz]))
    simp only [List.length_cons,List.foldl_cons]
    omega

private theorem reach (n d : Nat) (cs : List Comp) (net : IsNetwork n cs)
    (k : Nat) (len : cs.length ≤ k) (t : Wire) (vs : List Wire)
    (bound : ∀ j < n, cs.foldl tick t j ≤ d)
    (sortedOut : ∀ v ∈ vs, ∀ i j, i≤j → j < n → run cs v i ≤ run cs v j) :
    search n d k t vs = true := by
  induction k generalizing cs t vs with
  | zero =>
    have empty : cs=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst cs
    simpa only [search,sorted,List.all_eq_true,List.mem_range,decide_eq_true_eq] using (show ∀ v ∈ vs, ∀ i < n, ∀ j < n, i≤j → v i≤v j from
      fun v hv i _ j hj hij => sortedOut v hv i j hij hj)
  | succ k ih =>
    cases cs with
    | nil =>
      have h : sorted n vs = true := by
        simpa only [sorted,List.all_eq_true,List.mem_range,decide_eq_true_eq] using (show ∀ v ∈ vs, ∀ i < n, ∀ j < n, i≤j → v i≤v j from
          fun v hv i _ j hj hij => sortedOut v hv i j hij hj)
      simp [search,h]
    | cons c cs =>
      simp only [search,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
      right
      have legal := net c (by simp)
      have choice : c ∈ choices n := by
        apply List.mem_flatMap.mpr
        refine ⟨c.1,List.mem_range.mpr legal.1,List.mem_map.mpr ⟨c.2,?_,rfl⟩⟩
        simp [legal.2.1,Ne.symm legal.2.2]
      have limit := (after_mono cs (tick t c) c.1).trans (bound c.1 legal.1)
      refine ⟨c,choice,by simpa [tick] using limit,?_⟩
      apply ih cs (fun z hz => net z (by simp [hz])) (by simpa using len) _ _ bound
      intro v hv i j hij hj
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
      exact sortedOut u hu i j hij hj

private def rows (n : Nat) : List Wire := (List.range (2^n)).map fun x j => (x.testBit j).toNat
private theorem max_bound (xs : List Nat) (i : Nat) (h : i ∈ xs) : i≤xs.foldr max 0 := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)
private theorem lower (n d : Nat) (no : search n d (n*d) (fun _ => 0) (rows n) = false) :
    DepthLowerBound n (d+1) := by
  intro net hn hs
  by_contra! small
  have bound (j : Nat) (hj : j < n) : steps net j ≤ d := by
    have h := max_bound ((List.range n).map (steps net)) (steps net j)
      (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)
    change steps net j ≤ depth n net at h
    omega
  have vol := volume n net (fun _ => 0) hn
  have size : net.length ≤ n*d := calc
    _ ≤ ∑ j ∈ Finset.range n, steps net j := by
      change net.length ≤ ∑ j ∈ Finset.range n, net.foldl tick (fun _ => 0) j
      simpa using vol
    _ ≤ ∑ _j ∈ Finset.range n, d := Finset.sum_le_sum (fun j hj => bound j (Finset.mem_range.mp hj))
    _ = _ := by simp
  have ok := reach n d net hn (n*d) size (fun _ => 0) (rows n) bound
    (fun v _ i j hij hj => hs v i j hij hj)
  rw [no] at ok
  contradiction
end DepthCertificate

private theorem exhausted : DepthCertificate.search 4 2 (4*2) (fun _ => 0) (DepthCertificate.rows 4) = false := by decide +kernel
theorem Bounds.depth_4 : Bounds.depth_4.Statement := DepthCertificate.lower 4 2 exhausted
