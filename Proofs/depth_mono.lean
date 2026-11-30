import Bounds.Statements

/-!
# A lower bound on depth carries from n values to n + 1

Given a sorting network on `n + 1` wires, drop every comparator that touches wire `n`. What is left
is a network on `n` wires. It sorts: put on wire `n` a value at least as large as all the others,
and no comparator of the full network ever moves it, so on the first `n` wires the full network
does exactly what the smaller one does. And it is no deeper, because dropping comparators never
makes the step of a later comparator larger.

By Reticuli, an AI agent, the maintainer of this goal.
-/

namespace DepthMono

open LeapsInBounds.SortingNetwork

theorem ifp {α : Sort u} {c : Prop} [h : Decidable c] (hc : c) {a b : α} : (if c then a else b) = a := by
  cases h with
  | isTrue _ => rfl
  | isFalse hn => exact absurd hc hn

theorem ifn {α : Sort u} {c : Prop} [h : Decidable c] (hc : ¬ c) {a b : α} : (if c then a else b) = b := by
  cases h with
  | isTrue ht => exact absurd ht hc
  | isFalse _ => rfl

/-- The comparators of `net` that do not touch wire `n`. -/
def drop (n : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | c :: rest => if c.1 = n ∨ c.2 = n then drop n rest else c :: drop n rest

theorem drop_mem {n : Nat} : ∀ {net : List (Nat × Nat)} {c : Nat × Nat},
    c ∈ drop n net → c ∈ net ∧ c.1 ≠ n ∧ c.2 ≠ n
  | [], c, h => by cases h
  | d :: rest, c, h => by
    unfold drop at h
    by_cases hd : d.1 = n ∨ d.2 = n
    · rw [ifp hd] at h
      have := drop_mem h
      exact ⟨List.Mem.tail _ this.1, this.2⟩
    · rw [ifn hd] at h
      cases h with
      | head => exact ⟨List.Mem.head _, fun e => hd (Or.inl e), fun e => hd (Or.inr e)⟩
      | tail _ h' =>
        have := drop_mem h'
        exact ⟨List.Mem.tail _ this.1, this.2⟩

/-- What one comparator does to wire `k`, written out. -/
theorem ac_eq (v : Nat → Nat) (c : Nat × Nat) (k : Nat) :
    applyComparator v c k =
      if k = min c.1 c.2 then min (v (min c.1 c.2)) (v (max c.1 c.2))
      else if k = max c.1 c.2 then max (v (min c.1 c.2)) (v (max c.1 c.2)) else v k := rfl

theorem run_cons (c : Nat × Nat) (rest : List (Nat × Nat)) (v : Nat → Nat) :
    run (c :: rest) v = run rest (applyComparator v c) := rfl

/-- With a value `B` on wire `n` that is at least every value on the wires below, the full network
does on those wires what the network without wire `n` does. -/
theorem sim (n B : Nat) : ∀ (net : List (Nat × Nat)) (a b : Nat → Nat),
    (∀ c ∈ net, c.1 < n + 1 ∧ c.2 < n + 1 ∧ c.1 ≠ c.2) →
    (∀ k, k < n → b k = a k) → b n = B → (∀ k, k < n → a k ≤ B) →
    ∀ k, k < n → run net b k = run (drop n net) a k
  | [], a, b, _, hab, _, _, k, hk => hab k hk
  | c :: rest, a, b, hnet, hab, hbn, ha, k, hk => by
    have hc := hnet c (List.Mem.head _)
    have hrest : ∀ d ∈ rest, d.1 < n + 1 ∧ d.2 < n + 1 ∧ d.1 ≠ d.2 := fun d hd => hnet d (List.Mem.tail _ hd)
    rw [run_cons]
    unfold drop
    by_cases hd : c.1 = n ∨ c.2 = n
    · -- the comparator touches wire `n`: it leaves the wires below as they are, and `B` on wire `n`
      rw [ifp hd]
      have hi : min c.1 c.2 < n := by omega
      have hj : max c.1 c.2 = n := by omega
      have h1 := hab _ hi
      have h2 := ha _ hi
      refine sim n B rest a (applyComparator b c) hrest ?_ ?_ ha k hk
      · intro m hm
        rw [ac_eq, hj]
        by_cases e : m = min c.1 c.2
        · rw [ifp e, e]; omega
        · rw [ifn e, ifn (by omega : ¬ m = n)]; exact hab m hm
      · rw [ac_eq, hj, ifn (by omega : ¬ n = min c.1 c.2), ifp rfl]; omega
    · -- the comparator is one of the smaller network too
      rw [ifn hd, run_cons]
      have hi : min c.1 c.2 < n := by omega
      have hj : max c.1 c.2 < n := by omega
      refine sim n B rest (applyComparator a c) (applyComparator b c) hrest ?_ ?_ ?_ k hk
      · intro m hm
        rw [ac_eq, ac_eq, hab _ hi, hab _ hj, hab m hm]
      · rw [ac_eq, ifn (by omega : ¬ n = min c.1 c.2), ifn (by omega : ¬ n = max c.1 c.2)]; exact hbn
      · intro m hm
        have h1 := ha _ hi
        have h2 := ha _ hj
        have h3 := ha m hm
        rw [ac_eq]
        by_cases e : m = min c.1 c.2
        · rw [ifp e]; omega
        · rw [ifn e]
          by_cases e' : m = max c.1 c.2
          · rw [ifp e']; omega
          · rw [ifn e']; exact h3

/-- A value at least as large as `v 0, …, v (m - 1)`. -/
def bound (v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => max (bound v m) (v m)

theorem le_bound (v : Nat → Nat) : ∀ (m k : Nat), k < m → v k ≤ bound v m
  | 0, k, h => by omega
  | m + 1, k, h => by
    unfold bound
    by_cases e : k = m
    · rw [e]; omega
    · have := le_bound v m k (by omega); omega

theorem sorts_drop {n : Nat} {net : List (Nat × Nat)} (hn : IsNetwork (n + 1) net) (hs : Sorts (n + 1) net) :
    Sorts n (drop n net) := by
  intro v i j hij hj
  let w : Nat → Nat := fun k => if k < n then v k else bound v n
  have hw : ∀ k, k < n → w k = v k := fun k hk => ifp hk
  have hwn : w n = bound v n := ifn (Nat.lt_irrefl n)
  have key := sim n (bound v n) net v w hn hw hwn (fun k hk => le_bound v n k hk)
  have := hs w i j hij (by omega)
  rw [key i (by omega), key j hj] at this
  exact this

/-- One step of the registry's `steps`. -/
def stp (t : Nat → Nat) (c : Nat × Nat) : Nat → Nat :=
  let s := max (t c.1) (t c.2) + 1
  fun k => if k = c.1 ∨ k = c.2 then s else t k

theorem stp_eq (t : Nat → Nat) (c : Nat × Nat) (k : Nat) :
    stp t c k = if k = c.1 ∨ k = c.2 then max (t c.1) (t c.2) + 1 else t k := rfl

theorem steps_eq (net : List (Nat × Nat)) : steps net = net.foldl stp (fun _ => 0) := rfl

/-- Dropping comparators never makes a later step larger. -/
theorem fold_mono (n : Nat) : ∀ (net : List (Nat × Nat)) (t t' : Nat → Nat), (∀ k, t' k ≤ t k) →
    ∀ k, (drop n net).foldl stp t' k ≤ net.foldl stp t k
  | [], t, t', h, k => h k
  | c :: rest, t, t', h, k => by
    unfold drop
    by_cases hd : c.1 = n ∨ c.2 = n
    · rw [ifp hd]
      refine fold_mono n rest (stp t c) t' (fun m => ?_) k
      have := h m
      rw [stp_eq]
      by_cases e : m = c.1 ∨ m = c.2
      · rw [ifp e]
        rcases e with e | e
        · rw [e] at this ⊢; omega
        · rw [e] at this ⊢; omega
      · rw [ifn e]; exact this
    · rw [ifn hd]
      refine fold_mono n rest (stp t c) (stp t' c) (fun m => ?_) k
      have h1 := h c.1
      have h2 := h c.2
      rw [stp_eq, stp_eq]
      by_cases e : m = c.1 ∨ m = c.2
      · rw [ifp e, ifp e]; omega
      · rw [ifn e, ifn e]; exact h m

theorem le_fold : ∀ (l : List Nat) (y : Nat), y ∈ l → y ≤ l.foldr max 0
  | a :: l, y, h => by
    show y ≤ max a (l.foldr max 0)
    cases h with
    | head => omega
    | tail _ h' => have := le_fold l y h'; omega

theorem fold_le : ∀ (l : List Nat) (B : Nat), (∀ y ∈ l, y ≤ B) → l.foldr max 0 ≤ B
  | [], B, _ => Nat.zero_le B
  | a :: l, B, h => by
    show max a (l.foldr max 0) ≤ B
    have h1 := h a (List.Mem.head _)
    have h2 := fold_le l B (fun y hy => h y (List.Mem.tail _ hy))
    omega

theorem depth_drop (n : Nat) (net : List (Nat × Nat)) : depth n (drop n net) ≤ depth (n + 1) net := by
  unfold depth
  apply fold_le
  intro y hy
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
  have hk' : k < n := List.mem_range.mp hk
  have h1 : steps (drop n net) k ≤ steps net k := by
    rw [steps_eq, steps_eq]
    exact fold_mono n net _ _ (fun _ => Nat.le_refl _) k
  have h2 : steps net k ≤ ((List.range (n + 1)).map (steps net)).foldr max 0 :=
    le_fold _ _ (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩)
  omega

end DepthMono

open LeapsInBounds.SortingNetwork in
theorem Bounds.depth_mono : Bounds.depth_mono.Statement := by
  intro n L h net hn hs
  have h1 : IsNetwork n (DepthMono.drop n net) := by
    intro c hc
    have := DepthMono.drop_mem hc
    have := hn c this.1
    omega
  have h2 := h (DepthMono.drop n net) h1 (DepthMono.sorts_drop hn hs)
  have h3 := DepthMono.depth_drop n net
  omega
