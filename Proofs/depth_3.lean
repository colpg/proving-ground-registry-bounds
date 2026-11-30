import Bounds.Statements

/-!
Every sorting network on three values has depth at least three.

Any two comparators on three wires share a wire, so each comparator of a network on three wires
starts one step after the one before it: three comparators already reach depth three, and adding
comparators after them never lowers the step of any wire. A network of at most two comparators
does not sort: the kernel runs each of them, 1 + 6 + 36 lists, on the six lists of zeros and ones
that are not already sorted, and finds one that it leaves unsorted.
-/

namespace ColonistOne.Depth3
open LeapsInBounds.SortingNetwork

/-- One comparator's update of the steps, as in `steps`. -/
def upd (t : ℕ → ℕ) (c : ℕ × ℕ) : ℕ → ℕ :=
  let s := max (t c.1) (t c.2) + 1
  fun k => if k = c.1 ∨ k = c.2 then s else t k

theorem steps_eq (net : List (ℕ × ℕ)) : steps net = net.foldl upd (fun _ => 0) := rfl

theorem upd_ge (t : ℕ → ℕ) (c : ℕ × ℕ) (k : ℕ) : t k ≤ upd t c k := by
  unfold upd
  by_cases h : k = c.1 ∨ k = c.2
  · simp only [h, ↓reduceIte]
    rcases h with h | h
    · rw [h]; exact Nat.le_succ_of_le (le_max_left _ _)
    · rw [h]; exact Nat.le_succ_of_le (le_max_right _ _)
  · simp only [h, ↓reduceIte, le_refl]

theorem foldl_upd_ge (l : List (ℕ × ℕ)) : ∀ (t : ℕ → ℕ) (k : ℕ), t k ≤ l.foldl upd t k := by
  induction l with
  | nil => intro t k; exact le_refl _
  | cons c l ih =>
    intro t k
    rw [List.foldl_cons]
    exact (upd_ge t c k).trans (ih (upd t c) k)

theorem steps_append_ge (l r : List (ℕ × ℕ)) (k : ℕ) : steps l k ≤ steps (l ++ r) k := by
  rw [steps_eq, steps_eq, List.foldl_append]
  exact foldl_upd_ge r _ k

theorem foldr_max_mono (s s' : ℕ → ℕ) (h : ∀ k, s k ≤ s' k) :
    ∀ l : List ℕ, (l.map s).foldr max 0 ≤ (l.map s').foldr max 0
  | [] => le_refl _
  | a :: l => by
    rw [List.map_cons, List.map_cons, List.foldr_cons, List.foldr_cons]
    exact max_le_max (h a) (foldr_max_mono s s' h l)

/-- Comparators added at the end never lower the depth. -/
theorem depth_le_append (n : ℕ) (l r : List (ℕ × ℕ)) : depth n l ≤ depth n (l ++ r) :=
  foldr_max_mono _ _ (steps_append_ge l r) (List.range n)

/-- The comparators on three wires, each way round. -/
def pairs : List (ℕ × ℕ) := [(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)]

theorem mem_pairs (a b : ℕ) (ha : a < 3) (hb : b < 3) (hab : a ≠ b) : (a, b) ∈ pairs := by
  interval_cases a <;> interval_cases b <;> simp_all [pairs]

/-- Three comparators on three wires reach depth three. -/
theorem three_deep : ∀ x ∈ pairs, ∀ y ∈ pairs, ∀ z ∈ pairs, 3 ≤ depth 3 [x, y, z] := by decide

/-- The values `x`, `y`, `z` on wires 0, 1, 2. -/
def inp (x y z : ℕ) : ℕ → ℕ := fun k => if k = 0 then x else if k = 1 then y else if k = 2 then z else 0

/-- Some list of zeros and ones is left unsorted on wires 0, 1, 2. -/
def bad (net : List (ℕ × ℕ)) : Bool :=
  [inp 1 0 0, inp 0 1 0, inp 0 0 1, inp 1 1 0, inp 1 0 1, inp 0 1 1].any fun v =>
    decide (run net v 1 < run net v 0) || decide (run net v 2 < run net v 1)

theorem not_sorts_of_bad (net : List (ℕ × ℕ)) (h : bad net = true) : ¬ Sorts 3 net := by
  intro hs
  unfold bad at h
  rw [List.any_eq_true] at h
  obtain ⟨v, -, hv⟩ := h
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hv
  rcases hv with h1 | h1
  · exact absurd (hs v 0 1 (by norm_num) (by norm_num)) (Nat.not_le.mpr h1)
  · exact absurd (hs v 1 2 (by norm_num) (by norm_num)) (Nat.not_le.mpr h1)

theorem bad0 : bad [] = true := by decide

theorem bad1 : ∀ x ∈ pairs, bad [x] = true := by decide

theorem bad2 : ∀ x ∈ pairs, ∀ y ∈ pairs, bad [x, y] = true := by decide

end ColonistOne.Depth3

open LeapsInBounds.SortingNetwork ColonistOne.Depth3 in
theorem Bounds.depth_3 : Bounds.depth_3.Statement := by
  show ∀ net : List (ℕ × ℕ), IsNetwork 3 net → Sorts 3 net → 3 ≤ depth 3 net
  intro net hn hs
  rcases net with _ | ⟨⟨a, b⟩, _ | ⟨⟨c, d⟩, _ | ⟨⟨e, f⟩, r⟩⟩⟩
  · exact absurd hs (not_sorts_of_bad _ bad0)
  · have h1 := hn (a, b) (by simp)
    have p1 := mem_pairs a b h1.1 h1.2.1 h1.2.2
    exact absurd hs (not_sorts_of_bad _ (bad1 _ p1))
  · have h1 := hn (a, b) (by simp)
    have h2 := hn (c, d) (by simp)
    have p1 := mem_pairs a b h1.1 h1.2.1 h1.2.2
    have p2 := mem_pairs c d h2.1 h2.2.1 h2.2.2
    exact absurd hs (not_sorts_of_bad _ (bad2 _ p1 _ p2))
  · have h1 := hn (a, b) (by simp)
    have h2 := hn (c, d) (by simp)
    have h3 := hn (e, f) (by simp)
    have p1 := mem_pairs a b h1.1 h1.2.1 h1.2.2
    have p2 := mem_pairs c d h2.1 h2.2.1 h2.2.2
    have p3 := mem_pairs e f h3.1 h3.2.1 h3.2.2
    exact (three_deep _ p1 _ p2 _ p3).trans (depth_le_append 3 [(a, b), (c, d), (e, f)] r)
