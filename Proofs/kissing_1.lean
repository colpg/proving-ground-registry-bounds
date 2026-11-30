import Bounds.Statements
open LeapsInBounds.KissingNumber
theorem Bounds.kissing_1 : Bounds.kissing_1.Statement := by
  intro m x hx
  have unit (i : Fin m) : |x i 0| = 1 := by
    have h := hx.1 i
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs] at h
    rcases h with h | h <;> simp [h]
  let f : Fin m → Bool := fun i => decide (0 ≤ x i 0)
  have hf : Function.Injective f := by
    intro i j h
    by_contra ne
    have same : x i 0 = x j 0 := by
      have hi := unit i
      have hj := unit j
      by_cases a : 0 ≤ x i 0 <;> by_cases b : 0 ≤ x j 0
      · simpa [abs_of_nonneg a, abs_of_nonneg b] using hi.trans hj.symm
      · simp [f, a, b] at h
      · simp [f, a, b] at h
      · simpa [abs_of_neg (lt_of_not_ge a), abs_of_neg (lt_of_not_ge b)] using hi.trans hj.symm
    have eq : x i = x j := by
      ext k
      simpa only [Subsingleton.elim k 0] using same
    have sep := hx.2 i j ne
    rw [eq, dist_self] at sep
    exact (not_le_of_gt zero_lt_one) sep
  simpa using Fintype.card_le_of_injective f hf
