import Bounds.Statements
theorem Bounds.d9_batch_2_by_cases (h10 : Bounds.d9_prefix_10.Statement) (h11 : Bounds.d9_prefix_11.Statement) (h12 : Bounds.d9_prefix_12.Statement) (h13 : Bounds.d9_prefix_13.Statement) (h14 : Bounds.d9_prefix_14.Statement) : Bounds.d9_batch_2.Statement := by
  intro k hk hb
  have hlo : 10 ≤ k := by omega
  have hhi : k ≤ 14 := by omega
  interval_cases k
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
