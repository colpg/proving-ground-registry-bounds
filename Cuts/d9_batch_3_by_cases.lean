import Bounds.Statements
theorem Bounds.d9_batch_3_by_cases (h15 : Bounds.d9_prefix_15.Statement) (h16 : Bounds.d9_prefix_16.Statement) (h17 : Bounds.d9_prefix_17.Statement) (h18 : Bounds.d9_prefix_18.Statement) (h19 : Bounds.d9_prefix_19.Statement) : Bounds.d9_batch_3.Statement := by
  intro k hk hb
  have hlo : 15 ≤ k := by omega
  have hhi : k ≤ 19 := by omega
  interval_cases k
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
