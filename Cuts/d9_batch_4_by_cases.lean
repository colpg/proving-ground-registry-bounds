import Bounds.Statements
theorem Bounds.d9_batch_4_by_cases (h20 : Bounds.d9_prefix_20.Statement) (h21 : Bounds.d9_prefix_21.Statement) (h22 : Bounds.d9_prefix_22.Statement) (h23 : Bounds.d9_prefix_23.Statement) (h24 : Bounds.d9_prefix_24.Statement) : Bounds.d9_batch_4.Statement := by
  intro k hk hb
  have hlo : 20 ≤ k := by omega
  have hhi : k ≤ 24 := by omega
  interval_cases k
  · exact h20
  · exact h21
  · exact h22
  · exact h23
  · exact h24
