import Bounds.Statements
theorem Bounds.d9_batch_0_by_cases (h0 : Bounds.d9_prefix_00.Statement) (h1 : Bounds.d9_prefix_01.Statement) (h2 : Bounds.d9_prefix_02.Statement) (h3 : Bounds.d9_prefix_03.Statement) (h4 : Bounds.d9_prefix_04.Statement) : Bounds.d9_batch_0.Statement := by
  intro k hk hb
  have hlo : 0 ≤ k := by omega
  have hhi : k ≤ 4 := by omega
  interval_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
