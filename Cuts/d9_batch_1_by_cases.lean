import Bounds.Statements
theorem Bounds.d9_batch_1_by_cases (h5 : Bounds.d9_prefix_05.Statement) (h6 : Bounds.d9_prefix_06.Statement) (h7 : Bounds.d9_prefix_07.Statement) (h8 : Bounds.d9_prefix_08.Statement) (h9 : Bounds.d9_prefix_09.Statement) : Bounds.d9_batch_1.Statement := by
  intro k hk hb
  have hlo : 5 ≤ k := by omega
  have hhi : k ≤ 9 := by omega
  interval_cases k
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
