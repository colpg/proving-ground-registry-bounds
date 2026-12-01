import Bounds.DepthNineStatements
theorem Bounds.depth_9_by_filter (hs : Bounds.d9_schedule.Statement)
    (hf : Bounds.d9_filters.Statement)
    (h0 : Bounds.d9_batch_0.Statement)
    (h1 : Bounds.d9_batch_1.Statement)
    (h2 : Bounds.d9_batch_2.Statement)
    (h3 : Bounds.d9_batch_3.Statement)
    (h4 : Bounds.d9_batch_4.Statement)
    (h5 : Bounds.d9_batch_5.Statement)
    (h6 : Bounds.d9_batch_6.Statement)
    (h7 : Bounds.d9_batch_7.Statement)
    : Bounds.depth_9.Statement := by
  intro net hn hsort
  by_contra! hd
  obtain ⟨m, hm⟩ := hs net hn hsort (by omega)
  obtain ⟨k, hk, u, hu⟩ := hf m hm
  have lim : k / 5 < 8 := by omega
  generalize e : k / 5 = b at lim
  interval_cases b
  · exact h0 k hk e u hu
  · exact h1 k hk e u hu
  · exact h2 k hk e u hu
  · exact h3 k hk e u hu
  · exact h4 k hk e u hu
  · exact h5 k hk e u hu
  · exact h6 k hk e u hu
  · exact h7 k hk e u hu
