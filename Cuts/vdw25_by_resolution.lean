import Bounds.WaerdenFiveTrace

theorem Bounds.vdw25_by_resolution (sound : Bounds.vdw25_trace_sound.Statement)
    (cert : Bounds.vdw25_trace_exists.Statement) : Bounds.vdw_2_5.Statement := by
  obtain ⟨t,i,range,empty⟩ := cert
  exact sound t i range empty
