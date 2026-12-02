import Bounds.Statements
theorem Bounds.vdw25_exists_by_sections (h0 : Bounds.vdw25_section_00.Statement) (h1 : Bounds.vdw25_section_01.Statement) (h2 : Bounds.vdw25_section_02.Statement) : Bounds.vdw25_trace_exists.Statement := by
  have base : WaerdenFront.Accum WaerdenFront.front 0 := ⟨fun _ => ⟨0,0⟩,0,fun _ _ h => by omega,fun _ h => by omega⟩
  obtain ⟨t,sz,ok,listed⟩ := (h2 (h1 (h0 base)))
  obtain ⟨i,lt,match_⟩ := listed 63176 (by decide)
  have empty : WaerdenFront.front 63176 = ⟨0,0⟩ := rfl
  exact ⟨t,i,fun j h l => ok j h (by omega), match_.trans empty⟩
