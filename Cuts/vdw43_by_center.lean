import Bounds.Statements
theorem Bounds.vdw43_by_center (two : Bounds.vdw_2_3.Statement) (three : Bounds.vdw_3_3.Statement)
    (sound : Bounds.vdw43_center_sound.Statement) (cases : Bounds.vdw43_center_cases.Statement) : Bounds.vdw_4_3.Statement :=
  sound two three cases
