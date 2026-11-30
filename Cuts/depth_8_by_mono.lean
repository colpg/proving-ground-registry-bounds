import Bounds.Statements

theorem Bounds.depth_8_by_mono (h1 : Bounds.depth_7.Statement) (h2 : Bounds.depth_mono.Statement) :
    Bounds.depth_8.Statement :=
  h2 7 6 h1
