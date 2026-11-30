import Bounds.Statements

theorem Bounds.depth_4_by_mono (h1 : Bounds.depth_3.Statement) (h2 : Bounds.depth_mono.Statement) :
    Bounds.depth_4.Statement :=
  h2 3 3 h1
