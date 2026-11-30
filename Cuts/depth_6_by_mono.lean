import Bounds.Statements

theorem Bounds.depth_6_by_mono (h1 : Bounds.depth_5.Statement) (h2 : Bounds.depth_mono.Statement) :
    Bounds.depth_6.Statement :=
  h2 5 5 h1
