import Bounds.Statements

theorem Bounds.depth_10_by_mono (h1 : Bounds.depth_9.Statement) (h2 : Bounds.depth_mono.Statement) :
    Bounds.depth_10.Statement :=
  h2 9 7 h1
