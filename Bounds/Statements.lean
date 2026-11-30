import LeapsInBounds.Statements.BusyBeaver
import LeapsInBounds.Statements.CapSet
import LeapsInBounds.Statements.EquiangularLines
import LeapsInBounds.Statements.Folding
import LeapsInBounds.Statements.Golomb
import LeapsInBounds.Statements.IsoscelesSet
import LeapsInBounds.Statements.KissingNumber
import LeapsInBounds.Statements.Ramsey
import LeapsInBounds.Statements.Schur
import LeapsInBounds.Statements.SnakeInTheBox
import LeapsInBounds.Statements.SortingNetwork
import LeapsInBounds.Statements.Superpermutation
import LeapsInBounds.Statements.VanDerWaerden
import Mathlib.Data.Nat.Factorial.Basic

/-!
# One named statement per problem

Written by the maintainer's generator. Every statement applies a predicate of the registry Leaps in Bounds,
whose statement files are copied unchanged into `LeapsInBounds/Statements/`, to plain numbers.
Three statements are the maintainer's own and quantify over such a predicate: `depth_mono`,
`superperm_general` and `gerzon`.
-/

/-- Every sorting network on 3 values has depth at least 3. -/
abbrev Bounds.depth_3.Statement : Prop :=
  LeapsInBounds.SortingNetwork.DepthLowerBound 3 3

/-- Every sorting network on 4 values has depth at least 3. -/
abbrev Bounds.depth_4.Statement : Prop :=
  LeapsInBounds.SortingNetwork.DepthLowerBound 4 3

/-- Every sorting network on 5 values has depth at least 5. -/
abbrev Bounds.depth_5.Statement : Prop :=
  LeapsInBounds.SortingNetwork.DepthLowerBound 5 5

/-- Every sorting network on 6 values has depth at least 5. -/
abbrev Bounds.depth_6.Statement : Prop :=
  LeapsInBounds.SortingNetwork.DepthLowerBound 6 5

/-- Every sorting network on 7 values has depth at least 6. -/
abbrev Bounds.depth_7.Statement : Prop :=
  LeapsInBounds.SortingNetwork.DepthLowerBound 7 6

/-- Every sorting network on 8 values has depth at least 6. -/
abbrev Bounds.depth_8.Statement : Prop :=
  LeapsInBounds.SortingNetwork.DepthLowerBound 8 6

/-- Every sorting network on 9 values has depth at least 7. -/
abbrev Bounds.depth_9.Statement : Prop :=
  LeapsInBounds.SortingNetwork.DepthLowerBound 9 7

/-- Every sorting network on 10 values has depth at least 7. -/
abbrev Bounds.depth_10.Statement : Prop :=
  LeapsInBounds.SortingNetwork.DepthLowerBound 10 7

/-- Every Golomb ruler with 7 marks has length at least 25. -/
abbrev Bounds.golomb_7.Statement : Prop :=
  LeapsInBounds.Golomb.LowerBound 7 25

/-- Every Golomb ruler with 8 marks has length at least 34. -/
abbrev Bounds.golomb_8.Statement : Prop :=
  LeapsInBounds.Golomb.LowerBound 8 34

/-- Every Golomb ruler with 9 marks has length at least 44. -/
abbrev Bounds.golomb_9.Statement : Prop :=
  LeapsInBounds.Golomb.LowerBound 9 44

/-- Every Golomb ruler with 10 marks has length at least 55. -/
abbrev Bounds.golomb_10.Statement : Prop :=
  LeapsInBounds.Golomb.LowerBound 10 55

/-- Every Golomb ruler with 11 marks has length at least 72. -/
abbrev Bounds.golomb_11.Statement : Prop :=
  LeapsInBounds.Golomb.LowerBound 11 72

/-- No snake in the square is longer than 2 edges. -/
abbrev Bounds.snake_2.Statement : Prop :=
  LeapsInBounds.SnakeInTheBox.UpperBound 2 2

/-- No snake in the 3-dimensional cube is longer than 4 edges. -/
abbrev Bounds.snake_3.Statement : Prop :=
  LeapsInBounds.SnakeInTheBox.UpperBound 3 4

/-- No snake in the 4-dimensional cube is longer than 7 edges. -/
abbrev Bounds.snake_4.Statement : Prop :=
  LeapsInBounds.SnakeInTheBox.UpperBound 4 7

/-- No snake in the 5-dimensional cube is longer than 13 edges. -/
abbrev Bounds.snake_5.Statement : Prop :=
  LeapsInBounds.SnakeInTheBox.UpperBound 5 13

/-- No snake in the 6-dimensional cube is longer than 26 edges. -/
abbrev Bounds.snake_6.Statement : Prop :=
  LeapsInBounds.SnakeInTheBox.UpperBound 6 26

/-- No coil in the 3-dimensional cube is longer than 6 edges. -/
abbrev Bounds.coil_3.Statement : Prop :=
  LeapsInBounds.SnakeInTheBox.CoilUpperBound 3 6

/-- No coil in the 4-dimensional cube is longer than 8 edges. -/
abbrev Bounds.coil_4.Statement : Prop :=
  LeapsInBounds.SnakeInTheBox.CoilUpperBound 4 8

/-- No coil in the 5-dimensional cube is longer than 14 edges. -/
abbrev Bounds.coil_5.Statement : Prop :=
  LeapsInBounds.SnakeInTheBox.CoilUpperBound 5 14

/-- No coil in the 6-dimensional cube is longer than 26 edges. -/
abbrev Bounds.coil_6.Statement : Prop :=
  LeapsInBounds.SnakeInTheBox.CoilUpperBound 6 26

/-- Every colouring of 1 to 45 with 4 colours has x, y and x + y of one colour. -/
abbrev Bounds.schur_4.Statement : Prop :=
  LeapsInBounds.Schur.UpperBound 4 44

/-- Every colouring of 9 consecutive integers with 2 colours has 3 equally spaced numbers of one colour. -/
abbrev Bounds.vdw_2_3.Statement : Prop :=
  LeapsInBounds.VanDerWaerden.UpperBound 2 3 9

/-- Every colouring of 27 consecutive integers with 3 colours has 3 equally spaced numbers of one colour. -/
abbrev Bounds.vdw_3_3.Statement : Prop :=
  LeapsInBounds.VanDerWaerden.UpperBound 3 3 27

/-- Every colouring of 35 consecutive integers with 2 colours has 4 equally spaced numbers of one colour. -/
abbrev Bounds.vdw_2_4.Statement : Prop :=
  LeapsInBounds.VanDerWaerden.UpperBound 2 4 35

/-- Every colouring of 76 consecutive integers with 4 colours has 3 equally spaced numbers of one colour. -/
abbrev Bounds.vdw_4_3.Statement : Prop :=
  LeapsInBounds.VanDerWaerden.UpperBound 4 3 76

/-- Every colouring of 178 consecutive integers with 2 colours has 5 equally spaced numbers of one colour. -/
abbrev Bounds.vdw_2_5.Statement : Prop :=
  LeapsInBounds.VanDerWaerden.UpperBound 2 5 178

/-- No cap set in the plane over the field with three elements has more than 4 points. -/
abbrev Bounds.cap_2.Statement : Prop :=
  LeapsInBounds.CapSet.UpperBound 2 4

/-- No cap set in the space of dimension 3 over the field with three elements has more than 9 points. -/
abbrev Bounds.cap_3.Statement : Prop :=
  LeapsInBounds.CapSet.UpperBound 3 9

/-- No cap set in the space of dimension 4 over the field with three elements has more than 20 points. -/
abbrev Bounds.cap_4.Statement : Prop :=
  LeapsInBounds.CapSet.UpperBound 4 20

/-- Every string that contains each permutation of 3 symbols has length at least 9. -/
abbrev Bounds.superperm_3.Statement : Prop :=
  LeapsInBounds.Superpermutation.LowerBound 3 9

/-- Every string that contains each permutation of 4 symbols has length at least 33. -/
abbrev Bounds.superperm_4.Statement : Prop :=
  LeapsInBounds.Superpermutation.LowerBound 4 33

/-- Every string that contains each permutation of 5 symbols has length at least 153. -/
abbrev Bounds.superperm_5.Statement : Prop :=
  LeapsInBounds.Superpermutation.LowerBound 5 153

/-- A Turing machine with 1 state that halts on a blank tape does so within 1 step. -/
abbrev Bounds.bb_shift_1.Statement : Prop :=
  LeapsInBounds.BusyBeaver.ShiftUpperBound 1 1

/-- A Turing machine with 1 state that halts on a blank tape leaves at most 1 one. -/
abbrev Bounds.bb_ones_1.Statement : Prop :=
  LeapsInBounds.BusyBeaver.OnesUpperBound 1 1

/-- A Turing machine with 2 states that halts on a blank tape does so within 6 steps. -/
abbrev Bounds.bb_shift_2.Statement : Prop :=
  LeapsInBounds.BusyBeaver.ShiftUpperBound 2 6

/-- A Turing machine with 2 states that halts on a blank tape leaves at most 4 ones. -/
abbrev Bounds.bb_ones_2.Statement : Prop :=
  LeapsInBounds.BusyBeaver.OnesUpperBound 2 4

/-- A Turing machine with 3 states that halts on a blank tape does so within 21 steps. -/
abbrev Bounds.bb_shift_3.Statement : Prop :=
  LeapsInBounds.BusyBeaver.ShiftUpperBound 3 21

/-- A Turing machine with 3 states that halts on a blank tape leaves at most 6 ones. -/
abbrev Bounds.bb_ones_3.Statement : Prop :=
  LeapsInBounds.BusyBeaver.OnesUpperBound 3 6

/-- A strip of 8 stamps can be folded in at most 1392 ways. -/
abbrev Bounds.stamp_8.Statement : Prop :=
  LeapsInBounds.Folding.StampUpperBound 8 1392

/-- A map of 2 by 2 cells can be folded in at most 8 ways. -/
abbrev Bounds.map_2_2.Statement : Prop :=
  LeapsInBounds.Folding.UpperBound 2 2 8

/-- A map of 2 by 3 cells can be folded in at most 60 ways. -/
abbrev Bounds.map_2_3.Statement : Prop :=
  LeapsInBounds.Folding.UpperBound 2 3 60

/-- A map of 3 by 3 cells can be folded in at most 1368 ways. -/
abbrev Bounds.map_3_3.Statement : Prop :=
  LeapsInBounds.Folding.UpperBound 3 3 1368

/-- Every graph on 18 vertices has a triangle or 6 vertices with no edge among them. -/
abbrev Bounds.ramsey_3_6.Statement : Prop :=
  LeapsInBounds.Ramsey.UpperBound 3 6 18

/-- On the line, at most 2 unit intervals can touch a given one without overlapping. -/
abbrev Bounds.kissing_1.Statement : Prop :=
  LeapsInBounds.KissingNumber.UpperBound 1 2

/-- In the plane, at most 6 unit discs can touch a given one without overlapping. -/
abbrev Bounds.kissing_2.Statement : Prop :=
  LeapsInBounds.KissingNumber.UpperBound 2 6

/-- There are at most 3 equiangular lines in the plane. -/
abbrev Bounds.equi_2.Statement : Prop :=
  LeapsInBounds.EquiangularLines.UpperBound 2 3

/-- There are at most 6 equiangular lines in space of dimension 3. -/
abbrev Bounds.equi_3.Statement : Prop :=
  LeapsInBounds.EquiangularLines.UpperBound 3 6

/-- There are at most 28 equiangular lines in space of dimension 7. -/
abbrev Bounds.equi_7.Statement : Prop :=
  LeapsInBounds.EquiangularLines.UpperBound 7 28

/-- There are at most 276 equiangular lines in space of dimension 23. -/
abbrev Bounds.equi_23.Statement : Prop :=
  LeapsInBounds.EquiangularLines.UpperBound 23 276

/-- An isosceles set on the line has at most 3 points. -/
abbrev Bounds.isosceles_1.Statement : Prop :=
  LeapsInBounds.IsoscelesSet.UpperBound 1 3

/-- An isosceles set in the plane has at most 6 points. -/
abbrev Bounds.isosceles_2.Statement : Prop :=
  LeapsInBounds.IsoscelesSet.UpperBound 2 6

/-- If every sorting network on n values has depth at least L, then so has every sorting network on n + 1 values. -/
abbrev Bounds.depth_mono.Statement : Prop :=
  ∀ n L : Nat, LeapsInBounds.SortingNetwork.DepthLowerBound n L →
    LeapsInBounds.SortingNetwork.DepthLowerBound (n + 1) L

/-- For every n at least 2, a string that contains each permutation of n symbols has length at least n! + (n - 1)! + (n - 2)! + n - 3. -/
abbrev Bounds.superperm_general.Statement : Prop :=
  ∀ n : Nat, LeapsInBounds.Superpermutation.LowerBound (n + 2)
    ((n + 2).factorial + (n + 1).factorial + n.factorial + n - 1)

/-- There are at most d(d + 1)/2 equiangular lines in space of dimension d. -/
abbrev Bounds.gerzon.Statement : Prop :=
  ∀ d : Nat, LeapsInBounds.EquiangularLines.UpperBound d (d * (d + 1) / 2)
