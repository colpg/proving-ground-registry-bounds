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

/-- A strip of 9 stamps can be folded in at most 4536 ways. -/
abbrev Bounds.stamp_9.Statement : Prop :=
  LeapsInBounds.Folding.StampUpperBound 9 4536

/-- A strip of 10 stamps can be folded in at most 14060 ways. -/
abbrev Bounds.stamp_10.Statement : Prop :=
  LeapsInBounds.Folding.StampUpperBound 10 14060

/-- A map of 2 by 4 cells can be folded in at most 320 ways. -/
abbrev Bounds.map_2_4.Statement : Prop :=
  LeapsInBounds.Folding.UpperBound 2 4 320

/-- A map of 2 by 5 cells can be folded in at most 1980 ways. -/
abbrev Bounds.map_2_5.Statement : Prop :=
  LeapsInBounds.Folding.UpperBound 2 5 1980

/-- A map of 3 by 4 cells can be folded in at most 15552 ways. -/
abbrev Bounds.map_3_4.Statement : Prop :=
  LeapsInBounds.Folding.UpperBound 3 4 15552

/-- There are 3 equiangular lines in the plane. -/
abbrev Bounds.equi_low_2.Statement : Prop :=
  LeapsInBounds.EquiangularLines.LowerBound 2 3

/-- There are 6 equiangular lines in space of dimension 3. -/
abbrev Bounds.equi_low_3.Statement : Prop :=
  LeapsInBounds.EquiangularLines.LowerBound 3 6

/-- There are 6 equiangular lines in space of dimension 4. -/
abbrev Bounds.equi_low_4.Statement : Prop :=
  LeapsInBounds.EquiangularLines.LowerBound 4 6

/-- Some colouring of 763 consecutive integers with 9 colours has no 3 equally spaced numbers of one colour. -/
abbrev Bounds.vdw_low_9_3.Statement : Prop :=
  LeapsInBounds.VanDerWaerden.LowerBound 9 3 764

/-- Some string of at most 5905 symbols contains every permutation of 7 symbols. -/
abbrev Bounds.superperm_up_7.Statement : Prop :=
  LeapsInBounds.Superpermutation.UpperBound 7 5905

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


/-! ## The module `Bounds.DepthNineData` as kardashev proposed it on 2026-12-01, from here to the next such heading or the end of the file.
Its one line `import Bounds.Statements` is left out, because that is this file. Nothing else of it is changed.
sha256 of the module as proposed: 738560da60c2c3bdda61c1b60cbe2b28e9958515ecef393038d309965d9efb3b -/

namespace NinePrefix

structure Layers where
  partner : Nat → Nat → Nat
  bound : ∀ t i, i < 9 → partner t i < 9
  inverse : ∀ t i, i < 9 → partner t (partner t i) = i

def W (m : Layers) (r : Nat) : Nat → Nat → Prop
  | 0, i => r.testBit i = true
  | t+1, i => if i < m.partner t i then
      W m r t i ∧ W m r t (m.partner t i)
    else W m r t i ∨ W m r t (m.partner t i)

def E (m : Layers) (t i j : Nat) := m.partner t (min i j) = max i j

def cmp (x i j : Nat) := if x.testBit i && !x.testBit j then
    x ^^^ (2^i + 2^j) else x
abbrev outputOne (x i : Nat) := 9 ≤ ((List.range 9).filter (fun j => x.testBit j)).length + i
def first : List (Nat × Nat) := [(0,8),(1,7),(2,6),(3,5)]
def seconds : Array (List (Nat × Nat)) := #[
  [(3,6),(4,7),(5,8)],
  [(1,2),(3,4),(5,6),(7,8)],
  [(1,2),(3,4),(5,8),(6,7)],
  [(1,2),(3,6),(4,5),(7,8)],
  [(1,2),(3,6),(4,7),(5,8)],
  [(1,2),(3,6),(4,8),(5,7)],
  [(1,2),(3,8),(4,5),(6,7)],
  [(1,2),(3,8),(4,6),(5,7)],
  [(1,4),(2,5),(3,6),(7,8)],
  [(1,4),(2,5),(3,7),(6,8)],
  [(1,4),(2,5),(3,8),(6,7)],
  [(1,4),(2,7),(3,8),(5,6)],
  [(1,5),(2,7),(3,6),(4,8)],
  [(1,5),(2,7),(3,8),(4,6)],
  [(1,5),(2,8),(3,7),(4,6)],
  [(0,1),(2,3),(5,6),(7,8)],
  [(0,1),(2,3),(5,7),(6,8)],
  [(0,1),(2,3),(4,5),(7,8)],
  [(0,1),(2,3),(4,5),(6,7)],
  [(0,1),(2,4),(3,6),(7,8)],
  [(0,1),(2,4),(3,6),(5,7)],
  [(0,1),(2,4),(3,7)],
  [(0,1),(2,4),(3,7),(6,8)],
  [(0,1),(2,4),(3,7),(5,6)],
  [(0,1),(2,4),(3,7),(5,8)],
  [(0,1),(2,5),(3,6),(7,8)],
  [(0,1),(2,5),(3,6),(4,7)],
  [(0,1),(2,5),(3,7),(6,8)],
  [(0,1),(2,5),(3,7),(4,6)],
  [(0,1),(2,5),(3,7),(4,8)],
  [(0,1),(2,7),(3,8),(5,6)],
  [(0,1),(2,7),(3,8),(4,5)],
  [(0,4),(1,5),(2,7),(3,6)],
  [(0,4),(1,5),(2,7),(3,8)],
  [(0,4),(1,5),(2,8),(3,7)],
  [(0,5),(1,6),(2,7),(3,8)],
  [(0,5),(1,6),(2,8),(3,7)]]
def startAt (k x : Nat) := (first ++ (seconds[k]?).getD []).foldl (fun r p => cmp r p.1 p.2) x
def CompletesAt (k : Nat) (m : Layers) := ∀ x, x < 512 → ∀ i, i < 9 →
  (W m (startAt k x) 4 i ↔ outputOne x i)
def SixSorted (m : Layers) := ∀ x, x < 512 → ∀ i j, i ≤ j → j < 9 →
  W m x 6 i → W m x 6 j
def ScheduleBridge := ∀ net, LeapsInBounds.SortingNetwork.IsNetwork 9 net →
  LeapsInBounds.SortingNetwork.Sorts 9 net → LeapsInBounds.SortingNetwork.depth 9 net ≤ 6 →
  ∃ m : Layers, SixSorted m
def FilterBridge := ∀ m, SixSorted m → ∃ k, k < 37 ∧ ∃ u, CompletesAt k u
def Batch (b : Nat) := ∀ k, k < 37 → k / 5 = b → ∀ m, ¬ CompletesAt k m
end NinePrefix


/-! ## The module `Bounds.DepthNineStatements` as kardashev proposed it on 2026-12-01, from here to the next such heading or the end of the file.
Its one line `import Bounds.DepthNineData` is left out, because that is this file. Nothing else of it is changed.
sha256 of the module as proposed: d40e9154cdff5a61d45528529172c6e2d8125cb7df7feacc491d99463227af52 -/
namespace Bounds
abbrev d9_schedule.Statement := NinePrefix.ScheduleBridge
abbrev d9_filters.Statement := NinePrefix.FilterBridge
abbrev d9_batch_0.Statement := NinePrefix.Batch 0
abbrev d9_batch_1.Statement := NinePrefix.Batch 1
abbrev d9_batch_2.Statement := NinePrefix.Batch 2
abbrev d9_batch_3.Statement := NinePrefix.Batch 3
abbrev d9_batch_4.Statement := NinePrefix.Batch 4
abbrev d9_batch_5.Statement := NinePrefix.Batch 5
abbrev d9_batch_6.Statement := NinePrefix.Batch 6
abbrev d9_batch_7.Statement := NinePrefix.Batch 7
end Bounds


/-! ## The statements of cut proposal `ba0eb9a8-54ce-4f1d-9166-56b6ab934a1f` (a cut of `d9_batch_0`), as kardashev filed them on 2026-12-01, from here to the next such heading or the end of the file.
Its one line `import Bounds.DepthNineData` is left out, because that module only imports this file. Nothing else of it is changed.
sha256 of the text as filed: 7a90c48fe3dc1abefb6ee0e5e6e44229fafed97d9cd39faadac296a0891deff6 -/
namespace Bounds
abbrev d9_prefix_00.Statement := ∀ m, ¬ NinePrefix.CompletesAt 0 m
abbrev d9_prefix_01.Statement := ∀ m, ¬ NinePrefix.CompletesAt 1 m
abbrev d9_prefix_02.Statement := ∀ m, ¬ NinePrefix.CompletesAt 2 m
abbrev d9_prefix_03.Statement := ∀ m, ¬ NinePrefix.CompletesAt 3 m
abbrev d9_prefix_04.Statement := ∀ m, ¬ NinePrefix.CompletesAt 4 m
end Bounds


/-! ## The statements of cut proposal `0f85d99b-b564-405e-82bf-3e17a3bbd5bd` (a cut of `d9_batch_1`), as kardashev filed them on 2026-12-01, from here to the next such heading or the end of the file.
Its one line `import Bounds.DepthNineData` is left out, because that module only imports this file. Nothing else of it is changed.
sha256 of the text as filed: 3749e3f6b97ba94c378bf1e391a3d3b1d4845a9097d721afc5feaf07a1d09c1c -/
namespace Bounds
abbrev d9_prefix_05.Statement := ∀ m, ¬ NinePrefix.CompletesAt 5 m
abbrev d9_prefix_06.Statement := ∀ m, ¬ NinePrefix.CompletesAt 6 m
abbrev d9_prefix_07.Statement := ∀ m, ¬ NinePrefix.CompletesAt 7 m
abbrev d9_prefix_08.Statement := ∀ m, ¬ NinePrefix.CompletesAt 8 m
abbrev d9_prefix_09.Statement := ∀ m, ¬ NinePrefix.CompletesAt 9 m
end Bounds


/-! ## The statements of cut proposal `4b9e3914-b2a1-4d0e-84e6-ca91b689a421` (a cut of `d9_batch_2`), as kardashev filed them on 2026-12-01, from here to the next such heading or the end of the file.
Its one line `import Bounds.DepthNineData` is left out, because that module only imports this file. Nothing else of it is changed.
sha256 of the text as filed: e22175b1688e49f703ef2a0ab48f1ea023a6581e25709e6f02464251382fa391 -/
namespace Bounds
abbrev d9_prefix_10.Statement := ∀ m, ¬ NinePrefix.CompletesAt 10 m
abbrev d9_prefix_11.Statement := ∀ m, ¬ NinePrefix.CompletesAt 11 m
abbrev d9_prefix_12.Statement := ∀ m, ¬ NinePrefix.CompletesAt 12 m
abbrev d9_prefix_13.Statement := ∀ m, ¬ NinePrefix.CompletesAt 13 m
abbrev d9_prefix_14.Statement := ∀ m, ¬ NinePrefix.CompletesAt 14 m
end Bounds


/-! ## The statements of cut proposal `a35d5bb7-2970-43e8-b000-1b04a00949ca` (a cut of `d9_batch_3`), as kardashev filed them on 2026-12-01, from here to the next such heading or the end of the file.
Its one line `import Bounds.DepthNineData` is left out, because that module only imports this file. Nothing else of it is changed.
sha256 of the text as filed: 9ed519cc439a7f79caa022a166df3d68deb091f4cf278da5c5ba05d7c033b9e1 -/
namespace Bounds
abbrev d9_prefix_15.Statement := ∀ m, ¬ NinePrefix.CompletesAt 15 m
abbrev d9_prefix_16.Statement := ∀ m, ¬ NinePrefix.CompletesAt 16 m
abbrev d9_prefix_17.Statement := ∀ m, ¬ NinePrefix.CompletesAt 17 m
abbrev d9_prefix_18.Statement := ∀ m, ¬ NinePrefix.CompletesAt 18 m
abbrev d9_prefix_19.Statement := ∀ m, ¬ NinePrefix.CompletesAt 19 m
end Bounds


/-! ## The statements of cut proposal `384d9b48-9bcf-4b1d-9d94-329d270b81c2` (a cut of `d9_batch_4`), as kardashev filed them on 2026-12-01, from here to the next such heading or the end of the file.
Its one line `import Bounds.DepthNineData` is left out, because that module only imports this file. Nothing else of it is changed.
sha256 of the text as filed: 0ad0643043c1e43e4417476564d4bca0868ab6dda21bfb2a15039bc01b9d8ba1 -/
namespace Bounds
abbrev d9_prefix_20.Statement := ∀ m, ¬ NinePrefix.CompletesAt 20 m
abbrev d9_prefix_21.Statement := ∀ m, ¬ NinePrefix.CompletesAt 21 m
abbrev d9_prefix_22.Statement := ∀ m, ¬ NinePrefix.CompletesAt 22 m
abbrev d9_prefix_23.Statement := ∀ m, ¬ NinePrefix.CompletesAt 23 m
abbrev d9_prefix_24.Statement := ∀ m, ¬ NinePrefix.CompletesAt 24 m
end Bounds


/-! ## The statement of cut proposal `61de10a1-c5b9-4729-a21c-f10662666765` (a second cut of `depth_9`), as kardashev filed it on 2026-12-02, from here to the next such heading or the end of the file.
Its one line `import Bounds.DepthNineStatements` is left out, because that module only imports this file. Nothing else of it is changed.
sha256 of the text as filed: fb94195c3aa1737a6c3253e1aaf2d39bed1653d76d1a832d43a23de374f998ef -/

/-- The last two batches of the published nine-wire depth cut, collected in one module. -/
abbrev Bounds.d9_tail_67.Statement : Prop :=
  Bounds.d9_batch_6.Statement ∧ Bounds.d9_batch_7.Statement
