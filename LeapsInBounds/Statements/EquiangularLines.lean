module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Equiangular lines

Formal statements of bounds on `N(d)`: the largest number of lines through the
origin in `ℝᵈ` such that the angle between any two of them is the same.

Each line is given by a unit vector `x i` spanning it. The lines are
equiangular when `|⟪x i, x j⟫|` is the same number `a` for every pair of
distinct lines, and distinct lines need `a < 1`. Orthogonal lines (`a = 0`)
count too, though there are at most `d` of them.

A certificate for `equiangular-lines-{d}` with lower bound `k` must prove
`LowerBound d k`, and one with upper bound `k` must prove `UpperBound d k`.

This file is trusted: changing it changes what every certificate means.
-/

@[expose] public section

namespace LeapsInBounds.EquiangularLines

open RealInnerProductSpace

/-- The unit vectors `x` span equiangular lines: the absolute value of the
inner product of any two of them is the same number `a < 1`. -/
def IsEquiangular {d m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, ‖x i‖ = 1) ∧ ∃ a : ℝ, a < 1 ∧ ∀ i j, i ≠ j → |⟪x i, x j⟫| = a

/-- `N(d) ≥ k`: some `k` equiangular lines lie in `ℝᵈ`. -/
def LowerBound (d k : ℕ) : Prop :=
  ∃ x : Fin k → EuclideanSpace ℝ (Fin d), IsEquiangular x

/-- `N(d) ≤ k`: every set of equiangular lines in `ℝᵈ` has at most `k` lines. -/
def UpperBound (d k : ℕ) : Prop :=
  ∀ m, ∀ x : Fin m → EuclideanSpace ℝ (Fin d), IsEquiangular x → m ≤ k

/-- Sanity check on the definitions: a lower bound never exceeds an upper bound. -/
theorem LowerBound.le_of_upperBound {d k l : ℕ} (hl : LowerBound d k)
    (hu : UpperBound d l) : k ≤ l := by
  obtain ⟨x, hx⟩ := hl
  exact hu k x hx

end LeapsInBounds.EquiangularLines
