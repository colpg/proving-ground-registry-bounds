import Bounds.Statements
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open LeapsInBounds.EquiangularLines RealInnerProductSpace

-- Three diameters whose angles, modulo orientation, are 0, 60, 120 degrees.
private noncomputable def lines (b : ℝ) (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (![![1,0], ![1/2,b], ![1/2,-b]] i)

private theorem dot (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = ∑ j, u j * v j := by simp [PiLp.inner_apply,mul_comm]

theorem Bounds.equi_low_2 : Bounds.equi_low_2.Statement := by
  let b : ℝ := Real.sqrt 3 / 2
  have hr : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsq : b*b=3/4 := by dsimp [b];nlinarith
  refine ⟨lines b,?_,1/2,by norm_num,?_⟩
  · intro i
    have h : ‖lines b i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq,dot]
      fin_cases i <;> norm_num [lines,Fin.sum_univ_succ,hsq] <;> nlinarith
    nlinarith [norm_nonneg (lines b i)]
  · intro i j h
    rw [dot]
    fin_cases i <;> fin_cases j <;>
      first | exact (h rfl).elim | norm_num [lines,Fin.sum_univ_succ,hsq]
