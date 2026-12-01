import Bounds.Statements
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open LeapsInBounds.EquiangularLines RealInnerProductSpace

private def axes (t : ℝ) (i : Fin 6) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (![![0,1,t,0], ![0,1,-t,0], ![1,t,0,0], ![1,-t,0,0], ![t,0,1,0], ![t,0,-1,0]] i)

private theorem square_axes (t : ℝ) (i : Fin 6) :
    ‖axes t i‖ ^ 2 = 1+t^2 := by
  have dot (u v : EuclideanSpace ℝ (Fin 4)) :
      inner ℝ u v = ∑ j, u j * v j := by simp [PiLp.inner_apply,mul_comm]
  rw [← real_inner_self_eq_norm_sq,dot]
  fin_cases i <;> simp [axes,Fin.sum_univ_succ] <;> ring

private theorem cross_axes (t : ℝ) (ht : t^2=t+1) (hp : 0<t)
    (i j : Fin 6) (hij : i≠j) : |inner ℝ (axes t i) (axes t j)| = t := by
  have hm : 1 - t*t = -t := by nlinarith
  have hd : t*t - 1 = t := by nlinarith
  fin_cases i <;> fin_cases j <;>
    first | exact (hij rfl).elim | (
      simp [axes,PiLp.inner_apply,Fin.sum_univ_succ,hm,hd,abs_of_pos hp] <;>
      first | rw [abs_of_nonneg] <;> nlinarith | rw [abs_of_nonpos] <;> nlinarith)

theorem Bounds.equi_low_4 : Bounds.equi_low_4.Statement := by
  let t : ℝ := (1+Real.sqrt 5)/2
  have hr : (Real.sqrt 5)^2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  have hp : 0<t := by dsimp [t]; positivity
  have ht : t^2=t+1 := by dsimp [t];nlinarith
  let s := Real.sqrt (1+t^2)
  have hpos : 0<s := by dsimp [s];positivity
  have hsq : s^2=1+t^2 := Real.sq_sqrt (by positivity)
  have hn (i : Fin 6) : ‖axes t i‖=s := by
    nlinarith [square_axes t i,norm_nonneg (axes t i)]
  refine ⟨fun i => s⁻¹ • axes t i, ?_, s⁻¹ * (s⁻¹ * t), ?_, ?_⟩
  · intro i
    simp [norm_smul,Real.norm_eq_abs,hn,abs_of_pos hpos,ne_of_gt hpos]
  · have hlt : t<s*s := by nlinarith
    have he : s⁻¹ * (s⁻¹*t) = t/(s*s) := by ring
    rw [he,div_lt_one (mul_pos hpos hpos)]
    exact hlt
  · intro i j hij
    rw [real_inner_smul_left,real_inner_smul_right,abs_mul,abs_mul,cross_axes t ht hp i j hij]
    simp [abs_of_pos hpos]
