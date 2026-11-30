import Bounds.Statements
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs
open Complex Real
namespace HexagonBound
private noncomputable def sector (a : ℝ) : Fin 6 :=
  if a ≤ -2*π/3 then 0 else if a ≤ -π/3 then 1 else if a ≤ 0 then 2 else
  if a ≤ π/3 then 3 else if a ≤ 2*π/3 then 4 else 5
private theorem close_angles {a b : ℝ} (a₀ : -π<a) (a₁ : a≤π)
    (b₀ : -π<b) (b₁ : b≤π) (h : sector a=sector b) : |a-b|<π/3 := by
  unfold sector at h
  split_ifs at h <;> norm_num at h <;> apply abs_lt.mpr <;> constructor <;> linarith [Real.pi_pos]
private theorem disk (z w : ℂ) (hz : ‖z‖=1) (hw : ‖w‖=1) (same : sector z.arg=sector w.arg) :
    dist z w < 1 := by
  have hnz : z ≠ 0 := fun e => by simpa [e] using hz
  have hnw : w ≠ 0 := fun e => by simpa [e] using hw
  have dif := close_angles (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
    (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _) same
  have cc := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (show π/3≤π by linarith [Real.pi_pos]) dif
  rw [Real.cos_pi_div_three,Real.cos_abs,Real.cos_sub,Complex.cos_arg hnz,Complex.cos_arg hnw,
    Complex.sin_arg,Complex.sin_arg,hz,hw] at cc
  simp only [div_one] at cc
  have iz : z.re*z.re+z.im*z.im=1 := by simpa [←Complex.normSq_apply,←Complex.sq_norm,hz]
  have iw : w.re*w.re+w.im*w.im=1 := by simpa [←Complex.normSq_apply,←Complex.sq_norm,hw]
  have dsq : (dist z w)^2=(z.re-w.re)*(z.re-w.re)+(z.im-w.im)*(z.im-w.im) := by
    rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  nlinarith [dist_nonneg (x:=z) (y:=w)]
end HexagonBound
theorem Bounds.kissing_2 : Bounds.kissing_2.Statement := by
  intro m x h
  let u := Complex.orthonormalBasisOneI.repr.symm
  let f (i : Fin m) := HexagonBound.sector (u (x i)).arg
  have inj : Function.Injective f := by
    intro i j he
    by_contra ne
    have close := HexagonBound.disk (u (x i)) (u (x j)) (by simpa using h.1 i) (by simpa using h.1 j) he
    rw [u.isometry.dist_eq] at close
    exact (not_lt_of_ge (h.2 i j ne)) close
  simpa using Fintype.card_le_of_injective f inj
