import Bounds.Statements
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators
open RealInnerProductSpace
open LeapsInBounds.EquiangularLines
namespace LineBound
private theorem bound (d : Nat) : UpperBound d (d*(d+1)/2) := by
  classical
  intro m x hx
  obtain ⟨unit,a,ha,angle⟩ := hx
  let b : ℝ := max a 0
  have b0 : 0 ≤ b := le_max_right _ _
  have b1 : b < 1 := max_lt ha zero_lt_one
  let v (i : Fin m) : Sym2 (Fin d) → ℝ :=
    Sym2.lift ⟨fun u t => x i u * x i t, fun _ _ => mul_comm _ _⟩
  have dot (i j : Fin m) : ∑ t, x i t * x j t = inner ℝ (x i) (x j) := by
    simp [PiLp.inner_apply, mul_comm]
  have norm2 (i : Fin m) : ∑ t, x i t * x i t = 1 := by
    rw [dot, real_inner_self_eq_norm_sq, unit]; norm_num
  have sq (j k : Fin m) : (∑ t, x j t * x k t)^2 = if j=k then 1 else b^2 := by
    by_cases h : j=k
    · subst j
      simp [norm2]
    · rw [if_neg h,dot,←sq_abs,angle j k h]
      have hn : 0 ≤ a := (angle j k h) ▸ abs_nonneg _
      simp [b,max_eq_left hn]
  have independent : LinearIndependent ℝ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro w zero k
    have coords (u t : Fin d) : ∑ j, w j * (x j u * x j t) = 0 := by
      have e := congrFun zero s(u,t)
      simpa [v,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using e
    have trace : ∑ j, w j = 0 := calc
      ∑ j, w j = ∑ j, w j * ∑ t, x j t * x j t := by simp [norm2]
      _ = ∑ t, ∑ j, w j * (x j t * x j t) := by simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      _ = 0 := by simp [coords]
    have measure : ∑ j, w j * (∑ t, x j t * x k t)^2 = 0 := calc
      _ = ∑ u, ∑ t, ∑ j, w j * ((x j u * x k u) * (x j t * x k t)) := by
        simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.sum_comm]
      _ = ∑ u, ∑ t, (∑ j, w j * (x j u * x j t)) * (x k u * x k t) := by
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun j _ => ?_)))
        ring
      _ = 0 := by simp [coords]
    have pivot : w k * (1-b^2) = 0 := calc
      _ = (∑ j : Fin m, (if j=k then w j*(1-b^2) else 0)) + (∑ j, w j)*b^2 := by simp [trace]
      _ = ∑ j, w j * (∑ t, x j t*x k t)^2 := by
        rw [Finset.sum_mul,←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [sq]
        split <;> ring
      _ = 0 := measure
    exact (mul_eq_zero.mp pivot).resolve_right (by nlinarith [mul_pos (sub_pos.mpr b1) (show 0 < 1+b by linarith)])
  have card := independent.fintype_card_le_finrank
  simpa [Module.finrank_pi,Sym2.card,Nat.choose_two_right,Nat.mul_comm] using card
end LineBound

theorem Bounds.equi_23 : Bounds.equi_23.Statement := LineBound.bound 23
