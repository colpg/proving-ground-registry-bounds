import Bounds.Statements
import Mathlib.Data.Fintype.Pi
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem covering : ∀ c : Fin 9 → Fin 2, ∃ a d : Fin 9,
    0 < d.val ∧ a.val + 2 * d.val < 9 ∧
    ∀ i : Fin 3, c ⟨(a.val + i.val * d.val) % 9, Nat.mod_lt _ (by decide)⟩ = c a := by
  decide +kernel
theorem Bounds.vdw_2_3 : Bounds.vdw_2_3.Statement := by
  intro c
  obtain ⟨a,d,hd,he,hm⟩ := covering (fun x => c x.val)
  refine ⟨a.val, d.val, hd, he, ?_⟩
  intro i hi
  have h := hm ⟨i,hi⟩
  change c ((a.val + i * d.val) % 9) = c a.val at h
  rw [Nat.mod_eq_of_lt (by have h' := Nat.mul_le_mul_right d.val (show i ≤ 2 by omega); omega)] at h
  exact h
