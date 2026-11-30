import Bounds.Statements
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open LeapsInBounds.Superpermutation
private theorem fails : ∀ x : Fin 8 → Fin 3, ∃ p : Equiv.Perm (Fin 3),
    ¬ List.ofFn p <:+: List.ofFn x := by decide +kernel
theorem Bounds.superperm_3 : Bounds.superperm_3.Statement := by
  intro s hs
  by_contra h
  have hlen : s.length ≤ 8 := by omega
  let t := s ++ List.replicate (8 - s.length) (0 : Fin 3)
  have ht : t.length = 8 := by simp [t, Nat.add_sub_of_le hlen]
  let x : Fin 8 → Fin 3 := fun i => t.get (i.cast ht.symm)
  have he : List.ofFn x = t := by
    apply List.ext_getElem
    · simp [ht]
    · intro i h₁ h₂
      rw [List.getElem_ofFn]
      rfl
  obtain ⟨p, hp⟩ := fails x
  apply hp
  rw [he]
  exact (hs p).trans (List.infix_append_left ..)
