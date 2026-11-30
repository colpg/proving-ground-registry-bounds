import Bounds.Statements
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private instance decCap : DecidablePred (fun s : Finset (Fin 2 → ZMod 3) => ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z → x + y + z ≠ 0) := inferInstance
private instance checkCap : DecidablePred (fun s : Finset (Fin 2 → ZMod 3) => (∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z → x + y + z ≠ 0) → s.card ≤ 4) := fun s => if h : s.card ≤ 4 then isTrue (fun _ => h) else if hc : (∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z → x + y + z ≠ 0) then isFalse (fun f => h (f hc)) else isTrue (fun a => False.elim (hc a))
theorem Bounds.cap_2 : Bounds.cap_2.Statement := by
  change ∀ s : Finset (Fin 2 → ZMod 3), (∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s,
    x ≠ y → x ≠ z → y ≠ z → x + y + z ≠ 0) → s.card ≤ 4
  decide +kernel
