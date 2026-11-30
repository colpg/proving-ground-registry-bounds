import Bounds.Vdw178Split
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

open LeapsInBounds.VanDerWaerden

private def swapColour (x : Fin 2) : Fin 2 := if x = 0 then 1 else 0

private theorem swapColour_injective : Function.Injective swapColour := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all [swapColour]

theorem Bounds.cut_vdw_2_5_by_prefix :
  Bounds.Vdw178Split.case_000.Statement →
  Bounds.Vdw178Split.case_001.Statement →
  Bounds.Vdw178Split.case_010.Statement →
  Bounds.Vdw178Split.case_011.Statement →
  Bounds.Vdw178Split.case_100.Statement →
  Bounds.Vdw178Split.case_101.Statement →
  Bounds.Vdw178Split.case_110.Statement →
  Bounds.Vdw178Split.case_111.Statement →
  Bounds.vdw_2_5.Statement := by
  intro h000 h001 h010 h011 h100 h101 h110 h111
  have normalized : ∀ c : Nat → Fin 2, c 0 = 0 → HasMonoAP 2 5 178 c := by
    intro c hc
    have e1 : c 1 = 0 ∨ c 1 = 1 := by omega
    have e2 : c 2 = 0 ∨ c 2 = 1 := by omega
    have e3 : c 3 = 0 ∨ c 3 = 1 := by omega
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3
    · exact h000 c hc e1 e2 e3
    · exact h001 c hc e1 e2 e3
    · exact h010 c hc e1 e2 e3
    · exact h011 c hc e1 e2 e3
    · exact h100 c hc e1 e2 e3
    · exact h101 c hc e1 e2 e3
    · exact h110 c hc e1 e2 e3
    · exact h111 c hc e1 e2 e3
  intro c
  by_cases h0 : c 0 = 0
  · exact normalized c h0
  · have hn : (fun i => swapColour (c i)) 0 = 0 := by simp [swapColour, h0]
    obtain ⟨a, d, hd, hb, hm⟩ := normalized (fun i => swapColour (c i)) hn
    exact ⟨a, d, hd, hb, fun i hi => swapColour_injective (hm i hi)⟩

theorem Bounds.cut_vdw_2_5_split_prefix :
  ∀ p : List (Fin 2),
    Bounds.Vdw178Split.PrefixCase (p ++ [0]) →
    Bounds.Vdw178Split.PrefixCase (p ++ [1]) →
    Bounds.Vdw178Split.PrefixCase p := by
  intro p hz ho c hc
  have extend : ∀ b : Fin 2, c p.length = b →
      ∀ i (hi : i < (p ++ [b]).length), c i = (p ++ [b])[i] := by
    intro b hb i hi
    by_cases hip : i < p.length
    · simpa [List.getElem_append_left hip] using hc i hip
    · have heq : i = p.length := by simp only [List.length_append, List.length_singleton] at hi; omega
      subst i
      simpa using hb
  have h : c p.length = 0 ∨ c p.length = 1 := by omega
  rcases h with h | h
  · exact hz c (extend 0 h)
  · exact ho c (extend 1 h)

theorem Bounds.cut_vdw_2_5_case_eq_prefix :
  ∀ b1 b2 b3 : Fin 2,
    Bounds.Vdw178Split.Case b1 b2 b3 ↔
    Bounds.Vdw178Split.PrefixCase [0, b1, b2, b3] := by
  intro b1 b2 b3
  constructor
  · intro h c hp
    exact h c (hp 0 (by simp)) (hp 1 (by simp)) (hp 2 (by simp)) (hp 3 (by simp))
  · intro h c h0 h1 h2 h3
    apply h c
    intro i hi
    have hi4 : i < 4 := hi
    interval_cases i <;> simp_all
