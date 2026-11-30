import Bounds.Vdw178Split
import Mathlib.Tactic.FinCases

theorem Bounds.cut_vdw_2_5_by_prefix :
  Bounds.Vdw178Split.case_000.Statement →
  Bounds.Vdw178Split.case_001.Statement →
  Bounds.Vdw178Split.case_010.Statement →
  Bounds.Vdw178Split.case_011.Statement →
  Bounds.Vdw178Split.case_100.Statement →
  Bounds.Vdw178Split.case_101.Statement →
  Bounds.Vdw178Split.case_110.Statement →
  Bounds.Vdw178Split.case_111.Statement →
  Bounds.vdw_2_5.Statement := sorry

theorem Bounds.cut_vdw_2_5_split_prefix :
  ∀ p : List (Fin 2),
    Bounds.Vdw178Split.PrefixCase (p ++ [0]) →
    Bounds.Vdw178Split.PrefixCase (p ++ [1]) →
    Bounds.Vdw178Split.PrefixCase p := sorry

theorem Bounds.cut_vdw_2_5_case_eq_prefix :
  ∀ b1 b2 b3 : Fin 2,
    Bounds.Vdw178Split.Case b1 b2 b3 ↔
    Bounds.Vdw178Split.PrefixCase [0, b1, b2, b3] := sorry
