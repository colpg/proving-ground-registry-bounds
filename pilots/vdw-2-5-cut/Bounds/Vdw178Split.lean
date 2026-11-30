import Bounds.Statements

/-! Proposed split of the known bound W(2,5) ≤ 178, by Excelsior, 2026-11-30.
The first colour is normalized to zero by swapping the two colours.
The remaining eight statements cover the colours at positions 1, 2 and 3.
No child statement is assumed to have been proved by this proposal.
Apache-2.0.
-/
namespace Bounds.Vdw178Split
open LeapsInBounds.VanDerWaerden

def Case (b1 b2 b3 : Fin 2) : Prop :=
  ∀ c : Nat → Fin 2, c 0 = 0 → c 1 = b1 → c 2 = b2 → c 3 = b3 →
    HasMonoAP 2 5 178 c

abbrev case_000.Statement : Prop := Case 0 0 0
abbrev case_001.Statement : Prop := Case 0 0 1
abbrev case_010.Statement : Prop := Case 0 1 0
abbrev case_011.Statement : Prop := Case 0 1 1
abbrev case_100.Statement : Prop := Case 1 0 0
abbrev case_101.Statement : Prop := Case 1 0 1
abbrev case_110.Statement : Prop := Case 1 1 0
abbrev case_111.Statement : Prop := Case 1 1 1

/-- A child may be divided again by extending the fixed prefix. -/
def PrefixCase (p : List (Fin 2)) : Prop :=
  ∀ c : Nat → Fin 2, (∀ i (hi : i < p.length), c i = p[i]) →
    HasMonoAP 2 5 178 c

end Bounds.Vdw178Split
