import Bounds.Statements
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Perm

set_option maxHeartbeats 0
set_option maxRecDepth 100000
open LeapsInBounds.Folding
namespace FoldCertificate
private abbrev Cell := Fin 2 × Fin 3
private abbrev Quad := Cell × Cell × Cell × Cell
private def edges : List Quad := [((0, 0), (1, 0), (0, 1), (1, 1)), ((0, 0), (1, 0), (0, 2), (1, 2)), ((0, 1), (1, 1), (0, 2), (1, 2)), ((0, 0), (0, 1), (1, 0), (1, 1)), ((0, 1), (0, 2), (1, 1), (1, 2))]
private def valid (e : Quad) : Prop :=
  let (a,b,c,d) := e
  (b.1.val = a.1.val+1 ∧ b.2=a.2 ∧ d.1.val=c.1.val+1 ∧ d.2=c.2 ∧ a.1.val%2=c.1.val%2) ∨
  (b.2.val = a.2.val+1 ∧ b.1=a.1 ∧ d.2.val=c.2.val+1 ∧ d.1=c.1 ∧ a.2.val%2=c.2.val%2)
private instance (e : Quad) : Decidable (valid e) := by unfold valid; infer_instance
private theorem admissible : ∀ e ∈ edges, valid e := by decide +kernel
private instance (a b c d : Nat) : Decidable (Cross a b c d) := by unfold Cross; infer_instance
private def accepts (p : Equiv.Perm (Fin (2*3))) : Bool :=
  edges.all fun e =>
    let (a,b,c,d) := e
    let l := finProdFinEquiv.trans p
    decide (¬Cross (l a) (l b) (l c) (l d))
private def choices := Finset.univ.filter (fun p => accepts p = true)
private theorem count_choices : choices.card ≤ 60 := by decide +kernel
end FoldCertificate
open FoldCertificate
theorem Bounds.map_2_3 : Bounds.map_2_3.Statement := by
  let encode (f : {l : Cell ≃ Fin (2*3) // IsFolding l}) : choices := by
    let p := finProdFinEquiv.symm.trans f.val
    refine ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    apply List.all_eq_true.mpr
    intro e he
    obtain ⟨a,b,c,d⟩ := e
    have ok := admissible (a,b,c,d) he
    simp only [p,Equiv.trans_apply,Equiv.symm_apply_apply]
    apply decide_eq_true
    rcases ok with ⟨h₁,h₂,h₃,h₄,h₅⟩ | ⟨h₁,h₂,h₃,h₄,h₅⟩
    · exact f.property.1 a b c d h₁ h₂ h₃ h₄ h₅
    · exact f.property.2 a b c d h₁ h₂ h₃ h₄ h₅
  have inj : Function.Injective encode := by
    intro f g h
    apply Subtype.ext
    apply Equiv.ext
    intro c
    have e := congrArg (fun t : choices => t.val (finProdFinEquiv c)) h
    simpa [encode] using e
  have card := Nat.card_le_card_of_injective encode inj
  exact card.trans (by simpa [Nat.card_eq_fintype_card] using count_choices)
