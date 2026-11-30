import Bounds.Statements
open LeapsInBounds.BusyBeaver
namespace BlankRun
private theorem stepRun {n : Nat} (M : Machine n) (q : Fin n) (k : Nat) :
    M.run q (k+1) = M.step (M.run q k) := Function.iterate_succ_apply' _ _ _
private theorem atMostOne : ShiftUpperBound 1 1 := by
  intro M q k halt
  generalize hδ : M.δ q false = tr
  obtain ⟨w,dir,next⟩ := tr
  cases next with
  | none =>
    by_contra h
    have still := halt.2 1 (by omega)
    exact still (by rw [stepRun]; simp [Machine.run, Machine.step, hδ])
  | some q' =>
    have eq : q'=q := Subsingleton.elim _ _
    subst q'
    cases dir with
    | true =>
      have run (t : Nat) : (M.run q t).state = some q ∧
          ∀ j ≥ (M.run q t).head, (M.run q t).tape j = false := by
        induction t with
        | zero => exact ⟨rfl, fun _ _ => rfl⟩
        | succ t ih =>
          rcases ih with ⟨hs,ht⟩
          rw [stepRun]
          simp only [Machine.step,hs,ht _ le_rfl,hδ, if_true]
          refine ⟨True.intro,fun j hj => ?_⟩
          rw [Function.update_of_ne (by omega)]
          exact ht j (by omega)
      have impossible := (run k).1
      rw [halt.1] at impossible
      contradiction
    | false =>
      have run (t : Nat) : (M.run q t).state = some q ∧
          ∀ j ≤ (M.run q t).head, (M.run q t).tape j = false := by
        induction t with
        | zero => exact ⟨rfl, fun _ _ => rfl⟩
        | succ t ih =>
          rcases ih with ⟨hs,ht⟩
          rw [stepRun]
          simp only [Machine.step,hs,ht _ le_rfl,hδ, Bool.false_eq_true, if_false]
          refine ⟨True.intro,fun j hj => ?_⟩
          rw [Function.update_of_ne (by omega)]
          exact ht j (by omega)
      have impossible := (run k).1
      rw [halt.1] at impossible
      contradiction
end BlankRun

theorem Bounds.bb_ones_1 : Bounds.bb_ones_1.Statement := by
  intro M q k hk
  have small := BlankRun.atMostOne M q k hk
  have pos : k ≠ 0 := by
    rintro rfl
    have bad := hk.1
    contradiction
  have one : k=1 := by omega
  subst k
  generalize hδ : M.δ q false = tr
  obtain ⟨w,dir,next⟩ := tr
  change Set.ncard {i : Int | (M.run q 1).tape i = true} ≤ 1
  apply le_trans (Set.ncard_le_ncard (t := ({0} : Set Int)) ?_)
  · simp
  · intro i hi
    by_contra ne
    have ni : i ≠ 0 := by simpa using ne
    change (M.run q 1).tape i = true at hi
    rw [BlankRun.stepRun] at hi
    simp [Machine.run,Machine.step,hδ,Function.update_of_ne ni] at hi
