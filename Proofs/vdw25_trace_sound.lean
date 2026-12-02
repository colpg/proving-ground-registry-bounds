import Bounds.Statements

namespace ProgressionRUP
def Holds (v : Nat → Prop) (c : Clause) : Prop :=
  (∃ i, c.pos.testBit i = true ∧ v i) ∨ (∃ i, c.neg.testBit i = true ∧ ¬ v i)
def Fits (v : Nat → Prop) (s : Clause) : Prop :=
  (∀ i, s.pos.testBit i = true → v i) ∧ (∀ i, s.neg.testBit i = true → ¬v i)
theorem subset_read {a b} (h : subset a b = true) {i} (hi : a.testBit i = true) : b.testBit i = true := by
  have e : a &&& b = a := beq_iff_eq.mp h
  have eq := congrArg (fun n : Nat => n.testBit i) e
  simpa [Nat.testBit_and,hi] using eq

theorem fit_opposite {v c} (h : ¬ Holds v c) : Fits v (opposite c) := by
  constructor
  · intro i hi
    exact Classical.byContradiction fun n => h (Or.inr ⟨i,hi,n⟩)
  · intro i hi p
    exact h (Or.inl ⟨i,hi,p⟩)

theorem clash {v s c} (fit : Fits v s) (hold : Holds v c) (ok : covered s c = true) : False := by
  have cut:=Bool.and_eq_true_iff.mp ok
  rcases hold with ⟨i,mem,t⟩ | ⟨i,mem,f⟩
  · exact fit.2 i (subset_read cut.1 mem) t
  · exact f (fit.1 i (subset_read cut.2 mem))

theorem fits_mark {v s} (fit : Fits v s) (i : Nat) (p : Bool)
    (hv : if p then v i else ¬v i) : Fits v (mark s p i) := by
  cases p
  · refine ⟨fit.1,?_⟩
    intro j hj
    change (s.neg ||| 2^i).testBit j = true at hj
    rw [Nat.testBit_or,Bool.or_eq_true] at hj
    rcases hj with h | h
    · exact fit.2 j h
    · have eq : i=j := by simpa [Nat.testBit_two_pow,eq_comm] using h
      subst j;exact hv
  · refine ⟨?_,fit.2⟩
    intro j hj
    change (s.pos ||| 2^i).testBit j = true at hj
    rw [Nat.testBit_or,Bool.or_eq_true] at hj
    rcases hj with h | h
    · exact fit.1 j h
    · have eq : i=j := by simpa [Nat.testBit_two_pow,eq_comm] using h
      subst j;exact hv

theorem chain_clash {v table limit last} (previous : ∀ j, j < limit → Holds v (table j))
    (hs : List Hint) (s : Clause) (fit : Fits v s) (check : chain table limit last hs s = true) : False := by
  induction hs generalizing s with
  | nil =>
    obtain ⟨lt,ok⟩ := Bool.and_eq_true_iff.mp check
    exact clash fit (previous last (of_decide_eq_true lt)) ok
  | cons h hs ih =>
    obtain ⟨front,tail⟩ := Bool.and_eq_true_iff.mp check
    obtain ⟨lt,ok⟩ := Bool.and_eq_true_iff.mp front
    have hold := previous h.ref (of_decide_eq_true lt)
    have hv : if h.positive then v h.variableId else ¬v h.variableId := by
      cases e : h.positive
      · simp only [Bool.false_eq_true,↓reduceIte]
        intro pos
        apply clash (fits_mark fit h.variableId (!h.positive) ?_) hold ok
        simpa [e] using pos
      · simp only [↓reduceIte]
        apply Classical.byContradiction
        intro neg
        apply clash (fits_mark fit h.variableId (!h.positive) ?_) hold ok
        simpa [e] using neg
    exact ih _ (fits_mark fit h.variableId h.positive hv) tail

theorem row_sound {v table limit last} (previous : ∀ j, j < limit → Holds v (table j))
    (hs : List Hint) (target : Clause)
    (check : chain table limit last hs (opposite target) = true) : Holds v target :=
  Classical.byContradiction fun h => chain_clash previous hs _ (fit_opposite h) check

end ProgressionRUP

namespace ProgressionRUP
open LeapsInBounds.VanDerWaerden
private theorem has_pattern (a d j : Nat)
    (h : j=a ∨ j=a+d ∨ j=a+2*d ∨ j=a+3*d ∨ j=a+4*d) :
    (pattern a d).testBit j = true := by
  simp only [pattern,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
  rcases h with h | h | h | h | h <;> simp [h]

private theorem mono_if {c : Nat → Fin 2} (a d : Nat) (hd : 0 < d) (hb : a+4*d < 178)
    (uniform : ∀ i, i < 5 → c (a+i*d) = c a) : HasMonoAP 2 5 178 c :=
  ⟨a,d,hd,hb,uniform⟩

private theorem two_colors (x y base : Fin 2) (hx : x ≠ base) (hy : y ≠ base) : x = y := by
  fin_cases x <;> fin_cases y <;> fin_cases base <;> trivial

private theorem covered_index (a d i : Nat) (hi : i < 5) : (pattern a d).testBit (a+i*d) = true := by
  apply has_pattern
  have v : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases v with rfl | rfl | rfl | rfl | rfl <;> simp

private theorem valid_initial (c : Nat → Fin 2) (no : ¬ HasMonoAP 2 5 178 c)
    (r : Clause) (base : Initial r) : Holds (fun j => c j ≠ c 0) r := by
  rcases base with rfl | ⟨a,d,hd,hb,h⟩
  · exact Or.inr ⟨0,by decide,fun h => h rfl⟩
  rcases h with rfl | rfl
  · left
    apply Classical.byContradiction
    intro none
    have same (i : Nat) (hi : i < 5) : c (a+i*d) = c 0 := by
      exact Classical.byContradiction fun h => none ⟨a+i*d,covered_index a d i hi,h⟩
    exact no (mono_if a d hd hb (fun i hi => (same i hi).trans (by simpa using (same 0 (by decide)).symm)))
  · right
    apply Classical.byContradiction
    intro none
    have diff (i : Nat) (hi : i < 5) : c (a+i*d) ≠ c 0 := by
      intro h
      exact none ⟨a+i*d,covered_index a d i hi,fun h' => h' h⟩
    exact no (mono_if a d hd hb (fun i hi => two_colors _ _ _ (diff i hi) (by simpa using diff 0 (by decide))))

theorem refutation_sound : Bounds.vdw25_trace_sound.Statement := by
  intro t last range empty c
  apply Classical.byContradiction
  intro no
  have every (i : Nat) (hi : i ≤ last) : Holds (fun j => c j ≠ c 0) (t i) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      rcases range i (Nat.zero_le _) (by omega) with base | ⟨j,hs,check⟩
      · exact valid_initial c no _ base
      · exact row_sound (fun k hk => ih k hk (by omega)) hs _ check
  have e:=every last (by omega)
  rw [empty] at e
  rcases e with ⟨i,h,_⟩ | ⟨i,h,_⟩ <;> simp at h

end ProgressionRUP

theorem Bounds.vdw25_trace_sound : Bounds.vdw25_trace_sound.Statement := ProgressionRUP.refutation_sound
