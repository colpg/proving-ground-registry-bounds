import Bounds.Statements
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Perm
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open LeapsInBounds.VanDerWaerden
namespace ThreeColors
private structure State where
  b₀ : Nat
  b₁ : Nat
  b₂ : Nat
  f₀ : Nat
  f₁ : Nat
  f₂ : Nat
private def before (s : State) (v : Fin 3) := if v=0 then s.b₀ else if v=1 then s.b₁ else s.b₂
private def forbid (s : State) (v : Fin 3) := if v=0 then s.f₀ else if v=1 then s.f₁ else s.f₂
private def step (s : State) (v : Fin 3) : State :=
  ⟨(s.b₀ <<< 1) ||| (if v=0 then 1 else 0), (s.b₁ <<< 1) ||| (if v=1 then 1 else 0),
   (s.b₂ <<< 1) ||| (if v=2 then 1 else 0), (s.f₀ >>> 1) ||| (if v=0 then s.b₀ else 0),
   (s.f₁ >>> 1) ||| (if v=1 then s.b₁ else 0), (s.f₂ >>> 1) ||| (if v=2 then s.b₂ else 0)⟩
private theorem before_step (s : State) (v w : Fin 3) :
    before (step s v) w = (before s w <<< 1) ||| (if v=w then 1 else 0) := by
  fin_cases v <;> fin_cases w <;> rfl
private theorem forbid_step (s : State) (v w : Fin 3) :
    forbid (step s v) w = (forbid s w >>> 1) ||| (if v=w then before s w else 0) := by
  fin_cases v <;> fin_cases w <;> rfl

private def search : Nat → State → Bool
  | 0, _ => true
  | n+1, s =>
    let branch := fun v => !(forbid s v).testBit 0 && search n (step s v)
    branch 0 || branch 1 || branch 2

private def pastOK (s : State) (c : Nat → Fin 3) (i : Nat) : Prop :=
  ∀ v t, (before s v).testBit t=true → t < i ∧ c (i-1-t)=v
private def banOK (s : State) (c : Nat → Fin 3) (i : Nat) : Prop :=
  ∀ v t, (forbid s v).testBit t=true → ∃ a d, 0<d ∧ a+2*d=i+t ∧ c a=v ∧ c (a+d)=v

private theorem next_past (c : Nat → Fin 3) (i : Nat) (s : State) (hp : pastOK s c i) :
    pastOK (step s (c i)) c (i+1) := by
  intro v t h
  rw [before_step,Nat.testBit_or] at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [Nat.testBit_shiftLeft] at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨ht,col⟩ := hp v _ h.2
    exact ⟨by omega,by rwa [show i+1-1-t=i-1-(t-1) by omega]⟩
  · split at h
    · rename_i e
      have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
      subst t
      simpa using e
    · simp at h

private theorem next_ban (c : Nat → Fin 3) (i : Nat) (s : State) (hp : pastOK s c i) (hf : banOK s c i) :
    banOK (step s (c i)) c (i+1) := by
  intro v t h
  rw [forbid_step,Nat.testBit_or] at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [Nat.testBit_shiftRight] at h
    obtain ⟨a,d,hd,endpt,ha,hb⟩ := hf v _ h
    exact ⟨a,d,hd,by omega,ha,hb⟩
  · split at h
    · rename_i e
      obtain ⟨ht,col⟩ := hp v t h
      exact ⟨i-1-t,t+1,by omega,by omega,col,by rwa [show i-1-t+(t+1)=i by omega]⟩
    · simp at h

private theorem present (c : Nat → Fin 3) (no : ¬HasMonoAP 3 3 27 c)
    (n i : Nat) (len : n+i=27) (s : State) (hp : pastOK s c i) (hf : banOK s c i) : search n s=true := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    have allowed : (forbid s (c i)).testBit 0 = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨a,d,hd,endpt,aa,bb⟩ := hf _ _ h
      apply no
      refine ⟨a,d,hd,by omega,?_⟩
      intro j hj
      have cases : j=0 ∨ j=1 ∨ j=2 := by omega
      rcases cases with rfl | rfl | rfl
      · simp
      · simpa using bb.trans aa.symm
      · change c (a+2*d)=c a
        rw [show a+2*d=i by omega,aa]
    have tail := ih (i+1) (by omega) (step s (c i)) (next_past c i s hp) (next_ban c i s hp hf)
    have branch : (!(forbid s (c i)).testBit 0 && search n (step s (c i)))=true := by simp [allowed,tail]
    change (_ || _ || _)=true
    rcases (show c i=0 ∨ c i=1 ∨ c i=2 from by have := (c i).isLt; omega) with e | e | e <;>
      rw [e] at branch <;> simp only [Bool.or_eq_true] <;> first
       | exact Or.inl (Or.inl branch)
       | exact Or.inl (Or.inr branch)
       | exact Or.inr branch
private def zero : State := ⟨0,0,0,0,0,0⟩
private theorem divide (k : Nat) (s : State)
    (h : ∀ v : Fin 3, (forbid s v).testBit 0=false → search k (step s v)=false) :
    search (k+1) s=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  simp only [search,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at yes
  rcases yes with (⟨e,t⟩ | ⟨e,t⟩) | ⟨e,t⟩
  · exact Bool.noConfusion (t.symm.trans (h 0 e))
  · exact Bool.noConfusion (t.symm.trans (h 1 e))
  · exact Bool.noConfusion (t.symm.trans (h 2 e))
private theorem normalizeColors : ∀ a b c : Fin 3, ¬(a=b ∧ b=c) →
    ∃ e : Equiv.Perm (Fin 3), e a=0 ∧
    ((e b=0 ∧ e c=1) ∨ (e b=1 ∧ (e c=0 ∨ e c=1 ∨ e c=2))) := by decide +kernel
private theorem case001001 : search 21 (⟨54,9,0,7,4,0⟩ : State)=false := by
  decide +kernel
private theorem case001002 : search 21 (⟨54,8,1,7,0,0⟩ : State)=false := by
  decide +kernel
private theorem case00100 : search 22 (⟨27,4,0,15,0,0⟩ : State)=false := by
  apply divide 21 (⟨27,4,0,15,0,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact False.elim ((by decide : (15:Nat).testBit 0 ≠ false) allowed)
  · exact case001001
  · exact case001002
private theorem case001011 : search 21 (⟨52,11,0,1,5,0⟩ : State)=false := by
  decide +kernel
private theorem case001012 : search 21 (⟨52,10,1,1,1,0⟩ : State)=false := by
  decide +kernel
private theorem case00101 : search 22 (⟨26,5,0,3,2,0⟩ : State)=false := by
  apply divide 21 (⟨26,5,0,3,2,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact False.elim ((by decide : (3:Nat).testBit 0 ≠ false) allowed)
  · exact case001011
  · exact case001012
private theorem case001021 : search 21 (⟨52,9,2,1,4,0⟩ : State)=false := by
  decide +kernel
private theorem case001022 : search 21 (⟨52,8,3,1,0,1⟩ : State)=false := by
  decide +kernel
private theorem case00102 : search 22 (⟨26,4,1,3,0,0⟩ : State)=false := by
  apply divide 21 (⟨26,4,1,3,0,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact False.elim ((by decide : (3:Nat).testBit 0 ≠ false) allowed)
  · exact case001021
  · exact case001022
private theorem case0010 : search 23 (⟨13,2,0,6,0,0⟩ : State)=false := by
  apply divide 22 (⟨13,2,0,6,0,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact case00100
  · exact case00101
  · exact case00102
private theorem case001100 : search 21 (⟨51,12,0,31,0,0⟩ : State)=false := by
  decide +kernel
private theorem case001101 : search 21 (⟨50,13,0,6,6,0⟩ : State)=false := by
  decide +kernel
private theorem case001102 : search 21 (⟨50,12,1,6,0,0⟩ : State)=false := by
  decide +kernel
private theorem case00110 : search 22 (⟨25,6,0,12,0,0⟩ : State)=false := by
  apply divide 21 (⟨25,6,0,12,0,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact case001100
  · exact case001101
  · exact case001102
private theorem case001120 : search 21 (⟨49,12,2,24,0,0⟩ : State)=false := by
  decide +kernel
private theorem case001121 : search 21 (⟨48,13,2,0,6,0⟩ : State)=false := by
  decide +kernel
private theorem case001122 : search 21 (⟨48,12,3,0,0,1⟩ : State)=false := by
  decide +kernel
private theorem case00112 : search 22 (⟨24,6,1,0,0,0⟩ : State)=false := by
  apply divide 21 (⟨24,6,1,0,0,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact case001120
  · exact case001121
  · exact case001122
private theorem case0011 : search 23 (⟨12,3,0,0,1,0⟩ : State)=false := by
  apply divide 22 (⟨12,3,0,0,1,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact case00110
  · exact False.elim ((by decide : (1:Nat).testBit 0 ≠ false) allowed)
  · exact case00112
private theorem case001200 : search 21 (⟨51,8,4,31,0,0⟩ : State)=false := by
  decide +kernel
private theorem case001201 : search 21 (⟨50,9,4,6,4,0⟩ : State)=false := by
  decide +kernel
private theorem case001202 : search 21 (⟨50,8,5,6,0,2⟩ : State)=false := by
  decide +kernel
private theorem case00120 : search 22 (⟨25,4,2,12,0,0⟩ : State)=false := by
  apply divide 21 (⟨25,4,2,12,0,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact case001200
  · exact case001201
  · exact case001202
private theorem case001210 : search 21 (⟨49,10,4,24,1,0⟩ : State)=false := by
  decide +kernel
private theorem case001211 : search 21 (⟨48,11,4,0,5,0⟩ : State)=false := by
  decide +kernel
private theorem case001212 : search 21 (⟨48,10,5,0,1,2⟩ : State)=false := by
  decide +kernel
private theorem case00121 : search 22 (⟨24,5,2,0,2,0⟩ : State)=false := by
  apply divide 21 (⟨24,5,2,0,2,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact case001210
  · exact case001211
  · exact case001212
private theorem case001220 : search 21 (⟨49,8,6,24,0,0⟩ : State)=false := by
  decide +kernel
private theorem case001221 : search 21 (⟨48,9,6,0,4,0⟩ : State)=false := by
  decide +kernel
private theorem case00122 : search 22 (⟨24,4,3,0,0,1⟩ : State)=false := by
  apply divide 21 (⟨24,4,3,0,0,1⟩ : State)
  intro v allowed
  fin_cases v
  · exact case001220
  · exact case001221
  · exact False.elim ((by decide : (1:Nat).testBit 0 ≠ false) allowed)
private theorem case0012 : search 23 (⟨12,2,1,0,0,0⟩ : State)=false := by
  apply divide 22 (⟨12,2,1,0,0,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact case00120
  · exact case00121
  · exact case00122
private theorem case001 : search 24 (⟨6,1,0,0,0,0⟩ : State)=false := by
  apply divide 23 (⟨6,1,0,0,0,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact case0010
  · exact case0011
  · exact case0012
private theorem case010010 : search 21 (⟨45,18,0,23,2,0⟩ : State)=false := by
  decide +kernel
private theorem case010011 : search 21 (⟨44,19,0,1,11,0⟩ : State)=false := by
  decide +kernel
private theorem case010012 : search 21 (⟨44,18,1,1,2,0⟩ : State)=false := by
  decide +kernel
private theorem case01001 : search 22 (⟨22,9,0,2,4,0⟩ : State)=false := by
  apply divide 21 (⟨22,9,0,2,4,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact case010010
  · exact case010011
  · exact case010012
private theorem case010020 : search 21 (⟨45,16,2,23,0,0⟩ : State)=false := by
  decide +kernel
private theorem case010021 : search 21 (⟨44,17,2,1,8,0⟩ : State)=false := by
  decide +kernel
private theorem case010022 : search 21 (⟨44,16,3,1,0,1⟩ : State)=false := by
  decide +kernel
private theorem case01002 : search 22 (⟨22,8,1,2,0,0⟩ : State)=false := by
  apply divide 21 (⟨22,8,1,2,0,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact case010020
  · exact case010021
  · exact case010022
private theorem case0100 : search 23 (⟨11,4,0,5,0,0⟩ : State)=false := by
  apply divide 22 (⟨11,4,0,5,0,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact False.elim ((by decide : (5:Nat).testBit 0 ≠ false) allowed)
  · exact case01001
  · exact case01002
private theorem case010110 : search 21 (⟨41,22,0,20,2,0⟩ : State)=false := by
  decide +kernel
private theorem case010112 : search 21 (⟨40,22,1,0,2,0⟩ : State)=false := by
  decide +kernel
private theorem case01011 : search 22 (⟨20,11,0,0,5,0⟩ : State)=false := by
  apply divide 21 (⟨20,11,0,0,5,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact case010110
  · exact False.elim ((by decide : (5:Nat).testBit 0 ≠ false) allowed)
  · exact case010112
private theorem case010120 : search 21 (⟨41,20,2,20,0,0⟩ : State)=false := by
  decide +kernel
private theorem case010122 : search 21 (⟨40,20,3,0,0,1⟩ : State)=false := by
  decide +kernel
private theorem case01012 : search 22 (⟨20,10,1,0,1,0⟩ : State)=false := by
  apply divide 21 (⟨20,10,1,0,1,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact case010120
  · exact False.elim ((by decide : (1:Nat).testBit 0 ≠ false) allowed)
  · exact case010122
private theorem case0101 : search 23 (⟨10,5,0,1,2,0⟩ : State)=false := by
  apply divide 22 (⟨10,5,0,1,2,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact False.elim ((by decide : (1:Nat).testBit 0 ≠ false) allowed)
  · exact case01011
  · exact case01012
private theorem case010210 : search 21 (⟨41,18,4,20,2,0⟩ : State)=false := by
  decide +kernel
private theorem case010211 : search 21 (⟨40,19,4,0,11,0⟩ : State)=false := by
  decide +kernel
private theorem case010212 : search 21 (⟨40,18,5,0,2,2⟩ : State)=false := by
  decide +kernel
private theorem case01021 : search 22 (⟨20,9,2,0,4,0⟩ : State)=false := by
  apply divide 21 (⟨20,9,2,0,4,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact case010210
  · exact case010211
  · exact case010212
private theorem case010220 : search 21 (⟨41,16,6,20,0,0⟩ : State)=false := by
  decide +kernel
private theorem case010221 : search 21 (⟨40,17,6,0,8,0⟩ : State)=false := by
  decide +kernel
private theorem case01022 : search 22 (⟨20,8,3,0,0,1⟩ : State)=false := by
  apply divide 21 (⟨20,8,3,0,0,1⟩ : State)
  intro v allowed
  fin_cases v
  · exact case010220
  · exact case010221
  · exact False.elim ((by decide : (1:Nat).testBit 0 ≠ false) allowed)
private theorem case0102 : search 23 (⟨10,4,1,1,0,0⟩ : State)=false := by
  apply divide 22 (⟨10,4,1,1,0,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact False.elim ((by decide : (1:Nat).testBit 0 ≠ false) allowed)
  · exact case01021
  · exact case01022
private theorem case010 : search 24 (⟨5,2,0,2,0,0⟩ : State)=false := by
  apply divide 23 (⟨5,2,0,2,0,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact case0100
  · exact case0101
  · exact case0102
private theorem case011001 : search 21 (⟨38,25,0,5,12,0⟩ : State)=false := by
  decide +kernel
private theorem case011002 : search 21 (⟨38,24,1,5,0,0⟩ : State)=false := by
  decide +kernel
private theorem case01100 : search 22 (⟨19,12,0,11,0,0⟩ : State)=false := by
  apply divide 21 (⟨19,12,0,11,0,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact False.elim ((by decide : (11:Nat).testBit 0 ≠ false) allowed)
  · exact case011001
  · exact case011002
private theorem case011010 : search 21 (⟨37,26,0,19,3,0⟩ : State)=false := by
  decide +kernel
private theorem case011011 : search 21 (⟨36,27,0,1,15,0⟩ : State)=false := by
  decide +kernel
private theorem case011012 : search 21 (⟨36,26,1,1,3,0⟩ : State)=false := by
  decide +kernel
private theorem case01101 : search 22 (⟨18,13,0,2,6,0⟩ : State)=false := by
  apply divide 21 (⟨18,13,0,2,6,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact case011010
  · exact case011011
  · exact case011012
private theorem case011020 : search 21 (⟨37,24,2,19,0,0⟩ : State)=false := by
  decide +kernel
private theorem case011021 : search 21 (⟨36,25,2,1,12,0⟩ : State)=false := by
  decide +kernel
private theorem case011022 : search 21 (⟨36,24,3,1,0,1⟩ : State)=false := by
  decide +kernel
private theorem case01102 : search 22 (⟨18,12,1,2,0,0⟩ : State)=false := by
  apply divide 21 (⟨18,12,1,2,0,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact case011020
  · exact case011021
  · exact case011022
private theorem case0110 : search 23 (⟨9,6,0,4,0,0⟩ : State)=false := by
  apply divide 22 (⟨9,6,0,4,0,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact case01100
  · exact case01101
  · exact case01102
private theorem case011200 : search 21 (⟨35,24,4,21,0,0⟩ : State)=false := by
  decide +kernel
private theorem case011201 : search 21 (⟨34,25,4,4,12,0⟩ : State)=false := by
  decide +kernel
private theorem case011202 : search 21 (⟨34,24,5,4,0,2⟩ : State)=false := by
  decide +kernel
private theorem case01120 : search 22 (⟨17,12,2,8,0,0⟩ : State)=false := by
  apply divide 21 (⟨17,12,2,8,0,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact case011200
  · exact case011201
  · exact case011202
private theorem case011210 : search 21 (⟨33,26,4,16,3,0⟩ : State)=false := by
  decide +kernel
private theorem case011211 : search 21 (⟨32,27,4,0,15,0⟩ : State)=false := by
  decide +kernel
private theorem case011212 : search 21 (⟨32,26,5,0,3,2⟩ : State)=false := by
  decide +kernel
private theorem case01121 : search 22 (⟨16,13,2,0,6,0⟩ : State)=false := by
  apply divide 21 (⟨16,13,2,0,6,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact case011210
  · exact case011211
  · exact case011212
private theorem case011220 : search 21 (⟨33,24,6,16,0,0⟩ : State)=false := by
  decide +kernel
private theorem case011221 : search 21 (⟨32,25,6,0,12,0⟩ : State)=false := by
  decide +kernel
private theorem case01122 : search 22 (⟨16,12,3,0,0,1⟩ : State)=false := by
  apply divide 21 (⟨16,12,3,0,0,1⟩ : State)
  intro v allowed
  fin_cases v
  · exact case011220
  · exact case011221
  · exact False.elim ((by decide : (1:Nat).testBit 0 ≠ false) allowed)
private theorem case0112 : search 23 (⟨8,6,1,0,0,0⟩ : State)=false := by
  apply divide 22 (⟨8,6,1,0,0,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact case01120
  · exact case01121
  · exact case01122
private theorem case011 : search 24 (⟨4,3,0,0,1,0⟩ : State)=false := by
  apply divide 23 (⟨4,3,0,0,1,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact case0110
  · exact False.elim ((by decide : (1:Nat).testBit 0 ≠ false) allowed)
  · exact case0112
private theorem case012001 : search 21 (⟨38,17,8,5,8,0⟩ : State)=false := by
  decide +kernel
private theorem case012002 : search 21 (⟨38,16,9,5,0,4⟩ : State)=false := by
  decide +kernel
private theorem case01200 : search 22 (⟨19,8,4,11,0,0⟩ : State)=false := by
  apply divide 21 (⟨19,8,4,11,0,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact False.elim ((by decide : (11:Nat).testBit 0 ≠ false) allowed)
  · exact case012001
  · exact case012002
private theorem case012010 : search 21 (⟨37,18,8,19,2,0⟩ : State)=false := by
  decide +kernel
private theorem case012011 : search 21 (⟨36,19,8,1,11,0⟩ : State)=false := by
  decide +kernel
private theorem case012012 : search 21 (⟨36,18,9,1,2,4⟩ : State)=false := by
  decide +kernel
private theorem case01201 : search 22 (⟨18,9,4,2,4,0⟩ : State)=false := by
  apply divide 21 (⟨18,9,4,2,4,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact case012010
  · exact case012011
  · exact case012012
private theorem case012020 : search 21 (⟨37,16,10,19,0,1⟩ : State)=false := by
  decide +kernel
private theorem case012021 : search 21 (⟨36,17,10,1,8,1⟩ : State)=false := by
  decide +kernel
private theorem case012022 : search 21 (⟨36,16,11,1,0,5⟩ : State)=false := by
  decide +kernel
private theorem case01202 : search 22 (⟨18,8,5,2,0,2⟩ : State)=false := by
  apply divide 21 (⟨18,8,5,2,0,2⟩ : State)
  intro v allowed
  fin_cases v
  · exact case012020
  · exact case012021
  · exact case012022
private theorem case0120 : search 23 (⟨9,4,2,4,0,0⟩ : State)=false := by
  apply divide 22 (⟨9,4,2,4,0,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact case01200
  · exact case01201
  · exact case01202
private theorem case012100 : search 21 (⟨35,20,8,21,0,0⟩ : State)=false := by
  decide +kernel
private theorem case012102 : search 21 (⟨34,20,9,4,0,4⟩ : State)=false := by
  decide +kernel
private theorem case01210 : search 22 (⟨17,10,4,8,1,0⟩ : State)=false := by
  apply divide 21 (⟨17,10,4,8,1,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact case012100
  · exact False.elim ((by decide : (1:Nat).testBit 0 ≠ false) allowed)
  · exact case012102
private theorem case012110 : search 21 (⟨33,22,8,16,2,0⟩ : State)=false := by
  decide +kernel
private theorem case012112 : search 21 (⟨32,22,9,0,2,4⟩ : State)=false := by
  decide +kernel
private theorem case01211 : search 22 (⟨16,11,4,0,5,0⟩ : State)=false := by
  apply divide 21 (⟨16,11,4,0,5,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact case012110
  · exact False.elim ((by decide : (5:Nat).testBit 0 ≠ false) allowed)
  · exact case012112
private theorem case012120 : search 21 (⟨33,20,10,16,0,1⟩ : State)=false := by
  decide +kernel
private theorem case012122 : search 21 (⟨32,20,11,0,0,5⟩ : State)=false := by
  decide +kernel
private theorem case01212 : search 22 (⟨16,10,5,0,1,2⟩ : State)=false := by
  apply divide 21 (⟨16,10,5,0,1,2⟩ : State)
  intro v allowed
  fin_cases v
  · exact case012120
  · exact False.elim ((by decide : (1:Nat).testBit 0 ≠ false) allowed)
  · exact case012122
private theorem case0121 : search 23 (⟨8,5,2,0,2,0⟩ : State)=false := by
  apply divide 22 (⟨8,5,2,0,2,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact case01210
  · exact case01211
  · exact case01212
private theorem case012200 : search 21 (⟨35,16,12,21,0,0⟩ : State)=false := by
  decide +kernel
private theorem case012201 : search 21 (⟨34,17,12,4,8,0⟩ : State)=false := by
  decide +kernel
private theorem case012202 : search 21 (⟨34,16,13,4,0,6⟩ : State)=false := by
  decide +kernel
private theorem case01220 : search 22 (⟨17,8,6,8,0,0⟩ : State)=false := by
  apply divide 21 (⟨17,8,6,8,0,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact case012200
  · exact case012201
  · exact case012202
private theorem case012210 : search 21 (⟨33,18,12,16,2,0⟩ : State)=false := by
  decide +kernel
private theorem case012211 : search 21 (⟨32,19,12,0,11,0⟩ : State)=false := by
  decide +kernel
private theorem case012212 : search 21 (⟨32,18,13,0,2,6⟩ : State)=false := by
  decide +kernel
private theorem case01221 : search 22 (⟨16,9,6,0,4,0⟩ : State)=false := by
  apply divide 21 (⟨16,9,6,0,4,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact case012210
  · exact case012211
  · exact case012212
private theorem case0122 : search 23 (⟨8,4,3,0,0,1⟩ : State)=false := by
  apply divide 22 (⟨8,4,3,0,0,1⟩ : State)
  intro v allowed
  fin_cases v
  · exact case01220
  · exact case01221
  · exact False.elim ((by decide : (1:Nat).testBit 0 ≠ false) allowed)
private theorem case012 : search 24 (⟨4,2,1,0,0,0⟩ : State)=false := by
  apply divide 23 (⟨4,2,1,0,0,0⟩ : State)
  intro v allowed
  fin_cases v
  · exact case0120
  · exact case0121
  · exact case0122
end ThreeColors
open ThreeColors
theorem Bounds.vdw_3_3 : Bounds.vdw_3_3.Statement := by
  intro c
  by_contra no
  have distinct : ¬ (c 0=c 1 ∧ c 1=c 2) := by
    intro eq
    apply no
    refine ⟨0,1,by decide,by decide,?_⟩
    intro j hj
    rcases (show j=0 ∨ j=1 ∨ j=2 from by omega) with rfl | rfl | rfl
    · rfl
    · exact eq.1.symm
    · exact (eq.1.trans eq.2).symm
  obtain ⟨e,z,h⟩ := normalizeColors (c 0) (c 1) (c 2) distinct
  let t (i : Nat) := e (c i)
  have absent : ¬ HasMonoAP 3 3 27 t := by
    rintro ⟨a,d,pos,bnd,h⟩
    exact no ⟨a,d,pos,bnd,fun i hi => e.injective (h i hi)⟩
  have hp : pastOK zero t 0 := by intro v k; fin_cases v <;> simp [zero,before]
  have hf : banOK zero t 0 := by intro v k; fin_cases v <;> simp [zero,forbid]
  have p1 := next_past t 0 zero hp
  have f1 := next_ban t 0 zero hp hf
  have p2 := next_past t 1 _ p1
  have f2 := next_ban t 1 _ p1 f1
  have p3 := next_past t 2 _ p2
  have f3 := next_ban t 2 _ p2 f2
  have ok := present t absent 24 3 rfl _ p3 f3
  change search 24 (step (step (step zero (e (c 0))) (e (c 1))) (e (c 2)))=true at ok
  rw [z] at ok
  rcases h with ⟨x,y⟩ | ⟨x,y|y|y⟩ <;> rw [x,y] at ok
  · exact Bool.noConfusion (ok.symm.trans case001)
  · exact Bool.noConfusion (ok.symm.trans case010)
  · exact Bool.noConfusion (ok.symm.trans case011)
  · exact Bool.noConfusion (ok.symm.trans case012)
