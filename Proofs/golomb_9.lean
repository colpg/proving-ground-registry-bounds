import Bounds.Statements
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open LeapsInBounds.Golomb
namespace RulerCertificate
private def marks (p : Nat → Nat) : Nat → List Nat
  | 0 => []
  | i+1 => p i :: marks p i
private def used (p : Nat → Nat) : Nat → List Nat
  | 0 => []
  | i+1 => (marks p i).map (p i - ·) ++ used p i
private theorem earlier (p : Nat → Nat) (i z : Nat) (h : z ∈ marks p i) :
    ∃ j < i, z=p j := by
  induction i with
  | zero => simp [marks] at h
  | succ i ih =>
    simp only [marks,List.mem_cons] at h
    rcases h with e | h
    · exact ⟨i,by omega,e⟩
    · obtain ⟨j,hj,eq⟩ := ih h
      exact ⟨j,by omega,eq⟩
private theorem earlierDiff (p : Nat → Nat) (i z : Nat) (h : z ∈ used p i) :
    ∃ a b, a < b ∧ b < i ∧ z=p b-p a := by
  induction i with
  | zero => simp [used] at h
  | succ i ih =>
    simp only [used,List.mem_append,List.mem_map] at h
    rcases h with ⟨v,hv,rfl⟩ | h
    · obtain ⟨a,ha,rfl⟩ := earlier p i v hv
      exact ⟨a,i,ha,by omega,rfl⟩
    · obtain ⟨a,b,ha,hb,eq⟩ := ih h
      exact ⟨a,b,ha,by omega,eq⟩

private def existsRuler (limit : Nat) : Nat → Nat → List Nat → List Nat → Bool
  | 0, _, _, _ => true
  | k+1, last, ms, ds => (List.range (limit-last-k-1)).any fun j =>
    let x := last+1+j
    let dif := ms.map (x-·)
    dif.all (fun v => !(ds.contains v)) && existsRuler limit k x (x::ms) (dif++ds)

private theorem witness (N limit : Nat) (p : Nat → Nat)
    (lt : ∀ j < N, ∀ i < j, p i < p j)
    (lastFits : ∀ i < N, p i+(N-1-i) < limit)
    (unique : ∀ a b c d, a < b → b < N → c < d → d < N →
      p b - p a = p d - p c → b=d)
    (k i : Nat) (length : i+k=N) (hi : 0 < i) :
    existsRuler limit k (p (i-1)) (marks p i) (used p i) = true := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have gt := lt i (by omega) (i-1) (by omega)
    have room := lastFits i (by omega)
    have eq : p (i-1)+1+(p i-p (i-1)-1)=p i := by omega
    simp only [existsRuler,List.any_eq_true,List.mem_range]
    refine ⟨p i-p (i-1)-1,by omega,?_⟩
    rw [eq]
    simp only [Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true']
    constructor
    · intro z hz
      apply Bool.eq_false_iff.mpr
      intro hused
      replace hused := List.contains_iff_mem.mp hused
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
      obtain ⟨a,ha,rfl⟩ := earlier p i v hv
      obtain ⟨b,c,hb,hc,e⟩ := earlierDiff p i _ hused
      have := unique a i b c ha (by omega) hb (by omega) e
      omega
    · exact ih (i+1) (by omega) (by omega)

private theorem lower (N L : Nat) (npos : 0 < N)
    (no : existsRuler L (N-1) 0 [0] [] = false) : LowerBound N L := by
  classical
  intro s hs rule
  by_contra none
  let f := s.orderEmbOfFin hs
  let start := f ⟨0,npos⟩
  let p (i : Nat) := f ⟨i % N,Nat.mod_lt _ npos⟩ - start
  have val (i : Nat) (hi : i < N) : p i = f ⟨i,hi⟩ -start := by
    unfold p
    congr 2
    apply Fin.ext
    exact Nat.mod_eq_of_lt hi
  have minv (j : Fin N) : start ≤ f j := f.monotone (show (⟨0,npos⟩ : Fin N) ≤ j from Nat.zero_le _)
  have increasing (j : Nat) (hj : j < N) (i : Nat) (hi : i < j) : p i < p j := by
    rw [val j hj,val i (by omega)]
    have a := minv ⟨i,by omega⟩
    have b := f.strictMono (show (⟨i,by omega⟩ : Fin N) < ⟨j,hj⟩ from hi)
    omega
  have point (i : Nat) (hi : i < N) : p i < L := by
    rw [val i hi]
    by_contra! h
    exact none ⟨_,s.orderEmbOfFin_mem hs _,_,s.orderEmbOfFin_mem hs _,h⟩
  have grow (i k : Nat) (hk : i+k < N) : p i+k ≤ p (i+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have lo := ih (by omega)
      have h := increasing (i+(k+1)) hk (i+k) (by omega)
      omega
  have fits (i : Nat) (hi : i < N) : p i+(N-1-i) < L := by
    have h := grow i (N-1-i) (by omega)
    have endpt := point (i+(N-1-i)) (by omega)
    omega
  have uniq (a b c d : Nat) (hab : a < b) (hb : b < N) (hcd : c < d) (hd : d < N)
      (e : p b-p a=p d-p c) : b=d := by
    have ha : a < N := by omega
    have hc : c < N := by omega
    rw [val a ha,val b hb,val c hc,val d hd] at e
    have m₁ := minv ⟨a,ha⟩
    have m₂ := minv ⟨c,hc⟩
    have l₁ := f.strictMono (show (⟨a,ha⟩ : Fin N) < ⟨b,hb⟩ from hab)
    have l₂ := f.strictMono (show (⟨c,hc⟩ : Fin N) < ⟨d,hd⟩ from hcd)
    have res := rule _ (s.orderEmbOfFin_mem hs ⟨a,ha⟩) _ (s.orderEmbOfFin_mem hs ⟨b,hb⟩)
      _ (s.orderEmbOfFin_mem hs ⟨c,hc⟩) _ (s.orderEmbOfFin_mem hs ⟨d,hd⟩) l₁ l₂ (by change f _ - f _ = f _ - f _; omega)
    exact congrArg Fin.val (f.injective res.2)
  have z : p 0=0 := by simp [val 0 npos,start]
  have ok := witness N L p increasing fits uniq (N-1) 1 (by omega) (by decide)
  simpa [marks,used,z,no] using ok

private def fast (limit : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | k+1, last, rev, used => (List.range (limit-last-k-1)).any fun j =>
    let delta := j+1
    let fresh := rev <<< delta
    decide (fresh &&& used = 0) && fast limit k (last+1+j) (fresh ||| 1) (used ||| fresh)

private theorem liftSearch (L k last rev used : Nat) (ms ds : List Nat)
    (bounded : ∀ y ∈ ms, y ≤ last)
    (marksOK : ∀ t, rev.testBit t=true → ∃ y ∈ ms, last-y=t)
    (usedOK : ∀ t, used.testBit t=true → t ∈ ds)
    (old : existsRuler L k last ms ds=true) : fast L k last rev used=true := by
  induction k generalizing last rev used ms ds with
  | zero => rfl
  | succ k ih =>
    simp only [existsRuler,List.any_eq_true,List.mem_range,Bool.and_eq_true,List.all_eq_true,
      Bool.not_eq_true'] at old
    obtain ⟨j,hj,freshOK,tail⟩ := old
    let fresh := rev <<< (j+1)
    let x := last+1+j
    have valid (t : Nat) (ht : fresh.testBit t=true) : t ∈ ms.map (x-·) := by
      simp only [fresh,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at ht
      obtain ⟨y,hy,eq⟩ := marksOK _ ht.2
      refine List.mem_map.mpr ⟨y,hy,?_⟩
      have le := bounded y hy
      dsimp [x]
      omega
    have disj : fresh &&& used = 0 := by
      apply Nat.eq_of_testBit_eq
      intro t
      simp only [Nat.testBit_and,Nat.zero_testBit]
      cases hf : fresh.testBit t with
      | false => rfl
      | true =>
        simp only [Bool.true_and]
        apply Bool.eq_false_iff.mpr
        intro hu
        have hnot := freshOK t (valid t hf)
        exact Bool.noConfusion (hnot.symm.trans (List.contains_iff_mem.mpr (usedOK t hu)))
    simp only [fast,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨j,hj,disj,ih x (fresh ||| 1) (used ||| fresh) (x::ms) (ms.map (x-·)++ds) ?_ ?_ ?_ tail⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rfl
      · have le := bounded y hy
        dsimp [x]; omega
    · intro t ht
      simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_one_eq_true_iff_self_eq_zero] at ht
      rcases ht with h | rfl
      · obtain ⟨y,hy,e⟩ := List.mem_map.mp (valid t h)
        exact ⟨y,by simp [hy],e⟩
      · exact ⟨x,by simp,by simp⟩
    · intro t ht
      simp only [Nat.testBit_or,Bool.or_eq_true] at ht
      rcases ht with h | h
      · exact List.mem_append_right _ (usedOK t h)
      · exact List.mem_append_left _ (valid t h)

private theorem boundsFast (N L : Nat) (h : 0 < N) (no : fast L (N-1) 0 1 0=false) : LowerBound N L := by
  apply lower N L h
  apply Bool.eq_false_iff.mpr
  intro orig
  have yes := liftSearch L (N-1) 0 1 0 [0] [] (by simp) (by
    intro j hj
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hj
    simp [hj]) (by simp) orig
  rw [no] at yes
  contradiction


private theorem byNext (L k last rev used : Nat)
    (children : ∀ j : Fin (L-last-k-1), let fresh := rev <<< (j.val+1)
      fresh &&& used = 0 → fast L k (last+1+j.val) (fresh ||| 1) (used ||| fresh) = false) :
    fast L (k+1) last rev used = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [fast,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨j,hj,good,yes⟩ := h
  have no := children ⟨j,hj⟩ good
  exact Bool.noConfusion (yes.symm.trans no)
private theorem rootBound_0_1 : fast 44 6 3 13 14 = false := by
  decide +kernel
private theorem rootBound_0_2 : fast 44 6 4 25 26 = false := by
  decide +kernel
private theorem rootBound_0_3 : fast 44 6 5 49 50 = false := by
  decide +kernel
private theorem rootBound_0_4 : fast 44 6 6 97 98 = false := by
  decide +kernel
private theorem rootBound_0_5 : fast 44 6 7 193 194 = false := by
  decide +kernel
private theorem rootBound_0_6 : fast 44 6 8 385 386 = false := by
  decide +kernel
private theorem rootBound_0_7 : fast 44 6 9 769 770 = false := by
  decide +kernel
private theorem rootBound_0_8 : fast 44 6 10 1537 1538 = false := by
  decide +kernel
private theorem rootBound_0_9 : fast 44 6 11 3073 3074 = false := by
  decide +kernel
private theorem rootBound_0_10 : fast 44 6 12 6145 6146 = false := by
  decide +kernel
private theorem rootBound_0_11 : fast 44 6 13 12289 12290 = false := by
  decide +kernel
private theorem rootBound_0_12 : fast 44 6 14 24577 24578 = false := by
  decide +kernel
private theorem rootBound_0_13 : fast 44 6 15 49153 49154 = false := by
  decide +kernel
private theorem rootBound_0_14 : fast 44 6 16 98305 98306 = false := by
  decide +kernel
private theorem rootBound_0_15 : fast 44 6 17 196609 196610 = false := by
  decide +kernel
private theorem rootBound_0_16 : fast 44 6 18 393217 393218 = false := by
  decide +kernel
private theorem rootBound_0_17 : fast 44 6 19 786433 786434 = false := by
  decide +kernel
private theorem rootBound_0_18 : fast 44 6 20 1572865 1572866 = false := by
  decide +kernel
private theorem rootBound_0_19 : fast 44 6 21 3145729 3145730 = false := by
  decide +kernel
private theorem rootBound_0_20 : fast 44 6 22 6291457 6291458 = false := by
  decide +kernel
private theorem rootBound_0_21 : fast 44 6 23 12582913 12582914 = false := by
  decide +kernel
private theorem rootBound_0_22 : fast 44 6 24 25165825 25165826 = false := by
  decide +kernel
private theorem rootBound_0_23 : fast 44 6 25 50331649 50331650 = false := by
  decide +kernel
private theorem rootBound_0_24 : fast 44 6 26 100663297 100663298 = false := by
  decide +kernel
private theorem rootBound_0_25 : fast 44 6 27 201326593 201326594 = false := by
  decide +kernel
private theorem rootBound_0_26 : fast 44 6 28 402653185 402653186 = false := by
  decide +kernel
private theorem rootBound_0_27 : fast 44 6 29 805306369 805306370 = false := by
  decide +kernel
private theorem rootBound_0_28 : fast 44 6 30 1610612737 1610612738 = false := by
  decide +kernel
private theorem rootBound_0_29 : fast 44 6 31 3221225473 3221225474 = false := by
  decide +kernel
private theorem rootBound_0_30 : fast 44 6 32 6442450945 6442450946 = false := by
  decide +kernel
private theorem rootBound_0_31 : fast 44 6 33 12884901889 12884901890 = false := by
  decide +kernel
private theorem rootBound_0_32 : fast 44 6 34 25769803777 25769803778 = false := by
  decide +kernel
private theorem rootBound_0_33 : fast 44 6 35 51539607553 51539607554 = false := by
  decide +kernel
private theorem rootBound_0_34 : fast 44 6 36 103079215105 103079215106 = false := by
  decide +kernel
private theorem rootBound_0_35 : fast 44 6 37 206158430209 206158430210 = false := by
  decide +kernel
private theorem rootBound_0 : fast 44 7 1 3 2 = false := by
  apply byNext 44 6 1 3 2
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact False.elim ((by decide : (6 &&& 2 : Nat) ≠ 0) h)
  · exact rootBound_0_1
  · exact rootBound_0_2
  · exact rootBound_0_3
  · exact rootBound_0_4
  · exact rootBound_0_5
  · exact rootBound_0_6
  · exact rootBound_0_7
  · exact rootBound_0_8
  · exact rootBound_0_9
  · exact rootBound_0_10
  · exact rootBound_0_11
  · exact rootBound_0_12
  · exact rootBound_0_13
  · exact rootBound_0_14
  · exact rootBound_0_15
  · exact rootBound_0_16
  · exact rootBound_0_17
  · exact rootBound_0_18
  · exact rootBound_0_19
  · exact rootBound_0_20
  · exact rootBound_0_21
  · exact rootBound_0_22
  · exact rootBound_0_23
  · exact rootBound_0_24
  · exact rootBound_0_25
  · exact rootBound_0_26
  · exact rootBound_0_27
  · exact rootBound_0_28
  · exact rootBound_0_29
  · exact rootBound_0_30
  · exact rootBound_0_31
  · exact rootBound_0_32
  · exact rootBound_0_33
  · exact rootBound_0_34
  · exact rootBound_0_35
private theorem rootBound_1_0 : fast 44 6 3 11 14 = false := by
  decide +kernel
private theorem rootBound_1_2 : fast 44 6 5 41 44 = false := by
  decide +kernel
private theorem rootBound_1_3 : fast 44 6 6 81 84 = false := by
  decide +kernel
private theorem rootBound_1_4 : fast 44 6 7 161 164 = false := by
  decide +kernel
private theorem rootBound_1_5 : fast 44 6 8 321 324 = false := by
  decide +kernel
private theorem rootBound_1_6 : fast 44 6 9 641 644 = false := by
  decide +kernel
private theorem rootBound_1_7 : fast 44 6 10 1281 1284 = false := by
  decide +kernel
private theorem rootBound_1_8 : fast 44 6 11 2561 2564 = false := by
  decide +kernel
private theorem rootBound_1_9 : fast 44 6 12 5121 5124 = false := by
  decide +kernel
private theorem rootBound_1_10 : fast 44 6 13 10241 10244 = false := by
  decide +kernel
private theorem rootBound_1_11 : fast 44 6 14 20481 20484 = false := by
  decide +kernel
private theorem rootBound_1_12 : fast 44 6 15 40961 40964 = false := by
  decide +kernel
private theorem rootBound_1_13 : fast 44 6 16 81921 81924 = false := by
  decide +kernel
private theorem rootBound_1_14 : fast 44 6 17 163841 163844 = false := by
  decide +kernel
private theorem rootBound_1_15 : fast 44 6 18 327681 327684 = false := by
  decide +kernel
private theorem rootBound_1_16 : fast 44 6 19 655361 655364 = false := by
  decide +kernel
private theorem rootBound_1_17 : fast 44 6 20 1310721 1310724 = false := by
  decide +kernel
private theorem rootBound_1_18 : fast 44 6 21 2621441 2621444 = false := by
  decide +kernel
private theorem rootBound_1_19 : fast 44 6 22 5242881 5242884 = false := by
  decide +kernel
private theorem rootBound_1_20 : fast 44 6 23 10485761 10485764 = false := by
  decide +kernel
private theorem rootBound_1_21 : fast 44 6 24 20971521 20971524 = false := by
  decide +kernel
private theorem rootBound_1_22 : fast 44 6 25 41943041 41943044 = false := by
  decide +kernel
private theorem rootBound_1_23 : fast 44 6 26 83886081 83886084 = false := by
  decide +kernel
private theorem rootBound_1_24 : fast 44 6 27 167772161 167772164 = false := by
  decide +kernel
private theorem rootBound_1_25 : fast 44 6 28 335544321 335544324 = false := by
  decide +kernel
private theorem rootBound_1_26 : fast 44 6 29 671088641 671088644 = false := by
  decide +kernel
private theorem rootBound_1_27 : fast 44 6 30 1342177281 1342177284 = false := by
  decide +kernel
private theorem rootBound_1_28 : fast 44 6 31 2684354561 2684354564 = false := by
  decide +kernel
private theorem rootBound_1_29 : fast 44 6 32 5368709121 5368709124 = false := by
  decide +kernel
private theorem rootBound_1_30 : fast 44 6 33 10737418241 10737418244 = false := by
  decide +kernel
private theorem rootBound_1_31 : fast 44 6 34 21474836481 21474836484 = false := by
  decide +kernel
private theorem rootBound_1_32 : fast 44 6 35 42949672961 42949672964 = false := by
  decide +kernel
private theorem rootBound_1_33 : fast 44 6 36 85899345921 85899345924 = false := by
  decide +kernel
private theorem rootBound_1_34 : fast 44 6 37 171798691841 171798691844 = false := by
  decide +kernel
private theorem rootBound_1 : fast 44 7 2 5 4 = false := by
  apply byNext 44 6 2 5 4
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_1_0
  · exact False.elim ((by decide : (20 &&& 4 : Nat) ≠ 0) h)
  · exact rootBound_1_2
  · exact rootBound_1_3
  · exact rootBound_1_4
  · exact rootBound_1_5
  · exact rootBound_1_6
  · exact rootBound_1_7
  · exact rootBound_1_8
  · exact rootBound_1_9
  · exact rootBound_1_10
  · exact rootBound_1_11
  · exact rootBound_1_12
  · exact rootBound_1_13
  · exact rootBound_1_14
  · exact rootBound_1_15
  · exact rootBound_1_16
  · exact rootBound_1_17
  · exact rootBound_1_18
  · exact rootBound_1_19
  · exact rootBound_1_20
  · exact rootBound_1_21
  · exact rootBound_1_22
  · exact rootBound_1_23
  · exact rootBound_1_24
  · exact rootBound_1_25
  · exact rootBound_1_26
  · exact rootBound_1_27
  · exact rootBound_1_28
  · exact rootBound_1_29
  · exact rootBound_1_30
  · exact rootBound_1_31
  · exact rootBound_1_32
  · exact rootBound_1_33
  · exact rootBound_1_34
private theorem rootBound_2_0 : fast 44 6 4 19 26 = false := by
  decide +kernel
private theorem rootBound_2_1 : fast 44 6 5 37 44 = false := by
  decide +kernel
private theorem rootBound_2_3 : fast 44 6 7 145 152 = false := by
  decide +kernel
private theorem rootBound_2_4 : fast 44 6 8 289 296 = false := by
  decide +kernel
private theorem rootBound_2_5 : fast 44 6 9 577 584 = false := by
  decide +kernel
private theorem rootBound_2_6 : fast 44 6 10 1153 1160 = false := by
  decide +kernel
private theorem rootBound_2_7 : fast 44 6 11 2305 2312 = false := by
  decide +kernel
private theorem rootBound_2_8 : fast 44 6 12 4609 4616 = false := by
  decide +kernel
private theorem rootBound_2_9 : fast 44 6 13 9217 9224 = false := by
  decide +kernel
private theorem rootBound_2_10 : fast 44 6 14 18433 18440 = false := by
  decide +kernel
private theorem rootBound_2_11 : fast 44 6 15 36865 36872 = false := by
  decide +kernel
private theorem rootBound_2_12 : fast 44 6 16 73729 73736 = false := by
  decide +kernel
private theorem rootBound_2_13 : fast 44 6 17 147457 147464 = false := by
  decide +kernel
private theorem rootBound_2_14 : fast 44 6 18 294913 294920 = false := by
  decide +kernel
private theorem rootBound_2_15 : fast 44 6 19 589825 589832 = false := by
  decide +kernel
private theorem rootBound_2_16 : fast 44 6 20 1179649 1179656 = false := by
  decide +kernel
private theorem rootBound_2_17 : fast 44 6 21 2359297 2359304 = false := by
  decide +kernel
private theorem rootBound_2_18 : fast 44 6 22 4718593 4718600 = false := by
  decide +kernel
private theorem rootBound_2_19 : fast 44 6 23 9437185 9437192 = false := by
  decide +kernel
private theorem rootBound_2_20 : fast 44 6 24 18874369 18874376 = false := by
  decide +kernel
private theorem rootBound_2_21 : fast 44 6 25 37748737 37748744 = false := by
  decide +kernel
private theorem rootBound_2_22 : fast 44 6 26 75497473 75497480 = false := by
  decide +kernel
private theorem rootBound_2_23 : fast 44 6 27 150994945 150994952 = false := by
  decide +kernel
private theorem rootBound_2_24 : fast 44 6 28 301989889 301989896 = false := by
  decide +kernel
private theorem rootBound_2_25 : fast 44 6 29 603979777 603979784 = false := by
  decide +kernel
private theorem rootBound_2_26 : fast 44 6 30 1207959553 1207959560 = false := by
  decide +kernel
private theorem rootBound_2_27 : fast 44 6 31 2415919105 2415919112 = false := by
  decide +kernel
private theorem rootBound_2_28 : fast 44 6 32 4831838209 4831838216 = false := by
  decide +kernel
private theorem rootBound_2_29 : fast 44 6 33 9663676417 9663676424 = false := by
  decide +kernel
private theorem rootBound_2_30 : fast 44 6 34 19327352833 19327352840 = false := by
  decide +kernel
private theorem rootBound_2_31 : fast 44 6 35 38654705665 38654705672 = false := by
  decide +kernel
private theorem rootBound_2_32 : fast 44 6 36 77309411329 77309411336 = false := by
  decide +kernel
private theorem rootBound_2_33 : fast 44 6 37 154618822657 154618822664 = false := by
  decide +kernel
private theorem rootBound_2 : fast 44 7 3 9 8 = false := by
  apply byNext 44 6 3 9 8
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_2_0
  · exact rootBound_2_1
  · exact False.elim ((by decide : (72 &&& 8 : Nat) ≠ 0) h)
  · exact rootBound_2_3
  · exact rootBound_2_4
  · exact rootBound_2_5
  · exact rootBound_2_6
  · exact rootBound_2_7
  · exact rootBound_2_8
  · exact rootBound_2_9
  · exact rootBound_2_10
  · exact rootBound_2_11
  · exact rootBound_2_12
  · exact rootBound_2_13
  · exact rootBound_2_14
  · exact rootBound_2_15
  · exact rootBound_2_16
  · exact rootBound_2_17
  · exact rootBound_2_18
  · exact rootBound_2_19
  · exact rootBound_2_20
  · exact rootBound_2_21
  · exact rootBound_2_22
  · exact rootBound_2_23
  · exact rootBound_2_24
  · exact rootBound_2_25
  · exact rootBound_2_26
  · exact rootBound_2_27
  · exact rootBound_2_28
  · exact rootBound_2_29
  · exact rootBound_2_30
  · exact rootBound_2_31
  · exact rootBound_2_32
  · exact rootBound_2_33
private theorem rootBound_3_0 : fast 44 6 5 35 50 = false := by
  decide +kernel
private theorem rootBound_3_1 : fast 44 6 6 69 84 = false := by
  decide +kernel
private theorem rootBound_3_2 : fast 44 6 7 137 152 = false := by
  decide +kernel
private theorem rootBound_3_4 : fast 44 6 9 545 560 = false := by
  decide +kernel
private theorem rootBound_3_5 : fast 44 6 10 1089 1104 = false := by
  decide +kernel
private theorem rootBound_3_6 : fast 44 6 11 2177 2192 = false := by
  decide +kernel
private theorem rootBound_3_7 : fast 44 6 12 4353 4368 = false := by
  decide +kernel
private theorem rootBound_3_8 : fast 44 6 13 8705 8720 = false := by
  decide +kernel
private theorem rootBound_3_9 : fast 44 6 14 17409 17424 = false := by
  decide +kernel
private theorem rootBound_3_10 : fast 44 6 15 34817 34832 = false := by
  decide +kernel
private theorem rootBound_3_11 : fast 44 6 16 69633 69648 = false := by
  decide +kernel
private theorem rootBound_3_12 : fast 44 6 17 139265 139280 = false := by
  decide +kernel
private theorem rootBound_3_13 : fast 44 6 18 278529 278544 = false := by
  decide +kernel
private theorem rootBound_3_14 : fast 44 6 19 557057 557072 = false := by
  decide +kernel
private theorem rootBound_3_15 : fast 44 6 20 1114113 1114128 = false := by
  decide +kernel
private theorem rootBound_3_16 : fast 44 6 21 2228225 2228240 = false := by
  decide +kernel
private theorem rootBound_3_17 : fast 44 6 22 4456449 4456464 = false := by
  decide +kernel
private theorem rootBound_3_18 : fast 44 6 23 8912897 8912912 = false := by
  decide +kernel
private theorem rootBound_3_19 : fast 44 6 24 17825793 17825808 = false := by
  decide +kernel
private theorem rootBound_3_20 : fast 44 6 25 35651585 35651600 = false := by
  decide +kernel
private theorem rootBound_3_21 : fast 44 6 26 71303169 71303184 = false := by
  decide +kernel
private theorem rootBound_3_22 : fast 44 6 27 142606337 142606352 = false := by
  decide +kernel
private theorem rootBound_3_23 : fast 44 6 28 285212673 285212688 = false := by
  decide +kernel
private theorem rootBound_3_24 : fast 44 6 29 570425345 570425360 = false := by
  decide +kernel
private theorem rootBound_3_25 : fast 44 6 30 1140850689 1140850704 = false := by
  decide +kernel
private theorem rootBound_3_26 : fast 44 6 31 2281701377 2281701392 = false := by
  decide +kernel
private theorem rootBound_3_27 : fast 44 6 32 4563402753 4563402768 = false := by
  decide +kernel
private theorem rootBound_3_28 : fast 44 6 33 9126805505 9126805520 = false := by
  decide +kernel
private theorem rootBound_3_29 : fast 44 6 34 18253611009 18253611024 = false := by
  decide +kernel
private theorem rootBound_3_30 : fast 44 6 35 36507222017 36507222032 = false := by
  decide +kernel
private theorem rootBound_3_31 : fast 44 6 36 73014444033 73014444048 = false := by
  decide +kernel
private theorem rootBound_3_32 : fast 44 6 37 146028888065 146028888080 = false := by
  decide +kernel
private theorem rootBound_3 : fast 44 7 4 17 16 = false := by
  apply byNext 44 6 4 17 16
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_3_0
  · exact rootBound_3_1
  · exact rootBound_3_2
  · exact False.elim ((by decide : (272 &&& 16 : Nat) ≠ 0) h)
  · exact rootBound_3_4
  · exact rootBound_3_5
  · exact rootBound_3_6
  · exact rootBound_3_7
  · exact rootBound_3_8
  · exact rootBound_3_9
  · exact rootBound_3_10
  · exact rootBound_3_11
  · exact rootBound_3_12
  · exact rootBound_3_13
  · exact rootBound_3_14
  · exact rootBound_3_15
  · exact rootBound_3_16
  · exact rootBound_3_17
  · exact rootBound_3_18
  · exact rootBound_3_19
  · exact rootBound_3_20
  · exact rootBound_3_21
  · exact rootBound_3_22
  · exact rootBound_3_23
  · exact rootBound_3_24
  · exact rootBound_3_25
  · exact rootBound_3_26
  · exact rootBound_3_27
  · exact rootBound_3_28
  · exact rootBound_3_29
  · exact rootBound_3_30
  · exact rootBound_3_31
  · exact rootBound_3_32
private theorem rootBound_4_0 : fast 44 6 6 67 98 = false := by
  decide +kernel
private theorem rootBound_4_1 : fast 44 6 7 133 164 = false := by
  decide +kernel
private theorem rootBound_4_2 : fast 44 6 8 265 296 = false := by
  decide +kernel
private theorem rootBound_4_3 : fast 44 6 9 529 560 = false := by
  decide +kernel
private theorem rootBound_4_5 : fast 44 6 11 2113 2144 = false := by
  decide +kernel
private theorem rootBound_4_6 : fast 44 6 12 4225 4256 = false := by
  decide +kernel
private theorem rootBound_4_7 : fast 44 6 13 8449 8480 = false := by
  decide +kernel
private theorem rootBound_4_8 : fast 44 6 14 16897 16928 = false := by
  decide +kernel
private theorem rootBound_4_9 : fast 44 6 15 33793 33824 = false := by
  decide +kernel
private theorem rootBound_4_10 : fast 44 6 16 67585 67616 = false := by
  decide +kernel
private theorem rootBound_4_11 : fast 44 6 17 135169 135200 = false := by
  decide +kernel
private theorem rootBound_4_12 : fast 44 6 18 270337 270368 = false := by
  decide +kernel
private theorem rootBound_4_13 : fast 44 6 19 540673 540704 = false := by
  decide +kernel
private theorem rootBound_4_14 : fast 44 6 20 1081345 1081376 = false := by
  decide +kernel
private theorem rootBound_4_15 : fast 44 6 21 2162689 2162720 = false := by
  decide +kernel
private theorem rootBound_4_16 : fast 44 6 22 4325377 4325408 = false := by
  decide +kernel
private theorem rootBound_4_17 : fast 44 6 23 8650753 8650784 = false := by
  decide +kernel
private theorem rootBound_4_18 : fast 44 6 24 17301505 17301536 = false := by
  decide +kernel
private theorem rootBound_4_19 : fast 44 6 25 34603009 34603040 = false := by
  decide +kernel
private theorem rootBound_4_20 : fast 44 6 26 69206017 69206048 = false := by
  decide +kernel
private theorem rootBound_4_21 : fast 44 6 27 138412033 138412064 = false := by
  decide +kernel
private theorem rootBound_4_22 : fast 44 6 28 276824065 276824096 = false := by
  decide +kernel
private theorem rootBound_4_23 : fast 44 6 29 553648129 553648160 = false := by
  decide +kernel
private theorem rootBound_4_24 : fast 44 6 30 1107296257 1107296288 = false := by
  decide +kernel
private theorem rootBound_4_25 : fast 44 6 31 2214592513 2214592544 = false := by
  decide +kernel
private theorem rootBound_4_26 : fast 44 6 32 4429185025 4429185056 = false := by
  decide +kernel
private theorem rootBound_4_27 : fast 44 6 33 8858370049 8858370080 = false := by
  decide +kernel
private theorem rootBound_4_28 : fast 44 6 34 17716740097 17716740128 = false := by
  decide +kernel
private theorem rootBound_4_29 : fast 44 6 35 35433480193 35433480224 = false := by
  decide +kernel
private theorem rootBound_4_30 : fast 44 6 36 70866960385 70866960416 = false := by
  decide +kernel
private theorem rootBound_4_31 : fast 44 6 37 141733920769 141733920800 = false := by
  decide +kernel
private theorem rootBound_4 : fast 44 7 5 33 32 = false := by
  apply byNext 44 6 5 33 32
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_4_0
  · exact rootBound_4_1
  · exact rootBound_4_2
  · exact rootBound_4_3
  · exact False.elim ((by decide : (1056 &&& 32 : Nat) ≠ 0) h)
  · exact rootBound_4_5
  · exact rootBound_4_6
  · exact rootBound_4_7
  · exact rootBound_4_8
  · exact rootBound_4_9
  · exact rootBound_4_10
  · exact rootBound_4_11
  · exact rootBound_4_12
  · exact rootBound_4_13
  · exact rootBound_4_14
  · exact rootBound_4_15
  · exact rootBound_4_16
  · exact rootBound_4_17
  · exact rootBound_4_18
  · exact rootBound_4_19
  · exact rootBound_4_20
  · exact rootBound_4_21
  · exact rootBound_4_22
  · exact rootBound_4_23
  · exact rootBound_4_24
  · exact rootBound_4_25
  · exact rootBound_4_26
  · exact rootBound_4_27
  · exact rootBound_4_28
  · exact rootBound_4_29
  · exact rootBound_4_30
  · exact rootBound_4_31
private theorem rootBound_5_0 : fast 44 6 7 131 194 = false := by
  decide +kernel
private theorem rootBound_5_1 : fast 44 6 8 261 324 = false := by
  decide +kernel
private theorem rootBound_5_2 : fast 44 6 9 521 584 = false := by
  decide +kernel
private theorem rootBound_5_3 : fast 44 6 10 1041 1104 = false := by
  decide +kernel
private theorem rootBound_5_4 : fast 44 6 11 2081 2144 = false := by
  decide +kernel
private theorem rootBound_5_6 : fast 44 6 13 8321 8384 = false := by
  decide +kernel
private theorem rootBound_5_7 : fast 44 6 14 16641 16704 = false := by
  decide +kernel
private theorem rootBound_5_8 : fast 44 6 15 33281 33344 = false := by
  decide +kernel
private theorem rootBound_5_9 : fast 44 6 16 66561 66624 = false := by
  decide +kernel
private theorem rootBound_5_10 : fast 44 6 17 133121 133184 = false := by
  decide +kernel
private theorem rootBound_5_11 : fast 44 6 18 266241 266304 = false := by
  decide +kernel
private theorem rootBound_5_12 : fast 44 6 19 532481 532544 = false := by
  decide +kernel
private theorem rootBound_5_13 : fast 44 6 20 1064961 1065024 = false := by
  decide +kernel
private theorem rootBound_5_14 : fast 44 6 21 2129921 2129984 = false := by
  decide +kernel
private theorem rootBound_5_15 : fast 44 6 22 4259841 4259904 = false := by
  decide +kernel
private theorem rootBound_5_16 : fast 44 6 23 8519681 8519744 = false := by
  decide +kernel
private theorem rootBound_5_17 : fast 44 6 24 17039361 17039424 = false := by
  decide +kernel
private theorem rootBound_5_18 : fast 44 6 25 34078721 34078784 = false := by
  decide +kernel
private theorem rootBound_5_19 : fast 44 6 26 68157441 68157504 = false := by
  decide +kernel
private theorem rootBound_5_20 : fast 44 6 27 136314881 136314944 = false := by
  decide +kernel
private theorem rootBound_5_21 : fast 44 6 28 272629761 272629824 = false := by
  decide +kernel
private theorem rootBound_5_22 : fast 44 6 29 545259521 545259584 = false := by
  decide +kernel
private theorem rootBound_5_23 : fast 44 6 30 1090519041 1090519104 = false := by
  decide +kernel
private theorem rootBound_5_24 : fast 44 6 31 2181038081 2181038144 = false := by
  decide +kernel
private theorem rootBound_5_25 : fast 44 6 32 4362076161 4362076224 = false := by
  decide +kernel
private theorem rootBound_5_26 : fast 44 6 33 8724152321 8724152384 = false := by
  decide +kernel
private theorem rootBound_5_27 : fast 44 6 34 17448304641 17448304704 = false := by
  decide +kernel
private theorem rootBound_5_28 : fast 44 6 35 34896609281 34896609344 = false := by
  decide +kernel
private theorem rootBound_5_29 : fast 44 6 36 69793218561 69793218624 = false := by
  decide +kernel
private theorem rootBound_5_30 : fast 44 6 37 139586437121 139586437184 = false := by
  decide +kernel
private theorem rootBound_5 : fast 44 7 6 65 64 = false := by
  apply byNext 44 6 6 65 64
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_5_0
  · exact rootBound_5_1
  · exact rootBound_5_2
  · exact rootBound_5_3
  · exact rootBound_5_4
  · exact False.elim ((by decide : (4160 &&& 64 : Nat) ≠ 0) h)
  · exact rootBound_5_6
  · exact rootBound_5_7
  · exact rootBound_5_8
  · exact rootBound_5_9
  · exact rootBound_5_10
  · exact rootBound_5_11
  · exact rootBound_5_12
  · exact rootBound_5_13
  · exact rootBound_5_14
  · exact rootBound_5_15
  · exact rootBound_5_16
  · exact rootBound_5_17
  · exact rootBound_5_18
  · exact rootBound_5_19
  · exact rootBound_5_20
  · exact rootBound_5_21
  · exact rootBound_5_22
  · exact rootBound_5_23
  · exact rootBound_5_24
  · exact rootBound_5_25
  · exact rootBound_5_26
  · exact rootBound_5_27
  · exact rootBound_5_28
  · exact rootBound_5_29
  · exact rootBound_5_30
private theorem rootBound_6_0 : fast 44 6 8 259 386 = false := by
  decide +kernel
private theorem rootBound_6_1 : fast 44 6 9 517 644 = false := by
  decide +kernel
private theorem rootBound_6_2 : fast 44 6 10 1033 1160 = false := by
  decide +kernel
private theorem rootBound_6_3 : fast 44 6 11 2065 2192 = false := by
  decide +kernel
private theorem rootBound_6_4 : fast 44 6 12 4129 4256 = false := by
  decide +kernel
private theorem rootBound_6_5 : fast 44 6 13 8257 8384 = false := by
  decide +kernel
private theorem rootBound_6_7 : fast 44 6 15 33025 33152 = false := by
  decide +kernel
private theorem rootBound_6_8 : fast 44 6 16 66049 66176 = false := by
  decide +kernel
private theorem rootBound_6_9 : fast 44 6 17 132097 132224 = false := by
  decide +kernel
private theorem rootBound_6_10 : fast 44 6 18 264193 264320 = false := by
  decide +kernel
private theorem rootBound_6_11 : fast 44 6 19 528385 528512 = false := by
  decide +kernel
private theorem rootBound_6_12 : fast 44 6 20 1056769 1056896 = false := by
  decide +kernel
private theorem rootBound_6_13 : fast 44 6 21 2113537 2113664 = false := by
  decide +kernel
private theorem rootBound_6_14 : fast 44 6 22 4227073 4227200 = false := by
  decide +kernel
private theorem rootBound_6_15 : fast 44 6 23 8454145 8454272 = false := by
  decide +kernel
private theorem rootBound_6_16 : fast 44 6 24 16908289 16908416 = false := by
  decide +kernel
private theorem rootBound_6_17 : fast 44 6 25 33816577 33816704 = false := by
  decide +kernel
private theorem rootBound_6_18 : fast 44 6 26 67633153 67633280 = false := by
  decide +kernel
private theorem rootBound_6_19 : fast 44 6 27 135266305 135266432 = false := by
  decide +kernel
private theorem rootBound_6_20 : fast 44 6 28 270532609 270532736 = false := by
  decide +kernel
private theorem rootBound_6_21 : fast 44 6 29 541065217 541065344 = false := by
  decide +kernel
private theorem rootBound_6_22 : fast 44 6 30 1082130433 1082130560 = false := by
  decide +kernel
private theorem rootBound_6_23 : fast 44 6 31 2164260865 2164260992 = false := by
  decide +kernel
private theorem rootBound_6_24 : fast 44 6 32 4328521729 4328521856 = false := by
  decide +kernel
private theorem rootBound_6_25 : fast 44 6 33 8657043457 8657043584 = false := by
  decide +kernel
private theorem rootBound_6_26 : fast 44 6 34 17314086913 17314087040 = false := by
  decide +kernel
private theorem rootBound_6_27 : fast 44 6 35 34628173825 34628173952 = false := by
  decide +kernel
private theorem rootBound_6_28 : fast 44 6 36 69256347649 69256347776 = false := by
  decide +kernel
private theorem rootBound_6_29 : fast 44 6 37 138512695297 138512695424 = false := by
  decide +kernel
private theorem rootBound_6 : fast 44 7 7 129 128 = false := by
  apply byNext 44 6 7 129 128
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_6_0
  · exact rootBound_6_1
  · exact rootBound_6_2
  · exact rootBound_6_3
  · exact rootBound_6_4
  · exact rootBound_6_5
  · exact False.elim ((by decide : (16512 &&& 128 : Nat) ≠ 0) h)
  · exact rootBound_6_7
  · exact rootBound_6_8
  · exact rootBound_6_9
  · exact rootBound_6_10
  · exact rootBound_6_11
  · exact rootBound_6_12
  · exact rootBound_6_13
  · exact rootBound_6_14
  · exact rootBound_6_15
  · exact rootBound_6_16
  · exact rootBound_6_17
  · exact rootBound_6_18
  · exact rootBound_6_19
  · exact rootBound_6_20
  · exact rootBound_6_21
  · exact rootBound_6_22
  · exact rootBound_6_23
  · exact rootBound_6_24
  · exact rootBound_6_25
  · exact rootBound_6_26
  · exact rootBound_6_27
  · exact rootBound_6_28
  · exact rootBound_6_29
private theorem rootBound_7_0 : fast 44 6 9 515 770 = false := by
  decide +kernel
private theorem rootBound_7_1 : fast 44 6 10 1029 1284 = false := by
  decide +kernel
private theorem rootBound_7_2 : fast 44 6 11 2057 2312 = false := by
  decide +kernel
private theorem rootBound_7_3 : fast 44 6 12 4113 4368 = false := by
  decide +kernel
private theorem rootBound_7_4 : fast 44 6 13 8225 8480 = false := by
  decide +kernel
private theorem rootBound_7_5 : fast 44 6 14 16449 16704 = false := by
  decide +kernel
private theorem rootBound_7_6 : fast 44 6 15 32897 33152 = false := by
  decide +kernel
private theorem rootBound_7_8 : fast 44 6 17 131585 131840 = false := by
  decide +kernel
private theorem rootBound_7_9 : fast 44 6 18 263169 263424 = false := by
  decide +kernel
private theorem rootBound_7_10 : fast 44 6 19 526337 526592 = false := by
  decide +kernel
private theorem rootBound_7_11 : fast 44 6 20 1052673 1052928 = false := by
  decide +kernel
private theorem rootBound_7_12 : fast 44 6 21 2105345 2105600 = false := by
  decide +kernel
private theorem rootBound_7_13 : fast 44 6 22 4210689 4210944 = false := by
  decide +kernel
private theorem rootBound_7_14 : fast 44 6 23 8421377 8421632 = false := by
  decide +kernel
private theorem rootBound_7_15 : fast 44 6 24 16842753 16843008 = false := by
  decide +kernel
private theorem rootBound_7_16 : fast 44 6 25 33685505 33685760 = false := by
  decide +kernel
private theorem rootBound_7_17 : fast 44 6 26 67371009 67371264 = false := by
  decide +kernel
private theorem rootBound_7_18 : fast 44 6 27 134742017 134742272 = false := by
  decide +kernel
private theorem rootBound_7_19 : fast 44 6 28 269484033 269484288 = false := by
  decide +kernel
private theorem rootBound_7_20 : fast 44 6 29 538968065 538968320 = false := by
  decide +kernel
private theorem rootBound_7_21 : fast 44 6 30 1077936129 1077936384 = false := by
  decide +kernel
private theorem rootBound_7_22 : fast 44 6 31 2155872257 2155872512 = false := by
  decide +kernel
private theorem rootBound_7_23 : fast 44 6 32 4311744513 4311744768 = false := by
  decide +kernel
private theorem rootBound_7_24 : fast 44 6 33 8623489025 8623489280 = false := by
  decide +kernel
private theorem rootBound_7_25 : fast 44 6 34 17246978049 17246978304 = false := by
  decide +kernel
private theorem rootBound_7_26 : fast 44 6 35 34493956097 34493956352 = false := by
  decide +kernel
private theorem rootBound_7_27 : fast 44 6 36 68987912193 68987912448 = false := by
  decide +kernel
private theorem rootBound_7_28 : fast 44 6 37 137975824385 137975824640 = false := by
  decide +kernel
private theorem rootBound_7 : fast 44 7 8 257 256 = false := by
  apply byNext 44 6 8 257 256
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_7_0
  · exact rootBound_7_1
  · exact rootBound_7_2
  · exact rootBound_7_3
  · exact rootBound_7_4
  · exact rootBound_7_5
  · exact rootBound_7_6
  · exact False.elim ((by decide : (65792 &&& 256 : Nat) ≠ 0) h)
  · exact rootBound_7_8
  · exact rootBound_7_9
  · exact rootBound_7_10
  · exact rootBound_7_11
  · exact rootBound_7_12
  · exact rootBound_7_13
  · exact rootBound_7_14
  · exact rootBound_7_15
  · exact rootBound_7_16
  · exact rootBound_7_17
  · exact rootBound_7_18
  · exact rootBound_7_19
  · exact rootBound_7_20
  · exact rootBound_7_21
  · exact rootBound_7_22
  · exact rootBound_7_23
  · exact rootBound_7_24
  · exact rootBound_7_25
  · exact rootBound_7_26
  · exact rootBound_7_27
  · exact rootBound_7_28
private theorem rootBound_8_0 : fast 44 6 10 1027 1538 = false := by
  decide +kernel
private theorem rootBound_8_1 : fast 44 6 11 2053 2564 = false := by
  decide +kernel
private theorem rootBound_8_2 : fast 44 6 12 4105 4616 = false := by
  decide +kernel
private theorem rootBound_8_3 : fast 44 6 13 8209 8720 = false := by
  decide +kernel
private theorem rootBound_8_4 : fast 44 6 14 16417 16928 = false := by
  decide +kernel
private theorem rootBound_8_5 : fast 44 6 15 32833 33344 = false := by
  decide +kernel
private theorem rootBound_8_6 : fast 44 6 16 65665 66176 = false := by
  decide +kernel
private theorem rootBound_8_7 : fast 44 6 17 131329 131840 = false := by
  decide +kernel
private theorem rootBound_8_9 : fast 44 6 19 525313 525824 = false := by
  decide +kernel
private theorem rootBound_8_10 : fast 44 6 20 1050625 1051136 = false := by
  decide +kernel
private theorem rootBound_8_11 : fast 44 6 21 2101249 2101760 = false := by
  decide +kernel
private theorem rootBound_8_12 : fast 44 6 22 4202497 4203008 = false := by
  decide +kernel
private theorem rootBound_8_13 : fast 44 6 23 8404993 8405504 = false := by
  decide +kernel
private theorem rootBound_8_14 : fast 44 6 24 16809985 16810496 = false := by
  decide +kernel
private theorem rootBound_8_15 : fast 44 6 25 33619969 33620480 = false := by
  decide +kernel
private theorem rootBound_8_16 : fast 44 6 26 67239937 67240448 = false := by
  decide +kernel
private theorem rootBound_8_17 : fast 44 6 27 134479873 134480384 = false := by
  decide +kernel
private theorem rootBound_8_18 : fast 44 6 28 268959745 268960256 = false := by
  decide +kernel
private theorem rootBound_8_19 : fast 44 6 29 537919489 537920000 = false := by
  decide +kernel
private theorem rootBound_8_20 : fast 44 6 30 1075838977 1075839488 = false := by
  decide +kernel
private theorem rootBound_8_21 : fast 44 6 31 2151677953 2151678464 = false := by
  decide +kernel
private theorem rootBound_8_22 : fast 44 6 32 4303355905 4303356416 = false := by
  decide +kernel
private theorem rootBound_8_23 : fast 44 6 33 8606711809 8606712320 = false := by
  decide +kernel
private theorem rootBound_8_24 : fast 44 6 34 17213423617 17213424128 = false := by
  decide +kernel
private theorem rootBound_8_25 : fast 44 6 35 34426847233 34426847744 = false := by
  decide +kernel
private theorem rootBound_8_26 : fast 44 6 36 68853694465 68853694976 = false := by
  decide +kernel
private theorem rootBound_8_27 : fast 44 6 37 137707388929 137707389440 = false := by
  decide +kernel
private theorem rootBound_8 : fast 44 7 9 513 512 = false := by
  apply byNext 44 6 9 513 512
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_8_0
  · exact rootBound_8_1
  · exact rootBound_8_2
  · exact rootBound_8_3
  · exact rootBound_8_4
  · exact rootBound_8_5
  · exact rootBound_8_6
  · exact rootBound_8_7
  · exact False.elim ((by decide : (262656 &&& 512 : Nat) ≠ 0) h)
  · exact rootBound_8_9
  · exact rootBound_8_10
  · exact rootBound_8_11
  · exact rootBound_8_12
  · exact rootBound_8_13
  · exact rootBound_8_14
  · exact rootBound_8_15
  · exact rootBound_8_16
  · exact rootBound_8_17
  · exact rootBound_8_18
  · exact rootBound_8_19
  · exact rootBound_8_20
  · exact rootBound_8_21
  · exact rootBound_8_22
  · exact rootBound_8_23
  · exact rootBound_8_24
  · exact rootBound_8_25
  · exact rootBound_8_26
  · exact rootBound_8_27
private theorem rootBound_9_0 : fast 44 6 11 2051 3074 = false := by
  decide +kernel
private theorem rootBound_9_1 : fast 44 6 12 4101 5124 = false := by
  decide +kernel
private theorem rootBound_9_2 : fast 44 6 13 8201 9224 = false := by
  decide +kernel
private theorem rootBound_9_3 : fast 44 6 14 16401 17424 = false := by
  decide +kernel
private theorem rootBound_9_4 : fast 44 6 15 32801 33824 = false := by
  decide +kernel
private theorem rootBound_9_5 : fast 44 6 16 65601 66624 = false := by
  decide +kernel
private theorem rootBound_9_6 : fast 44 6 17 131201 132224 = false := by
  decide +kernel
private theorem rootBound_9_7 : fast 44 6 18 262401 263424 = false := by
  decide +kernel
private theorem rootBound_9_8 : fast 44 6 19 524801 525824 = false := by
  decide +kernel
private theorem rootBound_9_10 : fast 44 6 21 2099201 2100224 = false := by
  decide +kernel
private theorem rootBound_9_11 : fast 44 6 22 4198401 4199424 = false := by
  decide +kernel
private theorem rootBound_9_12 : fast 44 6 23 8396801 8397824 = false := by
  decide +kernel
private theorem rootBound_9_13 : fast 44 6 24 16793601 16794624 = false := by
  decide +kernel
private theorem rootBound_9_14 : fast 44 6 25 33587201 33588224 = false := by
  decide +kernel
private theorem rootBound_9_15 : fast 44 6 26 67174401 67175424 = false := by
  decide +kernel
private theorem rootBound_9_16 : fast 44 6 27 134348801 134349824 = false := by
  decide +kernel
private theorem rootBound_9_17 : fast 44 6 28 268697601 268698624 = false := by
  decide +kernel
private theorem rootBound_9_18 : fast 44 6 29 537395201 537396224 = false := by
  decide +kernel
private theorem rootBound_9_19 : fast 44 6 30 1074790401 1074791424 = false := by
  decide +kernel
private theorem rootBound_9_20 : fast 44 6 31 2149580801 2149581824 = false := by
  decide +kernel
private theorem rootBound_9_21 : fast 44 6 32 4299161601 4299162624 = false := by
  decide +kernel
private theorem rootBound_9_22 : fast 44 6 33 8598323201 8598324224 = false := by
  decide +kernel
private theorem rootBound_9_23 : fast 44 6 34 17196646401 17196647424 = false := by
  decide +kernel
private theorem rootBound_9_24 : fast 44 6 35 34393292801 34393293824 = false := by
  decide +kernel
private theorem rootBound_9_25 : fast 44 6 36 68786585601 68786586624 = false := by
  decide +kernel
private theorem rootBound_9_26 : fast 44 6 37 137573171201 137573172224 = false := by
  decide +kernel
private theorem rootBound_9 : fast 44 7 10 1025 1024 = false := by
  apply byNext 44 6 10 1025 1024
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_9_0
  · exact rootBound_9_1
  · exact rootBound_9_2
  · exact rootBound_9_3
  · exact rootBound_9_4
  · exact rootBound_9_5
  · exact rootBound_9_6
  · exact rootBound_9_7
  · exact rootBound_9_8
  · exact False.elim ((by decide : (1049600 &&& 1024 : Nat) ≠ 0) h)
  · exact rootBound_9_10
  · exact rootBound_9_11
  · exact rootBound_9_12
  · exact rootBound_9_13
  · exact rootBound_9_14
  · exact rootBound_9_15
  · exact rootBound_9_16
  · exact rootBound_9_17
  · exact rootBound_9_18
  · exact rootBound_9_19
  · exact rootBound_9_20
  · exact rootBound_9_21
  · exact rootBound_9_22
  · exact rootBound_9_23
  · exact rootBound_9_24
  · exact rootBound_9_25
  · exact rootBound_9_26
private theorem rootBound_10_0 : fast 44 6 12 4099 6146 = false := by
  decide +kernel
private theorem rootBound_10_1 : fast 44 6 13 8197 10244 = false := by
  decide +kernel
private theorem rootBound_10_2 : fast 44 6 14 16393 18440 = false := by
  decide +kernel
private theorem rootBound_10_3 : fast 44 6 15 32785 34832 = false := by
  decide +kernel
private theorem rootBound_10_4 : fast 44 6 16 65569 67616 = false := by
  decide +kernel
private theorem rootBound_10_5 : fast 44 6 17 131137 133184 = false := by
  decide +kernel
private theorem rootBound_10_6 : fast 44 6 18 262273 264320 = false := by
  decide +kernel
private theorem rootBound_10_7 : fast 44 6 19 524545 526592 = false := by
  decide +kernel
private theorem rootBound_10_8 : fast 44 6 20 1049089 1051136 = false := by
  decide +kernel
private theorem rootBound_10_9 : fast 44 6 21 2098177 2100224 = false := by
  decide +kernel
private theorem rootBound_10_11 : fast 44 6 23 8392705 8394752 = false := by
  decide +kernel
private theorem rootBound_10_12 : fast 44 6 24 16785409 16787456 = false := by
  decide +kernel
private theorem rootBound_10_13 : fast 44 6 25 33570817 33572864 = false := by
  decide +kernel
private theorem rootBound_10_14 : fast 44 6 26 67141633 67143680 = false := by
  decide +kernel
private theorem rootBound_10_15 : fast 44 6 27 134283265 134285312 = false := by
  decide +kernel
private theorem rootBound_10_16 : fast 44 6 28 268566529 268568576 = false := by
  decide +kernel
private theorem rootBound_10_17 : fast 44 6 29 537133057 537135104 = false := by
  decide +kernel
private theorem rootBound_10_18 : fast 44 6 30 1074266113 1074268160 = false := by
  decide +kernel
private theorem rootBound_10_19 : fast 44 6 31 2148532225 2148534272 = false := by
  decide +kernel
private theorem rootBound_10_20 : fast 44 6 32 4297064449 4297066496 = false := by
  decide +kernel
private theorem rootBound_10_21 : fast 44 6 33 8594128897 8594130944 = false := by
  decide +kernel
private theorem rootBound_10_22 : fast 44 6 34 17188257793 17188259840 = false := by
  decide +kernel
private theorem rootBound_10_23 : fast 44 6 35 34376515585 34376517632 = false := by
  decide +kernel
private theorem rootBound_10_24 : fast 44 6 36 68753031169 68753033216 = false := by
  decide +kernel
private theorem rootBound_10_25 : fast 44 6 37 137506062337 137506064384 = false := by
  decide +kernel
private theorem rootBound_10 : fast 44 7 11 2049 2048 = false := by
  apply byNext 44 6 11 2049 2048
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_10_0
  · exact rootBound_10_1
  · exact rootBound_10_2
  · exact rootBound_10_3
  · exact rootBound_10_4
  · exact rootBound_10_5
  · exact rootBound_10_6
  · exact rootBound_10_7
  · exact rootBound_10_8
  · exact rootBound_10_9
  · exact False.elim ((by decide : (4196352 &&& 2048 : Nat) ≠ 0) h)
  · exact rootBound_10_11
  · exact rootBound_10_12
  · exact rootBound_10_13
  · exact rootBound_10_14
  · exact rootBound_10_15
  · exact rootBound_10_16
  · exact rootBound_10_17
  · exact rootBound_10_18
  · exact rootBound_10_19
  · exact rootBound_10_20
  · exact rootBound_10_21
  · exact rootBound_10_22
  · exact rootBound_10_23
  · exact rootBound_10_24
  · exact rootBound_10_25
private theorem rootBound_11_0 : fast 44 6 13 8195 12290 = false := by
  decide +kernel
private theorem rootBound_11_1 : fast 44 6 14 16389 20484 = false := by
  decide +kernel
private theorem rootBound_11_2 : fast 44 6 15 32777 36872 = false := by
  decide +kernel
private theorem rootBound_11_3 : fast 44 6 16 65553 69648 = false := by
  decide +kernel
private theorem rootBound_11_4 : fast 44 6 17 131105 135200 = false := by
  decide +kernel
private theorem rootBound_11_5 : fast 44 6 18 262209 266304 = false := by
  decide +kernel
private theorem rootBound_11_6 : fast 44 6 19 524417 528512 = false := by
  decide +kernel
private theorem rootBound_11_7 : fast 44 6 20 1048833 1052928 = false := by
  decide +kernel
private theorem rootBound_11_8 : fast 44 6 21 2097665 2101760 = false := by
  decide +kernel
private theorem rootBound_11_9 : fast 44 6 22 4195329 4199424 = false := by
  decide +kernel
private theorem rootBound_11_10 : fast 44 6 23 8390657 8394752 = false := by
  decide +kernel
private theorem rootBound_11_12 : fast 44 6 25 33562625 33566720 = false := by
  decide +kernel
private theorem rootBound_11_13 : fast 44 6 26 67125249 67129344 = false := by
  decide +kernel
private theorem rootBound_11_14 : fast 44 6 27 134250497 134254592 = false := by
  decide +kernel
private theorem rootBound_11_15 : fast 44 6 28 268500993 268505088 = false := by
  decide +kernel
private theorem rootBound_11_16 : fast 44 6 29 537001985 537006080 = false := by
  decide +kernel
private theorem rootBound_11_17 : fast 44 6 30 1074003969 1074008064 = false := by
  decide +kernel
private theorem rootBound_11_18 : fast 44 6 31 2148007937 2148012032 = false := by
  decide +kernel
private theorem rootBound_11_19 : fast 44 6 32 4296015873 4296019968 = false := by
  decide +kernel
private theorem rootBound_11_20 : fast 44 6 33 8592031745 8592035840 = false := by
  decide +kernel
private theorem rootBound_11_21 : fast 44 6 34 17184063489 17184067584 = false := by
  decide +kernel
private theorem rootBound_11_22 : fast 44 6 35 34368126977 34368131072 = false := by
  decide +kernel
private theorem rootBound_11_23 : fast 44 6 36 68736253953 68736258048 = false := by
  decide +kernel
private theorem rootBound_11_24 : fast 44 6 37 137472507905 137472512000 = false := by
  decide +kernel
private theorem rootBound_11 : fast 44 7 12 4097 4096 = false := by
  apply byNext 44 6 12 4097 4096
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_11_0
  · exact rootBound_11_1
  · exact rootBound_11_2
  · exact rootBound_11_3
  · exact rootBound_11_4
  · exact rootBound_11_5
  · exact rootBound_11_6
  · exact rootBound_11_7
  · exact rootBound_11_8
  · exact rootBound_11_9
  · exact rootBound_11_10
  · exact False.elim ((by decide : (16781312 &&& 4096 : Nat) ≠ 0) h)
  · exact rootBound_11_12
  · exact rootBound_11_13
  · exact rootBound_11_14
  · exact rootBound_11_15
  · exact rootBound_11_16
  · exact rootBound_11_17
  · exact rootBound_11_18
  · exact rootBound_11_19
  · exact rootBound_11_20
  · exact rootBound_11_21
  · exact rootBound_11_22
  · exact rootBound_11_23
  · exact rootBound_11_24
private theorem rootBound_12_0 : fast 44 6 14 16387 24578 = false := by
  decide +kernel
private theorem rootBound_12_1 : fast 44 6 15 32773 40964 = false := by
  decide +kernel
private theorem rootBound_12_2 : fast 44 6 16 65545 73736 = false := by
  decide +kernel
private theorem rootBound_12_3 : fast 44 6 17 131089 139280 = false := by
  decide +kernel
private theorem rootBound_12_4 : fast 44 6 18 262177 270368 = false := by
  decide +kernel
private theorem rootBound_12_5 : fast 44 6 19 524353 532544 = false := by
  decide +kernel
private theorem rootBound_12_6 : fast 44 6 20 1048705 1056896 = false := by
  decide +kernel
private theorem rootBound_12_7 : fast 44 6 21 2097409 2105600 = false := by
  decide +kernel
private theorem rootBound_12_8 : fast 44 6 22 4194817 4203008 = false := by
  decide +kernel
private theorem rootBound_12_9 : fast 44 6 23 8389633 8397824 = false := by
  decide +kernel
private theorem rootBound_12_10 : fast 44 6 24 16779265 16787456 = false := by
  decide +kernel
private theorem rootBound_12_11 : fast 44 6 25 33558529 33566720 = false := by
  decide +kernel
private theorem rootBound_12_13 : fast 44 6 27 134234113 134242304 = false := by
  decide +kernel
private theorem rootBound_12_14 : fast 44 6 28 268468225 268476416 = false := by
  decide +kernel
private theorem rootBound_12_15 : fast 44 6 29 536936449 536944640 = false := by
  decide +kernel
private theorem rootBound_12_16 : fast 44 6 30 1073872897 1073881088 = false := by
  decide +kernel
private theorem rootBound_12_17 : fast 44 6 31 2147745793 2147753984 = false := by
  decide +kernel
private theorem rootBound_12_18 : fast 44 6 32 4295491585 4295499776 = false := by
  decide +kernel
private theorem rootBound_12_19 : fast 44 6 33 8590983169 8590991360 = false := by
  decide +kernel
private theorem rootBound_12_20 : fast 44 6 34 17181966337 17181974528 = false := by
  decide +kernel
private theorem rootBound_12_21 : fast 44 6 35 34363932673 34363940864 = false := by
  decide +kernel
private theorem rootBound_12_22 : fast 44 6 36 68727865345 68727873536 = false := by
  decide +kernel
private theorem rootBound_12_23 : fast 44 6 37 137455730689 137455738880 = false := by
  decide +kernel
private theorem rootBound_12 : fast 44 7 13 8193 8192 = false := by
  apply byNext 44 6 13 8193 8192
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_12_0
  · exact rootBound_12_1
  · exact rootBound_12_2
  · exact rootBound_12_3
  · exact rootBound_12_4
  · exact rootBound_12_5
  · exact rootBound_12_6
  · exact rootBound_12_7
  · exact rootBound_12_8
  · exact rootBound_12_9
  · exact rootBound_12_10
  · exact rootBound_12_11
  · exact False.elim ((by decide : (67117056 &&& 8192 : Nat) ≠ 0) h)
  · exact rootBound_12_13
  · exact rootBound_12_14
  · exact rootBound_12_15
  · exact rootBound_12_16
  · exact rootBound_12_17
  · exact rootBound_12_18
  · exact rootBound_12_19
  · exact rootBound_12_20
  · exact rootBound_12_21
  · exact rootBound_12_22
  · exact rootBound_12_23
private theorem rootBound_13_0 : fast 44 6 15 32771 49154 = false := by
  decide +kernel
private theorem rootBound_13_1 : fast 44 6 16 65541 81924 = false := by
  decide +kernel
private theorem rootBound_13_2 : fast 44 6 17 131081 147464 = false := by
  decide +kernel
private theorem rootBound_13_3 : fast 44 6 18 262161 278544 = false := by
  decide +kernel
private theorem rootBound_13_4 : fast 44 6 19 524321 540704 = false := by
  decide +kernel
private theorem rootBound_13_5 : fast 44 6 20 1048641 1065024 = false := by
  decide +kernel
private theorem rootBound_13_6 : fast 44 6 21 2097281 2113664 = false := by
  decide +kernel
private theorem rootBound_13_7 : fast 44 6 22 4194561 4210944 = false := by
  decide +kernel
private theorem rootBound_13_8 : fast 44 6 23 8389121 8405504 = false := by
  decide +kernel
private theorem rootBound_13_9 : fast 44 6 24 16778241 16794624 = false := by
  decide +kernel
private theorem rootBound_13_10 : fast 44 6 25 33556481 33572864 = false := by
  decide +kernel
private theorem rootBound_13_11 : fast 44 6 26 67112961 67129344 = false := by
  decide +kernel
private theorem rootBound_13_12 : fast 44 6 27 134225921 134242304 = false := by
  decide +kernel
private theorem rootBound_13_14 : fast 44 6 29 536903681 536920064 = false := by
  decide +kernel
private theorem rootBound_13_15 : fast 44 6 30 1073807361 1073823744 = false := by
  decide +kernel
private theorem rootBound_13_16 : fast 44 6 31 2147614721 2147631104 = false := by
  decide +kernel
private theorem rootBound_13_17 : fast 44 6 32 4295229441 4295245824 = false := by
  decide +kernel
private theorem rootBound_13_18 : fast 44 6 33 8590458881 8590475264 = false := by
  decide +kernel
private theorem rootBound_13_19 : fast 44 6 34 17180917761 17180934144 = false := by
  decide +kernel
private theorem rootBound_13_20 : fast 44 6 35 34361835521 34361851904 = false := by
  decide +kernel
private theorem rootBound_13_21 : fast 44 6 36 68723671041 68723687424 = false := by
  decide +kernel
private theorem rootBound_13_22 : fast 44 6 37 137447342081 137447358464 = false := by
  decide +kernel
private theorem rootBound_13 : fast 44 7 14 16385 16384 = false := by
  apply byNext 44 6 14 16385 16384
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_13_0
  · exact rootBound_13_1
  · exact rootBound_13_2
  · exact rootBound_13_3
  · exact rootBound_13_4
  · exact rootBound_13_5
  · exact rootBound_13_6
  · exact rootBound_13_7
  · exact rootBound_13_8
  · exact rootBound_13_9
  · exact rootBound_13_10
  · exact rootBound_13_11
  · exact rootBound_13_12
  · exact False.elim ((by decide : (268451840 &&& 16384 : Nat) ≠ 0) h)
  · exact rootBound_13_14
  · exact rootBound_13_15
  · exact rootBound_13_16
  · exact rootBound_13_17
  · exact rootBound_13_18
  · exact rootBound_13_19
  · exact rootBound_13_20
  · exact rootBound_13_21
  · exact rootBound_13_22
private theorem rootBound_14_0 : fast 44 6 16 65539 98306 = false := by
  decide +kernel
private theorem rootBound_14_1 : fast 44 6 17 131077 163844 = false := by
  decide +kernel
private theorem rootBound_14_2 : fast 44 6 18 262153 294920 = false := by
  decide +kernel
private theorem rootBound_14_3 : fast 44 6 19 524305 557072 = false := by
  decide +kernel
private theorem rootBound_14_4 : fast 44 6 20 1048609 1081376 = false := by
  decide +kernel
private theorem rootBound_14_5 : fast 44 6 21 2097217 2129984 = false := by
  decide +kernel
private theorem rootBound_14_6 : fast 44 6 22 4194433 4227200 = false := by
  decide +kernel
private theorem rootBound_14_7 : fast 44 6 23 8388865 8421632 = false := by
  decide +kernel
private theorem rootBound_14_8 : fast 44 6 24 16777729 16810496 = false := by
  decide +kernel
private theorem rootBound_14_9 : fast 44 6 25 33555457 33588224 = false := by
  decide +kernel
private theorem rootBound_14_10 : fast 44 6 26 67110913 67143680 = false := by
  decide +kernel
private theorem rootBound_14_11 : fast 44 6 27 134221825 134254592 = false := by
  decide +kernel
private theorem rootBound_14_12 : fast 44 6 28 268443649 268476416 = false := by
  decide +kernel
private theorem rootBound_14_13 : fast 44 6 29 536887297 536920064 = false := by
  decide +kernel
private theorem rootBound_14_15 : fast 44 6 31 2147549185 2147581952 = false := by
  decide +kernel
private theorem rootBound_14_16 : fast 44 6 32 4295098369 4295131136 = false := by
  decide +kernel
private theorem rootBound_14_17 : fast 44 6 33 8590196737 8590229504 = false := by
  decide +kernel
private theorem rootBound_14_18 : fast 44 6 34 17180393473 17180426240 = false := by
  decide +kernel
private theorem rootBound_14_19 : fast 44 6 35 34360786945 34360819712 = false := by
  decide +kernel
private theorem rootBound_14_20 : fast 44 6 36 68721573889 68721606656 = false := by
  decide +kernel
private theorem rootBound_14_21 : fast 44 6 37 137443147777 137443180544 = false := by
  decide +kernel
private theorem rootBound_14 : fast 44 7 15 32769 32768 = false := by
  apply byNext 44 6 15 32769 32768
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_14_0
  · exact rootBound_14_1
  · exact rootBound_14_2
  · exact rootBound_14_3
  · exact rootBound_14_4
  · exact rootBound_14_5
  · exact rootBound_14_6
  · exact rootBound_14_7
  · exact rootBound_14_8
  · exact rootBound_14_9
  · exact rootBound_14_10
  · exact rootBound_14_11
  · exact rootBound_14_12
  · exact rootBound_14_13
  · exact False.elim ((by decide : (1073774592 &&& 32768 : Nat) ≠ 0) h)
  · exact rootBound_14_15
  · exact rootBound_14_16
  · exact rootBound_14_17
  · exact rootBound_14_18
  · exact rootBound_14_19
  · exact rootBound_14_20
  · exact rootBound_14_21
private theorem rootBound_15_0 : fast 44 6 17 131075 196610 = false := by
  decide +kernel
private theorem rootBound_15_1 : fast 44 6 18 262149 327684 = false := by
  decide +kernel
private theorem rootBound_15_2 : fast 44 6 19 524297 589832 = false := by
  decide +kernel
private theorem rootBound_15_3 : fast 44 6 20 1048593 1114128 = false := by
  decide +kernel
private theorem rootBound_15_4 : fast 44 6 21 2097185 2162720 = false := by
  decide +kernel
private theorem rootBound_15_5 : fast 44 6 22 4194369 4259904 = false := by
  decide +kernel
private theorem rootBound_15_6 : fast 44 6 23 8388737 8454272 = false := by
  decide +kernel
private theorem rootBound_15_7 : fast 44 6 24 16777473 16843008 = false := by
  decide +kernel
private theorem rootBound_15_8 : fast 44 6 25 33554945 33620480 = false := by
  decide +kernel
private theorem rootBound_15_9 : fast 44 6 26 67109889 67175424 = false := by
  decide +kernel
private theorem rootBound_15_10 : fast 44 6 27 134219777 134285312 = false := by
  decide +kernel
private theorem rootBound_15_11 : fast 44 6 28 268439553 268505088 = false := by
  decide +kernel
private theorem rootBound_15_12 : fast 44 6 29 536879105 536944640 = false := by
  decide +kernel
private theorem rootBound_15_13 : fast 44 6 30 1073758209 1073823744 = false := by
  decide +kernel
private theorem rootBound_15_14 : fast 44 6 31 2147516417 2147581952 = false := by
  decide +kernel
private theorem rootBound_15_16 : fast 44 6 33 8590065665 8590131200 = false := by
  decide +kernel
private theorem rootBound_15_17 : fast 44 6 34 17180131329 17180196864 = false := by
  decide +kernel
private theorem rootBound_15_18 : fast 44 6 35 34360262657 34360328192 = false := by
  decide +kernel
private theorem rootBound_15_19 : fast 44 6 36 68720525313 68720590848 = false := by
  decide +kernel
private theorem rootBound_15_20 : fast 44 6 37 137441050625 137441116160 = false := by
  decide +kernel
private theorem rootBound_15 : fast 44 7 16 65537 65536 = false := by
  apply byNext 44 6 16 65537 65536
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_15_0
  · exact rootBound_15_1
  · exact rootBound_15_2
  · exact rootBound_15_3
  · exact rootBound_15_4
  · exact rootBound_15_5
  · exact rootBound_15_6
  · exact rootBound_15_7
  · exact rootBound_15_8
  · exact rootBound_15_9
  · exact rootBound_15_10
  · exact rootBound_15_11
  · exact rootBound_15_12
  · exact rootBound_15_13
  · exact rootBound_15_14
  · exact False.elim ((by decide : (4295032832 &&& 65536 : Nat) ≠ 0) h)
  · exact rootBound_15_16
  · exact rootBound_15_17
  · exact rootBound_15_18
  · exact rootBound_15_19
  · exact rootBound_15_20
private theorem rootBound_16_0 : fast 44 6 18 262147 393218 = false := by
  decide +kernel
private theorem rootBound_16_1 : fast 44 6 19 524293 655364 = false := by
  decide +kernel
private theorem rootBound_16_2 : fast 44 6 20 1048585 1179656 = false := by
  decide +kernel
private theorem rootBound_16_3 : fast 44 6 21 2097169 2228240 = false := by
  decide +kernel
private theorem rootBound_16_4 : fast 44 6 22 4194337 4325408 = false := by
  decide +kernel
private theorem rootBound_16_5 : fast 44 6 23 8388673 8519744 = false := by
  decide +kernel
private theorem rootBound_16_6 : fast 44 6 24 16777345 16908416 = false := by
  decide +kernel
private theorem rootBound_16_7 : fast 44 6 25 33554689 33685760 = false := by
  decide +kernel
private theorem rootBound_16_8 : fast 44 6 26 67109377 67240448 = false := by
  decide +kernel
private theorem rootBound_16_9 : fast 44 6 27 134218753 134349824 = false := by
  decide +kernel
private theorem rootBound_16_10 : fast 44 6 28 268437505 268568576 = false := by
  decide +kernel
private theorem rootBound_16_11 : fast 44 6 29 536875009 537006080 = false := by
  decide +kernel
private theorem rootBound_16_12 : fast 44 6 30 1073750017 1073881088 = false := by
  decide +kernel
private theorem rootBound_16_13 : fast 44 6 31 2147500033 2147631104 = false := by
  decide +kernel
private theorem rootBound_16_14 : fast 44 6 32 4295000065 4295131136 = false := by
  decide +kernel
private theorem rootBound_16_15 : fast 44 6 33 8590000129 8590131200 = false := by
  decide +kernel
private theorem rootBound_16_17 : fast 44 6 35 34360000513 34360131584 = false := by
  decide +kernel
private theorem rootBound_16_18 : fast 44 6 36 68720001025 68720132096 = false := by
  decide +kernel
private theorem rootBound_16_19 : fast 44 6 37 137440002049 137440133120 = false := by
  decide +kernel
private theorem rootBound_16 : fast 44 7 17 131073 131072 = false := by
  apply byNext 44 6 17 131073 131072
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_16_0
  · exact rootBound_16_1
  · exact rootBound_16_2
  · exact rootBound_16_3
  · exact rootBound_16_4
  · exact rootBound_16_5
  · exact rootBound_16_6
  · exact rootBound_16_7
  · exact rootBound_16_8
  · exact rootBound_16_9
  · exact rootBound_16_10
  · exact rootBound_16_11
  · exact rootBound_16_12
  · exact rootBound_16_13
  · exact rootBound_16_14
  · exact rootBound_16_15
  · exact False.elim ((by decide : (17180000256 &&& 131072 : Nat) ≠ 0) h)
  · exact rootBound_16_17
  · exact rootBound_16_18
  · exact rootBound_16_19
private theorem rootBound_17_0 : fast 44 6 19 524291 786434 = false := by
  decide +kernel
private theorem rootBound_17_1 : fast 44 6 20 1048581 1310724 = false := by
  decide +kernel
private theorem rootBound_17_2 : fast 44 6 21 2097161 2359304 = false := by
  decide +kernel
private theorem rootBound_17_3 : fast 44 6 22 4194321 4456464 = false := by
  decide +kernel
private theorem rootBound_17_4 : fast 44 6 23 8388641 8650784 = false := by
  decide +kernel
private theorem rootBound_17_5 : fast 44 6 24 16777281 17039424 = false := by
  decide +kernel
private theorem rootBound_17_6 : fast 44 6 25 33554561 33816704 = false := by
  decide +kernel
private theorem rootBound_17_7 : fast 44 6 26 67109121 67371264 = false := by
  decide +kernel
private theorem rootBound_17_8 : fast 44 6 27 134218241 134480384 = false := by
  decide +kernel
private theorem rootBound_17_9 : fast 44 6 28 268436481 268698624 = false := by
  decide +kernel
private theorem rootBound_17_10 : fast 44 6 29 536872961 537135104 = false := by
  decide +kernel
private theorem rootBound_17_11 : fast 44 6 30 1073745921 1074008064 = false := by
  decide +kernel
private theorem rootBound_17_12 : fast 44 6 31 2147491841 2147753984 = false := by
  decide +kernel
private theorem rootBound_17_13 : fast 44 6 32 4294983681 4295245824 = false := by
  decide +kernel
private theorem rootBound_17_14 : fast 44 6 33 8589967361 8590229504 = false := by
  decide +kernel
private theorem rootBound_17_15 : fast 44 6 34 17179934721 17180196864 = false := by
  decide +kernel
private theorem rootBound_17_16 : fast 44 6 35 34359869441 34360131584 = false := by
  decide +kernel
private theorem rootBound_17_18 : fast 44 6 37 137439477761 137439739904 = false := by
  decide +kernel
private theorem rootBound_17 : fast 44 7 18 262145 262144 = false := by
  apply byNext 44 6 18 262145 262144
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_17_0
  · exact rootBound_17_1
  · exact rootBound_17_2
  · exact rootBound_17_3
  · exact rootBound_17_4
  · exact rootBound_17_5
  · exact rootBound_17_6
  · exact rootBound_17_7
  · exact rootBound_17_8
  · exact rootBound_17_9
  · exact rootBound_17_10
  · exact rootBound_17_11
  · exact rootBound_17_12
  · exact rootBound_17_13
  · exact rootBound_17_14
  · exact rootBound_17_15
  · exact rootBound_17_16
  · exact False.elim ((by decide : (68719738880 &&& 262144 : Nat) ≠ 0) h)
  · exact rootBound_17_18
private theorem rootBound_18_0 : fast 44 6 20 1048579 1572866 = false := by
  decide +kernel
private theorem rootBound_18_1 : fast 44 6 21 2097157 2621444 = false := by
  decide +kernel
private theorem rootBound_18_2 : fast 44 6 22 4194313 4718600 = false := by
  decide +kernel
private theorem rootBound_18_3 : fast 44 6 23 8388625 8912912 = false := by
  decide +kernel
private theorem rootBound_18_4 : fast 44 6 24 16777249 17301536 = false := by
  decide +kernel
private theorem rootBound_18_5 : fast 44 6 25 33554497 34078784 = false := by
  decide +kernel
private theorem rootBound_18_6 : fast 44 6 26 67108993 67633280 = false := by
  decide +kernel
private theorem rootBound_18_7 : fast 44 6 27 134217985 134742272 = false := by
  decide +kernel
private theorem rootBound_18_8 : fast 44 6 28 268435969 268960256 = false := by
  decide +kernel
private theorem rootBound_18_9 : fast 44 6 29 536871937 537396224 = false := by
  decide +kernel
private theorem rootBound_18_10 : fast 44 6 30 1073743873 1074268160 = false := by
  decide +kernel
private theorem rootBound_18_11 : fast 44 6 31 2147487745 2148012032 = false := by
  decide +kernel
private theorem rootBound_18_12 : fast 44 6 32 4294975489 4295499776 = false := by
  decide +kernel
private theorem rootBound_18_13 : fast 44 6 33 8589950977 8590475264 = false := by
  decide +kernel
private theorem rootBound_18_14 : fast 44 6 34 17179901953 17180426240 = false := by
  decide +kernel
private theorem rootBound_18_15 : fast 44 6 35 34359803905 34360328192 = false := by
  decide +kernel
private theorem rootBound_18_16 : fast 44 6 36 68719607809 68720132096 = false := by
  decide +kernel
private theorem rootBound_18_17 : fast 44 6 37 137439215617 137439739904 = false := by
  decide +kernel
private theorem rootBound_18 : fast 44 7 19 524289 524288 = false := by
  apply byNext 44 6 19 524289 524288
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_18_0
  · exact rootBound_18_1
  · exact rootBound_18_2
  · exact rootBound_18_3
  · exact rootBound_18_4
  · exact rootBound_18_5
  · exact rootBound_18_6
  · exact rootBound_18_7
  · exact rootBound_18_8
  · exact rootBound_18_9
  · exact rootBound_18_10
  · exact rootBound_18_11
  · exact rootBound_18_12
  · exact rootBound_18_13
  · exact rootBound_18_14
  · exact rootBound_18_15
  · exact rootBound_18_16
  · exact rootBound_18_17
private theorem rootBound_19_0 : fast 44 6 21 2097155 3145730 = false := by
  decide +kernel
private theorem rootBound_19_1 : fast 44 6 22 4194309 5242884 = false := by
  decide +kernel
private theorem rootBound_19_2 : fast 44 6 23 8388617 9437192 = false := by
  decide +kernel
private theorem rootBound_19_3 : fast 44 6 24 16777233 17825808 = false := by
  decide +kernel
private theorem rootBound_19_4 : fast 44 6 25 33554465 34603040 = false := by
  decide +kernel
private theorem rootBound_19_5 : fast 44 6 26 67108929 68157504 = false := by
  decide +kernel
private theorem rootBound_19_6 : fast 44 6 27 134217857 135266432 = false := by
  decide +kernel
private theorem rootBound_19_7 : fast 44 6 28 268435713 269484288 = false := by
  decide +kernel
private theorem rootBound_19_8 : fast 44 6 29 536871425 537920000 = false := by
  decide +kernel
private theorem rootBound_19_9 : fast 44 6 30 1073742849 1074791424 = false := by
  decide +kernel
private theorem rootBound_19_10 : fast 44 6 31 2147485697 2148534272 = false := by
  decide +kernel
private theorem rootBound_19_11 : fast 44 6 32 4294971393 4296019968 = false := by
  decide +kernel
private theorem rootBound_19_12 : fast 44 6 33 8589942785 8590991360 = false := by
  decide +kernel
private theorem rootBound_19_13 : fast 44 6 34 17179885569 17180934144 = false := by
  decide +kernel
private theorem rootBound_19_14 : fast 44 6 35 34359771137 34360819712 = false := by
  decide +kernel
private theorem rootBound_19_15 : fast 44 6 36 68719542273 68720590848 = false := by
  decide +kernel
private theorem rootBound_19_16 : fast 44 6 37 137439084545 137440133120 = false := by
  decide +kernel
private theorem rootBound_19 : fast 44 7 20 1048577 1048576 = false := by
  apply byNext 44 6 20 1048577 1048576
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_19_0
  · exact rootBound_19_1
  · exact rootBound_19_2
  · exact rootBound_19_3
  · exact rootBound_19_4
  · exact rootBound_19_5
  · exact rootBound_19_6
  · exact rootBound_19_7
  · exact rootBound_19_8
  · exact rootBound_19_9
  · exact rootBound_19_10
  · exact rootBound_19_11
  · exact rootBound_19_12
  · exact rootBound_19_13
  · exact rootBound_19_14
  · exact rootBound_19_15
  · exact rootBound_19_16
private theorem rootBound_20_0 : fast 44 6 22 4194307 6291458 = false := by
  decide +kernel
private theorem rootBound_20_1 : fast 44 6 23 8388613 10485764 = false := by
  decide +kernel
private theorem rootBound_20_2 : fast 44 6 24 16777225 18874376 = false := by
  decide +kernel
private theorem rootBound_20_3 : fast 44 6 25 33554449 35651600 = false := by
  decide +kernel
private theorem rootBound_20_4 : fast 44 6 26 67108897 69206048 = false := by
  decide +kernel
private theorem rootBound_20_5 : fast 44 6 27 134217793 136314944 = false := by
  decide +kernel
private theorem rootBound_20_6 : fast 44 6 28 268435585 270532736 = false := by
  decide +kernel
private theorem rootBound_20_7 : fast 44 6 29 536871169 538968320 = false := by
  decide +kernel
private theorem rootBound_20_8 : fast 44 6 30 1073742337 1075839488 = false := by
  decide +kernel
private theorem rootBound_20_9 : fast 44 6 31 2147484673 2149581824 = false := by
  decide +kernel
private theorem rootBound_20_10 : fast 44 6 32 4294969345 4297066496 = false := by
  decide +kernel
private theorem rootBound_20_11 : fast 44 6 33 8589938689 8592035840 = false := by
  decide +kernel
private theorem rootBound_20_12 : fast 44 6 34 17179877377 17181974528 = false := by
  decide +kernel
private theorem rootBound_20_13 : fast 44 6 35 34359754753 34361851904 = false := by
  decide +kernel
private theorem rootBound_20_14 : fast 44 6 36 68719509505 68721606656 = false := by
  decide +kernel
private theorem rootBound_20_15 : fast 44 6 37 137439019009 137441116160 = false := by
  decide +kernel
private theorem rootBound_20 : fast 44 7 21 2097153 2097152 = false := by
  apply byNext 44 6 21 2097153 2097152
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_20_0
  · exact rootBound_20_1
  · exact rootBound_20_2
  · exact rootBound_20_3
  · exact rootBound_20_4
  · exact rootBound_20_5
  · exact rootBound_20_6
  · exact rootBound_20_7
  · exact rootBound_20_8
  · exact rootBound_20_9
  · exact rootBound_20_10
  · exact rootBound_20_11
  · exact rootBound_20_12
  · exact rootBound_20_13
  · exact rootBound_20_14
  · exact rootBound_20_15
private theorem rootBound_21_0 : fast 44 6 23 8388611 12582914 = false := by
  decide +kernel
private theorem rootBound_21_1 : fast 44 6 24 16777221 20971524 = false := by
  decide +kernel
private theorem rootBound_21_2 : fast 44 6 25 33554441 37748744 = false := by
  decide +kernel
private theorem rootBound_21_3 : fast 44 6 26 67108881 71303184 = false := by
  decide +kernel
private theorem rootBound_21_4 : fast 44 6 27 134217761 138412064 = false := by
  decide +kernel
private theorem rootBound_21_5 : fast 44 6 28 268435521 272629824 = false := by
  decide +kernel
private theorem rootBound_21_6 : fast 44 6 29 536871041 541065344 = false := by
  decide +kernel
private theorem rootBound_21_7 : fast 44 6 30 1073742081 1077936384 = false := by
  decide +kernel
private theorem rootBound_21_8 : fast 44 6 31 2147484161 2151678464 = false := by
  decide +kernel
private theorem rootBound_21_9 : fast 44 6 32 4294968321 4299162624 = false := by
  decide +kernel
private theorem rootBound_21_10 : fast 44 6 33 8589936641 8594130944 = false := by
  decide +kernel
private theorem rootBound_21_11 : fast 44 6 34 17179873281 17184067584 = false := by
  decide +kernel
private theorem rootBound_21_12 : fast 44 6 35 34359746561 34363940864 = false := by
  decide +kernel
private theorem rootBound_21_13 : fast 44 6 36 68719493121 68723687424 = false := by
  decide +kernel
private theorem rootBound_21_14 : fast 44 6 37 137438986241 137443180544 = false := by
  decide +kernel
private theorem rootBound_21 : fast 44 7 22 4194305 4194304 = false := by
  apply byNext 44 6 22 4194305 4194304
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_21_0
  · exact rootBound_21_1
  · exact rootBound_21_2
  · exact rootBound_21_3
  · exact rootBound_21_4
  · exact rootBound_21_5
  · exact rootBound_21_6
  · exact rootBound_21_7
  · exact rootBound_21_8
  · exact rootBound_21_9
  · exact rootBound_21_10
  · exact rootBound_21_11
  · exact rootBound_21_12
  · exact rootBound_21_13
  · exact rootBound_21_14
private theorem rootBound_22_0 : fast 44 6 24 16777219 25165826 = false := by
  decide +kernel
private theorem rootBound_22_1 : fast 44 6 25 33554437 41943044 = false := by
  decide +kernel
private theorem rootBound_22_2 : fast 44 6 26 67108873 75497480 = false := by
  decide +kernel
private theorem rootBound_22_3 : fast 44 6 27 134217745 142606352 = false := by
  decide +kernel
private theorem rootBound_22_4 : fast 44 6 28 268435489 276824096 = false := by
  decide +kernel
private theorem rootBound_22_5 : fast 44 6 29 536870977 545259584 = false := by
  decide +kernel
private theorem rootBound_22_6 : fast 44 6 30 1073741953 1082130560 = false := by
  decide +kernel
private theorem rootBound_22_7 : fast 44 6 31 2147483905 2155872512 = false := by
  decide +kernel
private theorem rootBound_22_8 : fast 44 6 32 4294967809 4303356416 = false := by
  decide +kernel
private theorem rootBound_22_9 : fast 44 6 33 8589935617 8598324224 = false := by
  decide +kernel
private theorem rootBound_22_10 : fast 44 6 34 17179871233 17188259840 = false := by
  decide +kernel
private theorem rootBound_22_11 : fast 44 6 35 34359742465 34368131072 = false := by
  decide +kernel
private theorem rootBound_22_12 : fast 44 6 36 68719484929 68727873536 = false := by
  decide +kernel
private theorem rootBound_22_13 : fast 44 6 37 137438969857 137447358464 = false := by
  decide +kernel
private theorem rootBound_22 : fast 44 7 23 8388609 8388608 = false := by
  apply byNext 44 6 23 8388609 8388608
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_22_0
  · exact rootBound_22_1
  · exact rootBound_22_2
  · exact rootBound_22_3
  · exact rootBound_22_4
  · exact rootBound_22_5
  · exact rootBound_22_6
  · exact rootBound_22_7
  · exact rootBound_22_8
  · exact rootBound_22_9
  · exact rootBound_22_10
  · exact rootBound_22_11
  · exact rootBound_22_12
  · exact rootBound_22_13
private theorem rootBound_23_0 : fast 44 6 25 33554435 50331650 = false := by
  decide +kernel
private theorem rootBound_23_1 : fast 44 6 26 67108869 83886084 = false := by
  decide +kernel
private theorem rootBound_23_2 : fast 44 6 27 134217737 150994952 = false := by
  decide +kernel
private theorem rootBound_23_3 : fast 44 6 28 268435473 285212688 = false := by
  decide +kernel
private theorem rootBound_23_4 : fast 44 6 29 536870945 553648160 = false := by
  decide +kernel
private theorem rootBound_23_5 : fast 44 6 30 1073741889 1090519104 = false := by
  decide +kernel
private theorem rootBound_23_6 : fast 44 6 31 2147483777 2164260992 = false := by
  decide +kernel
private theorem rootBound_23_7 : fast 44 6 32 4294967553 4311744768 = false := by
  decide +kernel
private theorem rootBound_23_8 : fast 44 6 33 8589935105 8606712320 = false := by
  decide +kernel
private theorem rootBound_23_9 : fast 44 6 34 17179870209 17196647424 = false := by
  decide +kernel
private theorem rootBound_23_10 : fast 44 6 35 34359740417 34376517632 = false := by
  decide +kernel
private theorem rootBound_23_11 : fast 44 6 36 68719480833 68736258048 = false := by
  decide +kernel
private theorem rootBound_23_12 : fast 44 6 37 137438961665 137455738880 = false := by
  decide +kernel
private theorem rootBound_23 : fast 44 7 24 16777217 16777216 = false := by
  apply byNext 44 6 24 16777217 16777216
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_23_0
  · exact rootBound_23_1
  · exact rootBound_23_2
  · exact rootBound_23_3
  · exact rootBound_23_4
  · exact rootBound_23_5
  · exact rootBound_23_6
  · exact rootBound_23_7
  · exact rootBound_23_8
  · exact rootBound_23_9
  · exact rootBound_23_10
  · exact rootBound_23_11
  · exact rootBound_23_12
private theorem rootBound_24_0 : fast 44 6 26 67108867 100663298 = false := by
  decide +kernel
private theorem rootBound_24_1 : fast 44 6 27 134217733 167772164 = false := by
  decide +kernel
private theorem rootBound_24_2 : fast 44 6 28 268435465 301989896 = false := by
  decide +kernel
private theorem rootBound_24_3 : fast 44 6 29 536870929 570425360 = false := by
  decide +kernel
private theorem rootBound_24_4 : fast 44 6 30 1073741857 1107296288 = false := by
  decide +kernel
private theorem rootBound_24_5 : fast 44 6 31 2147483713 2181038144 = false := by
  decide +kernel
private theorem rootBound_24_6 : fast 44 6 32 4294967425 4328521856 = false := by
  decide +kernel
private theorem rootBound_24_7 : fast 44 6 33 8589934849 8623489280 = false := by
  decide +kernel
private theorem rootBound_24_8 : fast 44 6 34 17179869697 17213424128 = false := by
  decide +kernel
private theorem rootBound_24_9 : fast 44 6 35 34359739393 34393293824 = false := by
  decide +kernel
private theorem rootBound_24_10 : fast 44 6 36 68719478785 68753033216 = false := by
  decide +kernel
private theorem rootBound_24_11 : fast 44 6 37 137438957569 137472512000 = false := by
  decide +kernel
private theorem rootBound_24 : fast 44 7 25 33554433 33554432 = false := by
  apply byNext 44 6 25 33554433 33554432
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_24_0
  · exact rootBound_24_1
  · exact rootBound_24_2
  · exact rootBound_24_3
  · exact rootBound_24_4
  · exact rootBound_24_5
  · exact rootBound_24_6
  · exact rootBound_24_7
  · exact rootBound_24_8
  · exact rootBound_24_9
  · exact rootBound_24_10
  · exact rootBound_24_11
private theorem rootBound_25_0 : fast 44 6 27 134217731 201326594 = false := by
  decide +kernel
private theorem rootBound_25_1 : fast 44 6 28 268435461 335544324 = false := by
  decide +kernel
private theorem rootBound_25_2 : fast 44 6 29 536870921 603979784 = false := by
  decide +kernel
private theorem rootBound_25_3 : fast 44 6 30 1073741841 1140850704 = false := by
  decide +kernel
private theorem rootBound_25_4 : fast 44 6 31 2147483681 2214592544 = false := by
  decide +kernel
private theorem rootBound_25_5 : fast 44 6 32 4294967361 4362076224 = false := by
  decide +kernel
private theorem rootBound_25_6 : fast 44 6 33 8589934721 8657043584 = false := by
  decide +kernel
private theorem rootBound_25_7 : fast 44 6 34 17179869441 17246978304 = false := by
  decide +kernel
private theorem rootBound_25_8 : fast 44 6 35 34359738881 34426847744 = false := by
  decide +kernel
private theorem rootBound_25_9 : fast 44 6 36 68719477761 68786586624 = false := by
  decide +kernel
private theorem rootBound_25_10 : fast 44 6 37 137438955521 137506064384 = false := by
  decide +kernel
private theorem rootBound_25 : fast 44 7 26 67108865 67108864 = false := by
  apply byNext 44 6 26 67108865 67108864
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_25_0
  · exact rootBound_25_1
  · exact rootBound_25_2
  · exact rootBound_25_3
  · exact rootBound_25_4
  · exact rootBound_25_5
  · exact rootBound_25_6
  · exact rootBound_25_7
  · exact rootBound_25_8
  · exact rootBound_25_9
  · exact rootBound_25_10
private theorem rootBound_26_0 : fast 44 6 28 268435459 402653186 = false := by
  decide +kernel
private theorem rootBound_26_1 : fast 44 6 29 536870917 671088644 = false := by
  decide +kernel
private theorem rootBound_26_2 : fast 44 6 30 1073741833 1207959560 = false := by
  decide +kernel
private theorem rootBound_26_3 : fast 44 6 31 2147483665 2281701392 = false := by
  decide +kernel
private theorem rootBound_26_4 : fast 44 6 32 4294967329 4429185056 = false := by
  decide +kernel
private theorem rootBound_26_5 : fast 44 6 33 8589934657 8724152384 = false := by
  decide +kernel
private theorem rootBound_26_6 : fast 44 6 34 17179869313 17314087040 = false := by
  decide +kernel
private theorem rootBound_26_7 : fast 44 6 35 34359738625 34493956352 = false := by
  decide +kernel
private theorem rootBound_26_8 : fast 44 6 36 68719477249 68853694976 = false := by
  decide +kernel
private theorem rootBound_26_9 : fast 44 6 37 137438954497 137573172224 = false := by
  decide +kernel
private theorem rootBound_26 : fast 44 7 27 134217729 134217728 = false := by
  apply byNext 44 6 27 134217729 134217728
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_26_0
  · exact rootBound_26_1
  · exact rootBound_26_2
  · exact rootBound_26_3
  · exact rootBound_26_4
  · exact rootBound_26_5
  · exact rootBound_26_6
  · exact rootBound_26_7
  · exact rootBound_26_8
  · exact rootBound_26_9
private theorem rootBound_27_0 : fast 44 6 29 536870915 805306370 = false := by
  decide +kernel
private theorem rootBound_27_1 : fast 44 6 30 1073741829 1342177284 = false := by
  decide +kernel
private theorem rootBound_27_2 : fast 44 6 31 2147483657 2415919112 = false := by
  decide +kernel
private theorem rootBound_27_3 : fast 44 6 32 4294967313 4563402768 = false := by
  decide +kernel
private theorem rootBound_27_4 : fast 44 6 33 8589934625 8858370080 = false := by
  decide +kernel
private theorem rootBound_27_5 : fast 44 6 34 17179869249 17448304704 = false := by
  decide +kernel
private theorem rootBound_27_6 : fast 44 6 35 34359738497 34628173952 = false := by
  decide +kernel
private theorem rootBound_27_7 : fast 44 6 36 68719476993 68987912448 = false := by
  decide +kernel
private theorem rootBound_27_8 : fast 44 6 37 137438953985 137707389440 = false := by
  decide +kernel
private theorem rootBound_27 : fast 44 7 28 268435457 268435456 = false := by
  apply byNext 44 6 28 268435457 268435456
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_27_0
  · exact rootBound_27_1
  · exact rootBound_27_2
  · exact rootBound_27_3
  · exact rootBound_27_4
  · exact rootBound_27_5
  · exact rootBound_27_6
  · exact rootBound_27_7
  · exact rootBound_27_8
private theorem rootBound_28_0 : fast 44 6 30 1073741827 1610612738 = false := by
  decide +kernel
private theorem rootBound_28_1 : fast 44 6 31 2147483653 2684354564 = false := by
  decide +kernel
private theorem rootBound_28_2 : fast 44 6 32 4294967305 4831838216 = false := by
  decide +kernel
private theorem rootBound_28_3 : fast 44 6 33 8589934609 9126805520 = false := by
  decide +kernel
private theorem rootBound_28_4 : fast 44 6 34 17179869217 17716740128 = false := by
  decide +kernel
private theorem rootBound_28_5 : fast 44 6 35 34359738433 34896609344 = false := by
  decide +kernel
private theorem rootBound_28_6 : fast 44 6 36 68719476865 69256347776 = false := by
  decide +kernel
private theorem rootBound_28_7 : fast 44 6 37 137438953729 137975824640 = false := by
  decide +kernel
private theorem rootBound_28 : fast 44 7 29 536870913 536870912 = false := by
  apply byNext 44 6 29 536870913 536870912
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_28_0
  · exact rootBound_28_1
  · exact rootBound_28_2
  · exact rootBound_28_3
  · exact rootBound_28_4
  · exact rootBound_28_5
  · exact rootBound_28_6
  · exact rootBound_28_7
private theorem rootBound_29_0 : fast 44 6 31 2147483651 3221225474 = false := by
  decide +kernel
private theorem rootBound_29_1 : fast 44 6 32 4294967301 5368709124 = false := by
  decide +kernel
private theorem rootBound_29_2 : fast 44 6 33 8589934601 9663676424 = false := by
  decide +kernel
private theorem rootBound_29_3 : fast 44 6 34 17179869201 18253611024 = false := by
  decide +kernel
private theorem rootBound_29_4 : fast 44 6 35 34359738401 35433480224 = false := by
  decide +kernel
private theorem rootBound_29_5 : fast 44 6 36 68719476801 69793218624 = false := by
  decide +kernel
private theorem rootBound_29_6 : fast 44 6 37 137438953601 138512695424 = false := by
  decide +kernel
private theorem rootBound_29 : fast 44 7 30 1073741825 1073741824 = false := by
  apply byNext 44 6 30 1073741825 1073741824
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_29_0
  · exact rootBound_29_1
  · exact rootBound_29_2
  · exact rootBound_29_3
  · exact rootBound_29_4
  · exact rootBound_29_5
  · exact rootBound_29_6
private theorem rootBound_30_0 : fast 44 6 32 4294967299 6442450946 = false := by
  decide +kernel
private theorem rootBound_30_1 : fast 44 6 33 8589934597 10737418244 = false := by
  decide +kernel
private theorem rootBound_30_2 : fast 44 6 34 17179869193 19327352840 = false := by
  decide +kernel
private theorem rootBound_30_3 : fast 44 6 35 34359738385 36507222032 = false := by
  decide +kernel
private theorem rootBound_30_4 : fast 44 6 36 68719476769 70866960416 = false := by
  decide +kernel
private theorem rootBound_30_5 : fast 44 6 37 137438953537 139586437184 = false := by
  decide +kernel
private theorem rootBound_30 : fast 44 7 31 2147483649 2147483648 = false := by
  apply byNext 44 6 31 2147483649 2147483648
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_30_0
  · exact rootBound_30_1
  · exact rootBound_30_2
  · exact rootBound_30_3
  · exact rootBound_30_4
  · exact rootBound_30_5
private theorem rootBound_31_0 : fast 44 6 33 8589934595 12884901890 = false := by
  decide +kernel
private theorem rootBound_31_1 : fast 44 6 34 17179869189 21474836484 = false := by
  decide +kernel
private theorem rootBound_31_2 : fast 44 6 35 34359738377 38654705672 = false := by
  decide +kernel
private theorem rootBound_31_3 : fast 44 6 36 68719476753 73014444048 = false := by
  decide +kernel
private theorem rootBound_31_4 : fast 44 6 37 137438953505 141733920800 = false := by
  decide +kernel
private theorem rootBound_31 : fast 44 7 32 4294967297 4294967296 = false := by
  apply byNext 44 6 32 4294967297 4294967296
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_31_0
  · exact rootBound_31_1
  · exact rootBound_31_2
  · exact rootBound_31_3
  · exact rootBound_31_4
private theorem rootBound_32_0 : fast 44 6 34 17179869187 25769803778 = false := by
  decide +kernel
private theorem rootBound_32_1 : fast 44 6 35 34359738373 42949672964 = false := by
  decide +kernel
private theorem rootBound_32_2 : fast 44 6 36 68719476745 77309411336 = false := by
  decide +kernel
private theorem rootBound_32_3 : fast 44 6 37 137438953489 146028888080 = false := by
  decide +kernel
private theorem rootBound_32 : fast 44 7 33 8589934593 8589934592 = false := by
  apply byNext 44 6 33 8589934593 8589934592
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_32_0
  · exact rootBound_32_1
  · exact rootBound_32_2
  · exact rootBound_32_3
private theorem rootBound_33_0 : fast 44 6 35 34359738371 51539607554 = false := by
  decide +kernel
private theorem rootBound_33_1 : fast 44 6 36 68719476741 85899345924 = false := by
  decide +kernel
private theorem rootBound_33_2 : fast 44 6 37 137438953481 154618822664 = false := by
  decide +kernel
private theorem rootBound_33 : fast 44 7 34 17179869185 17179869184 = false := by
  apply byNext 44 6 34 17179869185 17179869184
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_33_0
  · exact rootBound_33_1
  · exact rootBound_33_2
private theorem rootBound_34_0 : fast 44 6 36 68719476739 103079215106 = false := by
  decide +kernel
private theorem rootBound_34_1 : fast 44 6 37 137438953477 171798691844 = false := by
  decide +kernel
private theorem rootBound_34 : fast 44 7 35 34359738369 34359738368 = false := by
  apply byNext 44 6 35 34359738369 34359738368
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_34_0
  · exact rootBound_34_1
private theorem rootBound_35_0 : fast 44 6 37 137438953475 206158430210 = false := by
  decide +kernel
private theorem rootBound_35 : fast 44 7 36 68719476737 68719476736 = false := by
  apply byNext 44 6 36 68719476737 68719476736
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_35_0
private theorem rootBound : fast 44 8 0 1 0 = false := by
  apply byNext 44 7 0 1 0
  intro j
  dsimp only []
  intro h
  fin_cases j
  · exact rootBound_0
  · exact rootBound_1
  · exact rootBound_2
  · exact rootBound_3
  · exact rootBound_4
  · exact rootBound_5
  · exact rootBound_6
  · exact rootBound_7
  · exact rootBound_8
  · exact rootBound_9
  · exact rootBound_10
  · exact rootBound_11
  · exact rootBound_12
  · exact rootBound_13
  · exact rootBound_14
  · exact rootBound_15
  · exact rootBound_16
  · exact rootBound_17
  · exact rootBound_18
  · exact rootBound_19
  · exact rootBound_20
  · exact rootBound_21
  · exact rootBound_22
  · exact rootBound_23
  · exact rootBound_24
  · exact rootBound_25
  · exact rootBound_26
  · exact rootBound_27
  · exact rootBound_28
  · exact rootBound_29
  · exact rootBound_30
  · exact rootBound_31
  · exact rootBound_32
  · exact rootBound_33
  · exact rootBound_34
  · exact rootBound_35
end RulerCertificate
theorem Bounds.golomb_9 : Bounds.golomb_9.Statement := RulerCertificate.boundsFast 9 44 (by decide) RulerCertificate.rootBound
