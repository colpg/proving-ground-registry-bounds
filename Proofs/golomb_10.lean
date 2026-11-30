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


private def gap : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 6
  | 4 => 11
  | 5 => 17
  | 6 => 25
  | 7 => 34
  | _ => 34
private theorem gap_low (k : Nat) (h : k ≤ 7) : LowerBound (k+1) (gap k) := by
  have split : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases split with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro t ht _
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < t.card by omega)
    exact ⟨x,hx,x,hx,Nat.zero_le _⟩
  · exact boundsFast 2 1 (by decide) (by decide +kernel)
  · exact boundsFast 3 3 (by decide) (by decide +kernel)
  · exact boundsFast 4 6 (by decide) (by decide +kernel)
  · exact boundsFast 5 11 (by decide) (by decide +kernel)
  · exact boundsFast 6 17 (by decide) (by decide +kernel)
  · exact boundsFast 7 25 (by decide) (by decide +kernel)
  · exact boundsFast 8 34 (by decide) (by decide +kernel)
private theorem segment {s : Finset Nat} {N : Nat} (hs : s.card=N) (rule : IsGolomb s)
    (i tail g : Nat) (fits : i+tail < N) (bound : LowerBound (tail+1) g) :
    g ≤ s.orderEmbOfFin hs ⟨i+tail,fits⟩ - s.orderEmbOfFin hs ⟨i,by omega⟩ := by
  classical
  let f := s.orderEmbOfFin hs
  let pick (j : Fin (tail+1)) := f ⟨i+j.val,by omega⟩
  have inject : Function.Injective pick := by
    intro a b e
    have eq := congrArg Fin.val (f.injective e)
    apply Fin.ext
    change i+a.val=i+b.val at eq
    omega
  let t := Finset.univ.image pick
  have count : t.card=tail+1 := by simp [t,Finset.card_image_of_injective _ inject]
  have inc : t ⊆ s := by
    intro y hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact s.orderEmbOfFin_mem hs _
  have localRule : IsGolomb t := by
    intro a ha b hb c hc d hd
    exact rule a (inc ha) b (inc hb) c (inc hc) d (inc hd)
  obtain ⟨a,ha,b,hb,h⟩ := bound t count localRule
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hb
  have low : f ⟨i,by omega⟩ ≤ pick x := f.monotone (show i ≤ i+x.val by omega)
  have high : pick y ≤ f ⟨i+tail,fits⟩ := f.monotone (show i+y.val ≤ i+tail by have := y.isLt; omega)
  change g ≤ f _ - f _
  omega
private def existsRulerPrune (limit : Nat) : Nat → Nat → List Nat → List Nat → Bool
  | 0, _, _, _ => true
  | k+1, last, ms, ds => (List.range (limit-last-gap k-1)).any fun j =>
    let x := last+1+j
    let dif := ms.map (x-·)
    dif.all (fun v => !(ds.contains v)) && existsRulerPrune limit k x (x::ms) (dif++ds)

private theorem witnessPrune (N limit : Nat) (p : Nat → Nat)
    (lt : ∀ j < N, ∀ i < j, p i < p j)
    (lastFits : ∀ i < N, p i + gap (N-1-i) < limit)
    (unique : ∀ a b c d, a < b → b < N → c < d → d < N →
      p b - p a = p d - p c → b=d)
    (k i : Nat) (length : i+k=N) (hi : 0 < i) :
    existsRulerPrune limit k (p (i-1)) (marks p i) (used p i) = true := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have gt := lt i (by omega) (i-1) (by omega)
    have room := lastFits i (by omega)
    have eq : p (i-1)+1+(p i-p (i-1)-1)=p i := by omega
    simp only [existsRulerPrune,List.any_eq_true,List.mem_range]
    have same : N-1-i=k := by omega
    rw [same] at room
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

private theorem lowerPrune (N L : Nat) (npos : 0 < N)
    (no : existsRulerPrune L (N-1) 0 [0] [] = false) : LowerBound N L := by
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
  have fits (i : Nat) (hi : i < N) : p i + gap (N-1-i) < L := by
    let k := min (N-1-i) 7
    have hk : k ≤ 7 := Nat.min_le_right _ _
    have span := segment hs rule i k (gap k) (by dsimp [k]; omega) (gap_low k hk)
    have same : gap k = gap (N-1-i) := by
      by_cases short : N-1-i ≤ 7
      · simp [k,Nat.min_eq_left short]
      · have long : 8 ≤ N-1-i := by omega
        obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le long
        rw [show k=7 by dsimp [k]; omega,ht]
        rw [Nat.add_comm 8 t]
        rfl
    rw [same] at span
    have lastok : i+k < N := by dsimp [k]; omega
    have endpoint := point (i+k) lastok
    rw [val i hi]
    rw [val (i+k) lastok] at endpoint
    have startOK := minv ⟨i,hi⟩
    have ordered : f ⟨i,hi⟩ ≤ f ⟨i+k,lastok⟩ := f.monotone (show i ≤ i+k by omega)
    change gap (N-1-i) ≤ f ⟨i+k,lastok⟩ - f ⟨i,hi⟩ at span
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
  have ok := witnessPrune N L p increasing fits uniq (N-1) 1 (by omega) (by decide)
  simpa [marks,used,z,no] using ok

private def fastPrune (limit : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | k+1, last, rev, used => (List.range (limit-last-gap k-1)).any fun j =>
    let delta := j+1
    let fresh := rev <<< delta
    decide (fresh &&& used = 0) && fastPrune limit k (last+1+j) (fresh ||| 1) (used ||| fresh)

private theorem liftSearchPrune (L k last rev used : Nat) (ms ds : List Nat)
    (bounded : ∀ y ∈ ms, y ≤ last)
    (marksOK : ∀ t, rev.testBit t=true → ∃ y ∈ ms, last-y=t)
    (usedOK : ∀ t, used.testBit t=true → t ∈ ds)
    (old : existsRulerPrune L k last ms ds=true) : fastPrune L k last rev used=true := by
  induction k generalizing last rev used ms ds with
  | zero => rfl
  | succ k ih =>
    simp only [existsRulerPrune,List.any_eq_true,List.mem_range,Bool.and_eq_true,List.all_eq_true,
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
    simp only [fastPrune,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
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

private theorem boundsFastPrune (N L : Nat) (h : 0 < N) (no : fastPrune L (N-1) 0 1 0=false) : LowerBound N L := by
  apply lowerPrune N L h
  apply Bool.eq_false_iff.mpr
  intro orig
  have yes := liftSearchPrune L (N-1) 0 1 0 [0] [] (by simp) (by
    intro j hj
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hj
    simp [hj]) (by simp) orig
  rw [no] at yes
  contradiction

private def bitScan (f : Nat → Bool) : Nat → Nat → Bool
  | 0,_ => false
  | k+1,m => if m=0 then false else
    let p := m.log2
    f p || bitScan f k (m%2^p)
private theorem scanYes (f : Nat → Bool) (k m i : Nat) (small : m < 2^k)
    (bit : m.testBit i=true) (hit : f i=true) : bitScan f k m=true := by
  induction k generalizing m with
  | zero => have nil : m=0 := by simp at small; omega
            subst m; simp at bit
  | succ k ih =>
    have nz : m ≠ 0 := by rintro rfl; simp at bit
    have lower : 2^i ≤ m := by by_contra! bad; rw [Nat.testBit_lt_two_pow bad] at bit; contradiction
    have le := (Nat.le_log2 nz).mpr lower
    rw [bitScan,if_neg nz,Bool.or_eq_true]
    by_cases eq:i=m.log2
    · exact Or.inl (eq ▸ hit)
    · have lt : i < m.log2 := by omega
      have top := (Nat.log2_lt nz).mpr small
      have smaller := Nat.mod_lt m (Nat.two_pow_pos m.log2)
      have inside : (m % 2^m.log2).testBit i=true := by simp [Nat.testBit_mod_two_pow,lt,bit]
      exact Or.inr (ih (m%2^m.log2) (smaller.trans_le (Nat.pow_le_pow_right (by decide) (show m.log2 ≤ k by omega))) inside)
private theorem scanWitness (f : Nat → Bool) (k m : Nat) (yes:bitScan f k m=true) :
    ∃ i, m.testBit i=true ∧ f i=true := by
  induction k generalizing m with
  | zero => simp [bitScan] at yes
  | succ k ih =>
    by_cases nz:m=0
    · simp [bitScan,nz] at yes
    · rw [bitScan,if_neg nz,Bool.or_eq_true] at yes
      rcases yes with h|h
      · exact ⟨m.log2,Nat.testBit_log2 nz,h⟩
      · obtain ⟨i,bit,hit⟩ := ih _ h
        rw [Nat.testBit_mod_two_pow,Bool.and_eq_true] at bit
        exact ⟨i,bit.2,hit⟩
private def choices (h b : Nat) := let all:=2^h-1; all ^^^ (all &&& (b ||| 1))
private theorem width (h b : Nat) : choices h b < 2^h := by
  have lt : 2^h-1 < 2^h := by have := Nat.two_pow_pos h; omega
  exact Nat.xor_lt_two_pow lt (Nat.and_le_left.trans_lt lt)
private theorem possible (h b d : Nat) (lo : 0 < d) (hi:d < h) (free:b.testBit d=false) : (choices h b).testBit d=true := by
  have one : (1:Nat).testBit d=false := Bool.eq_false_iff.mpr (fun h => (ne_of_gt lo) (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h))
  simp [one,choices,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow_sub_one,hi,free,Nat.testBit_one_eq_true_iff_self_eq_zero,ne_of_gt lo]
private def freeFast (L : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_,_ => true
  | k+1,p,r,u,b =>
    let h:=L-p-gap k
    let m:=choices h b
    if k=0 then decide (m ≠ 0) else
      bitScan (fun d => let f:=r <<< d; freeFast L k (p+d) (f ||| 1) (u ||| f) ((u ||| f) ||| (b >>> d))) h m
private def legalBan (r u b : Nat) := ∀ d, b.testBit d=true → ∃ t, r.testBit t=true ∧ u.testBit (t+d)=true
private theorem advance (r u b d : Nat) (ok:legalBan r u b) :
    legalBan ((r <<< d) ||| 1) (u ||| (r <<< d)) ((u ||| (r <<< d)) ||| (b >>> d)) := by
  intro j h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with h|h
  · exact ⟨0,by simp [Nat.testBit_or,Nat.testBit_one_eq_true_iff_self_eq_zero],by simpa using h⟩
  · rw [Nat.testBit_shiftRight] at h
    obtain ⟨t,rev,used⟩ := ok (d+j) h
    refine ⟨t+d,?_,?_⟩
    · simp [Nat.testBit_or,Nat.testBit_shiftLeft,rev]
    · simp [Nat.testBit_or,Nat.add_assoc,used]
private theorem frees (L k p r u b : Nat) (ok : legalBan r u b) (yes : fastPrune L k p r u=true) :
    freeFast L k p r u b=true := by
  induction k generalizing p r u b with
  | zero => rfl
  | succ k ih =>
    simp only [fastPrune,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at yes
    obtain ⟨j,hj,clear,sub⟩ := yes
    let d:=j+1
    let h:=L-p-gap k
    have avail : b.testBit d=false := by
      apply Bool.eq_false_iff.mpr
      intro bad
      obtain ⟨t,rev,used⟩ := ok d bad
      have no := congrArg (fun z : Nat => z.testBit (t+d)) clear
      simp [d,Nat.testBit_and,Nat.testBit_shiftLeft,rev] at no
      exact Bool.noConfusion (used.symm.trans no)
    have hd : d < h := by dsimp [d,h]; omega
    have ch := possible h b d (by dsimp [d]; omega) hd avail
    rw [freeFast]
    by_cases z:k=0
    · simp only [z,if_true,decide_eq_true_eq]
      subst k
      intro nil
      change (choices (L-p-gap 0) b).testBit d=true at ch
      simp [nil] at ch
    · simp only [z,if_false]
      apply scanYes _ h (choices h b) d (width h b) ch
      apply ih _ _ _ _ (advance _ _ _ _ ok)
      simpa [d,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using sub
private theorem boundFree (n L : Nat) (hn : 0 < n) (no:freeFast L (n-1) 0 1 0 0=false) : LowerBound n L := by
  apply boundsFastPrune n L hn
  apply Bool.eq_false_iff.mpr
  intro h
  have yes := frees L (n-1) 0 1 0 0 (by intro d hd; simp at hd) h
  rw [no] at yes
  contradiction
private theorem cutFree (L k p r u b : Nat) (nz : k ≠ 0)
    (parts : ∀ d : Fin (L-p-gap k), (choices (L-p-gap k) b).testBit d.val=true →
      freeFast L k (p+d.val) ((r <<< d.val) ||| 1) (u ||| (r <<< d.val)) ((u ||| (r <<< d.val)) ||| (b >>> d.val))=false) :
    freeFast L (k+1) p r u b=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  simp only [freeFast,nz,ite_false] at yes
  obtain ⟨d,bit,ok⟩ := scanWitness _ _ _ yes
  have hd : d < L-p-gap k := by
    by_contra! large
    have low := width (L-p-gap k) b
    have huge := Nat.pow_le_pow_right (by decide : 0 < 2) large
    rw [Nat.testBit_lt_two_pow (low.trans_le huge)] at bit
    contradiction
  exact Bool.noConfusion (ok.symm.trans (parts ⟨d,hd⟩ bit))
private theorem cert_1_2 : freeFast 55 7 3 13 14 14=false := by
  decide +kernel
private theorem cert_1_3 : freeFast 55 7 4 25 26 26=false := by
  decide +kernel
private theorem cert_1_4 : freeFast 55 7 5 49 50 50=false := by
  decide +kernel
private theorem cert_1_5 : freeFast 55 7 6 97 98 98=false := by
  decide +kernel
private theorem cert_1_6 : freeFast 55 7 7 193 194 194=false := by
  decide +kernel
private theorem cert_1_7 : freeFast 55 7 8 385 386 386=false := by
  decide +kernel
private theorem cert_1_8 : freeFast 55 7 9 769 770 770=false := by
  decide +kernel
private theorem cert_1_9 : freeFast 55 7 10 1537 1538 1538=false := by
  decide +kernel
private theorem cert_1_10 : freeFast 55 7 11 3073 3074 3074=false := by
  decide +kernel
private theorem cert_1_11 : freeFast 55 7 12 6145 6146 6146=false := by
  decide +kernel
private theorem cert_1_12 : freeFast 55 7 13 12289 12290 12290=false := by
  decide +kernel
private theorem cert_1_13 : freeFast 55 7 14 24577 24578 24578=false := by
  decide +kernel
private theorem cert_1_14 : freeFast 55 7 15 49153 49154 49154=false := by
  decide +kernel
private theorem cert_1_15 : freeFast 55 7 16 98305 98306 98306=false := by
  decide +kernel
private theorem cert_1_16 : freeFast 55 7 17 196609 196610 196610=false := by
  decide +kernel
private theorem cert_1_17 : freeFast 55 7 18 393217 393218 393218=false := by
  decide +kernel
private theorem cert_1_18 : freeFast 55 7 19 786433 786434 786434=false := by
  decide +kernel
private theorem cert_1_19 : freeFast 55 7 20 1572865 1572866 1572866=false := by
  decide +kernel
private theorem cert_1 : freeFast 55 8 1 3 2 2=false := by
  apply cutFree _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact fun h => False.elim (Bool.noConfusion (show false=true from h))
  · exact fun h => False.elim (Bool.noConfusion (show false=true from h))
  · exact fun _ => cert_1_2
  · exact fun _ => cert_1_3
  · exact fun _ => cert_1_4
  · exact fun _ => cert_1_5
  · exact fun _ => cert_1_6
  · exact fun _ => cert_1_7
  · exact fun _ => cert_1_8
  · exact fun _ => cert_1_9
  · exact fun _ => cert_1_10
  · exact fun _ => cert_1_11
  · exact fun _ => cert_1_12
  · exact fun _ => cert_1_13
  · exact fun _ => cert_1_14
  · exact fun _ => cert_1_15
  · exact fun _ => cert_1_16
  · exact fun _ => cert_1_17
  · exact fun _ => cert_1_18
  · exact fun _ => cert_1_19
private theorem cert_2_1 : freeFast 55 7 3 11 14 14=false := by
  decide +kernel
private theorem cert_2_3 : freeFast 55 7 5 41 44 44=false := by
  decide +kernel
private theorem cert_2_4 : freeFast 55 7 6 81 84 84=false := by
  decide +kernel
private theorem cert_2_5 : freeFast 55 7 7 161 164 164=false := by
  decide +kernel
private theorem cert_2_6 : freeFast 55 7 8 321 324 324=false := by
  decide +kernel
private theorem cert_2_7 : freeFast 55 7 9 641 644 644=false := by
  decide +kernel
private theorem cert_2_8 : freeFast 55 7 10 1281 1284 1284=false := by
  decide +kernel
private theorem cert_2_9 : freeFast 55 7 11 2561 2564 2564=false := by
  decide +kernel
private theorem cert_2_10 : freeFast 55 7 12 5121 5124 5124=false := by
  decide +kernel
private theorem cert_2_11 : freeFast 55 7 13 10241 10244 10244=false := by
  decide +kernel
private theorem cert_2_12 : freeFast 55 7 14 20481 20484 20484=false := by
  decide +kernel
private theorem cert_2_13 : freeFast 55 7 15 40961 40964 40964=false := by
  decide +kernel
private theorem cert_2_14 : freeFast 55 7 16 81921 81924 81924=false := by
  decide +kernel
private theorem cert_2_15 : freeFast 55 7 17 163841 163844 163844=false := by
  decide +kernel
private theorem cert_2_16 : freeFast 55 7 18 327681 327684 327684=false := by
  decide +kernel
private theorem cert_2_17 : freeFast 55 7 19 655361 655364 655364=false := by
  decide +kernel
private theorem cert_2_18 : freeFast 55 7 20 1310721 1310724 1310724=false := by
  decide +kernel
private theorem cert_2 : freeFast 55 8 2 5 4 4=false := by
  apply cutFree _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact fun h => False.elim (Bool.noConfusion (show false=true from h))
  · exact fun _ => cert_2_1
  · exact fun h => False.elim (Bool.noConfusion (show false=true from h))
  · exact fun _ => cert_2_3
  · exact fun _ => cert_2_4
  · exact fun _ => cert_2_5
  · exact fun _ => cert_2_6
  · exact fun _ => cert_2_7
  · exact fun _ => cert_2_8
  · exact fun _ => cert_2_9
  · exact fun _ => cert_2_10
  · exact fun _ => cert_2_11
  · exact fun _ => cert_2_12
  · exact fun _ => cert_2_13
  · exact fun _ => cert_2_14
  · exact fun _ => cert_2_15
  · exact fun _ => cert_2_16
  · exact fun _ => cert_2_17
  · exact fun _ => cert_2_18
private theorem cert_3_1 : freeFast 55 7 4 19 26 30=false := by
  decide +kernel
private theorem cert_3_2 : freeFast 55 7 5 37 44 46=false := by
  decide +kernel
private theorem cert_3_4 : freeFast 55 7 7 145 152 152=false := by
  decide +kernel
private theorem cert_3_5 : freeFast 55 7 8 289 296 296=false := by
  decide +kernel
private theorem cert_3_6 : freeFast 55 7 9 577 584 584=false := by
  decide +kernel
private theorem cert_3_7 : freeFast 55 7 10 1153 1160 1160=false := by
  decide +kernel
private theorem cert_3_8 : freeFast 55 7 11 2305 2312 2312=false := by
  decide +kernel
private theorem cert_3_9 : freeFast 55 7 12 4609 4616 4616=false := by
  decide +kernel
private theorem cert_3_10 : freeFast 55 7 13 9217 9224 9224=false := by
  decide +kernel
private theorem cert_3_11 : freeFast 55 7 14 18433 18440 18440=false := by
  decide +kernel
private theorem cert_3_12 : freeFast 55 7 15 36865 36872 36872=false := by
  decide +kernel
private theorem cert_3_13 : freeFast 55 7 16 73729 73736 73736=false := by
  decide +kernel
private theorem cert_3_14 : freeFast 55 7 17 147457 147464 147464=false := by
  decide +kernel
private theorem cert_3_15 : freeFast 55 7 18 294913 294920 294920=false := by
  decide +kernel
private theorem cert_3_16 : freeFast 55 7 19 589825 589832 589832=false := by
  decide +kernel
private theorem cert_3_17 : freeFast 55 7 20 1179649 1179656 1179656=false := by
  decide +kernel
private theorem cert_3 : freeFast 55 8 3 9 8 8=false := by
  apply cutFree _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact fun h => False.elim (Bool.noConfusion (show false=true from h))
  · exact fun _ => cert_3_1
  · exact fun _ => cert_3_2
  · exact fun h => False.elim (Bool.noConfusion (show false=true from h))
  · exact fun _ => cert_3_4
  · exact fun _ => cert_3_5
  · exact fun _ => cert_3_6
  · exact fun _ => cert_3_7
  · exact fun _ => cert_3_8
  · exact fun _ => cert_3_9
  · exact fun _ => cert_3_10
  · exact fun _ => cert_3_11
  · exact fun _ => cert_3_12
  · exact fun _ => cert_3_13
  · exact fun _ => cert_3_14
  · exact fun _ => cert_3_15
  · exact fun _ => cert_3_16
  · exact fun _ => cert_3_17
private theorem cert_4_1 : freeFast 55 7 5 35 50 58=false := by
  decide +kernel
private theorem cert_4_2 : freeFast 55 7 6 69 84 84=false := by
  decide +kernel
private theorem cert_4_3 : freeFast 55 7 7 137 152 154=false := by
  decide +kernel
private theorem cert_4_5 : freeFast 55 7 9 545 560 560=false := by
  decide +kernel
private theorem cert_4_6 : freeFast 55 7 10 1089 1104 1104=false := by
  decide +kernel
private theorem cert_4_7 : freeFast 55 7 11 2177 2192 2192=false := by
  decide +kernel
private theorem cert_4_8 : freeFast 55 7 12 4353 4368 4368=false := by
  decide +kernel
private theorem cert_4_9 : freeFast 55 7 13 8705 8720 8720=false := by
  decide +kernel
private theorem cert_4_10 : freeFast 55 7 14 17409 17424 17424=false := by
  decide +kernel
private theorem cert_4_11 : freeFast 55 7 15 34817 34832 34832=false := by
  decide +kernel
private theorem cert_4_12 : freeFast 55 7 16 69633 69648 69648=false := by
  decide +kernel
private theorem cert_4_13 : freeFast 55 7 17 139265 139280 139280=false := by
  decide +kernel
private theorem cert_4_14 : freeFast 55 7 18 278529 278544 278544=false := by
  decide +kernel
private theorem cert_4_15 : freeFast 55 7 19 557057 557072 557072=false := by
  decide +kernel
private theorem cert_4_16 : freeFast 55 7 20 1114113 1114128 1114128=false := by
  decide +kernel
private theorem cert_4 : freeFast 55 8 4 17 16 16=false := by
  apply cutFree _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact fun h => False.elim (Bool.noConfusion (show false=true from h))
  · exact fun _ => cert_4_1
  · exact fun _ => cert_4_2
  · exact fun _ => cert_4_3
  · exact fun h => False.elim (Bool.noConfusion (show false=true from h))
  · exact fun _ => cert_4_5
  · exact fun _ => cert_4_6
  · exact fun _ => cert_4_7
  · exact fun _ => cert_4_8
  · exact fun _ => cert_4_9
  · exact fun _ => cert_4_10
  · exact fun _ => cert_4_11
  · exact fun _ => cert_4_12
  · exact fun _ => cert_4_13
  · exact fun _ => cert_4_14
  · exact fun _ => cert_4_15
  · exact fun _ => cert_4_16
private theorem cert_5_1 : freeFast 55 7 6 67 98 114=false := by
  decide +kernel
private theorem cert_5_2 : freeFast 55 7 7 133 164 172=false := by
  decide +kernel
private theorem cert_5_3 : freeFast 55 7 8 265 296 300=false := by
  decide +kernel
private theorem cert_5_4 : freeFast 55 7 9 529 560 562=false := by
  decide +kernel
private theorem cert_5_6 : freeFast 55 7 11 2113 2144 2144=false := by
  decide +kernel
private theorem cert_5_7 : freeFast 55 7 12 4225 4256 4256=false := by
  decide +kernel
private theorem cert_5_8 : freeFast 55 7 13 8449 8480 8480=false := by
  decide +kernel
private theorem cert_5_9 : freeFast 55 7 14 16897 16928 16928=false := by
  decide +kernel
private theorem cert_5_10 : freeFast 55 7 15 33793 33824 33824=false := by
  decide +kernel
private theorem cert_5_11 : freeFast 55 7 16 67585 67616 67616=false := by
  decide +kernel
private theorem cert_5_12 : freeFast 55 7 17 135169 135200 135200=false := by
  decide +kernel
private theorem cert_5_13 : freeFast 55 7 18 270337 270368 270368=false := by
  decide +kernel
private theorem cert_5_14 : freeFast 55 7 19 540673 540704 540704=false := by
  decide +kernel
private theorem cert_5_15 : freeFast 55 7 20 1081345 1081376 1081376=false := by
  decide +kernel
private theorem cert_5 : freeFast 55 8 5 33 32 32=false := by
  apply cutFree _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact fun h => False.elim (Bool.noConfusion (show false=true from h))
  · exact fun _ => cert_5_1
  · exact fun _ => cert_5_2
  · exact fun _ => cert_5_3
  · exact fun _ => cert_5_4
  · exact fun h => False.elim (Bool.noConfusion (show false=true from h))
  · exact fun _ => cert_5_6
  · exact fun _ => cert_5_7
  · exact fun _ => cert_5_8
  · exact fun _ => cert_5_9
  · exact fun _ => cert_5_10
  · exact fun _ => cert_5_11
  · exact fun _ => cert_5_12
  · exact fun _ => cert_5_13
  · exact fun _ => cert_5_14
  · exact fun _ => cert_5_15
private theorem cert_6_1 : freeFast 55 7 7 131 194 226=false := by
  decide +kernel
private theorem cert_6_2 : freeFast 55 7 8 261 324 340=false := by
  decide +kernel
private theorem cert_6_3 : freeFast 55 7 9 521 584 584=false := by
  decide +kernel
private theorem cert_6_4 : freeFast 55 7 10 1041 1104 1108=false := by
  decide +kernel
private theorem cert_6_5 : freeFast 55 7 11 2081 2144 2146=false := by
  decide +kernel
private theorem cert_6_7 : freeFast 55 7 13 8321 8384 8384=false := by
  decide +kernel
private theorem cert_6_8 : freeFast 55 7 14 16641 16704 16704=false := by
  decide +kernel
private theorem cert_6_9 : freeFast 55 7 15 33281 33344 33344=false := by
  decide +kernel
private theorem cert_6_10 : freeFast 55 7 16 66561 66624 66624=false := by
  decide +kernel
private theorem cert_6_11 : freeFast 55 7 17 133121 133184 133184=false := by
  decide +kernel
private theorem cert_6_12 : freeFast 55 7 18 266241 266304 266304=false := by
  decide +kernel
private theorem cert_6_13 : freeFast 55 7 19 532481 532544 532544=false := by
  decide +kernel
private theorem cert_6_14 : freeFast 55 7 20 1064961 1065024 1065024=false := by
  decide +kernel
private theorem cert_6 : freeFast 55 8 6 65 64 64=false := by
  apply cutFree _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact fun h => False.elim (Bool.noConfusion (show false=true from h))
  · exact fun _ => cert_6_1
  · exact fun _ => cert_6_2
  · exact fun _ => cert_6_3
  · exact fun _ => cert_6_4
  · exact fun _ => cert_6_5
  · exact fun h => False.elim (Bool.noConfusion (show false=true from h))
  · exact fun _ => cert_6_7
  · exact fun _ => cert_6_8
  · exact fun _ => cert_6_9
  · exact fun _ => cert_6_10
  · exact fun _ => cert_6_11
  · exact fun _ => cert_6_12
  · exact fun _ => cert_6_13
  · exact fun _ => cert_6_14
private theorem cert_7_1 : freeFast 55 7 8 259 386 450=false := by
  decide +kernel
private theorem cert_7_2 : freeFast 55 7 9 517 644 676=false := by
  decide +kernel
private theorem cert_7_3 : freeFast 55 7 10 1033 1160 1176=false := by
  decide +kernel
private theorem cert_7_4 : freeFast 55 7 11 2065 2192 2200=false := by
  decide +kernel
private theorem cert_7_5 : freeFast 55 7 12 4129 4256 4260=false := by
  decide +kernel
private theorem cert_7_6 : freeFast 55 7 13 8257 8384 8386=false := by
  decide +kernel
private theorem cert_7_8 : freeFast 55 7 15 33025 33152 33152=false := by
  decide +kernel
private theorem cert_7_9 : freeFast 55 7 16 66049 66176 66176=false := by
  decide +kernel
private theorem cert_7_10 : freeFast 55 7 17 132097 132224 132224=false := by
  decide +kernel
private theorem cert_7_11 : freeFast 55 7 18 264193 264320 264320=false := by
  decide +kernel
private theorem cert_7_12 : freeFast 55 7 19 528385 528512 528512=false := by
  decide +kernel
private theorem cert_7_13 : freeFast 55 7 20 1056769 1056896 1056896=false := by
  decide +kernel
private theorem cert_7 : freeFast 55 8 7 129 128 128=false := by
  apply cutFree _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact fun h => False.elim (Bool.noConfusion (show false=true from h))
  · exact fun _ => cert_7_1
  · exact fun _ => cert_7_2
  · exact fun _ => cert_7_3
  · exact fun _ => cert_7_4
  · exact fun _ => cert_7_5
  · exact fun _ => cert_7_6
  · exact fun h => False.elim (Bool.noConfusion (show false=true from h))
  · exact fun _ => cert_7_8
  · exact fun _ => cert_7_9
  · exact fun _ => cert_7_10
  · exact fun _ => cert_7_11
  · exact fun _ => cert_7_12
  · exact fun _ => cert_7_13
private theorem cert_8_1 : freeFast 55 7 9 515 770 898=false := by
  decide +kernel
private theorem cert_8_2 : freeFast 55 7 10 1029 1284 1348=false := by
  decide +kernel
private theorem cert_8_3 : freeFast 55 7 11 2057 2312 2344=false := by
  decide +kernel
private theorem cert_8_4 : freeFast 55 7 12 4113 4368 4368=false := by
  decide +kernel
private theorem cert_8_5 : freeFast 55 7 13 8225 8480 8488=false := by
  decide +kernel
private theorem cert_8_6 : freeFast 55 7 14 16449 16704 16708=false := by
  decide +kernel
private theorem cert_8_7 : freeFast 55 7 15 32897 33152 33154=false := by
  decide +kernel
private theorem cert_8_9 : freeFast 55 7 17 131585 131840 131840=false := by
  decide +kernel
private theorem cert_8_10 : freeFast 55 7 18 263169 263424 263424=false := by
  decide +kernel
private theorem cert_8_11 : freeFast 55 7 19 526337 526592 526592=false := by
  decide +kernel
private theorem cert_8_12 : freeFast 55 7 20 1052673 1052928 1052928=false := by
  decide +kernel
private theorem cert_8 : freeFast 55 8 8 257 256 256=false := by
  apply cutFree _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact fun h => False.elim (Bool.noConfusion (show false=true from h))
  · exact fun _ => cert_8_1
  · exact fun _ => cert_8_2
  · exact fun _ => cert_8_3
  · exact fun _ => cert_8_4
  · exact fun _ => cert_8_5
  · exact fun _ => cert_8_6
  · exact fun _ => cert_8_7
  · exact fun h => False.elim (Bool.noConfusion (show false=true from h))
  · exact fun _ => cert_8_9
  · exact fun _ => cert_8_10
  · exact fun _ => cert_8_11
  · exact fun _ => cert_8_12
private theorem cert_9_1 : freeFast 55 7 10 1027 1538 1794=false := by
  decide +kernel
private theorem cert_9_2 : freeFast 55 7 11 2053 2564 2692=false := by
  decide +kernel
private theorem cert_9_3 : freeFast 55 7 12 4105 4616 4680=false := by
  decide +kernel
private theorem cert_9_4 : freeFast 55 7 13 8209 8720 8752=false := by
  decide +kernel
private theorem cert_9_5 : freeFast 55 7 14 16417 16928 16944=false := by
  decide +kernel
private theorem cert_9_6 : freeFast 55 7 15 32833 33344 33352=false := by
  decide +kernel
private theorem cert_9_7 : freeFast 55 7 16 65665 66176 66180=false := by
  decide +kernel
private theorem cert_9_8 : freeFast 55 7 17 131329 131840 131842=false := by
  decide +kernel
private theorem cert_9_10 : freeFast 55 7 19 525313 525824 525824=false := by
  decide +kernel
private theorem cert_9_11 : freeFast 55 7 20 1050625 1051136 1051136=false := by
  decide +kernel
private theorem cert_9 : freeFast 55 8 9 513 512 512=false := by
  apply cutFree _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact fun h => False.elim (Bool.noConfusion (show false=true from h))
  · exact fun _ => cert_9_1
  · exact fun _ => cert_9_2
  · exact fun _ => cert_9_3
  · exact fun _ => cert_9_4
  · exact fun _ => cert_9_5
  · exact fun _ => cert_9_6
  · exact fun _ => cert_9_7
  · exact fun _ => cert_9_8
  · exact fun h => False.elim (Bool.noConfusion (show false=true from h))
  · exact fun _ => cert_9_10
  · exact fun _ => cert_9_11
private theorem cert_10_1 : freeFast 55 7 11 2051 3074 3586=false := by
  decide +kernel
private theorem cert_10_2 : freeFast 55 7 12 4101 5124 5380=false := by
  decide +kernel
private theorem cert_10_3 : freeFast 55 7 13 8201 9224 9352=false := by
  decide +kernel
private theorem cert_10_4 : freeFast 55 7 14 16401 17424 17488=false := by
  decide +kernel
private theorem cert_10_5 : freeFast 55 7 15 32801 33824 33824=false := by
  decide +kernel
private theorem cert_10_6 : freeFast 55 7 16 65601 66624 66640=false := by
  decide +kernel
private theorem cert_10_7 : freeFast 55 7 17 131201 132224 132232=false := by
  decide +kernel
private theorem cert_10_8 : freeFast 55 7 18 262401 263424 263428=false := by
  decide +kernel
private theorem cert_10_9 : freeFast 55 7 19 524801 525824 525826=false := by
  decide +kernel
private theorem cert_10 : freeFast 55 8 10 1025 1024 1024=false := by
  apply cutFree _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact fun h => False.elim (Bool.noConfusion (show false=true from h))
  · exact fun _ => cert_10_1
  · exact fun _ => cert_10_2
  · exact fun _ => cert_10_3
  · exact fun _ => cert_10_4
  · exact fun _ => cert_10_5
  · exact fun _ => cert_10_6
  · exact fun _ => cert_10_7
  · exact fun _ => cert_10_8
  · exact fun _ => cert_10_9
  · exact fun h => False.elim (Bool.noConfusion (show false=true from h))
private theorem cert_11_1 : freeFast 55 7 12 4099 6146 7170=false := by
  decide +kernel
private theorem cert_11_2 : freeFast 55 7 13 8197 10244 10756=false := by
  decide +kernel
private theorem cert_11_3 : freeFast 55 7 14 16393 18440 18696=false := by
  decide +kernel
private theorem cert_11_4 : freeFast 55 7 15 32785 34832 34960=false := by
  decide +kernel
private theorem cert_11_5 : freeFast 55 7 16 65569 67616 67680=false := by
  decide +kernel
private theorem cert_11_6 : freeFast 55 7 17 131137 133184 133216=false := by
  decide +kernel
private theorem cert_11_7 : freeFast 55 7 18 262273 264320 264336=false := by
  decide +kernel
private theorem cert_11_8 : freeFast 55 7 19 524545 526592 526600=false := by
  decide +kernel
private theorem cert_11_9 : freeFast 55 7 20 1049089 1051136 1051140=false := by
  decide +kernel
private theorem cert_11 : freeFast 55 8 11 2049 2048 2048=false := by
  apply cutFree _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact fun h => False.elim (Bool.noConfusion (show false=true from h))
  · exact fun _ => cert_11_1
  · exact fun _ => cert_11_2
  · exact fun _ => cert_11_3
  · exact fun _ => cert_11_4
  · exact fun _ => cert_11_5
  · exact fun _ => cert_11_6
  · exact fun _ => cert_11_7
  · exact fun _ => cert_11_8
  · exact fun _ => cert_11_9
private theorem cert_12_1 : freeFast 55 7 13 8195 12290 14338=false := by
  decide +kernel
private theorem cert_12_2 : freeFast 55 7 14 16389 20484 21508=false := by
  decide +kernel
private theorem cert_12_3 : freeFast 55 7 15 32777 36872 37384=false := by
  decide +kernel
private theorem cert_12_4 : freeFast 55 7 16 65553 69648 69904=false := by
  decide +kernel
private theorem cert_12_5 : freeFast 55 7 17 131105 135200 135328=false := by
  decide +kernel
private theorem cert_12_6 : freeFast 55 7 18 262209 266304 266304=false := by
  decide +kernel
private theorem cert_12_7 : freeFast 55 7 19 524417 528512 528544=false := by
  decide +kernel
private theorem cert_12_8 : freeFast 55 7 20 1048833 1052928 1052944=false := by
  decide +kernel
private theorem cert_12 : freeFast 55 8 12 4097 4096 4096=false := by
  apply cutFree _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact fun h => False.elim (Bool.noConfusion (show false=true from h))
  · exact fun _ => cert_12_1
  · exact fun _ => cert_12_2
  · exact fun _ => cert_12_3
  · exact fun _ => cert_12_4
  · exact fun _ => cert_12_5
  · exact fun _ => cert_12_6
  · exact fun _ => cert_12_7
  · exact fun _ => cert_12_8
private theorem cert_13_1 : freeFast 55 7 14 16387 24578 28674=false := by
  decide +kernel
private theorem cert_13_2 : freeFast 55 7 15 32773 40964 43012=false := by
  decide +kernel
private theorem cert_13_3 : freeFast 55 7 16 65545 73736 74760=false := by
  decide +kernel
private theorem cert_13_4 : freeFast 55 7 17 131089 139280 139792=false := by
  decide +kernel
private theorem cert_13_5 : freeFast 55 7 18 262177 270368 270624=false := by
  decide +kernel
private theorem cert_13_6 : freeFast 55 7 19 524353 532544 532672=false := by
  decide +kernel
private theorem cert_13_7 : freeFast 55 7 20 1048705 1056896 1056960=false := by
  decide +kernel
private theorem cert_13 : freeFast 55 8 13 8193 8192 8192=false := by
  apply cutFree _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact fun h => False.elim (Bool.noConfusion (show false=true from h))
  · exact fun _ => cert_13_1
  · exact fun _ => cert_13_2
  · exact fun _ => cert_13_3
  · exact fun _ => cert_13_4
  · exact fun _ => cert_13_5
  · exact fun _ => cert_13_6
  · exact fun _ => cert_13_7
private theorem cert_14_1 : freeFast 55 7 15 32771 49154 57346=false := by
  decide +kernel
private theorem cert_14_2 : freeFast 55 7 16 65541 81924 86020=false := by
  decide +kernel
private theorem cert_14_3 : freeFast 55 7 17 131081 147464 149512=false := by
  decide +kernel
private theorem cert_14_4 : freeFast 55 7 18 262161 278544 279568=false := by
  decide +kernel
private theorem cert_14_5 : freeFast 55 7 19 524321 540704 541216=false := by
  decide +kernel
private theorem cert_14_6 : freeFast 55 7 20 1048641 1065024 1065280=false := by
  decide +kernel
private theorem cert_14 : freeFast 55 8 14 16385 16384 16384=false := by
  apply cutFree _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact fun h => False.elim (Bool.noConfusion (show false=true from h))
  · exact fun _ => cert_14_1
  · exact fun _ => cert_14_2
  · exact fun _ => cert_14_3
  · exact fun _ => cert_14_4
  · exact fun _ => cert_14_5
  · exact fun _ => cert_14_6
private theorem cert_15_1 : freeFast 55 7 16 65539 98306 114690=false := by
  decide +kernel
private theorem cert_15_2 : freeFast 55 7 17 131077 163844 172036=false := by
  decide +kernel
private theorem cert_15_3 : freeFast 55 7 18 262153 294920 299016=false := by
  decide +kernel
private theorem cert_15_4 : freeFast 55 7 19 524305 557072 559120=false := by
  decide +kernel
private theorem cert_15_5 : freeFast 55 7 20 1048609 1081376 1082400=false := by
  decide +kernel
private theorem cert_15 : freeFast 55 8 15 32769 32768 32768=false := by
  apply cutFree _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact fun h => False.elim (Bool.noConfusion (show false=true from h))
  · exact fun _ => cert_15_1
  · exact fun _ => cert_15_2
  · exact fun _ => cert_15_3
  · exact fun _ => cert_15_4
  · exact fun _ => cert_15_5
private theorem cert_16_1 : freeFast 55 7 17 131075 196610 229378=false := by
  decide +kernel
private theorem cert_16_2 : freeFast 55 7 18 262149 327684 344068=false := by
  decide +kernel
private theorem cert_16_3 : freeFast 55 7 19 524297 589832 598024=false := by
  decide +kernel
private theorem cert_16_4 : freeFast 55 7 20 1048593 1114128 1118224=false := by
  decide +kernel
private theorem cert_16 : freeFast 55 8 16 65537 65536 65536=false := by
  apply cutFree _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact fun h => False.elim (Bool.noConfusion (show false=true from h))
  · exact fun _ => cert_16_1
  · exact fun _ => cert_16_2
  · exact fun _ => cert_16_3
  · exact fun _ => cert_16_4
private theorem cert_17_1 : freeFast 55 7 18 262147 393218 458754=false := by
  decide +kernel
private theorem cert_17_2 : freeFast 55 7 19 524293 655364 688132=false := by
  decide +kernel
private theorem cert_17_3 : freeFast 55 7 20 1048585 1179656 1196040=false := by
  decide +kernel
private theorem cert_17 : freeFast 55 8 17 131073 131072 131072=false := by
  apply cutFree _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact fun h => False.elim (Bool.noConfusion (show false=true from h))
  · exact fun _ => cert_17_1
  · exact fun _ => cert_17_2
  · exact fun _ => cert_17_3
private theorem cert_18_1 : freeFast 55 7 19 524291 786434 917506=false := by
  decide +kernel
private theorem cert_18_2 : freeFast 55 7 20 1048581 1310724 1376260=false := by
  decide +kernel
private theorem cert_18 : freeFast 55 8 18 262145 262144 262144=false := by
  apply cutFree _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact fun h => False.elim (Bool.noConfusion (show false=true from h))
  · exact fun _ => cert_18_1
  · exact fun _ => cert_18_2
private theorem cert_19_1 : freeFast 55 7 20 1048579 1572866 1835010=false := by
  decide +kernel
private theorem cert_19 : freeFast 55 8 19 524289 524288 524288=false := by
  apply cutFree _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact fun h => False.elim (Bool.noConfusion (show false=true from h))
  · exact fun _ => cert_19_1
private theorem cert_20 : freeFast 55 8 20 1048577 1048576 1048576=false := by
  apply cutFree _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact fun h => False.elim (Bool.noConfusion (show false=true from h))
private theorem cert : freeFast 55 9 0 1 0 0=false := by
  apply cutFree _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact fun h => False.elim (Bool.noConfusion (show false=true from h))
  · exact fun _ => cert_1
  · exact fun _ => cert_2
  · exact fun _ => cert_3
  · exact fun _ => cert_4
  · exact fun _ => cert_5
  · exact fun _ => cert_6
  · exact fun _ => cert_7
  · exact fun _ => cert_8
  · exact fun _ => cert_9
  · exact fun _ => cert_10
  · exact fun _ => cert_11
  · exact fun _ => cert_12
  · exact fun _ => cert_13
  · exact fun _ => cert_14
  · exact fun _ => cert_15
  · exact fun _ => cert_16
  · exact fun _ => cert_17
  · exact fun _ => cert_18
  · exact fun _ => cert_19
  · exact fun _ => cert_20
end RulerCertificate
theorem Bounds.golomb_10 : Bounds.golomb_10.Statement := RulerCertificate.boundFree 10 55 (by decide) RulerCertificate.cert
