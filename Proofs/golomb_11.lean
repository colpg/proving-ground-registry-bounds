import Bounds.Statements
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open LeapsInBounds.Golomb
namespace G11
/-! `bitScan`, `scanYes`, `scanWitness` are taken from the accepted answer `Proofs/golomb_10.lean`
of this goal (same repository, Apache-2.0). Everything else is new. -/
def bitScan (f : Nat → Bool) : Nat → Nat → Bool
  | 0,_ => false
  | k+1,m => if m=0 then false else
    let p := m.log2
    f p || bitScan f k (m%2^p)
theorem scanYes (f : Nat → Bool) (k m i : Nat) (small : m < 2^k)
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
theorem scanWitness (f : Nat → Bool) (k m : Nat) (yes:bitScan f k m=true) :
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

/-- Number of set bits among bits 0..74 (five residue classes mod 5, each summed by `% 31`). -/
def pc (z : Nat) : Nat :=
  Nat.add (Nat.mod (Nat.land z (nat_lit 1218675221385714893857)) (nat_lit 31))
   (Nat.add (Nat.mod (Nat.land (Nat.shiftRight z (nat_lit 1)) (nat_lit 1218675221385714893857)) (nat_lit 31))
    (Nat.add (Nat.mod (Nat.land (Nat.shiftRight z (nat_lit 2)) (nat_lit 1218675221385714893857)) (nat_lit 31))
     (Nat.add (Nat.mod (Nat.land (Nat.shiftRight z (nat_lit 3)) (nat_lit 1218675221385714893857)) (nat_lit 31))
      (Nat.mod (Nat.land (Nat.shiftRight z (nat_lit 4)) (nat_lit 1218675221385714893857)) (nat_lit 31)))))

theorem pc_eq (z : Nat) : pc z = (z &&& 1218675221385714893857) % 31 + ((z >>> 1 &&& 1218675221385714893857) % 31
    + ((z >>> 2 &&& 1218675221385714893857) % 31 + ((z >>> 3 &&& 1218675221385714893857) % 31
    + (z >>> 4 &&& 1218675221385714893857) % 31))) := rfl

/-- One candidate step `e` from the state `q r u b` (proof-side form). -/
def child (g : Nat → Nat → Nat → Nat → Bool) (need wm q r u b e : Nat) : Bool :=
  decide (need ≤ pc ((wm >>> (q+e) ||| (u ||| r <<< e)) ^^^ (u ||| r <<< e))) &&
    g (q+e) (r <<< e ||| 1) (u ||| (r <<< e ||| 1)) (u ||| (r <<< e ||| 1) ||| b >>> e)

inductive Lv where
  | nil
  | cons (lim msk need wm : Nat) (tl : Lv)

noncomputable def k6 (g : Nat → Nat → Nat → Nat → Bool) (rest : Bool) (q e r2 u2 b2 : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun q2 _ => Bool.rec (motive := fun _ => Bool) rest true (g q2 r2 u2 b2)) (Nat.add (Nat.add q e) (nat_lit 1))
noncomputable def k5 (g : Nat → Nat → Nat → Nat → Bool) (rest : Bool) (q b e r2 u2 : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun b2 _ => k6 g rest q e r2 u2 b2)
    (Nat.add (Nat.lor u2 (Nat.shiftRight b e)) (nat_lit 1))
noncomputable def k4 (g : Nat → Nat → Nat → Nat → Bool) (rest : Bool) (q u b e r2 : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun u2 _ => k5 g rest q b e r2 u2) (Nat.add (Nat.lor u r2) (nat_lit 1))
noncomputable def k3 (g : Nat → Nat → Nat → Nat → Bool) (rest : Bool) (q r u b e : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun r2 _ => k4 g rest q u b e r2)
    (Nat.add (Nat.lor (Nat.shiftLeft r e) (nat_lit 1)) (nat_lit 1))
noncomputable def k2 (g : Nat → Nat → Nat → Nat → Bool) (rest : Bool) (need wm q r u b e : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k3 g rest q r u b e) (fun _ _ => rest)
    (Nat.sub need (pc (Nat.xor (Nat.lor (Nat.shiftRight wm (Nat.add q e)) (Nat.lor u (Nat.shiftLeft r e)))
                               (Nat.lor u (Nat.shiftLeft r e)))))
noncomputable def k1 (g : Nat → Nat → Nat → Nat → Bool) (ih : Nat → Bool) (need wm q r u b m1 : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun e _ => k2 g (ih (Nat.mod (Nat.add m1 (nat_lit 1)) (Nat.pow (nat_lit 2) e))) need wm q r u b e)
    (Nat.add (Nat.log2 (Nat.add m1 (nat_lit 1))) (nat_lit 1))
noncomputable def scanK (g : Nat → Nat → Nat → Nat → Bool) (need wm q r u b : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => false)
    (fun _ ih m => Nat.rec (motive := fun _ => Bool) false (fun m1 _ => k1 g ih need wm q r u b m1) m)
noncomputable def nodeK : Lv → Nat → Nat → Nat → Nat → Bool :=
  Lv.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool) (fun _ _ _ _ => true)
    (fun lim msk need wm _ ih q r u b =>
      scanK ih need wm q r u b lim (Nat.xor (Nat.lor (Nat.shiftRight msk q) b) b))

theorem force (f : Nat → Bool) (x : Nat) :
    (Nat.rec (motive := fun _ => Bool) true (fun y _ => f y) (Nat.add x (nat_lit 1)) : Bool) = f x := rfl

theorem brec' (X G : Bool) (n m : Nat) :
    (Nat.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) X true G) (fun _ _ => X) (n - m) : Bool)
      = ((decide (n ≤ m) && G) || X) := by
  by_cases h : n ≤ m
  · have e : n - m = 0 := Nat.sub_eq_zero_of_le h
    rw [e]
    cases G <;> simp [h]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show n - m ≠ 0 by omega)
    rw [hk]
    simp [h]

theorem scanK_succ (g : Nat → Nat → Nat → Nat → Bool) (need wm q r u b k m1 : Nat) :
    scanK g need wm q r u b (k+1) (m1+1) =
      (child g need wm q r u b (m1+1).log2 || scanK g need wm q r u b k ((m1+1) % 2^(m1+1).log2)) :=
  brec' _ _ _ _

theorem scanK_eq (g : Nat → Nat → Nat → Nat → Bool) (need wm q r u b : Nat) :
    ∀ k m, scanK g need wm q r u b k m = bitScan (child g need wm q r u b) k m := by
  intro k
  induction k with
  | zero => intro m; rfl
  | succ k ih =>
    intro m
    cases m with
    | zero => rfl
    | succ m1 =>
      rw [scanK_succ, ih, bitScan, if_neg (Nat.succ_ne_zero m1)]

theorem nodeK_nil (q r u b : Nat) : nodeK Lv.nil q r u b = true := rfl
theorem nodeK_cons (lim msk need wm : Nat) (tl : Lv) (q r u b : Nat) :
    nodeK (Lv.cons lim msk need wm tl) q r u b =
      bitScan (child (nodeK tl) need wm q r u b) lim ((msk >>> q ||| b) ^^^ b) :=
  scanK_eq _ _ _ _ _ _ _ _ _

example : nodeK (Lv.cons 4 15 0 15 (Lv.cons 4 15 0 15 Lv.nil)) 0 1 1 1 = true := by decide +kernel
example : nodeK (Lv.cons 3 7 0 7 (Lv.cons 3 7 0 7 (Lv.cons 3 7 0 7 Lv.nil))) 0 1 1 1 = false := by decide +kernel

/-! ### Rulers and the search invariant -/

def tri : Nat → Nat
  | 0 => 0
  | k+1 => tri k + (k+1)

structure Ruler (N L : Nat) (p : Nat → Nat) : Prop where
  zero : p 0 = 0
  inc : ∀ i j, i < j → j < N → p i < p j
  top : p (N-1) < L
  uniq : ∀ a b c d, a < b → b < N → c < d → d < N → p b - p a = p d - p c → a = c ∧ b = d

theorem Ruler.mono {N L : Nat} {p : Nat → Nat} (h : Ruler N L p) (i j : Nat) (hij : i ≤ j) (hj : j < N) :
    p i ≤ p j := by
  rcases Nat.eq_or_lt_of_le hij with e | l
  · subst e; exact Nat.le_refl _
  · exact Nat.le_of_lt (h.inc i j l hj)

theorem Ruler.lt_L {N L : Nat} {p : Nat → Nat} (h : Ruler N L p) (j : Nat) (hj : j < N) : p j < L := by
  have h1 := h.mono j (N-1) (by omega) (by omega)
  have h2 := h.top
  omega

structure Inv (p : Nat → Nat) (i q r u b : Nat) : Prop where
  hq : q = p i
  hr : ∀ t, r.testBit t = true → ∃ k, k ≤ i ∧ p i - p k = t
  hu : ∀ t, u.testBit t = true → t = 0 ∨ ∃ a c, a < c ∧ c ≤ i ∧ p c - p a = t
  hb : ∀ d, b.testBit d = true → ∃ t, r.testBit t = true ∧ u.testBit (t+d) = true

theorem Inv.init (p : Nat → Nat) (z : p 0 = 0) : Inv p 0 0 1 1 1 where
  hq := z.symm
  hr := by
    intro t ht
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at ht
    exact ⟨0, Nat.le_refl 0, by omega⟩
  hu := by
    intro t ht
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at ht
    exact Or.inl ht
  hb := by
    intro d hd
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hd
    subst hd
    exact ⟨0, by decide, by decide⟩

theorem Inv.step {N L : Nat} {p : Nat → Nat} (R : Ruler N L p) {i q r u b : Nat} (I : Inv p i q r u b)
    (hi : i+1 < N) (e : Nat) (he : p i + e = p (i+1)) :
    Inv p (i+1) (q+e) (r <<< e ||| 1) (u ||| (r <<< e ||| 1)) (u ||| (r <<< e ||| 1) ||| b >>> e) := by
  have hq' : q + e = p (i+1) := by rw [I.hq]; exact he
  have hr' : ∀ t, (r <<< e ||| 1).testBit t = true → ∃ k, k ≤ i+1 ∧ p (i+1) - p k = t := by
    intro t ht
    rw [Nat.testBit_or, Bool.or_eq_true] at ht
    rcases ht with ht | ht
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at ht
      obtain ⟨hte, hrt⟩ := ht
      obtain ⟨k, hk, hpk⟩ := I.hr (t - e) hrt
      have m := R.mono k i hk (by omega)
      exact ⟨k, by omega, by omega⟩
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at ht
      exact ⟨i+1, Nat.le_refl _, by omega⟩
  have hu' : ∀ t, (u ||| (r <<< e ||| 1)).testBit t = true →
      t = 0 ∨ ∃ a c, a < c ∧ c ≤ i+1 ∧ p c - p a = t := by
    intro t ht
    rw [Nat.testBit_or, Bool.or_eq_true] at ht
    rcases ht with ht | ht
    · rcases I.hu t ht with z | ⟨a, c, hac, hc, hpc⟩
      · exact Or.inl z
      · exact Or.inr ⟨a, c, hac, by omega, hpc⟩
    · obtain ⟨k, hk, hpk⟩ := hr' t ht
      rcases Nat.eq_or_lt_of_le hk with ek | lk
      · subst ek
        exact Or.inl (by omega)
      · exact Or.inr ⟨k, i+1, lk, Nat.le_refl _, hpk⟩
  have hb' : ∀ d, (u ||| (r <<< e ||| 1) ||| b >>> e).testBit d = true →
      ∃ t, (r <<< e ||| 1).testBit t = true ∧ (u ||| (r <<< e ||| 1)).testBit (t+d) = true := by
    intro d hd
    rw [Nat.testBit_or, Bool.or_eq_true] at hd
    rcases hd with hd | hd
    · refine ⟨0, ?_, ?_⟩
      · rw [Nat.testBit_or, Bool.or_eq_true]
        exact Or.inr (by decide)
      · rw [Nat.zero_add]
        exact hd
    · rw [Nat.testBit_shiftRight] at hd
      obtain ⟨t, ht, hut⟩ := I.hb (e+d) hd
      refine ⟨t+e, ?_, ?_⟩
      · rw [Nat.testBit_or, Bool.or_eq_true]
        refine Or.inl ?_
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega, by rw [Nat.add_sub_cancel]; exact ht⟩
      · rw [Nat.testBit_or, Bool.or_eq_true]
        refine Or.inl ?_
        have e3 : t + e + d = t + (e + d) := by omega
        rw [e3]
        exact hut
  exact ⟨hq', hr', hu', hb'⟩

theorem Inv.free {N L : Nat} {p : Nat → Nat} (R : Ruler N L p) {i q r u b : Nat} (I : Inv p i q r u b)
    (hi : i+1 < N) (e : Nat) (he : p i + e = p (i+1)) : b.testBit e = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨t, ht, hu⟩ := I.hb e h
  obtain ⟨k, hk, hpk⟩ := I.hr t ht
  have m := R.mono k i hk (by omega)
  have lt := R.inc i (i+1) (by omega) hi
  rcases I.hu (t+e) hu with z | ⟨a, c, hac, hc, hpc⟩
  · omega
  · have := R.uniq k (i+1) a c (by omega) hi hac (by omega) (by omega)
    omega

theorem dead {c : Bool} {P : Prop} (h : c = false) : c = true → P :=
  fun h2 => absurd (h.symm.trans h2) Bool.false_ne_true

/-- A node is refuted once every child that passes both tests is refuted. -/
theorem cut (lim msk need wm : Nat) (tl : Lv) (q r u b : Nat) (hm : msk < 2^lim)
    (parts : ∀ d : Fin (lim - q), ((msk >>> q ||| b) ^^^ b).testBit d.val = true →
      decide (need ≤ pc ((wm >>> (q+d.val) ||| (u ||| r <<< d.val)) ^^^ (u ||| r <<< d.val))) = true →
      nodeK tl (q+d.val) (r <<< d.val ||| 1) (u ||| (r <<< d.val ||| 1))
        (u ||| (r <<< d.val ||| 1) ||| b >>> d.val) = false) :
    nodeK (Lv.cons lim msk need wm tl) q r u b = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  rw [nodeK_cons] at yes
  obtain ⟨d, bit, ok⟩ := scanWitness _ _ _ yes
  have hd : d < lim - q := by
    by_contra! large
    rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight] at bit
    have low : msk < 2^(q+d) := Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow low] at bit
    simp at bit
  have ok' : (decide (need ≤ pc ((wm >>> (q+d) ||| (u ||| r <<< d)) ^^^ (u ||| r <<< d))) &&
      nodeK tl (q+d) (r <<< d ||| 1) (u ||| (r <<< d ||| 1)) (u ||| (r <<< d ||| 1) ||| b >>> d)) = true := ok
  rw [Bool.and_eq_true] at ok'
  have h3 : nodeK tl (q+d) (r <<< d ||| 1) (u ||| (r <<< d ||| 1)) (u ||| (r <<< d ||| 1) ||| b >>> d) = false :=
    parts ⟨d, hd⟩ bit ok'.1
  exact absurd (h3.symm.trans ok'.2) Bool.false_ne_true

/-! ### Popcount: `pc z` counts the set bits of `z` below 75 -/

def bs (z : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => bs z n + (z >>> n) % 2

theorem bit_one (z n : Nat) (h : z.testBit n = true) : (z >>> n) % 2 = 1 := by
  have e := Nat.toNat_testBit z n
  rw [h] at e
  rw [Nat.shiftRight_eq_div_pow]
  exact e.symm

theorem card_le_bs (z : Nat) : ∀ (n : Nat) (D : Finset Nat),
    (∀ t ∈ D, t < n ∧ z.testBit t = true) → D.card ≤ bs z n := by
  intro n
  induction n with
  | zero =>
    intro D h
    rcases Finset.eq_empty_or_nonempty D with h0 | ⟨t, ht⟩
    · simp [h0]
    · exact absurd (h t ht).1 (Nat.not_lt_zero t)
  | succ n ih =>
    intro D h
    by_cases hn : n ∈ D
    · have c := Finset.card_erase_add_one hn
      have i1 := ih (D.erase n) (by
        intro t ht
        have m := Finset.mem_erase.mp ht
        have hh := h t m.2
        have ne := m.1
        have lt := hh.1
        exact ⟨by omega, hh.2⟩)
      have b1 := bit_one z n (h n hn).2
      show D.card ≤ bs z n + (z >>> n) % 2
      omega
    · have i1 := ih D (by
        intro t ht
        have hh := h t ht
        have ne : t ≠ n := fun e => hn (e ▸ ht)
        have lt := hh.1
        exact ⟨by omega, hh.2⟩)
      show D.card ≤ bs z n + (z >>> n) % 2
      omega

theorem peel (y M : Nat) (hM : M % 32 = 1) : y &&& M = 32 * (y >>> 5 &&& M >>> 5) + y % 2 := by
  have h1 : (y &&& M) / 32 = y >>> 5 &&& M >>> 5 :=
    (Nat.shiftRight_eq_div_pow (y &&& M) 5).symm.trans Nat.shiftRight_and_distrib
  have h2 : (y &&& M) % 32 = y % 2 := by
    have a := @Nat.and_mod_two_pow y M 5
    have b : (2:Nat)^5 = 32 := by decide
    rw [b, hM, Nat.and_one_is_mod] at a
    omega
  have h3 := Nat.div_add_mod (y &&& M) 32
  rw [h1, h2] at h3
  exact h3.symm

def ones : Nat → Nat
  | 0 => 0
  | k+1 => 32 * ones k + 1

def dsum (z : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, i => (z >>> i) % 2 + dsum z k (i+5)

theorem dsum_le (z : Nat) : ∀ k i, dsum z k i ≤ k := by
  intro k
  induction k with
  | zero => intro i; exact Nat.le_refl _
  | succ k ih =>
    intro i
    have := ih (i+5)
    show (z >>> i) % 2 + dsum z k (i+5) ≤ k + 1
    omega

theorem cls (z : Nat) : ∀ k i, k ≤ 30 → (z >>> i &&& ones k) % 31 = dsum z k i := by
  intro k
  induction k with
  | zero =>
    intro i _
    exact congrArg (fun x => x % 31) (Nat.and_zero (z >>> i))
  | succ k ih =>
    intro i hk
    have p := peel (z >>> i) (32 * ones k + 1) (by omega)
    have s1 : (32 * ones k + 1) >>> 5 = ones k := by
      rw [Nat.shiftRight_eq_div_pow]
      have b : (2:Nat)^5 = 32 := by decide
      rw [b]
      omega
    have s2 : z >>> i >>> 5 = z >>> (i+5) := (Nat.shiftRight_add z i 5).symm
    rw [s1, s2] at p
    have h := ih (i+5) (by omega)
    have le := dsum_le z k (i+5)
    show (z >>> i &&& (32 * ones k + 1)) % 31 = (z >>> i) % 2 + dsum z k (i+5)
    rw [p]
    omega

theorem bs5 (z n : Nat) : bs z (n+5) = bs z n + (z >>> n) % 2 + (z >>> (n+1)) % 2
    + (z >>> (n+2)) % 2 + (z >>> (n+3)) % 2 + (z >>> (n+4)) % 2 := rfl

theorem dsum_top (z : Nat) : ∀ k i, dsum z (k+1) i = dsum z k i + (z >>> (i + 5*k)) % 2 := by
  intro k
  induction k with
  | zero =>
    intro i
    show (z >>> i) % 2 + 0 = 0 + (z >>> (i + 5*0)) % 2
    simp
  | succ k ih =>
    intro i
    have h := ih (i+5)
    have e : i + 5 + 5*k = i + 5*(k+1) := by omega
    rw [e] at h
    show (z >>> i) % 2 + dsum z (k+1) (i+5) = (z >>> i) % 2 + dsum z k (i+5) + (z >>> (i + 5*(k+1))) % 2
    omega

theorem dsum5 (z : Nat) : ∀ k, dsum z k 0 + (dsum z k 1 + (dsum z k 2 + (dsum z k 3 + dsum z k 4)))
    = bs z (5*k) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have h0 := dsum_top z k 0
    have h1 := dsum_top z k 1
    have h2 := dsum_top z k 2
    have h3 := dsum_top z k 3
    have h4 := dsum_top z k 4
    have e := bs5 z (5*k)
    rw [Nat.zero_add] at h0
    rw [Nat.add_comm 1 (5*k)] at h1
    rw [Nat.add_comm 2 (5*k)] at h2
    rw [Nat.add_comm 3 (5*k)] at h3
    rw [Nat.add_comm 4 (5*k)] at h4
    rw [Nat.mul_succ]
    omega

theorem pc_bs (z : Nat) : pc z = bs z 75 := by
  rw [pc_eq]
  have e : ones 15 = 1218675221385714893857 := by decide
  have h0 := cls z 15 0 (by decide)
  have h1 := cls z 15 1 (by decide)
  have h2 := cls z 15 2 (by decide)
  have h3 := cls z 15 3 (by decide)
  have h4 := cls z 15 4 (by decide)
  rw [e] at h0 h1 h2 h3 h4
  rw [Nat.shiftRight_zero] at h0
  rw [h0, h1, h2, h3, h4]
  exact dsum5 z 15

theorem pc_ge (z : Nat) (D : Finset Nat) (h : ∀ t ∈ D, t < 75 ∧ z.testBit t = true) :
    D.card ≤ pc z := by
  rw [pc_bs]; exact card_le_bs z 75 D h
theorem tail_diffs {N L : Nat} {p : Nat → Nat} (R : Ruler N L p) :
    ∀ k j, j + k < N → ∃ D : Finset Nat, D.card = tri k ∧
      ∀ t ∈ D, ∃ a b, j ≤ a ∧ a < b ∧ b ≤ j + k ∧ p b - p a = t := by
  intro k
  induction k with
  | zero =>
    intro j _
    exact ⟨∅, rfl, fun t ht => absurd ht (Finset.notMem_empty t)⟩
  | succ k ih =>
    intro j hj
    obtain ⟨D', hc, hD'⟩ := ih (j+1) (by omega)
    let E : Finset Nat := (Finset.range (k+1)).image (fun s => p (j+1+s) - p j)
    have hE : ∀ t ∈ E, ∃ s, s < k+1 ∧ p (j+1+s) - p j = t := by
      intro t ht
      obtain ⟨s, hs, e⟩ := Finset.mem_image.mp ht
      exact ⟨s, Finset.mem_range.mp hs, e⟩
    have cardE : E.card = k+1 := by
      have c : E.card = (Finset.range (k+1)).card := by
        apply Finset.card_image_of_injOn
        intro s1 hs1 s2 hs2 e
        have h1 : s1 < k+1 := Finset.mem_range.mp hs1
        have h2 : s2 < k+1 := Finset.mem_range.mp hs2
        have e' : p (j+1+s1) - p j = p (j+1+s2) - p j := e
        have := (R.uniq j (j+1+s1) j (j+1+s2) (by omega) (by omega) (by omega) (by omega) e').2
        omega
      rw [c, Finset.card_range]
    have disj : Disjoint D' E := by
      rw [Finset.disjoint_left]
      intro t h1 h2
      obtain ⟨a, b, ha, hab, hb, e1⟩ := hD' t h1
      obtain ⟨s, hs, e2⟩ := hE t h2
      have := (R.uniq a b j (j+1+s) hab (by omega) (by omega) (by omega) (by rw [e1, e2])).1
      omega
    refine ⟨D' ∪ E, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint disj, hc, cardE]; rfl
    · intro t ht
      rcases Finset.mem_union.mp ht with h | h
      · obtain ⟨a, b, ha, hab, hb, e⟩ := hD' t h
        exact ⟨a, b, by omega, hab, by omega, e⟩
      · obtain ⟨s, hs, e⟩ := hE t h
        exact ⟨j, j+1+s, Nat.le_refl _, by omega, by omega, e⟩

theorem seg {N L : Nat} {p : Nat → Nat} (R : Ruler N L p) (j k : Nat) (h : j + k < N) :
    tri k ≤ p (j+k) - p j := by
  obtain ⟨D, hc, hD⟩ := tail_diffs R k j h
  have sub : D ⊆ (Finset.range (p (j+k) - p j + 1)).erase 0 := by
    intro t ht
    obtain ⟨a, b, ha, hab, hb, e⟩ := hD t ht
    have h1 := R.inc a b hab (by omega)
    have h2 := R.mono j a ha (by omega)
    have h3 := R.mono b (j+k) hb h
    rw [Finset.mem_erase, Finset.mem_range]
    omega
  have c := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.succ_pos _)), Finset.card_range, hc] at c
  omega

theorem mirror {N L : Nat} {p : Nat → Nat} (R : Ruler N L p) (hN : 0 < N) :
    Ruler N L (fun i => p (N-1) - p (N-1-i)) := by
  constructor
  · show p (N-1) - p (N-1-0) = 0
    simp
  · intro i j hij hj
    show p (N-1) - p (N-1-i) < p (N-1) - p (N-1-j)
    have h1 := R.inc (N-1-j) (N-1-i) (by omega) (by omega)
    have h2 := R.mono (N-1-i) (N-1) (by omega) (by omega)
    omega
  · show p (N-1) - p (N-1-(N-1)) < L
    have h1 := R.top
    omega
  · intro a b c d hab hb hcd hd e
    have e' : p (N-1) - p (N-1-b) - (p (N-1) - p (N-1-a))
        = p (N-1) - p (N-1-d) - (p (N-1) - p (N-1-c)) := e
    have h1 := R.inc (N-1-b) (N-1-a) (by omega) (by omega)
    have h2 := R.inc (N-1-d) (N-1-c) (by omega) (by omega)
    have h3 := R.mono (N-1-a) (N-1) (by omega) (by omega)
    have h4 := R.mono (N-1-c) (N-1) (by omega) (by omega)
    have := R.uniq (N-1-b) (N-1-a) (N-1-d) (N-1-c) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega

-- The passage from a finite set of marks to an increasing function follows the accepted
-- golomb_10 answer in this repository (sorted enumeration, shifted to start at 0).
theorem bridge (N L : Nat) (npos : 0 < N) (no : ∀ p, Ruler N L p → False) : LowerBound N L := by
  classical
  intro s hs rule
  by_contra none
  let f := s.orderEmbOfFin hs
  let start := f ⟨0,npos⟩
  let p (i : Nat) := f ⟨i % N,Nat.mod_lt _ npos⟩ - start
  have val (i : Nat) (hi : i < N) : p i = f ⟨i,hi⟩ - start := by
    unfold p
    congr 2
    apply Fin.ext
    exact Nat.mod_eq_of_lt hi
  have minv (j : Fin N) : start ≤ f j := f.monotone (show (⟨0,npos⟩ : Fin N) ≤ j from Nat.zero_le _)
  have increasing (i j : Nat) (hi : i < j) (hj : j < N) : p i < p j := by
    rw [val j hj,val i (by omega)]
    have a := minv ⟨i,by omega⟩
    have b := f.strictMono (show (⟨i,by omega⟩ : Fin N) < ⟨j,hj⟩ from hi)
    omega
  have point (i : Nat) (hi : i < N) : p i < L := by
    rw [val i hi]
    by_contra! h
    exact none ⟨_,s.orderEmbOfFin_mem hs _,_,s.orderEmbOfFin_mem hs _,h⟩
  have uniq (a b c d : Nat) (hab : a < b) (hb : b < N) (hcd : c < d) (hd : d < N)
      (e : p b-p a=p d-p c) : a=c ∧ b=d := by
    have ha : a < N := by omega
    have hc : c < N := by omega
    rw [val a ha,val b hb,val c hc,val d hd] at e
    have m₁ := minv ⟨a,ha⟩
    have m₂ := minv ⟨c,hc⟩
    have l₁ := f.strictMono (show (⟨a,ha⟩ : Fin N) < ⟨b,hb⟩ from hab)
    have l₂ := f.strictMono (show (⟨c,hc⟩ : Fin N) < ⟨d,hd⟩ from hcd)
    have res := rule _ (s.orderEmbOfFin_mem hs ⟨a,ha⟩) _ (s.orderEmbOfFin_mem hs ⟨b,hb⟩)
      _ (s.orderEmbOfFin_mem hs ⟨c,hc⟩) _ (s.orderEmbOfFin_mem hs ⟨d,hd⟩) l₁ l₂ (by change f _ - f _ = f _ - f _; omega)
    exact ⟨congrArg Fin.val (f.injective res.1), congrArg Fin.val (f.injective res.2)⟩
  have z : p 0=0 := by simp [val 0 npos,start]
  exact no p ⟨z, increasing, point (N-1) (by omega), uniq⟩
theorem xor_tf {x y : Bool} (hx : x = true) (hy : y = false) : (x ^^ y) = true := by
  subst hx; subst hy; rfl
theorem xor_ff {x y : Bool} (hx : x = false) (hy : y = false) : (x ^^ y) = false := by
  subst hx; subst hy; rfl
theorem xor_tt {x y : Bool} (hx : x = true) (hy : y = true) : (x ^^ y) = false := by
  subst hx; subst hy; rfl
theorem or_ff {x y : Bool} (hx : x = false) (hy : y = false) : (x || y) = false := by
  subst hx; subst hy; rfl
theorem or_t {x y : Bool} (hx : x = true) : (x || y) = true := by
  subst hx; rfl
theorem or_t2 {x y : Bool} (hy : y = true) : (x || y) = true := by
  subst hy; cases x <;> rfl
theorem and_tt {x y : Bool} (hx : x = true) (hy : y = true) : (x && y) = true := by
  subst hx; subst hy; rfl

theorem Inv.count {N L : Nat} {p : Nat → Nat} (R : Ruler N L p) {i q r u b : Nat} (I : Inv p i q r u b)
    (hi : i+1 < N) (e : Nat) (he : p i + e = p (i+1)) (hL : L ≤ 75) :
    tri (N - 2 - i) ≤ pc (((2^L - 1) >>> (q+e) ||| (u ||| r <<< e)) ^^^ (u ||| r <<< e)) := by
  obtain ⟨D, hD, hmem⟩ := tail_diffs R (N - 2 - i) (i+1) (by omega)
  rw [← hD]
  apply pc_ge
  intro t ht
  obtain ⟨a, b', ha, hab, hb, rfl⟩ := hmem t ht
  have hbN : b' < N := by omega
  have hlt : p a < p b' := R.inc a b' hab hbN
  have hia : p (i+1) ≤ p a := R.mono (i+1) a ha (by omega)
  have hbL : p b' < L := R.lt_L b' hbN
  have hq := I.hq
  refine ⟨by omega, ?_⟩
  have h1 : ((2^L - 1) >>> (q+e)).testBit (p b' - p a) = true := by
    rw [Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
    apply decide_eq_true; omega
  have hu : u.testBit (p b' - p a) = false := by
    cases hh : u.testBit (p b' - p a) with
    | false => rfl
    | true =>
      exfalso
      rcases I.hu _ hh with h0 | ⟨a', c', hac, hci, hd⟩
      · omega
      · have := R.uniq a' c' a b' hac (by omega) hab hbN hd
        omega
  have hr : (r <<< e).testBit (p b' - p a) = false := by
    cases hh : (r <<< e).testBit (p b' - p a) with
    | false => rfl
    | true =>
      exfalso
      rw [Nat.testBit_shiftLeft] at hh
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
      obtain ⟨hge, hbit⟩ := hh
      obtain ⟨k, hk, hd⟩ := I.hr _ hbit
      have hk2 : p k ≤ p i := R.mono k i hk (by omega)
      have h3 : p (i+1) - p k = p b' - p a := by omega
      have := R.uniq k (i+1) a b' (by omega) hi hab hbN h3
      omega
  have h2 : (u ||| r <<< e).testBit (p b' - p a) = false :=
    (Nat.testBit_or _ _ _).trans (or_ff hu hr)
  have h3 : ((2^L - 1) >>> (q+e) ||| (u ||| r <<< e)).testBit (p b' - p a) = true :=
    (Nat.testBit_or _ _ _).trans (or_t h1)
  exact (Nat.testBit_xor _ _ _).trans (xor_tf h3 h2)

def LvOK (N L : Nat) (p : Nat → Nat) : Lv → Nat → Prop
  | Lv.nil, _ => True
  | Lv.cons lim msk need wm tl, i =>
    msk = 2^lim - 1 ∧ need = tri (N - 2 - i) ∧ wm = 2^L - 1 ∧ p (i+1) < lim ∧ i + 1 < N ∧
      LvOK N L p tl (i+1)

theorem LvOK_cons {N L : Nat} {p : Nat → Nat} {lim msk need wm : Nat} {tl : Lv} {i : Nat}
    (a : msk = 2^lim - 1) (b : need = tri (N - 2 - i)) (c : wm = 2^L - 1) (d : p (i+1) < lim)
    (e : i + 1 < N) (f : LvOK N L p tl (i+1)) : LvOK N L p (Lv.cons lim msk need wm tl) i :=
  ⟨a, b, c, d, e, f⟩

theorem LvOK_nil {N L : Nat} {p : Nat → Nat} {i : Nat} : LvOK N L p Lv.nil i := trivial

theorem complete {N L : Nat} {p : Nat → Nat} (R : Ruler N L p) (hL : L ≤ 75) :
    ∀ (lv : Lv) (i q r u b : Nat), LvOK N L p lv i → Inv p i q r u b → nodeK lv q r u b = true := by
  intro lv
  induction lv with
  | nil => intro i q r u b _ _; exact nodeK_nil q r u b
  | cons lim msk need wm tl ih =>
    intro i q r u b ok I
    obtain ⟨hmsk, hneed, hwm, hlim, hi, oktl⟩ := ok
    subst hmsk; subst hneed; subst hwm
    rw [nodeK_cons]
    have hq := I.hq
    have hinc : p i < p (i+1) := R.inc i (i+1) (by omega) hi
    obtain ⟨e, he⟩ : ∃ e, p i + e = p (i+1) := ⟨p (i+1) - p i, by omega⟩
    have hfree := I.free R hi e he
    apply scanYes _ lim _ e
    · apply Nat.lt_pow_two_of_testBit
      intro j hj
      have h1 : ((2^lim - 1) >>> q).testBit j = false := by
        rw [Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
        apply decide_eq_false; omega
      cases hb : b.testBit j with
      | false =>
        exact (Nat.testBit_xor _ _ j).trans
          (xor_ff ((Nat.testBit_or _ _ j).trans (or_ff h1 hb)) hb)
      | true =>
        exact (Nat.testBit_xor _ _ j).trans
          (xor_tt ((Nat.testBit_or _ _ j).trans (or_t2 hb)) hb)
    · have h1 : ((2^lim - 1) >>> q).testBit e = true := by
        rw [Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
        apply decide_eq_true; omega
      exact (Nat.testBit_xor _ _ e).trans (xor_tf ((Nat.testBit_or _ _ e).trans (or_t h1)) hfree)
    · have hc := I.count R hi e he hL
      have hs := I.step R hi e he
      have ht := ih (i+1) _ _ _ _ oktl hs
      exact and_tt (decide_eq_true hc) ht

theorem refute {N L : Nat} (lv : Lv) (hL : L ≤ 75) (cert : nodeK lv 0 1 1 1 = false)
    (p : Nat → Nat) (R : Ruler N L p) (ok : LvOK N L p lv 0) : False := by
  have h := complete R hL lv 0 0 1 1 1 ok (Inv.init p R.zero)
  rw [cert] at h
  exact Bool.false_ne_true h
def lv9 : Lv := Lv.cons 72 4722366482869645213695 0 4722366482869645213695 Lv.nil
def lv8 : Lv := Lv.cons 71 2361183241434822606847 1 4722366482869645213695 lv9
def lv7 : Lv := Lv.cons 69 590295810358705651711 3 4722366482869645213695 lv8
def lv6 : Lv := Lv.cons 66 73786976294838206463 6 4722366482869645213695 lv7
def lv5 : Lv := Lv.cons 62 4611686018427387903 10 4722366482869645213695 lv6
def lv4 : Lv := Lv.cons 36 68719476735 15 4722366482869645213695 lv5
def lv3 : Lv := Lv.cons 35 34359738367 21 4722366482869645213695 lv4
def lv2 : Lv := Lv.cons 33 8589934591 28 4722366482869645213695 lv3
def lv1 : Lv := Lv.cons 30 1073741823 36 4722366482869645213695 lv2
def lv0 : Lv := Lv.cons 26 67108863 45 4722366482869645213695 lv1
theorem cert_1_2 : nodeK lv2 3 13 15 15 = false := by
  decide +kernel
theorem cert_1_3 : nodeK lv2 4 25 27 27 = false := by
  decide +kernel
theorem cert_1_4 : nodeK lv2 5 49 51 51 = false := by
  decide +kernel
theorem cert_1_5 : nodeK lv2 6 97 99 99 = false := by
  decide +kernel
theorem cert_1_6 : nodeK lv2 7 193 195 195 = false := by
  decide +kernel
theorem cert_1_7 : nodeK lv2 8 385 387 387 = false := by
  decide +kernel
theorem cert_1_8 : nodeK lv2 9 769 771 771 = false := by
  decide +kernel
theorem cert_1_9 : nodeK lv2 10 1537 1539 1539 = false := by
  decide +kernel
theorem cert_1_10 : nodeK lv2 11 3073 3075 3075 = false := by
  decide +kernel
theorem cert_1_11 : nodeK lv2 12 6145 6147 6147 = false := by
  decide +kernel
theorem cert_1_12 : nodeK lv2 13 12289 12291 12291 = false := by
  decide +kernel
theorem cert_1_13 : nodeK lv2 14 24577 24579 24579 = false := by
  decide +kernel
theorem cert_1_14 : nodeK lv2 15 49153 49155 49155 = false := by
  decide +kernel
theorem cert_1_15 : nodeK lv2 16 98305 98307 98307 = false := by
  decide +kernel
theorem cert_1_16 : nodeK lv2 17 196609 196611 196611 = false := by
  decide +kernel
theorem cert_1_17 : nodeK lv2 18 393217 393219 393219 = false := by
  decide +kernel
theorem cert_1_18 : nodeK lv2 19 786433 786435 786435 = false := by
  decide +kernel
theorem cert_1_19 : nodeK lv2 20 1572865 1572867 1572867 = false := by
  decide +kernel
theorem cert_1_20 : nodeK lv2 21 3145729 3145731 3145731 = false := by
  decide +kernel
theorem cert_1_21 : nodeK lv2 22 6291457 6291459 6291459 = false := by
  decide +kernel
theorem cert_1_22 : nodeK lv2 23 12582913 12582915 12582915 = false := by
  decide +kernel
theorem cert_1_23 : nodeK lv2 24 25165825 25165827 25165827 = false := by
  decide +kernel
theorem cert_1_24 : nodeK lv2 25 50331649 50331651 50331651 = false := by
  decide +kernel
theorem cert_1_25 : nodeK lv2 26 100663297 100663299 100663299 = false := by
  decide +kernel
theorem cert_1_26 : nodeK lv2 27 201326593 201326595 201326595 = false := by
  decide +kernel
theorem cert_1_27 : nodeK lv2 28 402653185 402653187 402653187 = false := by
  decide +kernel
theorem cert_1_28 : nodeK lv2 29 805306369 805306371 805306371 = false := by
  decide +kernel
theorem cert_1 : nodeK lv1 1 3 3 3 = false := by
  apply cut _ _ _ _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact dead (by decide +kernel)
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_1_2
  · exact fun _ _ => cert_1_3
  · exact fun _ _ => cert_1_4
  · exact fun _ _ => cert_1_5
  · exact fun _ _ => cert_1_6
  · exact fun _ _ => cert_1_7
  · exact fun _ _ => cert_1_8
  · exact fun _ _ => cert_1_9
  · exact fun _ _ => cert_1_10
  · exact fun _ _ => cert_1_11
  · exact fun _ _ => cert_1_12
  · exact fun _ _ => cert_1_13
  · exact fun _ _ => cert_1_14
  · exact fun _ _ => cert_1_15
  · exact fun _ _ => cert_1_16
  · exact fun _ _ => cert_1_17
  · exact fun _ _ => cert_1_18
  · exact fun _ _ => cert_1_19
  · exact fun _ _ => cert_1_20
  · exact fun _ _ => cert_1_21
  · exact fun _ _ => cert_1_22
  · exact fun _ _ => cert_1_23
  · exact fun _ _ => cert_1_24
  · exact fun _ _ => cert_1_25
  · exact fun _ _ => cert_1_26
  · exact fun _ _ => cert_1_27
  · exact fun _ _ => cert_1_28
theorem cert_2_1 : nodeK lv2 3 11 15 15 = false := by
  decide +kernel
theorem cert_2_3 : nodeK lv2 5 41 45 45 = false := by
  decide +kernel
theorem cert_2_4 : nodeK lv2 6 81 85 85 = false := by
  decide +kernel
theorem cert_2_5 : nodeK lv2 7 161 165 165 = false := by
  decide +kernel
theorem cert_2_6 : nodeK lv2 8 321 325 325 = false := by
  decide +kernel
theorem cert_2_7 : nodeK lv2 9 641 645 645 = false := by
  decide +kernel
theorem cert_2_8 : nodeK lv2 10 1281 1285 1285 = false := by
  decide +kernel
theorem cert_2_9 : nodeK lv2 11 2561 2565 2565 = false := by
  decide +kernel
theorem cert_2_10 : nodeK lv2 12 5121 5125 5125 = false := by
  decide +kernel
theorem cert_2_11 : nodeK lv2 13 10241 10245 10245 = false := by
  decide +kernel
theorem cert_2_12 : nodeK lv2 14 20481 20485 20485 = false := by
  decide +kernel
theorem cert_2_13 : nodeK lv2 15 40961 40965 40965 = false := by
  decide +kernel
theorem cert_2_14 : nodeK lv2 16 81921 81925 81925 = false := by
  decide +kernel
theorem cert_2_15 : nodeK lv2 17 163841 163845 163845 = false := by
  decide +kernel
theorem cert_2_16 : nodeK lv2 18 327681 327685 327685 = false := by
  decide +kernel
theorem cert_2_17 : nodeK lv2 19 655361 655365 655365 = false := by
  decide +kernel
theorem cert_2_18 : nodeK lv2 20 1310721 1310725 1310725 = false := by
  decide +kernel
theorem cert_2_19 : nodeK lv2 21 2621441 2621445 2621445 = false := by
  decide +kernel
theorem cert_2_20 : nodeK lv2 22 5242881 5242885 5242885 = false := by
  decide +kernel
theorem cert_2_21 : nodeK lv2 23 10485761 10485765 10485765 = false := by
  decide +kernel
theorem cert_2_22 : nodeK lv2 24 20971521 20971525 20971525 = false := by
  decide +kernel
theorem cert_2_23 : nodeK lv2 25 41943041 41943045 41943045 = false := by
  decide +kernel
theorem cert_2_24 : nodeK lv2 26 83886081 83886085 83886085 = false := by
  decide +kernel
theorem cert_2_25 : nodeK lv2 27 167772161 167772165 167772165 = false := by
  decide +kernel
theorem cert_2_26 : nodeK lv2 28 335544321 335544325 335544325 = false := by
  decide +kernel
theorem cert_2_27 : nodeK lv2 29 671088641 671088645 671088645 = false := by
  decide +kernel
theorem cert_2 : nodeK lv1 2 5 5 5 = false := by
  apply cut _ _ _ _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_2_1
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_2_3
  · exact fun _ _ => cert_2_4
  · exact fun _ _ => cert_2_5
  · exact fun _ _ => cert_2_6
  · exact fun _ _ => cert_2_7
  · exact fun _ _ => cert_2_8
  · exact fun _ _ => cert_2_9
  · exact fun _ _ => cert_2_10
  · exact fun _ _ => cert_2_11
  · exact fun _ _ => cert_2_12
  · exact fun _ _ => cert_2_13
  · exact fun _ _ => cert_2_14
  · exact fun _ _ => cert_2_15
  · exact fun _ _ => cert_2_16
  · exact fun _ _ => cert_2_17
  · exact fun _ _ => cert_2_18
  · exact fun _ _ => cert_2_19
  · exact fun _ _ => cert_2_20
  · exact fun _ _ => cert_2_21
  · exact fun _ _ => cert_2_22
  · exact fun _ _ => cert_2_23
  · exact fun _ _ => cert_2_24
  · exact fun _ _ => cert_2_25
  · exact fun _ _ => cert_2_26
  · exact fun _ _ => cert_2_27
theorem cert_3_1 : nodeK lv2 4 19 27 31 = false := by
  decide +kernel
theorem cert_3_2 : nodeK lv2 5 37 45 47 = false := by
  decide +kernel
theorem cert_3_4 : nodeK lv2 7 145 153 153 = false := by
  decide +kernel
theorem cert_3_5 : nodeK lv2 8 289 297 297 = false := by
  decide +kernel
theorem cert_3_6 : nodeK lv2 9 577 585 585 = false := by
  decide +kernel
theorem cert_3_7 : nodeK lv2 10 1153 1161 1161 = false := by
  decide +kernel
theorem cert_3_8 : nodeK lv2 11 2305 2313 2313 = false := by
  decide +kernel
theorem cert_3_9 : nodeK lv2 12 4609 4617 4617 = false := by
  decide +kernel
theorem cert_3_10 : nodeK lv2 13 9217 9225 9225 = false := by
  decide +kernel
theorem cert_3_11 : nodeK lv2 14 18433 18441 18441 = false := by
  decide +kernel
theorem cert_3_12 : nodeK lv2 15 36865 36873 36873 = false := by
  decide +kernel
theorem cert_3_13 : nodeK lv2 16 73729 73737 73737 = false := by
  decide +kernel
theorem cert_3_14 : nodeK lv2 17 147457 147465 147465 = false := by
  decide +kernel
theorem cert_3_15 : nodeK lv2 18 294913 294921 294921 = false := by
  decide +kernel
theorem cert_3_16 : nodeK lv2 19 589825 589833 589833 = false := by
  decide +kernel
theorem cert_3_17 : nodeK lv2 20 1179649 1179657 1179657 = false := by
  decide +kernel
theorem cert_3_18 : nodeK lv2 21 2359297 2359305 2359305 = false := by
  decide +kernel
theorem cert_3_19 : nodeK lv2 22 4718593 4718601 4718601 = false := by
  decide +kernel
theorem cert_3_20 : nodeK lv2 23 9437185 9437193 9437193 = false := by
  decide +kernel
theorem cert_3_21 : nodeK lv2 24 18874369 18874377 18874377 = false := by
  decide +kernel
theorem cert_3_22 : nodeK lv2 25 37748737 37748745 37748745 = false := by
  decide +kernel
theorem cert_3_23 : nodeK lv2 26 75497473 75497481 75497481 = false := by
  decide +kernel
theorem cert_3_24 : nodeK lv2 27 150994945 150994953 150994953 = false := by
  decide +kernel
theorem cert_3_25 : nodeK lv2 28 301989889 301989897 301989897 = false := by
  decide +kernel
theorem cert_3_26 : nodeK lv2 29 603979777 603979785 603979785 = false := by
  decide +kernel
theorem cert_3 : nodeK lv1 3 9 9 9 = false := by
  apply cut _ _ _ _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_3_1
  · exact fun _ _ => cert_3_2
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_3_4
  · exact fun _ _ => cert_3_5
  · exact fun _ _ => cert_3_6
  · exact fun _ _ => cert_3_7
  · exact fun _ _ => cert_3_8
  · exact fun _ _ => cert_3_9
  · exact fun _ _ => cert_3_10
  · exact fun _ _ => cert_3_11
  · exact fun _ _ => cert_3_12
  · exact fun _ _ => cert_3_13
  · exact fun _ _ => cert_3_14
  · exact fun _ _ => cert_3_15
  · exact fun _ _ => cert_3_16
  · exact fun _ _ => cert_3_17
  · exact fun _ _ => cert_3_18
  · exact fun _ _ => cert_3_19
  · exact fun _ _ => cert_3_20
  · exact fun _ _ => cert_3_21
  · exact fun _ _ => cert_3_22
  · exact fun _ _ => cert_3_23
  · exact fun _ _ => cert_3_24
  · exact fun _ _ => cert_3_25
  · exact fun _ _ => cert_3_26
theorem cert_4_1 : nodeK lv2 5 35 51 59 = false := by
  decide +kernel
theorem cert_4_2 : nodeK lv2 6 69 85 85 = false := by
  decide +kernel
theorem cert_4_3 : nodeK lv2 7 137 153 155 = false := by
  decide +kernel
theorem cert_4_5 : nodeK lv2 9 545 561 561 = false := by
  decide +kernel
theorem cert_4_6 : nodeK lv2 10 1089 1105 1105 = false := by
  decide +kernel
theorem cert_4_7 : nodeK lv2 11 2177 2193 2193 = false := by
  decide +kernel
theorem cert_4_8 : nodeK lv2 12 4353 4369 4369 = false := by
  decide +kernel
theorem cert_4_9 : nodeK lv2 13 8705 8721 8721 = false := by
  decide +kernel
theorem cert_4_10 : nodeK lv2 14 17409 17425 17425 = false := by
  decide +kernel
theorem cert_4_11 : nodeK lv2 15 34817 34833 34833 = false := by
  decide +kernel
theorem cert_4_12 : nodeK lv2 16 69633 69649 69649 = false := by
  decide +kernel
theorem cert_4_13 : nodeK lv2 17 139265 139281 139281 = false := by
  decide +kernel
theorem cert_4_14 : nodeK lv2 18 278529 278545 278545 = false := by
  decide +kernel
theorem cert_4_15 : nodeK lv2 19 557057 557073 557073 = false := by
  decide +kernel
theorem cert_4_16 : nodeK lv2 20 1114113 1114129 1114129 = false := by
  decide +kernel
theorem cert_4_17 : nodeK lv2 21 2228225 2228241 2228241 = false := by
  decide +kernel
theorem cert_4_18 : nodeK lv2 22 4456449 4456465 4456465 = false := by
  decide +kernel
theorem cert_4_19 : nodeK lv2 23 8912897 8912913 8912913 = false := by
  decide +kernel
theorem cert_4_20 : nodeK lv2 24 17825793 17825809 17825809 = false := by
  decide +kernel
theorem cert_4_21 : nodeK lv2 25 35651585 35651601 35651601 = false := by
  decide +kernel
theorem cert_4_22 : nodeK lv2 26 71303169 71303185 71303185 = false := by
  decide +kernel
theorem cert_4_23 : nodeK lv2 27 142606337 142606353 142606353 = false := by
  decide +kernel
theorem cert_4_24 : nodeK lv2 28 285212673 285212689 285212689 = false := by
  decide +kernel
theorem cert_4_25 : nodeK lv2 29 570425345 570425361 570425361 = false := by
  decide +kernel
theorem cert_4 : nodeK lv1 4 17 17 17 = false := by
  apply cut _ _ _ _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_4_1
  · exact fun _ _ => cert_4_2
  · exact fun _ _ => cert_4_3
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_4_5
  · exact fun _ _ => cert_4_6
  · exact fun _ _ => cert_4_7
  · exact fun _ _ => cert_4_8
  · exact fun _ _ => cert_4_9
  · exact fun _ _ => cert_4_10
  · exact fun _ _ => cert_4_11
  · exact fun _ _ => cert_4_12
  · exact fun _ _ => cert_4_13
  · exact fun _ _ => cert_4_14
  · exact fun _ _ => cert_4_15
  · exact fun _ _ => cert_4_16
  · exact fun _ _ => cert_4_17
  · exact fun _ _ => cert_4_18
  · exact fun _ _ => cert_4_19
  · exact fun _ _ => cert_4_20
  · exact fun _ _ => cert_4_21
  · exact fun _ _ => cert_4_22
  · exact fun _ _ => cert_4_23
  · exact fun _ _ => cert_4_24
  · exact fun _ _ => cert_4_25
theorem cert_5_1 : nodeK lv2 6 67 99 115 = false := by
  decide +kernel
theorem cert_5_2 : nodeK lv2 7 133 165 173 = false := by
  decide +kernel
theorem cert_5_3 : nodeK lv2 8 265 297 301 = false := by
  decide +kernel
theorem cert_5_4 : nodeK lv2 9 529 561 563 = false := by
  decide +kernel
theorem cert_5_6 : nodeK lv2 11 2113 2145 2145 = false := by
  decide +kernel
theorem cert_5_7 : nodeK lv2 12 4225 4257 4257 = false := by
  decide +kernel
theorem cert_5_8 : nodeK lv2 13 8449 8481 8481 = false := by
  decide +kernel
theorem cert_5_9 : nodeK lv2 14 16897 16929 16929 = false := by
  decide +kernel
theorem cert_5_10 : nodeK lv2 15 33793 33825 33825 = false := by
  decide +kernel
theorem cert_5_11 : nodeK lv2 16 67585 67617 67617 = false := by
  decide +kernel
theorem cert_5_12 : nodeK lv2 17 135169 135201 135201 = false := by
  decide +kernel
theorem cert_5_13 : nodeK lv2 18 270337 270369 270369 = false := by
  decide +kernel
theorem cert_5_14 : nodeK lv2 19 540673 540705 540705 = false := by
  decide +kernel
theorem cert_5_15 : nodeK lv2 20 1081345 1081377 1081377 = false := by
  decide +kernel
theorem cert_5_16 : nodeK lv2 21 2162689 2162721 2162721 = false := by
  decide +kernel
theorem cert_5_17 : nodeK lv2 22 4325377 4325409 4325409 = false := by
  decide +kernel
theorem cert_5_18 : nodeK lv2 23 8650753 8650785 8650785 = false := by
  decide +kernel
theorem cert_5_19 : nodeK lv2 24 17301505 17301537 17301537 = false := by
  decide +kernel
theorem cert_5_20 : nodeK lv2 25 34603009 34603041 34603041 = false := by
  decide +kernel
theorem cert_5_21 : nodeK lv2 26 69206017 69206049 69206049 = false := by
  decide +kernel
theorem cert_5_22 : nodeK lv2 27 138412033 138412065 138412065 = false := by
  decide +kernel
theorem cert_5_23 : nodeK lv2 28 276824065 276824097 276824097 = false := by
  decide +kernel
theorem cert_5_24 : nodeK lv2 29 553648129 553648161 553648161 = false := by
  decide +kernel
theorem cert_5 : nodeK lv1 5 33 33 33 = false := by
  apply cut _ _ _ _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_5_1
  · exact fun _ _ => cert_5_2
  · exact fun _ _ => cert_5_3
  · exact fun _ _ => cert_5_4
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_5_6
  · exact fun _ _ => cert_5_7
  · exact fun _ _ => cert_5_8
  · exact fun _ _ => cert_5_9
  · exact fun _ _ => cert_5_10
  · exact fun _ _ => cert_5_11
  · exact fun _ _ => cert_5_12
  · exact fun _ _ => cert_5_13
  · exact fun _ _ => cert_5_14
  · exact fun _ _ => cert_5_15
  · exact fun _ _ => cert_5_16
  · exact fun _ _ => cert_5_17
  · exact fun _ _ => cert_5_18
  · exact fun _ _ => cert_5_19
  · exact fun _ _ => cert_5_20
  · exact fun _ _ => cert_5_21
  · exact fun _ _ => cert_5_22
  · exact fun _ _ => cert_5_23
  · exact fun _ _ => cert_5_24
theorem cert_6_1 : nodeK lv2 7 131 195 227 = false := by
  decide +kernel
theorem cert_6_2 : nodeK lv2 8 261 325 341 = false := by
  decide +kernel
theorem cert_6_3 : nodeK lv2 9 521 585 585 = false := by
  decide +kernel
theorem cert_6_4 : nodeK lv2 10 1041 1105 1109 = false := by
  decide +kernel
theorem cert_6_5 : nodeK lv2 11 2081 2145 2147 = false := by
  decide +kernel
theorem cert_6_7 : nodeK lv2 13 8321 8385 8385 = false := by
  decide +kernel
theorem cert_6_8 : nodeK lv2 14 16641 16705 16705 = false := by
  decide +kernel
theorem cert_6_9 : nodeK lv2 15 33281 33345 33345 = false := by
  decide +kernel
theorem cert_6_10 : nodeK lv2 16 66561 66625 66625 = false := by
  decide +kernel
theorem cert_6_11 : nodeK lv2 17 133121 133185 133185 = false := by
  decide +kernel
theorem cert_6_12 : nodeK lv2 18 266241 266305 266305 = false := by
  decide +kernel
theorem cert_6_13 : nodeK lv2 19 532481 532545 532545 = false := by
  decide +kernel
theorem cert_6_14 : nodeK lv2 20 1064961 1065025 1065025 = false := by
  decide +kernel
theorem cert_6_15 : nodeK lv2 21 2129921 2129985 2129985 = false := by
  decide +kernel
theorem cert_6_16 : nodeK lv2 22 4259841 4259905 4259905 = false := by
  decide +kernel
theorem cert_6_17 : nodeK lv2 23 8519681 8519745 8519745 = false := by
  decide +kernel
theorem cert_6_18 : nodeK lv2 24 17039361 17039425 17039425 = false := by
  decide +kernel
theorem cert_6_19 : nodeK lv2 25 34078721 34078785 34078785 = false := by
  decide +kernel
theorem cert_6_20 : nodeK lv2 26 68157441 68157505 68157505 = false := by
  decide +kernel
theorem cert_6_21 : nodeK lv2 27 136314881 136314945 136314945 = false := by
  decide +kernel
theorem cert_6_22 : nodeK lv2 28 272629761 272629825 272629825 = false := by
  decide +kernel
theorem cert_6_23 : nodeK lv2 29 545259521 545259585 545259585 = false := by
  decide +kernel
theorem cert_6 : nodeK lv1 6 65 65 65 = false := by
  apply cut _ _ _ _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_6_1
  · exact fun _ _ => cert_6_2
  · exact fun _ _ => cert_6_3
  · exact fun _ _ => cert_6_4
  · exact fun _ _ => cert_6_5
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_6_7
  · exact fun _ _ => cert_6_8
  · exact fun _ _ => cert_6_9
  · exact fun _ _ => cert_6_10
  · exact fun _ _ => cert_6_11
  · exact fun _ _ => cert_6_12
  · exact fun _ _ => cert_6_13
  · exact fun _ _ => cert_6_14
  · exact fun _ _ => cert_6_15
  · exact fun _ _ => cert_6_16
  · exact fun _ _ => cert_6_17
  · exact fun _ _ => cert_6_18
  · exact fun _ _ => cert_6_19
  · exact fun _ _ => cert_6_20
  · exact fun _ _ => cert_6_21
  · exact fun _ _ => cert_6_22
  · exact fun _ _ => cert_6_23
theorem cert_7_1 : nodeK lv2 8 259 387 451 = false := by
  decide +kernel
theorem cert_7_2 : nodeK lv2 9 517 645 677 = false := by
  decide +kernel
theorem cert_7_3 : nodeK lv2 10 1033 1161 1177 = false := by
  decide +kernel
theorem cert_7_4 : nodeK lv2 11 2065 2193 2201 = false := by
  decide +kernel
theorem cert_7_5 : nodeK lv2 12 4129 4257 4261 = false := by
  decide +kernel
theorem cert_7_6 : nodeK lv2 13 8257 8385 8387 = false := by
  decide +kernel
theorem cert_7_8 : nodeK lv2 15 33025 33153 33153 = false := by
  decide +kernel
theorem cert_7_9 : nodeK lv2 16 66049 66177 66177 = false := by
  decide +kernel
theorem cert_7_10 : nodeK lv2 17 132097 132225 132225 = false := by
  decide +kernel
theorem cert_7_11 : nodeK lv2 18 264193 264321 264321 = false := by
  decide +kernel
theorem cert_7_12 : nodeK lv2 19 528385 528513 528513 = false := by
  decide +kernel
theorem cert_7_13 : nodeK lv2 20 1056769 1056897 1056897 = false := by
  decide +kernel
theorem cert_7_14 : nodeK lv2 21 2113537 2113665 2113665 = false := by
  decide +kernel
theorem cert_7_15 : nodeK lv2 22 4227073 4227201 4227201 = false := by
  decide +kernel
theorem cert_7_16 : nodeK lv2 23 8454145 8454273 8454273 = false := by
  decide +kernel
theorem cert_7_17 : nodeK lv2 24 16908289 16908417 16908417 = false := by
  decide +kernel
theorem cert_7_18 : nodeK lv2 25 33816577 33816705 33816705 = false := by
  decide +kernel
theorem cert_7_19 : nodeK lv2 26 67633153 67633281 67633281 = false := by
  decide +kernel
theorem cert_7_20 : nodeK lv2 27 135266305 135266433 135266433 = false := by
  decide +kernel
theorem cert_7_21 : nodeK lv2 28 270532609 270532737 270532737 = false := by
  decide +kernel
theorem cert_7_22 : nodeK lv2 29 541065217 541065345 541065345 = false := by
  decide +kernel
theorem cert_7 : nodeK lv1 7 129 129 129 = false := by
  apply cut _ _ _ _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_7_1
  · exact fun _ _ => cert_7_2
  · exact fun _ _ => cert_7_3
  · exact fun _ _ => cert_7_4
  · exact fun _ _ => cert_7_5
  · exact fun _ _ => cert_7_6
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_7_8
  · exact fun _ _ => cert_7_9
  · exact fun _ _ => cert_7_10
  · exact fun _ _ => cert_7_11
  · exact fun _ _ => cert_7_12
  · exact fun _ _ => cert_7_13
  · exact fun _ _ => cert_7_14
  · exact fun _ _ => cert_7_15
  · exact fun _ _ => cert_7_16
  · exact fun _ _ => cert_7_17
  · exact fun _ _ => cert_7_18
  · exact fun _ _ => cert_7_19
  · exact fun _ _ => cert_7_20
  · exact fun _ _ => cert_7_21
  · exact fun _ _ => cert_7_22
theorem cert_8_1 : nodeK lv2 9 515 771 899 = false := by
  decide +kernel
theorem cert_8_2 : nodeK lv2 10 1029 1285 1349 = false := by
  decide +kernel
theorem cert_8_3 : nodeK lv2 11 2057 2313 2345 = false := by
  decide +kernel
theorem cert_8_4 : nodeK lv2 12 4113 4369 4369 = false := by
  decide +kernel
theorem cert_8_5 : nodeK lv2 13 8225 8481 8489 = false := by
  decide +kernel
theorem cert_8_6 : nodeK lv2 14 16449 16705 16709 = false := by
  decide +kernel
theorem cert_8_7 : nodeK lv2 15 32897 33153 33155 = false := by
  decide +kernel
theorem cert_8_9 : nodeK lv2 17 131585 131841 131841 = false := by
  decide +kernel
theorem cert_8_10 : nodeK lv2 18 263169 263425 263425 = false := by
  decide +kernel
theorem cert_8_11 : nodeK lv2 19 526337 526593 526593 = false := by
  decide +kernel
theorem cert_8_12 : nodeK lv2 20 1052673 1052929 1052929 = false := by
  decide +kernel
theorem cert_8_13 : nodeK lv2 21 2105345 2105601 2105601 = false := by
  decide +kernel
theorem cert_8_14 : nodeK lv2 22 4210689 4210945 4210945 = false := by
  decide +kernel
theorem cert_8_15 : nodeK lv2 23 8421377 8421633 8421633 = false := by
  decide +kernel
theorem cert_8_16 : nodeK lv2 24 16842753 16843009 16843009 = false := by
  decide +kernel
theorem cert_8_17 : nodeK lv2 25 33685505 33685761 33685761 = false := by
  decide +kernel
theorem cert_8_18 : nodeK lv2 26 67371009 67371265 67371265 = false := by
  decide +kernel
theorem cert_8_19 : nodeK lv2 27 134742017 134742273 134742273 = false := by
  decide +kernel
theorem cert_8_20 : nodeK lv2 28 269484033 269484289 269484289 = false := by
  decide +kernel
theorem cert_8_21 : nodeK lv2 29 538968065 538968321 538968321 = false := by
  decide +kernel
theorem cert_8 : nodeK lv1 8 257 257 257 = false := by
  apply cut _ _ _ _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_8_1
  · exact fun _ _ => cert_8_2
  · exact fun _ _ => cert_8_3
  · exact fun _ _ => cert_8_4
  · exact fun _ _ => cert_8_5
  · exact fun _ _ => cert_8_6
  · exact fun _ _ => cert_8_7
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_8_9
  · exact fun _ _ => cert_8_10
  · exact fun _ _ => cert_8_11
  · exact fun _ _ => cert_8_12
  · exact fun _ _ => cert_8_13
  · exact fun _ _ => cert_8_14
  · exact fun _ _ => cert_8_15
  · exact fun _ _ => cert_8_16
  · exact fun _ _ => cert_8_17
  · exact fun _ _ => cert_8_18
  · exact fun _ _ => cert_8_19
  · exact fun _ _ => cert_8_20
  · exact fun _ _ => cert_8_21
theorem cert_9_1 : nodeK lv2 10 1027 1539 1795 = false := by
  decide +kernel
theorem cert_9_2 : nodeK lv2 11 2053 2565 2693 = false := by
  decide +kernel
theorem cert_9_3 : nodeK lv2 12 4105 4617 4681 = false := by
  decide +kernel
theorem cert_9_4 : nodeK lv2 13 8209 8721 8753 = false := by
  decide +kernel
theorem cert_9_5 : nodeK lv2 14 16417 16929 16945 = false := by
  decide +kernel
theorem cert_9_6 : nodeK lv2 15 32833 33345 33353 = false := by
  decide +kernel
theorem cert_9_7 : nodeK lv2 16 65665 66177 66181 = false := by
  decide +kernel
theorem cert_9_8 : nodeK lv2 17 131329 131841 131843 = false := by
  decide +kernel
theorem cert_9_10 : nodeK lv2 19 525313 525825 525825 = false := by
  decide +kernel
theorem cert_9_11 : nodeK lv2 20 1050625 1051137 1051137 = false := by
  decide +kernel
theorem cert_9_12 : nodeK lv2 21 2101249 2101761 2101761 = false := by
  decide +kernel
theorem cert_9_13 : nodeK lv2 22 4202497 4203009 4203009 = false := by
  decide +kernel
theorem cert_9_14 : nodeK lv2 23 8404993 8405505 8405505 = false := by
  decide +kernel
theorem cert_9_15 : nodeK lv2 24 16809985 16810497 16810497 = false := by
  decide +kernel
theorem cert_9_16 : nodeK lv2 25 33619969 33620481 33620481 = false := by
  decide +kernel
theorem cert_9_17 : nodeK lv2 26 67239937 67240449 67240449 = false := by
  decide +kernel
theorem cert_9_18 : nodeK lv2 27 134479873 134480385 134480385 = false := by
  decide +kernel
theorem cert_9_19 : nodeK lv2 28 268959745 268960257 268960257 = false := by
  decide +kernel
theorem cert_9_20 : nodeK lv2 29 537919489 537920001 537920001 = false := by
  decide +kernel
theorem cert_9 : nodeK lv1 9 513 513 513 = false := by
  apply cut _ _ _ _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_9_1
  · exact fun _ _ => cert_9_2
  · exact fun _ _ => cert_9_3
  · exact fun _ _ => cert_9_4
  · exact fun _ _ => cert_9_5
  · exact fun _ _ => cert_9_6
  · exact fun _ _ => cert_9_7
  · exact fun _ _ => cert_9_8
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_9_10
  · exact fun _ _ => cert_9_11
  · exact fun _ _ => cert_9_12
  · exact fun _ _ => cert_9_13
  · exact fun _ _ => cert_9_14
  · exact fun _ _ => cert_9_15
  · exact fun _ _ => cert_9_16
  · exact fun _ _ => cert_9_17
  · exact fun _ _ => cert_9_18
  · exact fun _ _ => cert_9_19
  · exact fun _ _ => cert_9_20
theorem cert_10_1 : nodeK lv2 11 2051 3075 3587 = false := by
  decide +kernel
theorem cert_10_2 : nodeK lv2 12 4101 5125 5381 = false := by
  decide +kernel
theorem cert_10_3 : nodeK lv2 13 8201 9225 9353 = false := by
  decide +kernel
theorem cert_10_4 : nodeK lv2 14 16401 17425 17489 = false := by
  decide +kernel
theorem cert_10_5 : nodeK lv2 15 32801 33825 33825 = false := by
  decide +kernel
theorem cert_10_6 : nodeK lv2 16 65601 66625 66641 = false := by
  decide +kernel
theorem cert_10_7 : nodeK lv2 17 131201 132225 132233 = false := by
  decide +kernel
theorem cert_10_8 : nodeK lv2 18 262401 263425 263429 = false := by
  decide +kernel
theorem cert_10_9 : nodeK lv2 19 524801 525825 525827 = false := by
  decide +kernel
theorem cert_10_11 : nodeK lv2 21 2099201 2100225 2100225 = false := by
  decide +kernel
theorem cert_10_12 : nodeK lv2 22 4198401 4199425 4199425 = false := by
  decide +kernel
theorem cert_10_13 : nodeK lv2 23 8396801 8397825 8397825 = false := by
  decide +kernel
theorem cert_10_14 : nodeK lv2 24 16793601 16794625 16794625 = false := by
  decide +kernel
theorem cert_10_15 : nodeK lv2 25 33587201 33588225 33588225 = false := by
  decide +kernel
theorem cert_10_16 : nodeK lv2 26 67174401 67175425 67175425 = false := by
  decide +kernel
theorem cert_10_17 : nodeK lv2 27 134348801 134349825 134349825 = false := by
  decide +kernel
theorem cert_10_18 : nodeK lv2 28 268697601 268698625 268698625 = false := by
  decide +kernel
theorem cert_10_19 : nodeK lv2 29 537395201 537396225 537396225 = false := by
  decide +kernel
theorem cert_10 : nodeK lv1 10 1025 1025 1025 = false := by
  apply cut _ _ _ _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_10_1
  · exact fun _ _ => cert_10_2
  · exact fun _ _ => cert_10_3
  · exact fun _ _ => cert_10_4
  · exact fun _ _ => cert_10_5
  · exact fun _ _ => cert_10_6
  · exact fun _ _ => cert_10_7
  · exact fun _ _ => cert_10_8
  · exact fun _ _ => cert_10_9
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_10_11
  · exact fun _ _ => cert_10_12
  · exact fun _ _ => cert_10_13
  · exact fun _ _ => cert_10_14
  · exact fun _ _ => cert_10_15
  · exact fun _ _ => cert_10_16
  · exact fun _ _ => cert_10_17
  · exact fun _ _ => cert_10_18
  · exact fun _ _ => cert_10_19
theorem cert_11_1 : nodeK lv2 12 4099 6147 7171 = false := by
  decide +kernel
theorem cert_11_2 : nodeK lv2 13 8197 10245 10757 = false := by
  decide +kernel
theorem cert_11_3 : nodeK lv2 14 16393 18441 18697 = false := by
  decide +kernel
theorem cert_11_4 : nodeK lv2 15 32785 34833 34961 = false := by
  decide +kernel
theorem cert_11_5 : nodeK lv2 16 65569 67617 67681 = false := by
  decide +kernel
theorem cert_11_6 : nodeK lv2 17 131137 133185 133217 = false := by
  decide +kernel
theorem cert_11_7 : nodeK lv2 18 262273 264321 264337 = false := by
  decide +kernel
theorem cert_11_8 : nodeK lv2 19 524545 526593 526601 = false := by
  decide +kernel
theorem cert_11_9 : nodeK lv2 20 1049089 1051137 1051141 = false := by
  decide +kernel
theorem cert_11_10 : nodeK lv2 21 2098177 2100225 2100227 = false := by
  decide +kernel
theorem cert_11_12 : nodeK lv2 23 8392705 8394753 8394753 = false := by
  decide +kernel
theorem cert_11_13 : nodeK lv2 24 16785409 16787457 16787457 = false := by
  decide +kernel
theorem cert_11_14 : nodeK lv2 25 33570817 33572865 33572865 = false := by
  decide +kernel
theorem cert_11_15 : nodeK lv2 26 67141633 67143681 67143681 = false := by
  decide +kernel
theorem cert_11_16 : nodeK lv2 27 134283265 134285313 134285313 = false := by
  decide +kernel
theorem cert_11_17 : nodeK lv2 28 268566529 268568577 268568577 = false := by
  decide +kernel
theorem cert_11_18 : nodeK lv2 29 537133057 537135105 537135105 = false := by
  decide +kernel
theorem cert_11 : nodeK lv1 11 2049 2049 2049 = false := by
  apply cut _ _ _ _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_11_1
  · exact fun _ _ => cert_11_2
  · exact fun _ _ => cert_11_3
  · exact fun _ _ => cert_11_4
  · exact fun _ _ => cert_11_5
  · exact fun _ _ => cert_11_6
  · exact fun _ _ => cert_11_7
  · exact fun _ _ => cert_11_8
  · exact fun _ _ => cert_11_9
  · exact fun _ _ => cert_11_10
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_11_12
  · exact fun _ _ => cert_11_13
  · exact fun _ _ => cert_11_14
  · exact fun _ _ => cert_11_15
  · exact fun _ _ => cert_11_16
  · exact fun _ _ => cert_11_17
  · exact fun _ _ => cert_11_18
theorem cert_12_1 : nodeK lv2 13 8195 12291 14339 = false := by
  decide +kernel
theorem cert_12_2 : nodeK lv2 14 16389 20485 21509 = false := by
  decide +kernel
theorem cert_12_3 : nodeK lv2 15 32777 36873 37385 = false := by
  decide +kernel
theorem cert_12_4 : nodeK lv2 16 65553 69649 69905 = false := by
  decide +kernel
theorem cert_12_5 : nodeK lv2 17 131105 135201 135329 = false := by
  decide +kernel
theorem cert_12_6 : nodeK lv2 18 262209 266305 266305 = false := by
  decide +kernel
theorem cert_12_7 : nodeK lv2 19 524417 528513 528545 = false := by
  decide +kernel
theorem cert_12_8 : nodeK lv2 20 1048833 1052929 1052945 = false := by
  decide +kernel
theorem cert_12_9 : nodeK lv2 21 2097665 2101761 2101769 = false := by
  decide +kernel
theorem cert_12_10 : nodeK lv2 22 4195329 4199425 4199429 = false := by
  decide +kernel
theorem cert_12_11 : nodeK lv2 23 8390657 8394753 8394755 = false := by
  decide +kernel
theorem cert_12_13 : nodeK lv2 25 33562625 33566721 33566721 = false := by
  decide +kernel
theorem cert_12_14 : nodeK lv2 26 67125249 67129345 67129345 = false := by
  decide +kernel
theorem cert_12_15 : nodeK lv2 27 134250497 134254593 134254593 = false := by
  decide +kernel
theorem cert_12_16 : nodeK lv2 28 268500993 268505089 268505089 = false := by
  decide +kernel
theorem cert_12_17 : nodeK lv2 29 537001985 537006081 537006081 = false := by
  decide +kernel
theorem cert_12 : nodeK lv1 12 4097 4097 4097 = false := by
  apply cut _ _ _ _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_12_1
  · exact fun _ _ => cert_12_2
  · exact fun _ _ => cert_12_3
  · exact fun _ _ => cert_12_4
  · exact fun _ _ => cert_12_5
  · exact fun _ _ => cert_12_6
  · exact fun _ _ => cert_12_7
  · exact fun _ _ => cert_12_8
  · exact fun _ _ => cert_12_9
  · exact fun _ _ => cert_12_10
  · exact fun _ _ => cert_12_11
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_12_13
  · exact fun _ _ => cert_12_14
  · exact fun _ _ => cert_12_15
  · exact fun _ _ => cert_12_16
  · exact fun _ _ => cert_12_17
theorem cert_13_1 : nodeK lv2 14 16387 24579 28675 = false := by
  decide +kernel
theorem cert_13_2 : nodeK lv2 15 32773 40965 43013 = false := by
  decide +kernel
theorem cert_13_3 : nodeK lv2 16 65545 73737 74761 = false := by
  decide +kernel
theorem cert_13_4 : nodeK lv2 17 131089 139281 139793 = false := by
  decide +kernel
theorem cert_13_5 : nodeK lv2 18 262177 270369 270625 = false := by
  decide +kernel
theorem cert_13_6 : nodeK lv2 19 524353 532545 532673 = false := by
  decide +kernel
theorem cert_13_7 : nodeK lv2 20 1048705 1056897 1056961 = false := by
  decide +kernel
theorem cert_13_8 : nodeK lv2 21 2097409 2105601 2105633 = false := by
  decide +kernel
theorem cert_13_9 : nodeK lv2 22 4194817 4203009 4203025 = false := by
  decide +kernel
theorem cert_13_10 : nodeK lv2 23 8389633 8397825 8397833 = false := by
  decide +kernel
theorem cert_13_11 : nodeK lv2 24 16779265 16787457 16787461 = false := by
  decide +kernel
theorem cert_13_12 : nodeK lv2 25 33558529 33566721 33566723 = false := by
  decide +kernel
theorem cert_13_14 : nodeK lv2 27 134234113 134242305 134242305 = false := by
  decide +kernel
theorem cert_13_15 : nodeK lv2 28 268468225 268476417 268476417 = false := by
  decide +kernel
theorem cert_13_16 : nodeK lv2 29 536936449 536944641 536944641 = false := by
  decide +kernel
theorem cert_13 : nodeK lv1 13 8193 8193 8193 = false := by
  apply cut _ _ _ _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_13_1
  · exact fun _ _ => cert_13_2
  · exact fun _ _ => cert_13_3
  · exact fun _ _ => cert_13_4
  · exact fun _ _ => cert_13_5
  · exact fun _ _ => cert_13_6
  · exact fun _ _ => cert_13_7
  · exact fun _ _ => cert_13_8
  · exact fun _ _ => cert_13_9
  · exact fun _ _ => cert_13_10
  · exact fun _ _ => cert_13_11
  · exact fun _ _ => cert_13_12
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_13_14
  · exact fun _ _ => cert_13_15
  · exact fun _ _ => cert_13_16
theorem cert_14_1 : nodeK lv2 15 32771 49155 57347 = false := by
  decide +kernel
theorem cert_14_2 : nodeK lv2 16 65541 81925 86021 = false := by
  decide +kernel
theorem cert_14_3 : nodeK lv2 17 131081 147465 149513 = false := by
  decide +kernel
theorem cert_14_4 : nodeK lv2 18 262161 278545 279569 = false := by
  decide +kernel
theorem cert_14_5 : nodeK lv2 19 524321 540705 541217 = false := by
  decide +kernel
theorem cert_14_6 : nodeK lv2 20 1048641 1065025 1065281 = false := by
  decide +kernel
theorem cert_14_7 : nodeK lv2 21 2097281 2113665 2113665 = false := by
  decide +kernel
theorem cert_14_8 : nodeK lv2 22 4194561 4210945 4211009 = false := by
  decide +kernel
theorem cert_14_9 : nodeK lv2 23 8389121 8405505 8405537 = false := by
  decide +kernel
theorem cert_14_10 : nodeK lv2 24 16778241 16794625 16794641 = false := by
  decide +kernel
theorem cert_14_11 : nodeK lv2 25 33556481 33572865 33572873 = false := by
  decide +kernel
theorem cert_14_12 : nodeK lv2 26 67112961 67129345 67129349 = false := by
  decide +kernel
theorem cert_14_13 : nodeK lv2 27 134225921 134242305 134242307 = false := by
  decide +kernel
theorem cert_14_15 : nodeK lv2 29 536903681 536920065 536920065 = false := by
  decide +kernel
theorem cert_14 : nodeK lv1 14 16385 16385 16385 = false := by
  apply cut _ _ _ _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_14_1
  · exact fun _ _ => cert_14_2
  · exact fun _ _ => cert_14_3
  · exact fun _ _ => cert_14_4
  · exact fun _ _ => cert_14_5
  · exact fun _ _ => cert_14_6
  · exact fun _ _ => cert_14_7
  · exact fun _ _ => cert_14_8
  · exact fun _ _ => cert_14_9
  · exact fun _ _ => cert_14_10
  · exact fun _ _ => cert_14_11
  · exact fun _ _ => cert_14_12
  · exact fun _ _ => cert_14_13
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_14_15
theorem cert_15_1 : nodeK lv2 16 65539 98307 114691 = false := by
  decide +kernel
theorem cert_15_2 : nodeK lv2 17 131077 163845 172037 = false := by
  decide +kernel
theorem cert_15_3 : nodeK lv2 18 262153 294921 299017 = false := by
  decide +kernel
theorem cert_15_4 : nodeK lv2 19 524305 557073 559121 = false := by
  decide +kernel
theorem cert_15_5 : nodeK lv2 20 1048609 1081377 1082401 = false := by
  decide +kernel
theorem cert_15_6 : nodeK lv2 21 2097217 2129985 2130497 = false := by
  decide +kernel
theorem cert_15_7 : nodeK lv2 22 4194433 4227201 4227457 = false := by
  decide +kernel
theorem cert_15_8 : nodeK lv2 23 8388865 8421633 8421761 = false := by
  decide +kernel
theorem cert_15_9 : nodeK lv2 24 16777729 16810497 16810561 = false := by
  decide +kernel
theorem cert_15_10 : nodeK lv2 25 33555457 33588225 33588257 = false := by
  decide +kernel
theorem cert_15_11 : nodeK lv2 26 67110913 67143681 67143697 = false := by
  decide +kernel
theorem cert_15_12 : nodeK lv2 27 134221825 134254593 134254601 = false := by
  decide +kernel
theorem cert_15_13 : nodeK lv2 28 268443649 268476417 268476421 = false := by
  decide +kernel
theorem cert_15_14 : nodeK lv2 29 536887297 536920065 536920067 = false := by
  decide +kernel
theorem cert_15 : nodeK lv1 15 32769 32769 32769 = false := by
  apply cut _ _ _ _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_15_1
  · exact fun _ _ => cert_15_2
  · exact fun _ _ => cert_15_3
  · exact fun _ _ => cert_15_4
  · exact fun _ _ => cert_15_5
  · exact fun _ _ => cert_15_6
  · exact fun _ _ => cert_15_7
  · exact fun _ _ => cert_15_8
  · exact fun _ _ => cert_15_9
  · exact fun _ _ => cert_15_10
  · exact fun _ _ => cert_15_11
  · exact fun _ _ => cert_15_12
  · exact fun _ _ => cert_15_13
  · exact fun _ _ => cert_15_14
theorem cert_16_1 : nodeK lv2 17 131075 196611 229379 = false := by
  decide +kernel
theorem cert_16_2 : nodeK lv2 18 262149 327685 344069 = false := by
  decide +kernel
theorem cert_16_3 : nodeK lv2 19 524297 589833 598025 = false := by
  decide +kernel
theorem cert_16_4 : nodeK lv2 20 1048593 1114129 1118225 = false := by
  decide +kernel
theorem cert_16_5 : nodeK lv2 21 2097185 2162721 2164769 = false := by
  decide +kernel
theorem cert_16_6 : nodeK lv2 22 4194369 4259905 4260929 = false := by
  decide +kernel
theorem cert_16_7 : nodeK lv2 23 8388737 8454273 8454785 = false := by
  decide +kernel
theorem cert_16_8 : nodeK lv2 24 16777473 16843009 16843009 = false := by
  decide +kernel
theorem cert_16_9 : nodeK lv2 25 33554945 33620481 33620609 = false := by
  decide +kernel
theorem cert_16_10 : nodeK lv2 26 67109889 67175425 67175489 = false := by
  decide +kernel
theorem cert_16_11 : nodeK lv2 27 134219777 134285313 134285345 = false := by
  decide +kernel
theorem cert_16_12 : nodeK lv2 28 268439553 268505089 268505105 = false := by
  decide +kernel
theorem cert_16_13 : nodeK lv2 29 536879105 536944641 536944649 = false := by
  decide +kernel
theorem cert_16 : nodeK lv1 16 65537 65537 65537 = false := by
  apply cut _ _ _ _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_16_1
  · exact fun _ _ => cert_16_2
  · exact fun _ _ => cert_16_3
  · exact fun _ _ => cert_16_4
  · exact fun _ _ => cert_16_5
  · exact fun _ _ => cert_16_6
  · exact fun _ _ => cert_16_7
  · exact fun _ _ => cert_16_8
  · exact fun _ _ => cert_16_9
  · exact fun _ _ => cert_16_10
  · exact fun _ _ => cert_16_11
  · exact fun _ _ => cert_16_12
  · exact fun _ _ => cert_16_13
theorem cert_17_1 : nodeK lv2 18 262147 393219 458755 = false := by
  decide +kernel
theorem cert_17_2 : nodeK lv2 19 524293 655365 688133 = false := by
  decide +kernel
theorem cert_17_3 : nodeK lv2 20 1048585 1179657 1196041 = false := by
  decide +kernel
theorem cert_17_4 : nodeK lv2 21 2097169 2228241 2236433 = false := by
  decide +kernel
theorem cert_17_5 : nodeK lv2 22 4194337 4325409 4329505 = false := by
  decide +kernel
theorem cert_17_6 : nodeK lv2 23 8388673 8519745 8521793 = false := by
  decide +kernel
theorem cert_17_7 : nodeK lv2 24 16777345 16908417 16909441 = false := by
  decide +kernel
theorem cert_17_8 : nodeK lv2 25 33554689 33685761 33686273 = false := by
  decide +kernel
theorem cert_17_9 : nodeK lv2 26 67109377 67240449 67240705 = false := by
  decide +kernel
theorem cert_17_10 : nodeK lv2 27 134218753 134349825 134349953 = false := by
  decide +kernel
theorem cert_17_11 : nodeK lv2 28 268437505 268568577 268568641 = false := by
  decide +kernel
theorem cert_17_12 : nodeK lv2 29 536875009 537006081 537006113 = false := by
  decide +kernel
theorem cert_17 : nodeK lv1 17 131073 131073 131073 = false := by
  apply cut _ _ _ _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_17_1
  · exact fun _ _ => cert_17_2
  · exact fun _ _ => cert_17_3
  · exact fun _ _ => cert_17_4
  · exact fun _ _ => cert_17_5
  · exact fun _ _ => cert_17_6
  · exact fun _ _ => cert_17_7
  · exact fun _ _ => cert_17_8
  · exact fun _ _ => cert_17_9
  · exact fun _ _ => cert_17_10
  · exact fun _ _ => cert_17_11
  · exact fun _ _ => cert_17_12
theorem cert_18_1 : nodeK lv2 19 524291 786435 917507 = false := by
  decide +kernel
theorem cert_18_2 : nodeK lv2 20 1048581 1310725 1376261 = false := by
  decide +kernel
theorem cert_18_3 : nodeK lv2 21 2097161 2359305 2392073 = false := by
  decide +kernel
theorem cert_18_4 : nodeK lv2 22 4194321 4456465 4472849 = false := by
  decide +kernel
theorem cert_18_5 : nodeK lv2 23 8388641 8650785 8658977 = false := by
  decide +kernel
theorem cert_18_6 : nodeK lv2 24 16777281 17039425 17043521 = false := by
  decide +kernel
theorem cert_18_7 : nodeK lv2 25 33554561 33816705 33818753 = false := by
  decide +kernel
theorem cert_18_8 : nodeK lv2 26 67109121 67371265 67372289 = false := by
  decide +kernel
theorem cert_18_9 : nodeK lv2 27 134218241 134480385 134480385 = false := by
  decide +kernel
theorem cert_18_10 : nodeK lv2 28 268436481 268698625 268698881 = false := by
  decide +kernel
theorem cert_18_11 : nodeK lv2 29 536872961 537135105 537135233 = false := by
  decide +kernel
theorem cert_18 : nodeK lv1 18 262145 262145 262145 = false := by
  apply cut _ _ _ _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_18_1
  · exact fun _ _ => cert_18_2
  · exact fun _ _ => cert_18_3
  · exact fun _ _ => cert_18_4
  · exact fun _ _ => cert_18_5
  · exact fun _ _ => cert_18_6
  · exact fun _ _ => cert_18_7
  · exact fun _ _ => cert_18_8
  · exact fun _ _ => cert_18_9
  · exact fun _ _ => cert_18_10
  · exact fun _ _ => cert_18_11
theorem cert_19_1 : nodeK lv2 20 1048579 1572867 1835011 = false := by
  decide +kernel
theorem cert_19_2 : nodeK lv2 21 2097157 2621445 2752517 = false := by
  decide +kernel
theorem cert_19_3 : nodeK lv2 22 4194313 4718601 4784137 = false := by
  decide +kernel
theorem cert_19_4 : nodeK lv2 23 8388625 8912913 8945681 = false := by
  decide +kernel
theorem cert_19_5 : nodeK lv2 24 16777249 17301537 17317921 = false := by
  decide +kernel
theorem cert_19_6 : nodeK lv2 25 33554497 34078785 34086977 = false := by
  decide +kernel
theorem cert_19_7 : nodeK lv2 26 67108993 67633281 67637377 = false := by
  decide +kernel
theorem cert_19_8 : nodeK lv2 27 134217985 134742273 134744321 = false := by
  decide +kernel
theorem cert_19_9 : nodeK lv2 28 268435969 268960257 268961281 = false := by
  decide +kernel
theorem cert_19_10 : nodeK lv2 29 536871937 537396225 537396737 = false := by
  decide +kernel
theorem cert_19 : nodeK lv1 19 524289 524289 524289 = false := by
  apply cut _ _ _ _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_19_1
  · exact fun _ _ => cert_19_2
  · exact fun _ _ => cert_19_3
  · exact fun _ _ => cert_19_4
  · exact fun _ _ => cert_19_5
  · exact fun _ _ => cert_19_6
  · exact fun _ _ => cert_19_7
  · exact fun _ _ => cert_19_8
  · exact fun _ _ => cert_19_9
  · exact fun _ _ => cert_19_10
theorem cert_20_1 : nodeK lv2 21 2097155 3145731 3670019 = false := by
  decide +kernel
theorem cert_20_2 : nodeK lv2 22 4194309 5242885 5505029 = false := by
  decide +kernel
theorem cert_20_3 : nodeK lv2 23 8388617 9437193 9568265 = false := by
  decide +kernel
theorem cert_20_4 : nodeK lv2 24 16777233 17825809 17891345 = false := by
  decide +kernel
theorem cert_20_5 : nodeK lv2 25 33554465 34603041 34635809 = false := by
  decide +kernel
theorem cert_20_6 : nodeK lv2 26 67108929 68157505 68173889 = false := by
  decide +kernel
theorem cert_20_7 : nodeK lv2 27 134217857 135266433 135274625 = false := by
  decide +kernel
theorem cert_20_8 : nodeK lv2 28 268435713 269484289 269488385 = false := by
  decide +kernel
theorem cert_20_9 : nodeK lv2 29 536871425 537920001 537922049 = false := by
  decide +kernel
theorem cert_20 : nodeK lv1 20 1048577 1048577 1048577 = false := by
  apply cut _ _ _ _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_20_1
  · exact fun _ _ => cert_20_2
  · exact fun _ _ => cert_20_3
  · exact fun _ _ => cert_20_4
  · exact fun _ _ => cert_20_5
  · exact fun _ _ => cert_20_6
  · exact fun _ _ => cert_20_7
  · exact fun _ _ => cert_20_8
  · exact fun _ _ => cert_20_9
theorem cert_21_1 : nodeK lv2 22 4194307 6291459 7340035 = false := by
  decide +kernel
theorem cert_21_2 : nodeK lv2 23 8388613 10485765 11010053 = false := by
  decide +kernel
theorem cert_21_3 : nodeK lv2 24 16777225 18874377 19136521 = false := by
  decide +kernel
theorem cert_21_4 : nodeK lv2 25 33554449 35651601 35782673 = false := by
  decide +kernel
theorem cert_21_5 : nodeK lv2 26 67108897 69206049 69271585 = false := by
  decide +kernel
theorem cert_21_6 : nodeK lv2 27 134217793 136314945 136347713 = false := by
  decide +kernel
theorem cert_21_7 : nodeK lv2 28 268435585 270532737 270549121 = false := by
  decide +kernel
theorem cert_21_8 : nodeK lv2 29 536871169 538968321 538976513 = false := by
  decide +kernel
theorem cert_21 : nodeK lv1 21 2097153 2097153 2097153 = false := by
  apply cut _ _ _ _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_21_1
  · exact fun _ _ => cert_21_2
  · exact fun _ _ => cert_21_3
  · exact fun _ _ => cert_21_4
  · exact fun _ _ => cert_21_5
  · exact fun _ _ => cert_21_6
  · exact fun _ _ => cert_21_7
  · exact fun _ _ => cert_21_8
theorem cert_22_1 : nodeK lv2 23 8388611 12582915 14680067 = false := by
  decide +kernel
theorem cert_22_2 : nodeK lv2 24 16777221 20971525 22020101 = false := by
  decide +kernel
theorem cert_22_3 : nodeK lv2 25 33554441 37748745 38273033 = false := by
  decide +kernel
theorem cert_22_4 : nodeK lv2 26 67108881 71303185 71565329 = false := by
  decide +kernel
theorem cert_22_5 : nodeK lv2 27 134217761 138412065 138543137 = false := by
  decide +kernel
theorem cert_22_6 : nodeK lv2 28 268435521 272629825 272695361 = false := by
  decide +kernel
theorem cert_22_7 : nodeK lv2 29 536871041 541065345 541098113 = false := by
  decide +kernel
theorem cert_22 : nodeK lv1 22 4194305 4194305 4194305 = false := by
  apply cut _ _ _ _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_22_1
  · exact fun _ _ => cert_22_2
  · exact fun _ _ => cert_22_3
  · exact fun _ _ => cert_22_4
  · exact fun _ _ => cert_22_5
  · exact fun _ _ => cert_22_6
  · exact fun _ _ => cert_22_7
theorem cert_23_1 : nodeK lv2 24 16777219 25165827 29360131 = false := by
  decide +kernel
theorem cert_23_2 : nodeK lv2 25 33554437 41943045 44040197 = false := by
  decide +kernel
theorem cert_23_3 : nodeK lv2 26 67108873 75497481 76546057 = false := by
  decide +kernel
theorem cert_23_4 : nodeK lv2 27 134217745 142606353 143130641 = false := by
  decide +kernel
theorem cert_23_5 : nodeK lv2 28 268435489 276824097 277086241 = false := by
  decide +kernel
theorem cert_23_6 : nodeK lv2 29 536870977 545259585 545390657 = false := by
  decide +kernel
theorem cert_23 : nodeK lv1 23 8388609 8388609 8388609 = false := by
  apply cut _ _ _ _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_23_1
  · exact fun _ _ => cert_23_2
  · exact fun _ _ => cert_23_3
  · exact fun _ _ => cert_23_4
  · exact fun _ _ => cert_23_5
  · exact fun _ _ => cert_23_6
theorem cert_24_1 : nodeK lv2 25 33554435 50331651 58720259 = false := by
  decide +kernel
theorem cert_24_2 : nodeK lv2 26 67108869 83886085 88080389 = false := by
  decide +kernel
theorem cert_24_3 : nodeK lv2 27 134217737 150994953 153092105 = false := by
  decide +kernel
theorem cert_24_4 : nodeK lv2 28 268435473 285212689 286261265 = false := by
  decide +kernel
theorem cert_24_5 : nodeK lv2 29 536870945 553648161 554172449 = false := by
  decide +kernel
theorem cert_24 : nodeK lv1 24 16777217 16777217 16777217 = false := by
  apply cut _ _ _ _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_24_1
  · exact fun _ _ => cert_24_2
  · exact fun _ _ => cert_24_3
  · exact fun _ _ => cert_24_4
  · exact fun _ _ => cert_24_5
theorem cert_25_1 : nodeK lv2 26 67108867 100663299 117440515 = false := by
  decide +kernel
theorem cert_25_2 : nodeK lv2 27 134217733 167772165 176160773 = false := by
  decide +kernel
theorem cert_25_3 : nodeK lv2 28 268435465 301989897 306184201 = false := by
  decide +kernel
theorem cert_25_4 : nodeK lv2 29 536870929 570425361 572522513 = false := by
  decide +kernel
theorem cert_25 : nodeK lv1 25 33554433 33554433 33554433 = false := by
  apply cut _ _ _ _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_25_1
  · exact fun _ _ => cert_25_2
  · exact fun _ _ => cert_25_3
  · exact fun _ _ => cert_25_4
theorem cert : nodeK lv0 0 1 1 1 = false := by
  apply cut _ _ _ _ _ _ _ _ _ (by decide)
  intro d
  fin_cases d
  · exact dead (by decide +kernel)
  · exact fun _ _ => cert_1
  · exact fun _ _ => cert_2
  · exact fun _ _ => cert_3
  · exact fun _ _ => cert_4
  · exact fun _ _ => cert_5
  · exact fun _ _ => cert_6
  · exact fun _ _ => cert_7
  · exact fun _ _ => cert_8
  · exact fun _ _ => cert_9
  · exact fun _ _ => cert_10
  · exact fun _ _ => cert_11
  · exact fun _ _ => cert_12
  · exact fun _ _ => cert_13
  · exact fun _ _ => cert_14
  · exact fun _ _ => cert_15
  · exact fun _ _ => cert_16
  · exact fun _ _ => cert_17
  · exact fun _ _ => cert_18
  · exact fun _ _ => cert_19
  · exact fun _ _ => cert_20
  · exact fun _ _ => cert_21
  · exact fun _ _ => cert_22
  · exact fun _ _ => cert_23
  · exact fun _ _ => cert_24
  · exact fun _ _ => cert_25
theorem half (p : Nat → Nat) (R : Ruler 11 72 p) (hm : p 5 < 36) : False := by
  have s1 : 10 ≤ p 5 - p 1 := seg R 1 4 (by decide)
  have s2 : 6 ≤ p 5 - p 2 := seg R 2 3 (by decide)
  have s3 : 3 ≤ p 5 - p 3 := seg R 3 2 (by decide)
  have s4 : 1 ≤ p 5 - p 4 := seg R 4 1 (by decide)
  have t6 : 10 ≤ p 10 - p 6 := seg R 6 4 (by decide)
  have t7 : 6 ≤ p 10 - p 7 := seg R 7 3 (by decide)
  have t8 : 3 ≤ p 10 - p 8 := seg R 8 2 (by decide)
  have t9 : 1 ≤ p 10 - p 9 := seg R 9 1 (by decide)
  have top : p 10 < 72 := R.top
  exact refute lv0 (by decide) cert p R
    (LvOK_cons (by decide +kernel) (by decide +kernel) (by decide +kernel) (show p 1 < 26 by omega) (by decide)
    (LvOK_cons (by decide +kernel) (by decide +kernel) (by decide +kernel) (show p 2 < 30 by omega) (by decide)
    (LvOK_cons (by decide +kernel) (by decide +kernel) (by decide +kernel) (show p 3 < 33 by omega) (by decide)
    (LvOK_cons (by decide +kernel) (by decide +kernel) (by decide +kernel) (show p 4 < 35 by omega) (by decide)
    (LvOK_cons (by decide +kernel) (by decide +kernel) (by decide +kernel) (show p 5 < 36 by omega) (by decide)
    (LvOK_cons (by decide +kernel) (by decide +kernel) (by decide +kernel) (show p 6 < 62 by omega) (by decide)
    (LvOK_cons (by decide +kernel) (by decide +kernel) (by decide +kernel) (show p 7 < 66 by omega) (by decide)
    (LvOK_cons (by decide +kernel) (by decide +kernel) (by decide +kernel) (show p 8 < 69 by omega) (by decide)
    (LvOK_cons (by decide +kernel) (by decide +kernel) (by decide +kernel) (show p 9 < 71 by omega) (by decide)
    (LvOK_cons (by decide +kernel) (by decide +kernel) (by decide +kernel) (show p 10 < 72 by omega) (by decide)
    LvOK_nil))))))))))
theorem no_ruler (p : Nat → Nat) (R : Ruler 11 72 p) : False := by
  by_cases h : p 5 < 36
  · exact half p R h
  · have M := mirror R (by decide)
    have top : p 10 < 72 := R.top
    exact half _ M (show p 10 - p 5 < 36 by omega)
theorem main : LowerBound 11 72 := bridge 11 72 (by decide) no_ruler
end G11
theorem Bounds.golomb_11 : Bounds.golomb_11.Statement := G11.main
