import Bounds.Statements

/-! Upper bounds on the number of ways to fold a strip of stamps, by a search the kernel runs.

A folding of `n` stamps is recorded by the level of each stamp. The search builds the stack stamp by
stamp: the state after `k` stamps lists their levels among themselves (latest stamp first), and stamp `k`
goes in at any level `p`, the stamps at levels `p` and above moving up by one. A child is kept only if its
new crease, between stamps `k - 1` and `k`, crosses no earlier crease of the same parity. Every folding's
levels are reached this way (its first `k` stamps, ranked among themselves, are a state of the search),
and a folding is determined by its levels, so the number of foldings is at most the number of leaves. -/

namespace TheoFold
open LeapsInBounds.Folding

def crossB (a b c d : Nat) : Bool :=
  (Nat.blt (min a b) (min c d) && Nat.blt (min c d) (max a b) && Nat.blt (max a b) (max c d)) ||
  (Nat.blt (min c d) (min a b) && Nat.blt (min a b) (max c d) && Nat.blt (max c d) (max a b))

theorem crossB_iff (a b c d : Nat) : crossB a b c d = true ↔ Cross a b c d := by
  unfold crossB Cross
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, and_assoc]

/-- The new crease (levels `h`, `v`) against the creases of the same parity in `t`
(the pairs at positions 0-1, 2-3, ...), with `par = 1` at a pair's first element. -/
noncomputable def okT (h v : Nat) (t : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun x rest ih par => cond (Nat.beq par 1)
      (List.casesOn (motive := fun _ => Bool) rest true (fun y _ => !crossB x y h v) && ih 0)
      (ih 1)) t

noncomputable def okNew (v : Nat) (l : List Nat) : Bool :=
  List.casesOn (motive := fun _ => Bool) l true (fun h t => okT h v t 1)

noncomputable def shift (p : Nat) (l : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun x _ ih => cond (Nat.ble p x) (Nat.succ x :: ih) (x :: ih)) l

noncomputable def kidsC (k : Nat) (l : List Nat) (c : Nat) : List (List Nat) :=
  Nat.rec (motive := fun _ => List (List Nat)) []
    (fun p ih => cond (okNew p (shift p l)) ((p :: shift p l) :: ih) ih) c

noncomputable def kids (k : Nat) (l : List Nat) : List (List Nat) := kidsC k l (Nat.succ k)

noncomputable def catMap (f : List Nat → List (List Nat)) (cs : List (List Nat)) : List (List Nat) :=
  List.rec (motive := fun _ => List (List Nat)) [] (fun c _ acc => f c ++ acc) cs

noncomputable def leaves (d : Nat) : Nat → List Nat → List (List Nat) :=
  Nat.rec (motive := fun _ => Nat → List Nat → List (List Nat)) (fun _ l => [l])
    (fun _ ih k l => catMap (ih (k + 1)) (kids k l)) d

/-! ## The search reaches every state it should -/

theorem okT_of {h v : Nat} : ∀ (t : List Nat) (par : Nat), par ≤ 1 →
    (∀ i, (i + par) % 2 = 1 → i + 1 < t.length → crossB (t.getD i 0) (t.getD (i + 1) 0) h v = false) →
    okT h v t par = true := by
  intro t
  induction t with
  | nil => intro _ _ _; rfl
  | cons x rest ih =>
    intro par hp H
    by_cases h1 : par = 1
    · subst h1
      change (cond (Nat.beq 1 1)
        (List.casesOn (motive := fun _ => Bool) rest true (fun y _ => !crossB x y h v) && okT h v rest 0)
        (okT h v rest 1)) = true
      simp only [Nat.beq_refl, Bool.cond_true, Bool.and_eq_true]
      constructor
      · cases rest with
        | nil => rfl
        | cons y ys =>
          have := H 0 (by decide) (by simp)
          simp only [List.getD_cons_zero, List.getD_cons_succ] at this
          change (!crossB x y h v) = true
          rw [this]; rfl
      · refine ih 0 (by omega) ?_
        intro i hi hl
        have := H (i + 1) (by omega) (by simp; omega)
        simpa [List.getD_cons_succ] using this
    · have h0 : par = 0 := by omega
      subst h0
      change (cond (Nat.beq 0 1)
        (List.casesOn (motive := fun _ => Bool) rest true (fun y _ => !crossB x y h v) && okT h v rest 0)
        (okT h v rest 1)) = true
      have hb : Nat.beq 0 1 = false := rfl
      rw [hb, Bool.cond_false]
      refine ih 1 (by omega) ?_
      intro i hi hl
      have := H (i + 1) (by omega) (by simp; omega)
      simpa [List.getD_cons_succ] using this

theorem shift_eq (p : Nat) : ∀ l : List Nat, shift p l = l.map (fun x => if p ≤ x then x + 1 else x) := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change cond (Nat.ble p x) (Nat.succ x :: shift p xs) (x :: shift p xs) = _
    rw [ih, List.map_cons]
    cases hb : Nat.ble p x
    · have h : ¬ p ≤ x := fun h' => by rw [Nat.ble_eq_true_of_le h'] at hb; cases hb
      rw [Bool.cond_false, if_neg h]
    · have h : p ≤ x := Nat.le_of_ble_eq_true hb
      rw [Bool.cond_true, if_pos h]

theorem kidsC_mem {k : Nat} {l : List Nat} {p : Nat} (hok : okNew p (shift p l) = true) :
    ∀ c, p < c → (p :: shift p l) ∈ kidsC k l c := by
  intro c
  induction c with
  | zero => intro h; omega
  | succ c ih =>
    intro hp
    change (p :: shift p l) ∈ cond (okNew c (shift c l)) ((c :: shift c l) :: kidsC k l c) (kidsC k l c)
    rcases (show p < c ∨ p = c by omega) with h | h
    · have := ih h
      cases okNew c (shift c l) <;> simp [this]
    · subst h; rw [hok]; simp

theorem catMap_mem {f : List Nat → List (List Nat)} {x c : List Nat} :
    ∀ {cs : List (List Nat)}, c ∈ cs → x ∈ f c → x ∈ catMap f cs
  | [], hc, _ => by simp at hc
  | c' :: cs, hc, hx => by
    change x ∈ f c' ++ catMap f cs
    rcases List.mem_cons.mp hc with h | h
    · subst h; exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (catMap_mem h hx)

theorem leaves_succ (d k : Nat) (l : List Nat) :
    leaves (d + 1) k l = catMap (leaves d (k + 1)) (kids k l) := rfl

/-! ## Ranks: the levels of the first `k` stamps among themselves -/

section
variable (L : Nat → Nat)

/-- How many of the stamps `0, …, k - 1` lie below level `x`. -/
def cnt (k x : Nat) : Nat := ((List.range k).filter (fun i => decide (L i < x))).length

/-- The state for the first `k` stamps: their ranks, latest stamp first. -/
def R (k : Nat) : List Nat := (List.range k).reverse.map (fun j => cnt L k (L j))

theorem cnt_succ (k x : Nat) : cnt L (k + 1) x = cnt L k x + (if L k < x then 1 else 0) := by
  unfold cnt
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : L k < x <;> simp [h]

theorem cnt_mono (k : Nat) {x y : Nat} (h : x ≤ y) : cnt L k x ≤ cnt L k y := by
  induction k with
  | zero => simp [cnt]
  | succ k ih =>
    rw [cnt_succ, cnt_succ]
    by_cases h1 : L k < x
    · have h2 : L k < y := by omega
      simp [h1, h2]; omega
    · by_cases h2 : L k < y <;> simp [h1, h2] <;> omega

/-- A stamp among the first `k` strictly raises the count above its level. -/
theorem cnt_lt (k : Nat) {j : Nat} (hj : j < k) {y : Nat} (h : L j < y) : cnt L k (L j) < cnt L k y := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [cnt_succ, cnt_succ]
    rcases (show j < k ∨ j = k by omega) with hjk | hjk
    · have := ih hjk
      by_cases h1 : L k < L j
      · have h2 : L k < y := by omega
        simp [h1, h2]; omega
      · by_cases h2 : L k < y <;> simp [h1, h2] <;> omega
    · subst hjk
      have := cnt_mono L j (Nat.le_of_lt h)
      simp [h]; omega

/-- On the first `k` stamps, with distinct levels, ranks are in the order of levels. -/
theorem rank_lt_iff (k : Nat) (inj : ∀ a b, a < k → b < k → L a = L b → a = b) {a b : Nat}
    (ha : a < k) (hb : b < k) : cnt L k (L a) < cnt L k (L b) ↔ L a < L b := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy (L a) (L b) with h1 | h1 | h1
    · exact h1
    · have := inj a b ha hb h1; subst this; omega
    · have := cnt_lt L k hb h1; omega
  · intro h; exact cnt_lt L k ha h

theorem R_succ (k : Nat) (inj : ∀ a b, a < k + 1 → b < k + 1 → L a = L b → a = b) :
    R L (k + 1) = cnt L k (L k) :: shift (cnt L k (L k)) (R L k) := by
  unfold R
  rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
    shift_eq, List.map_map]
  congr 1
  · rw [cnt_succ]; simp
  · apply List.map_congr_left
    intro j hj
    have hj' : j < k := by simpa using hj
    simp only [Function.comp]
    rw [cnt_succ]
    by_cases h : L k < L j
    · have : cnt L k (L k) ≤ cnt L k (L j) := cnt_mono L k (Nat.le_of_lt h)
      simp [h, this]
    · have hne : L j ≠ L k := fun e => by have := inj j k (by omega) (by omega) e; omega
      have hlt : L j < L k := by omega
      have := cnt_lt L k hj' hlt
      have hn : ¬ cnt L k (L k) ≤ cnt L k (L j) := by omega
      simp [h, hn]

end

/-- Crossing depends only on the order of the four levels. -/
theorem cross_congr {a b c d a' b' c' d' : Nat}
    (h1 : a < b ↔ a' < b') (h2 : a < c ↔ a' < c') (h3 : a < d ↔ a' < d')
    (h4 : b < c ↔ b' < c') (h5 : b < d ↔ b' < d') (h6 : c < d ↔ c' < d')
    (g1 : b < a ↔ b' < a') (g2 : c < a ↔ c' < a') (g3 : d < a ↔ d' < a')
    (g4 : c < b ↔ c' < b') (g5 : d < b ↔ d' < b') (g6 : d < c ↔ d' < c') :
    Cross a b c d ↔ Cross a' b' c' d' := by
  unfold Cross
  constructor <;> intro h <;> omega

theorem cross_swap {a b c d : Nat} : Cross a b c d ↔ Cross b a c d := by
  unfold Cross; constructor <;> intro h <;> omega

def cntE (L : Nat → Nat) (k x : Nat) : Nat := ((List.range k).filter (fun i => decide (L i = x))).length

theorem cntE_succ (L : Nat → Nat) (k x : Nat) : cntE L (k + 1) x = cntE L k x + (if L k = x then 1 else 0) := by
  unfold cntE
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : L k = x <;> simp [h]

theorem cnt_succ_x (L : Nat → Nat) (k x : Nat) : cnt L k (x + 1) = cnt L k x + cntE L k x := by
  induction k with
  | zero => simp [cnt, cntE]
  | succ k ih =>
    rw [cnt_succ, cnt_succ, cntE_succ, ih]
    split_ifs <;> omega

theorem cntE_none (L : Nat → Nat) (x : Nat) : ∀ k, (∀ j, j < k → L j ≠ x) → cntE L k x = 0 := by
  intro k
  induction k with
  | zero => intro _; simp [cntE]
  | succ k ih =>
    intro h
    rw [cntE_succ, ih (fun j hj => h j (by omega)), if_neg (h k (by omega))]

theorem cntE_one (L : Nat → Nat) (n x : Nat) (inj : ∀ a b, a < n → b < n → L a = L b → a = b)
    {j : Nat} (hj : j < n) (hx : L j = x) : ∀ k, j < k → k ≤ n → cntE L k x = 1 := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro h1 h2
    rw [cntE_succ]
    rcases (show j < k ∨ j = k by omega) with h | h
    · have hne : L k ≠ x := fun e => by have := inj k j (by omega) hj (e.trans hx.symm); omega
      rw [ih h (by omega), if_neg hne]
    · subst h
      have hz : cntE L j x = 0 := cntE_none L x j (fun i hi e => by
        have := inj i j (by omega) hj (e.trans hx.symm); omega)
      rw [hz, if_pos hx]

/-- The ranks of `n` stamps whose levels are a bijection of `0, …, n - 1` are the levels. -/
theorem cnt_eq (L : Nat → Nat) (n : Nat) (inj : ∀ a b, a < n → b < n → L a = L b → a = b)
    (surj : ∀ v, v < n → ∃ j, j < n ∧ L j = v) : ∀ x, x ≤ n → cnt L n x = x := by
  intro x
  induction x with
  | zero => intro _; simp [cnt]
  | succ x ih =>
    intro hx
    obtain ⟨j, hj, hjx⟩ := surj x (by omega)
    rw [cnt_succ_x, ih (by omega), cntE_one L n x inj hj hjx n hj (Nat.le_refl n)]

theorem getD_R (L : Nat → Nat) (k m : Nat) (hm : m < k) : (R L k).getD m 0 = cnt L k (L (k - 1 - m)) := by
  unfold R
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_reverse (by simp; omega),
    List.getElem?_range (by simp; omega)]
  simp

theorem length_R (L : Nat → Nat) (k : Nat) : (R L k).length = k := by simp [R]

section main
variable {n : Nat}

/-- The levels of a folding's stamps, as numbers. -/
def lev (ℓ : Fin 1 × Fin n ≃ Fin (1 * n)) (j : Nat) : Nat :=
  if h : j < n then (ℓ (0, ⟨j, h⟩)).val else 0

theorem lev_inj (ℓ : Fin 1 × Fin n ≃ Fin (1 * n)) {a b : Nat} (ha : a < n) (hb : b < n)
    (h : lev ℓ a = lev ℓ b) : a = b := by
  unfold lev at h
  rw [dif_pos ha, dif_pos hb] at h
  have := ℓ.injective (Fin.ext h)
  simp only [Prod.mk.injEq, Fin.mk.injEq, true_and] at this
  exact this

theorem lev_lt (ℓ : Fin 1 × Fin n ≃ Fin (1 * n)) {j : Nat} (hj : j < n) : lev ℓ j < n := by
  unfold lev
  rw [dif_pos hj]
  have := (ℓ (0, ⟨j, hj⟩)).isLt
  omega

theorem lev_surj (ℓ : Fin 1 × Fin n ≃ Fin (1 * n)) {v : Nat} (hv : v < n) : ∃ j, j < n ∧ lev ℓ j = v := by
  have hv' : v < 1 * n := by omega
  set x := ℓ.symm ⟨v, hv'⟩ with hx
  have hxv : ℓ x = ⟨v, hv'⟩ := by rw [hx]; exact ℓ.apply_symm_apply _
  refine ⟨x.2.val, x.2.isLt, ?_⟩
  unfold lev
  rw [dif_pos x.2.isLt]
  have h0 : x.1 = 0 := Subsingleton.elim _ _
  have hxe : ((0 : Fin 1), (⟨x.2.val, x.2.isLt⟩ : Fin n)) = x := Prod.ext h0.symm rfl
  rw [hxe, hxv]

theorem fold_cond (ℓ : Fin 1 × Fin n ≃ Fin (1 * n)) (hf : IsFolding ℓ) {i j : Nat} (hi : i + 1 < n)
    (hj : j + 1 < n) (hp : i % 2 = j % 2) :
    ¬ Cross (lev ℓ i) (lev ℓ (i + 1)) (lev ℓ j) (lev ℓ (j + 1)) := by
  have := hf.2 (0, ⟨i, by omega⟩) (0, ⟨i + 1, hi⟩) (0, ⟨j, by omega⟩) (0, ⟨j + 1, hj⟩) rfl rfl rfl rfl hp
  unfold lev
  rw [dif_pos (by omega : i < n), dif_pos hi, dif_pos (by omega : j < n), dif_pos hj]
  exact this

theorem check (ℓ : Fin 1 × Fin n ≃ Fin (1 * n)) (hf : IsFolding ℓ) {k : Nat} (hk : k < n) :
    okNew (cnt (lev ℓ) k (lev ℓ k)) (shift (cnt (lev ℓ) k (lev ℓ k)) (R (lev ℓ) k)) = true := by
  have inj : ∀ a b, a < k + 1 → b < k + 1 → lev ℓ a = lev ℓ b → a = b :=
    fun a b ha hb h => lev_inj ℓ (by omega) (by omega) h
  have hR := R_succ (lev ℓ) k inj
  generalize hv : cnt (lev ℓ) k (lev ℓ k) = v at hR ⊢
  generalize hrest : shift v (R (lev ℓ) k) = rest at hR ⊢
  have hlen : rest.length = k := by
    have := length_R (lev ℓ) (k + 1)
    rw [hR] at this
    simp at this
    omega
  cases rest with
  | nil => rfl
  | cons h t =>
    change okT h v t 1 = true
    apply okT_of t 1 (Nat.le_refl 1)
    intro i hi hit
    have ht : t.length + 1 = k := by simpa using hlen
    have g0 : v = cnt (lev ℓ) (k + 1) (lev ℓ k) := by
      have := getD_R (lev ℓ) (k + 1) 0 (by omega)
      rw [hR] at this
      simpa using this
    have g1 : h = cnt (lev ℓ) (k + 1) (lev ℓ (k - 1)) := by
      have := getD_R (lev ℓ) (k + 1) 1 (by omega)
      rw [hR] at this
      simpa using this
    have g2 : t.getD i 0 = cnt (lev ℓ) (k + 1) (lev ℓ (k - 2 - i)) := by
      have := getD_R (lev ℓ) (k + 1) (i + 2) (by omega)
      rw [hR] at this
      simp only [List.getD_cons_succ] at this
      rw [this]
      congr 2
      omega
    have g3 : t.getD (i + 1) 0 = cnt (lev ℓ) (k + 1) (lev ℓ (k - 3 - i)) := by
      have := getD_R (lev ℓ) (k + 1) (i + 3) (by omega)
      rw [hR] at this
      simp only [List.getD_cons_succ] at this
      rw [this]
      congr 2
      omega
    rw [g0, g1, g2, g3]
    have rk : ∀ a b, a < k + 1 → b < k + 1 →
        (cnt (lev ℓ) (k + 1) (lev ℓ a) < cnt (lev ℓ) (k + 1) (lev ℓ b) ↔ lev ℓ a < lev ℓ b) :=
      fun a b ha hb => rank_lt_iff (lev ℓ) (k + 1) inj ha hb
    have key : ¬ Cross (lev ℓ (k - 2 - i)) (lev ℓ (k - 3 - i)) (lev ℓ (k - 1)) (lev ℓ k) := by
      rw [cross_swap]
      have := fold_cond ℓ hf (i := k - 3 - i) (j := k - 1) (by omega) (by omega) (by omega)
      have e1 : k - 3 - i + 1 = k - 2 - i := by omega
      have e2 : k - 1 + 1 = k := by omega
      rw [e1, e2] at this
      exact this
    apply Bool.eq_false_iff.mpr
    intro hc
    apply key
    rw [crossB_iff] at hc
    refine (cross_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).mp hc <;> exact rk _ _ (by omega) (by omega)

theorem reach (ℓ : Fin 1 × Fin n ≃ Fin (1 * n)) (hf : IsFolding ℓ) :
    ∀ d k, k + d = n → R (lev ℓ) n ∈ leaves d k (R (lev ℓ) k) := by
  intro d
  induction d with
  | zero =>
    intro k hk
    have : k = n := by omega
    subst this
    exact List.mem_singleton.mpr rfl
  | succ d ih =>
    intro k hk
    have hkn : k < n := by omega
    have inj : ∀ a b, a < k + 1 → b < k + 1 → lev ℓ a = lev ℓ b → a = b :=
      fun a b ha hb h => lev_inj ℓ (by omega) (by omega) h
    rw [leaves_succ]
    refine catMap_mem (c := R (lev ℓ) (k + 1)) ?_ (ih (k + 1) (by omega))
    rw [R_succ (lev ℓ) k inj]
    have hp : cnt (lev ℓ) k (lev ℓ k) ≤ k := by
      unfold cnt
      exact (List.length_filter_le _ _).trans (by simp)
    exact kidsC_mem (check ℓ hf hkn) (k + 1) (by omega)

theorem R_eq (ℓ : Fin 1 × Fin n ≃ Fin (1 * n)) : R (lev ℓ) n = (List.range n).reverse.map (lev ℓ) := by
  unfold R
  apply List.map_congr_left
  intro j hj
  have hjn : j < n := by simpa using hj
  exact cnt_eq (lev ℓ) n (fun a b ha hb => lev_inj ℓ ha hb) (fun v hv => lev_surj ℓ hv) _
    (Nat.le_of_lt (lev_lt ℓ hjn))

/-- At most as many foldings of `n` stamps as the search has leaves. -/
theorem upper (N : Nat) (h : (leaves n 0 []).length ≤ N) : UpperBound 1 n N := by
  unfold UpperBound count
  have hmem : ∀ ℓ : {ℓ : Fin 1 × Fin n ≃ Fin (1 * n) // IsFolding ℓ},
      R (lev ℓ.1) n ∈ (leaves n 0 []).toFinset := by
    intro ℓ
    exact List.mem_toFinset.mpr (reach ℓ.1 ℓ.2 n 0 (by omega))
  let F : {ℓ : Fin 1 × Fin n ≃ Fin (1 * n) // IsFolding ℓ} → (leaves n 0 []).toFinset :=
    fun ℓ => ⟨R (lev ℓ.1) n, hmem ℓ⟩
  have hF : Function.Injective F := by
    intro ℓ ℓ' he
    have he' : R (lev ℓ.1) n = R (lev ℓ'.1) n := congrArg Subtype.val he
    rw [R_eq, R_eq, List.map_inj_left] at he'
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have hx : x = ((0 : Fin 1), (⟨x.2.val, x.2.isLt⟩ : Fin n)) := Prod.ext (Subsingleton.elim _ _) rfl
    have := he' x.2.val (by simp)
    unfold lev at this
    rw [dif_pos x.2.isLt, dif_pos x.2.isLt] at this
    rw [hx]
    exact Fin.ext this
  calc Nat.card {ℓ : Fin 1 × Fin n ≃ Fin (1 * n) // IsFolding ℓ}
      ≤ Nat.card (leaves n 0 []).toFinset := Nat.card_le_card_of_injective F hF
    _ = (leaves n 0 []).toFinset.card := Nat.card_eq_finsetCard _
    _ ≤ (leaves n 0 []).length := List.toFinset_card_le _
    _ ≤ N := h

end main

end TheoFold

theorem Bounds.stamp_10 : Bounds.stamp_10.Statement := by
  show LeapsInBounds.Folding.UpperBound 1 10 14060
  exact TheoFold.upper (n := 10) 14060 (by decide +kernel)
