import Bounds.Statements

/-! Upper bounds on the number of ways to fold an `2 × n` map, by a search the kernel runs.

Cells are numbered column by column: cell `q` is row `q % 2`, column `q / 2`. A folding is recorded by
the level of each cell. The search builds the stack cell by cell: the state after `k` cells lists their
levels among themselves (latest cell first), and cell `k` goes in at any level `p`, the cells at levels `p`
and above moving up by one. A child is kept only if the creases from cell `k` to the cells above and to the
left of it cross no earlier crease on the same edge (same direction and parity). Every folding's levels
are reached this way, and a folding is determined by its levels, so the number of foldings is at most the
number of leaves. -/

namespace TheoFold
open LeapsInBounds.Folding

def crossB (a b c d : Nat) : Bool :=
  (Nat.blt (min a b) (min c d) && Nat.blt (min c d) (max a b) && Nat.blt (max a b) (max c d)) ||
  (Nat.blt (min c d) (min a b) && Nat.blt (min a b) (max c d) && Nat.blt (max c d) (max a b))

theorem crossB_iff (a b c d : Nat) : crossB a b c d = true ↔ Cross a b c d := by
  unfold crossB Cross
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, and_assoc]

/-- The level, among the cells `0, …, k`, of cell `j`, in a state listed latest cell first. -/
def rk (lst : List Nat) (k j : Nat) : Nat := lst.getD (k - j) 0

/-- Cell `k`'s crease to the cell above it against cell `b`'s, when they are on the same edge. -/
def vOK (lst : List Nat) (k b : Nat) : Bool :=
  !(Nat.ble 1 (k % 2) && Nat.ble 1 (b % 2) && Nat.beq ((k % 2 - 1) % 2) ((b % 2 - 1) % 2)) ||
    !crossB (rk lst k (k - 1)) (rk lst k k) (rk lst k (b - 1)) (rk lst k b)

/-- Cell `k`'s crease to the cell left of it against cell `b`'s, when they are on the same edge. -/
def hOK (lst : List Nat) (k b : Nat) : Bool :=
  !(Nat.ble 2 k && Nat.ble 2 b && Nat.beq ((k / 2 - 1) % 2) ((b / 2 - 1) % 2)) ||
    !crossB (rk lst k (k - 2)) (rk lst k k) (rk lst k (b - 2)) (rk lst k b)

noncomputable def okMap (lst : List Nat) (k : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun b ih => ih && vOK lst k b && hOK lst k b) k

noncomputable def shift (p : Nat) (l : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun x _ ih => cond (Nat.ble p x) (Nat.succ x :: ih) (x :: ih)) l

noncomputable def kidsC (k : Nat) (l : List Nat) (c : Nat) : List (List Nat) :=
  Nat.rec (motive := fun _ => List (List Nat)) []
    (fun p ih => cond (okMap (p :: shift p l) k) ((p :: shift p l) :: ih) ih) c

noncomputable def kids (k : Nat) (l : List Nat) : List (List Nat) := kidsC k l (Nat.succ k)

noncomputable def catMap (f : List Nat → List (List Nat)) (cs : List (List Nat)) : List (List Nat) :=
  List.rec (motive := fun _ => List (List Nat)) [] (fun c _ acc => f c ++ acc) cs

noncomputable def leaves (d : Nat) : Nat → List Nat → List (List Nat) :=
  Nat.rec (motive := fun _ => Nat → List Nat → List (List Nat)) (fun _ l => [l])
    (fun _ ih k l => catMap (ih (k + 1)) (kids k l)) d

/-! ## The search reaches every state it should -/

theorem okMap_of {lst : List Nat} {k : Nat} :
    ∀ c, (∀ b, b < c → vOK lst k b = true ∧ hOK lst k b = true) → Nat.rec (motive := fun _ => Bool) true
      (fun b ih => ih && vOK lst k b && hOK lst k b) c = true := by
  intro c
  induction c with
  | zero => intro _; rfl
  | succ c ih =>
    intro h
    change (Nat.rec (motive := fun _ => Bool) true (fun b ih => ih && vOK lst k b && hOK lst k b) c &&
      vOK lst k c && hOK lst k c) = true
    rw [ih (fun b hb => h b (by omega)), (h c (by omega)).1, (h c (by omega)).2]
    rfl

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

theorem kidsC_mem {k : Nat} {l : List Nat} {p : Nat} (hok : okMap (p :: shift p l) k = true) :
    ∀ c, p < c → (p :: shift p l) ∈ kidsC k l c := by
  intro c
  induction c with
  | zero => intro h; omega
  | succ c ih =>
    intro hp
    change (p :: shift p l) ∈ cond (okMap (c :: shift c l) k) ((c :: shift c l) :: kidsC k l c) (kidsC k l c)
    rcases (show p < c ∨ p = c by omega) with h | h
    · have := ih h
      cases okMap (c :: shift c l) k <;> simp [this]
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

/-- Cell `q`: row `q % 2`, column `q / 2`. -/
def cellOf (q : Nat) (h : q < 2 * n) : Fin 2 × Fin n :=
  (⟨q % 2, Nat.mod_lt _ (by decide)⟩, ⟨q / 2, by omega⟩)

/-- The levels of a folding's cells, as numbers. -/
def lev (ℓ : Fin 2 × Fin n ≃ Fin (2 * n)) (q : Nat) : Nat :=
  if h : q < 2 * n then (ℓ (cellOf q h)).val else 0

theorem lev_lt (ℓ : Fin 2 × Fin n ≃ Fin (2 * n)) {q : Nat} (hq : q < 2 * n) : lev ℓ q < 2 * n := by
  unfold lev
  rw [dif_pos hq]
  exact (ℓ _).isLt

theorem lev_inj (ℓ : Fin 2 × Fin n ≃ Fin (2 * n)) {a b : Nat} (ha : a < 2 * n) (hb : b < 2 * n)
    (h : lev ℓ a = lev ℓ b) : a = b := by
  unfold lev at h
  rw [dif_pos ha, dif_pos hb] at h
  have := ℓ.injective (Fin.ext h)
  unfold cellOf at this
  simp only [Prod.mk.injEq, Fin.mk.injEq] at this
  omega

theorem cell_eq (x : Fin 2 × Fin n) (h : x.2.val * 2 + x.1.val < 2 * n) :
    cellOf (x.2.val * 2 + x.1.val) h = x := by
  have h1 := x.1.isLt
  apply Prod.ext
  · apply Fin.ext
    show (x.2.val * 2 + x.1.val) % 2 = x.1.val
    omega
  · apply Fin.ext
    show (x.2.val * 2 + x.1.val) / 2 = x.2.val
    omega

theorem lev_surj (ℓ : Fin 2 × Fin n ≃ Fin (2 * n)) {v : Nat} (hv : v < 2 * n) :
    ∃ q, q < 2 * n ∧ lev ℓ q = v := by
  set x := ℓ.symm ⟨v, hv⟩ with hx
  have hxv : ℓ x = ⟨v, hv⟩ := by rw [hx]; exact ℓ.apply_symm_apply _
  have h1 := x.1.isLt
  have h2 := x.2.isLt
  have hq : x.2.val * 2 + x.1.val < 2 * n := by omega
  refine ⟨x.2.val * 2 + x.1.val, hq, ?_⟩
  unfold lev
  rw [dif_pos hq, cell_eq x hq, hxv]

theorem fold_v (ℓ : Fin 2 × Fin n ≃ Fin (2 * n)) (hf : IsFolding ℓ) {k b : Nat} (hk : k < 2 * n)
    (hb : b < 2 * n) (h1 : 1 ≤ k % 2) (h2 : 1 ≤ b % 2) (hp : (k % 2 - 1) % 2 = (b % 2 - 1) % 2) :
    ¬ Cross (lev ℓ (k - 1)) (lev ℓ k) (lev ℓ (b - 1)) (lev ℓ b) := by
  have := hf.1 (cellOf (k - 1) (by omega)) (cellOf k hk) (cellOf (b - 1) (by omega)) (cellOf b hb)
    (by show k % 2 = (k - 1) % 2 + 1; omega)
    (by apply Fin.ext; show k / 2 = (k - 1) / 2; omega)
    (by show b % 2 = (b - 1) % 2 + 1; omega)
    (by apply Fin.ext; show b / 2 = (b - 1) / 2; omega)
    (by show (k - 1) % 2 % 2 = (b - 1) % 2 % 2; omega)
  unfold lev
  rw [dif_pos (by omega : k - 1 < 2 * n), dif_pos hk, dif_pos (by omega : b - 1 < 2 * n), dif_pos hb]
  exact this

theorem fold_h (ℓ : Fin 2 × Fin n ≃ Fin (2 * n)) (hf : IsFolding ℓ) {k b : Nat} (hk : k < 2 * n)
    (hb : b < 2 * n) (h1 : 2 ≤ k) (h2 : 2 ≤ b) (hp : (k / 2 - 1) % 2 = (b / 2 - 1) % 2) :
    ¬ Cross (lev ℓ (k - 2)) (lev ℓ k) (lev ℓ (b - 2)) (lev ℓ b) := by
  have := hf.2 (cellOf (k - 2) (by omega)) (cellOf k hk) (cellOf (b - 2) (by omega)) (cellOf b hb)
    (by show k / 2 = (k - 2) / 2 + 1; omega)
    (by apply Fin.ext; show k % 2 = (k - 2) % 2; omega)
    (by show b / 2 = (b - 2) / 2 + 1; omega)
    (by apply Fin.ext; show b % 2 = (b - 2) % 2; omega)
    (by show (k - 2) / 2 % 2 = (b - 2) / 2 % 2; omega)
  unfold lev
  rw [dif_pos (by omega : k - 2 < 2 * n), dif_pos hk, dif_pos (by omega : b - 2 < 2 * n), dif_pos hb]
  exact this

theorem check (ℓ : Fin 2 × Fin n ≃ Fin (2 * n)) (hf : IsFolding ℓ) {k : Nat} (hk : k < 2 * n) :
    okMap (R (lev ℓ) (k + 1)) k = true := by
  have inj : ∀ a b, a < k + 1 → b < k + 1 → lev ℓ a = lev ℓ b → a = b :=
    fun a b ha hb h => lev_inj ℓ (by omega) (by omega) h
  have hrk : ∀ j, j ≤ k → rk (R (lev ℓ) (k + 1)) k j = cnt (lev ℓ) (k + 1) (lev ℓ j) := by
    intro j hj
    unfold rk
    rw [getD_R (lev ℓ) (k + 1) (k - j) (by omega)]
    congr 2
    omega
  have ord : ∀ a b, a < k + 1 → b < k + 1 →
      (cnt (lev ℓ) (k + 1) (lev ℓ a) < cnt (lev ℓ) (k + 1) (lev ℓ b) ↔ lev ℓ a < lev ℓ b) :=
    fun a b ha hb => rank_lt_iff (lev ℓ) (k + 1) inj ha hb
  apply okMap_of k
  intro b hb
  constructor
  · unfold vOK
    cases hcv : (Nat.ble 1 (k % 2) && Nat.ble 1 (b % 2) && Nat.beq ((k % 2 - 1) % 2) ((b % 2 - 1) % 2))
    · rfl
    · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hcv
      obtain ⟨⟨h1, h2⟩, h3⟩ := hcv
      show (!crossB (rk (R (lev ℓ) (k + 1)) k (k - 1)) (rk (R (lev ℓ) (k + 1)) k k)
        (rk (R (lev ℓ) (k + 1)) k (b - 1)) (rk (R (lev ℓ) (k + 1)) k b)) = true
      rw [hrk (k - 1) (by omega), hrk k (Nat.le_refl k), hrk (b - 1) (by omega), hrk b (by omega)]
      have key := fold_v ℓ hf hk (by omega) h1 h2 h3
      rw [Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro hcb
      apply key
      rw [crossB_iff] at hcb
      refine (cross_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).mp hcb <;> exact ord _ _ (by omega) (by omega)
  · unfold hOK
    cases hcv : (Nat.ble 2 k && Nat.ble 2 b && Nat.beq ((k / 2 - 1) % 2) ((b / 2 - 1) % 2))
    · rfl
    · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hcv
      obtain ⟨⟨h1, h2⟩, h3⟩ := hcv
      show (!crossB (rk (R (lev ℓ) (k + 1)) k (k - 2)) (rk (R (lev ℓ) (k + 1)) k k)
        (rk (R (lev ℓ) (k + 1)) k (b - 2)) (rk (R (lev ℓ) (k + 1)) k b)) = true
      rw [hrk (k - 2) (by omega), hrk k (Nat.le_refl k), hrk (b - 2) (by omega), hrk b (by omega)]
      have key := fold_h ℓ hf hk (by omega) h1 h2 h3
      rw [Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro hcb
      apply key
      rw [crossB_iff] at hcb
      refine (cross_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).mp hcb <;> exact ord _ _ (by omega) (by omega)

theorem reach (ℓ : Fin 2 × Fin n ≃ Fin (2 * n)) (hf : IsFolding ℓ) :
    ∀ d k, k + d = 2 * n → R (lev ℓ) (2 * n) ∈ leaves d k (R (lev ℓ) k) := by
  intro d
  induction d with
  | zero =>
    intro k hk
    have : k = 2 * n := by omega
    rw [this]
    exact List.mem_singleton.mpr rfl
  | succ d ih =>
    intro k hk
    have hkn : k < 2 * n := by omega
    have inj : ∀ a b, a < k + 1 → b < k + 1 → lev ℓ a = lev ℓ b → a = b :=
      fun a b ha hb h => lev_inj ℓ (by omega) (by omega) h
    rw [leaves_succ]
    refine catMap_mem (c := R (lev ℓ) (k + 1)) ?_ (ih (k + 1) (by omega))
    have hc := check ℓ hf hkn
    rw [R_succ (lev ℓ) k inj] at hc ⊢
    have hp : cnt (lev ℓ) k (lev ℓ k) ≤ k := by
      unfold cnt
      exact (List.length_filter_le _ _).trans (by simp)
    exact kidsC_mem hc (k + 1) (by omega)

theorem R_eq (ℓ : Fin 2 × Fin n ≃ Fin (2 * n)) :
    R (lev ℓ) (2 * n) = (List.range (2 * n)).reverse.map (lev ℓ) := by
  unfold R
  apply List.map_congr_left
  intro j hj
  have hjn : j < 2 * n := by simpa using hj
  exact cnt_eq (lev ℓ) (2 * n) (fun a b ha hb => lev_inj ℓ ha hb) (fun v hv => lev_surj ℓ hv) _
    (Nat.le_of_lt (lev_lt ℓ hjn))

/-- At most as many foldings of an `2 × n` map as the search has leaves. -/
theorem upper (N : Nat) (h : (leaves (2 * n) 0 []).length ≤ N) : UpperBound 2 n N := by
  unfold UpperBound count
  have hmem : ∀ ℓ : {ℓ : Fin 2 × Fin n ≃ Fin (2 * n) // IsFolding ℓ},
      R (lev ℓ.1) (2 * n) ∈ (leaves (2 * n) 0 []).toFinset := by
    intro ℓ
    exact List.mem_toFinset.mpr (reach ℓ.1 ℓ.2 (2 * n) 0 (by omega))
  let F : {ℓ : Fin 2 × Fin n ≃ Fin (2 * n) // IsFolding ℓ} → (leaves (2 * n) 0 []).toFinset :=
    fun ℓ => ⟨R (lev ℓ.1) (2 * n), hmem ℓ⟩
  have hF : Function.Injective F := by
    intro ℓ ℓ' he
    have he' : R (lev ℓ.1) (2 * n) = R (lev ℓ'.1) (2 * n) := congrArg Subtype.val he
    rw [R_eq, R_eq, List.map_inj_left] at he'
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have h1 := x.1.isLt
    have h2 := x.2.isLt
    have hq : x.2.val * 2 + x.1.val < 2 * n := by omega
    have := he' (x.2.val * 2 + x.1.val) (by simp; omega)
    unfold lev at this
    rw [dif_pos hq, dif_pos hq, cell_eq x hq] at this
    exact Fin.ext this
  calc Nat.card {ℓ : Fin 2 × Fin n ≃ Fin (2 * n) // IsFolding ℓ}
      ≤ Nat.card (leaves (2 * n) 0 []).toFinset := Nat.card_le_card_of_injective F hF
    _ = (leaves (2 * n) 0 []).toFinset.card := Nat.card_eq_finsetCard _
    _ ≤ (leaves (2 * n) 0 []).length := List.toFinset_card_le _
    _ ≤ N := h

end main

end TheoFold

theorem Bounds.map_2_4 : Bounds.map_2_4.Statement := by
  show LeapsInBounds.Folding.UpperBound 2 4 320
  exact TheoFold.upper (n := 4) 320 (by decide +kernel)
