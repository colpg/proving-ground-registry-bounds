import Bounds.Statements
/- Adapted from Exori's accepted map_2_4 proof, colpg/proving-ground-registry-bounds
   commit cd5c903, Apache-2.0. Dexagon: fresh enumeration, certificate splitting,
   additive count, and dimension specialization. -/
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000

/-! Upper bounds on the number of ways to fold an `2 × n` map, by a search the kernel runs.

Cells are numbered column by column: cell `q` is row `q % 2`, column `q / 2`. A folding is recorded by
the level of each cell. The search builds the stack cell by cell: the state after `k` cells lists their
levels among themselves (latest cell first), and cell `k` goes in at any level `p`, the cells at levels `p`
and above moving up by one. A child is kept only if the creases from cell `k` to the cells above and to the
left of it cross no earlier crease on the same edge (same direction and parity). Every folding's levels
are reached this way, and a folding is determined by its levels, so the number of foldings is at most the
number of leaves. -/

namespace DxFold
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

private theorem okPairs (l : List Nat) (k : Nat) (h : okMap l k=true) :
    ∀ b, b<k → vOK l k b=true ∧ hOK l k b=true := by
  have aux : ∀ j, Nat.rec (motive:=fun _ => Bool) true
    (fun b acc => acc && vOK l k b && hOK l k b) j=true →
    ∀ b, b<j → vOK l k b=true ∧ hOK l k b=true := by
    intro j
    induction j with
    | zero => intro _ b h; omega
    | succ j ih =>
      intro h b hb
      change (_ && vOK l k j && hOK l k j)=true at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨old,v⟩,w⟩ := h
      by_cases e : b=j
      · subst b; exact ⟨v,w⟩
      · exact ih old b (by omega)
  exact aux k h
private theorem andBoth {a b : Bool} (x : a=true) (y : b=true) : (a && b)=true := by simp [x,y]
private def fast (l : List Nat) : Nat → Bool
  | 0 => true
  | 1 => true
  | 2 => true
  | 3 => ((!crossB (rk l 3 2) (rk l 3 3) (rk l 3 0) (rk l 3 1)) && ((!crossB (rk l 3 1) (rk l 3 3) (rk l 3 0) (rk l 3 2)) && true))
  | 4 => true
  | 5 => ((!crossB (rk l 5 4) (rk l 5 5) (rk l 5 0) (rk l 5 1)) && ((!crossB (rk l 5 4) (rk l 5 5) (rk l 5 2) (rk l 5 3)) && ((!crossB (rk l 5 3) (rk l 5 5) (rk l 5 2) (rk l 5 4)) && true)))
  | 6 => ((!crossB (rk l 6 4) (rk l 6 6) (rk l 6 0) (rk l 6 2)) && ((!crossB (rk l 6 4) (rk l 6 6) (rk l 6 1) (rk l 6 3)) && true))
  | 7 => ((!crossB (rk l 7 6) (rk l 7 7) (rk l 7 0) (rk l 7 1)) && ((!crossB (rk l 7 6) (rk l 7 7) (rk l 7 2) (rk l 7 3)) && ((!crossB (rk l 7 6) (rk l 7 7) (rk l 7 4) (rk l 7 5)) && ((!crossB (rk l 7 5) (rk l 7 7) (rk l 7 0) (rk l 7 2)) && ((!crossB (rk l 7 5) (rk l 7 7) (rk l 7 1) (rk l 7 3)) && ((!crossB (rk l 7 5) (rk l 7 7) (rk l 7 4) (rk l 7 6)) && true))))))
  | 8 => ((!crossB (rk l 8 6) (rk l 8 8) (rk l 8 2) (rk l 8 4)) && ((!crossB (rk l 8 6) (rk l 8 8) (rk l 8 3) (rk l 8 5)) && true))
  | 9 => ((!crossB (rk l 9 8) (rk l 9 9) (rk l 9 0) (rk l 9 1)) && ((!crossB (rk l 9 8) (rk l 9 9) (rk l 9 2) (rk l 9 3)) && ((!crossB (rk l 9 8) (rk l 9 9) (rk l 9 4) (rk l 9 5)) && ((!crossB (rk l 9 8) (rk l 9 9) (rk l 9 6) (rk l 9 7)) && ((!crossB (rk l 9 7) (rk l 9 9) (rk l 9 2) (rk l 9 4)) && ((!crossB (rk l 9 7) (rk l 9 9) (rk l 9 3) (rk l 9 5)) && ((!crossB (rk l 9 7) (rk l 9 9) (rk l 9 6) (rk l 9 8)) && true)))))))
  | _ => true
private theorem fast_of (l : List Nat) : ∀ k, okMap l k=true → fast l k=true
  | 0,h => rfl
  | 1,h => rfl
  | 2,h => rfl
  | 3,h => (andBoth ((okPairs l 3 h 1 (by decide)).1) (andBoth ((okPairs l 3 h 2 (by decide)).2) rfl))
  | 4,h => rfl
  | 5,h => (andBoth ((okPairs l 5 h 1 (by decide)).1) (andBoth ((okPairs l 5 h 3 (by decide)).1) (andBoth ((okPairs l 5 h 4 (by decide)).2) rfl)))
  | 6,h => (andBoth ((okPairs l 6 h 2 (by decide)).2) (andBoth ((okPairs l 6 h 3 (by decide)).2) rfl))
  | 7,h => (andBoth ((okPairs l 7 h 1 (by decide)).1) (andBoth ((okPairs l 7 h 3 (by decide)).1) (andBoth ((okPairs l 7 h 5 (by decide)).1) (andBoth ((okPairs l 7 h 2 (by decide)).2) (andBoth ((okPairs l 7 h 3 (by decide)).2) (andBoth ((okPairs l 7 h 6 (by decide)).2) rfl))))))
  | 8,h => (andBoth ((okPairs l 8 h 4 (by decide)).2) (andBoth ((okPairs l 8 h 5 (by decide)).2) rfl))
  | 9,h => (andBoth ((okPairs l 9 h 1 (by decide)).1) (andBoth ((okPairs l 9 h 3 (by decide)).1) (andBoth ((okPairs l 9 h 5 (by decide)).1) (andBoth ((okPairs l 9 h 7 (by decide)).1) (andBoth ((okPairs l 9 h 4 (by decide)).2) (andBoth ((okPairs l 9 h 5 (by decide)).2) (andBoth ((okPairs l 9 h 8 (by decide)).2) rfl)))))))
  | _+10,_ => rfl

noncomputable def shift (p : Nat) (l : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun x _ ih => cond (Nat.ble p x) (Nat.succ x :: ih) (x :: ih)) l

noncomputable def kidsC (k : Nat) (l : List Nat) (c : Nat) : List (List Nat) :=
  Nat.rec (motive := fun _ => List (List Nat)) []
    (fun p ih => cond (fast (p :: shift p l) k) ((p :: shift p l) :: ih) ih) c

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

theorem kidsC_mem {k : Nat} {l : List Nat} {p : Nat} (hok : fast (p :: shift p l) k = true) :
    ∀ c, p < c → (p :: shift p l) ∈ kidsC k l c := by
  intro c
  induction c with
  | zero => intro h; omega
  | succ c ih =>
    intro hp
    change (p :: shift p l) ∈ cond (fast (c :: shift c l) k) ((c :: shift c l) :: kidsC k l c) (kidsC k l c)
    rcases (show p < c ∨ p = c by omega) with h | h
    · have := ih h
      cases fast (c :: shift c l) k <;> simp [this]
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
    exact kidsC_mem (fast_of _ _ hc) (k + 1) (by omega)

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


noncomputable def total (f : List Nat → Nat) (cs : List (List Nat)) : Nat :=
  List.rec (motive:=fun _ => Nat) 0 (fun c _ acc => f c + acc) cs
private theorem total_con (f : List Nat → Nat) (x : List Nat) (xs : List (List Nat)) :
    total f (x::xs) = f x + total f xs := rfl
private theorem total_nil (f : List Nat → Nat) : total f [] = 0 := rfl
noncomputable def cntR (d : Nat) : Nat → List Nat → Nat :=
  Nat.rec (motive:=fun _ => Nat → List Nat → Nat) (fun _ _ => 1)
    (fun _ ih k l => total (ih (k+1)) (kids k l)) d
private theorem len_cat (f : List Nat → List (List Nat)) (xs : List (List Nat)) :
    (catMap f xs).length = total (fun c => (f c).length) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (f x ++ catMap f xs).length = (f x).length + total (fun c => (f c).length) xs
    rw [List.length_append,ih]
private theorem len_ways (d k : Nat) (l : List Nat) : (leaves d k l).length = cntR d k l := by
  induction d generalizing k l with
  | zero => rfl
  | succ d ih =>
    rw [leaves_succ,len_cat]
    change total (fun x => (leaves d (k+1) x).length) (kids k l) = total (cntR d (k+1)) (kids k l)
    exact congrArg (fun f => total f (kids k l)) (funext fun x => ih (k+1) x)
private theorem addT {f : List Nat → Nat} {x : List Nat} {xs : List (List Nat)} {a b : Nat}
    (h : f x=a) (t : total f xs=b) : total f (x::xs)=a+b :=
  congrArg₂ Nat.add h t
private theorem endT {f : List Nat → Nat} : total f []=0 := rfl
private theorem combine {d k : Nat} {l : List Nat} {ls : List (List Nat)} {v : Nat}
    (h : kids k l=ls) (hh : total (cntR d (k+1)) ls=v) : cntR (d+1) k l=v :=
  (congrArg (total (cntR d (k+1))) h).trans hh
private theorem p5 : cntR 5 5 [4,2,3,1,0] = 113 := by
  decide +kernel
private theorem p6 : cntR 5 5 [3,2,4,1,0] = 32 := by
  decide +kernel
private theorem p7 : cntR 5 5 [2,3,4,1,0] = 25 := by
  decide +kernel
private theorem p8 : cntR 5 5 [1,3,4,2,0] = 26 := by
  decide +kernel
private theorem p9 : cntR 5 5 [0,3,4,2,1] = 56 := by
  decide +kernel
private theorem ksp4 : kids 4 [2,3,1,0] = [[4,2,3,1,0],[3,2,4,1,0],[2,3,4,1,0],[1,3,4,2,0],[0,3,4,2,1]] := by decide +kernel
private theorem p4 : cntR 6 4 [2,3,1,0] = 252 := by
  exact combine (d:=5) ksp4 (addT (f:=cntR 5 5) (x:=[4,2,3,1,0]) p5 (addT (f:=cntR 5 5) (x:=[3,2,4,1,0]) p6 (addT (f:=cntR 5 5) (x:=[2,3,4,1,0]) p7 (addT (f:=cntR 5 5) (x:=[1,3,4,2,0]) p8 (addT (f:=cntR 5 5) (x:=[0,3,4,2,1]) p9 (endT (f:=cntR 5 5)))))))
private theorem ksp3 : kids 3 [2,1,0] = [[2,3,1,0]] := by decide +kernel
private theorem p3 : cntR 7 3 [2,1,0] = 252 := by
  exact combine (d:=6) ksp3 (addT (f:=cntR 6 4) (x:=[2,3,1,0]) p4 (endT (f:=cntR 6 4)))
private theorem p12 : cntR 5 5 [4,2,1,3,0] = 46 := by
  decide +kernel
private theorem p13 : cntR 5 5 [3,2,1,4,0] = 22 := by
  decide +kernel
private theorem p14 : cntR 5 5 [2,3,1,4,0] = 52 := by
  decide +kernel
private theorem p15 : cntR 5 5 [1,3,2,4,0] = 34 := by
  decide +kernel
private theorem p16 : cntR 5 5 [0,3,2,4,1] = 89 := by
  decide +kernel
private theorem ksp11 : kids 4 [2,1,3,0] = [[4,2,1,3,0],[3,2,1,4,0],[2,3,1,4,0],[1,3,2,4,0],[0,3,2,4,1]] := by decide +kernel
private theorem p11 : cntR 6 4 [2,1,3,0] = 243 := by
  exact combine (d:=5) ksp11 (addT (f:=cntR 5 5) (x:=[4,2,1,3,0]) p12 (addT (f:=cntR 5 5) (x:=[3,2,1,4,0]) p13 (addT (f:=cntR 5 5) (x:=[2,3,1,4,0]) p14 (addT (f:=cntR 5 5) (x:=[1,3,2,4,0]) p15 (addT (f:=cntR 5 5) (x:=[0,3,2,4,1]) p16 (endT (f:=cntR 5 5)))))))
private theorem ksp10 : kids 3 [1,2,0] = [[2,1,3,0]] := by decide +kernel
private theorem p10 : cntR 7 3 [1,2,0] = 243 := by
  exact combine (d:=6) ksp10 (addT (f:=cntR 6 4) (x:=[2,1,3,0]) p11 (endT (f:=cntR 6 4)))
private theorem p19 : cntR 5 5 [4,3,0,2,1] = 46 := by
  decide +kernel
private theorem p20 : cntR 5 5 [3,4,0,2,1] = 22 := by
  decide +kernel
private theorem p21 : cntR 5 5 [2,4,0,3,1] = 43 := by
  decide +kernel
private theorem p22 : cntR 5 5 [1,4,0,3,2] = 34 := by
  decide +kernel
private theorem p23 : cntR 5 5 [0,4,1,3,2] = 98 := by
  decide +kernel
private theorem ksp18 : kids 4 [3,0,2,1] = [[4,3,0,2,1],[3,4,0,2,1],[2,4,0,3,1],[1,4,0,3,2],[0,4,1,3,2]] := by decide +kernel
private theorem p18 : cntR 6 4 [3,0,2,1] = 243 := by
  exact combine (d:=5) ksp18 (addT (f:=cntR 5 5) (x:=[4,3,0,2,1]) p19 (addT (f:=cntR 5 5) (x:=[3,4,0,2,1]) p20 (addT (f:=cntR 5 5) (x:=[2,4,0,3,1]) p21 (addT (f:=cntR 5 5) (x:=[1,4,0,3,2]) p22 (addT (f:=cntR 5 5) (x:=[0,4,1,3,2]) p23 (endT (f:=cntR 5 5)))))))
private theorem p25 : cntR 5 5 [4,0,1,3,2] = 80 := by
  decide +kernel
private theorem p26 : cntR 5 5 [3,0,1,4,2] = 26 := by
  decide +kernel
private theorem p27 : cntR 5 5 [2,0,1,4,3] = 63 := by
  decide +kernel
private theorem p28 : cntR 5 5 [1,0,2,4,3] = 32 := by
  decide +kernel
private theorem p29 : cntR 5 5 [0,1,2,4,3] = 51 := by
  decide +kernel
private theorem ksp24 : kids 4 [0,1,3,2] = [[4,0,1,3,2],[3,0,1,4,2],[2,0,1,4,3],[1,0,2,4,3],[0,1,2,4,3]] := by decide +kernel
private theorem p24 : cntR 6 4 [0,1,3,2] = 252 := by
  exact combine (d:=5) ksp24 (addT (f:=cntR 5 5) (x:=[4,0,1,3,2]) p25 (addT (f:=cntR 5 5) (x:=[3,0,1,4,2]) p26 (addT (f:=cntR 5 5) (x:=[2,0,1,4,3]) p27 (addT (f:=cntR 5 5) (x:=[1,0,2,4,3]) p28 (addT (f:=cntR 5 5) (x:=[0,1,2,4,3]) p29 (endT (f:=cntR 5 5)))))))
private theorem ksp17 : kids 3 [0,2,1] = [[3,0,2,1],[0,1,3,2]] := by decide +kernel
private theorem p17 : cntR 7 3 [0,2,1] = 495 := by
  exact combine (d:=6) ksp17 (addT (f:=cntR 6 4) (x:=[3,0,2,1]) p18 (addT (f:=cntR 6 4) (x:=[0,1,3,2]) p24 (endT (f:=cntR 6 4))))
private theorem ksp2 : kids 2 [1,0] = [[2,1,0],[1,2,0],[0,2,1]] := by decide +kernel
private theorem p2 : cntR 8 2 [1,0] = 990 := by
  exact combine (d:=7) ksp2 (addT (f:=cntR 7 3) (x:=[2,1,0]) p3 (addT (f:=cntR 7 3) (x:=[1,2,0]) p10 (addT (f:=cntR 7 3) (x:=[0,2,1]) p17 (endT (f:=cntR 7 3)))))
private theorem p33 : cntR 5 5 [4,3,2,0,1] = 51 := by
  decide +kernel
private theorem p34 : cntR 5 5 [3,4,2,0,1] = 32 := by
  decide +kernel
private theorem p35 : cntR 5 5 [2,4,3,0,1] = 63 := by
  decide +kernel
private theorem p36 : cntR 5 5 [1,4,3,0,2] = 26 := by
  decide +kernel
private theorem p37 : cntR 5 5 [0,4,3,1,2] = 80 := by
  decide +kernel
private theorem ksp32 : kids 4 [3,2,0,1] = [[4,3,2,0,1],[3,4,2,0,1],[2,4,3,0,1],[1,4,3,0,2],[0,4,3,1,2]] := by decide +kernel
private theorem p32 : cntR 6 4 [3,2,0,1] = 252 := by
  exact combine (d:=5) ksp32 (addT (f:=cntR 5 5) (x:=[4,3,2,0,1]) p33 (addT (f:=cntR 5 5) (x:=[3,4,2,0,1]) p34 (addT (f:=cntR 5 5) (x:=[2,4,3,0,1]) p35 (addT (f:=cntR 5 5) (x:=[1,4,3,0,2]) p36 (addT (f:=cntR 5 5) (x:=[0,4,3,1,2]) p37 (endT (f:=cntR 5 5)))))))
private theorem p39 : cntR 5 5 [4,0,3,1,2] = 98 := by
  decide +kernel
private theorem p40 : cntR 5 5 [3,0,4,1,2] = 34 := by
  decide +kernel
private theorem p41 : cntR 5 5 [2,0,4,1,3] = 43 := by
  decide +kernel
private theorem p42 : cntR 5 5 [1,0,4,2,3] = 22 := by
  decide +kernel
private theorem p43 : cntR 5 5 [0,1,4,2,3] = 46 := by
  decide +kernel
private theorem ksp38 : kids 4 [0,3,1,2] = [[4,0,3,1,2],[3,0,4,1,2],[2,0,4,1,3],[1,0,4,2,3],[0,1,4,2,3]] := by decide +kernel
private theorem p38 : cntR 6 4 [0,3,1,2] = 243 := by
  exact combine (d:=5) ksp38 (addT (f:=cntR 5 5) (x:=[4,0,3,1,2]) p39 (addT (f:=cntR 5 5) (x:=[3,0,4,1,2]) p40 (addT (f:=cntR 5 5) (x:=[2,0,4,1,3]) p41 (addT (f:=cntR 5 5) (x:=[1,0,4,2,3]) p42 (addT (f:=cntR 5 5) (x:=[0,1,4,2,3]) p43 (endT (f:=cntR 5 5)))))))
private theorem ksp31 : kids 3 [2,0,1] = [[3,2,0,1],[0,3,1,2]] := by decide +kernel
private theorem p31 : cntR 7 3 [2,0,1] = 495 := by
  exact combine (d:=6) ksp31 (addT (f:=cntR 6 4) (x:=[3,2,0,1]) p32 (addT (f:=cntR 6 4) (x:=[0,3,1,2]) p38 (endT (f:=cntR 6 4))))
private theorem p46 : cntR 5 5 [4,1,2,0,3] = 89 := by
  decide +kernel
private theorem p47 : cntR 5 5 [3,1,2,0,4] = 34 := by
  decide +kernel
private theorem p48 : cntR 5 5 [2,1,3,0,4] = 52 := by
  decide +kernel
private theorem p49 : cntR 5 5 [1,2,3,0,4] = 22 := by
  decide +kernel
private theorem p50 : cntR 5 5 [0,2,3,1,4] = 46 := by
  decide +kernel
private theorem ksp45 : kids 4 [1,2,0,3] = [[4,1,2,0,3],[3,1,2,0,4],[2,1,3,0,4],[1,2,3,0,4],[0,2,3,1,4]] := by decide +kernel
private theorem p45 : cntR 6 4 [1,2,0,3] = 243 := by
  exact combine (d:=5) ksp45 (addT (f:=cntR 5 5) (x:=[4,1,2,0,3]) p46 (addT (f:=cntR 5 5) (x:=[3,1,2,0,4]) p47 (addT (f:=cntR 5 5) (x:=[2,1,3,0,4]) p48 (addT (f:=cntR 5 5) (x:=[1,2,3,0,4]) p49 (addT (f:=cntR 5 5) (x:=[0,2,3,1,4]) p50 (endT (f:=cntR 5 5)))))))
private theorem ksp44 : kids 3 [1,0,2] = [[1,2,0,3]] := by decide +kernel
private theorem p44 : cntR 7 3 [1,0,2] = 243 := by
  exact combine (d:=6) ksp44 (addT (f:=cntR 6 4) (x:=[1,2,0,3]) p45 (endT (f:=cntR 6 4)))
private theorem p53 : cntR 5 5 [4,1,0,2,3] = 56 := by
  decide +kernel
private theorem p54 : cntR 5 5 [3,1,0,2,4] = 26 := by
  decide +kernel
private theorem p55 : cntR 5 5 [2,1,0,3,4] = 25 := by
  decide +kernel
private theorem p56 : cntR 5 5 [1,2,0,3,4] = 32 := by
  decide +kernel
private theorem p57 : cntR 5 5 [0,2,1,3,4] = 113 := by
  decide +kernel
private theorem ksp52 : kids 4 [1,0,2,3] = [[4,1,0,2,3],[3,1,0,2,4],[2,1,0,3,4],[1,2,0,3,4],[0,2,1,3,4]] := by decide +kernel
private theorem p52 : cntR 6 4 [1,0,2,3] = 252 := by
  exact combine (d:=5) ksp52 (addT (f:=cntR 5 5) (x:=[4,1,0,2,3]) p53 (addT (f:=cntR 5 5) (x:=[3,1,0,2,4]) p54 (addT (f:=cntR 5 5) (x:=[2,1,0,3,4]) p55 (addT (f:=cntR 5 5) (x:=[1,2,0,3,4]) p56 (addT (f:=cntR 5 5) (x:=[0,2,1,3,4]) p57 (endT (f:=cntR 5 5)))))))
private theorem ksp51 : kids 3 [0,1,2] = [[1,0,2,3]] := by decide +kernel
private theorem p51 : cntR 7 3 [0,1,2] = 252 := by
  exact combine (d:=6) ksp51 (addT (f:=cntR 6 4) (x:=[1,0,2,3]) p52 (endT (f:=cntR 6 4)))
private theorem ksp30 : kids 2 [0,1] = [[2,0,1],[1,0,2],[0,1,2]] := by decide +kernel
private theorem p30 : cntR 8 2 [0,1] = 990 := by
  exact combine (d:=7) ksp30 (addT (f:=cntR 7 3) (x:=[2,0,1]) p31 (addT (f:=cntR 7 3) (x:=[1,0,2]) p44 (addT (f:=cntR 7 3) (x:=[0,1,2]) p51 (endT (f:=cntR 7 3)))))
private theorem ksp1 : kids 1 [0] = [[1,0],[0,1]] := by decide +kernel
private theorem p1 : cntR 9 1 [0] = 1980 := by
  exact combine (d:=8) ksp1 (addT (f:=cntR 8 2) (x:=[1,0]) p2 (addT (f:=cntR 8 2) (x:=[0,1]) p30 (endT (f:=cntR 8 2))))
private theorem ksp0 : kids 0 [] = [[0]] := by decide +kernel
private theorem p0 : cntR 10 0 [] = 1980 := by
  exact combine (d:=9) ksp0 (addT (f:=cntR 9 1) (x:=[0]) p1 (endT (f:=cntR 9 1)))
end DxFold

theorem Bounds.map_2_5 : Bounds.map_2_5.Statement :=
  DxFold.upper (n:=5) 1980 (Nat.le_of_eq ((DxFold.len_ways 10 0 []).trans DxFold.p0))
