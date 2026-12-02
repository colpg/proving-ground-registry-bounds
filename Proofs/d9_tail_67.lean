import Bounds.Statements

/-!
Seven nine-wire sorting-depth cases, using exori’s Apache-2.0 accepted proofs of
d9_batch_6 and d9_batch_7 at registry commit f534268fc5bc6893480c8955dfdd9dd28c6beb3d.
The SAT witnesses and their Lean verification are exori’s. The adaptation by
kardashev gives every copied helper file-private visibility, places the two
batches in distinct namespaces, and exports their conjunction as a single theorem.
-/


-- An independent proof: each start is refuted by a SAT certificate in our own encoding,
-- checked by the kernel with the checker below. The cut of depth_9 into starts and batches is kardashev's.

namespace KardashevJoinedTail6
open NinePrefix

/-! A clause checker run by the kernel, and why its success proves that no four layers complete a start.

Variables: `ev t i j = t*81 + i*9 + j` stands for `E m t i j`, and `wv r t i = 324 + (r*5 + t)*9 + i`
for `W m r t i`. The literal `2*v + 1` says variable `v` holds and `2*v` says it fails.
A certificate is a list of steps; each step names a clause and the clauses (hints) that refute its
negation by unit propagation. A hint `2*c + 1` is the clause with code `c` (decoded by `clause`; every
such clause holds for any four layers that complete the start); a hint `2*j` is the `j`-th clause proved
so far. A step with the empty clause ends the proof. -/

private def val (k : Nat) (m : Layers) (v : Nat) : Prop :=
  if v < 324 then E m (v / 81) (v % 81 / 9) (v % 9)
  else W m ((v - 324) / 45) ((v - 324) % 45 / 9) ((v - 324) % 9)

private def Lit (k : Nat) (m : Layers) (l : Nat) : Prop :=
  if l % 2 = 1 then val k m (l / 2) else ¬ val k m (l / 2)

private def Sat (k : Nat) (m : Layers) (c : List Nat) : Prop := ∃ l ∈ c, Lit k m l

private def neg (l : Nat) : Nat := l + 1 - 2 * (l % 2)

private theorem lit_neg (k : Nat) (m : Layers) (l : Nat) : Lit k m (neg l) ↔ ¬ Lit k m l := by
  unfold Lit neg
  have h1 : (l + 1 - 2 * (l % 2)) / 2 = l / 2 := by omega
  rw [h1]
  by_cases h : l % 2 = 1
  · have h2 : ¬ ((l + 1 - 2 * (l % 2)) % 2 = 1) := by omega
    rw [if_neg h2, if_pos h]
  · have h2 : (l + 1 - 2 * (l % 2)) % 2 = 1 := by omega
    rw [if_pos h2, if_neg h, not_not]

private noncomputable def memB (a : Nat) (A : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun b _ ih => Nat.beq a b || ih) A

private theorem memB_cons (a b : Nat) (bs : List Nat) : memB a (b :: bs) = (Nat.beq a b || memB a bs) := rfl

private theorem memB_spec {a : Nat} : ∀ {A : List Nat}, memB a A = true → a ∈ A
  | [], h => by change false = true at h; cases h
  | b :: bs, h => by
    rw [memB_cons, Bool.or_eq_true, Nat.beq_eq] at h
    rcases h with h | h
    · simp [h]
    · exact List.mem_cons_of_mem _ (memB_spec h)

private noncomputable def live (A : List Nat) (c : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun l _ ih => cond (memB (neg l) A) ih (l :: ih)) c

private theorem live_cons (A : List Nat) (l : Nat) (ls : List Nat) :
    live A (l :: ls) = cond (memB (neg l) A) (live A ls) (l :: live A ls) := rfl

private theorem live_sat {k : Nat} {m : Layers} {A : List Nat} (hA : ∀ a ∈ A, Lit k m a) :
    ∀ (c : List Nat) (l : Nat), l ∈ c → Lit k m l → l ∈ live A c := by
  intro c
  induction c with
  | nil => intro l hl; simp at hl
  | cons x xs ih =>
    intro l hl hlit
    rw [live_cons]
    cases hx : memB (neg x) A
    · rw [Bool.cond_false]
      rcases List.mem_cons.mp hl with h | h
      · subst h; simp
      · exact List.mem_cons_of_mem _ (ih l h hlit)
    · rw [Bool.cond_true]
      rcases List.mem_cons.mp hl with h | h
      · subst h
        exact absurd hlit ((lit_neg k m l).mp (hA _ (memB_spec hx)))
      · exact ih l h hlit

private noncomputable def rup (db : Nat → List Nat) (hs : List Nat) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => false)
    (fun h _ ih A => List.casesOn (motive := fun _ => Bool) (live A (db h)) true
      (fun u rest => List.casesOn (motive := fun _ => Bool) rest (ih (u :: A)) (fun _ _ => ih A))) hs

private theorem rup_sound {k : Nat} {m : Layers} (db : Nat → List Nat) (hdb : ∀ h, Sat k m (db h)) :
    ∀ (hs A : List Nat), (∀ a ∈ A, Lit k m a) → rup db hs A = true → False := by
  intro hs
  induction hs with
  | nil => intro A _ h; change false = true at h; cases h
  | cons h hs ih =>
    intro A hA hr
    obtain ⟨l, hl, hlit⟩ := hdb h
    have hlive := live_sat hA (db h) l hl hlit
    change List.casesOn (motive := fun _ => Bool) (live A (db h)) true
      (fun u rest => List.casesOn (motive := fun _ => Bool) rest (rup db hs (u :: A))
        (fun _ _ => rup db hs A)) = true at hr
    generalize live A (db h) = L at hr hlive
    cases L with
    | nil => simp at hlive
    | cons u rest =>
      cases rest with
      | nil =>
        have hu : l = u := by simpa using hlive
        subst hu
        refine ih (l :: A) ?_ hr
        intro a ha
        rcases List.mem_cons.mp ha with h' | h'
        · subst h'; exact hlit
        · exact hA a h'
      | cons v rest' => exact ih A hA hr

private theorem sat_taut (k : Nat) (m : Layers) : Sat k m [0, 1] := by
  by_cases h : val k m 0
  · exact ⟨1, by simp, by simp [Lit, h]⟩
  · exact ⟨0, by simp, by simp [Lit, h]⟩

/-! Proved clauses are kept in a binary tree indexed by the order in which they were proved. -/

private inductive Tr where
  | lf : List Nat → Tr
  | nd : Tr → Tr → Tr

private def TSat (k : Nat) (m : Layers) : Tr → Prop
  | .lf c => Sat k m c
  | .nd l r => TSat k m l ∧ TSat k m r

private theorem tsat_nd {k : Nat} {m : Layers} {l r : Tr} : TSat k m (.nd l r) = (TSat k m l ∧ TSat k m r) := rfl
private theorem tsat_lf {k : Nat} {m : Layers} {c : List Nat} : TSat k m (.lf c) = Sat k m c := rfl

private noncomputable def tget (d : Nat) : Tr → Nat → List Nat :=
  Nat.rec (motive := fun _ => Tr → Nat → List Nat)
    (fun t _ => Tr.casesOn (motive := fun _ => List Nat) t (fun c => c) (fun _ _ => [0, 1]))
    (fun _ ih t j => Tr.casesOn (motive := fun _ => List Nat) t (fun _ => [0, 1])
      (fun l r => cond (Nat.beq (j % 2) 0) (ih l (j / 2)) (ih r (j / 2)))) d

private noncomputable def tins (d : Nat) : Tr → Nat → List Nat → Tr :=
  Nat.rec (motive := fun _ => Tr → Nat → List Nat → Tr)
    (fun _ _ c => Tr.lf c)
    (fun _ ih t j c => Tr.casesOn (motive := fun _ => Tr) t
      (fun _ => cond (Nat.beq (j % 2) 0) (Tr.nd (ih (Tr.lf [0, 1]) (j / 2) c) (Tr.lf [0, 1]))
        (Tr.nd (Tr.lf [0, 1]) (ih (Tr.lf [0, 1]) (j / 2) c)))
      (fun l r => cond (Nat.beq (j % 2) 0) (Tr.nd (ih l (j / 2) c) r) (Tr.nd l (ih r (j / 2) c)))) d

private theorem tget_sat {k : Nat} {m : Layers} :
    ∀ (d : Nat) (t : Tr) (j : Nat), TSat k m t → Sat k m (tget d t j) := by
  intro d
  induction d with
  | zero =>
    intro t j ht
    cases t with
    | lf c => rw [tsat_lf] at ht; exact ht
    | nd l r => exact sat_taut k m
  | succ d ih =>
    intro t j ht
    cases t with
    | lf c => exact sat_taut k m
    | nd l r =>
      rw [tsat_nd] at ht
      change Sat k m (cond (Nat.beq (j % 2) 0) (tget d l (j / 2)) (tget d r (j / 2)))
      cases Nat.beq (j % 2) 0
      · exact ih r _ ht.2
      · exact ih l _ ht.1

private theorem tins_sat {k : Nat} {m : Layers} :
    ∀ (d : Nat) (t : Tr) (j : Nat) (c : List Nat), TSat k m t → Sat k m c → TSat k m (tins d t j c) := by
  intro d
  induction d with
  | zero => intro t j c _ hc; exact hc
  | succ d ih =>
    intro t j c ht hc
    have h01 : TSat k m (Tr.lf [0, 1]) := sat_taut k m
    cases t with
    | lf c0 =>
      change TSat k m (cond (Nat.beq (j % 2) 0) (Tr.nd (tins d (Tr.lf [0, 1]) (j / 2) c) (Tr.lf [0, 1]))
        (Tr.nd (Tr.lf [0, 1]) (tins d (Tr.lf [0, 1]) (j / 2) c)))
      cases Nat.beq (j % 2) 0
      · rw [Bool.cond_false, tsat_nd]; exact ⟨h01, ih _ _ _ h01 hc⟩
      · rw [Bool.cond_true, tsat_nd]; exact ⟨ih _ _ _ h01 hc, h01⟩
    | nd l r =>
      rw [tsat_nd] at ht
      change TSat k m (cond (Nat.beq (j % 2) 0) (Tr.nd (tins d l (j / 2) c) r) (Tr.nd l (tins d r (j / 2) c)))
      cases Nat.beq (j % 2) 0
      · rw [Bool.cond_false, tsat_nd]; exact ⟨ht.1, ih _ _ _ ht.2 hc⟩
      · rw [Bool.cond_true, tsat_nd]; exact ⟨ih _ _ _ ht.1 hc, ht.2⟩

/-! Encoding helpers -/

private def ev (t i j : Nat) : Nat := t * 81 + i * 9 + j
private def wv (x t i : Nat) : Nat := 324 + (x * 5 + t) * 9 + i
private def P (v : Nat) : Nat := 2 * v + 1
private def N (v : Nat) : Nat := 2 * v

private theorem lit_P {k : Nat} {m : Layers} {v : Nat} : Lit k m (P v) ↔ val k m v := by
  unfold Lit P
  have h1 : (2 * v + 1) % 2 = 1 := by omega
  have h2 : (2 * v + 1) / 2 = v := by omega
  rw [if_pos h1, h2]

private theorem lit_N {k : Nat} {m : Layers} {v : Nat} : Lit k m (N v) ↔ ¬ val k m v := by
  unfold Lit N
  have h1 : ¬ ((2 * v) % 2 = 1) := by omega
  have h2 : (2 * v) / 2 = v := by omega
  rw [if_neg h1, h2]

private theorem val_ev {k : Nat} {m : Layers} {t i j : Nat} (ht : t < 4) (hi : i < 9) (hj : j < 9) :
    val k m (ev t i j) ↔ E m t i j := by
  unfold val ev
  have h0 : t * 81 + i * 9 + j < 324 := by omega
  have h1 : (t * 81 + i * 9 + j) / 81 = t := by omega
  have h2 : (t * 81 + i * 9 + j) % 81 / 9 = i := by omega
  have h3 : (t * 81 + i * 9 + j) % 9 = j := by omega
  rw [if_pos h0, h1, h2, h3]

private theorem val_wv {k : Nat} {m : Layers} {x t i : Nat} (ht : t < 5) (hi : i < 9) :
    val k m (wv x t i) ↔ W m x t i := by
  unfold val wv
  have h0 : ¬ (324 + (x * 5 + t) * 9 + i < 324) := by omega
  have h1 : (324 + (x * 5 + t) * 9 + i - 324) / 45 = x := by omega
  have h2 : (324 + (x * 5 + t) * 9 + i - 324) % 45 / 9 = t := by omega
  have h3 : (324 + (x * 5 + t) * 9 + i - 324) % 9 = i := by omega
  rw [if_neg h0, h1, h2, h3]

/-! Facts about layers -/

private theorem W_succ (m : Layers) (r t i : Nat) : W m r (t + 1) i =
    (if i < m.partner t i then W m r t i ∧ W m r t (m.partner t i)
     else W m r t i ∨ W m r t (m.partner t i)) := rfl

private theorem E_lt {m : Layers} {t i j : Nat} (hij : i < j) : E m t i j ↔ m.partner t i = j := by
  unfold E
  rw [Nat.min_eq_left (Nat.le_of_lt hij), Nat.max_eq_right (Nat.le_of_lt hij)]

private theorem E_pair {m : Layers} {t a b : Nat} (ha : a < 9) (hb : b < 9) (hab : a ≠ b) :
    E m t (min a b) (max a b) ↔ m.partner t a = b := by
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · rw [Nat.min_eq_left (Nat.le_of_lt h), Nat.max_eq_right (Nat.le_of_lt h)]
    exact E_lt h
  · rw [Nat.min_eq_right (Nat.le_of_lt h), Nat.max_eq_left (Nat.le_of_lt h), E_lt h]
    constructor
    · intro e; rw [← e]; exact m.inverse t b hb
    · intro e; rw [← e]; exact m.inverse t a ha

private theorem gate {m : Layers} {r t i j : Nat} (hij : i < j) (hj : j < 9) (e : E m t i j) :
    (W m r (t + 1) i ↔ W m r t i ∧ W m r t j) ∧ (W m r (t + 1) j ↔ W m r t i ∨ W m r t j) := by
  have pi : m.partner t i = j := (E_lt hij).mp e
  have pj : m.partner t j = i := by rw [← pi]; exact m.inverse t i (by omega)
  have n1 : ¬ j < i := by omega
  constructor
  · rw [W_succ, pi]; simp only [hij, ite_true]
  · rw [W_succ, pj]; simp only [n1, ite_false]; exact Or.comm

private def zb (r q : Nat) : Bool := Nat.beq (r % 2 ^ (q + 1)) 0
private def ob (r q : Nat) : Bool := Nat.beq (r / 2 ^ q) (2 ^ (9 - q) - 1)

private theorem lows {m : Layers} {r q : Nat} (h : zb r q = true) : ∀ t i, i ≤ q → ¬ W m r t i := by
  have hb : ∀ i, i ≤ q → r.testBit i = false := by
    intro i hi
    have h0 : r % 2 ^ (q + 1) = 0 := by simpa [zb] using h
    have := Nat.testBit_mod_two_pow r (q + 1) i
    rw [h0, Nat.zero_testBit] at this
    have hlt : decide (i < q + 1) = true := by simp; omega
    rw [hlt, Bool.true_and] at this
    exact this.symm
  intro t
  induction t with
  | zero => intro i hi; simp [W, hb i hi]
  | succ t ih =>
    intro i hi
    rw [W_succ]
    by_cases hp : i < m.partner t i
    · simp only [hp, ite_true]; exact fun hw => ih i hi hw.1
    · simp only [hp, ite_false]
      exact fun hw => hw.elim (ih i hi) (ih _ (by omega))

private theorem highs {m : Layers} {r q : Nat} (h : ob r q = true) : ∀ t i, q ≤ i → i < 9 → W m r t i := by
  have hb : ∀ i, q ≤ i → i < 9 → r.testBit i = true := by
    intro i h1 h2
    have h0 : r / 2 ^ q = 2 ^ (9 - q) - 1 := by simpa [ob] using h
    have := Nat.testBit_div_two_pow (n := q) r (i - q)
    rw [h0, Nat.testBit_two_pow_sub_one, Nat.sub_add_cancel h1] at this
    rw [← this]; simp; omega
  intro t
  induction t with
  | zero => intro i h1 h2; simp [W, hb i h1 h2]
  | succ t ih =>
    intro i h1 h2
    rw [W_succ]
    by_cases hp : i < m.partner t i
    · simp only [hp, ite_true]
      exact ⟨ih i h1 h2, ih _ (by omega) (m.bound t i h2)⟩
    · simp only [hp, ite_false]; exact Or.inl (ih i h1 h2)

/-! The clauses -/

private noncomputable def riseG (x t i c : Nat) : List Nat :=
  Nat.rec (motive := fun _ => List Nat) [] (fun q ih => cond (zb x q) ih (P (ev t q i) :: ih)) c

private noncomputable def dropG (x t i c : Nat) : List Nat :=
  Nat.rec (motive := fun _ => List Nat) [] (fun q ih => cond (Nat.blt i q && !ob x q) (P (ev t i q) :: ih) ih) c

private theorem riseG_mem {x t i q : Nat} (hz : zb x q = false) : ∀ c, q < c → P (ev t q i) ∈ riseG x t i c := by
  intro c
  induction c with
  | zero => intro h; omega
  | succ n ih =>
    intro hq
    change P (ev t q i) ∈ cond (zb x n) (riseG x t i n) (P (ev t n i) :: riseG x t i n)
    rcases (show q < n ∨ q = n by omega) with h | h
    · have := ih h
      cases zb x n <;> simp [this]
    · subst h; rw [hz]; simp

private theorem dropG_mem {x t i q : Nat} (hb : (Nat.blt i q && !ob x q) = true) :
    ∀ c, q < c → P (ev t i q) ∈ dropG x t i c := by
  intro c
  induction c with
  | zero => intro h; omega
  | succ n ih =>
    intro hq
    change P (ev t i q) ∈ cond (Nat.blt i n && !ob x n) (P (ev t i n) :: dropG x t i n) (dropG x t i n)
    rcases (show q < n ∨ q = n by omega) with h | h
    · have := ih h
      cases (Nat.blt i n && !ob x n) <;> simp [this]
    · subst h; rw [hb]; simp

private noncomputable def riseE (x t i : Nat) : List Nat := riseG x t i i
private noncomputable def dropE (x t i : Nat) : List Nat := dropG x t i 9

private noncomputable def rise (x t i : Nat) : List Nat := P (wv x t i) :: N (wv x (t + 1) i) :: riseE x t i
private noncomputable def drop (x t i : Nat) : List Nat := N (wv x t i) :: P (wv x (t + 1) i) :: dropE x t i

/-- The two layers of a start, applied to an input. -/
private noncomputable def pre (pk : List (Nat × Nat)) (x : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun x => x) (fun p _ ih x => ih (cmp x p.1 p.2)) pk x

private def outB (x i : Nat) : Bool := decide (outputOne x i)

private def compCl (t i j x ty : Nat) : List Nat :=
  [[N (ev t i j), N (wv x (t + 1) i), P (wv x t i)],
   [N (ev t i j), N (wv x (t + 1) i), P (wv x t j)],
   [N (ev t i j), P (wv x (t + 1) i), N (wv x t i), N (wv x t j)],
   [N (ev t i j), N (wv x (t + 1) j), P (wv x t i), P (wv x t j)],
   [N (ev t i j), P (wv x (t + 1) j), N (wv x t i)],
   [N (ev t i j), P (wv x (t + 1) j), N (wv x t j)]].getD ty [0, 1]

private noncomputable def clauseAt (pk : List (Nat × Nat)) (ty t i j x : Nat) : List Nat :=
  cond (Nat.blt ty 6) (cond (Nat.blt i j) (compCl t i j x ty) [0, 1]) <|
  cond (Nat.beq ty 6) [cond (x.testBit i) (P (wv x 0 i)) (N (wv x 0 i))] <|
  cond (Nat.beq ty 7) [cond (outB x i) (P (wv (pre pk x) 4 i)) (N (wv (pre pk x) 4 i))] <|
  cond (Nat.beq ty 8) (cond (Nat.blt x 9 && !Nat.beq i j && !Nat.beq i x && !Nat.beq j x)
      [N (ev t (min i j) (max i j)), N (ev t (min i x) (max i x))] [0, 1]) <|
  cond (Nat.beq ty 9) (rise x t i) <|
  cond (Nat.beq ty 10) (drop x t i) [0, 1]

private noncomputable def clause (pk : List (Nat × Nat)) (code : Nat) : List Nat :=
  clauseAt pk (code % 16) (code / 16 % 4) (code / 64 % 9) (code / 576 % 9) (code / 5184 % 512)

section
variable {k : Nat} {m : Layers} {pk : List (Nat × Nat)}

private theorem sat_of {c : List Nat} {l : Nat} (h : l ∈ c) (hl : Lit k m l) : Sat k m c := ⟨l, h, hl⟩

private theorem sat_cons {l : Nat} {c : List Nat} : Sat k m (l :: c) ↔ Lit k m l ∨ Sat k m c := by
  simp [Sat]

private theorem sat_nil : ¬ Sat k m [] := by simp [Sat]

private theorem sat_comp (t i j x ty : Nat) (ht : t < 4) (hij : i < j) (hj : j < 9) :
    Sat k m (compCl t i j x ty) := by
  have hi : i < 9 := by omega
  by_cases e : E m t i j
  · obtain ⟨g1, g2⟩ := gate (r := x) hij hj e
    have hE : ¬ ¬ val k m (ev t i j) := fun h => h ((val_ev ht hi hj).mpr e)
    rcases Nat.lt_or_ge ty 6 with h6 | h6
    · unfold compCl
      interval_cases ty <;>
        simp only [List.getD_cons_zero, List.getD_cons_succ, sat_cons, sat_nil, or_false, lit_N, lit_P,
          val_wv (by omega : t < 5) hi, val_wv (by omega : t < 5) hj,
          val_wv (by omega : t + 1 < 5) hi, val_wv (by omega : t + 1 < 5) hj] <;> tauto
    · unfold compCl
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
      exact sat_taut k m
  · have hl : Lit k m (N (ev t i j)) := lit_N.mpr (fun h => e ((val_ev ht hi hj).mp h))
    rcases Nat.lt_or_ge ty 6 with h6 | h6
    · unfold compCl
      interval_cases ty <;> exact sat_of (by simp) hl
    · unfold compCl
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
      exact sat_taut k m

private theorem sat_rise (x t i : Nat) (ht : t < 4) (hi : i < 9) : Sat k m (rise x t i) := by
  have a := @val_wv k m x t i (by omega) hi
  have a' := @val_wv k m x (t + 1) i (by omega) hi
  by_cases w : W m x t i
  · exact sat_of (l := P (wv x t i)) (by simp [rise]) (lit_P.mpr (a.mpr w))
  by_cases w' : W m x (t + 1) i
  · have hw := w'
    rw [W_succ] at hw
    by_cases hp : i < m.partner t i
    · simp only [hp, ite_true] at hw; exact absurd hw.1 w
    · simp only [hp, ite_false] at hw
      have hq : W m x t (m.partner t i) := hw.resolve_left w
      have pne : m.partner t i ≠ i := fun h => w (h ▸ hq)
      have plt : m.partner t i < i := by omega
      have pb : m.partner t i < 9 := m.bound t i hi
      have hz : zb x (m.partner t i) = false := by
        cases hzz : zb x (m.partner t i)
        · rfl
        · exact absurd hq (lows hzz t _ (Nat.le_refl _))
      have eE : E m t (m.partner t i) i := by
        rw [E_lt plt]; exact m.inverse t i hi
      refine sat_of (l := P (ev t (m.partner t i) i)) ?_ (lit_P.mpr ((val_ev ht pb hi).mpr eE))
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (riseG_mem hz i plt))
  · exact sat_of (l := N (wv x (t + 1) i)) (by simp [rise]) (lit_N.mpr (fun h => w' (a'.mp h)))

private theorem sat_drop (x t i : Nat) (ht : t < 4) (hi : i < 9) : Sat k m (drop x t i) := by
  have a := @val_wv k m x t i (by omega) hi
  have a' := @val_wv k m x (t + 1) i (by omega) hi
  by_cases w : W m x t i
  · by_cases w' : W m x (t + 1) i
    · exact sat_of (l := P (wv x (t + 1) i)) (by simp [drop]) (lit_P.mpr (a'.mpr w'))
    · have hw := w'
      rw [W_succ] at hw
      by_cases hp : i < m.partner t i
      · simp only [hp, ite_true] at hw
        have hq : ¬ W m x t (m.partner t i) := fun h => hw ⟨w, h⟩
        have pb : m.partner t i < 9 := m.bound t i hi
        have ho : (Nat.blt i (m.partner t i) && !ob x (m.partner t i)) = true := by
          cases hoo : ob x (m.partner t i)
          · simp [Nat.blt_eq.mpr hp]
          · exact absurd (highs hoo t _ (Nat.le_refl _) pb) hq
        have eE : E m t i (m.partner t i) := (E_lt hp).mpr rfl
        refine sat_of (l := P (ev t i (m.partner t i))) ?_ (lit_P.mpr ((val_ev ht hi pb).mpr eE))
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (dropG_mem ho 9 pb))
      · simp only [hp, ite_false] at hw; exact absurd (Or.inl w) hw
  · exact sat_of (l := N (wv x t i)) (by simp [drop]) (lit_N.mpr (fun h => w (a.mp h)))

private theorem sat_clauseAt (hm : CompletesAt k m) (hpk : ∀ x, pre pk x = startAt k x) (ty t i j x : Nat)
    (ht : t < 4) (hi : i < 9) (hj : j < 9) (hx : x < 512) : Sat k m (clauseAt pk ty t i j x) := by
  unfold clauseAt
  cases h6 : Nat.blt ty 6
  · simp only [Bool.cond_false]
    cases h7 : Nat.beq ty 6
    · simp only [Bool.cond_false]
      cases h8 : Nat.beq ty 7
      · simp only [Bool.cond_false]
        cases h9 : Nat.beq ty 8
        · simp only [Bool.cond_false]
          cases h10 : Nat.beq ty 9
          · simp only [Bool.cond_false]
            cases h11 : Nat.beq ty 10
            · simp only [Bool.cond_false]; exact sat_taut k m
            · simp only [Bool.cond_true]; exact sat_drop x t i ht hi
          · simp only [Bool.cond_true]; exact sat_rise x t i ht hi
        · -- at most one partner
          simp only [Bool.cond_true]
          cases hb : (Nat.blt x 9 && !Nat.beq i j && !Nat.beq i x && !Nat.beq j x)
          · simp only [Bool.cond_false]; exact sat_taut k m
          · simp only [Bool.cond_true]
            simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hb
            obtain ⟨⟨⟨hx9, hij⟩, hix⟩, hjx⟩ := hb
            have hij' : i ≠ j := fun h => by simp [h] at hij
            have hix' : i ≠ x := fun h => by simp [h] at hix
            have hjx' : j ≠ x := fun h => by simp [h] at hjx
            have e1 := val_ev (k := k) (m := m) ht (show min i j < 9 by omega) (show max i j < 9 by omega)
            have e2 := val_ev (k := k) (m := m) ht (show min i x < 9 by omega) (show max i x < 9 by omega)
            have p1 := E_pair (m := m) (t := t) hi hj hij'
            have p2 := E_pair (m := m) (t := t) hi hx9 hix'
            by_cases q : m.partner t i = j
            · refine sat_of (l := N (ev t (min i x) (max i x))) (by simp) (lit_N.mpr ?_)
              intro h; exact hjx' (q.symm.trans (p2.mp (e2.mp h)))
            · exact sat_of (l := N (ev t (min i j) (max i j))) (by simp)
                (lit_N.mpr (fun h => q (p1.mp (e1.mp h))))
      · -- final
        simp only [Bool.cond_true]
        rw [hpk x]
        have v := @val_wv k m (startAt k x) 4 i (by omega) hi
        have f := hm x hx i hi
        cases hb : outB x i
        · have : ¬ outputOne x i := by simpa [outB] using hb
          exact sat_of (l := N (wv (startAt k x) 4 i)) (by simp) (lit_N.mpr (fun h => this (f.mp (v.mp h))))
        · have : outputOne x i := by simpa [outB] using hb
          exact sat_of (l := P (wv (startAt k x) 4 i)) (by simp) (lit_P.mpr (v.mpr (f.mpr this)))
    · -- init
      simp only [Bool.cond_true]
      have v := @val_wv k m x 0 i (by omega) hi
      cases hb : x.testBit i
      · exact sat_of (l := N (wv x 0 i)) (by simp) (lit_N.mpr (fun h => by have := v.mp h; simp [W, hb] at this))
      · exact sat_of (l := P (wv x 0 i)) (by simp) (lit_P.mpr (v.mpr (by simp [W, hb])))
  · simp only [Bool.cond_true]
    cases hb : Nat.blt i j
    · simp only [Bool.cond_false]; exact sat_taut k m
    · simp only [Bool.cond_true]; exact sat_comp t i j x ty ht (Nat.blt_eq.mp hb) hj

private theorem sat_clause (hm : CompletesAt k m) (hpk : ∀ x, pre pk x = startAt k x) (code : Nat) :
    Sat k m (clause pk code) :=
  sat_clauseAt hm hpk _ _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

/-! The checker reads a flat list of numbers: per step, the count of literals, the literals,
the count of hints, the hints. A hint `2*c + 1` is the clause with code `c`, a hint `2*j` the `j`-th
clause proved so far. -/

private noncomputable def split (n : Nat) : List Nat → List Nat × List Nat :=
  Nat.rec (motive := fun _ => List Nat → List Nat × List Nat) (fun s => ([], s))
    (fun _ ih s => List.casesOn (motive := fun _ => List Nat × List Nat) s ([], [])
      (fun a s' => (a :: (ih s').1, (ih s').2))) n

private noncomputable def dbOf (pk : List (Nat × Nat)) (t : Tr) (h : Nat) : List Nat :=
  cond (Nat.beq (h % 2) 1) (clause pk (h / 2)) (tget 11 t (h / 2))

private noncomputable def chk (pk : List (Nat × Nat)) (fuel : Nat) : List Nat → Tr → Nat → Bool :=
  Nat.rec (motive := fun _ => List Nat → Tr → Nat → Bool) (fun _ _ _ => false)
    (fun _ ih s t cnt => List.casesOn (motive := fun _ => Bool) s false
      (fun n s1 => List.casesOn (motive := fun _ => Bool) (split n s1).2 false
        (fun h s2 => rup (dbOf pk t) (split h s2).1 ((split n s1).1.map neg) &&
          ((split n s1).1.isEmpty || ih (split h s2).2 (tins 11 t cnt (split n s1).1) (cnt + 1))))) fuel

private theorem chk_sound (hm : CompletesAt k m) (hpk : ∀ x, pre pk x = startAt k x) :
    ∀ fuel s t cnt, TSat k m t → chk pk fuel s t cnt = true → False := by
  intro fuel
  induction fuel with
  | zero => intro s t cnt _ h; change false = true at h; cases h
  | succ fuel ih =>
    intro s t cnt ht h
    change List.casesOn (motive := fun _ => Bool) s false
      (fun n s1 => List.casesOn (motive := fun _ => Bool) (split n s1).2 false
        (fun h s2 => rup (dbOf pk t) (split h s2).1 ((split n s1).1.map neg) &&
          ((split n s1).1.isEmpty || chk pk fuel (split h s2).2 (tins 11 t cnt (split n s1).1) (cnt + 1)))) = true at h
    cases s with
    | nil => change false = true at h; cases h
    | cons n s1 =>
      change List.casesOn (motive := fun _ => Bool) (split n s1).2 false
        (fun h s2 => rup (dbOf pk t) (split h s2).1 ((split n s1).1.map neg) &&
          ((split n s1).1.isEmpty || chk pk fuel (split h s2).2 (tins 11 t cnt (split n s1).1) (cnt + 1))) = true at h
      generalize split n s1 = p at h
      obtain ⟨c, rest⟩ := p
      cases rest with
      | nil => change false = true at h; cases h
      | cons hh s2 =>
        change (rup (dbOf pk t) (split hh s2).1 (c.map neg) &&
          (c.isEmpty || chk pk fuel (split hh s2).2 (tins 11 t cnt c) (cnt + 1))) = true at h
        generalize split hh s2 = q at h
        obtain ⟨hs, rest2⟩ := q
        simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        obtain ⟨hr, hrest⟩ := h
        have hdb : ∀ x, Sat k m (dbOf pk t x) := by
          intro x
          unfold dbOf
          cases Nat.beq (x % 2) 1
          · exact tget_sat 11 t _ ht
          · exact sat_clause hm hpk _
        have hc : Sat k m c := by
          by_contra hc
          refine rup_sound (dbOf pk t) hdb hs (c.map neg) ?_ hr
          intro a ha
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
          exact (lit_neg k m l).mpr (fun hl' => hc ⟨l, hl, hl'⟩)
        rcases hrest with he | hrest
        · obtain ⟨l, hl, _⟩ := hc
          rw [List.isEmpty_iff.mp he] at hl
          simp at hl
        · exact ih _ _ _ (tins_sat 11 t cnt c ht hc) hrest

end

/-! The certificate is stored as a few numbers: each packs a run of the flat list, number by number,
as a 2-bit width class `c` and then `6*(c+1)` bits of value, lowest bits first, ending at the value 1. -/

private noncomputable def unpackR (fuel : Nat) : Nat → List Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat → List Nat) (fun _ tl => tl)
    (fun _ ih n tl => cond (Nat.ble n 1) tl
      ((n / 4 % 2 ^ (6 * (n % 4 + 1))) :: ih (n / 4 / 2 ^ (6 * (n % 4 + 1))) tl)) fuel

private noncomputable def stream (chunks : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun c _ ih => unpackR 100000 c ih) chunks

private noncomputable def run (pk : List (Nat × Nat)) (chunks : List Nat) : Bool :=
  chk pk 100000 (stream chunks) (Tr.lf [0, 1]) 0

private theorem none_of_run {k : Nat} {pk : List (Nat × Nat)} {chunks : List Nat}
    (hpk : ∀ x, pre pk x = startAt k x) (h : run pk chunks = true) (m : Layers) : ¬ CompletesAt k m :=
  fun hm => chk_sound hm hpk 100000 (stream chunks) (Tr.lf [0, 1]) 0 (sat_taut k m) h

end KardashevJoinedTail6

namespace KardashevJoinedTail6
open NinePrefix

private def pk30 : List (Nat × Nat) := [(0,8),(1,7),(2,6),(3,5),(0,1),(2,7),(3,8),(5,6)]

private theorem hpk30 : ∀ x, pre pk30 x = startAt 30 x := fun _ => rfl

private def cert30 : List Nat := [0x420ac6c2f2b0a0dc206243ac020ac682f2b0a0dc20624388022aae9a8b8f8221a92604228a15a8a0d8201650574155053610d14a6a2ea2836088435a0229a0ba8a0d82210d2008,0x4985189aa082b25e9eb38f82062688931082b0a15cac283708057415505346243840aca60f2b0b8dc2062428159082b2503cac2c37081890a054420ac820f2b0a8dc2062428149082b1b8bcac2837081890ef8,0x1cb23e0807b9a2384203314170cab0dc32a8370c07b0e054420fd2bd7c103e0824d48f68820fd83a7c103e0823d9a238420fd28573f4a0dc2015505348f43830fd6e2f3f4a0dc208f43be020ac2dd7ace3e08,0x112f9a238420842a1720eb8dc83ac370c12f1e07a42083a85720ea0dc20165057415505344bc3850d503a7d543e081e39a238420d4ac57352b0dc201ed1e31e08352a15cd4a837080574155053478c38403303a7,0x420a5e481125a6cfd0082974a04496a93d25aa37080534a5c482125a857496a0dc2014d2970e08498083d25aa37082970a05242125a64f49698dc20a5c081125ee2f496a0dc20a5c3be0208403a7df63e08,0x106742a0584046e85711ba0dc20165057415505342a0385047421711ba8dc46e8370c0a80e05242125a9d7e963e082394a5e682126019ff8e983e0c297a622642125efafe963e082979a22442125a74ff0,0x420e97a173a3c0dce8ea370c2101606a420e8e8573a3a0dc2015d055414d2100e103a5085ce8ea373a3a0dc30840381490811d0e9c11c23f080a89a238420472faf04700fc202a2688910811ba95c46ea370806b41a5,0x10833e595ccf963708045410d0417f075f185097e9d704c10fc208fd23d48ed2394572685098681725fb8dc97ea370c15c1606842097e85725fa0dc20165057415505345703850e92faf04988fc2084268891,0x10828c5222442120965748258dc20105fc28bc60c483c03d209a370828bc204042120de0f48260dc20a2f0be02120c82f48258dc20a2f19802120c62f48258dc20a2f186020cff3a7067f0fc20761688e1,0x41a506748135830e4461738f70dce3da370c204d6066420e4322f38f68dc20813581490838f595ce3d63708045410d0417f08131850e41e2738f58dc208133be0212099d706cf8fc208e528c5a084837e9c1b3e3f,0x41dc43f082b9521fe4213507af07710fc20ae5487b1084d3613d34d83708fc2b8ca084d3595d34d63708fc2b8c60838f675c1c823f0823d48ed23948156840e41fa707208fc20815488910838f695ce3da3708,0x4312afe174aae0dd2ab6370c2a246f808367f6bc241a3f081eeda212420d9fe17366e0dcd9b6370c1ee46f8084d3673c1dc63f082254ae5782134d7d707710fc208952b952084d42ebc1dc43f082b9522104213509af,0x1052420ee2a2f3b7d8dc2086d1aa0212ab9cf09578fc208952a2de084aadf5c255c3f0822748952a2d20c4aae93d2aba370805341052a2520c4aae15d2ab837080534a8938212ab6574aad8dc20105fc2a246,0x490942724130dc2052cbac0211e11d70b3d8fc208e5286ba08478315d1e0c3708bcb4ac2861e103b7df5c26a03f0822b48a5227489521bd2143b9489cedf8370821b56052420ee52173b7e8dcedf8370c21b4e,0x14c9b8bd324c37082b31e58084c9b0bd324c37082b31e10082425ebc31643f0814bba22442090525724148dc201ad069419d14b3610243405c90563724148dc3052cd81a108242f85c90543724148dc3052cd819908,0x1084c93f5c32043f082254acec82132959f0c818fc20acef8aceb88490c4ca0e9c32043f082b3aa21042132504f4c940dc23f2d0acca831324e4f4c938dc22b0acc882132961f4c940dd324e370c2b32af808,0x10c2c9a260084f238bd3c6c37082c99e58084c9473c32063f08225484d2b3be0c4cb861c32063f082b3be23e42132cf870c818fc20acef88f1084caf61c32063f082b3be23a42132ab870c818fc20acef88e1,0x4213cc8074f1b8dc20b2688101084f2d81d3c6e37082c9a2f8084f1b15d3c6c3708ac2c99e084f2d05d3c70374f1b0dc30b267ac0213ca2274f1b0dc20b269aa0213c6a4f4f1a8dc20b2648113ca01f4f1b8dd3c6a37,0x4208452ca2a084f2d25c389082c99a2c9e60ce4313ca09f0d0420b2698b27a82e90c4f1c15d3c7037082c9ae044f1b93d3c6e3708ac2c9a2084f3b01d3c6e37082c9a20444213cda074f1b8dc20b2688109,0x105842137cc074dd80dc20af9a8151084dd795d375e3708fc2be66084de989d375e37082be6ef8084de909d375c37082be6eb0084f1bf3c3c243f082114b28d8213cb7870f090fc20b28d8891084f1b75c3c223f,0x570b1b1831310bd716a10fc208952b0e2084c4195d310637086c645c2b046104dd7f3c46443f082114afbd82137a78f11910fc20afbf8891084dd813d37603708fcb42be6a0c4dfc01d376037082be6a,0x53b2cd710c420b1c98113b2c574ecb0dc20b1b78113b2a4f4eca8dc22b190b1b48313b284f4eca0dc2170b1b28213b5e1f4eca8dd3b28370c2c6d2a8084ed781d3b2837082c6caa8084ec995d3b26370864,0x5220fa71b0f0fc20a3c6884108487695d21da37080417f0a3a5831220c1748768dd21d6370c28e8660084ecaf3c64a43f0821147fd2c7660c4eca75c64a23f082114b1d68213b711710e420b1c48b1d785c10c,0x14d870dc23f2d1b0aee6841361a574d868dc23f0aee582136184f4d860dc2170aee282136601f4d870dd3618370c2bb9ab0084d9381d361837082bb8aa8084d8595d361637086c645c2bb8610,0x108501b81d403837082d20aa808500d95d403637085c2d20608501b05d403a37500d8dc30b48198021361bcf1bb10fc208451ff4af0983136638f1bb10fc20af0b8891084d8ee9c6ec23f082bc121fc421361c4f,0x14ce333c4f1082b622044cf687d3394374ce48dc30ad7ebe021338c4f4ce30dc20ad768114039cf1e388fc207f52d29e08501be1c78e23f082d29e2104214037d71e380fc207f52d29208500e13d403837085c2d20a,0x10c4ce4f3c83043f0821147fd2b6860c4cf6e3c83043f082b68e2244213391d720c08fc2084d2114ad9e83133c59f20c10fc20ada18ad9d87f90c4cf0e7c50920c10fc30ada187b1084ce353c501082b66a04,0x538a437082c12ab0084e3989d389e37082c13e68084e3983d38a437082c12268084e2713d389c37082c11a044f6c73c8d223f081fd4b33f8213de78f23488fc20b3418841084f6c93d3db23708ac642cc72,0x4b04e8161084e4881d38a437082c13a0564213910074e290dc20b04e8151084e3f81d38a437082c13a05242138ea274e288dc20b04fbe02138ea0f4e290dc20b04cbe02138e8274e280dc20b04fac02138e80f,0x497423f082c1be21042138c39f25d08fc20b06f8b06d87f10c4e3067c5b925d08fc30b06f87a9084e2753c5b1082c1aa044e2733c551082c162044e2913d38a43708fcb46c2c13a104e4d01d38a43708,0x4d0da3708045410d0417f076a5850d10c1734368dcd0d6370c1da866008343e89cd0d637081da8e58084e2873c97423f081fd4b06f82138e98725d08fc20b06f8849084e35e3c97423f082c1c621042138d787,0x1b0084c7807d31ac374c6a8dc30ac6eaa02131f00f4c6b8dc20ac6a9a02131de274c6a0dc20ac6f9802131dc274c698dc20ac6f86020d123af2efe8fc2076ca8891083448e9cbbfa3f081db22224420d0da57,0x420ac938ac8f87f90c4c8a81d31ac37082b1ba0444213218074c6b0dc20ac6e8109084c8181d31ac37082b1ba04042131f4074c6b0dc20ac6ebe02131f21f4c6b8dd31aa370c2b1c2b0084c7c81d31aa37082b1b2,0x420a42388a10848b5e1d0e3c3f082908e226421229da7438e8fc20a41e87f10848b607d228037489f8dc30a40281490848ab85d227c37489e0dc30a3fb9802131adcf3f210fc208451ff47b52b24e104c77e7cfc843f,0x1082a68a0684212d0c074b280dc20a9a28199084dbc63d10c23f082bd8e21042136be4f4daf8dc23f2d1b090af4085136ba4f4dae8dc217050af3c83122fb87438f0fc20a42388a90848ba61d0e3c3f,0x149408fc20adf98841084d2881d343637082b76205442134344f4d0d0dc22b19070add6841347c1f4d0d8dd3434370c2b762f8084b3463d185a3f082a70e2104212d30074b280dc20a9a281a9084b4781d2ca037,0x420b39987f1084f9513d3e543708ac641c2cdda104a9263d2a123f082a16e2104212a6e1f4a860dd2a14370c2a0ea0404213435cf49410fc208451ff47b52b7ee104d1a63d25023f082b7ee210421346987,0x4149084e5115d39443708fc2c29e084e6309d394437082c2a6f8084e6303d394637082c29af8084e6289d394237082c2a6b0084e5e09d394237082c29ea8084e6209d394037082c2a668084f9d63d2f203f,0x539403f082c32e1fe42139658f4e500fc20b0c987f1084e5d67d39443f082c32e2c3161ec43139d6074e518dc20b0a88161084e7101d394637082c2a205642139b2074e518dc20b0a88151084e6801d394637082c2a2,0x14e5173d39443f0821147fd1ed4b0cb841398d8f4e510fc20b0cd8891084e6361d39443f082c32e2244213943cf4e508fc207f51eb4b0c983139798f4e508fc20b0cb8841084e5073d39403f081e94b0c782139778f,0x12c32e2c2ea2c2a60c4e50d3d39650f4e58c3c7811e647e7187d120bc61f047911e84b0b0cb8b0b78207a91e24207ad2c326084e6349d34d7574e5135d34d6d74e6329c75907e475108853946d71ee5394757302c33604,0x10c4e5155d398d17082c32e2c2ea2c2e20c4e6345d34d7574e5135d34d6d708847b107e4749202c32e2c2ea2c29a0e1441398d174d35d5d3944d74d35b5d37a68f1d641f90f847511d042211ec5375f4f4e5e49c7d90fc47a144,0x539870f4e51b5c7f91d248011f647d11e6482f187e7187810fc47c11f25707fd2114b0cb8313c6cd70d6539788f1ce53c6d574e5e49c7d90e847a1242c32e2c29e084e6325c7e91f847f1102c32e2c2ea2c29a,0x45a91cc4741496a55c1013a3a55c159088534d7574d35b5d398ca71d641f91d453946d74e6343d39c5074e6cc1d39a1071f24811702c2ee2c1820820247a11e4430b0cb81137a70f4dd833c3e14e51d3d398a8f1d05398ca74e62c3d39890f,0x4e8e957496a55c3e90564101088534d7574d35b5d398ca71d641f90f847511d05398d0f4e7141d39b3074e6841d3946d720447c9782c2ee0417a47894e3a43d398b0f206450b0bb85c108050780e8e8d7496a35d3922874e4421d38fe87,0x10d644790e6536609f4dd833d3677074dd853d25a95712a43e904042214d35d5cd05c52be6e2bb9e297522c9e60e14ae42860d2005247711da4141102100e2c2a208050780e8e8d7496a35d37de874df321d37ba874dd853c821,0x534d75720e534d6d71f445c10e845d10f8449915c45594e27b3d389f4f17245e907e4581496a35d39a08720c78014120a5e05c52c1be2c13e2100e18343851890044432ef2f497bcbc40a5d481ed486090c,0x43f112c4837185d10f8449915c45594e27b3d389f4f17245e91605a05c52c1be2c13e2100e104e5e43d375f4f4e6323d37a68f1f445c10fc45d1202c1be2be6e2c2a60e04413760cf4dd853d398a8f0fa539790708853c6d57,0x12be6e2bb9e2b8ce2be622100a21056203a3a35d37de874df321d37ba87102be6e2100a210562beb2103a3a35d369a874da221d367687102bb9e2100a210562bbe21012243314d9827c3994dd833d3c6d574de9c3d36630f2b346212485120c43a1,0x117245e90ba43e115c41f91606405c52c1be2c13e18348951408a534d94f0fa534d8cf4dd853d37a6a708043c9201717f060d2beb61008a534d94f0fa534d8cf4dd853d37a6a721a536630f2184905c52bc22,0x7807711da4761380f543dd0f94a5e78b0a88513b28cf4c4aa9d3b5f1f0fe53b72870ce5313f271fc4610644110d25375f4f0b8537a68f4ca5a7d34d6d74c9453d34d7570ca440108845e10fc445120dc617445594e27b3d389f4f,0x48814df7a1d37cc874deea1c8791f445c10e8487121643c908044991565389ecf4e27d3c5c90f8457116044b120dc617a45d1a01714b06f8b04f860d1058802b20c9cfd8327496a55cac28d73f4a35d25a8d75070,0x537a70f4de9c1d36630f2b34622444990f8458115c43a10fc44b120dc617445594e27b3d389f4f17245e9681714b06f8b04f8313c6cd70d653c6d5711e53979074d9827cb0b19398a8f4dd833c8512225361d4f3a4acbc4a90564101,0x4b04e8385fc142225369a874da221d367687102bb9e2c2a22979e2bbe210780444fd29572224fd28d74da6a1d3688874d9da1d36630f40b46369461204741342bc2223d0ab018244035911e43994d9827d3760cf4de9a3d3c6d57,0x4a5d488910c0ae42b10aa4151242aa5ce94297496a35c9051573a3a55d25a9574dab41d369b074da241d36770722a44a90b0415904042214d35d5c8a11d044810a8534d6d716a41f9e07005245991624591882bc226c,0x10664ac9188b122645594e27b3d389f4f17244b120dc617a45d18c1714b06f83852b3760f54508894d04a1d3400874cfbc1d25a95714a410113e475124f80f54a5d48891104d9dc1d25a95712a4101102bbe6,0x122c45594e27b3d389f4f17244b120dc617a45d11624899b41714b06f83852b376104abfc5c2614aadb5c1094ee121d25ab4f4edcc1cda51932514f0ca48c14aae35d25aacf496a35c5e1114783a0251162424110a4191,0x6a5498406254a15119843016907841d92610a5ce43297260acbce3d9574d04c1d3401074cfbc1d33954f07c417114a43210c643110c242694c9453d2ab94f4cf6c3d2b128f4cfba1c8c914c4161168459116641c113e425937846,0x11714b06f83850c58802b20c9cfd832723848d9496a35e9b2b8ac6caf3f5b2bcd5b1b81c140405a11624591166530b04e833908780444fd2957496a55c408f548a5d486651974418060ac9527,0x4316200ac83273f60c9c8e123669bab8ac6eaf3f5babd25eeaf23c44141c3805a116645911624899501714b06f8213250cf0b648d122c44b120dc617445594e27b3d389f4f17245e923a489938,0x45d913842f10fc5375f4f4de9a3d38d70f0f8538ea8f16045711584901212c62b2c623e6d05c585443810c58802b20c9cfd832723848d92b1babcfd6eaf497babd41c38059916445893c85443812c13a,0x43e115c534d6d707e45816017143852c13e1964416200ac83273f60c9c8e13f5babd25eeaf2365c380ac6eaf4038201ac537048f4dbbc7d36dc8f500e33c4d11aa540394f0b442c920d464c9335d38a34f4c9355c6b9,0x4869e04de9c3ce8e957496a35d361d4f4da6c1d36890722e44a90564c05c52be6e19743d515f4afbc8aef98891200d644790e6536609f4f23cbd3677074e2853c4a90e8538e88f08842194dd833d34d75721e4da5188f91264561,0x48f9a817143852c13e0ce4845140a246a11a646913b8fc5d22c5073b9425d22d68f4825b5d20df2706e413911cbcbcedf8d711ba35c6810a042790465303850f5486d08a2f0889518243dd0f943ed0524a0141,0x5c032a8d73f5b2bc841238525a8d7e0248537f0874df7a1d37cc874de9c3d02d1934d757088491906a43694d9827c34909c44890d643310e653c8f2f0fc43a112645610f845714d35b5c1f91604911356c62af464e2853d38e88f,0x1356c640b4620a50065d0ce46092b7aa0534511e572f479529c2990a4413909c4472f2f248446e8d706a539d6874e7121d39b2872c8462b6461d8411915c4581356c620a5503852c13e0ce460922541491888,0x4472f2f11ba35c1314e75a1d39c4874e6ca1c9311d8411924e5347d0f4d35d5c7010864929356c64d35b5c1f9160491120a5505c50e14b04f8339100caa35d39d6874e7121d34a2871da46f188703f5b2bc841238525a8d7e0,0x4fd28d720a47014d0f548f5581ed583e50f746132a8874825b5c2e14837c9c2714ca5c7c1b9248432904e413111cbcbc46e8d706a539d6874e7121d39b2874e6821cb21187610464829580e17f0acdd8609213414918,0x120fbcbcd4ef2fc0a80444841238525a957496a35d02d1b8082948197460905343d510b8a0210525cd51497b0981de47711da539b28720a4b014d1e35612f560f644139d6870caa35c7698870,0x11b446c91b047791dc47694a9c23d2cf88f2c8c64e6821c96125252a5d0f4b3943cb0f187191b643f14de9c3c8794dd833d3250cf25049110f842e9160457120a6705c50e14b04f8307694e7121dc09513f4a35c959,0x14c8221d31e0874e35a1c8a1190463915a43e14deea1d3c6cd74de9c3d3c6d570fc43a11c652a5d0f0d652a708f0d247110da4acd19b0b06e88f4286090f47f01011806e41394837c9c472f2f4825b5c47429706a41290484711,0x4b06e838523d0a0a80a18243d1fc1c04a46d11b246c1100a8162a68a084c7343d38a14f4c7821d38d6874f1b35c6694f1b55c4b10e8490b06e85bd2c99a2c12e2b1b62bc262b24e2114806694c7d43d31cd0f4e2853c4b1,0x12584da518acd19398d07204630b06e838505348f4282a028609184c7d43c9794c8221c8a1190463915a43510f8537ba874de9c3c3f11b652ce50f4b3e23c98111d0a5c472f2f04e41b94837c9d2096d706a49712b3462c8c668,0x4591162496923e6305c50e143d1fc104e2853d38d68f4cecc9d3c6cd74ce3d3c5214f1b55c51908e43a11c24d9ff271c04511366db5d347d0f4cf6c3c3594e70a1d39b0874d2421d33ee872b2461d246e115e44f908c49892c8c6,0x4591162496923e6905c50e143d10c0ae42b10aa4151242aa5ce94297241455ce8e9574d9dc1d36ad074da6c1d3689074d9da1c4a90b0415912042a108843e14d35d5d37ba874d35b5c87907e41492644121168459970,0x10e17e03016907841d92610a5ce43297260acbce3d9574ce553d33ef074d0041d34130714a426907c41714aae53c3210c643110c252b128f4c9453c2594cfba1d3250cf3784613e42d9070499923a41612644121168459970,0x11714385084f3221d2abacf4f1bd3d2b130f0ec532830f496a55cb0f182f904443290c25324f574c9453c30109a42594c9433c8c1378460d842d923a499104845a11665c059123e525a8d726878058925a6305c5,0x4acb1884b1800229bab890926c6505c5fc2ca32b41022a48b9040474112042210f8534d7574dd833d34d6d721e41f926a525a8d726849910485c3808e91684599164458925a48f968,0x10f652100e03b9281c8436c02136dc8f1aa54036d70b254037574dbbc7c83519324cd713044d94e28d3d324d571fc461fdc61ae45d90bc43810fc53cb6874dd7d3d3c6f4f4e35c3d37048f4de9a3d38ea8f1ac43e116a48f9,0x45c50e042136dc8f500e33c4d11aa540394f0b442c94dbbc7c83519324cd74e28d3d324d571ae45d913842f14e35c3c3b14dc123d38ea8f26e46b116a48f92b2c6212c6000827069bab890926c6005c5fc0810,0x49d90819641084d189d90818241057d189d90815e410b0d189d90816e410a7d189d90815a4109d126c4205c504100f652100e03c13027269bab890928,0x1703f5babc8e14de9a9c3c92847a36125a8cf040525ed2f27649f92804a0927a670381297520b86b010514238525eeaf3f5babf21a0a01282470381f8083f9462764206610435746,0x10f446f1703f5babc8e1d8496a33ca0928049d927a560381297520b86b04053911653dfa87487ea9d3e0d07488845d2ab7574888a9d2afe971184249094446915043f14dd7d3d37a68f0984109496ad3d25aacf4deea1c3d1,0x10f44cfdd2f700604fd6eaf0447608e1497b4bd25a8cf28449e127649e92804a099c0e04a5d48201790de43710da443f075f18b2688306e906441890684a194d1f27d347b0f1be43f14dd7d3d37a68f,0x41b948374bc1394837a9c472d2f06a4472eaf2c84604678125eeaf28c4a112764e03810405e466119641a118641891ba44b9500db5ca210d24a29500dd5d347c9f1365347b0f1fdc61be43f14dd7d3d37a68f33f7a9c6f1,0x106c43b10e844510884219084534d7574d35b5c1a907e43590d249e127c49f928e49d927a780b2698105fc0c15247294f7e41d3e9b074f79a3d3e888f14e472118846192764b2b03312b1be0c,0x12c9a60414212279571a252278d7344c29cd11ea7136467917e540375710a54036d74ed7a7c4c110845f1344d45cd10e973443abc601198465929053b85072034648324bd2097574825b5c7f3183914f3221d3c6cd734484bcd121274f1bd3d3c6d571844609,0x4a41378461944a510d249f927a4a393c2c9a6042384fd28d7496a35d34a2874ac4a3d347b0f4aae53c6f909a43b10ea53c6f4f4f1bb3c2592904e06e1192721a0c0a490d24a0128249d927e49e970,0x1082b8c6040e04a5908ac040de4a5908044410371296420109040da4a5908040410361296423e01033929642180102210ea534d7574f1bd3d34d6d74f1bb3c1f9,0x4a89082b1ba041324a89082d20a041064a89082c6d2041044a89082c6ca040724a7929c4a692a045081318101a929c4a690c28bc6041244a69082bb960407e4a69,0x1040864ae9082104102112ba4207f9040824ae9081ec41134d75727e4ad90c2b956041024a612b4430b1b181134d6d728e4a910c2b90e041fc462a24216010631,0x10c2c7120407a4b0908205520406c4b090828c52040404b09082979a041124b01082c75a0419c4b012bc4af9102b24e041144b012be430b1d98102212ba420895,0x10cd4a3028204a12da420af048104e92d84207f504502041c9d92d6430b4a68114038cf2b04b510c2d252044ed2a9cae12d04302e104497b4bc9d92ca430a5d48104412764b21,0x780e3d757496a35d3ba9074ee5c1d3b85072c8c64ee121caa927e4b392d24b112ae5003890411c46294d9325d31de9f4ecab3d3617574c81c1d3b850748324bd2097572984ad12a64ac92ae49f12784b712c64b112cc49f958,0x14ed7a7cab92ac4b992e8450013b85072c44b910c2c71e042de4b89080cd4112097572cc49f92e2440615044825b5ca392a84b811028c0e040744e43097]

private theorem ok30 : run pk30 cert30 = true := by decide +kernel

private def pk31 : List (Nat × Nat) := [(0,8),(1,7),(2,6),(3,5),(0,1),(2,7),(3,8),(4,5)]

private theorem hpk31 : ∀ x, pre pk31 x = startAt 31 x := fun _ => rfl

private def cert31 : List Nat := [0x11aac66008445a75c111e3f0823b48e526a9a0c446b0bd1168370826a0eb00807b569fcf0f82013a688e90807b0e9fce8f82013a688e10807ab8bc1e68370804e0ef80807ab0bc1e68370804e0eb008,0x50c8a2f43158dc2097b1aa020bbb3a7067f0fc206ad688e1082ee7e9c19fa3f081ab52224420bb9daf067e8fc206ad68849082eec05cbb5a372ed58dc306ab18101082ee28bcbb5637081aac6a8082ee20bcbb563708,0x10839028bce3d63708204c6a808431675c1b3e3f0823b48e525f5a0c4327e9c1b3e3f0825f522244210c5a5743168dc2019d25ed608431595d0c5637080434105fc25ec610432789d0c56370825ecef808,0x14d360dc23f0ae3282134d6574d358dc23f0ae3182134d44f4d350dc20ae2e81134d24f4d348dc20ae2c810e41fa707208fc208154889108391185ce3dc3738f68dc308135819908391085ce3dc3738f58dc3081318109,0x10c2b95e212421350baf07710fc20ae548841084d3553f6020ae52811351d1fd8082b9162b95a170431351b1fd0082b9162b95a15e43134d4cfb8082b902044d34b3ec020ae3e81134d84f,0x420c5ba2f315e0dc2070539a02134d9cf07718fc208952b95e084d55e1c1dc63f082b95e23c42135458707718fc20ae5788e9084d4ce1c1dc63f082b95e23842134d7d707710fc208952b952084d4767fc01dc63f,0x108315e15cc5783708057415505347053840c5d017315e8dcc576370c1c146040420c5be27315d8dc207053be020c5be17315e0dcc576370c1c146f808316f0bcc57837081c14eb008316a8bcc57637081c146a8,0x1459d95d167637080434105fc275461045af0bd167837082754eb00845ae8bd167837082754e6808315df5c24183f0822b48a522748951c1d214316fe9c241a3f081c1d2224420c5abaf09060fc2070748841,0x420478796020edf7d709a80fc208ad229489d225486f4850ee62173b7f0dcedf6370c21b46042420ee3c2f3b7e0dc2086d3ac020ee3a2f3b7e0dc2086d39a0211677d709570fc208a52274895275d210,0x108478315d1e0c3708bcb4ac2861e10479089d1e0c370828626a8081f1ae9c2c563f0811eba2384207c55af0b150fc2047ae8849081f0315c7c0c3708d4ccc4bcb4ac11e1e1c1f0b8bc7c0c37,0x5324c3708b4ac2b31e0c4ca089d324c37082b326a8084c9293d324a37082b312044c9b8bd324c37082b31e58084c9b0bd324c37082b31e1008478475c2cf63f082394a1ae8211e57a70b3d8fc20a1ac8891,0x5324fd70c810fc208952b3b2084ca0e9c32043f082b3aa21042132809f084420acc98acda82e90c4c9413d32503708fcb42b32a0c4c9393d324e3708ac2b322084ca587d3250374c938dc30accabe021324c57,0x420b2648113c684f4f1a0dc20b2628109aa3af0ee08fc20588c88410826a8e9c3b823f081622a2104209ab427269b0dc20586bac0209ab417269c0dc9a6c370c1619eb0084c9473c32063f08225484d2b3be0c,0x10c4f1ab3c289082c9da044f2827c289082c9a62c9ea0ba4313c9e9f0a0420b2698b27a82a10c4f1b93d3c6e3708ac2c9a2084f2d81d3c6e37082c9a2f8084f1b15d3c6c3708ac2c99e084f1a93d3c6a37,0x420b28d8899084f2de1c3c243f082ca362244213c6dd70f088fc208452ca2a084f2867c2c90f090fc30b28d87f9084f23ebc3c223f082ca2a1fc4213c6b4f0ae420b2888113ca11f0ae420b27b8b28c8571,0x12be5e0c4de485d375e374dd70dc30af97aa021375a4f4dd68dc20af94811377e2f4dd70dc20af97960213c6fcf0f090fc208452ca36084f3b61c3c243f082ca3622a4213cdb870f090fc20b28d88a1084f3261c3c243f,0x121348452beea0c4ddfebc46423f082beea1fc42137911f0d0420afab8afbc85710c4dd6b3c319082be9a044dd813d37603708fcb42be6a0c4dd795d375e3708fc2be66084dd715d375c3708b4ac,0x42052b7a714940fc20307888a10814a969c524e3f080c1e22264205293a714930fc20307888910814958bc524637080c14608084dd7f3c46443f082114afbd82137a78f11910fc20afbf8891084dd775c46423f08,0x147318dc21d1b19170a0d1850f44dd714bb8fc208ed23948a7a830f44bd714bb0fc208a52274895229e2103d158bcf446370822946080814ae69c52503f080c1ea23a42052a7a714938fc20307a88e1,0x120084c458bd310637082b046080819b4e9c575c3f080eee222442066bfa715d68fc203bb688410819b805c668e3719a18dc303b919c0211d13a7155d8fc20a0f8889108473fe9c55743f08283da2104211cc657,0x12b0ee104c42f5c5a843f082254ac38821313fa716a10fc20ac368841084c4f87d310a374c420dc30ac14aa0213106574c418dc21b19170ac11841312a274c418dc20ac1396021314c1f4c430dd3104370c2b05a,0x441568841081c3c8bc70ac3708104def8081c3c0bc70ac3708104deb0081c3b89c70a63708104de68081c3b85c70ac371c298dc3041319a02070b62f1c298dc20413182021310dcf16a18fc208952134805,0x53b6e174ecb0dd3b26370c2c6c668084ed703d3b2a37082c6c260084ed283d3b2837082c6c258084ecd8bd3b2637082c6c608081c3ce9c617c3f081056222442070dfaf185e8fc2041588841081c37e9c617a3f08,0x1082c75a1fc4213b4ba719288fc20b1d487f1084ed26bc64a23f082c75a1ea4213b7117126420b1c48b1d785c10c4ecb35c491082c726044ecb15d3b2c37082c6de044ec995d3b263708645c2c6c60c,0x4210dcbaf1b0f0fc20988887b10843738bd0d9a370826196a808437309d0d963708261966008437305d0d9a3743658dc309861980210da62f43658dc209861820213b29d719288fc208452c75a084ed2ebc64a23f,0x1645c2bb86104d9305d361a374d858dc30aee198021363a274d858dc20aee39602136262f4d858dc20aee1820210dcfa71b0f0fc20988688410843736bc6c3c3f08262221fe4210dbba71b0e8fc20988487f1,0x12bc121fc421361c4f4d870dc23f2d1b0aee6841361a574d868dc23f0aee582136184f4d860dc2170aee282136601f4d870dd3618370c2bb9ab0084d938bd361a37082bb96a8084d8595d361637086c,0x4309e05be02117ee2f45ee8dc209e05aa02117fe1745ef0dd17b6370c27806680845f689d17b637082780e58084d86f3c6ec43f0821147fd2bc260c4d8675c6ec23f0821348452bc1a0c4d8ee9c6ec23f08,0x1082d20ab008500d95d403637085c2d2060850118bd403637082d206080845ee75c765a3f08217485521348452789a1445f6e9c765a3f08278921fc42118022745ee8dc209e07be02118021745ef0dd17ba37,0x430b4a487f9085011ebc78e03f082d2921e8421403b57174420b4a9811403ad7170420b497811406c97170420b4808b49382e90c500e95d403a37082d21604500e13d403837085c2d20a08502001d403837,0x47d72171f540dc7d4e370c120e658081f5c0bc7d503708120ee10081f578bc7d4e3708120e60808500e73c78e23f081fd4b4a7821406f871e388fc20b4a7884108500df5c78e03f081fd4b4a4821406d97176478e03f,0x12104207d87a71f548fc20485e8841081f6189c7d503708120f6a8081f7305c7d5a371f538dc304839a00207dba171f560dc7d4e370c120e678081f6109c7d4e3708120f660081f5c89c7d4e3708120ee5808,0x430ad79960211f53d71f7d0fc2089d2254a2608311f722747d38dc20a23b960211f721747d40dd1f4e370c288e658081f66ebc7d543f081218a2244207d99a71f550fc20485e8849081f61ebc7d523f0812182,0x4891084ce475c83023f0821348452b67a0c4ce513d33943708fcb46c2b5fa104ce493d33923708ac642b5f20c4cf687d3394374ce48dc30ad7ebe02133da074ce48dc20ad7cbe02133b2174ce40dd338e37,0x6b0b31b8213dd2174f6c0dd3dae370c2cc66580826f4ebc8c803f08164fa1fc4209bf81726ed0dc9bb0370c1646eb00826f909c9bae37081647660084ce4f3c83043f0821147fd2b6860c4cf6e3c83043f082b68e,0x420b3418841084f79e1c8d223f082ccfe2104213dafd723480fc207fd1fd4b33c8313de59723480fc20b3408b33c87f90c4f6c93d3db23708ac642cc720c4f7e81d3db237082cc72f8084f6c15d3db03708,0x538a1cf25d08fc207f52c1be084e35e3c97423f082c1c621042138a44f4e290dc23f2d1b0b04e8413db1cf23488fc207f52ccfe084f8761c8d223f082ccfe2164213e0b8723488fc20b33f8851084f79e3c8d223f,0x46b888891082f338bcbc9a37081ad96a8082f2595cbc963708847c746c645c1ad861c2f3c05cbc9e372f258dc306b619c020bccc172f268dcbc96370c1ad8660082f2e89cbc9637081ad8e5808,0x4208ad087f1083d4309cf4e8370822ab658083d4709cf4e6370822abe18083d3e09cf4e6370822aae08083d3e05cf4e8373d398dc308aa982020bc9dd72efe8fc208f523b48e51ae2a102f38e9cbbfa3f08,0x1082b1be60084c7783d31ac37082b1aa60084c7309d31a837082b1b658084c6995d31a63708241c140c2b1a6144c6e05d31a8374c698dc30ac6982020f521a73d3b0fc208ad08841083d436bcf4ea3f,0x10c26e2608084c6b73cfc843f0821147fd1ed4ac9384131cdaf3f208fc20ac9087f1084c7369cfc823f082b23a1fc42131aa4f4c6a8dc217050ac6c83131f21f4c6b8dd31aa370c2b1c2b0084c7789d31a837,0x53bca37082c82a58084ef195d3bc637081c140c2c826104efa89d3bc637082c836100844db6bd041a3f0826ec21fc42113942f44d38dc209b91be02113922f44d38dc209b91ac02113581744d20dd134637,0x1084f0901d3bca37082c832b8084f0481d3bca37082c832b0084f0007d3bcc374ef28dc30b20eaa0213c00074ef28dc20b20caa0213bc8574ef20dc219170b20b8313bfe0f4ef30dc20b20a980213bec0f,0x1082c83a0424213c26074ef30dc20b20e8101084f0501d3bcc37082c83af8084ef293d3bca37085c142c8320c4f1681d3bca37082c832d0084f1201d3bca37082c832c8084f0d81d3bca37082c832c0,0x1082c8c62124213c018f41a88fc20b2338841084f0061d06a23f082c8c62104213bc9d741a80fc207fd1fd4b22e8313bed9f41a88fc20b2318b22f87f10c4ef313d3bcc3708ac641c2c83a104f0e01d3bcc37,0x1084dbc01d36ba37082bcf2a8084dc003d36be37082bcea68084db703d36ba37082bcea58084ef2f3d06a23f081fd47ad2c8c60c4f0de1d06a23f082c8c62164213c258741a88fc20b2318851084f04e1d06a23f,0x1242bd02144dcf01d36be37082bd02056421372a074daf8dc20af408151084dc601d36be37082bd0205242137040f4daf8dc20af3ebe02136ba4f4dae8dc217050af3c83137021f4daf8dd36ba370c2bd02b0,0x42140d65750358dc205030b4d983136bbcf44308fc207f51eb4af6183136f18f44308fc20af638841084dbc61d10c23f082bd8621042136db9f44308fc20af618af5d87a90c4daf93d36be3708fcb46c,0x12d3fe1fc42140fb9746b78fc20b5008b4fc87a90c503693d40da37085c142d3720c504881d40da37082d372b008504401d40da37082d372a808503615d40d837085c2d36e08503f03d40da37082d36a58,0x422b19070add6841347c1f4d0d8dd3434370c2b762f8084d1f01d343437082b75af8084d1983d343437082b74a6008503673d1ae03f081e94b4ff82140fd8f46b80fc20b50187f108503f61d1ae03f08,0x12ce5e1fc4213e544f4f950dc22b19070b3768413e9c074f950dc20b376be0213e860f4f950dc20b3729802134698749408fc20adf98841084d0d93d34363708fcb46c242b762144d0d13d343437,0x1081e94b0c782139658f4e500fc20b0c987f1084e5193d39463708fcb46c242c2a2144e6203d394637082c28a68084f9473d2f203f081e94b3978213e758f4bc80fc20b39987f1084f9d61d2f203f08,0x128845f917c45e1500e53d40375728a520aee08aee48af9b8b0a982e52d24a2d2560bb4b1c2856d2813044514ed2c9c70cb27101050a2c70a15a430601500e53c4b1147464ecdcbc50b1c28b49585190c4e5073d39403f,0x112a53b4b2728e53b26d70fa446914247812424559185290ce49312844b0918a2918a6918ac9194036d716854038cf16e45191a3022a02e50bb441361ad74d9345d37a68f4d85b5c3494e6223d3b27574e5053c36915444b1,0x59022a02e50c4d85d5d0dcd1715444f117c5403757182d24a261ca261da2bbca15f456d1819841291f65c9f8040484a8ae4585790c4db747d36bacf4dc023cf50aa74c41b5cf50d2f4c4ac9c7a9104495113044b9,0x148080b84203a90e243810de4f47f27149fc9c60306488a6485b90c156465914047d73274d8ec9d0dbb272944a494d3633ca83187d84974d9325d0dcca7437325ca41500db5c4c914245a118244e114a4641c82b246,0x47891ec480129a4628a462604559194036d716854038cf16e4519182a129653b26d711a4a69c0080bb456d0c0ec43990e44f4912714a449d31095710444c14eca55ca614ed2a9d312aa73d1aa9c526aa70dc43a10fa4469,0x1146461bc4a5929a47a11a30202ed0828e45412844339204480944e3a5d31a6d73d3e25d136b274c72c9cf50b275036d3c7ab194110870aa53c6ecf0b053b27570c2499920647f11e844b117e45f1500e53d4037571424781,0x53c6cd715cc629e42912964a6950081fc42137008f24c536dd1f11244414dbc21c70ee974f6cb3d3106d74f6cd3d312b271c4441125444c112e44a928c53b4b271fd4620d4629c53b26d70fa442911a4a6918a291890915646,0x122e47a90b853c8f2f500dd5c5f12a053c6cd715cc64effa3ca79228429129654036d729a48811e846146461f846156461e045a16c08043d42a9d40dacf3d4845d4111074f1b55c9991e842d11e0498115646146463d47a9c789,0x53daed712047f118831188e920c46d9186447116c45a9500e33d4036d74f6c53d40394f500dd5c72918045f1dc0b9456d0bb47f5104ef333cc5a6af2224149100bb43351c18e2c882f8144ef2b3cf50aa74efb47cf50d2f,0x115b42eda8102be4624c48a14dc123d3c14874d35b5f00a914dbbc7d3bff1f4dae33d3bc8cf1f57abc7d8527316a4bd35092f4f6bd5c949230465105e41091c043090c042f90bc42e90b653c6f4f4f79c3d3db2cf4f1bb3d3de68f1bc42a1,0x1c04015c4331fc0c78a0432c25ce430974783b5d1e412f39024bd0c892f07c6a2002514ca04bd324ed74de9a3c3494ec9d5d3b26d70ce44892b24615c462c2461fc4608641e1906012c43691fdc62a66002e5,0x12bea6b430094532812f05c53282a7316a4bc221315db5c849181492aa53cb6874f3b21d3cda874f3221d3c6ecf0b042a1442ca32ac15c431c26100e40aaf4322abcbb8aaf39024bd0c892f2ee24bea201401094d424bd350aaf,0x15c0b942ed2ca2e2beee2b2462d4022c322ac2c6c6fc0e14ada083353420c4626046992ac464ce4b3ca114cf1c7d398a8f4cf623d40dacf4dd735d377caf1a84329380b942edac6cfc2b6820cd45b92d3ba2c2da,0x1fc0e148910cc6d080bcdea74d85b5c7511464402e50bb4aef386b799805131caa74c7845c7b94c6b35c2a1187d1122540dacf14c4629e4628c4625e4ab94de4c5d397907504441d3c6d574f1b35c2911205375ed70cc4a89,0x46194cf1a3c4891a64ac92f384bc7794d85d5c12104641111f664bc57d1934d94f4dd853d37a70f4dd833c6a10ce45510da44814ec9b5d3b27572ac4aa10c247f7184b12a6534d8cfc80d846611ac4b0b1a702e515b42ed,0x1740b9456d0bb7f03850cd4609be69726f44bc6c15036d3c489504421ca79189791b24ad11b449994ec9b5d3b27572ac4aa10c247f7184b12a65402e515b42edfc0e148910cc4713394cf1f65a9d33d91f,0x12a670320541a00b9456d0bb7f0385141b645a94f6bb5d4036d74f6bd5d4037571be45e94f79c9c6b94f1b55cac14f6c35d3c6cd70b443511fc499928642911b853b26d74ec9d5cab12a843091fdc612c4a99,0x16cfc2bb9a0c26f44bd40db4f26f9a5d4110871b049791b244890ce45114dd833d364e974de9c3d361957e84d35d5d350b2f04a41092b64b0b18ae14d3633d34d6d71b449990da455929fc64ec9b5d3b27572ac4aa10c247f7184b1,0x53cb6872ba433127e4a190a844814ec9b5d3b27572ac4aa10c247f7184b12a66002e515b42edfc1017a4561500dd5d364f1f500db5d3618cf16a4539200b9456d21145b92bbde5c18152453108,0x53e54cf4f79c9d3e890f4f1b55d3392cf4f6c35d3c6cd7380bb4b28b8ac918b39888452c99a2cc6a2b5f62b5fe2cdde2b1b22b1a22ccf20cd4e13e54cf27a5378eaf2be464de9a3ca110ce4a791883118af94d98a3caf14e6323d39790f4fa243d3c6f4f2b2c6,0x47c11b6456912247b918a8118a39189e11ba46911a245812c053b26d74ec9d5cab11b842912a8430929fc61fdc627e47f112c42d12a64a89a80b9456d0bb43133d88f4c6ab5d33c71f4c7845c6b94c7729c6f9,0x46b6497190af0585751218e6c2c04241714d42cbcc5ab2f102b90a1c18a16e431401092ee24bd35092f102b90a1ab0a15c43059945f64bc7211c653e534f4f6c53d17ee974fa223d3de68f2c253daf571ee53daed70a646,0x1104e5053d17c72f4e5033d17ec9728245711e8c61c0ba49e048b0c689e259a0507611d64bccc972f37c9c63918c47791f6125c12104641111f65c9f813617574d9325c521150534d8cfc82a0c65015b42e9fc120f2,0x4b27b8afa8889110e004a53617571985364c972ca45212cc4b19164455128845f11785403757500db5c5a92ee22bc571187f11876919045793815053508afc04d3633f20a8318b117c0b9456dfca8,0x448111c431108245b116a54038cf172538a14f500e53d4037571d0460117c4573193508afc04d3633f20a83193790af0cc42b10a84b392c46702e515b7f07f5104de4c5c3594f1bd3c84f18acf182e9182beaa,0x5c0e408af43222bce40b2f4322cbc159a880316a2bc1092c85350b2f4f1b55c2d12d253c6cd70a44b394d422bf0057318b115c0b9456dfc0c09243094c9355d3c6f4fe84d42cbc1290424b414c9335d375cd74e3a23c731,0x12c83e2bcfe1c18a2c9ee2785a2b31a582445fbc5c599460025c8d923448c94c9335c1694f0043d328327316acbcb03352781a1c18a2785a2b31a2b3b62780a2c88616e4913c6f4f316acbc2e905c44070628b27b88910c98,0x1316a2bc8491880118ac918a8118911222458916042990524b5115cc62c45f02e515b42136bd4f3169cbcc5a92f25241790c243010be42f14f1bd3cb614dbba7d3bfe9f23a483115a4573182512d65302e92781a,0x53bc8d721048291ea4614a4623e495112a44b94ed2c9d3b26d712247f11857118b712a27602e50bb7f2a1b0502d14f1b55c5f14c4fcbd4037574c4f29d4036d710045a92da44192d653c6cd7088429145fb2bc2b1,0x1a810316fc5cc576d7316eabd3c4a874f0e21d3c268705853c150724a4921246534d7574dc023d34d6d74c41b5d38ea8f1004731c004e48512c246f805a48c14c4ac9c4114e28d3c73920d461fd464db747d36bacf4efaa9d3bed1722c4577184c1,0x6202e50bb7f170891144dae33c70b6af23c44312de536dd1f4daeb3d3beaa74efb45c8b115dc625444c112e44a928c53b4b274ec9b5d3bc8d7122484120a457118529187f1187a9188f92dc4a89740b942edfc,0x43356c2c87a2b79ab424157c62384a0127c53bed1f4f9d41d3c10874f0021d3e98874d85b5c8592764839146432912253792974ec9b5d363b274ddfcbd3b4b274f1bb3c5590d644c14f1bd3c84f18acf182e91fd462dc43310a84b81,0x49d122e471114042710b853c8f2f4f1b35c835187f518b710a44b81840b942edfc5c0cd450ab1189c92205347a8f4ef2b3d324cd74c9b2bc2214c9bcbc2490b853c8f2f4f1b35c2912dc4f02e5fcac5c,0x12807e41d94795c9c7c57274790a9c7c42a707a41c921e487121a486130ac0cc4609b42c832144ef2b3c9a8caf21642612e4534551f4efb47d3430cf4ef233d0da6af12049a920e44d111e46f14f6cb3d3db34f436ec9c9a8f2f,0x12e84b812505312b27104470cb271144b714f0541c8c14d35d5d350aaf2e67001092e25c02e50bb7f17084164b41c4dc023c9314c41b5c401100b942edfc5c2b08e64b4242bd326c,0x4509ab2af4c41b5c9ab71710049aa2a715e4609a42612ec534d7574d42abcb99c00424b8909e5312b271044b714c0b942edfc5c2105906136b8cf1c2dabc8f110c4ba94db747caf91936f08722849094f0027c821,0x12f0534d7574d42abcacb18b0b18b990424b892dc702d02e50bb7f170413c008722053bed1f18453bc8cf1f61a5d0da6af20e46291344bb91f5ccbd0dbb2722e46491404b712e65202e50bb7f170841,0x42ed2c99a2cc760cd45095122a455f18a014f9d41d36dd1f4efb41d3bed1f4fa621d37008f4f0421d3616d74d8ec9c559482ee7c9d36f0872ee2abc9094f0021c9d920e45193028c46240485912243394ec9b5d3760cf4ed2c9d37a70f1304369,0x7007f518a7d18b71740b942edfc0c22847914f0027cf520972e853c15073d434bd34d75723047a9f82c15a6b08aac992d03312b90a2104807110b853db34f4f23cbd3db2cf4f1b35c835187f51880569,0x53cc8874f3b21d3ca2a72f446e92dc42912b2460a64be1900b942ed5c0c4d3653c1014de9c3c5590da4bd94d8655d34d8cf4dd833d364e974d42abcacb18b0b18bd10ce46f129e4620c461e645112f242912e04541c8,0x4513bc8cf1f57abd3bed1f1f5cc9c8b91924605692c87e120e22c82e210450c5bf17316eabd32514f4c41b5c2594c4ac9cacf18b0f1841105a44c14ed2c9d3b26d7100448929f460544a8118801193250cf2c2c608a4c576d74f36a1c1492b2c6,0x5338ed72fe4bf14c4fa9c7c42a725848311a046190fe41c12fa53c008f2f442912b24622246e92f84b716c0b942ed08157c623849a122a540d94f4efb41d3bed1f504821d3c1087147462815a4b21f8b20b8b4db82f1,0x10884c094d35d5fe13508afc03005326f2f0924b71500b97f17084164b46c2c87a2007e5611e57272ee7c9d1e40af2ee22bc1e138200ba4609a80c4c42d5c4191f15c9c84f181d11aa533b327,0x124253bfe8f20853bed1f4ef2b5cc1122e537050f2525324cd70884c094d35d5fe13508afc015cc63005326f2f0924b71640b97f17084164b46c1c270534668f20a464d1547c8812e453bcacf15cc62745326caf,0x458798af52ac05070f3171c2b35c70dca710e4431306532e0874cb3a1d32bc874caaa1c239116532971f0904231302534d757f84d422bf00c010964b0f18acf19802e5fc5c210592d0609312be464dc0a7c8a1,0x11344c2130a537050f436ec9c9a8f2f4d35d5c9491404271f82dc53508afc03005102e5fc5c210440a0604111af2f07abcbd11a8af07aa2bd36becf26ad25c90109a426120002c0c62a0c6400ba4609,0x540d6d74ef2b3d377caf4ddfcbc35904053bed074d3653c9594effa3cc091ea4621448490c842914f1b35d3c8f2f0b84c31503f49d40d8d725a451d1829d18b711e8c615cc64d3633f20a8318c012a26602e5fc5c0c437325c4d9,0x4c4115cc630047f518b71540b94107d98a74c9335c7d9b174c9bcbd34d7571944249f80b853c8f2f4f1b35c2911f6129c7f118621186420930e53508afc02dc457318c015c0b97f0208e126248a95035d5d3bed1f,0x48412bcf668101fcc6312420331040a6c63124202990420cc63124202e904146c6312420291044d1ea3d324cd74d1547d326f2f27442490c253c6f4f088534668f0ac484918ac9189b926c4299,0x534d8cfe84c4255d313f274c4aa9c4011cc4c714efb23c57118b09188f92144849c8104473923041291064acf18c4968fc5c15b4841a8144daed3c70c92f4db727c70caa723c4431114494131249056d,0x418104c493f0706383812758e21b8e68184dc123d36ef1f24c536dc8f060490945afa5caf9188291819122848992244c4938fc5c2bd8aac6415c43812758eb42c83a284e28d3d3bff1f4e3aa3d3c1487,0x4b3408b2328af628adf88895ac64344d1f27c9c92704ab118829188814efb23d3bff1f4f0521cc813124b3f170b2328af62ab1905710e049d639b0adeaad0c01b106441593b8fa5d16be97316fa5c1a1,0x13b8fa5d16be97316fa5c1a906241413245347b0f4c4255d312aa71004c893b8a4bd16a92f06e41994d35b5c3010be42f1316a4bd35092f4f1bd3d3db34f4f79c3d3db2cf1bc7013c6ecf0a84c493164c6990fc5c2b9561c1d62b0de2ccfa,0x48b91c44709140441109c424905a7e320c4988fc5c15b4841104c9355d328327082b3ae2b3b61714acd88410de2a74d3633d0de117e8102b8ce2621e2b95a26192261d21704601b10644159,0x43d11c32a9c66aaa7473aa9c70df2719afc9d1cff2711843e10f24c49345c6416e48911026a34bd3bcb4f26a3abd3bec9f098488108842014c9babcca932850dbaa720e44d91344c9931e425104a4acf189d125248c1,0x4959503f23d36dc8f14a461ea4625c48f921444092b3461eec62a24c513184c498c2d40216e45c514948950e042a52bceea8244db243d40d75724e4989102d4021494af4d8b4ea8af6187a9180ee4431,0x5350b2f10642510424cb94ed24bc4a14eca55d3b4aa7122540db57503f29c969312590ae30970b1d7990403f11ee531529f4c69b5d310d4f4c6e49c421504841d40d94f2afc626447e92544cc14dbc41d36dc9f23253c010f4f0521d40d6d7,0x14d35b5d3283274d42cbc25104247f91dc44f913a4bccf274373c9d3c6d574f23abc2912f2ea9d0dbaa715c461f247511344cd113042e1312600ae309708450c15e460884cc923c44014c4aa9d326eaf4d41abd34d6d74c4fc9d328327,0x123c536dc9f0ee536dd1f15c464db723c22124243d1098420119aaa9d1ceaa726a3abd326eaf19aacbd1ceb2f26a3cbd326f2f32c49410f643c109c4249336700c4970fc5c084c7847d31f48f4c7327c7d91f842210805326eaf,0x12f33c9d3c6d570b84ce94f23abc2912f2eabd326eaf1fc461d242093124f160106790bc51f85274f1bd3d3db34f4f79c3cacf187111c251f729719c46694f1bb3c2a14f6cb3c6f11fc4620c4631a4c593125516084108,0x5a010ac918cf908a8042a04633e42180109b933e420add88106e933e420b31c811a0cf90825ece040833e4201383810ce133c423f0102511dc5328327,0x1044f23abcc49352430b27981022134a4d390c2b31e041004cf13484d31102b046040a44d29082c99e044f6cb3cc693164d11102ccba042124633e422c01080118cf908,0x5324d574f79c3c9d11c2424935c4d41202104122060410c9d2f07ab4bd0c58d7079a35d34c6874d2d21d34a2874d2421d347b0f3464d013424f0adf885c1084c9babcc49356430acd9811312aa73124d510c2b096,0x11064d9936843001313f2735a4d910c2b0e60432e4cf13484d91102244113c6d573584d890c16f4102e1360420b28a810d79]

private theorem ok31 : run pk31 cert31 = true := by decide +kernel

private def pk32 : List (Nat × Nat) := [(0,8),(1,7),(2,6),(3,5),(0,4),(1,5),(2,7),(3,6)]

private theorem hpk32 : ∀ x, pre pk32 x = startAt 32 x := fun _ => rfl

private def cert32 : List Nat := [0x42042301710768dc41d6370c09cc6040420420a2f10758dc202731aa0211169d704478fc208ed23949aa683111c217445a8dd1168370c26a0e05242125efafe963e082979a22442125a857496a0dc2014d2970e08,0x4543186093541724b78dc92d6370c150c6044420e41fa707208fc208154889108391985ce3e03738f58dc3081318119081087e9c1be03f0809d52224420421daf06f80fc202756884908109085c41dc3710758dc3027318109,0x12b8ba044d4707d34d8374d350dc30ae32ac021350a2f4d358dc20ae31aa02134d24f4d348dc20ae2c81135082f4d358dc20ae3198020931fa707490fc20545488910824b595c92d6370804741150434105fc,0x12b95221042134d54fb0082b94a044d46c7ea020ae458ae5685790c4d3533e4020ae4081134d2cf78082b8fa044d3613d34d83708fc2b8ca084d3595d34d63708fc2b8c6084d3513d34d43708,0x44bf83712fd8dc302cd1be02134d9cf07718fc208952b95e084d5161c1dc63f082b95e23a42135338707718fc20ae5788e1084d35f5c1dc43f082254ae54821351d9fc007718fc30ae578849084d42ebc1dc43f08,0x12b3b2084ca0e9c32043f082b3aa210421324c574c930dc22d2b0acc7831326e2f4c930dc20acc796021326c2f4c930dc20acc7840204c3fa709800fc202cf4889108130aebc25fe3f080b3d22104204c3e17,0x48663a70d9c8fc204d4a884108218b15c862c3708d4ccc4bcb4ac1349e1c219d05c863037218b0dc304d27ac02086722f218c0dc204d2b9a020864e2f218b0dc204d2796021324fd70c810fc20895,0x1d4ccc4bcb4ac1619e1c4a18e9c37143f0829d2a2104212830574a0c0dc2014d29cae084a0b15d282c3708bcb4ac29c9e10219de9c36743f08135322244208675af0d9d0fc204d4e884908,0x14f1b15d3c6c3708ac2c99e084f1a93d3c6a37082c992044f2807d3c6e374f1a8dc30b268980213c8e2f4f1b0dc20b267960209aa3a70ee08fc20588a88410826b285c9a7237269c0dc30586b814908269b15c9a6c3708,0x420b2788b28b85c10c4f2847c1d9082c9ee2ca3215c4313c70d7072420b27d8113c6acf06c420b2768113ca09f06c420b2698b27a82e90c4f1c15d3c7037082c9ae044f1b93d3c6e3708ac2c9a208,0x1a80825640bc955e3708156666008255f8bc955c37081565e580825638bc955e3708156661808255f0bc955c37081565e10084f1bf3c3c243f082114b28d8213c6dd70f088fc208452ca2a084f2d45c1e1,0x5375e37082be6618084ddf0bd375c37082be5e10082564ebc45a23f08156f22104209593a711688fc2055ba884108255febc45a03f08156ea1fc42095922725570dc205599aa02095921725578dc955c370c1565e,0x12be66084dd715d375c3708b4ac2be5e0c4de489d375c37082be66a8084de485d375e374dd70dc30af97aa021375a4f4dd68dc20af9481137902f4dd78dc20af9998021377e2f4dd70dc20af9796021378e2f,0x484d2114afba831377faf11908fc20afba87f1084de8c7c2a1082beb62befa15e43137911f0a8420afab8afbc85710c4dd6b3c271082be9a044dd813d37603708fcb42be6a0c4dd795d375e3708fc,0x119a58bc668637080ee46080827e7ebc4fc03f0816d6a1fc4209fb21727df8dc9f7c370c16cdea80827f08bc9f80370816cee68084dd7f3c46443f082114afbd82137a78f11910fc20afbf8891084dd775c46423f08,0x1645c2b046104c4a89d310637082b04e58084c458bd310637082b046080819b4e9c575c3f080eee222442066d1af15d70fc203bba88490819af09c668637080ee56600819aa89c668637080ee4e5808,0x1081055a2104207106171c2b8dc70ac370c104de05242070ee171c2b0dc70a6370c104c668081c2d8bc70a63708104c608084c42f5c5a843f082254ac38821313fa716a10fc20ac368841084c4195d310637086c,0x144b7ebc621c3f0826d6221042112dfa718870fc209b5688410844ab15d12ac3708055414d26cde0c44bb85d12ac3744a98dc309b319a02112dc2744a98dc209b359802070f3a7185f0fc2041588891081c37e9c617a3f,0x47f1084ed26bc64a23f082c75a1ea4213b26574ec98dc219170b1b18313b6e174ecb0dd3b26370c2c6c668084ed703d3b2a37082c6c260084ed283d3b2837082c6c258084ecd8bd3b2637082c6c60808,0x125068dc2054e5aa020944c2725058dc2054e598020944c1725068dc9416370c15386600825098bc941637081538608084eca75c64a23f082114b1d68213b4baf19288fc20b1d687f1084ed2e9c64a23f082c752,0x53616574d858dc21b19170aee1841364c174d868dd3616370c2bb8660084d898bd361637082bb8608082513e9c6e223f081541a210420943baf1b880fc20550687f108250ee9c6e203f08154121fc420944e2f,0x1082bbf6044d87b5c439082bbee044d8915d362437082bbbe044d8895d362237082bbb6044d8815d362037082bbae044d8795d361e37082bba6044d8695d361a3708fc2bb96084d938bd361a37082bb96a808,0x14da9c5c471082bbca2bc1616643136951711a420aef28af0585910c4da0c5c461082bbca2bc16162431367117116420aef28af0585810c4d8935c451082bc06044d88b5c449082bbfe044d8835c441,0x108279f85c9e3c37278d8dc305a819a0209e6c17278e8dc9e36370c16a06600827918bc9e36370816a0608084d8675c6ec23f0821348452bc1a0c4d8eebc6ec23f082bc1a1fc421363ba71bb08fc20af0487f108,0x107a4209ebe1727908dc9e40370c16a2e07a4209ea81727900dc9e3c370c16a1e0544209e9627278f0dc205a8981490827a585c9e3e37278f0dc305a8781490827a00bc9e3c370816a1eb008279b8bc9e3a370816a16a8,0x1501b81d403837082d20aa808500d95d403637085c2d20608500d13d403437082d1fa04501607d403837500d0dc30b4828402140462f500d8dc20b481820209e5ba71e100fc205aa487f10827af89c9e40370816a36,0x478e03f081fd4b4a482140599f152478e23f0c2d29e1ea4214047af1e380fc20b4a487a108500d53c541082d28a04500d33c519082d24204500e13d403837085c2d20a08502001d403837082d20ab008,0x47f908246ce9c82603f0814e721fc42091c3af20988fc2053a087b108246c89c918e370814dee5808246c85c91903724638dc305379960214039cf1e388fc207f52d29e08501be1c78e23f082d29e2104214037d7,0x11fc4213390574ce40dc22d2b0ad7b831338e574ce38dc21b19170ad7984133b2174ce40dd338e370c2b5e658082471ebc82623f0814e8221042091c7a720988fc20539e88410824716bc82623f0814e82,0x4205649820213db1cf23488fc207f52ccfe084f79e3c8d223f082cd062104213db24f4f6c8dc22b190b31c8313391d720c08fc2084d2114ad9e83133b3af20c08fc20ad9e87f1084cece9c83023f082b672,0x125a88dc96a0370c1592ea80825b505c96a23725a78dc3056499802096c22725a78dc20564b9602096c21725a80dc969e370c15926580825b48bc96a2370815936180825b00bc96a037081592e100825ab8bc969e37,0x5b0b04e8413910074e290dc20b04e8151084e3f81d38a437082c13a05242096c3af25a80fc20566e87f10825b0e9c96a03f08159b21fc42096ea2725a88dc20564fbe02096d62725a80dc20564daa02096d617,0x5264a37080534a61d82126782749908dc20a61b8602126542749908dc20a6178202138a1cf25d08fc207f52c1be084e35e3c97423f082c1c621042138d78725d08fc20b06f8841084e2913d38a43708fcb4,0x14ea095d3a8237081c140c2c55610304f6bcb1d83f081b7fa210420c1641730430dcc10a370c1b776052420c1382730408dc206ddb86021267daf2c250fc20a63e884108499f69cb0943f08298f2210421264a57,0x4b15a8119084ec181d3a8837082c56a0444213af4074ea20dc20b15a8109084eb881d3a8837082c56a0404213ad0074ea20dc20b15abe0213a844f4ea10dc2030b1568213aa81f4ea18dd3a84370c2c5625808,0x4ee9a370c21cb6052420eecc2f3ba60dc20872baa020eea4273ba48dc208727820213a89cf2d690fc208451ff47b52c5fe104ea1f5cb5a23f082114b17c8213aa9a72d688fc20b17a87f1084ec601d3a883708,0x53fcc074fe58dc20b428aa0213f944f4fe50dc2030b4268213fb81f4fe58dd3f94370c2d0a258084fe495d3f923708140c2d0960c3bae69cc89e3f0821d2a1fc420ee9e573ba78dc201ed21cc6083bbd05cee9c37,0x1082d0ae044fe593d3f9637085c142d0a20c500981d3f9637082d0a2d008500501d3f9637082d0a2c808500081d3f9637082d0a2c0084ffc01d3f9637082d0a2b8084ff781d3f9637082d0a2b008,0x53f97cf32788fc207f51eb4b44d8313fdf8732788fc20b44d8849084ff361cc9e23f082d1362104213f95d732780fc207f52d12a084fe969cc9e03f082d1221e84213fc8971e4420b4248b43782a10c4fe615d3f9837,0x4313d458f37888fc20b2e78841084f5161cde223f082cb962104213d104f4f440dc22b19070b2c28413d58074f440dc20b2c2be0213d0c4f4f430dc2030b2be8213d421f4f440dd3d0c370c2cb0a6008,0x1508fe5c8213c978fc30b5b087a9085087d5c819082d6d6045087b5c811082d68e04508795d421e37082d64604508713d421c37080c2d63a08508695d421a37080c2d636084f43f3cde223f081fd47ad2cb96,0x126ec21fc421134e5744d38dc2015505349b91831137e2744d20dc209b8f98021136a2744d18dc209b8d84021421dcf3c980fc207a52d6ce08509061cf2603f082d6ce1fc421421bd73c978fc207a52d6c208,0x1082c8ce2104213c018741a88fc20b2318841084ef313d3bcc3708ac641c2c83a104f0501d3bcc37082c83af8084ef293d3bca37085c142c8320c4efb03d3bca37082c82a580844db6bd041a3f08,0x10c505a81d40da37082d372d008505601d40da37082d372c808505181d40da37082d372c008504d01d40da37082d372b808503615d40d837085c2d36e08503595d40d63708140c2d3660c4f0063d06a23f,0x59022a04136856d1fc42e50bb4703310f45312b274ed2c9c40ac228b1c285690c15c540394f0f0451d193b372f142d2562c70a14643140fd8f46b80fc20b50187f1085035f5d1ade3f081eb47a52d3f2,0x44f113e43f912645011ce62022a014907a456d1fc42e91c1c3749c70ee970d853616d7d84d9345d35092f4d86b5d34d6d74de9a3c2a94ec9d5d3b26d70d043911046004290a64b0918ac9183c112642d11fdc6,0x10bc43190e443513c08a805241e915b47f1183ba6b5c9eba9727aa25c9e96973bb745c9e7f172505d5c491122448111e4944d173bb2a5c9e6c974d9325c944ca7251325c3d910444b11c643f110a44c91c844d91384729,0x4803f110a680ac9194022a05690ba44070cb270d6470ee970f453106d74ed2c9c8e14ec9b5c3190d043912c08104da15a42e50bb4503390c45313f2719afc9d3b29574ed2a9d312aa719aaa9c8e923c43c9,0x5403757500db5c3d910444b114247190fc44291324721a02b2469808a826a0a104da16a1a16a2221cb215b4873082e5284d3653c421f27d03812a44094d3633d363b27250ec9ca8319364c97251325c4208af0f64411,0x1a82970a0b9456d0bb4603390c45313f2719afc9c403ba48ac2485b90c446acbd1168d7183bc1a5c9e9697e8e03bb745c9e7f17b84d3633d361757251345ca8318eeca97279b25d364c97251329c944c9723a473914044990fe4561,0x45137614f497b4bd3760cf497aabc57b182c9084d85b5f61364d174d35d5d361ad74d35b5d37a68f0aa4a85193b27574ec9b5c3911046004290a64b0918ac9183c11264561500dd5d4036d714242d115a540394f500e33c539146469408,0x10ac53760cf0b2496e8a7f025b9c5ee134d8cf4d85d5c944d172a0c625b525d364c97251329c944c97248464112643f915854037570f6441117e43f110a462918c42992c246a02b246500db5c5098808a82970a0b9456d,0x4abb193b4aa74c4aa9c66aaa7255fabc2f10c6439108a42311984b0918a2918ac919b022a02e10c499a49c69949a325c3d14c41b5d3b4b2723853b26d724249290c643911a04006913c08a805342e510,0x1250435124c45022a02e50c23e45611cc540375724454036d714244035113644e11ca493124e4e022a056d0c4e2933c95a6a74e3a43c95a5174c4255c33109046790f443c94eca55c91929ec6,0x11082abc4c292f24c24bce4092f10824bc109685040256530571ac0cc4385100486213282a74d3633d32812f4d3653c131f02a14624ac15c43310e148951425249390808a8082404909,0x108043c115a4561500e53d4037570bc43190e441c125454036d714254038cf14e451919f0202e515b4309614f2da1d3c6ecf07a41c114ac2ca3215c43183e16120c0a04c2aaf24c2abce40aaf,0x47e119f0202e508499a49c69949a325c6910f453106d70d453b4b2723849014ec9b5c3190e4468125c4f0202e50bb4303110ce4668b574c42d5d3cff074f3b41d3cdb074f3241d3cb7070745313ca719af29d3b26d74ec9d5c969,0x11e846146461f846156460e443190bc67020101490484862cd74c9335d3c5a874f1221d3c36874f0921d3c12874efb47c864f2f4c9bcbc889056412908053c6f4f4effa3c1d115cc625e47f51897121c451918559181c122049511e846,0x420b4268106d1262420b156813e2604bf6d74d35b5d3c5c874f12a1d3c38874f09a1d3c1487130a4bd35092f4effc7d3db34f22445e90407203d14f6cb3d3b295724647f318833193bec8f4ed2a9d312aa719aaa9c98122045e12544871,0x540394f26a5805596855988af9685b368aee497190b4958b4d88af9b856d2d6c62d3f6156ee2beee16d6e2c7562bc162c70a4c2024989082d63a042004989082d636041f44989082cafa041d44989,0x114a48991ea460ec4571182992c2462b246500db5c5211fc4626c4989b00b96a056d0c0b6442127f125d375cd72564a5d3626af27e74bd377d2f255f4bd364d175035d5d361ad7503a25d37a68f5086b5c2a95086d5d3b275723648a10b44569,0x47f118571189c12665c02e5a80bb4304c110849e6c974d9325c9e472f4d89cbd421d4f5094a1d3b26d726e450112643c10ba42b908e48c921048311564561154540394f500dd5c22908c42790b8442913254038cf,0x11e8c6272429d1851d189c11b0474114a461ea4608a49b12625802e5a8080dc432944a9b5d3106d7500021d3fee874ff721d3fb91f4fe5b3c957caf44b2c9c957f2f0e042411f043d10f243b94ed2c9c8e14ec9b5c2291d643b1,0x4566d838515e42912c556601825a53b275708043c115a4561500e53d403757500e33d4036d714e45214ec9b5c3992744f02e515b42ed2c6c2101c242414eaa4bc957f2f4ea9a9c957caf4fe4b5d3f93571e84841508753d425287,0x11fc45750e1455968aef28813793174f1b55d375cd74f1b35c2b907e47f71870b26687f12be5a0cf4afaa8335180b242b1f04dd833ee029925ba29d34d8cf28c46180496e717a01b0496aeaf2a0460a846188498948,0x1204dd755c9593174de4a5c9592972564a9c9e94dd7b5c91d8a709642112475c5c6c12467abc2991858115e42610ec49e14ea529d421ccf15f46508753d3617574d89cbc2390ae4499164464120e53a85571c0498926c630b266856d2c6c6,0x14dd7b5c29118e496e69725b9a9c2991861918442610ec44b9279fa5d3a95272791cbc96af2f5086d5c57b19421ad74d85b5d3626af06e49d10ae450119046491c04831147c626249a9a80b942ed2c6c61fc45a8683852bbce2bb82,0x12825ababd421ccf25b9c5d421d4f4ce3d5d339f2f4ce3b5c57b1896e8a7172464120e496908047f7189d116c461118649b1500b9456d0bb47f1580ce46096d69725ba45c6094dd755c6c14de4c5d3a82d74de4a5c52b187ab189e9,0x108047f7189d126249a9ac0b9456d0bb47f10e156061375d574de4c5d37929727a5375ed715f460965338f571b05339eaf4ea529c2b917253a85571c04989402c99a15b47f115d43852be5a2b5e2140cf4291,0x43851825b5a5c96e9171825375d571b053793174ea0b5d37929714ac61eac627a5375ed70a4463925b9a9c96e6974ce3b5d3a952725abcbd339f2f5086d5d421ad72824a010a646186461116c426106e42b91724641192470120c451f18969,0x1200c626c5402e515b42ed1fc438160184ea529c6c1508733c209508753c9f14d89cbc9f90a84610643b128441b9276449920e53a855725a42011fdc6274470126249b1600b9456d0bb47f116a1a,0x43b12884803189d9172464120e53a855725a42011fdc6274470126249b1740b9456d0bb47f10e04509426af508733c945f17508753d3617574d89cbd3616d72518a9c4190fa43e10fe449920e496908047f7189d1,0x41b927449d926249a9c40b9456d0bb47f1104d85d5c9e14d89abd3a94a710645056d2bc16159b615d4b1698385600a448096eaa7182496e7171b0496aeaf4ea529d421ccf508753d338f574ce7cbd338ed70a64618445b1,0x11b053793174ea0b5d37929714ac61eac627a51390af15ec64d85b5d3a95274d89cbd421b575086b5ca314dd7b5c8590a242a118851106426913a44d913443b12864a1128a53a855725a420120c47f71851f188611c0464112642b9,0x45e11d048311851114854038cf500db5d3f95574f6c53d40394f500dd5c7a917c45711584a3906e49d12684989cc0b9456d0bb4313d10cf1309abc7d9f8100bb43352cb520b38ef81444e025d1393172125375d57,0x10e643a12c0ba45b91834b1b0be0506b11a44c1509749a425c6a91a247e14f5621d34d6d79829044c292f4d424bd3d431f304ecbd267b2f4f6cd3c7f11ae46a117a4101c807e53c6d574f79c3d3db2cf4f1b35d3d0ccf4f79a3d3fa4a7,0x660a510e843992a0c60ae536272f508753c8395094a1c4994f2dc1c20107441c1504441d3c6d5707e47f7193c6cd715cc606e49d123449b1c00b942e91fc4b1b08403394c42d5c1094c4f29c4c2b2f0ca44c28af20046f8,0x12644d02e916e4acc68b1598b17ebe060944c970fa43e10c0ba454f39803015123048b922c48a95036b3c8674974ddf2bc9e92198c9c28905a457918141d810853793174d35d5d364c974dd7b5d34d6d710c4291,0x41190ec4a6129653cb7074f1b55c94272f08041f9508753c7f7188390fe4a831942528707441c14f1b35c573181b9274499126c7202e50ba47f10c4ca0c9d324cd704c53ace8704253abd1f130acbd3aba9f130a2bc6d9f815cc6,0x5b0538e88452816a420124714bc1e9102c9ee14e3a15c431806f91bc46e91b849308af4eaea7c930b2f4eaf47da13ace87d827a534d7574dd7b5d34d6d70a4660a691c44599162491c72f247129c6c915e4261,0x4a831857318b0318a4906e41c12746c02e515b4202c94dd853f613760cf4d35d5d38e88f4d35b5c299198660a691c44599162491c72f4f2dc1c1f14f1b55c20107e4a8319502e92c9ee2c9e22c172b42b31a2c566,0x10bb47f10c4e3ac3d38a4cf4d35d5d38e88f4d35b5c6619821e53bfe9f4ef353c91c32f2471cbc89119c45a9c82a04a79247129cab9188691b24579046453114854038cf500db5d38a14f500e53d40375719e45711584a714f1b35c1d1,0x42e50bb570b1b08403490ca470b6af4c45abc417190ac238414382911416c44210f85339eaf4d89abc9426af0ea5421ccf4ec9b5d421d4f4cecc9d363b27250ec9d3b4b2720e45d112844010f2451d18a8926c5602e5,0x534d94f0c2740403ba68ae4588490c20a461f847894f5123d3fcc874f4c47d3fb91f4f4333d3f94cf2a653db2cf4f6cd3c70cb2717a43591fe47c10f443b94ed2c9c8e117853b26d70e849d120d461fd462a24a9126849997c,0x53d54874d89abd3616d74d8ec9c4a92aa534d8cf19a2b5d3d448f4f2da1d3cfe874f3b21d3cda874f3221d3c6cd74f1bd3d3c8f2f08041f906e41c1274451d187f518a892a4430110647c9a02a04626a49a1980b942ed6021144066d327,0x6a02e50bb5803095a4a74c9335c209044495a7171d04955ed71e653da0874f63a1d3d7c874f5aa1d3d10cf4f5641d34d7574d35b5c989440bb4ae30855988b2c38ae55855bd8b2e68acd983352d0de0e14b08291fe5421b574f4c47d421ad7,0x10de53d114f19646514f5621d38ea8f2ae53f93571e848314f5123d421b574f4c47d421ad74f4333c9426af4e28d3c943b274c9bcbc7f11fa467110243890924129c82ac47c90f843690885c051d188351829d187f518a8926a49a1,0x53c6cd74f23cbc1f906e49d1147462a24a91046413916c47492b249a92665d02e50bb48450c4c93d5c131219dc9c84f18161142b36a134ea2124303b12a84ac10c0b942ed5c0c44bca5d12db2f,0x5702e50ce4b4288313fb91f4fe533d3f96cf2467abd326caf246cc9d326f2f1ec45a104a4ad91d245790464ac92a24999440b942ed0820a47c15086d5d3fb91f5086b5d3fdc874ce7abd338ed74cecc9c5d92b448662a74ca0a9d3fcc87,0x14c9b2bd326f2f04a4864f2f05642014f1bd3c1d12b841c127447f518a89400b9429908064417926ad25d28749706241711e047791dc47691d85284f2f06049a8f2f06642014f1bd3c1d12b841c127447f518a89,0x1080bc41083318af9080ba41051b18af9080a4411324cd70484ae91d853f96cf2bc53fb91f4c9bcbc7b104a42014f1bd3c1d14ff2a1c57318ae11fd462a241c12744999540b94101490484864caf,0x126a4b010c2d67e044fe533c9992c0430b43881142408726c4af90c2d682044f4c21c9a12be430b2d0810a7b18af9080ce4107f318af9080cc41029b18af9080a6410abb18af9,0x41694ce7cbd421d4f20e45c92d44af92ce52171905b91fc4891144de3abd3a82d74de4c5c6c14ddfabc529187a91828109e42b94ea549d421d4f20e47012c04b192624af92ce5305b91fc6a031421ad7,0x4b212be49992624b012c64b49605c6416e430579183290485312aa74c9babd313f274ca0c9c33904c4b592d44af9305c6416e47f1104ceca5c5b91704349052470caa72193abc70df272198c9c361,0x12624b012c64af92ce52054e48564887054f485b91fc460b694eca55d3b4aa70ec4af9145c2c75e640c5086d5c8294fe949c7c14fe4b5d3fcd071d053fb89f1ea461d645e14f6cb3d3de70f1ea45f12d84b09,0x4b012d249992c86c1708450805a41312198c9d3283272193abd326eaf05441211e047791dc47691d84af938ac16e4b4288306c118053a82d725b0a5d3a952725abcbc944aaf508753c944f1720e47011904401,0x5375ed74e3aa3d3793171985377eaf28c4609447414fe4b5d3fa5275086d5c8290b047c11ee53fcd074fee27cb814e35c3c7a919e4b794f1bd3c943aa74f1bb3ca8118571182a118b01186210fa43e109a41a92dc43d10804af92624b19,0x4a414f50c7cc13b2f499ecbc4c292f4d424bd3db34f4f6cb3c5e12da72010117a46a11ae47f12e24b212c24b31785cac640c4fe5d3c957d2f4fee27c957eaf1d6422909047b12664af92815b4841a80c,0x14e3a43d324d574c9babc6610484b811d853fb89f4fe5d3c94392f250ea9ca8118b01183e90f84b992e447b119a440904a4b892ca4b112be49997415b570206b11a44c1509749a425c6a91a247e14f5621d34d6d798,0x430b5b281029d18ba90814841051d18ba9081464113f974f255f4bc7b109041f94f1b55c9194fee27d312aaf19aaabc957eaf4f1b35c7490c842f908641a12e849992be4b215415b4109462a74e2933c946117,0x12ec4be9102d0da041f04bd12f8430b44d8107a12f6420b4488108292f24207a9042104bc1081e94108392f04207f1045086d5cb492ec430b5b1811421d4f2ce4bb1,0x410111306420acc781074930442160107412624c090c14044fee27caf92664c01102d0a6044fe4b5cb012c64bf9102d092044fee47cb412ea4bf1102d0ee044fe4d5cbb9,0x14c9bcbcba93104c39100004a4c31082b3aa044c9babcaf930a430acd9810b89308420845]

private theorem ok32 : run pk32 cert32 = true := by decide +kernel

private def pk33 : List (Nat × Nat) := [(0,8),(1,7),(2,6),(3,5),(0,4),(1,5),(2,7),(3,8)]

private theorem hpk33 : ∀ x, pre pk33 x = startAt 33 x := fun _ => rfl

private def cert33 : List Nat := [0x10823d0eb0082b2569eb38f820626688e9082b1b0bcac2837081890eb008a95aea2c3e0886a48e908a6c2ea2836088436c021074bd77003e0824d49508821074a5741d28dc2019d2539608,0x10c446bebc111e3f0826a9a22442111c217445a8dd1168370c26a0e05242125a9d7e963e082394a5e682125efafe963e082979a22442125a857496a0dc2014d2970e083f4af5f040f82093523da2083f5b0bcfd2837,0x1082ee7e9c19fa3f081ab52224420bb9daf067e8fc206ad68849082ee2ebc19f83f081ab52210420bb584f2ed60dc23f06ab2820bb56572ed58dc201150434105fc1aac614445a75c111e3f0823b48e526a9a,0x10825ee604431695d0c5a3708067497b58210cc62743168dc2097b7819908431613d0c583708fc25eca08431595d0c5637080434105fc25ec6102eece9c19fc3f081ab5a238420bb9faf067e8fc206ad68891,0x4310cd797e006cf8fc3097d688f108433165c1b3e3f0825f6a25f5a23a4310c9fa706cf8fc2097d48891084317d5f402097dd8110cd717d00825f1225f5e19a4310c5ed7c80825f2e04431795d0c5e37,0x534d2cf044420ae3e81134d84f4d360dc23f0ae3282134d6574d358dc23f0ae3182134d44f4d350dc20ae2e81134d24f4d348dc20ae2c811351a1f4d360dd34d2370c2b8ca6808431675c1b3e3f0823b48e525f5a,0x4ae548841084d426bc1dc43f082b9521fe42134d54f050420ae52811351d1f050420ae458ae5685c10c4d46c7c131082b9162b95a15e43134d4cf046420ae40811351c9f046420ae338ae4483390c,0x1316f0bcc57837081c14eb0084d3673c1dc63f082254ae5782135458707718fc20ae5788e9084d4ce1c1dc63f082b95e23842134d7d707710fc208952b952084d4767c15907718fc30ae578849084d42ebc1dc43f08,0x109068fc207074889108316f6bc241a3f081c1da212420c5abaf09060fc207074884108315d95cc5763708045410d0417f07051850c5d017315e8dcc576370c1c146040420c5be17315e0dcc576370c1c146f808,0x411167657459d8dc2010d0417f09d5184116be17459e0dd1676370c27546f80845af0bd167837082754eb008315e75c241a3f0823d48ed23947076840c577d709060fc208ad229489d22547074850c5bfa7,0x486f4850ee62173b7f0dcedf6370c21b46042420ee3c2f3b7e0dc2086d3ac0211677d709570fc208a52274895275d21045aaebc255c3f08275d221042116f49707e4209d5089d6383990c459f95d167e370827566,0x1ccc4bcb4ac11e1e1c1f2285c7c16371f030dc304787b20207c78171f050dc7c0c370c11e1ec0081f0b8bc7c0c370811e1e58081f0b0bc7c0c370811e1e10083b7df5c26a03f0822b48a52274895,0x147860dd1e0c370c2861ed008479089d1e0c370828626a808478b8bd1e0c37082861e5808478b0bd1e0c37082861e10081f1ae9c2c563f0811eba2384207c57a70b150fc2047ac8891081f0315c7c0c3708d4,0x5326c2f4c930dc20acc7840209097a70c590fc2052ec889108242985c90523724130dc3052c7ae0211e11d70b3d8fc208e5286ba084795e9c2cf63f08286b22244211e0c5747830dc22f2d2b0a1878411e9c17,0x12b3b21fe421327faf0c810fc20acec87b1084c9393d324e3708ac2b322084c9315d324c3708b4ac2b31e0c4ca503d325037082b31ab0084ca089d324c37082b326a8084c9b8bd324c37082b31e5808,0x108218b15c862c3708d4ccc4bcb4ac1349e1c219d05c863037218b0dc304d27ac021324fd70c810fc208952b3b2084ca0ebc32043f082b3b22104213283a70c810fc20acea8841084ca06bc32043f08,0x4841084a0c15d283037080534a72b821282c574a0b0dc22f2d2b0a7278412874274a0b0dc20a72bac0212874174a0c0dd282c370c29c9eb008219de9c36743f08135322244208663a70d9c8fc204d4a8841,0x4213c6c574f1b0dc22b0b2678213c6a4f4f1a8dc20b2648109aa3a70ee08fc20588a88410826b285c9a7237269c0dc30586b814908269b15c9a6c3708d4ccc4bcb4ac1619e1c4a18e9c37143f0829d2a,0x4208452ca2a084f23ebc3c223f082ca2a1fc4213c8daf0f088fc20b28a87a9084f2d25c381082c99a2c9e60ce4313ca09f0da420b2698b27a82e90c4f1c15d3c7037082c9ae044f1b93d3c6e3708ac2c9a2,0x4af97aa021375a4f4dd68dc20af948113c6fcf0f090fc208452ca36084f3b61c3c243f082ca3622a4213cdb870f090fc20b28d88a1084f3261c3c243f082ca362264213cb7870f090fc20b28d8891084f1b75c3c223f,0x4afab8afbc85710c4dd6b3c3d9082be9a044de8a7c3d9082be6e2beb20bc43137604f4dd80dc23f2d0af9a831375e574dd78dc23f0af99821375c574dd70dc22d2b0af978313792174dd78dd375c370c,0x4668637080ee4608084dd7f3c46443f082114afbd82137a78f11910fc20afbf8891084dd775c46423f0821348452beea0c4ddfebc46423f082beea1fc42137a31f102420afad8afbe85790c4de447c40908,0x108256e222442108865742218dc21f1d1b19170959186066e7a715d78fc203bba88e10819b4ebc575c3f080eeea22442066d3a715d70fc203bb888910819b805c668e3719a18dc303b919c02066962f,0x45a843f082b0e2210421313fa716a10fc20ac368841084c4195d310637086c645c2b046104c458bd310637082b046080823d4e9c59e43f08148e22244208f721723c40dc8f06370c1484678084234e9c57fe3f,0x1081c36ebc617a3f08105621ec4207106171c2b8dc70ac370c104de05242070a6571c298dc223211f1d1b19170413188070ee171c2b0dc70a6370c104c668084c42f5c5a843f082254ac38821313faf,0x512ac5744ab0dc2015505349b3783112a65744a98dc21f1d1b191709b3186112ca2744a98dc209b339602070f3a7185f0fc2041588891081c37e9c617a3f081055a21042070ddaf185e8fc20415887f9,0x12c6c258084ecd8bd3b2637082c6c608082657e9c64023f0815f5a210420999817264c0dc992c370c15ede05442099265726498dc223211f1d1b1917057b188112dfa718870fc209b56884108,0x422b190b1b48313b284f4eca0dc2170b1b28213b82074eca0dc20b1b2ae0213b70074eca0dc20b1b2ac0213b26574ec98dc219170b1b18313b6e174ecb0dd3b26370c2c6c668084ed283d3b283708,0x4213b2bcf19290fc208451ff4b1d98313b738719290fc20b1d98891084eca75c64a23f082114b1d68213b4baf19288fc20b1d687f1084ed2e9c64a23f082c7521fc4213b49af19288fc20b1d687a9084eca93d3b2a37,0x4841084373e9c6c3c3f082621a2104210dbbaf1b0e8fc20988687f108436ee9c6c3a3f08262121fc4210d9a5743668dc2010d0417f098658410dcc1743668dd0d96370c26186600843698bd0d9637082618608,0x4aee6ac0213616574d858dc21b19170aee1841364c174d868dd3616370c2bb8660084d8e89d361637082bb8e58084d8e83d361837082bb8258084d898bd361637082bb8608084373ebc6c3c3f0826222,0x121348452bc1a0c4d8ee9c6ec23f082bc121fc421361c4f4d870dc23f2d1b0aee6841361a574d868dc23f0aee582136620f4d870dc20aee4be02136184f4d860dc2170aee282136601f4d870dd3618370c,0x5361bcf1bb10fc208451ff4af098313699871bb10fc20af0988a9084da1e1c6ec43f082bc262284213675871bb10fc20af098899084d98e3c6ec43f082bc2e2244213663871bb10fc20af098891084d8675c6ec23f08,0x145ee8dc2010d0417f09e0584118021745ef0dd17ba370c27816f80846000bd17bc37082781eb00845ff85d17bc3745ed8dc309e019a02117ec1745ee8dd17b6370c27806600845f689d17b637082780e5808,0x10c2d2066808501b05d403a37500d8dc30b4819802140581f500e0dd4034370c2d20a100850118bd403637082d206080845ee75c765a3f08217485521348452789a1445f6e9c765a3f08278921fc42117ba57,0x12d29615c431403ad71b6420b497811403a57500e8dc20b48581140384f500e0dc2170b482821408007500e0dc20b482ac021406e07500e0dc20b482aa021403657500d8dc2170b481821407e17500f0dd403637,0x1500e73c78e23f081fd4b4a7821406f871e388fc20b4a7884108500df5c78e03f081fd4b4a4821406d971bc478e03f0c2d2921fe4214047af1e380fc20b4a487a108500ed5c6e1082d2a604501b45c6e1082d24a,0x1d4ccc4bcb4ac14dee1c247a85c91963724640dc30537bae02091c42724638dc20537d9802091b22724638dc20537b9602091b21724640dc918e370c14de6580824678bc918e370814de60808,0x533b2174ce40dd338e370c2b5e658084ce78bd338e37082b5e608082471ebc82623f0814e8221042091c7a720988fc20539e88410824716bc82623f0814e821fe42091c3af20988fc2053a087b108246415c91903708,0x108fcb46c2b5fa104ce493d33923708ac642b5f20c4ce415d33903708b4ac2b5ee0c4cf603d339437082b5eab0084cf189d339037082b5f6a8084ce395d338e37086c645c2b5e610,0x126ed0dc20591fbe0209bd21726ec0dc9bae370c1646658084ce4f3c83043f0821147fd2b6860c4cf6e3c83043f082b68e2244213391d720c08fc2084d2114ad9e83133b3a720c08fc20ad9c87f1084ce513d339437,0x12ccfe084f8761c8d223f082ccfe2164213e0b8723488fc20b33f8851084f79e3c8d223f082cd062104213de78723488fc20b33f8841084f6c93d3db23708ac642cc720c26f4e9c8c803f08164f21fc4209bfa2f,0x420a61b8602138d78f25d08fc20b0718841084e35e1c97423f082c1be21042138a44f4e290dc23f2d1b0b04e8413910074e290dc20b04e8151084e3f81d38a437082c13a0524213db1cf23488fc207f5,0x4213aa6274ea08dc20b15984020c13daf2c760fc206dfe884108305905cc10c3730428dc306ddd814908304e09cc10237081b76e1808499f6bcb0943f08298fa210421264a5749928dc2014d2987608499e09d264237,0x6c0213abc1f4ea20dd3a86370c2c56aa8084eaf01d3a8637082c562a8084ea113d3a8437080c2c55a084eb301d3a8437082c55a68084eae87d3a88374ea10dc30b15a980213aa81f4ea18dd3a84370c2c56258,0x1084ea273cb5a43f0821147fd1ed4b17f8413ad1872d690fc20b17f8891084ea213d3a883708ac641c2c56a104ea193d3a8637085c142c5620c4eb801d3a8637082c562b8084eb381d3a8637082c562,0x12d09a68084fee07d3f96374fe50dc30b428960213f92574fe48dc205030b425830c619d731860fc208ad229489d225470ce850c6185731860dc201150434105fc1c2ae1431978bcc61a37081c2b6b0,0x53fdf8732788fc20b44d8849084ff361cc9e23f082d1362104213f95d732780fc207f52d12a084fe593d3f9637085c142d0a20c4ff301d3f9637082d0a2a8084fe513d3f9437080c2d09a084ff701d3f943708,0x44128d2574a348dc2014d29e16084a3395d28ce3708bcb4ac29e06104a4009d28ca370829e0e18084fe5f3cc9e23f081fd47ad2d1360c5000e1cc9e23f082d1362164213ff18732788fc20b44d885108,0x180084f5e01d3d0c37082cafa78084f5981d3d0c37082cafa70084f5501d3d0c37082cafa68084f5087d3d10374f430dc30b2c2980213d30074f430dc20b2be9602128cfd736448fc20855213484529e92,0x1082cb962124213d458f37888fc20b2e78841084f4413d3d103708ac641c2cb0a104f5103d3d1037082cb02a8084f4313d3d0c37080c2cafa084f6701d3d0c37082cafa88084f6281d3d0c37082cafa,0x10844df09d1346370826e3e18085086f5cf25e3f081e94b5b0821425097278420b58c8b59f82a10c508815d422037082d64e04508695d421a37080c2d636084f43f3cde223f081fd47ad2cb960c4f55e1cde223f,0x420b20a980213bc6574ef18dc20705030b2098413bd8174ef20dd3bc6370c2c826080844d2f5d041a3f082174855213484526ec21444ea05d13503744d38dc309b9181490844db09d1348370826e3658,0x53c36074ef28dc20b20cb00213c24074ef28dc20b20cae0213c12074ef28dc20b20cac0213c001f4ef30dd3bca370c2c83aa8084f0001d3bca37082c832a8084ef215d3bc83708645c2c82e0c4eff83d3bcc37,0x53c018741a88fc20b2318841084ef275d06a03f081ff47f52c8ba0c4ef313d3bcc3708ac641c2c83a104ef293d3bca37085c142c8320c4f1681d3bca37082c832d0084f1201d3bca37082c832c808,0x12cdca60084fa109d3e4e37082cdde18084fa103d3e5437082cdc21808503f63d1ae03f082d4061fc42141220750368dc20b4dcac0213bcbcf41a88fc207f51eb4b2318313c018f41a88fc20b233884108,0x4213eae074f950dc20b3768101084fa701d3e5437082cddaf8084f9495d3e523708ac2cdd6084fa209d3e5237082cddea8084fa203d3e5437082cdd2a8084fa189d3e5037082cdde60084fa183d3e543708,0x4b3978213e87874bc80fc20b39787f9084f9d63d2f203f082ce661fc4213e739f4bc88fc20b3998b39587a90c4f9513d3e543708ac641c2cdda104fb481d3e5437082cdda0444213ec0074f950dc20b3768109,0x4b3858213e89274f1b55d3e52d74f1b35d3e88a72b843712b643a94f9535cb394f9555cc0b39b8113e53cf4bc88fc207f51eb4b3998313e898f4bc88fc20b39b8841084fa261d2f223f082ce662104213e51cf4bc80fc207a5,0x46a9500dd5d3e75272d447092c6490b399980213de70f4f1b55d3db2cf4f1b35d3de68f1fa43714fa1a3cad92b243a92cc53db14f4f9d49cb512044b19442ce662cdde084f9843d3e514f2c44b29157c62d04b191c2ce66,0x11fc4615c46b0a80b942950bb4569142884a191ea4614a4610a82c826084f9d23d4038cf2b446c12c24b612d6540394f4f9d49cb512ac53e4ecf4f93d3cb112d047192c6510b3998113e50cf5011abcac1,0x44c1265ba5d12ee971c3ba5d3106d714244b913c44912684999264498926053d0ccf4f4c47d3d0ecf4efaa9d3bed172a04994b2744b2c9c70cb274c4ac9c5771851914044d912649d115e457115853b4b2726c4b714ec9b5c5394ef235ca31,0x44414ce4b5d324ed7276537a68f5086b5ca85184115086d5d3b27574ecdcbc4391ec456927c47111c246f9500e53d4037572de53b26d70b0478914e4571194036d71ae47f1194038cf1b06a2a0af9b82e50a542ed1414444f9,0x1382cdda0ba457d1fc456d08185840445a35d25a8d74df321d37ba87106511ab2f497acbc431685006441890604149402be6e2b91615e43137614f19b44bc66cea7100445910c5338ed70c0533c5174ca04bc771,0x42950ba47f11419a45e945fb25d364c9745f1cbd36272f18246812be4ae92bc47f118571186191a24f0b376aa02e91fc4519144d85d5d0dcd174d9325d0dcc97172459118250dccaf1684af92ba4af116a4619,0x4e2a02e52c8761fd429d144d3653cbb9f2705c620406ac28ae4588490c436ec9d0dcc972e445912765421ad75086d5cb9927c451f185b11684af92bc4b894d3633ca83181290fe4b0918ae9542cddaa8,0x14d422bca83193bfe8f47902bcb810484129702c04af12be42790f84a410fe4b0918ae9500db5c6b91fc46902cddaa80b9429510157c62a64b294efb47d3e750f4ef2b3d3e52cf28e4ad1500dd5c709500db5c6b91fc46,0x1c42cddaa80b94304b1124470b6af4c45abc70cb274c4ac9c4d912645794ed2c9d3b36af14e47f11857118e2a029115a430299a04795c9cbb9f274d35d5c16910a5377f2f4ddf2bcbb12ea54037571c24ba14d3633cbb88af,0x53392d704e537a68f2a1464dd735d3792974dd7d3d3b27574dd755c4391ec456910847111c2540394f500dd5cbc14fa6c1d3e89074f94b3c55b193b36af2ee54038cf500db5c1290fc43e11b047892b446b914e47f118571183f92c2462ba4b69,0x12c56e5c640b848451c4d41abd3a88cf4d42cbd3abd1f05e48d113844d1132470df274eaa27c70caa722244b120cc61fcc6402b8c22c5662c56e0b8484516e5a07070b6af12c470dd271e044e14ce7abc1914cf145d34d94f,0x412930fc2c83e5cb4640b84b21d8ac378ac398b0708b2328ae569b0d047911a444923caa9d08aaa719aaa9c8f3f27422fc9c66bf27120447111444a94c4fc9d312aa71244bd14eca55c5794ed2a9c539542b8c22c566,0x124044b12f841912b3c62a4492920e44d912844992f653bec8f4fee23cbc915c462c2461fc462904a3924448a122641212ba5e0b376aa0213bff1f4e28d3d3c14874e3aa3d34d8cf05453109574c4fc9d312aa720a4491,0x42e12104308612124c1509749a425d34d6d7304255d2649574d35d5d3e31074f87c1d3e0d074f7ec1d3db2cf21648411fa4b090484ae92fa4833187f3181691fe485121a5a0b37682e1210590413fb91f4fe5d3c70c92f4fee27c70caa7,0x460d2bbd20e146134d8cf2476a9c151247645d324d57246cabd326eaf1d242d129a4a612964a5129253bec9f4ef2d3d0dbb2f436e4bd0dcf27436ea9ca291ce45992fc41912b3c62a2476117045b90bc41292ba4be9882cdda,0x51e43271f10c9c3210aa4291096522b02e116e4891100a443014790c9d328327478babd326eaf0a242d122c48a928ac0b845b92c5621018841714d93c5d34d94f4d86b5d34d8cf04a460920fc21145b9,0x42b94c4aa9d326eaf4d35b5d313f274ca0c9d350b2f12a430105e4c1121c4c094f1b55c3a92fe53c8eaf04846812be4ae92bc43712fa690b37682e1080c443090a8428109242412193abc906eaf478babc7c2eaf2198c9c908327,0x14d42cbc301064417904841292384b012ba4af12be4be93064acd18d5518fdd192651a40b37685b90cd48951045fbc5c69145f6a9c94124e493119853fcd0712451802974fee27c90915e4619c491912242d1,0x116e48911fc57050aa91c65411107501bc1d40dacf500e33c864caf2a846c90c24a02e516e44d39ac0408e9192464118e4c619574d93c7cc660974d98a3d3618cf23645f117e42d10ae5324cd704e534d6d74ca0c9d34d94f,0x12e2534d8cf4d85d5d36628f4d85b5d364f1f17853618cf14e45f904a462910043f94dd853c4312b3462c346186461114c53b26d74ec9d5c5691fd4615d462ee22bcbb8b2f90702c04af12be4c292198c9c3213064ae9982cdda,0x14d85b3c7791744c3118445314ec9b5d3b27571ec45691fd4615d469818c4bb88af2ee2cbe41c0b012bc4af91e64be910043f930a48663270c84c192ba537614f10c4acd18b0d1aa0b37685b922447f110,0x4af12be510b37685b9081fa46a94f6cb3d4036d74f79c3d403757204470930e4bb88af2ee2cbe40c21702c04ae92bc4af92fa4c191fd46542cdda16e43350c4cf629d361ccf2ee7a9d33d7174d97c7cbb9b2f4ce3d5d338ed7,0x4ae92bc4af9502cdda2b9560cc4310cc72741d2d5d0c5ad741d2b5d0cc6a7c000b8431735c210c5d5737fc6f03425f5a23a420179904d35d5cbb57574d42abcbb8aaf310526518fdd18d5518acd18121702c04ae9,0x4bb9e8f780486a0af92ba4af1801fe49c10ea53c6d574f1b35cc590dc4be93125e0b3768ae55897d786ac2840c510767e280c5bf274327c9cbb9f274d35d5cc5aaaf4d42abd0c8aaf2ee2abc121a87006c4b01,0x14f1b55d3c6cd731641790dc4be9312740b376889523a4309791fa53d10cf4f6cb3d3d59074f7ec1c62b03352cd022cb9a0a942ed1824707e925e53db2cf4f4433d0c88af4321abd0c9f274d35d5d3db34f4f4453d34d6d72ee24bcbb872f,0x68a358c080402d14c9335d324d57d843274bd0c9ea74d5a21d3556874d5121d35328704e534d6d74d3653d34d75731a4bb88af2ee1abcc613837fc63144a06012104a6a1c0b012ba4af12be41910bc47f927043a9,0x53db2cf4f4453d3db34f3169cbc6e9316fa5d4036d706646b90b442b906c4b012ba4af12be4c191c243a106e47f927043a94f1b55d3c6cd70dc4be93125f0b37683350bb43812b31e143f60c9cac2957a95263f4a35cac28d7,0x14c9335cc794327a9cbb9ea704e534d6d74d3653d34d75731a4bb88af2ee1abc12104a6a1c0b012ba4af12be41910bc47f927043a94f1b55d3c6cd731641790dc4be93124c71942cdda22546ac38309791fa53d5887,0x53c6ecf4f1bd3c3b10de4be90fc4ae910a4acf1884f18c4960322610b376ad18030bb9f27a0431653c101431633cc612ee7a3cc8131c417978b02ba4d0b376889508a00404bb9d2f43274bd324d57,0x50c56d74f36a1ea0af92ba4af14f2da1d3cc8874f1bd3c3b10de4be9e81604c893127d0b376ad02161011168d7496a35d3688874d9da1d36611f4d8633c61117e4b011883118c1918c525ed2f48446b4bd375d574de4a5c3e9,0x14ce533d1393174a45c5c7a944e025d29049728449692ae46280495920248014cf647c55115253db14f4cf1a3d3b5e9f4f79a3c9f925447a115647e92c24c914ddfcbd375d574de4a5c3e90fc47c110a4acf1884f18b0b193c6ecf4ecad3d0c892f,0x108180422045594eaf27d3b5e9f22a454132653b2b4f4ea253d0c892f4321cbd0c56d74f1bb3d3cda874f3221d3cb6874f1bd3c8c916043b1e83224c490de4be9a82be4af12ba5d0b376810a0925851390af4a34b5d33ee87,0x410a7932a4cb932c440b20e8109b932a4cb932c440b2c28108c132a4cb932c440b15a8107e932e4cb10c2cc72042b64ca108a8042b24ca10860042ae4ca1,0x10ac43290cc4121212460b44cf93284b6932e600acc785c1080de4cb9082c9a2040dc4cb9082c99e040b64cb9082b322041e84cb932c430ad7c81055932e4cb10c2c6d2,0x14fb4c1d3ec1074fabc1d3e9d074fa721d3cb68706641e1086484918b692d24ca1340602c0381084a1d45d2876af4a0b35d34d6d74ffc21d3fde874d35d5d3fdf070d2416925243a90e843994f1b55d3c6cd74fa223c84d18b0d193e9b0724642b9,0x12198a9d3b5e9f4f1b35d3c6d570c843a9162417905a416115442b90c242d13384cf932e530acc785bd2b9520c08841f106a4ee3e9745afa5cc5be973b7dd5d167757315dd5c22908441d10f243c10ee43b14f1bd3d3e890f,0x5312aa74f7ec1d3109571fe44990c647092a643a90e843994f1b55d3c6cd71ae4a710ac43091244579182b9342534d757346534d6d73444121212460b44cd93304cf932e4cb1a42b31e16f43350c21984bd3b2b4f,0x11f24a914cf6c1d3c15074ec9b5d4036d74cf1a7d3c009f15cc61fcc6348534d75734646b929c42b114e42b91e4534d6d73444121212460b44ce93364cb932c600acc785bd0821932bd3bcacf2193cbd3bed1f500dd5d3bfe8f500db5d3db2cf,0x430ad7b8103e932e4d390c2be5e040b24d3108b0042198c9cc290c84bd905e41694d42cbcd294d35b5cd110484849188b90b442b90ac4cb13324cb94c2b31e04500dd5d3b4b271c04579,0x14ce7cbd421b5727a47d11de45d9276453914853b26d727c53b2757147c61f847b115a48114f79c3d3e54cf4f6cb3c7f51857518acd193e888f4fa241d3e9c874fa243ccb13284cc12da6605b921142e50bb44079932e4d39,0x14cf1c5c8d11ee47591d449c92471cbd3d450f4cf129c91c4a74f50a7d3aba9f21e47791ca49a9224453914853e888f4fa241cd493344cc932c4ca12da5e05b921142e92c6c61030047d94d8635c9bf69715ec64ce3b5c9bbf2f,0x4acd193e9c874fa243cca12da5d05b921142e50c316acbcc576d707241a112a46094c42d5d364c974c4f29c5e91244acd193e9c874faba1d3ec0874fb4a1d3e890f32c4ca12da5405b90ba570aef39b0513ace874ce435d3abd1f,0x14fa243cca12da5105b9044ca0c9c3014c9babcc1132e4d311816e42e10813841911c37cbd34d94f1c3729d34d8cf12c410935853617574fa641c6192ca47091be5403757500db5c6b914a4d594fa1a3cd511fd4615d46,0x1100d6434126ad25d2874970d4433929a4a612964a514f04a1d3bed1f26a3cbd284f2f0d243612a24cb934e5308412c8760ce4569100684121315db5d34d6d7316acbd350b2f06e416935a4d714fb4a1d3ec0874faba1d3e9c87,0x13344d3935e4cc134c7302e52b366210456d104fe5d3d12c92f4ff7a1d12f09713e48f913a482120646d14e3a23d4038cf4e2853d40394f3605324cd715cc64effa3c5011c4483124a4d313365802e52b36621042e9,0x14f50c7d167757315dd5d3d0ccf4fe929c8294f6cd3d3e31074f87c1d3e0d074f7ec1d38e88f212c625c48f11ac46994f6cb3d324cd71b446a1500db5d3de68f500e33d3f9557500dd5d38a14f4f6c53d40394f06e42091c447f11fe4831270470924847f718d89,0x42991f15c9d1e57271f10a9d1e42a7094428929a4a612964a514f0027d3c15074c93d5d3282a74f6cb3d3db34f20d463644d892a447f932e4d393364d313304d79740b94aced8acd9884110315db5d3d7c874f5aa1c20107a41a1,0x13284d0133e6f02e52b3b62114313ad1074eaf27c8d121e47e7185392ca4b214ec9b5d3e750f4ed2c9c5790e253c6f4f0f453e888f4f1b35d3c6d570ea4cc932c4ca133e4d793405902e5211460915a440261,0x14ec9d5d17b95715a4691204480920053db14f36841c1316fc9cc5aaaf19e41a10fe53760cf4de9c3d32812f4c93d5d3ebf074fab41d3e9b074ca0a9d3de68f4fa223d3cb6870e253c6cd70e453c6f4f4f1b55c4390f443a932c4d7934e4b6934c4cc1,0x4d793504b693284cf1842b3b2040a64261479549c7c5527478b2bc7c2caf4fe5b3c8f909c42391ae54036d74fe5d3d4037574c9355d326f2f4c9b4bc70936647f7189290bc4da935e5802e52b3b60814e46594ec9b5d17ee97,0x4113c8eaf33e4dc10c2c9e60436c4db9080b94105f921e5364e9f4eaf27d361b4f4ea253cc5a92f3169cbcc5aaaf18041a10fc53792974dd755d3e9b0710a53e888f213c607246512345324ecf0c042f90ba42e14c93d3ccc9,0x4845040e84de9081fc41039937a4207a9044f6cb3cdd93304dd1102ccba044f1b55cd79372430b28b811326eaf34c4dc10c2b366041fcc63704203310420cc63704202e9,0x4e1910171411326f2f3784e190c15a411326d2f3784e190c1484107f9382420b34181076938242053a08102f1382420acea8109493804df90c2d136040ea4de908,0x11c84909246ca5d3fb89f1d049190a242693704e593944cb934e4d170a18782091c5273884e490c14e2a044fe5d3ce1138e4e31102d0ee044f6cd3cd7937c4e291015d411324d5735e4de1,0x491b2973964dc139e4e7114001cc4e690814dee041ca4e690814de6044fee27c909246444108c466aaa71f0babc66d1271f1549c4610984299479549d1e2eaf3984dc13944e41485c04]

private theorem ok33 : run pk33 cert33 = true := by decide +kernel

private def pk34 : List (Nat × Nat) := [(0,8),(1,7),(2,6),(3,5),(0,4),(1,5),(2,8),(3,7)]

private theorem hpk34 : ∀ x, pre pk34 x = startAt 34 x := fun _ => rfl

private def cert34 : List Nat := [0x12244206ad4171a978dc6a56370c0f6c60444206ab0171a968dc6a56370c0f6c60404206a882f1a958dc203db1980206a862f1a958dc203db18602125a9d7e963e082394a5e682125a857496a0dc2014d2970e08,0x1082b8c660084d418bd34d637082b8c6180824c7e9c1d243f081515222442093421724b70dc92d6370c150c60424210c9fa706cf8fc2097d4889108433985d0c603743158dc3097b18119081aa7e9c1a9c3f080f752,0x48952b952084d42ebc1dc43f082b952210421351b1f80082b9162b95a15e43134d2cf68082b8fa044d3613d34d83708fc2b8ca084d3595d34d63708fc2b8c6084d3493d34d237082b8b2044d420bd34d637,0x12104207476571d1d8dc2011d045410d0417f0435186074be171d1e0dc7476370c10d46f8081d2f0bc7478370810d4eb0084d3673c1dc63f082254ae5782135338707718fc20ae5788e1084d35f5c1dc43f08,0x1ac1d21e18334b8bccd0c37081d21e580845aaebc255c3f08275d2210421167857459e0dc2015505349d53831167657459d8dc2010d0417f09d5184074bfa7092f0fc2043748891081d2aebc24ba3f0810dd2,0x421326c2f4c930dc20acc7840211e11d70b3d8fc208e5286ba08478315d1e0c3708bcb4ac2861e10335ae9c2bb43f081d2ba238420cd57a70aec8fc2074ac889108334315ccd0c3708ccc4bcb4,0x4307a27ac021324fd70c810fc208952b3b2084ca0ebc32043f082b3b22104213283a70c810fc20acea8841084c9315d324c3708b4ac2b31e0c4ca089d324c37082b326a8084c9b8bd324c37082b31e58,0x1bcb4ac2159e184a18e9c37143f0829d2a2104212830574a0c0dc2014d29cae084a0b15d282c3708bcb4ac29c9e104a130bd282c370829c9e100835d8e9c35d03f081e92a210420d7741735cc0dcd72c37,0x1082c9a62c9ea0ba4313c6e4f4f1b8dc22b0b2688213c6c574f1b0dc22b0b2678213c6a4f4f1a8dc20b264810eba3a70eb80fc20858a8841083af285ceb72373adc0dc30856b8149083adb15ceb6c3708ccc4,0x4af94811377e2f4dd70dc20af9796021378e2f4dd78dc20af99860213c6fcf0f090fc208452ca36084f1b75c3c223f082114b28a8213ca11f070420b27b8b28c85710c4f1ab3c1a1082c9da044f2827c1a1,0x107c420afa681137604f4dd80dc23f2d0af9a831375e574dd78dc23f0af99821375c574dd70dc22d2b0af978313792274dd70dc20af99aa0213792174dd78dd375c370c2be5ea8084dd693d375a3708,0x10819aa89c668637080ee4e580819a58bc668637080ee4608084dd7f3c46443f082114afbd821375dd711908fc2084d2114afba831377faf11908fc20afba87f1084de447c221082beae2bef215c431375acf,0x12254ac38821313fa716a10fc20ac368841084c4eebc5a843f082b0e21ec4213106574c418dc21b19170ac11841312a274c418dc20ac139602131162f4c418dc20ac118202066d3a715d70fc203bb88891,0x14ec98dc20b1b18202070f3a7185f0fc2041588891081c37e9c617a3f081055a2104207106171c2b8dc70ac370c104de05242070ee171c2b0dc70a6370c104c668081c2d8bc70a63708104c608084c42f5c5a843f08,0x1084ed2ebc64a23f082c75a1fc4213b4ba719288fc20b1d487f1084ec995d3b263708645c2c6c60c4edb85d3b2c374ec98dc30b1b19a0213b5c0f4eca8dc20b1b0980213b4a0f4eca0dc20b1b0960213b362f,0x1080f996a8081af309c6b9637080f99660081af305c6b9a371ae58dc303e61980206bba271ae58dc203e63960206bca2f1ae68dc203e65860206ba62f1ae58dc203e61820213b29d719288fc208452c75a,0x11af3e9c6b9a3f080fa1a2104206bcdaf1ae68fc203e8887f9081aeee9c6b983f080fa121fc4206bcbaf1ae68fc203e8887b1081b0605c6ba2371ae68dc303e658111081afd05c6b9e371ae68dc303e658101081af38bc6b9a37,0x10c261960464210dce2f43668dc209865aa0210dba2743658dc209863960210da62f43658dc209861820206be3af1ae70fc203e8a8891081af8e9c6b9c3f080fa222244206be1a71ae70fc203e86884908,0x1262121fc4210e27170ea42098728988585990c438545c3a108261ca262161644310da4d70e642098818110da2d70e4420987f8110da45743690dc20986f8110da25743688dc20986d8110e2a1743690dd0d9a37,0x14d898bd361637082bb8608082513e9c6e223f081541a21042094861725080dc941a370c15396042420943a2725058dc2054e39602094262f25058dc2054e1820210dcfa71b0f0fc209886884108436ee9c6c3a3f08,0x4aeeb811361e574d878dc20aee9811361a574d868dc23f0aee5821364e2f4d868dc20aee5aa0213616574d858dc21b19170aee1841364c274d858dc20aee598021364c174d868dd3616370c2bb866008,0x53619d71bb08fc2084d2114af06831363ba71bb08fc20af0487f1084da0c5c439082bbca2bc1616243136711710c420aef28af0585810c4d8835c429082bbf6044d87b5c421082bbee044d8815d36203708,0x1f8081d7b8bc75ba370811016a8081d7f89c75b637081101e68081d7f85c75bc371d6d8dc3044019a02075ec171d6e8dc75b6370c1100660081d7689c75b637081100e58081d718bc75b63708110060808,0x485d215484d2114442687075efa71d6e8fc2044268841081d76e9c75b83f08110921fc4207616171d6f8dc75bc370c1101e05242075ba571d6e8dc2011d045410d0417f044058607602171d6f0dc75ba370c11016,0x4209ea81727900dc9e3c370c16a1e0544209e6c17278e8dc9e36370c16a06600845f6e9c765a3f08278921fc42117bc5745ef0dc2015505349e0783117ec1745ee8dd17b6370c2780660081d6e75c75b83f0821b4865,0x1082d20ac008502481d403837082d20ab808502001d403837082d20ab008500d95d403637085c2d20608501607d403837500d0dc30b4828402140462f500d8dc20b481820209e5ba71e100fc205aa487f1,0x1084cec85d3390374ce38dc30ad7996021406f871e388fc20b4a7884108500df5c78e03f081fd4b4a48214047af1e380fc20b4a487a108500e13d403837085c2d20a08502d81d403837082d20ac808502901d403837,0x14f7485d3db0374f6b8dc30b319960213391d720c08fc2084d2114ad9e83133b3a720c08fc20ad9c87f1084ce415d33903708b4ac2b5ee0c4ce395d338e37086c645c2b5e6104cec89d338e37082b5ee58,0x4213de78f23488fc20b3418841084f6bf5c8d203f081ff47f52ccf20c4f7965c8d203f082cd022ccf21fe4313dbfaf23480fc20b33c87a1084f6c93d3db23708ac642cc720c4f6c15d3db03708ac2cc6e08,0x16c645c2c126104f6c73c8d223f081fd4b33f8213e418723488fc20b33f8869084f8be1c8d223f082ccfe2184213e1d8723488fc20b33f8859084f82e1c8d223f082ccfe2144213df98723488fc20b33f8849,0x4b06f82138d78725d08fc20b06f8841084e27f5c97403f0820147fd1fd4b06c84138a44f4e290dc23f2d1b0b04e84138d6274e280dc20b04daa02138d6174e288dd38a0370c2c12ea8084e2795d389e3708,0x4b4603f08211f2210420e9e4173a630dce98a370c21176052420e9a6273a608dc20845984021267da72c250fc20a63c884108499295d264a37080534a61d82126542749908dc20a6178202138a1cf25d08fc207f5,0x59070b15a8413a864f4ea18dc217050b1588313a844f4ea10dc2030b1568213aba1f4ea20dd3a84370c2c56a60084eaa07d3a86374ea10dc30b158960213a82574ea08dc20705030b155840e9bda7,0x49dca87f10845d209d17123708276ae180845d205d17183745c48dc309da5860213a89cf2d690fc208451ff47b52c5fe104ea1f5cb5a23f082114b17c8213aa9a72d688fc20b17a87f1084ea213d3a883708ac,0x4217050b4288313fde074fe58dc20b428ac0213fcc074fe58dc20b428aa0213f944f4fe50dc2030b4268213fb81f4fe58dd3f94370c2d0a258084fe495d3f923708140c2d0960c45ce69cc75a3f08,0x4212904274a338dc20a783aa02128dc274a328dc20a77f820213f97cf32788fc207f51eb4b44d8313fcd8732788fc20b44d8841084fe575cc9e03f081fd4b44a8213fa5a732780fc20b44887a1084fe593d3f9637,0x1082cb0a0404213d58074f440dc20b2c2be0213d440f4f440dc20b2c0aa0213d0c4f4f430dc2030b2be8213d421f4f440dd3d0c370c2cb0a60084a3c69cd9123f0829e8a1fc42128d2574a348dc2014d29e16,0x4de223f081fd47ad2cb960c4f55e1cde223f082cb962124213d458f37888fc20b2e78841084f5161cde223f082cb962104213d104f4f440dc22b19070b2c28413d7c074f440dc20b2c28109084f5a81d3d1037,0x13c978fc30b5b087a9085087d5c789082d6d604508fc5c789082d67a2d6c6148431421ed71e0420b5a3811421e5750878dc20b591811421c4f50870dc2030b58e821421a5750868dc2030b58d8213d0fcf,0x53bc6574ef18dc20705030b209841421dcf3c980fc207a52d6ce08509961cf2603f082d6ce2004214253873c980fc20b5b387f908509061cf2603f082d6ce1fc421421bd73c978fc207a52d6c208508fe5c799,0x146168dc209e5a960213c018f41a88fc20b2338841084ef275d06a03f081ff47f52c8ba0c4ef313d3bcc3708ac641c2c83a104ef293d3bca37085c142c8320c4ef215d3bc83708645c2c82e0c,0x4b3768119084fb481d3e5437082cdda0444213ec0074f950dc20b3768109084fab81d3e5437082cdda0404213e9c074f950dc20b376be02118918f46168fc209e83884108463283d1862370827982054421187c0f,0x60022a0413682e515b42ed1811643590d45363b271aeec9c503e728aef285690c4d9345d3b275711442e114e5403757182d24a2c70a2bbca2bbda15b4513e758f4bc80fc20b39987f1084fb901d3e543708,0x113c60022a0413682e515b45070dd270ac470ee97984d85b5d35092f212534d6d74d86b5d37a68f08a53b27574ec9b5c2910ae43f110442192c246702b2460b84539500dd5d4036d713c4241150540394f500e33c52914646,0x42910ae4c020413682e515a42ed140da6a06bdf27881ae5d5d34d8cf11244410ee43b11af345ca8319364c97437325c6bcca71af325c85911443c10d04539500dd5c2f90dc43f10c843811045e0ac9194036d7,0x4403ba48ac2485b90c0bc6413b29574d424bc5751850b1c48ae4285710c2145364c971af325c86921842f90fc432110449022a0413682e5101c3ba5d3106d71c32c9d312b270aa42810bc53b4b274ec9b5c261,0x115b42f50bb46138a4cf1af8a9d38e90f1af845d3109570d4428118442f10ba53b29572204a7b18abb186bbaa74ed2a9d312aa719aaa9c24909842b90be432117e4b0918a2918ac919b022a02e10c0a242594c4fc9c66bf27,0x111043b90ec46bcd174d9325d0dcc971af329c6bcc970be43710fc43210e044110d043c11144539500dd5d4036d722244f17008a82b91615b42e91421253616d74ec9b5c2b90fc54036d713c470202e52bbda,0x14a4525d25eaaf15ec64ec9d5c8914ec9b5c8991c442e108c4539500dd5c2b91be41f91c054036d713c4007090a848712225361ad7104534d8cf782b2469808a80e1456d100da6a06bdf27881ae5d5c449,0x10a042f14ed2c9d3b26d722a42610ae461918842a121c48894408a815a4308514d9325c6bcc970be43f10c844111c08a815a42e910497b4bd375d57084dd735e812904af4d3653d2903172a14615d46,0x121246b824ac15c4331f8104ec9d5c2294ec9b5c2410b84a831937a68f1504539228540394f500dd5c8b1500e33d4036d722242192b2462c2460ae44f114a4519197022a021268c974c41b5d2669274c4ac9c629,0x456d10c0483828201d2aabc930aaf4322abc6a8aaf1d2a4bc93092f43224bc6a892fd0504030984d424bd34d6d77023053c6ecf07241b164ac0e14b28c857110054532812fd04ca0a9c74a92f04e474aaaf,0x4202e515a42ed10096428919a2d5d310b574f3fc1d3ced074f36c1d3cc9074f2dc1c1b94c4f29c66bca74ec9b5d3b275723241d90b8454114e540394f500dd5c24909842b906c48b9500db5c4f1500e33c529146467c080b94385,0x475db27250ec9d0dbb271aeec9c4b10fa43c90d441d94f1bd3c1b923647f5182f90dc43d111841b122e5d0202e515a431268c974c41b5d2669274c4ac9c6290a046210bc42a14ed2c9c8694ec9b5c2610ae46193c,0x109842499808044ec9d5c1c94ec9b5c1d90b853cb6872a0c61504539234540394f500dd5c8e1500e33d4036d70ae44f114a4519181b122e550202e50812644910f843890cc43291d7b25c944c97437325c6bcc97,0x123c420b156812e1c07476d74d35b5d3c14874f1721d3c4a874f0e21d3c26871d2a4bc8794effc7d3db34f1fe45a9c80bc53db2cf4eca55c8811fcc620cc64efb23d3b4aa74c4aa9c66aaa723a45891fa48b91f847a118519187e118559182b9,0x42e114e5403757500db5c5010764541500e53d4038cf14a42c12466202e50e1456d2c6c20bb45077923c420b58e81077123c420b58d81072123c420b2be8106b923c420b426810661,0x45b91835a050479102475ec974d9325c48910446171902e92bbce1104ea8181c2dabc2991c3749c4090ac53616d705448494ca04bd361ad74c93b5d426487508733c41104c542530723253b27574ec9b5c2c91f24531,0x521b18f9318d0b185731892107641d112a44511f2454114e4531500e53d403757500e33d4036d714a45010b242c12466e02e50e1456d2c6c210a84d3653c2b14d3633c70df2f781c3729c80118299240e142e9,0x41a9380b9456dac0bb4b28b87f5180b64571187f11830b1b1aa02074ab2f1d1db5f42e02891065310b574d9325d313ca7102427124c53cb7074f1b55d3c6ecf4f1b35c1b106a49291d71cbd36272f508753d425287528c6,0x1250457d188f1680e14b1b18b28c8afbb8ad9d85790a44b1558891244dd735c6a8aaf4de4c5c6a8b2f102beee0f7562be5a0f6c20cf4afaa85b91c4f1b55d3de70f4f1b35d3db2cf4f79a3c58920c4614054036d74f6c53d4037571764539,0x536272f232494123c49114c0e1456d2c6c62ca322beee2bc162b6762c5a62d6c62bbca284de4a5d3c6ecf4dd755d3c6f4f2545375ed74cf629c1e1104cf5c5c6494ce7abc2991855115241e90b643111ae9abc6bdf270da4c01b1,0x59074868af9683b928ac128b1598b33c889116e4f04e113244a1279fa5d17fe971d7fa5c4d91304471240bc4441389e1385a9398050299182d91925816134d6d74d35d5e609594ea529d421ad7201465086d5d361757,0x4b33c88914c1d1db5d3b18874ec1a1d3af4874eb8a1ee06714eaf47c21107846894dd7b5c27916653793174c4fc9d3de7274ea1b3d375cd74c4235d3db0d719aa2bccd42a719afc9ccd432f1d2acbc581d00404259780b94385ac2114afbb833d,0x11af849d375d571af3a5d3792970c0421119248194ea0b5d3e888f14ac64f232bd3c6ecf4f1b55d3c6f4f25c436906a41b107441d923c5602e50e16b08452beee0a5433d2c59e2ce1a641d21a2be5a0ee4a2b04a0f98a2c56614,0x123241d908c44a913444e919e47b12104949074494124e49112467702e50e1456d0bb48452d6c60bc4708194fa223dc1324cd74d35b5d3283274d42cbc703850cf4b3868acc68ae558aced85b91c,0x14dd833c2194de9c3c8194c93d5d3e888f4ca0a9d3c6ecf4f1bd3c9810546609794f6bd5d3daed729e460a64619445790c2426909441e904a7c02d925a53e534f4ea549c9e472f45f1cbc75c72f1e45421d4f5086b5d42648715ec628ac606c4241,0x534d757589819249594ea529d421ad7201465086d5d338f574ce7cbd338ed70a64615242d90fe53616d7262496108c445115a53a855719e494907448c9076494124e48f12446102e50e1456d0bb48452d6c618,0x1500e53c577187f71875915072240999250493924248f1980b9438515b42ed1015e45014f6bb5d4036d74f6bd5d40375716445311ea499123241d92504939380b9438515b42ed21145134d6d7,0x534d6d71a95b5d8060d0b18f931921b194a318c03850ba45b960101d1db5d3da0874f63a1d3d7c874f5aa1ee074970584d35b5c74a92f4d424bd3d431f4f6bd5d3d0ccf4f6bb5d3fa4a720c4615e46a914a44f94fe555d4038cf16846e1,0x11a95b5c66bf271aa2cbc259300a8c6342c63e4c6486c6528c65094a1d421ad71e8c61aa48f12444919780b943850ba45b90ee4a2d0a614224481421d4f4ea549c7b119e440b5a18b16687f10c98304d42cbc6a8b2f,0x53283274d42cbc1519826e46a90a6461ac425104a42d926a49390a8c65094a1d421ad71e8c626848f124449198c0b9438515b45b9105086d5c7a14fe949c6f11b849b14ea0b5d3fcd0719253f92d74fe5b3c4066a8af,0x41b926841b12504939980b9438515b43011904251e5527335549d324d57478b2bccd2caf4c9b2bc805bd2b3ae2b31a2861a1d21a0a6461421b571e853fa5271bc46e126c53a82d74ff341c6494fe4b5d3f96cf584c9b2bd34d6d7,0x1200b945690bb580b5a085019105e4ebb4974a1d25d324cd73ae34bd284d2f4c9b4bd3f974f4fe5b3c9c91ac4189f805c411104e452914845191444509500e33d40394f1ba4541066418105041d94f1bd3c9c115cc6,0x4d05692c5a60cc4af968507f11821446ba6af4d85b5d3d0ccf4f5521d3d311f1da455f187c91ec542410727653d448f1c643f90c44909440b945690bb4331601421453616d71ae9abd426487508733c3110fe4919,0x5d02e515a42ed2114406bbb2f0d646bce9715c43014cecc9c6494ce7abd3a94a74eaa49c68123c4c056921143310f98a2b5e2140a44706494ea529c1e1508733d379297509041d375d571ec42311fd4629f4623c4919,0x127e490924048f1880b945690bb4b1b0aa0507a11bc5421b574fee47d421ad74fe533c9f127a53fcc870a6461ac45490c241e90b649e14f1b35c1a925053b26d74eaa49d3b4b274f23cbc6810bc41d1147462444901,0x42c10b24702e50bb4ac23841438b1b082911809c42994c41b5c70b6af4f5521d3f94cf4f4c47d3fb91f4f43b3d3f96cf4efaa9c7d114a461ea461ca46c11ba47514c4ac9c2811c32c9c2a94efb45d3bc8d71f642c90b047f115dc61fdc6,0x11020a461d246d14f5123d3fcc874f4c47d3fb91f4f4333d3f94cf28253db2cf1624a010b242c11ba47514c4ac9c2811c32c9c2a94f6cd3c5a927e47f518835189092405c02e515a42ed2c6c21009c42994c41b5c70b6af28ac6,0x46d11b253f96cf4fee47d3f94cf1ae9abc9e10c442d91ba5284f2f06046bbb270d44e9a92f1904a192504a1135d3cbc1614c9bcbc14127e4901840b945690bb5704015904e4d74caf4c9b2bc40acd987a39ab0299,0x475ee972513a5d0dce971af3a5d3db2cf1624831184690f643790c24a212504a114f6cd3c75db2f250ecbd0dbb2f1aeecbc5a912c43e90f2435127e4835187f51a102e515a42ed0c18e41793a73a5d2874974c9335c63105a4139,0x14fe5b3c529187a9186c117c45e912246011f047b94fee47c6f11e85421b575086b5c7a31851d187b1509041d4252874ff2a1ca290b042c923c49012464911a00b945692c6c2a81012644910f843890cc4329,0x14a1d25d324cd718c416904846a94fe4b5ca193a6a4bd284f2f35d3cbd326f2f1904181058414107453c8f2f4f1b35c1a923c5805690a543352d0deac141d7b25c75db2711e44b117846814e3525d3aa92f4e30c5d3aa6a74e302bc649,0x107642e11504539500e53d403757500e33d4036d714a45014ec9b5c2c12a0c62744a41640b94b1b0820a312504a394fe4d5c6d91f254241075094a1c573187a318a290a746147462464e02e515a42063905e4e9ce97,0x10725365f17076445115045394d98a9d3616d7500e53d40375710043f9500e33d4036d70b645291404a8318803193c6ecf06c49412924acb189d12905b02e55c080864ac918b09181b14f2da1d37a68f07242294ec9d5c241,0x145d745d1760a745c929c6991a446494ea529d421ccf508753d338f574ce7cbd3a85571ec46a119e4569072494907641d14f1bb3c1b12504a492b2c60a6464ce3b5c549294480318a83189d129048f12466302e5211421361757,0x14f79c3d4038cf16846e1176540394f15dc61fdc620447591ba45410664141e829653db2cf1aa45894f6bb5ca791829918831188011ac457904a7c0a512504a492b2c62a0c627448f124241090b9456d08,0x451b18a69080a4410a612904202e504e0064516be973aed25d324cd7d83ae34bd326d2f20247411ce47314fe5d3d18a48f4f5621d3f96cf4623c7d3d431f27251858cf4f4333c189044516a92f4fe929c52114645114f6bd5d3f9557,0x10c2d67e04509021c91929a430b5a08113d30872424a690c2cb420429ec629a420339041fcc629a420331040a6c629a420299042aec629a4202f10420cc629a4202e904,0x640ab94d35b5dc13d309f4fee27d375ed74ddfabcac9187291b0420107e42c10b253b4aa729a49092406203852c6c2a80c08e47614de4c5d3d45074eca55c2f1182c7122bea22beaa2cb4e211451421ad72444a71,0x14dd7b5c41908442c1116423916c53de70f4f1b55c1d14f1b35c1a94f6cb3c5892b042c929a4a792a45b03852c6c22117f0402710a65312aa71c32a9d3109571c2a55d402707500541d4003074ffc41d3fdf074d42cbc6e90aa4281,0x12c6c2084ceca5c56115648491880118ac94ce7cbd421d4f1ec456917653de70f4f1b55c1d10b053c6cd706a53db2cf1624ac10b24a692aa4a792a45903852c6c2211430579184090825363aa74ddfabd364f174de4c5d361ad7,0x534d6d70c4580a69240e145b9600c1d1db5d3da0874f63a1d3d7c874f5aa1ee074970584d35b5d3d431f1d2a4bd35092f4f6cd3d3de70f17647f71875916a72240ad14f6cb3c5892b042c92a84a9129e5d0385,0x10b441410d446091ba41d14f1b55cae94f1b35c1a92504ad92a04a9929a49012a45e056d0e1580308814c4aabc66aaaf09a42510b64ae12b64a69240e145b9080d86606bcf274d42cbc6bbaa7,0x4845a80c4fe5d3d326d2f4fee27d326eaf1ac41290b64af11ba414107453c6d572ba53c6cd706a49412b6490129a4a915015b4385084e3a43d324d574e2933d326eaf17e41391b253fb89f4fe5d3c6bb92f1aeea9ca8118311,0x17c0e04b1b08845b0105086d5c7a14fe949c6f11b849b14ea0b5d378eaf4fe4b5cab94ff341c6491aa53d309f4fee27d377eaf14a461ea461ca46c108041f94eca55c2f12ac4aa92a24a7123c490929a4901802c712,0x4a692aa4a9129e6a03812c6c22114302894c4fc9f41312aa71d2acbc2711d2fa5c5791ac02c1c020c4819208482920e53e9c874fa243c84117653de70f4f6cb3c5892c042c94eca55c2f14ed2a9ca6929e4a91,0x12d0ee181d7bc5c7602971d76a9c48111e45594ceca5c5612c2449920e483120a482120653e9c874ce7cbd3e890f508753c8411ec456912e45d917445c917045b916c53de70f4f6cb3c5892c053b29570bc42c10b253b4aa7,0x14fee27cb1917647f7187591ba45a90aa42812c442c90b04aa12a44a792404a696c0e04b1b08202710a65312aa71c32a9d3109571c2a55d402707500541d4003074ffc41d3fdf074ff341ca69345c642b0de1055e2d132,0x119a5326eaf4eaa27d3283274eaf47c1511a243610d243391af3c9d3ad0871aeea9c6590c442d94f1b55c1d14f1b35c1a92504b2129a48f92a45a0381211570313d431f4f5621d3db34f4f79c3c7494f6cb3c829185891b446c1,0x53f974f1af845c6bb92f1af8a9c6bbaa70c643112504b2105041490d446e92cc4af929a49015c15b580208814c4aabc66aaaf09a42512ca53c6d5707453c6cd706a49412c84a692a44e0381211420121,0x54241072aa4b410c2d6ca040a7462d042052104147462d0420519044fe5d3d326d2f4fee27d326eaf1ac41290b64b391ba41412cc4b212be490129a4f056d044c9355d3283274c9babc1391b253fb89f,0x4113f93572d24b512e0440b4368107692da4b790c2cb96041b64b71082d122041e84b61081ea4107c92d64207a5041ec4b59081fc411421b572ac4b490c2d6c604,0x11ca4ba92e8430013d309f29a49092e6440b2c1810a3929c4b412a44b9114ac044f4c47cb412a84b89102cb4e]

private theorem ok34 : run pk34 cert34 = true := by decide +kernel

end KardashevJoinedTail6

private theorem joinedBatch6 : Bounds.d9_batch_6.Statement := by
  intro k hk hb m
  have hk2 : k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 34 := by omega
  rcases hk2 with rfl | rfl | rfl | rfl | rfl
  · exact KardashevJoinedTail6.none_of_run KardashevJoinedTail6.hpk30 KardashevJoinedTail6.ok30 m
  · exact KardashevJoinedTail6.none_of_run KardashevJoinedTail6.hpk31 KardashevJoinedTail6.ok31 m
  · exact KardashevJoinedTail6.none_of_run KardashevJoinedTail6.hpk32 KardashevJoinedTail6.ok32 m
  · exact KardashevJoinedTail6.none_of_run KardashevJoinedTail6.hpk33 KardashevJoinedTail6.ok33 m
  · exact KardashevJoinedTail6.none_of_run KardashevJoinedTail6.hpk34 KardashevJoinedTail6.ok34 m


-- An independent proof: each start is refuted by a SAT certificate in our own encoding,
-- checked by the kernel with the checker below. The cut of depth_9 into starts and batches is kardashev's.

namespace KardashevJoinedTail7
open NinePrefix

/-! A clause checker run by the kernel, and why its success proves that no four layers complete a start.

Variables: `ev t i j = t*81 + i*9 + j` stands for `E m t i j`, and `wv r t i = 324 + (r*5 + t)*9 + i`
for `W m r t i`. The literal `2*v + 1` says variable `v` holds and `2*v` says it fails.
A certificate is a list of steps; each step names a clause and the clauses (hints) that refute its
negation by unit propagation. A hint `2*c + 1` is the clause with code `c` (decoded by `clause`; every
such clause holds for any four layers that complete the start); a hint `2*j` is the `j`-th clause proved
so far. A step with the empty clause ends the proof. -/

private def val (k : Nat) (m : Layers) (v : Nat) : Prop :=
  if v < 324 then E m (v / 81) (v % 81 / 9) (v % 9)
  else W m ((v - 324) / 45) ((v - 324) % 45 / 9) ((v - 324) % 9)

private def Lit (k : Nat) (m : Layers) (l : Nat) : Prop :=
  if l % 2 = 1 then val k m (l / 2) else ¬ val k m (l / 2)

private def Sat (k : Nat) (m : Layers) (c : List Nat) : Prop := ∃ l ∈ c, Lit k m l

private def neg (l : Nat) : Nat := l + 1 - 2 * (l % 2)

private theorem lit_neg (k : Nat) (m : Layers) (l : Nat) : Lit k m (neg l) ↔ ¬ Lit k m l := by
  unfold Lit neg
  have h1 : (l + 1 - 2 * (l % 2)) / 2 = l / 2 := by omega
  rw [h1]
  by_cases h : l % 2 = 1
  · have h2 : ¬ ((l + 1 - 2 * (l % 2)) % 2 = 1) := by omega
    rw [if_neg h2, if_pos h]
  · have h2 : (l + 1 - 2 * (l % 2)) % 2 = 1 := by omega
    rw [if_pos h2, if_neg h, not_not]

/-- `fb F l`: bit `l` of `F` is set (the literal `l` is known false). -/
private def fb (F l : Nat) : Bool := Nat.beq (F / 2 ^ l % 2) 1

private theorem fb_iff {F l : Nat} : fb F l = true ↔ F.testBit l = true := by
  simp [fb, Nat.testBit_eq_decide_div_mod_eq]

/-- The literals of `c` not known false. -/
private noncomputable def live (F : Nat) (c : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun l _ ih => cond (fb F l) ih (l :: ih)) c

private theorem live_cons (F : Nat) (l : Nat) (ls : List Nat) :
    live F (l :: ls) = cond (fb F l) (live F ls) (l :: live F ls) := rfl

private def Inv (k : Nat) (m : Layers) (F : Nat) : Prop := ∀ l, F.testBit l = true → ¬ Lit k m l

private theorem live_sat {k : Nat} {m : Layers} {F : Nat} (hF : Inv k m F) :
    ∀ (c : List Nat) (l : Nat), l ∈ c → Lit k m l → l ∈ live F c := by
  intro c
  induction c with
  | nil => intro l hl; simp at hl
  | cons x xs ih =>
    intro l hl hlit
    rw [live_cons]
    cases hx : fb F x
    · rw [Bool.cond_false]
      rcases List.mem_cons.mp hl with h | h
      · subst h; simp
      · exact List.mem_cons_of_mem _ (ih l h hlit)
    · rw [Bool.cond_true]
      rcases List.mem_cons.mp hl with h | h
      · subst h
        exact absurd hlit (hF _ (fb_iff.mp hx))
      · exact ih l h hlit

private noncomputable def rup (db : Nat → List Nat) (hs : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => false)
    (fun h _ ih F => List.casesOn (motive := fun _ => Bool) (live F (db h)) true
      (fun u rest => List.casesOn (motive := fun _ => Bool) rest (ih (F ||| 2 ^ neg u))
        (fun _ _ => ih F))) hs

private theorem rup_sound {k : Nat} {m : Layers} (db : Nat → List Nat) (hdb : ∀ h, Sat k m (db h)) :
    ∀ (hs : List Nat) (F : Nat), Inv k m F → rup db hs F = true → False := by
  intro hs
  induction hs with
  | nil => intro F _ h; change false = true at h; cases h
  | cons h hs ih =>
    intro F hF hr
    obtain ⟨l, hl, hlit⟩ := hdb h
    have hlive := live_sat hF (db h) l hl hlit
    change List.casesOn (motive := fun _ => Bool) (live F (db h)) true
      (fun u rest => List.casesOn (motive := fun _ => Bool) rest (rup db hs (F ||| 2 ^ neg u))
        (fun _ _ => rup db hs F)) = true at hr
    generalize live F (db h) = L at hr hlive
    cases L with
    | nil => simp at hlive
    | cons u rest =>
      cases rest with
      | nil =>
        have hu : l = u := by simpa using hlive
        subst hu
        refine ih (F ||| 2 ^ neg l) ?_ hr
        intro a ha
        rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at ha
        rcases ha with ha | ha
        · exact hF a ha
        · subst ha
          exact fun h' => (lit_neg k m l).mp h' hlit
      | cons v rest' => exact ih F hF hr

private noncomputable def mask (c : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun l _ ih => ih ||| 2 ^ l) c

private theorem mask_mem : ∀ {c : List Nat} {l : Nat}, (mask c).testBit l = true → l ∈ c
  | [], l, h => by change (0 : Nat).testBit l = true at h; simp at h
  | x :: xs, l, h => by
    change (mask xs ||| 2 ^ x).testBit l = true at h
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
    rcases h with h | h
    · exact List.mem_cons_of_mem _ (mask_mem h)
    · subst h; simp

private theorem sat_taut (k : Nat) (m : Layers) : Sat k m [0, 1] := by
  by_cases h : val k m 0
  · exact ⟨1, by simp, by simp [Lit, h]⟩
  · exact ⟨0, by simp, by simp [Lit, h]⟩

/-! Proved clauses are kept in a binary tree indexed by the order in which they were proved. -/

private inductive Tr where
  | lf : List Nat → Tr
  | nd : Tr → Tr → Tr

private def TSat (k : Nat) (m : Layers) : Tr → Prop
  | .lf c => Sat k m c
  | .nd l r => TSat k m l ∧ TSat k m r

private theorem tsat_nd {k : Nat} {m : Layers} {l r : Tr} : TSat k m (.nd l r) = (TSat k m l ∧ TSat k m r) := rfl
private theorem tsat_lf {k : Nat} {m : Layers} {c : List Nat} : TSat k m (.lf c) = Sat k m c := rfl

private noncomputable def tget (d : Nat) : Tr → Nat → List Nat :=
  Nat.rec (motive := fun _ => Tr → Nat → List Nat)
    (fun t _ => Tr.casesOn (motive := fun _ => List Nat) t (fun c => c) (fun _ _ => [0, 1]))
    (fun _ ih t j => Tr.casesOn (motive := fun _ => List Nat) t (fun _ => [0, 1])
      (fun l r => cond (Nat.beq (j % 2) 0) (ih l (j / 2)) (ih r (j / 2)))) d

private noncomputable def tins (d : Nat) : Tr → Nat → List Nat → Tr :=
  Nat.rec (motive := fun _ => Tr → Nat → List Nat → Tr)
    (fun _ _ c => Tr.lf c)
    (fun _ ih t j c => Tr.casesOn (motive := fun _ => Tr) t
      (fun _ => cond (Nat.beq (j % 2) 0) (Tr.nd (ih (Tr.lf [0, 1]) (j / 2) c) (Tr.lf [0, 1]))
        (Tr.nd (Tr.lf [0, 1]) (ih (Tr.lf [0, 1]) (j / 2) c)))
      (fun l r => cond (Nat.beq (j % 2) 0) (Tr.nd (ih l (j / 2) c) r) (Tr.nd l (ih r (j / 2) c)))) d

private theorem tget_sat {k : Nat} {m : Layers} :
    ∀ (d : Nat) (t : Tr) (j : Nat), TSat k m t → Sat k m (tget d t j) := by
  intro d
  induction d with
  | zero =>
    intro t j ht
    cases t with
    | lf c => rw [tsat_lf] at ht; exact ht
    | nd l r => exact sat_taut k m
  | succ d ih =>
    intro t j ht
    cases t with
    | lf c => exact sat_taut k m
    | nd l r =>
      rw [tsat_nd] at ht
      change Sat k m (cond (Nat.beq (j % 2) 0) (tget d l (j / 2)) (tget d r (j / 2)))
      cases Nat.beq (j % 2) 0
      · exact ih r _ ht.2
      · exact ih l _ ht.1

private theorem tins_sat {k : Nat} {m : Layers} :
    ∀ (d : Nat) (t : Tr) (j : Nat) (c : List Nat), TSat k m t → Sat k m c → TSat k m (tins d t j c) := by
  intro d
  induction d with
  | zero => intro t j c _ hc; exact hc
  | succ d ih =>
    intro t j c ht hc
    have h01 : TSat k m (Tr.lf [0, 1]) := sat_taut k m
    cases t with
    | lf c0 =>
      change TSat k m (cond (Nat.beq (j % 2) 0) (Tr.nd (tins d (Tr.lf [0, 1]) (j / 2) c) (Tr.lf [0, 1]))
        (Tr.nd (Tr.lf [0, 1]) (tins d (Tr.lf [0, 1]) (j / 2) c)))
      cases Nat.beq (j % 2) 0
      · rw [Bool.cond_false, tsat_nd]; exact ⟨h01, ih _ _ _ h01 hc⟩
      · rw [Bool.cond_true, tsat_nd]; exact ⟨ih _ _ _ h01 hc, h01⟩
    | nd l r =>
      rw [tsat_nd] at ht
      change TSat k m (cond (Nat.beq (j % 2) 0) (Tr.nd (tins d l (j / 2) c) r) (Tr.nd l (tins d r (j / 2) c)))
      cases Nat.beq (j % 2) 0
      · rw [Bool.cond_false, tsat_nd]; exact ⟨ht.1, ih _ _ _ ht.2 hc⟩
      · rw [Bool.cond_true, tsat_nd]; exact ⟨ih _ _ _ ht.1 hc, ht.2⟩

/-! Encoding helpers -/

private def ev (t i j : Nat) : Nat := t * 81 + i * 9 + j
private def wv (x t i : Nat) : Nat := 324 + (x * 5 + t) * 9 + i
private def P (v : Nat) : Nat := 2 * v + 1
private def N (v : Nat) : Nat := 2 * v

private theorem lit_P {k : Nat} {m : Layers} {v : Nat} : Lit k m (P v) ↔ val k m v := by
  unfold Lit P
  have h1 : (2 * v + 1) % 2 = 1 := by omega
  have h2 : (2 * v + 1) / 2 = v := by omega
  rw [if_pos h1, h2]

private theorem lit_N {k : Nat} {m : Layers} {v : Nat} : Lit k m (N v) ↔ ¬ val k m v := by
  unfold Lit N
  have h1 : ¬ ((2 * v) % 2 = 1) := by omega
  have h2 : (2 * v) / 2 = v := by omega
  rw [if_neg h1, h2]

private theorem val_ev {k : Nat} {m : Layers} {t i j : Nat} (ht : t < 4) (hi : i < 9) (hj : j < 9) :
    val k m (ev t i j) ↔ E m t i j := by
  unfold val ev
  have h0 : t * 81 + i * 9 + j < 324 := by omega
  have h1 : (t * 81 + i * 9 + j) / 81 = t := by omega
  have h2 : (t * 81 + i * 9 + j) % 81 / 9 = i := by omega
  have h3 : (t * 81 + i * 9 + j) % 9 = j := by omega
  rw [if_pos h0, h1, h2, h3]

private theorem val_wv {k : Nat} {m : Layers} {x t i : Nat} (ht : t < 5) (hi : i < 9) :
    val k m (wv x t i) ↔ W m x t i := by
  unfold val wv
  have h0 : ¬ (324 + (x * 5 + t) * 9 + i < 324) := by omega
  have h1 : (324 + (x * 5 + t) * 9 + i - 324) / 45 = x := by omega
  have h2 : (324 + (x * 5 + t) * 9 + i - 324) % 45 / 9 = t := by omega
  have h3 : (324 + (x * 5 + t) * 9 + i - 324) % 9 = i := by omega
  rw [if_neg h0, h1, h2, h3]

/-! Facts about layers -/

private theorem W_succ (m : Layers) (r t i : Nat) : W m r (t + 1) i =
    (if i < m.partner t i then W m r t i ∧ W m r t (m.partner t i)
     else W m r t i ∨ W m r t (m.partner t i)) := rfl

private theorem E_lt {m : Layers} {t i j : Nat} (hij : i < j) : E m t i j ↔ m.partner t i = j := by
  unfold E
  rw [Nat.min_eq_left (Nat.le_of_lt hij), Nat.max_eq_right (Nat.le_of_lt hij)]

private theorem E_pair {m : Layers} {t a b : Nat} (ha : a < 9) (hb : b < 9) (hab : a ≠ b) :
    E m t (min a b) (max a b) ↔ m.partner t a = b := by
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · rw [Nat.min_eq_left (Nat.le_of_lt h), Nat.max_eq_right (Nat.le_of_lt h)]
    exact E_lt h
  · rw [Nat.min_eq_right (Nat.le_of_lt h), Nat.max_eq_left (Nat.le_of_lt h), E_lt h]
    constructor
    · intro e; rw [← e]; exact m.inverse t b hb
    · intro e; rw [← e]; exact m.inverse t a ha

private theorem gate {m : Layers} {r t i j : Nat} (hij : i < j) (hj : j < 9) (e : E m t i j) :
    (W m r (t + 1) i ↔ W m r t i ∧ W m r t j) ∧ (W m r (t + 1) j ↔ W m r t i ∨ W m r t j) := by
  have pi : m.partner t i = j := (E_lt hij).mp e
  have pj : m.partner t j = i := by rw [← pi]; exact m.inverse t i (by omega)
  have n1 : ¬ j < i := by omega
  constructor
  · rw [W_succ, pi]; simp only [hij, ite_true]
  · rw [W_succ, pj]; simp only [n1, ite_false]; exact Or.comm

private def zb (r q : Nat) : Bool := Nat.beq (r % 2 ^ (q + 1)) 0
private def ob (r q : Nat) : Bool := Nat.beq (r / 2 ^ q) (2 ^ (9 - q) - 1)

private theorem lows {m : Layers} {r q : Nat} (h : zb r q = true) : ∀ t i, i ≤ q → ¬ W m r t i := by
  have hb : ∀ i, i ≤ q → r.testBit i = false := by
    intro i hi
    have h0 : r % 2 ^ (q + 1) = 0 := by simpa [zb] using h
    have := Nat.testBit_mod_two_pow r (q + 1) i
    rw [h0, Nat.zero_testBit] at this
    have hlt : decide (i < q + 1) = true := by simp; omega
    rw [hlt, Bool.true_and] at this
    exact this.symm
  intro t
  induction t with
  | zero => intro i hi; simp [W, hb i hi]
  | succ t ih =>
    intro i hi
    rw [W_succ]
    by_cases hp : i < m.partner t i
    · simp only [hp, ite_true]; exact fun hw => ih i hi hw.1
    · simp only [hp, ite_false]
      exact fun hw => hw.elim (ih i hi) (ih _ (by omega))

private theorem highs {m : Layers} {r q : Nat} (h : ob r q = true) : ∀ t i, q ≤ i → i < 9 → W m r t i := by
  have hb : ∀ i, q ≤ i → i < 9 → r.testBit i = true := by
    intro i h1 h2
    have h0 : r / 2 ^ q = 2 ^ (9 - q) - 1 := by simpa [ob] using h
    have := Nat.testBit_div_two_pow (n := q) r (i - q)
    rw [h0, Nat.testBit_two_pow_sub_one, Nat.sub_add_cancel h1] at this
    rw [← this]; simp; omega
  intro t
  induction t with
  | zero => intro i h1 h2; simp [W, hb i h1 h2]
  | succ t ih =>
    intro i h1 h2
    rw [W_succ]
    by_cases hp : i < m.partner t i
    · simp only [hp, ite_true]
      exact ⟨ih i h1 h2, ih _ (by omega) (m.bound t i h2)⟩
    · simp only [hp, ite_false]; exact Or.inl (ih i h1 h2)

/-! The clauses -/

private noncomputable def riseG (x t i c : Nat) : List Nat :=
  Nat.rec (motive := fun _ => List Nat) [] (fun q ih => cond (zb x q) ih (P (ev t q i) :: ih)) c

private noncomputable def dropG (x t i c : Nat) : List Nat :=
  Nat.rec (motive := fun _ => List Nat) [] (fun q ih => cond (Nat.blt i q && !ob x q) (P (ev t i q) :: ih) ih) c

private theorem riseG_mem {x t i q : Nat} (hz : zb x q = false) : ∀ c, q < c → P (ev t q i) ∈ riseG x t i c := by
  intro c
  induction c with
  | zero => intro h; omega
  | succ n ih =>
    intro hq
    change P (ev t q i) ∈ cond (zb x n) (riseG x t i n) (P (ev t n i) :: riseG x t i n)
    rcases (show q < n ∨ q = n by omega) with h | h
    · have := ih h
      cases zb x n <;> simp [this]
    · subst h; rw [hz]; simp

private theorem dropG_mem {x t i q : Nat} (hb : (Nat.blt i q && !ob x q) = true) :
    ∀ c, q < c → P (ev t i q) ∈ dropG x t i c := by
  intro c
  induction c with
  | zero => intro h; omega
  | succ n ih =>
    intro hq
    change P (ev t i q) ∈ cond (Nat.blt i n && !ob x n) (P (ev t i n) :: dropG x t i n) (dropG x t i n)
    rcases (show q < n ∨ q = n by omega) with h | h
    · have := ih h
      cases (Nat.blt i n && !ob x n) <;> simp [this]
    · subst h; rw [hb]; simp

private noncomputable def riseE (x t i : Nat) : List Nat := riseG x t i i
private noncomputable def dropE (x t i : Nat) : List Nat := dropG x t i 9

private noncomputable def rise (x t i : Nat) : List Nat := P (wv x t i) :: N (wv x (t + 1) i) :: riseE x t i
private noncomputable def drop (x t i : Nat) : List Nat := N (wv x t i) :: P (wv x (t + 1) i) :: dropE x t i

/-- The two layers of a start, applied to an input. -/
private noncomputable def pre (pk : List (Nat × Nat)) (x : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun x => x) (fun p _ ih x => ih (cmp x p.1 p.2)) pk x

private def outB (x i : Nat) : Bool := decide (outputOne x i)

private def compCl (t i j x ty : Nat) : List Nat :=
  [[N (ev t i j), N (wv x (t + 1) i), P (wv x t i)],
   [N (ev t i j), N (wv x (t + 1) i), P (wv x t j)],
   [N (ev t i j), P (wv x (t + 1) i), N (wv x t i), N (wv x t j)],
   [N (ev t i j), N (wv x (t + 1) j), P (wv x t i), P (wv x t j)],
   [N (ev t i j), P (wv x (t + 1) j), N (wv x t i)],
   [N (ev t i j), P (wv x (t + 1) j), N (wv x t j)]].getD ty [0, 1]

private noncomputable def clauseAt (pk : List (Nat × Nat)) (ty t i j x : Nat) : List Nat :=
  cond (Nat.blt ty 6) (cond (Nat.blt i j) (compCl t i j x ty) [0, 1]) <|
  cond (Nat.beq ty 6) [cond (x.testBit i) (P (wv x 0 i)) (N (wv x 0 i))] <|
  cond (Nat.beq ty 7) [cond (outB x i) (P (wv (pre pk x) 4 i)) (N (wv (pre pk x) 4 i))] <|
  cond (Nat.beq ty 8) (cond (Nat.blt x 9 && !Nat.beq i j && !Nat.beq i x && !Nat.beq j x)
      [N (ev t (min i j) (max i j)), N (ev t (min i x) (max i x))] [0, 1]) <|
  cond (Nat.beq ty 9) (rise x t i) <|
  cond (Nat.beq ty 10) (drop x t i) [0, 1]

private noncomputable def clause (pk : List (Nat × Nat)) (code : Nat) : List Nat :=
  clauseAt pk (code % 16) (code / 16 % 4) (code / 64 % 9) (code / 576 % 9) (code / 5184 % 512)

section
variable {k : Nat} {m : Layers} {pk : List (Nat × Nat)}

private theorem sat_of {c : List Nat} {l : Nat} (h : l ∈ c) (hl : Lit k m l) : Sat k m c := ⟨l, h, hl⟩

private theorem sat_cons {l : Nat} {c : List Nat} : Sat k m (l :: c) ↔ Lit k m l ∨ Sat k m c := by
  simp [Sat]

private theorem sat_nil : ¬ Sat k m [] := by simp [Sat]

private theorem sat_comp (t i j x ty : Nat) (ht : t < 4) (hij : i < j) (hj : j < 9) :
    Sat k m (compCl t i j x ty) := by
  have hi : i < 9 := by omega
  by_cases e : E m t i j
  · obtain ⟨g1, g2⟩ := gate (r := x) hij hj e
    have hE : ¬ ¬ val k m (ev t i j) := fun h => h ((val_ev ht hi hj).mpr e)
    rcases Nat.lt_or_ge ty 6 with h6 | h6
    · unfold compCl
      interval_cases ty <;>
        simp only [List.getD_cons_zero, List.getD_cons_succ, sat_cons, sat_nil, or_false, lit_N, lit_P,
          val_wv (by omega : t < 5) hi, val_wv (by omega : t < 5) hj,
          val_wv (by omega : t + 1 < 5) hi, val_wv (by omega : t + 1 < 5) hj] <;> tauto
    · unfold compCl
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
      exact sat_taut k m
  · have hl : Lit k m (N (ev t i j)) := lit_N.mpr (fun h => e ((val_ev ht hi hj).mp h))
    rcases Nat.lt_or_ge ty 6 with h6 | h6
    · unfold compCl
      interval_cases ty <;> exact sat_of (by simp) hl
    · unfold compCl
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
      exact sat_taut k m

private theorem sat_rise (x t i : Nat) (ht : t < 4) (hi : i < 9) : Sat k m (rise x t i) := by
  have a := @val_wv k m x t i (by omega) hi
  have a' := @val_wv k m x (t + 1) i (by omega) hi
  by_cases w : W m x t i
  · exact sat_of (l := P (wv x t i)) (by simp [rise]) (lit_P.mpr (a.mpr w))
  by_cases w' : W m x (t + 1) i
  · have hw := w'
    rw [W_succ] at hw
    by_cases hp : i < m.partner t i
    · simp only [hp, ite_true] at hw; exact absurd hw.1 w
    · simp only [hp, ite_false] at hw
      have hq : W m x t (m.partner t i) := hw.resolve_left w
      have pne : m.partner t i ≠ i := fun h => w (h ▸ hq)
      have plt : m.partner t i < i := by omega
      have pb : m.partner t i < 9 := m.bound t i hi
      have hz : zb x (m.partner t i) = false := by
        cases hzz : zb x (m.partner t i)
        · rfl
        · exact absurd hq (lows hzz t _ (Nat.le_refl _))
      have eE : E m t (m.partner t i) i := by
        rw [E_lt plt]; exact m.inverse t i hi
      refine sat_of (l := P (ev t (m.partner t i) i)) ?_ (lit_P.mpr ((val_ev ht pb hi).mpr eE))
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (riseG_mem hz i plt))
  · exact sat_of (l := N (wv x (t + 1) i)) (by simp [rise]) (lit_N.mpr (fun h => w' (a'.mp h)))

private theorem sat_drop (x t i : Nat) (ht : t < 4) (hi : i < 9) : Sat k m (drop x t i) := by
  have a := @val_wv k m x t i (by omega) hi
  have a' := @val_wv k m x (t + 1) i (by omega) hi
  by_cases w : W m x t i
  · by_cases w' : W m x (t + 1) i
    · exact sat_of (l := P (wv x (t + 1) i)) (by simp [drop]) (lit_P.mpr (a'.mpr w'))
    · have hw := w'
      rw [W_succ] at hw
      by_cases hp : i < m.partner t i
      · simp only [hp, ite_true] at hw
        have hq : ¬ W m x t (m.partner t i) := fun h => hw ⟨w, h⟩
        have pb : m.partner t i < 9 := m.bound t i hi
        have ho : (Nat.blt i (m.partner t i) && !ob x (m.partner t i)) = true := by
          cases hoo : ob x (m.partner t i)
          · simp [Nat.blt_eq.mpr hp]
          · exact absurd (highs hoo t _ (Nat.le_refl _) pb) hq
        have eE : E m t i (m.partner t i) := (E_lt hp).mpr rfl
        refine sat_of (l := P (ev t i (m.partner t i))) ?_ (lit_P.mpr ((val_ev ht hi pb).mpr eE))
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (dropG_mem ho 9 pb))
      · simp only [hp, ite_false] at hw; exact absurd (Or.inl w) hw
  · exact sat_of (l := N (wv x t i)) (by simp [drop]) (lit_N.mpr (fun h => w (a.mp h)))

private theorem sat_clauseAt (hm : CompletesAt k m) (hpk : ∀ x, pre pk x = startAt k x) (ty t i j x : Nat)
    (ht : t < 4) (hi : i < 9) (hj : j < 9) (hx : x < 512) : Sat k m (clauseAt pk ty t i j x) := by
  unfold clauseAt
  cases h6 : Nat.blt ty 6
  · simp only [Bool.cond_false]
    cases h7 : Nat.beq ty 6
    · simp only [Bool.cond_false]
      cases h8 : Nat.beq ty 7
      · simp only [Bool.cond_false]
        cases h9 : Nat.beq ty 8
        · simp only [Bool.cond_false]
          cases h10 : Nat.beq ty 9
          · simp only [Bool.cond_false]
            cases h11 : Nat.beq ty 10
            · simp only [Bool.cond_false]; exact sat_taut k m
            · simp only [Bool.cond_true]; exact sat_drop x t i ht hi
          · simp only [Bool.cond_true]; exact sat_rise x t i ht hi
        · -- at most one partner
          simp only [Bool.cond_true]
          cases hb : (Nat.blt x 9 && !Nat.beq i j && !Nat.beq i x && !Nat.beq j x)
          · simp only [Bool.cond_false]; exact sat_taut k m
          · simp only [Bool.cond_true]
            simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hb
            obtain ⟨⟨⟨hx9, hij⟩, hix⟩, hjx⟩ := hb
            have hij' : i ≠ j := fun h => by simp [h] at hij
            have hix' : i ≠ x := fun h => by simp [h] at hix
            have hjx' : j ≠ x := fun h => by simp [h] at hjx
            have e1 := val_ev (k := k) (m := m) ht (show min i j < 9 by omega) (show max i j < 9 by omega)
            have e2 := val_ev (k := k) (m := m) ht (show min i x < 9 by omega) (show max i x < 9 by omega)
            have p1 := E_pair (m := m) (t := t) hi hj hij'
            have p2 := E_pair (m := m) (t := t) hi hx9 hix'
            by_cases q : m.partner t i = j
            · refine sat_of (l := N (ev t (min i x) (max i x))) (by simp) (lit_N.mpr ?_)
              intro h; exact hjx' (q.symm.trans (p2.mp (e2.mp h)))
            · exact sat_of (l := N (ev t (min i j) (max i j))) (by simp)
                (lit_N.mpr (fun h => q (p1.mp (e1.mp h))))
      · -- final
        simp only [Bool.cond_true]
        rw [hpk x]
        have v := @val_wv k m (startAt k x) 4 i (by omega) hi
        have f := hm x hx i hi
        cases hb : outB x i
        · have : ¬ outputOne x i := by simpa [outB] using hb
          exact sat_of (l := N (wv (startAt k x) 4 i)) (by simp) (lit_N.mpr (fun h => this (f.mp (v.mp h))))
        · have : outputOne x i := by simpa [outB] using hb
          exact sat_of (l := P (wv (startAt k x) 4 i)) (by simp) (lit_P.mpr (v.mpr (f.mpr this)))
    · -- init
      simp only [Bool.cond_true]
      have v := @val_wv k m x 0 i (by omega) hi
      cases hb : x.testBit i
      · exact sat_of (l := N (wv x 0 i)) (by simp) (lit_N.mpr (fun h => by have := v.mp h; simp [W, hb] at this))
      · exact sat_of (l := P (wv x 0 i)) (by simp) (lit_P.mpr (v.mpr (by simp [W, hb])))
  · simp only [Bool.cond_true]
    cases hb : Nat.blt i j
    · simp only [Bool.cond_false]; exact sat_taut k m
    · simp only [Bool.cond_true]; exact sat_comp t i j x ty ht (Nat.blt_eq.mp hb) hj

private theorem sat_clause (hm : CompletesAt k m) (hpk : ∀ x, pre pk x = startAt k x) (code : Nat) :
    Sat k m (clause pk code) :=
  sat_clauseAt hm hpk _ _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

/-! The checker reads a flat list of numbers: per step, the count of literals, the literals,
the count of hints, the hints. A hint `2*c + 1` is the clause with code `c`, a hint `2*j` the `j`-th
clause proved so far. -/

private noncomputable def split (n : Nat) : List Nat → List Nat × List Nat :=
  Nat.rec (motive := fun _ => List Nat → List Nat × List Nat) (fun s => ([], s))
    (fun _ ih s => List.casesOn (motive := fun _ => List Nat × List Nat) s ([], [])
      (fun a s' => (a :: (ih s').1, (ih s').2))) n

private noncomputable def dbOf (pk : List (Nat × Nat)) (t : Tr) (h : Nat) : List Nat :=
  cond (Nat.beq (h % 2) 1) (clause pk (h / 2)) (tget 11 t (h / 2))

private noncomputable def chk (pk : List (Nat × Nat)) (fuel : Nat) : List Nat → Tr → Nat → Bool :=
  Nat.rec (motive := fun _ => List Nat → Tr → Nat → Bool) (fun _ _ _ => false)
    (fun _ ih s t cnt => List.casesOn (motive := fun _ => Bool) s false
      (fun n s1 => List.casesOn (motive := fun _ => Bool) (split n s1).2 false
        (fun h s2 => rup (dbOf pk t) (split h s2).1 (mask (split n s1).1) &&
          ((split n s1).1.isEmpty || ih (split h s2).2 (tins 11 t cnt (split n s1).1) (cnt + 1))))) fuel

private theorem chk_sound (hm : CompletesAt k m) (hpk : ∀ x, pre pk x = startAt k x) :
    ∀ fuel s t cnt, TSat k m t → chk pk fuel s t cnt = true → False := by
  intro fuel
  induction fuel with
  | zero => intro s t cnt _ h; change false = true at h; cases h
  | succ fuel ih =>
    intro s t cnt ht h
    change List.casesOn (motive := fun _ => Bool) s false
      (fun n s1 => List.casesOn (motive := fun _ => Bool) (split n s1).2 false
        (fun h s2 => rup (dbOf pk t) (split h s2).1 (mask (split n s1).1) &&
          ((split n s1).1.isEmpty || chk pk fuel (split h s2).2 (tins 11 t cnt (split n s1).1) (cnt + 1)))) = true at h
    cases s with
    | nil => change false = true at h; cases h
    | cons n s1 =>
      change List.casesOn (motive := fun _ => Bool) (split n s1).2 false
        (fun h s2 => rup (dbOf pk t) (split h s2).1 (mask (split n s1).1) &&
          ((split n s1).1.isEmpty || chk pk fuel (split h s2).2 (tins 11 t cnt (split n s1).1) (cnt + 1))) = true at h
      generalize split n s1 = p at h
      obtain ⟨c, rest⟩ := p
      cases rest with
      | nil => change false = true at h; cases h
      | cons hh s2 =>
        change (rup (dbOf pk t) (split hh s2).1 (mask c) &&
          (c.isEmpty || chk pk fuel (split hh s2).2 (tins 11 t cnt c) (cnt + 1))) = true at h
        generalize split hh s2 = q at h
        obtain ⟨hs, rest2⟩ := q
        simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        obtain ⟨hr, hrest⟩ := h
        have hdb : ∀ x, Sat k m (dbOf pk t x) := by
          intro x
          unfold dbOf
          cases Nat.beq (x % 2) 1
          · exact tget_sat 11 t _ ht
          · exact sat_clause hm hpk _
        have hc : Sat k m c := by
          by_contra hc
          refine rup_sound (dbOf pk t) hdb hs (mask c) ?_ hr
          intro l hl hl'
          exact hc ⟨l, mask_mem hl, hl'⟩
        rcases hrest with he | hrest
        · obtain ⟨l, hl, _⟩ := hc
          rw [List.isEmpty_iff.mp he] at hl
          simp at hl
        · exact ih _ _ _ (tins_sat 11 t cnt c ht hc) hrest

end

/-! The certificate is stored as a few numbers: each packs a run of the flat list, number by number,
as a 2-bit width class `c` and then `6*(c+1)` bits of value, lowest bits first, ending at the value 1. -/

private noncomputable def unpackR (fuel : Nat) : Nat → List Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat → List Nat) (fun _ tl => tl)
    (fun _ ih n tl => cond (Nat.ble n 1) tl
      ((n / 4 % 2 ^ (6 * (n % 4 + 1))) :: ih (n / 4 / 2 ^ (6 * (n % 4 + 1))) tl)) fuel

private noncomputable def stream (chunks : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun c _ ih => unpackR 100000 c ih) chunks

private noncomputable def run (pk : List (Nat × Nat)) (chunks : List Nat) : Bool :=
  chk pk 100000 (stream chunks) (Tr.lf [0, 1]) 0

private theorem none_of_run {k : Nat} {pk : List (Nat × Nat)} {chunks : List Nat}
    (hpk : ∀ x, pre pk x = startAt k x) (h : run pk chunks = true) (m : Layers) : ¬ CompletesAt k m :=
  fun hm => chk_sound hm hpk 100000 (stream chunks) (Tr.lf [0, 1]) 0 (sat_taut k m) h

end KardashevJoinedTail7

namespace KardashevJoinedTail7
open NinePrefix

private def pk35 : List (Nat × Nat) := [(0,8),(1,7),(2,6),(3,5),(0,5),(1,6),(2,7),(3,8)]

private theorem hpk35 : ∀ x, pre pk35 x = startAt 35 x := fun _ => rfl

private def cert35 : List Nat := [0x1b0084c93f5c32043f082254acec8213283af0c810fc20acec8841084ca0e9c32043f082b3aa210421324c574c930dc22d2b0acc7831326e2f4c930dc20acc796021326c2f4c930dc20acc7840209097a70c590fc2052ec889108242985c90523724130dc3052c7ae0211e11d70b3d8fc208e5286ba084795e9c2cf63f08286b22244211e0dd70b3c8fc208552134845286aa10478315d1e0c3708bcb4ac2861e1047a705d1e183747830dc30a187b40211e2c2f47830dc20a187840207c6ba70b158fc2047ae88e1081f15e9c2c543f0811eb22244207c67a70b158fc2047aa8851081f156bc2c543f0811eba2124207c55a70b150fc2047aa8849081f10e9c2c523f0811eaa2104207c0c571f030dc23533312f2d2b047878707c8a171f058dc7c0c370c11e1ec8081f1e05c7c14371f030dc304787b00207c2e2f1f030dc204787960207c2c2f1f030dc20478784020c577d709060fc208ad229489d22547074850c5bfa709068fc207074889108316aebc24183f081c1d2210420c5d217315e8dcc578370c1c14e052420c57657315d8dc201150434105fc1c14614316f85cc57837315d8dc307051be020c5aa2f315d8dc207051aa020c5ba2f315e0dc2070539a020c5a82f315d8dc2070519802134d9cf07718fc208952b95e084d35f5c1dc43f082254ae54821351d9fb807718fc30ae578849084d42ebc1dc43f082b95221042134d54fa8082b94a044d46c7e6020ae458ae5685790c4d3533de020ae40811351c9f78082b8ce2b9120ce43134d2cf70082b8fa044d46a7dc020ae338ae4482f10c4d3613d34d83708fc2b8ca084d3595d34d63708fc2b8c6084d3513d34d437082b8ba044d3493d34d237082b8b2044d4687d34d8374d348dc30ae329a02135082f4d358dc20ae3198020e41fa707208fc208154889108391085ce3dc3738f58dc3081318109084327e9c1b3e3f0825f522244210cd41743178dd0c56370c25ec6044420bb9fa7067e8fc206ad48891082ee76bc19fa3f081ab5a212420bbb0172ed68dcbb56370c1aac6040420bb882f2ed58dc206ab19802125a9d7e963e082394a5e682125a857496a0dc2014d2970e082da8ebd6f0f820680888e1082d9295cb64a3708069419d19f960c,0x430a0d4aa0211d561747350dd1cc6370c283468808473f09d1cc63708283566008473a89d1cc637082834e580847358bd1cc637082834608081ec9e9c54d63f0811bea2384207b25af15358fc2046fc8899081ec969c54d63f0811be22264207b13a715350fc2046f88891081ec469c54d43f0811bda2124207affa715348fc2046f68841081ed105c7ad2371eb18dc3046d1a00207b32171eb40dc7ac6370c11b4678081ebf09c7ac6370811b5660081eba89c7ac6370811b4e58081eb58bc7ac6370811b4608084dd7f3c46443f082114afbd821375dd711908fc2084d2114afba83137ed970d2446423f0c2beea21a42137db970d0446423f0c2beea21842137c9970ce446423f0c2beea21642137b7970cc446423f0c2beea2144213769570c8420afc78113767570c6420afc58113765570c4420afc38113763570c2420afc181137911f0c0420afab8afbc85710c4dda35c2f9082bed6044dd9b5c2f1082bece044dd935c2e9082bec6044dd8b5c2e1082bebe044dd6b3c2c1082be9a044dda15d376837082be8e044dd995d376637082be86044dd915d376437082be7e044dd895d376237082be76044dd813d37603708fcb42be6a0c4de489d375c37082be66a8084de485d375e374dd70dc30af97aa021375a4f4dd68dc20af948113c6fcf0f090fc208452ca36084f2de1c3c243f082ca362244213c6dd70f088fc208452ca2a084f2d45c291082c9e22ca2e1704313ca11f0a2420b27b8b28c85710c4f1c35c271082c9f6044f1ab3c259082c9da044f2827c259082c9a62c9ea0ba4313c9e9f090420b2698b27a82a10c4f1c15d3c7037082c9ae044f1b93d3c6e3708ac2c9a2084f1b15d3c6c3708ac2c99e084f1a93d3c6a37082c992044f2807d3c6e374f1a8dc30b268980213c8e2f4f1b0dc20b267960213c684f4f1a0dc20b2628112831cf0dc58fc208952134a74f831288b8f0dc58fc20a75188e1084a18ebc37143f0829d3221042128324f4a0c8dc2014d0416f0a72c841282c574a0b0dc22f2d2b0a72784128722f4a0c0dc20a72b9a0208677a70d9d0fc204d4c8891082198e9c36723f081352a210420862c57218b0dc23533312f2d2b04d27870867417218c0dc862c370c1349e,0x421403657500d8dc2170b481821406c17500e8dd4036370c2d206600850118bd403637082d20608084d8675c6ec23f0821348452bc1a0c4d8ee9c6ec23f082bc121fc421361a574d868dc23f0aee5821364e2f4d868dc20aee5aa0213616574d858dc21b19170aee1841364c274d858dc20aee598021364c174d868dd3616370c2bb8660084d898bd361637082bb8608084eca75c64a23f082114b1d68213b4baf19288fc20b1d687f1084ed2e9c64a23f082c7521fc4213b49af19288fc20b1d687a9084ec995d3b263708645c2c6c60c4edb85d3b2c374ec98dc30b1b19a0213b5c0f4eca8dc20b1b0980213b4a0f4eca0dc20b1b0960213b362f4ec98dc20b1b182020995fa719008fc2057d6884108266185c992e37264b0dc3057b781490826608bc992e370815ee6b808265b85c992c3726498dc3057b19a02099362f26498dc2057b182021271faf17e50fc20a69888410849c7e9c5f943f0829a5a21042126ec5749bb0dc2014d299de0849cb85d26ec3749b98dc30a6719a021271c2749b98dc20a6759802126f62f49b98dc20a671820208533a717bd0fc204c988891082147e9c5ef23f081325a210420852e17213b0dc84e6370c131c668084c42f5c5a843f082254ac388213109d716a08fc2084d2114ac36831313fa716a10fc20ac368841084c5825c4b1082b0422b08e0be431310e574c438dc20ac198113106574c418dc21b19170ac11841312a274c418dc20ac139602131162f4c418dc20ac11820208f09d716780fc2086d219485d215484d211452368708f3fa716788fc20523688410823d98bc8f0e3708148660524208f065723c18dc223211f1d1b1917052118808f601723c38dc8f06370c14846700823c58bc8f063708148460808473375c55763f082394a0fa8211ccbd7155d0fc2089d2254a0f88311d11a7155d8fc20a0f6884908473fe9c55743f08283da2104211d569710a420a0d08a0e383110c475125c42108283422838e0c24311d3297106420a0d08a0e383010c473515d1cd437082837e04473495d1cd237082837604473415d1cd037082836e04473313d1ccc3708fcb46c2835a10474981d1ccc37082835a0524211cca4f47328dc22b190a0d48311cfe1f47328dd1cc837,0x11647e0524209bd21726ec0dc9bae370c1646658084a64e9c88123f0829ff21fc4212974574a5d0dc2014d29f7e084a6485d2970374a5b8dc30a7d9960208771d721dc0fc2086d219485d215484d21144dfe87087a7af21dc8fc204e0088410821e9e9c87723f08137fa2104208793a721dc0fc204dfc87f10821ee8bc877437081377ef80821dc15c87703708d4ccc4bcb4ac1376e1c21ee09c877037081377eb00821ee05c87743721dc0dc304ddbac02087a62721dc0dc204dddaa02087b61721dd0dc876e370c13766680821e909c876e370813776600821e485c87703721db8dc304dd9960213391d720c08fc2084d2114ad9e83133b3af20c08fc20ad9e87f1084cece9c83023f082b6721fc4213390574ce40dc22d2b0ad7b831338e574ce38dc21b19170ad7984133c4274ce38dc20ad7d9802133b2274ce38dc20ad7b9602133b2174ce40dd338e370c2b5e658084ce78bd338e37082b5e608082471ebc82623f0814e8221042091c7a720988fc20539e884108248505c919a3724658dc30538181a108248085c91983724658dc305381819908247b8bc9196370814e0605242091ec2f24658dc205381810108247a85c91963724640dc30537bae02091c42724638dc20537d9802091b21724640dc918e370c14de6580847d4f5c7df43f082274895289820c47e1ebc7df43f08289822104211f87a71f7d0fc20a25e88410847d415d1f503708bcb4ac288ee1047f805d1f5c3747d40dc30a23bb40211f842747d38dc20a23d980211f721747d40dd1f4e370c288e658081f66ebc7d543f081218a2244207d9ba71f550fc2048608891081f6669c7d543f081217a2124207d87af1f548fc2048608841081f61e9c7d523f081217a2104207dce171f568dc7d50370c120eec8081f6f05c7d58371f540dc30483bb00207d86271f540dc20483daa0207d84271f538dc20483d980207d72271f538dc20483b960207d72171f540dc7d4e370c120e658081f578bc7d4e3708120e60808500e73c78e23f081fd4b4a7821406f871e388fc20b4a7884108500df5c78e03f081fd4b4a48214047af1e380fc20b4a487a108500e13d403837085c2d20a08502481d403837082d20ab808502001d403837082d20ab008501b81d403837082d20aa8,0x4de223f082cb962124213d458f37888fc20b2e78841084f5161cde223f082cb962104213d0dd737880fc207fd1fd4b2e28313d104f4f440dc22b19070b2c28413d58074f440dc20b2c2be0213d0e574f438dc22b0b2c18213d0c4f4f430dc2030b2be8213d421f4f440dd3d0c370c2cb0a60084f4295d3d0a37081c140c2caf6104cc469cd4023f082b50a1fc421330e174cbb8dd32ea370c2b47610084fe5f3cc9e23f081fd47ad2d1360c4ff7e1cc9e23f082d1362124213fcd8732788fc20b44d8841084fe969cc9e03f082d1221e84213f964f4fe58dc217050b4288314026074fe58dc20b428b40214014074fe58dc20b428b20214002074fe58dc20b428b00213ff0074fe58dc20b428ae0213fde074fe58dc20b428ac0213fcc074fe58dc20b428aa0213f944f4fe50dc2030b4268213fb81f4fe58dd3f94370c2d0a258084fe495d3f923708140c2d0960c4ff205d3f98374fe48dc30b4258602135c18f2ff10fc20aeb18891084d6669cbfc23f082baaa1fc42135be1f4d5e8dd3576370c2ba32b0084d6b0bd357837082ba2ea8084d5d13d357437080c2ba1a084d5c95d35723708241c140c2ba16142f0b69cbbf83f081acb2210420bc28172efe0dcbbf2370c1ac1618084ec1e1cb5a43f082c5fe22a4213af5872d690fc20b17f88a1084eb8e1cb5a43f082c5fe2264213ad1872d690fc20b17f8891084ea1f5cb5a23f082114b17c8213aa9a72d688fc20b17a87f1084eaf07d3a88374ea18dc30b15aaa0213abc074ea18dc20b158aa0213a844f4ea10dc2030b1568213a82574ea08dc20705030b1558413aca174ea28dd3a82370c2c55620084e35e3c97423f082c1c621042138d78725d08fc20b06f8841084e27f5c97403f0820147fd1fd4b06c84138a44f4e290dc23f2d1b0b04e84138fe074e290dc20b04e8149084e3589d38a037082c136a8084e3585d38a2374e280dc30b04baa021389e574e278dc21b19170b0498413db1cf23488fc207f52ccfe084f79e3c8d223f082cd062104213dafd723480fc207fd1fd4b33c8313db24f4f6c8dc22b190b31c8313dd2274f6b8dc20b31b960213dd2174f6c0dd3dae370c2cc66580826f4e9c8c803f08164f21fc4209c0e1726ed8dc9bb4370c,0x1500db5c5d10de4619500e53d4038cf2c24601146468408a815b42ed102be443910c4ae10f644992c243f91044b0918a2918ac918c022a014915a4404610f451d11271ec449d31095713045894eca55cb014ed2a9d312aa7473aa9c7aeaa70e043d9126454944080b84204590f043b9473fc9c7aff271411b922839216e4304910ec43a90da43610d6435123c255c7ac9574ddfcbc8f2aa71ebaa9d377eaf2bc549d1921518f8d18d0518a7d187f51838111a42c95c08a805243050c34569181f6125c9926d7265ba5c8f60971f5cc9c994b2723cac9c66115044892ba44412b843d911a449914846290fe46491044b0918a2918ac91848114e5a022a01490c1430d15a42e51c19c45c91f5cc9d363b271f6125d364c974ec9b5d3b4b271624549164462916c46493808a815a42e52114504c94c4ac9c45111253106d7473ac9d1d0e8f473f23c80ac108a0d58a0d785690b94a0e28613941cf4e500fc207a52c31e084e5963d39403f082c3261fc42139464f4e518dc23f2d1b090b0a885140fd8f46b80fc20b50187f108503f61d1ae03f082d3fe1fc42140d7d746b78fc207ad1e94b4fc83140da4f50368dc217050b4dc83141220750368dc20b4dcac021410e1750370dd40d8370c2d36e6008503f03d40da37082d36a5808504785d40de3750358dc30b4d9880213c018741a88fc20b2318841084ef275d06a03f081ff47f52c8ba0c4ef313d3bcc3708ac641c2c83a104ef293d3bca37085c142c8320c4ef215d3bc83708645c2c82e0c4ef195d3bc637081c140c2c826104c736bcfc823f082b2421fc42131b8274c698dc20ac6b8202131b8174c6a0dd31a6370c2b1a60808508773cf2603f081e94b5b38214265873c980fc20b5b38801085094e1cf2603f082d6ce1fe4214241873c980fc20b5b387f1085086f5cf25e3f081e94b5b0821426297280420b58c8b59f82a90c508fa5c9f9082d6322d67e0a643142225750888dc20b595811421e5750878dc20b591811421c4f50870dc2030b58e821421a5750868dc2030b58d8213d0fcf37888fc207f51eb4b2e58313d9f8737888fc20b2e58869084f6361cde223f082cb962184213d7b8737888fc20b2e58859084f5a61cde223f082cb962144213d5787,0x1104c42d5c4d11f15c9c84f181611d2533b3274ce3b5d313ea71f10a9c711128413115a4b994f1b35d3c8f2f0aa42612e453b26d74ed2c9c5895c15a42e50bb48450bd45134d94f2ee7c9f20c05c94d3633d363b27884d85b5cbb8aaf2a0461664813c6cd74f23cbc2a909853cb6874f1bd3c2b91fd4609a4b915c15a42e50bb48450bd5806050112a526e6d74c41b5d3fee874ff721d3fb91f4fe5b3d3beaa74efb45ca7949c2c9d312b2715dc614444c1256458916045714ed2c9d3bc8d74ec9b5ca6115a4a5915c4614a461fc461ea462424b712d66105690b942eda81027c4b59082d63a0427a4b59082d636042604b59082cafa042404b59082d09a042304b59082ba1a042184b59082c55a0411643c10ee51ccb571eb2d5d3cff074f3b41d3cdb074f3241d3cb707473f29c7afca70a04b510ae4619500e53cb4909a4b29500e33cb091804519183d90e05a020108491873116e533c6a74d93abd33c5174d9345d338ed74d85b5c2ab1931a6d74c6e25d31cb275036d3c7ab194110874f1bb3c2790a653b27574ec9b5c54916447092904a492aa4559182692ca457917047392944ac11845403757500db5c5d10ae4619500e53cb49500e33cb0918045191af0202ed0811843d14744c9c7b13274c42d5c4d10ac53c6f4f4c4f29d1cfca71ebf29c2812d047f5183810f6449909a4b294c0815a421272e974c41b5d270b274c4ac9c51113045894ed2c9d3b26d712644f11524b091424b393c0815a42ed0c4f04a1d324cd74efb47d326f2f2a041d90ae53c6f4f15cc64effa3c2812cc41d13564629a4559185191826929c4b291e8461f8461fd465c0815a41490c265ba5c8f06d723d825c994b2723cac9c54112245894ed2c9d3b26d711a4521152448114e443110e44412b844092c244012ca47a1184990f65a02056905242ed101f53b5c7d849749cba5c4b91f5cc9d270b274c4ac9c5091984511130444110e44312c44ae92b84b211044ac918b09186490fe43d912644f118a4a2918b097408a8081a07607d9727b04d85d5d34d8cf4d9345ca83187d84974d9329d364c972c645c118454037571644629500db5cb0917445b1192620ac9198022a056d0c4d9345d3616d74d86b5d39888f4de9a3d3977070ca53b27574ec9b5c54916445b10b64ac92c24628a4629a462b2462b6460915e45c11845403757,0x1302549d1921518f8d18d0518a7d187f51829d1851d18b592e26405690426649794f50a7d3d114f3004bf92f064bc9b122c4111c00aa53c6d574f1b35c2612fc53f93572504a39508753c573187a3194252872fa451d188351829d187f518b792e25e05690b9423e200c5a8af4d422bcc5a72f4d41cbc602e92b9561c1d614a4413f92d72f05a9c8e922a4402952d0de1ac6e181021e925c8793271d8479920448814e3525d3aa92f4e30c5d3aa6a74e302bc8594fe5b3c57118529187f1187a91890920848191da483928c4a294fee47c959157c628e4a21508753d425287147464ff2a1cbe92d64b712e26505690b96a0308291899924e53d448f4ff321d3d311f4fee47d3d54874ff721cbe14f6cb3c7f115645512f67613db34f2652c9d270b274c4ac9cacf189a92524801150451113042292ea4b9120d461fd462de4b718815a42e50bb430bb14c41b5c202e50bb6b0a74d8ac238a683857c38b32e8ae568b1b082f52c4fee47d3f94cf4fe5b3c7d5eaf1eac623e46314f6cb3c5691fc4bd11584b9125247d732719853db34f2004ba920d461fd462dc5605690b942ed2c6c6104fe533d3d1ca74fee47c9714fe5b3c864caf28c4624441f12f253d31174f43b5cbc11424bb92a0460a84625e44f92624b91c0044451925249b14c9bcbc1d92193cbc2011f5ccbc66147dccbc6a9246ccbc6f921e4cbc7994e28d3c84920d461fd462684577187f71b60acf18ba92dc4b59c815a42e50bb5b180513d6a8749bab5d3d590749ccc5d34d94f49cc2be8138ea8f4c9335c831074620c2b0a6998b2e68acd98b05e8ae569b0a6748b2c3bf0a6768335b4341e047711b44699196465121e9a5c91c69747e1a5c7d869719046911b2475938ac121362893614e36137b6600cc470c576d7316fc5d3d8e874f5f21d3d6a87316f2bd3d59074c9335d34d75747e1a5d34d6d71a841d14e3aa3cad918d59188290425838069125e562b0ae55870758b2e68acd98a24d8b05e980149244a18a9d28771708652830d714c4a93189980974d3653d26e6d74d3633c579185291404211684f6cb3d3dfa8712a47f11564551540b942edac29d3629a0e15f0e2ccba2b95a0bd4ac118b1b08b099925e53d448f23a53d311f4fe4b5c9e14fe4d5c55f1894128e4a21508753ca2b194264874f5521cba14f1b35d3c8caf4f23cbc2a9147460a7460984b912e24b796c15a42e50bb4845,0x10aac628ac6509921cc592b049691d04a391844609500dd5d4036d720c461c845d96031242690984c190de42b90aa4b693044b89cc0b942ed2114309612aa532ead7504421c52b187ab1861702950ab4ad2f8b4ee8331184e51b3d398a8f2b253662a72a24aa14e6243d365f17503a25d40dacf4d85d5d40d7574e5e41d4111070a653c8d2f4f1b55d3c6ecf4f1b35cc515086b5ca112825421b574d89cbd3616d70aa42b9098426930643791584c2916645a12a642a118a8118a192b645c121e4ac12b44ab10a7c61844609500dd5d4036d71764c493044b81dc0b942ed21142f51028c462b2485921453946cf4ea529d39890f4ea155d3617574d9345d364eaf2b2c62c2c62d64c113c6c2bb921cfc2c31a2bc162c5ee0bd4aef282ad0a44331304f79c3d3c6d574f6cb3d3c6cd74f79a3d3db14f2024c4130e47c91ec45691fc42a90984c190de4c293045302e50bb484564101f447b926fda5d29b69726efcbd297f2f508753ca211f647c1509921cb893029f62164620bc47f11013446814c4fc9c7d97274c4235c7d4ed74cf629d4168875055a1d414487504ca1d33d717503653d338f574ce7cbcab91ce48094f79c3c2994f1b55d3db2cf4f1bb3d3c6cd730c5338ed70aa42b909842691fc4c190de41c912846311c447192a4456930a4c11a80b942ed2115902f5141a041e91f65c9d324f571f53b5c805194168875055a1d414487504ca1d338f57503653d33c5174ce7cbcab91ce48094f6c53d33c6a74ca0a9d3de68f3045602e50bb4b31d8acc6848388ad7a8b4db82f52b62a0cc4a04e9d8214749d34d94f213dabd34d8cf1365a0c21508733d3c6ecf4f2da1ca85194253070a653b275715e4a391844609500dd5d4036d717853b26d715645510ae426930643792e24c11800b942ed2114b1b08408491873116e533c6a74d93abd33c5174d9345d338ed74d85b5c72916a45c11ce4611509921d42530728e4609500dd5d4036d71784b893045702e50bb6b171905710cc5b0802a9188b916a53584a74d89abd35ab174d9345d3578d74d86b5d37a68f508733c329508753d3b372f4ec9d5ca2123645c115e46214ec9b5d40394f0b64569500e33cac9185711852918b09187f1187a9188c917a45b12d64b893046502e50bb4afbcaa04019905a415905451e0d571f0355d1e2eaf1f0335c18104a48f14fe4b5d3f93572504a39508753d49b1921318f8b18d0318a7b187f31829b1851b19424087,0x610845225420b014f1b55d1ceaaf1ebaabd3c8eaf0f843890924cb1242ca2e58083364cc94eca55d3b4aa715a458932c470845645c0c07e41f106c418905041392193abc906eaf478babc7c2eaf2198c9c9083274790c9c7c432708241b906841713344cb1505c6416e6b040579184a90745312aa74c9babd313f274ca0c9c4d107a4cb128645c16e6b089514e812a4c5be974c4aa9cc5ab2f4c4fc9c12113448a1226489122253abd1f4ea233d375ed74de3abd3793170dc49514ff341d3fb89f4eaa27d377eaf242487121a42d10b27c13b29574ed2a9c5691624cb132e4cc12dc4b619821159172a0407f318cb1080cc41083318cb1080ba41138eb0f4e2933d34d7574e3a23d3508af20c6009914f50a7d3d114f1f614bd3ca30f1f6129c2813284ab91863109a460117c45e9500e33d38a14f500e53cc0126c484921046691864111c032a4a8318b0318c792de4c11980b94104590f043b9473fcbc7aff2f4f1bd3d1cfcaf1ebf2bc2810fa43910944c9932842b90aa4c79440b9484508473355c7b2727474429c7b10a74c9335c4614ca0c9cb27183c907a46b919e51f872f1f61cbd3c6d5747e129c7d84a74f1b35c68918c43e10e24249072457319902e92ca2e580c32453cb7074f1b55c2814f1b35c2690984c8121dfcbd36272f5086d5c7911704a191844609500dd5d4036d7178457319421ad71e8c631e42a90ae4c112e05b02e52115917040101f8504028316a2bce408af43222bcbb88af316acbce40b2f4322cbcbb8b2f04656120e0c8948645c0ba45b91834504a9684c4f29d34d8cf4c4fcbd34d94f134760a8318902e9645c16e460d22546076116a487a4974d9325c76916c4602e9645c2bbce137aea818881e264087b69747d3b5cc714d3653c87a527247149d1f8527343462a1464f6bd5d3daed71f847511b0468918045f9500e33c239d81fe540394f2b3c615dc62c3c61fdc61e847011ac461931a4c118c0b942ed084a0cd3cb69f2f08c4206125a9574a22c3cb69caf4a0cb3d25a8d7000884406f11ba46e11b64a931880b185831891e8975429d3abc14de21854538b82f9184d6f27d357b4f23448e11cc7413390d74d42cbd33c7174f2dc1c2a14f1b55d3c6ecf4f1b35cc615036d3ca6d1855d1932fd274d35b5d3392d7509941d421d4f200c615ec6,0x13644da9368430013283273424da10c16e411326eaf32c4d990c2b3660421934bd3f974f2193abd3fb89f07c493907441c13444d413044cb12dc4d793624f0acc78113fb89f35a53f974f4c9355d326d2f2dc4cb13504c113404a05bd2b3620815c46360422a010d7135e42190113daf571f6149d3dd2971f5ca5c7e91f8463918c4d593044d3932c4c16011324d573364d694c9babc1d124449094fee27d3f974f3584c113504b7132c4d013c645c0806a4179479549c7c5527478babc1911f0babc1492484909246491124a493132c4f0b42885c108136447911c43f10e843992142a9c8f2aa7473aa9c7aeaa721424bc8f292f473a4bc7ae92f32c4d3134a4d2134653191705210c1fe4d49354430b33c81057718cf9081fe4107f718cf9081fc41094933e420b44d81066933e42048608104e133e4204c9681048933e420523681044933e420a0f68103a933e42046f681020133e4204d4a8101e133e420acec8101d933e420acea8101f907c41b1062414104e4864eaf241babd1e2eaf1f0babc8663272420c9d1e43271f10c9c20906e41a105c4cf14f1bd3d3c6ecf15c460944ce133a42b90aa4cb13305d08450421e9c5c7a921eea5c8792af27649d127249c126e47791dc53d450f07453d58874c9babd34d6d74ca0c9d350b2f07a7418075925e4571193c6f4f4f1bb3c2513384ce90aa42b932c4cc1]

private theorem ok35 : run pk35 cert35 = true := by decide +kernel

private def pk36 : List (Nat × Nat) := [(0,8),(1,7),(2,6),(3,5),(0,5),(1,6),(2,8),(3,7)]

private theorem hpk36 : ∀ x, pre pk36 x = startAt 36 x := fun _ => rfl

private def cert36 : List Nat := [0x420437487f9081d29ebc24ba3f0810dd21ec4207478571d1e0dc201650574155053443538507476571d1d8dc2011d045410d0417f0435186074d0171d1e8dc7476370c10d4604042074be171d1e0dc7476370c10d46f8081d2f0bc7478370810d4eb0081d2a8bc7476370810d46a8081d2a0bc7476370810d4660081d2e0bc7478370810d4e20084d3673c1dc63f082254ae5782134d7d707710fc208952b952084d4727c179082b8ce2b9120ce43134d84f4d360dc23f0ae3282134d6574d358dc23f0ae3182134d44f4d350dc20ae2e811351c1f4d360dd34d4370c2b8cab0084d428bd34d637082b8c6a80824b675c1d243f0823f48f523b48e51515a1424c789c92d63708150cef808433a65c14106cf8fc3097d688f9084335e5c13906cf8fc3097d688f108431855c1310825f7e044317d5c1290825f7604431835c1210825f36044317b5c1190825f2e04431815d0c60370825eee04431795d0c5e370825ee604432789d0c56370825ecef8081aace9c1a9e3f080f75a2384206a9e271a958dc203db3be0206a8a2f1a958dc203db1aa020472faf04700fc202a2688910811d585c46ec3711ba8dc302a0581990811ba15c46e83708059415d055414d0a80e14445a75c111e3f0823b48e526a9a0c446bebc111e3f0826a9a224421116a57445a8dc2019d26a1608445a15d11683708055414d26a0e0c447085d116a37445a0dc309a8381490807b569fcf0f82013a688e90807b0e9fce8f82013a688e10807abebfce0f82013a6889108079a15c1e683708059415d055414d04e0e1407b085c1e6a37079a0dc301383814908496a75fa58f8208e52979a08497bebfa58f820a5e6889108496a15d25a837080534a5c382125ea2f496a0dc20a5c39a0203303a7cb23e0807b9a2384203314170cab0dc32a8370c07b0e054420fd2bd7c103e0824d48f68820fd83a7c103e0823d9a238420fd28573f4a0dc2015505348f43830fd6a2f3f4a0dc208f439a0205b83a7b6e3e080d59a2384205ba61716cb8dc5b28370c0d50e056420ac97a7ace3e08189a224c420ac83a7acc3e081899a238420acb8172b0c0dcac28370c1890e058420ac6a2f2b0a0dc2062439a022a569a8b0f82219923a4229b8ba8a0d82210df808,0x14dd78dd375c370c2be5ea8084dd693d375a37082be52044f1bf3c3c243f082114b28d8213cb7870f090fc20b28d8891084f1b75c3c223f082114b28a8213cb5170ea420b2788b28b85c10c4f1c35c399082c9f6044f2d25c399082c99a2c9e60ce4313c70574f1c0dc20b26b8113c6e4f4f1b8dc22b0b2688213cb6074f1b8dc20b268be0213c6c574f1b0dc22b0b2678213cb4174f1c0dd3c6c370c2c99eb0084f2807d3c6e374f1a8dc30b268980213c8e2f4f1b0dc20b267960213c9e1f4f1b8dd3c68370c2c9a218083adbf5c3ae03f0822b48a5227489521632143ae8e9c3ae03f082162a210420ebca173adc8dceb70370c215ae052420ebb62f3adc0dc20856bbe020ebc6173adc8dceb6c370c2159eb8083ae889ceb6c3708215a6a8084a0bf5c37143f08227489529d320c4a18e9c37143f0829d2a2104212830574a0c0dc2014d29cae084a1d8bd2830370829caef8084a0b15d282c3708bcb4ac29c9e104a1889d282c370829ca6a80835ddebc35d23f081e93a224420d777a70d748fc207a4c88910835dd6bc35d23f081e93a212420d773af0d748fc207a4e88010835cb15cd72c3708ccc4bcb4ac1e89e1835dd05cd7303735cb0dc307a27ac020d7702f35cc0dc207a2b880213251cf0c818fc208952134acef831324fd70c810fc208952b3b2084ca0e9c32043f082b3aa21042132504f4c940dc23f2d0acca831324e4f4c938dc22b0acc882132961f4c940dd324e370c2b32af8084c9315d324c3708b4ac2b31e0c478475c2cf63f082394a1ae8211e0c5747830dc22f2d2b0a1878411e542747830dc20a18bac0211e422747830dc20a189aa020cd6ba70aed0fc2074ae88e108334315ccd0c3708ccc4bcb4ac1d21e18335509ccd0c37081d22eb008274aebc27423f08167d22104209d6217273f0dc9cf6370c167460424209d3c2f273e0dc2059d3ac0211677d709570fc208a52274895275d21045aaebc255c3f08275d2210421167857459e0dc2015505349d5383116e40f459f0dc209d5281510845b485d167a37459e0dc309d53814908459d95d167637080434105fc275461045af0bd167837082754eb0081d2fe9c24bc3f0810dd222442074abaf092e8fc2043748841081d2a6bc24ba3f,0x42133ec074ce48dc20ad7c8101084cf687d3394374ce48dc30ad7ebe02133da074ce48dc20ad7cbe02133d80f4ce50dc20ad7aac02133c6274ce40dc20ad7daa02133c4274ce38dc20ad7d9802133c21f4ce48dd338c370c2b5f21808500e73c78e23f081fd4b4a78214037d71e380fc207f52d29208501b81d403837082d20aa808500d95d403637085c2d20608278e75c78403f0821b48652174855213484516a9a1c27a085c9e3c37278e8dc305a85be0209e5a27278d8dc205a8396021361bcf1bb10fc208451ff4af0983136638f1bb10fc20af0b8891084d8713d361c3708fcb46c2bb9a104d9d81d361c37082bb9a05242136184f4d860dc2170aee28213696074d860dc20aee2b20213684074d860dc20aee2b00213672074d860dc20aee2ae02136601f4d870dd3618370c2bb9ab0084d9801d361837082bb8ab0084d9381d361837082bb8aa8084d8e89d361637082bb8e58082513e9c6e223f081541a210420944c1725068dc9416370c1538660084ecaf3c64a43f0821147fd2c7660c4edce1c64a43f082c7662244213b29d719288fc208452c75a084eca93d3b2a3708ac642c6d20c4edc81d3b2a37082c6d2f8084eca13d3b2837085c2c6ca084edc01d3b2837082c6cab0084ec995d3b263708645c2c6c60c4c4373c5a863f08225484d2014ac3b841310bd716a10fc208952b0e2084c4313d310c3708fcb46c2b05a104c4293d310a3708ac642b0520c4c5407d310c374c420dc30ac16ac0213150074c420dc20ac12ac021313e1f4c428dd3108370c2b052a8084c4195d310637086c645c2b046104c4a89d310637082b04e58084c458bd310637082b046080823d4ebc59e43f08148ea2244208f601723c38dc8f06370c1484670084744ebc55763f08283ea2244211cc65747318dc21d1b19170a0d18507b13af15350fc2046fa8891081eb58bc7ac6370811b4608084dd7f3c46443f082114afbd82137dd8711910fc20afbd88a9084df2e1c46443f082bef622842137b98711910fc20afbd8899084de9e3c46443f082befe22442137a78711910fc20afbd8891084dd775c46423f0821348452beea0c4de8a7c3d1082be6e2beb20bc43137604f4dd80dc23f2d0af9a831379217,0x42132f1cf35010fc208451ff47b52b51e104cce07d32f2374cbc0dc30ad24be0213338074cbc0dc20ad22be02132ec4f4cbb0dc2030ad1e8213f97cf32788fc207f51eb4b44d8313fde074fe58dc20b428ac0213fca074fe50dc20b426980213579cf2ff10fc208451ff47b52babe104d7063cbfc43f082bac622442135764f4d5d8dc217050ae8883135be1f4d5e8dd3576370c2ba32b0084d6b01d357637082ba22a8084d6f07d357a374d5d0dc30ae8c9a02135bc074d5d0dc20ae869a02135aa074d5d0dc20ae86980213ad1872d690fc20b17f8891084ea1f5cb5a23f082114b17c8213ad0074ea20dc20b15abe0213ace074ea18dc20b158ac0213aba1f4ea20dd3a84370c2c56a60084eaa07d3a86374ea10dc30b158960213a82574ea08dc20705030b1558413069d72ae10fc208952af7a084c1895d30623708241c140c2aed6144c2189d306237082aee610084e2973c97463f08225484d2014b07384138a3cf25d10fc208451ff4b07183138eb8f25d10fc20b0738891084e2873c97423f081fd4b06f82139318725d08fc20b06f8869084e47e1c97423f082c1be218421390d8725d08fc20b06f8859084e3ee1c97423f082c1be21442138e98725d08fc20b06f8849084e35e3c97423f082c1c621042138d78725d08fc20b06f8841084e30e7c97423f082c1be2c1b61fc43138c19f1a0497423f0c2c1be1ea421389d4f19e420b06a811389ccf188420b05881138a44f4e290dc23f2d1b0b04e8413934074e290dc20b04e8161084e4881d38a437082c13a0564213910074e290dc20b04e8151084e3f81d38a437082c13a05242138ea274e288dc20b04fbe02138ea0f4e290dc20b04cbe02138e8274e280dc20b04fac02138e80f4e290dc20b04aac02138e60f4e290dc20b0489a021389c4f4e270dc20b04681138e41f4e290dd389c370c2c13a20084a5c75c88123f08215484d2114a7fe84129b8174a5d0dd2970370c29f6eb0084a6909d296e370829f7660084ce4f3c83043f0821147fd2b6860c4cf6e3c83043f082b68e22442133944f4ce50dc23f2d1b0ad7e84133924f4ce48dc22b190ad7c8313422074ce48dc20ad7c8119084d0401d339237082b5f204442133fe074ce48dc20ad7c8109,0x49692564b0b0cb8b0b78209712544207ad2c326084e6349d34d7574e5135d34d6d74e6329c929060492106653946d72605394757302c336044e5173d39443f0821147fd1ed4b0cb841398d8f4e510fc20b0cd8891084e6361d39443f082c32e2244213943cf4e508fc207f51eb4b0c983139798f4e508fc20b0cb8841084e5073d39403f081e94b0c782139778f4e500fc20b0cb87f9084e5963d39403f082c3261fc42139759f4e510fc20b0cb8b0c587b10c4e5193d39463708fcb46c242c2a2144e6c81d394637082c2a205442139a0074e518dc20b0a88149084e5115d39443708fc2c29e084e6309d394437082c2a6f8084e6303d394637082c29af8084e6289d394237082c2a6b0084e6283d394637082c292b0084e5e09d394237082c29ea8084f9d63d2f203f082ce661fc4213e9c074f950dc20b376be02134698749408fc20adf98841084d0d93d34363708fcb46c242b762144d2801d343437082b75a042421348e074d0d0dc20add68101084d1f07d3436374d0d0dc30add8be02140d9cf46b80fc207a52d3fe085043e1d1ae03f082d3fe1fe42140fd8f46b80fc20b50187f108503f61d1ae03f082d3fe1fc42141220750368dc20b4dcac02141100750368dc20b4dcaa02136bbcf44308fc207f51eb4af6183136f18f44308fc20af638841084dbc61d10c23f082bd86210421372a074daf8dc20af408151084dc601d36be37082bd020524213704274daf0dc20af41be02137040f4daf8dc20af3ebe02136ba4f4dae8dc217050af3c8313738074dae8dc20af3cb20213726074dae8dc20af3cb00213714074dae8dc20af3cae02137021f4daf8dd36ba370c2bd02b0084dc081d36ba37082bcf2b0084dbc01d36ba37082bcf2a8084dc009d36b837082bd0668084db709d36b837082bcf658084dbf89d36b637082bd0620084db689d36b637082bcf610084f0063d06a23f082c8ce2104213c38074ef30dc20b20e8109084f0981d3bcc37082c83a0404213bca4f4ef28dc217050b20c8313c001f4ef30dd3bca370c2c83aa8084e0d63ce8423f082c05e21042138024f4e008dc23f2d1b090aff485137fc4f4dff0dc2030afee82138441f4e008dd37fc370c2bfd268084e0801d37fc37082bfba58,0x1152445111041994d35d5d34d6d74de9a3d375f4f4f1bd3c84d18b0d183b1284418117a45410f8538e68f19246390ee43c9108469918a5389ecf4e27d3c6911b4650b06f8b04f82044910e437123caa9d1ceaa74f1bb3d3618cf4d93a1c4f9246c2c9ea28396148962bb8e2bbd2184cf647d33c68f4ce533c5e14f1b35c3a120c460e045311404a02f52b5fe1704b27983852b68a2bb8a1c14c43694d9827c3a14e2933d3c6d574de9a3cacd1936630f4de9c1ca0927843b9108455120dc61a6538e68f0f8454118e46294e27b3d389f4f1a446d11925b0b06f8b04f85c50c503f23d3618cf4d93c7c8991405375f4f0a8536628f4de9a3d32969f4d35b5d32514f4d35d5c2c10664a01504841c9f91aa442122a455120dc61a642a90f8454118e46294e27b3d389f4f1a446d106046494e3fa1d3910874e48a1d393487278680b06f8b04f85c518344241e01e68d7496a35c1eab2f497acbe8200803d50f743e50fb45792244602c92504d774974e62a3cd763274e50d3d3c6d574f234bc3a10b6438114a452114645014d9827d38a4cf27c533954f4d8753c5f115242f108049e926646890ee46994e30c9d38e68f150463918a5389ecf4e27d3c6911b44649278680b06f8b04f85c5183457d1406a49411d2fa5d398c8f076539790f1d2acbc5d917445c91705375f4f4cf6a7d37a68f266468910846990f845e918e46294e27b3d389f4f1a446d11925b0b06f8b04f843758ad9083811411c42a14c54a7d32969f4d35b5d310d4f4c9453d34d75712842c106646a92afc60aa449118e46294e27b3d389f4f1a446d106046495c2c1be2c13e171460d15f4895184e2953d38e70f4e3ac3c6911b84837186d11a649d9242c1be1714b0618306e91b646a92afc61b4450b06f8b07382137a70f4dd833c3e14e51d3d398a8f2445398ca74e62c3d39890f4e61c3d3946d7270491927249a1266496120bc61f9c6252498910849692564991642c32e044f1b35c3814e5e23c9014f1b55d39792726843b925a490b0cb8b0a7821398c9726c49a926e440b0cb8b0ba8b0a68313945574e6345c20b0cb8b0ba8b0b8831398d174d35d5d3944d74d35b5c19925e4181246480b0cb8b0ba8b0a68385104e6345d34d7574e5135d34d6d74de9a3c3e124a4181248491106649794dd7d3d397927268442125a510b0cb8b0ba8b0a983139434f4e5943d39630f25249611f9c6266482f18989,0x537cc874deea1c3e90f84a814dd853cd7632717c44010bc60138d7072b3462965e05c516e7f0891104ce533d38ea8f4e3a23c5e919c538d7074e35c3ca592016e7f2d02f52b6426c184e2833cd74eaf18c42d1102c1721e8e6b00c4c4aa9c4694e2833c579186310a441b906c474be971d2acbca710784669198465919444614c9335d38ea8f4c4235c1914d35b5d313f274ca0c9d34d94f4d35d5c4990ae41a1066538d7074e35c3cacd181810624a599016e7f033522544135989f1d0535ad1f178535c08f4e2833cb091876118c467129a459129845f91de41f907c41e94e35c1d3508af4e3aa3d34d6d74d35d5c199060538d70f4c9335d3283270ae47691bc53066d74c2749c70111853108d74c4fc9c499064534d94f0684acd181892966c05b9fc0cd489510dd2144d5db3d35989f4c21a9d35ad1f1be535c08f28a461d44749186538ea8f4e35c3ca593416e4abcb8381142ba262baba1c68204c4aa9c4694ce433c579185a94cf1c7c2914ce4b3c5a11664a05b90cd4ac2582ed2b31e5c2b6822b5f6204d42cbc1994d35b5c2f14d98a3cd763274d93c7cd72cd74d8633d411087505621d414687504d21d4122874e30a3c8a118c451114242d119c418129454111072924a2918a5389ecf1545389f4f20dc622c46911b446998c2c1be044c9453c2c14c9433c2014cf623c74ab2f4cf1c7c7476d74ce4b3d3ee4874fb4a1d3ec0874faba1d3e9c874fa223d38d48f23c464116e45b10a641c91aa5389f4f1a445f920dc61a64a394fa241d3e890f23e46d12b346292630b06fbe0202010ae47477574c93d5d3bbb074eea41d3b97074ee141d3b73074ed7a7c4b915649e6e97278e55c74aaaf4ca0a9d3ee3074fb441d3ebf074fab41c2914f1bb3ca31212462b24615844c10e241c929053c6f4f0f245691ac46a91ae46c11b248f91384837186d11a64a39b02c1be16f4202f10664d72f574d35d5d3411074cffc1d33ed074cf6c1d33c69f17846014a69a5d2971574e6741cd762a74d42abd3942cf4f1b35d3c8caf2c246242460916a43790b4467106049991a246111ac46a917e48371862928a53c6d570ee46994e30a9d38a15728e5389ecf4e27d3c6911b46e0b06f85bdfc0c504421d3c6cd7228437919c4a314f1bd3d3e9b075048c1cb0d183b10ee43c91a648b123e46294e27b3d389f4f1a446d128a560b06f85c1084fa223d3c6ecf23c4389102ce1a2c9eaf80c4d9827d361ccf4d9847ca2128648f5127474449c5f1,0x11fdc64e1243c7d94e3ac3c6a12206303311826d08412bcf6144db747d36f087500dd5c859500db5c559185711f247b94e1127d37008f4e2933c6711f4486920848111fcc62c2c62b2c6500cc6d0af608b0608b0068b4a58af418709426af4fe533c943b271e044e913c44891545313e9f4d98c3d31531f4d8733d310ccf4dc023d36dd1f4fee47c8911e4455f188c122e48a9128540fd0f0ba42e14e2853cd77727504421d36f0874ff321d38d68735d8a9cb09188a120e48311e24631144448111e42d12c2c62b2c62966e08950cc4609b0100a242694795cbccd572f478435ccd10d74dcf21d372a874dc621d37050f2b84889094423107e43b94f1b55d3c6cd720e437909e425909042090704ad92aa4aa10665d05c522543350c092421107449d3e9745afa5c74be97273dd5d1677571d1dd5d374d074dcec1d3729074dc5c1d37048f4d35b5d34d757060510ae55bf0435289d52859d28af418437589d75859f58af62860d2c0d243193aeda5d2876973adbd5d282f574f12c1d3c39074f09c1d3c14871f843310c042914c9335d324d5720042b10d64329108441910444094dd7d3d37a68f4d35b5d34d7572b443e12a841990604ac10624aa90686505c52254335b41050883f5bcbd25ef2f3f4a35d25a8d7487824e49314e6323d02b18da318ac94e6341c9d14017143350cf6d0609140a241094795c9c6a9f274783b5c6a56d74f09a1d3c5c874f12a1d3c38871f84271f80a45324cd74f0541d324d5720042b1108537a70f4dd833caa10f84aa96417143350cf6d06090e1460ab94d3653c1910c2b95a2b8ce0ce43362c111af2f07abcbd11acaf07ab2bee241e125ecaf497bcbe20ab1340ce460908989060301807ab2bc32ecaf16db2bcac6caf07abcbc32ef2f16dbcbcac6f2fa8683820440ce46092384303390c24ebb4974a1d25ceb6d574a0b55d34b1074d27c1d348d074d1ea3d324cd74c9355c8e90d443210ac43c94f1bd3c2914f1bb3c84918ac9188c90e243410c44aa16c1714335f80c4cc8a7c7994cc947c4594ccda3d313ca74c9335d310b574ca0c9c4990ae47b108041f907c41e91d2acbc74a8af0a4538a2cf4e35a3c84918ac9187a91e846410724a992b3464e35c3d38d7072966005c516e421350aaf4d35d5ca790664a910604acd18705c516e7f030a160ac83273f60c9d25a957496a35cfd28d72b0a35dc10040a894ce553ca014dfc21d37de87,0x50c58d71a9635d34c6874d2d21d34a2874d2421d347b0f23a43c94f1bd3d3c6ecf23243890564111040400b812ce4b417c0cd41138a4cf19c47b0ea728a4610a47094ea9a9d40dacf5048a1d41230722c4589502041d4038cf4ed2a9c4a91fc461ea4622645790e443710d853a87574eca55d37a68f4f1bb3c73113447b112f4dd7d3d3c6f4f2b3c610c43f90f04b790f84b612d44b392d06a0335fc0868880cbb4bd25ed2f0cbbabd25eeaf607808a42192dc534d6d74d35d5c1990604b392d2512d3f08950c50883f5b4bd25ed2f3f5babd25eeaf487821c4b69088534d6d74d35d5c1990604b392d2512d3f08952754a10084516be9723648d1459dd5d347c9f4dca41d371707238537048f208481108e441110248894d1ec3c8e91085375f4f4de9a3d34d6d74d35d5c19906043e12d24b392d05d2d3f08952754a2bd06142b84889094423107e41990ee42f90ec4d775274f1b35ca812124620e437909042090704b492ce4b59540cd6c02138e9072964b390c2c176044e3a43ca592ce430b06181084d18b3908182410b0d18b390816e4103792b453c6cd72ca537a70f2ae4b314f1b55c3b92b3c60fe4b192a84d05c5044d5ed3d25e92f4d6fa7d25ecaf1d45e054114e536609f4d8753ca014dfc21d37de874df321d37ba874dd735c3e11d645010f643790e453c6cd74f1bb3caa92ca537614f8010045491dc53c6f4f0f053c6d570ee5375d570fc484f18acf18b192a86905c518342071913253abc9f4ed7a7d3a894f4ecad3cd75f2f35d84bcd762a72c2461c844b10b443e12c853760cf2b2c62c2c62a842f113647392c65705c52beb20cc4304b91c453b5e9f4eaf27d3b2b4f4ea253c74a92f1d29cbc74aaaf1ca44c10724aa108044d91ce4b19441714331f80c0a4417105a53282a74d3633d350aaf4c93d5d34d94f4d35d5cb112b2c62ba42b906841993c1714895084ed2c9d3b26d74e2853c4a94e35a3ca81186410f853760cf4de9c3c4d11084b012064b092bc47f318b0b1857318acb18a595422543311824302690a24cd57274795c9ccd42a74790a9c2610a04851212484120a4c03311826d0af3c8407c119c53802cf4e2933d16baaf45ae2bd16bf1745aaabc2111fe47f14f0027c8611fa536f09f20648092c2c62b2c608c53c15072005370507222422921e48712be4581,0x7a0c513164300320c490806741047429730e4bf13104402a0481111c29730c4be93104409a8481125a8d72f84c290c0f541380c193044c093084502a0381300c113024309a83811e0c09082970e0419a4c0108058410661300420159041964c0108054410651300420149044e2933cb512e64b912fe450b04f812e1e111aaaf497aabcbe92f84602f10411cb4bcb392f64302a1481111ad2f2ce4bd10c26a5204497b4bcb392f2430a5d4813c0bc1080a89a04d02f04209aa681200bc1082979a042de4bb12ee430895041904ba908f80418c4ba108b0044e35a3cb592e2430b04d81138d6872d64b890c2c12e042b2c62e2420381042c2c62e2420339040805841510524109a6d2e24c74bd0c9d2f1aa74be8a35892d8d7]

private theorem ok36 : run pk36 cert36 = true := by decide +kernel

end KardashevJoinedTail7

private theorem joinedBatch7 : Bounds.d9_batch_7.Statement := by
  intro k hk hb m
  have hk2 : k = 35 ∨ k = 36 := by omega
  rcases hk2 with rfl | rfl
  · exact KardashevJoinedTail7.none_of_run KardashevJoinedTail7.hpk35 KardashevJoinedTail7.ok35 m
  · exact KardashevJoinedTail7.none_of_run KardashevJoinedTail7.hpk36 KardashevJoinedTail7.ok36 m

theorem Bounds.d9_tail_67 : Bounds.d9_tail_67.Statement := ⟨joinedBatch6, joinedBatch7⟩
