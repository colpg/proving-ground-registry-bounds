import Bounds.Statements

-- An independent proof: each start is refuted by a SAT certificate in our own encoding,
-- checked by the kernel with the checker below. The cut of depth_9 into starts and batches is kardashev's.

namespace TheoNine
open NinePrefix

/-! A clause checker run by the kernel, and why its success proves that no four layers complete a start.

Variables: `ev t i j = t*81 + i*9 + j` stands for `E m t i j`, and `wv r t i = 324 + (r*5 + t)*9 + i`
for `W m r t i`. The literal `2*v + 1` says variable `v` holds and `2*v` says it fails.
A certificate is a list of steps; each step names a clause and the clauses (hints) that refute its
negation by unit propagation. A hint `2*c + 1` is the clause with code `c` (decoded by `clause`; every
such clause holds for any four layers that complete the start); a hint `2*j` is the `j`-th clause proved
so far. A step with the empty clause ends the proof. -/

def val (k : Nat) (m : Layers) (v : Nat) : Prop :=
  if v < 324 then E m (v / 81) (v % 81 / 9) (v % 9)
  else W m ((v - 324) / 45) ((v - 324) % 45 / 9) ((v - 324) % 9)

def Lit (k : Nat) (m : Layers) (l : Nat) : Prop :=
  if l % 2 = 1 then val k m (l / 2) else ¬ val k m (l / 2)

def Sat (k : Nat) (m : Layers) (c : List Nat) : Prop := ∃ l ∈ c, Lit k m l

def neg (l : Nat) : Nat := l + 1 - 2 * (l % 2)

theorem lit_neg (k : Nat) (m : Layers) (l : Nat) : Lit k m (neg l) ↔ ¬ Lit k m l := by
  unfold Lit neg
  have h1 : (l + 1 - 2 * (l % 2)) / 2 = l / 2 := by omega
  rw [h1]
  by_cases h : l % 2 = 1
  · have h2 : ¬ ((l + 1 - 2 * (l % 2)) % 2 = 1) := by omega
    rw [if_neg h2, if_pos h]
  · have h2 : (l + 1 - 2 * (l % 2)) % 2 = 1 := by omega
    rw [if_pos h2, if_neg h, not_not]

noncomputable def memB (a : Nat) (A : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun b _ ih => Nat.beq a b || ih) A

theorem memB_cons (a b : Nat) (bs : List Nat) : memB a (b :: bs) = (Nat.beq a b || memB a bs) := rfl

theorem memB_spec {a : Nat} : ∀ {A : List Nat}, memB a A = true → a ∈ A
  | [], h => by change false = true at h; cases h
  | b :: bs, h => by
    rw [memB_cons, Bool.or_eq_true, Nat.beq_eq] at h
    rcases h with h | h
    · simp [h]
    · exact List.mem_cons_of_mem _ (memB_spec h)

noncomputable def live (A : List Nat) (c : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun l _ ih => cond (memB (neg l) A) ih (l :: ih)) c

theorem live_cons (A : List Nat) (l : Nat) (ls : List Nat) :
    live A (l :: ls) = cond (memB (neg l) A) (live A ls) (l :: live A ls) := rfl

theorem live_sat {k : Nat} {m : Layers} {A : List Nat} (hA : ∀ a ∈ A, Lit k m a) :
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

noncomputable def rup (db : Nat → List Nat) (hs : List Nat) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => false)
    (fun h _ ih A => List.casesOn (motive := fun _ => Bool) (live A (db h)) true
      (fun u rest => List.casesOn (motive := fun _ => Bool) rest (ih (u :: A)) (fun _ _ => ih A))) hs

theorem rup_sound {k : Nat} {m : Layers} (db : Nat → List Nat) (hdb : ∀ h, Sat k m (db h)) :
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

theorem sat_taut (k : Nat) (m : Layers) : Sat k m [0, 1] := by
  by_cases h : val k m 0
  · exact ⟨1, by simp, by simp [Lit, h]⟩
  · exact ⟨0, by simp, by simp [Lit, h]⟩

/-! Proved clauses are kept in a binary tree indexed by the order in which they were proved. -/

inductive Tr where
  | lf : List Nat → Tr
  | nd : Tr → Tr → Tr

def TSat (k : Nat) (m : Layers) : Tr → Prop
  | .lf c => Sat k m c
  | .nd l r => TSat k m l ∧ TSat k m r

theorem tsat_nd {k : Nat} {m : Layers} {l r : Tr} : TSat k m (.nd l r) = (TSat k m l ∧ TSat k m r) := rfl
theorem tsat_lf {k : Nat} {m : Layers} {c : List Nat} : TSat k m (.lf c) = Sat k m c := rfl

noncomputable def tget (d : Nat) : Tr → Nat → List Nat :=
  Nat.rec (motive := fun _ => Tr → Nat → List Nat)
    (fun t _ => Tr.casesOn (motive := fun _ => List Nat) t (fun c => c) (fun _ _ => [0, 1]))
    (fun _ ih t j => Tr.casesOn (motive := fun _ => List Nat) t (fun _ => [0, 1])
      (fun l r => cond (Nat.beq (j % 2) 0) (ih l (j / 2)) (ih r (j / 2)))) d

noncomputable def tins (d : Nat) : Tr → Nat → List Nat → Tr :=
  Nat.rec (motive := fun _ => Tr → Nat → List Nat → Tr)
    (fun _ _ c => Tr.lf c)
    (fun _ ih t j c => Tr.casesOn (motive := fun _ => Tr) t
      (fun _ => cond (Nat.beq (j % 2) 0) (Tr.nd (ih (Tr.lf [0, 1]) (j / 2) c) (Tr.lf [0, 1]))
        (Tr.nd (Tr.lf [0, 1]) (ih (Tr.lf [0, 1]) (j / 2) c)))
      (fun l r => cond (Nat.beq (j % 2) 0) (Tr.nd (ih l (j / 2) c) r) (Tr.nd l (ih r (j / 2) c)))) d

theorem tget_sat {k : Nat} {m : Layers} :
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

theorem tins_sat {k : Nat} {m : Layers} :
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

def ev (t i j : Nat) : Nat := t * 81 + i * 9 + j
def wv (x t i : Nat) : Nat := 324 + (x * 5 + t) * 9 + i
def P (v : Nat) : Nat := 2 * v + 1
def N (v : Nat) : Nat := 2 * v

theorem lit_P {k : Nat} {m : Layers} {v : Nat} : Lit k m (P v) ↔ val k m v := by
  unfold Lit P
  have h1 : (2 * v + 1) % 2 = 1 := by omega
  have h2 : (2 * v + 1) / 2 = v := by omega
  rw [if_pos h1, h2]

theorem lit_N {k : Nat} {m : Layers} {v : Nat} : Lit k m (N v) ↔ ¬ val k m v := by
  unfold Lit N
  have h1 : ¬ ((2 * v) % 2 = 1) := by omega
  have h2 : (2 * v) / 2 = v := by omega
  rw [if_neg h1, h2]

theorem val_ev {k : Nat} {m : Layers} {t i j : Nat} (ht : t < 4) (hi : i < 9) (hj : j < 9) :
    val k m (ev t i j) ↔ E m t i j := by
  unfold val ev
  have h0 : t * 81 + i * 9 + j < 324 := by omega
  have h1 : (t * 81 + i * 9 + j) / 81 = t := by omega
  have h2 : (t * 81 + i * 9 + j) % 81 / 9 = i := by omega
  have h3 : (t * 81 + i * 9 + j) % 9 = j := by omega
  rw [if_pos h0, h1, h2, h3]

theorem val_wv {k : Nat} {m : Layers} {x t i : Nat} (ht : t < 5) (hi : i < 9) :
    val k m (wv x t i) ↔ W m x t i := by
  unfold val wv
  have h0 : ¬ (324 + (x * 5 + t) * 9 + i < 324) := by omega
  have h1 : (324 + (x * 5 + t) * 9 + i - 324) / 45 = x := by omega
  have h2 : (324 + (x * 5 + t) * 9 + i - 324) % 45 / 9 = t := by omega
  have h3 : (324 + (x * 5 + t) * 9 + i - 324) % 9 = i := by omega
  rw [if_neg h0, h1, h2, h3]

/-! Facts about layers -/

theorem W_succ (m : Layers) (r t i : Nat) : W m r (t + 1) i =
    (if i < m.partner t i then W m r t i ∧ W m r t (m.partner t i)
     else W m r t i ∨ W m r t (m.partner t i)) := rfl

theorem E_lt {m : Layers} {t i j : Nat} (hij : i < j) : E m t i j ↔ m.partner t i = j := by
  unfold E
  rw [Nat.min_eq_left (Nat.le_of_lt hij), Nat.max_eq_right (Nat.le_of_lt hij)]

theorem E_pair {m : Layers} {t a b : Nat} (ha : a < 9) (hb : b < 9) (hab : a ≠ b) :
    E m t (min a b) (max a b) ↔ m.partner t a = b := by
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · rw [Nat.min_eq_left (Nat.le_of_lt h), Nat.max_eq_right (Nat.le_of_lt h)]
    exact E_lt h
  · rw [Nat.min_eq_right (Nat.le_of_lt h), Nat.max_eq_left (Nat.le_of_lt h), E_lt h]
    constructor
    · intro e; rw [← e]; exact m.inverse t b hb
    · intro e; rw [← e]; exact m.inverse t a ha

theorem gate {m : Layers} {r t i j : Nat} (hij : i < j) (hj : j < 9) (e : E m t i j) :
    (W m r (t + 1) i ↔ W m r t i ∧ W m r t j) ∧ (W m r (t + 1) j ↔ W m r t i ∨ W m r t j) := by
  have pi : m.partner t i = j := (E_lt hij).mp e
  have pj : m.partner t j = i := by rw [← pi]; exact m.inverse t i (by omega)
  have n1 : ¬ j < i := by omega
  constructor
  · rw [W_succ, pi]; simp only [hij, ite_true]
  · rw [W_succ, pj]; simp only [n1, ite_false]; exact Or.comm

def zb (r q : Nat) : Bool := Nat.beq (r % 2 ^ (q + 1)) 0
def ob (r q : Nat) : Bool := Nat.beq (r / 2 ^ q) (2 ^ (9 - q) - 1)

theorem lows {m : Layers} {r q : Nat} (h : zb r q = true) : ∀ t i, i ≤ q → ¬ W m r t i := by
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

theorem highs {m : Layers} {r q : Nat} (h : ob r q = true) : ∀ t i, q ≤ i → i < 9 → W m r t i := by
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

noncomputable def riseG (x t i c : Nat) : List Nat :=
  Nat.rec (motive := fun _ => List Nat) [] (fun q ih => cond (zb x q) ih (P (ev t q i) :: ih)) c

noncomputable def dropG (x t i c : Nat) : List Nat :=
  Nat.rec (motive := fun _ => List Nat) [] (fun q ih => cond (Nat.blt i q && !ob x q) (P (ev t i q) :: ih) ih) c

theorem riseG_mem {x t i q : Nat} (hz : zb x q = false) : ∀ c, q < c → P (ev t q i) ∈ riseG x t i c := by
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

theorem dropG_mem {x t i q : Nat} (hb : (Nat.blt i q && !ob x q) = true) :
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

noncomputable def riseE (x t i : Nat) : List Nat := riseG x t i i
noncomputable def dropE (x t i : Nat) : List Nat := dropG x t i 9

noncomputable def rise (x t i : Nat) : List Nat := P (wv x t i) :: N (wv x (t + 1) i) :: riseE x t i
noncomputable def drop (x t i : Nat) : List Nat := N (wv x t i) :: P (wv x (t + 1) i) :: dropE x t i

/-- The two layers of a start, applied to an input. -/
noncomputable def pre (pk : List (Nat × Nat)) (x : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun x => x) (fun p _ ih x => ih (cmp x p.1 p.2)) pk x

def outB (x i : Nat) : Bool := decide (outputOne x i)

def compCl (t i j x ty : Nat) : List Nat :=
  [[N (ev t i j), N (wv x (t + 1) i), P (wv x t i)],
   [N (ev t i j), N (wv x (t + 1) i), P (wv x t j)],
   [N (ev t i j), P (wv x (t + 1) i), N (wv x t i), N (wv x t j)],
   [N (ev t i j), N (wv x (t + 1) j), P (wv x t i), P (wv x t j)],
   [N (ev t i j), P (wv x (t + 1) j), N (wv x t i)],
   [N (ev t i j), P (wv x (t + 1) j), N (wv x t j)]].getD ty [0, 1]

noncomputable def clauseAt (pk : List (Nat × Nat)) (ty t i j x : Nat) : List Nat :=
  cond (Nat.blt ty 6) (cond (Nat.blt i j) (compCl t i j x ty) [0, 1]) <|
  cond (Nat.beq ty 6) [cond (x.testBit i) (P (wv x 0 i)) (N (wv x 0 i))] <|
  cond (Nat.beq ty 7) [cond (outB x i) (P (wv (pre pk x) 4 i)) (N (wv (pre pk x) 4 i))] <|
  cond (Nat.beq ty 8) (cond (Nat.blt x 9 && !Nat.beq i j && !Nat.beq i x && !Nat.beq j x)
      [N (ev t (min i j) (max i j)), N (ev t (min i x) (max i x))] [0, 1]) <|
  cond (Nat.beq ty 9) (rise x t i) <|
  cond (Nat.beq ty 10) (drop x t i) [0, 1]

noncomputable def clause (pk : List (Nat × Nat)) (code : Nat) : List Nat :=
  clauseAt pk (code % 16) (code / 16 % 4) (code / 64 % 9) (code / 576 % 9) (code / 5184 % 512)

section
variable {k : Nat} {m : Layers} {pk : List (Nat × Nat)}

theorem sat_of {c : List Nat} {l : Nat} (h : l ∈ c) (hl : Lit k m l) : Sat k m c := ⟨l, h, hl⟩

theorem sat_cons {l : Nat} {c : List Nat} : Sat k m (l :: c) ↔ Lit k m l ∨ Sat k m c := by
  simp [Sat]

theorem sat_nil : ¬ Sat k m [] := by simp [Sat]

theorem sat_comp (t i j x ty : Nat) (ht : t < 4) (hij : i < j) (hj : j < 9) :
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

theorem sat_rise (x t i : Nat) (ht : t < 4) (hi : i < 9) : Sat k m (rise x t i) := by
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

theorem sat_drop (x t i : Nat) (ht : t < 4) (hi : i < 9) : Sat k m (drop x t i) := by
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

theorem sat_clauseAt (hm : CompletesAt k m) (hpk : ∀ x, pre pk x = startAt k x) (ty t i j x : Nat)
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

theorem sat_clause (hm : CompletesAt k m) (hpk : ∀ x, pre pk x = startAt k x) (code : Nat) :
    Sat k m (clause pk code) :=
  sat_clauseAt hm hpk _ _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

/-! The checker reads a flat list of numbers: per step, the count of literals, the literals,
the count of hints, the hints. A hint `2*c + 1` is the clause with code `c`, a hint `2*j` the `j`-th
clause proved so far. -/

noncomputable def split (n : Nat) : List Nat → List Nat × List Nat :=
  Nat.rec (motive := fun _ => List Nat → List Nat × List Nat) (fun s => ([], s))
    (fun _ ih s => List.casesOn (motive := fun _ => List Nat × List Nat) s ([], [])
      (fun a s' => (a :: (ih s').1, (ih s').2))) n

noncomputable def dbOf (pk : List (Nat × Nat)) (t : Tr) (h : Nat) : List Nat :=
  cond (Nat.beq (h % 2) 1) (clause pk (h / 2)) (tget 11 t (h / 2))

noncomputable def chk (pk : List (Nat × Nat)) (fuel : Nat) : List Nat → Tr → Nat → Bool :=
  Nat.rec (motive := fun _ => List Nat → Tr → Nat → Bool) (fun _ _ _ => false)
    (fun _ ih s t cnt => List.casesOn (motive := fun _ => Bool) s false
      (fun n s1 => List.casesOn (motive := fun _ => Bool) (split n s1).2 false
        (fun h s2 => rup (dbOf pk t) (split h s2).1 ((split n s1).1.map neg) &&
          ((split n s1).1.isEmpty || ih (split h s2).2 (tins 11 t cnt (split n s1).1) (cnt + 1))))) fuel

theorem chk_sound (hm : CompletesAt k m) (hpk : ∀ x, pre pk x = startAt k x) :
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

noncomputable def unpackR (fuel : Nat) : Nat → List Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat → List Nat) (fun _ tl => tl)
    (fun _ ih n tl => cond (Nat.ble n 1) tl
      ((n / 4 % 2 ^ (6 * (n % 4 + 1))) :: ih (n / 4 / 2 ^ (6 * (n % 4 + 1))) tl)) fuel

noncomputable def stream (chunks : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun c _ ih => unpackR 100000 c ih) chunks

noncomputable def run (pk : List (Nat × Nat)) (chunks : List Nat) : Bool :=
  chk pk 100000 (stream chunks) (Tr.lf [0, 1]) 0

theorem none_of_run {k : Nat} {pk : List (Nat × Nat)} {chunks : List Nat}
    (hpk : ∀ x, pre pk x = startAt k x) (h : run pk chunks = true) (m : Layers) : ¬ CompletesAt k m :=
  fun hm => chk_sound hm hpk 100000 (stream chunks) (Tr.lf [0, 1]) 0 (sat_taut k m) h

end TheoNine

namespace TheoNine
open NinePrefix

def pk25 : List (Nat × Nat) := [(0,8),(1,7),(2,6),(3,5),(0,1),(2,5),(3,6),(7,8)]

theorem hpk25 : ∀ x, pre pk25 x = startAt 25 x := fun _ => rfl

def cert25 : List Nat := [0x4228a15a8a0d8201650574155053610d1441d373dc08f8209352542e0841ed27c002094e7894f883d90c41f701d074c37082539a07c42107ca0741d30dc2094e681e90841d213d074837082538a04,0x462688931082b0a15cac283708057415505346243840ac940f2b0b0dc2062428151082b1a0bcac2837081890e2008aaba6a2e3e0886a498108a97a6a2c3e08868493108aa7aea2e3e0886c48f1,0x4fd83a7c103e0823d9a238420fd81afc103e0823da2226420fd7fafc103e0823da2214420fd7dafc103e0823da2202420fd28573f4a0dc2015505348f43830ac2dd7ace3e082614626a820ac97a7ace3e08,0x72c8f8201ee688e1080cab15c32ac370807d41ed07b1e0c0caa15c32a83708059415d055414d07b0e140cc505c32ac370caa0dc301ec38151083f4af5f040f82093523da2083f60ebf040f8208f6888e108,0x42125e9afe963e082979a1ee42125aa4f496a8dc2014d2971208496a15d25a837080534a5c3820d503a7d543e081e39a238420d4ac57352b0dc201ed1e31e08352a15cd4a837080574155053478c38403303a7,0x110079a15c1e683708059415d055414d04e0e1407b085c1e6a37079a0dc301383814908496a75fa58f8208e52979a08497bebfa58f820a5e6889108497b6bfa58f820a5e6884908497aebfa58f820a5e68801,0x49a8383111c217445a8dd1168370c26a0e0524201ed7aff3c3e0804eaa24c4201ed5a7f3c3e0804e9a23a4201ec3a7f3a3e0804e9a2384201eafaff383e0804e9a2244201e6a57079a8dc201ad069419d04e16,0x1053484038404743a704708fc202a2688e10811d505c46ec3711ba0dc302a03815108445a75c111e3f0823b48e526a9a0c446bebc111e3f0826a9a224421116a57445a8dc2019d26a1608445a15d11683708055414d,0x4841084d3613d34d83708fc2b8ca084d3595d34d63708fc2b8c6083a3a75c12623f0823d48ed23948426840e92faf04988fc2084268891083a5585ce8ec373a3a8dc3084058199083a3a15ce8e837080574155,0x4204bf7d7097f8fc208b522b48a522748950b3d218131485c4bfa3712fe0dc302cd3814908130a8bc4bf637080b346a8084d4ce1c1dc63f082b95e23842134d7d707710fc208952b952084d42ebc1dc43f082b952,0x121042132504f4c940dc23f2d0acca831324e4f4c938dc22b0acc882132961f4c940dd324e370c2b32af8084c9315d324c3708b4ac2b31e0c3b7e73c26a23f08225486f7820ee7a0f3b7f8dc2086d681e9,0x14f1c0dc20b26b8113c8e2f4f1b0dc20b267960213251cf0c818fc208952134acef83132ab870c818fc20acef88e1084c93f5c32043f082254acec82132959f0c818fc20acef8aceb88490c4ca0e9c32043f082b3aa,0x537604f4dd80dc23f2d0af9a831375e574dd78dc23f0af9982137a6274dd78dc20af9bbe021375c574dd70dc22d2b0af978313c6dd70f088fc208452ca2a084f2d25c249082c99a2c9e60ce4313c7057,0x4afbd88b1084df761c46443f082bef622a42137cb8711910fc20afbd88a1084dee61c46443f082bef622642137a78f11910fc20afbf8891084de9e1c46443f082bef622442137a59711908fc20afbe8afba88490c,0x51cce37082836206a4211d4c0747338dc20a0d881a108474e81d1cce3708283620664211d121f47330dd1cca370c2835af808474407d1ccc3747320dc30a0d6ac021375fcf11910fc208452bef6084dfbe1c46443f08,0x1080534a677821271c2749b98dc20a67598021310bd716a10fc208952b0e2084c4fe9c5a843f082b0da2104213106574c418dc21b19170ac118411ccfcf155e0fc208e522748552034a0fd8511d5e07,0x10c2b5faf8084d98e3c6ec43f082bc2e224421361c4f4d870dc23f2d1b0aee684136184f4d860dc2170aee282136601f4d870dd3618370c2bb9ab00849baf5c5f943f08227489529a620c49bb15d26ec37,0x5b090a1308511da01f475b0dd1d6a370c284baa8084e2873c97423f081fd4b06f82138d78f25d08fc20b0718841084e2913d38a43708fcb46c2c13a104cf6e3c83043f082b68e22442133da1f4ce50dd339237,0x12c29e084e6309d394437082c2a6f8084e6303d394637082c29af8084e6289d394237082c2a6b0084e6209d394037082c2a66808475bf3cf7763f08225484d20147bd2855614475b93d1d6e3708fcb4,0x539403f082c3261fc42139759f4e510fc20b0cb8b0c587b10c4e7581d394637082c2a205842139c4074e518dc20b0a88159084e6c81d394637082c2a205442139a0074e518dc20b0a88149084e5115d39443708fc,0x12c32e104e6363d39443f082c336224421398d874e510fc20b0cb8891084e50f3d39423f081fd47ad2c3260c4e5e63d39423f082c32e2104213941cf4e500fc207a52c31e084e5de3d39403f082c32e1fe42139658f,0x4291482c2a22be6e22443d110445a55c1ed5274470a5c1ec297496a35d25a957e005641210f043b10ea43b9042416905841290b842d10b6540b0a888912836204eae1974513945cf4e510fc208451ff47b5,0x5a2a5cb8ac2d5741d353d07cb07182542a85846258894f984134d7574d35b5d37a70f4de9a9c1a909c463f0ae558afbc8afad8401910584e942974470a5ce92d2f446b4bd37614f4de9c3d37ba8705641890ee43b10ea41690664289,0x5d0b0a886091ab432e04020604290cc525cac94a7a94a63f4a35c8032ef2f3f4a55d07f1b0240111496a55d25a8d7e07058b0280f043a90ec43b93694640b46742c2a218243d50c40,0x443158280f043a90ec43b9382c2a2182420e942970644e92f2f05841a14470a5cc111af2faa92605c4ac2b5737fc660a0983f4ad5c1590626a0a98a03c12b20a9d603b93f60a9c431700ec43a9,0x1042525a9571124ac28d73f4a35d25a8d74da6a1d3688874d9da1f81c160a03c10ea43b10ee4441742c2a22b8c22bb9e2bbe21060a02b20c9cfd83271023d521895219643101a2a5c98ac972710e4ac82a7a82a6,0x4ac9727108564625686a90c4d8753c32ed2f0cbacbc32eeaf4d35b5d34d757c007041110426c03c10ec43a90ee4441402c2a22b8c22bbe62bc2a2979a1440a952668a6eae2b2549d34d6d73f4a55d34d757900704111,0x5e0fd2b5711841c9070534d94f4d35d5cfd82a72b20a9ea0a9934d8cf4d35b5d25a8d7497babd25a9571165367707e07058280f043a90ec43b911041b10b044510c841a9ac2c2a2fcb02bc2a104068a9726,0x4b0a8bf02101a2a5498ac95273f4a55e40111496a55c449497babcfd6eaf2b1babe9babb81c160a03c10ea43b10ee550b0a88381084749a7d1ccf4f1044ac812f2b1fcbcac7d2f0525802e9a08880,0x5603b90ea43b10d04479302c2a20f546592b642101124ac6caf3f4a35d3760cf4df321d37614f497b4bd25a957496a35c41909e44690ce429104241c14d35d5d34d6d706a781c1603b90ea43b111044716c,0x53761574dd835c26911e526028fe80ea5c0b0a88335297522979e100a05375d5708e53283274c9453d375cd74c9335d3250cf08a49060d0e14accb83352b31a2be5a2befa17148950cf4a04492b0a35cfd28d74d04a1d34008770,0x168a95262b2549cfd29573f5b2be9b2b9c0a03c10ea43b10ee4d0b0a8865d23d9e189520ce4504493f5b2bcac6caf12243494ce553c481497b4bd25eb2f496a55dc1603b90ec444111c420107e42612b24621246,0x1110447108041f90984ac918849193761574dd835c26911e5e0b0a88335297520c07a740ee648f354525cfd28d7352a55cfd295749b463f94670c80ee43b10ea4e0b0a883d519748f67878e7886e485c11c40,0x4ac9183910b24269080447911c444128580565c3803c10ee43b10ea760b0b68b0a88204992b1b2bc4891284edf94fd89007c4111042526030f124525aacf4980a3fa1603b90ea43b1,0x12b90a18345111ad2f4470a5c48905844110b451d269f4733d3c1712b204bcac7f2f2b1f4bea0cb8dff1814960380ba682622201e0fd2b571184d5b18fd82a72b20a9ea0a9925a8d712a537615709841f94e5e23d3760d721246,0x10e244b1742c2ea2c2e22c2da0c05c414104e511af2f07abcbd1168d7079a35c1510464903d50f743e50fb4609052460151e0445a35d25a8d7446b4bd25ed2f4dd853c29105a4109070534d757300f543dd2beb6,0x48e12855205446139434f4e5943d39630f0c2c3222c31a2c3122c2de1005e5c046e8d73f4a35c472f2f3f4a55c18190044525a957496a35f804c140b463694612e534d6d74dd833c1a909e5398a8f4e6323d39d6874e7121d39b2874e6821c399,0x43010a25375f4f4de9a3c2790e24399682c2a618345bd0e0590acee85c51c08243694ca5a7d1db49f4c9453d1d6f4f0cbb4bc32e92f0cbacbc3710cbbabd22a14038108443890e6700231502c2a61834381,0x10e2439912c550b0b6860d16f438129a1e0b38e17147022108e428908642b9142bef62b3be084c4aa9d3106d70bc47f1182094ca5a7d3109574c9453c2112a0c6200c60be5313d274e28d3c3590ae538ea8f0d44381,0x107ababcfd6eaf07ab4bcfd29571364139900de41110407e3c0d5d18fe51900b0a9860d0e048951704a5e68601d9130fa5c311074527329707e43094c9335c4e14c9355d398a8f2b2c608642b913a5375f4f4de9a3c279,0x44f93f9463574613c44bf75749bad5c1e10c642b10aa42a10a642894dd7d3d37a68f4e5135d39790f4e7541d39c3074e6c41d399f074e6341d39d6874e7121d39b2874e6821c4c909e43890e8439912c6c0b0ca8b0c88b0b68b0ba84011970,0x1602c33218345c52c2ee1007042914d35d5d37614f4d35b5d3760cf4e6329c3a106a42794e62a3c3990e2450112c4f0b0ca8b0c8860d1714b0b68501710504139445a55c1ead2f445a35c1e68d70544119e0497babd25a957,0x107041b912e534d7574d35b5d7060d17145bd0f543dd2bb9e2be6e2b8c20e1490151e0445a35d25a8d74df321d37ba874dd853d116957496a55c29105a4109070534d7574d35b5d398ca70e841a909e43990e2539b3074e6841d3946d7,0x14e67c1d375f4f4e6323d37a68f14641a909e42110cc539b2874e6821c3990e24381942c32a18345c516f4b0ba8b0a9860119e007ab2bd25a8d707aacbd25a9574d8753d3677074d9827c32909042514f1b55c33904c410909653760cf,0x1e00ea420107e42612b246212464dd855d3760d709a44794c18345c52c2a22254404c3e9707641d10c4420949cca5d32969f0c244bf75749bad5d32514f13841e10c644e90ac42a90a842990a2539d5074e70c1d39b107,0x12b204bcac7d2fa832e052580e02e9a0988880783f4ad5c4613f60a9cac82a7a82a67058280f043a90ec43b90b24479741734b0a888910f4440d5b1925a8d712244a94ca0a9d324f5708a4471,0x12c2a210496a35d25ed2f14c4109e00ea4605c11734b0a88891104ce553c481497acbd25a957496a35c5310d2410914a7803a914845114e6741d397907142500b0cc8b0ca8b0c8860d1714511d269f4733d3c411,0x12b204bcac7d2f37fc6600ba682622201e0fd2b571184fd82a72b20a9ea0a9925a8d712a53282a74c93d5c22915041f9212462b2460b24a16015970e011e43c10ee43b10ea4d5d1ab060d17045cd,0x4539482c32a2c3322c3221834401710504139445a55c1ead2f446babc1eaeaf0544119e0497babd25ed2f13e534d6d74d35d5c1c1357463f94606a43995018345c12c2a62254401610b4511c2974749a7d11ad2f4733d3c171,0x111ba35cfd28d711cbcbcfd2957060640111496a55d25a8d7e0130539d6874e7121d39b2874e6821c44140b46369464e6343d50b0ca8609080467801e68d7496a35c1ead2f497b4bc13104245514e75a1d39c4874e6ca1d39a0871525399d071405398b0f,0x10e042790e241a90e641090a4433915a630b0cc8b0ca8b0a98a5d484138ea8f4e35c3d34d6d714845114d35d5c55107043610f4455915843510e0438906a4399442c3322c32a2c2a622544017970,0x109e438906a43998c2c32a2c1ba2c2a604e9e2befa2bc2a297562c2ea2009442414f23cbc2590ca538a14f06e536609f4e3a23d34d7574dd833d34d6d74e3aa3d38d70f4d9dc1c521144537614f496a55d25ed2f0d843d115645610d44331,0x10d843d11564561682c3322c32a2c2a60c09442414f23cbc2590ca538a14f06e536609f4e3a23d34d7574dd833d34d6d74e3aa3d38d70f4d8753d37614f14841eab2f07ab4bc1e68d704678125a8d74e75a1d39c4874e6ca1d39a08715843510cc4381,0x13f4ad5cac7f2f1184fd82a72b20a9ea0a99c160a03c10ea43b10ee4f0b0a885c90f4430151e0445a35d25a8d74e4421d38fe874e3a43d116957144539b3074e6841c57915c43390a4416904c45690d443990e24381,0x10f443133954f120525eb2f496a55d26028fe80ea41090d245291644b060d2c2a2297520c08a5324f5704253282a7497b4bc4a9496a35c5891527803a907e4ac918849184793c1834b0a885c10ca060,0x107042b910243f90fa43d9582c32e040fc43d1081eb4b0c982052916444410c2254b0a88205a1496a35c59914a4591e00ea4581158490b0cc8b0ca82058914c420b0a88891,0x45d9082c2a20410045d108224411394757174420b0ba8105a9170420b0cc810561170420609044de9a3d375f4f4dd833d3979274e62a3c4d116e442109e43990e245b10f8482f187e7183c9,0x14e6329c5d9184461910004d35b5c609180430385040e845f9082c29e0406a45f9082b8c6044d35d5c5c917c430ae4281039917a423e0101c1178420ae548113946d7]

theorem ok25 : run pk25 cert25 = true := by decide +kernel

def pk26 : List (Nat × Nat) := [(0,8),(1,7),(2,6),(3,5),(0,1),(2,5),(3,6),(4,7)]

theorem hpk26 : ∀ x, pre pk26 x = startAt 26 x := fun _ => rfl

def cert26 : List Nat := [0x4205b95afb703e080d5aa23a4205b83a7b6e3e080d59a2384205b93afb703e080d5aa2284205b285716ca0dc2016505741550534354385014cba751e3e08e0a498108052d89c144a3708de7419908,0x4208f6888e1083f60e9f040f8208f6688e1083f4a15cfd283708055414d23d0e0c3f6503cfd2c370823d0a054420fd82273f4a0dc208f458149083f5b8bcfd28370823d0ef80816e5e9edc0f82035688931,0x41ed12f1e0c210a85c83ae3720eb0dc304bc781e90821058bc83ac370812f1e06642083a85720ea0dc20165057415505344bc385084141720eb0dc83a8370c12f0e054420fd2bd7c103e0824d48f68820fd83afc103e,0x1496a0dc2014d2970e08498505d25ac37496a0dc30a5c3815108498083d25aa37082970a05242125e82f496a0dc20a5c3880208403afdf63e0812fa22384208403a7df63e0812f9a23842083ac5720eb0dc201f5,0x4a5e688e10c497bebfa58f820a5e6889108497b6bfa58f820a5e6884908497aebfa58f820a5e6880108498525f4020a5c28a5d583d90c496b15d25ac37082971e04496a93d25aa37080534a5c482125a857,0x1081bf0e9c107e3f081029a2384206fe8171bdb8dc6f6a370c102160684206f68571bda0dc201650574155053440838506fc2171bda8dc6f68370c1020e05242125a9d7e963e082394a5e6821260397e963e08297a2,0x108445a75c111e3f0823b48e526a9a0c446bebc111e3f0826a9a224421116c4f445b0dc2019d05549a86831116a57445a8dc2019d26a1608445a15d11683708055414d26a0e0c447085d116a37445a0dc309a838149,0x534d437082b8ba0425fa75c13043f0823f48f523b48e515c9a14260bebc13043f0815c9a22442098561725fb0dc97ea370c15c1606642097e85725fa0dc20165057415505345703851116bcf04480fc208e526aa6,0x123a42135338707718fc20ae5788e1084d35f5c1dc43f082254ae54821350baf07710fc20ae548841084d4727c181082b8ce2b9120ce43134d84f4d360dc23f0ae3282134d6574d358dc23f0ae3182134d44f,0x1059415d055414d1674e14275485c9cfa37273e0dc3059d3814908273d95c9cf6370804741150434105fc1674618274f85c9cf837273d8dc3059d1be02134d9cf07718fc208952b95e084d5161c1dc63f082b95e,0x109d08fc208b522b48a52274895167d218276303c9d0037081675a07c4209cfa57273e8dc201ad069419d1675610275e05c9cfe37273e8dc3059d581a108275985c9cfc37273e8dc3059d5819908273e15c9cf83708,0x1084caa01d324e37082b32204042132961f4c940dd324e370c2b32af8084ca581d324e37082b322f8084c9315d324c3708b4ac2b31e0c4c9b8bd324c37082b31e5808273e73c27443f08225459f78209cf7d7,0x48952b3b2084ca567c32063f082b3be2b3ae2124313283a70c810fc20acea8841084c9413d32503708fcb42b32a0c4c9393d324e3708ac2b322084cb301d324e37082b32204442132ba074c938dc20acc88109,0x14f1c0dd3c6c370c2c99eb0084c9473c32063f08225484d2b3be0c4cb861c32063f082b3be23e42132cf870c818fc20acef88f1084caf61c32063f082b3be23a42132ab870c818fc20acef88e1084c93f5c32043f08,0x12be6a052421375e574dd78dc23f0af9982137a6274dd78dc20af9bbe02137a4274dd70dc20af9bac0213c6fcf0f090fc208452ca36084f1b75c3c223f082114b28a8213cb6074f1b8dc20b268be0213cb417,0x537a78f11910fc20afbf8891084de9e1c46443f082bef622442137604f4dd80dc23f2d0af9a83137f0074dd80dc20af9a8161084df781d376037082be6a05642137cc074dd80dc20af9a8151084dee81d37603708,0x4205b3e81f108280483c9f88370816cf206a421375fcf11910fc208452bef6084dfbe1c46443f082bef622c42137dd8711910fc20afbd88a9084df2e1c46443f082bef622842137b98711910fc20afbd889908,0x53106574c418dc21b19170ac118411d13af155d8fc20a0fa889108473a89d1cc637082834e58083d13f5c52f03f0824d48a7c820f46a273d118dc208a53960209f7fcf13f08fc2084516d7608280503c9f8837,0x423f2d1b0ac16841310a4f4c428dc22b190ac1483131521f4c430dd310a370c2b05af8084c4213d310837085c2b04a084c5407d310c374c420dc30ac16ac021313e1f4c428dd3108370c2b052a808,0x10574155053435f78505cae17171b0dc5c66370c0d7c66808172709c5c6637080d7d66008172289c5c6637080d7ce58084c4373c5a863f08225484d2014ac3b841313fa716a10fc20ac368841084c4313d310c37,0x489d22549018840fe6c573f9b0dc2015505348ff7830feae173f9b0dcfe66370c23fc668083fa709cfe66370823fd660083fa289cfe66370823fce58081731ebc5c6e3f080d8722384205c6c57171b0dc20165,0x1213484529a5a1049c7e9c5f943f0829a5a21042126ec5749bb0dc2014d299de0849cb85d26ec3749b98dc30a6719a021270a2749b98dc20a67396020fe6dd717438fc208ed2394901a830fe6bd717430fc208a5,0x4439082bbc2044d8713d361c3708fcb46c2bb9a104d8613d361837085c2bb8a084d9807d361c374d860dc30aee6ac0213660074d860dc20aee2ac02136144f4d850dc20aede81126e9d717e48fc20855,0x121042140384f500e0dc2170b482821408007500e0dc20b482ac02136638f1bb10fc20af0b8891084d9367c6ec43f082bc262bc161fe431364b9f11a46ec43f0c2bc261ec42136154f118420af028113614cf,0x483043f082b68622842133ed8720c10fc20ada18899084cf6e3c83043f082b68e22442133db8720c10fc20ada18891084cf687d3394374ce48dc30ad7ebe0214039cf1e388fc207f52d29e08501be1c78e23f082d29e,0x42138a1cf25d08fc207f52c1be084e35e3c97423f082c1c621042138a44f4e290dc23f2d1b0b04e84138a2574e288dc23f0b04d82134238720c10fc20ada188b1084d0461c83043f082b68622a42133ff87,0x4b78637081a25e680828d475ca2ae3f0826145d7e820a3bba728ab8fc205d7c89310828e389ca34637081755e680828da89ca34637081754e5808283de3ca0c03f0817046210420a1580f28330dc205bf281f1,0x139458dc2081e79a020e00dd72a908fc208f523b48e51fcea10381e85ce0103738038dc307f19819908381389ce00637081fc5e68082df9e9ca7bc3f081a2ea238420b78e572de38dc201a506746899830b7ce27,0x1084f0007d3bcc374ef28dc30b20eaa020ff698f3fc38fc20907788e1083fdf07cff12373fc40dc3090548199083946f5cbe803f0822b48a522748952082214394695ce51a3708045410d0417f081e5850e55e27,0x1084d2801d343437082b75a042421347c1f4d0d8dd3434370c2b762f8084daf73d10c43f0821147fd1ed4af6384136f18f44308fc20af638841084dc087d36be374dae8dc30af40ac0213c018f41a88fc20b2338841,0x1b0084e6209d394037082c2a668084d1a63d25023f082b7ee21042134698749408fc20adf98841084d0d93d34363708fcb46c242b762144d3101d343437082b75a04642134b2074d0d0dc20add68111,0x539c4074e518dc20b0a88159084e6c81d394637082c2a205442139a0074e518dc20b0a88149084e5115d39443708fc2c29e084e6309d394437082c2a6f8084e6303d394637082c29af8084e6289d394237082c2a6,0x47ad2c3260c4e5e63d39423f082c32e2104213941cf4e500fc207a52c31e084e5de3d39403f082c32e1fe42139658f4e500fc20b0c987f1084e5d67d39443f082c32e2c3161ec43139d6074e518dc20b0a8816108,0x46191884a1a0dff18d0b0a888e90f443134d94f4d3633d38eb0f4e3aa9c191138463f0ae568b0708b0618413945cf4e510fc208451ff47b52c32e104e6363d39443f082c3362244213943cf4e508fc207f5,0x11844619188520b0a88accb8acc98a5e78acee8a5d48601994c9433d32969f4d3653d32514f497bcbd25ed2f496a35c6790a041b9c01844d0b0a88ae338accb8acc98a5e788e9183f4ad5c5b97273f60a9c5b82a7501018a4611,0x45b6eafc0501018a461118646213c2c2a22979e0e043137cc873f4a35d37a70f3f5bcbc408f428af9b88f6783d52bef2182461a0c0fd832716e0c9cfd6caf16db2bd3250cf4ca5a7d32514f496a55d25ef2f497b4bd4040629,0x12979e26a9e1834afbe870c1a05b83273f60c9c5b28d73f4a35d37f0874df7a1d37cc874dd853d25a957497b4bd26028fc8501018a46111864621502c2a22be6e2979e1834afbe8a5d4860c1a05b83273f60c9d25a957497babcfd6eaf,0x106442590be520b0a8bf2d0acc989a8488e5180c241a91aa534d757102c2a22be6e26a122979e26a9e2b90a18347111ad2f4dd853d11c2974dd833d25a8d7497b2bc6a1c004c46111864699302c2a22be6e26a12,0x46891a670011118a4611186462106442590be412106c427915046b904e630b0a8bf2d0acc9819d2979e184470a5d25a8d7446bcbd25ef2f1ac534d6d71a641511a04101c004c46111864189,0x620509210525c3313f4a35c69120fbcbcfd6f2f507818a46111864621482c2a22be6e23d9e12f9e0f546091813a45314e3fa1cb7e69719c453913c41190cc46fc2974de9c3cb7d32f1bebcbd3760cf4d3653d25a8d7497b2bd34d8cf,0x4accb8acc9860d23846132514f3f5b4bd32969f3f5babd34d8cf4d3653c6c94980a9d25ab57f81b0427906c661606b904e70140619184419109642f9602c2a2fcb42b326067450501284c23e40a10b0f,0x14dd833d25a8d7497b2bc6a10c24171070534d94f4d3633c69904046d9c05005846291844619188560b0a88ae338accb8af9b8acc985704860d1c4c9453cfd6d2f4ca5a7cfd6eaf4d3633d34d94f09e41b1582423d0a2b8ce,0x13f60a9c5b82a74dd833cfeb327496a35d25ecaf497aabc409497bcbc6991a04101c0501018a4611186462108845512b346213461b841691b442510be425906441112c2a2fcb4ac239450982d2f4dd853c984297,0x6b040c05b7f2f6849ba55cfd2b5749c2a9ca3bb2749b9b5c52949c2c9d08f1940394f1565406e873814cbc4913819a5ca3a6a73fa729cab91854914644190fc44e94e3fa1d324cd719c5324d5713c449910a426107043310c0537a70f2a4c6,0x45cdb172105c5d37a70f3f4ad5d37ba871731a9d07b188402a73f60a9c8414971b2483ef2f0f641b1a09860581ba46e115e416980001b4425150780f446291844619188419109642f9dc2c2a2fcb4,0x6618163032141e01110f44629184461918842f9f02c2a2fcb418248e1141604ff7d0f3fc4b3c14b0af052b2bc14b72f0814a4a3bb2728e9a9c5cd2a714643c913a538fe8719c44f12104abc331,0x4579800014a453928eec9cb7e69728e9a9c5cd2a714c45190f244e94e3fa1c67113c43311736c5c8417173fdf43c1194de9c3f60fd2b571bf0a5d37ba871731a9d07b1926028f2100a9cfd82a72df4cbc6faf2f1b2458115043d906c4121a0,0x10cc430110241514de9c3c6792a4c63f60a9c5b82a74dd833d25a8d7497b2bd25eaaf497bcbc1011be484d18acd1b00131501018a461118646210be7f0b0a8bf2d0385182450ff12cf052c2bc14acaf052dcbc8412af08,0x7f2d03851049c2c9d40394f49b9b5d4038cf49c2a9d26e95716dfcbcc1a0fd2b5728eec9c529423c61564e0532f1244e0669728e9a9cfe9ca72ae46152451910643f113a45514e3fa1c13919c511c29713c449910a41c13facc9d11af2f,0x1184461918843812c2469c2c2a2b02975e183438114260b4bd37614f2610a5d3760cf05a525a8d7497b2bc1391a846b10c241710527c01a94d35d5c7014d35b5f0016118a4611186462106242f9682c2a2,0x12c2a22b8c2b00f5460d143f9ad5c5cc5273faca5c5cb2970fa43c10e644014c54a7c61310d4f2cb4616e549cfd6d2f16dacbcfd29572c9c60f6560803b14980c3c101f0e8e01a64fd6eaf16dbabc3f950100f44629,0x461118646216c2c2a22b8c2b00f5440c1a05b83273f60c9c5b28d73f4a35d36ac874da6a1d3688874d8753d25a957497b4bd25eb2f1207c01a94d35d5d34d6d71c4540406291864621112525a8d7c0496ab3f2061178,0x4b0a883d12bbe62b90a183451361d4f446b4bd11ab2f0c2bbe618349aa78af0a89a948505090d24a10b0f27f1c3ca1308f27fb23c5010d0642208414973f4a35c83ef2f3f5bcbe6160101497bcbc719496a35f0141e0629,0x111c4acd1937050f4d98c3c7314d35b5d3676874dc621cda318721166448911244410a85b0b0a88ae30ac031361d4f260acbc982d2f2610a5c16904e511c2971ca448105c414906a534d75704c416118a461118646214c,0x1368c64f0521d37a6a74de9a3cfd6eaf16dbabc5890de47091bc42f909647390b44191062721404011118a461118646210444b0a8bf02140394f4d8ec3d406e874d93a1d3c6cd712853c6d5720dc611e42b116a45a1,0x4e54d2f3953cbce54b2f15c50471852928ee49ce5629728d335c56114643a115a531529f18092424108e5310d4f16e549c6d93f5b4bc6fab2f3f4a55c6f92c9c60485603b11bda35d26030f0407c3a38125aacf4dfc21c6994acc640ac6,0x11018a461918844a91d0525a8d7c0184590b0a8860d0f54891103f5b4bd32514f580a64101f0e84ca5a7c6993f5babd40619184422908c4741402c2a218343810c16443314ef353d375f4f,0x489d16e4e043110a7a0adf18101142979a29a5a084f1bd3c2b94ca0c3cb0f182690a6460b27b88952b36e2b3be10306816e0c9cfd832716ca35cfd28d74d0921d3412874d0021d33954f496a55d25ed2f497acbc4b9f050,0x12c2a21834acee8ac3a835678361d8a69785bd171490feb0973fa7c9c3e11004389184c5427c5b95274c4353cfd295716dacbcfd6caf16db2bd324cd74ca0c9cb0d182714423fda23d0a0d50a2b05e0cd4acc6860d225465d2b0ea0d59e23d9e,0x422908c43910884ac918849193c6ecf0aa4741c42c2a20cd460d0f544126e9571730c9d273097172c25c4110ee43894c5427d310d4f16dacbc5b6caf4c9433d32514f1084403d118a4611186462108c43911d0474960,0x64020188275923c8414973f4a35c83ed2f3f5b4bc7711da47612c9c60f666160803b14980c3c101e8e01a247594c93d5c9cf94f09c42111d4525aacf496a35f03203f950107818a46111864621,0x104c416118a4611186462108c44a916c42212b246212464f1bb3c2a91d0690b0a883351834302610ae5324d574f1bd3c40b27b8acd885c516f4402b94f1bd3c5d92c3464d1ec3c50b27b8adeb85c10c,0x539788f212462b24617e42a91d054300619184570b0b68b0a882016904e49842974470a5c982b2f446acbd33954f12e42714ca0c9c78905e41510a4428909e532514f1e05324cd74c9433d33ee8719e5349087356c61de4749,0x1684475c3cdff19116ccf3f4ab5c1514475a3d11af2f05051168d741e4604a50302e125a8d7445ad3d25ef2f056410136946580f543dd18248e51004056125ef2f3f5bcbd25ecaf3f5b2bd324cd71e2484d18acd187914f1bb3c221,0x4381170414d104e50d3d39650f4e58c3c30b0c88b0c68b0c48b0b784140109701bda35c83a8d73f4a35c6faf2f20fbcbcfd6f2f048661607a14e4d21d3922874e3ac3d34d75713c41a14c0f543dd2c13e2b90a210450fd2b57,0x537cc874deea1d37614f445a55d25a9570c24149f006a534d7574d35b5d398ca718241890be460117c539b3074e6841d3946d7602c33218345c52c2ee10705020fbabcfd6eaf20fb4bcfd6d2f9858040525ed2f496a35f00c03d5,0x10527c01a90be44594d35d5d39b2874e6821c5f117a534d6d71d041897018345c52c2ea0e17f0503591484f4a72728e9c9d1ccd5728e429d1d10a73d2429c5110d843512c283ee0ce56030129c0445a35d25a8d7,0x112e417105242714c93d5d3282a7058413108847910bc42e90b652084918ac91860112a42c9387418345c5f80cc004a525a8d7445a35d25eb2f1ca5361d4f4d9827c4511f253760cf4dd853c4810da4309,0x112442210865324cd7500e53d3109574c9355c4990ea42610cc5375f4f4de9a3d39790f0be484b18acb19398c8f17c45e91f447411f647c1702c3322c32215b460d17145016904e49842974470a5c982b2f446acbd33954f4cfba1c751,0x10cc43290c843190c441494dd7d3d11ad2f174537a68f445a35ea139d5074e70c1d39b1074e67c1cb21182d90764129b04e6323c60117c45e91ee474940ac6368c62c346a02c32a18345c10e0441312aa70dc54038cf15c46,0x1381fc5a05c12c2ea18343851004a7011168d7496a35d11ad2f497b4bc149f006a534d7574e6ca1d39a0874d35b5c7410624f060d1704b0ba8385fc1407445c917045b94d1f27c9d3e974d1ec3c9cf7571764209,0x46092970a2b5fe2244407f91fa5398b0f1f8440b0cc8b0ca8b0c8856d18345016904e49842974470a5c982d2f446b4bc75105c414909c5324f574ca0a9c16104c42211e442f10ba42d948212462b24618042c9,0x41f107a43392754a5c9fda8f274fc5c9fc70f082434913644d113244c1178533db0f4d1f43c9cf6d74cfba1d3490872c8c65418243851674a167422b5fe2b7660e5439d0e948950f44b133ee87496a35d33db0f497bcbc4b1f018,0x42d9481824b0b88b0ba83852be6a1414243492842c3c9fc70f284c23c9fec8f14043419088210525cfd28d720fbcbcfd6f2f9858040525ef2f496a35f0141e02f10b642e10ba5a06092be6a0f54301f9,0x483ef2f0cc412198581ea47a113a539b2874e6821c5e94d35b5c74106242c90b048216c2c2e22c2ea182438510204539d4874e70a1d39b08720245f916c44a907247414e6821c8190787002f10ba42e1,0x10c1834b0ba83850c4e6323c749081834b0b883810c20c5398d0f4e6341c30b0ca8609080b247412065398c8f368c620a460b0ba8b0b886090c5070042483a8d71bda35d37f0874df7a1c6914de9c3c6faf2f,0x4b0ca8b4a68b06e8381100cc44f14dd7d3d38a34f4de9a3d38ea8f0be44e94e5e43c60117c45e92104749212485120d46200520b0ca8b0cc8b0c8860d101f05398b0f082c3321834b0c88b0bb8407d11f647f9,0x44a118e48596c2c3322c32a183431312aa70dc54038cf15c46124540394f088421920d464c9335d38a34f4c4255d324d5713c43a909843314dd7d3d38d70f4de9a3d38ea8f0be44e918045f117a47e91d2484b18acb188397c,0x47fd2114b0cb83065918e4207ad2c3260821a4839082c3322c32a0804a7011168d7496a35d11ad2f497b4bc149f006a534d7574d35b5d38fe874e4421c18913a538e90f18045f117a47c14e51b5c84921844f9,0x4b0ba810871222420b0cc810839222420609042204651190430b0cb8113945574de9c3d3944d74dd833d37a68f0be46094dd7d3c60117c53979274e62a3c7991ec4879192482f187e7186310cc466954,0x10418248c1082c29e0406248c1082b8c6044d35d5c89122e430ae4281060122c423e0101a922a420ae548113946d7228420b0a8810661226420891044e51d5c89908,0x14e6329c8a123648e110004d35b5c8d1232430385]

theorem ok26 : run pk26 cert26 = true := by decide +kernel

def pk27 : List (Nat × Nat) := [(0,8),(1,7),(2,6),(3,5),(0,1),(2,5),(3,7),(6,8)]

theorem hpk27 : ∀ x, pre pk27 x = startAt 27 x := fun _ => rfl

def cert27 : List Nat := [0x6b38f82062688931082b20e9eb30f820626688e1082b0a15cac283708057415505346243842aae9a8b8f8221a9260422a5e9a8b0f8221a124c4228a15a8a0d8201650574155053610d14,0x1238420fd83a7c103e0823d9a238420fd81afc103e0823da2226420fd7fafc103e0823da2214420fd7dafc103e0823da2202420fd28573f4a0dc2015505348f43830ac2dd7ace3e082614626a820ac97a7,0x4d4ac37352a0dc3078c381510835448bcd4ac37081e31e042420d5102f352b0dc2078c7b0020d50e2f352b0dc2078c79e020d50c2f352b0dc2078c78c020fd2bd7c103e0824d48f68820fd83afc103e0823da2,0x108496a15d25a837080534a5c382126020f496a8dc20a5c28149083540e9f550f82078e688e108352b15cd4ac370807b478c7820d5162f352b0dc2078c7819908352a15cd4a837080574155053478c3840d51417,0x1e983e082394a5e982125a9d7e963e082394a5e682125efafe963e082979a22442125edafe963e082979a212421261497d0082970a297560f643125ac57496b0dc20a5c781125aa4f496a8dc2014d29712,0x413a688e90807b0e9fce8f82013a688e10807abebfce0f82013a6889108079a95c1e6a370806b41a5067413858401e6857079a0dc201650574155053413838501ec217079a8dc1e68370c04e0e05242125abcf,0x4208ed23949aa683111afaf04478fc209aa6889108445a95d116a370806749a85821116857445a0dc2015505349a8383111c217445a8dd1168370c26a0e0524201ed7aff3c3e0804eaa24c4201ed5a7f3c3e08,0x1084d42ebc1dc43f082b95221042134d84f4d360dc23f0ae3282134d6574d358dc23f0ae318210c5bcf06d00fc208e5227497d98310cc60f43170dc2097b4819908431613d0c583708fc25eca08445a75c111e3f,0x516aa2f459d8dc209d51aa0207477d7092e8fc208b522b48a5227489510dd2181d3485c747a371d1e0dc3043538149081d2a8bc7476370810d46a8084d4ce1c1dc63f082b95e23842134d7d707710fc208952b952,0x421324c574c930dc22d2b0acc7831324a4f4c928dc20acc48111679cf09578fc20895275de08459df5c255c3f08229489d22549d7484116fa07459f0dc209d5681e908459e15d16783708055414d2754e0c,0x1082b3aa21042132939f084432063f0c2b3be200421324b4f082420ace8811324acf078420acd681132504f4c940dc23f2d0acca831324e4f4c938dc22b0acc882132961f4c940dd324e370c2b32af8,0x13add0dceb70370c215ae054420eba2273adb0dc208569aa0213251cf0c818fc208952134acef83132ab870c818fc20acef88e1084c93f5c32043f082254acec82132959f0c818fc20acef8aceb88490c4ca0e9c32043f,0x53c6dd70f088fc208452ca2a084f2d25c271082c99a2c9e60ce4313c70574f1c0dc20b26b8113c6c574f1b0dc22b0b2678213c8e2f4f1b0dc20b26796020eb6fd70eb80fc208ad229489d2254858c850ebdc17,0x42137a78f11910fc20afbf8891084de9e1c46443f082bef622442137a59711908fc20afbe8afba88490c4dd813d37603708fcb42be6a0c4de989d375e37082be6ef8084dd715d375c3708b4ac2be5e0c,0x127b7608464113d1904370806741550437109ebe851375fcf11910fc208452bef6084dfbe1c46443f082bef622c42137dd8711910fc20afbd88a9084df2e1c46443f082bef622842137b98711910fc20afbd8899,0x1215480d283f614475781d1cce37082836206a4211d4c0747338dc20a0d881a108474e81d1cce3708283620664211d121f47330dd1cca370c2835af808474407d1ccc3747320dc30a0d6ac02118ffcf13f08fc20845,0x42133da1f4ce50dd3392370c2b5faf8084d98e3c6ec43f082bc2e224421361c4f4d870dc23f2d1b0aee684136184f4d860dc2170aee282136601f4d870dd3618370c2bb9ab0084733f3c55783f08239489d,0x484108461893d186237080674155043711f0d09e6487138a1cf25d08fc207f52c1be084e2913d38a43708fcb46c2c13a104ce573c83063f08225484d2014ada384133db8f20c10fc20ada38891,0x539a0074e518dc20b0a88149084e5115d39443708fc2c29e084e6309d394437082c2a6f8084e6303d394637082c29af8084e6289d394237082c2a6b0084e6209d394037082c2a66808462463d185a3f0827a0e,0x47a52c31e084e5de3d39403f082c32e1fe42139658f4e500fc20b0c987f1084e5d67d39443f082c32e2c3161ec43139d6074e518dc20b0a88161084e7101d394637082c2a205642139b2074e518dc20b0a8815108,0x48f548625486590c4e5173d39443f0821147fd1ed4b0cb841398d8f4e510fc20b0cd8891084e6361d39443f082c32e2244213943cf4e508fc207f51eb4b0c983139798f4e508fc20b0cb8841084e5073d39403f08,0x110a6eae304d35b5cac95274d35d5cfd29572b1bcbd6080191f0e8496a55c4092b0a35cfd28d7496a35d369a874da221d367687c03818000ee43a10ea43b1782c2a22b8c22bb9e2bbe21068283f60c9cac832710,0x138000ee43a10ea43b1282c2a223da686b43d11030102b2549ea5498ac6eafa6eae4d35b5d34d7573f4a55cfd6f2f18000ee43a10ea43b10647a163c140b0a88ae30865d2979a23d5214a9526,0x4fd28d7354525cd4ef2f4d35d5d34d6d73f5babc419b0600647c3a0e062603b10e843a9642c2a22b8c21e31a1974a5e6850369a0787010055410d27992c41e31e143f4ad5ea5c98fd82a7a82a6,0x43110c243014749a7d1ccf4f0564ac812f2b1fcbcac7d2f37fc604c4a0319686050484005041090ee4ac82a7180ec43a10ea600b0a88a0d7865d0f448f68850c0ac9727103f4ad5c4213f60a9cac82a7,0x4603b10e843a9382c2a22b8c22bbe6196440c0ac9727103f4ad5c42110e4fd82a72b20a9d25a8d7496a55c431c038180ec43a10ea510b0a88ae308a0d7878c6865d1407b549d11695707b0a5d11c2970444149,0x440fd2b571084ac82a7180ec4fd82a7380ea43a1302c2a20f448f698303310c8423f1b0aee68304298008055410d279921e31e101024fd6eaf2b1babd34d6d74d35d5c1910ce4da51936770738,0x41494deea1c1690a650cb29f0bc50c5b4f11041592b204bea0cb8dff18a0201716860504d35b5c461368c62b20a9ea0a9814118000ee43a10ea43b105841799c2c2a2fc1e31a0f4440c0ac9727,0x48f698659104deec1c2b14dd833c1910a6534d7570c8534d6d71044ac6eaf2b1b2bc4492b20c9d25ef2f496a55ca3c1a180603b10e843a905e580b0a8bf0a5d488f688402b1064537614f4d35d5d11ad2f446bcbd11c297,0x4b0a8bf03dd23da610496a55c43111e4471496a35c469c00e84179242c2a2fc1e31a0c0ac537bb0706453760cf4d35d5c2994d35b5c3213f5babcfd6caf1044fd83271124da518e03a90e84179482c2a2fc,0x6a0cb911c297a82a64d35b5c159496a35d25eeaf37fc60811c5a18300141000ee43a10ea43b105e4149a0120610b0a8bf08f68830419496a55cfd28d7496a35c479118700e03a90e841792c,0x43a1442c2a2fc088812642078c781550f64609100ba43714651c3d18a50f465b23d18ca8f0b8445180a028055478c783d9182410d144dd853d37ba870ac429906442f14d35d5c439446b4bd11af2f,0x1e8282c9e22b3621e3522979a10353bcbec0d51497f0128525ef2f980ec43a9d8c00e84c0b0a883d91824304a1459e53c1d9e845b923d25a957496a35c48911e446112441c9a812043a9c0,0x10ea434107a4849193c6cd709a4ac9184a9682c2a20cd43d90c08842814c9355d3c6d574ca0c9c2310d2533954f497b4bd25eb2f282c9e2297522b6462b3621834a5e78602210a05324d574f1b55cd4ed2f4ca0c9ec0231f0,0x560241f0e8e0c83818000ee43a10ea43b107c41f92b24612a620b0a883dd2979a0c072516e48fa8459e53cd5149707644b9e813044b14c9335d3400873f8c6d8c0980ec43a1,0x525ed2fc00e842f912a490b0a88a5e785c10c496a55d25a8d71024d5b18fd6caf2b1b2bc60a5c288f42862428a5e783391430102b2549ea5498ac6cafa6cae4c9433d32969f4c9453cfd6d2f3f4a55cfd6f2f4980c3cfd28d7496ab3c46160,0x7003b10ea43a1702c2da2c2a2080868a832e1186a0a98003b90e843a90ec4a0b0a886590f4430439118525a8d7496a55f003a10be44a9202c2a22979e197430439118525a8d735746,0x460afad8ae4281394860d1006442b14d35d5d37bb0736946142beb62b90a196430ac28d74d04a1c4091304fd28d7496a35c4f13694613a5324cd713644d113253c6cd707a42694e5e23c84918ac9183890d044a91838,0x42994e62a3d398c8f4e75a1d39c4874e6ca1d39a0870e4438113e5e0b0ba8b0b88b0b683015904a4121446bcbc1eaf2f14251168d7079a35c1390404a03d50f743e50fb4afad8ae4281491c4dd853c1ead2f0ac4119064534d757,0x4b0accb83d50f743e51834381215ee2384151244e50d3d39650f4e58c3c30b0c88b0c68b0c48b0b784240e0d4a8d73f4a35cd4ef2f3f5bcbd34d757b0580647c3a125a957496a35f00511140534d6d74dd833c179,0x43812758e215ee2970a284ca5a7c1f94c9453c1b93f5b4bd16be973f4a35c1c13814a423958302b32e0f543dd0f9460d0e049d638857b814d2384a132969f07e532514f0924d4ed2f3aeda5cd4a8d7094642c0239,0x439113e730b0ca8b0c88b0b68b0ba8402510704ebb69745afa5c24906e41e94c9335d324d57497b4bfc0531496a35ee1398a8f0804acb182210b65375f4f4de9a3c2990e0439113e590b0b683d50f743e518345bd,0x11d2fa5d1168d7079a35c1a904e4101c014e4eb6f57459dd5c747757088425907441b10b642d10b242c10ae42a94dd7d3cacb1937a68f4e5135d39790f4e7541d39c3074e6c41d399f074e6341d39d6874e7121d39b2874e6821c5194e62a3c2990e04399,0x537ba87496ad3d37614f445a55fe02b10544199064534d94f4d35d5d34d8cf4d35b5d398ca70e6418105e42990e443814e62c3d398d0f4e6cc1d39a1074e51b5de0b0cc8b0ca8b0c88b0bb84015904a4121446b4bc1ead2f4c9355d324cd707a41a1,0x14d9dc1d36609f0ca426109e53760cf4dd853d3c6d570ce42b10467a028106441894d35d5d34d6d705e4299116539d6874e7121c3910e04379802c2ea16f460d17143850f543dd2c2a62004e7211168d7496ab3d37cc87,0x53250cf102525eb2f0a241e94dd835c4d93f4a35d25a8d713a484918ac9183410a441f11838c013444a90ec43a90e845519816f460d17143852c2ea0f543dd1c0407001e68d7496a35c1eab2f496a55d361d4f,0x42394ca0a9d32514f07a53400874c9433d25a8d7212462b2460d041f1c012a43a11324fe31939b28715658060d17145bd2c2ea0e143d5184dd735d3282a74dd755d324f570a842310d443494ce553c2194d04a1d32514f2b0a35d376157,0x117145040913a4ac6eaf3f4a35c4d1183813243b10ea43a12b2c6300f543812c2a20c15a539a087082c2ea0f44202f910e44a913c4461142c2a20f442133954f0d2525eb2f08c7c1324f57,0x474be9709241b906841e94c9335d324d573adbd5d1677571d1dd5c22109641d106c42d90b442c90b042b90aa5375f4f4de9a3d39d5074e70c1d39b1074e67c1c2994e6323c3910e04579212c62b2c61584571a02c32a2c2ea16f460d,0x7c3a125ed2f496a35f0058905e539d6874e7121d39b2870e445715c2c2ea18345c12c2a6100564129048511ad2f07ab4bd1168d7079a35c1390404903d517043dd0f943ed05246025107041a93aeda5d16be97,0x43e50fb48e1181664581082c2ea2c32a16f460d104ca0a9d324f57132423107a44d1e8212462b24613844a91644c0b0ba860d17043240e0d4a8d73f5babd34d6d7353b4bcfd6d2f4d35d5ec160191,0x43015904a511af2f07abcbd1168d7079a35c13904070125a8d7496a55fc05a94e75a1d39c4874e6ca1c57136946482c2ea1824b0a9830e010190079a35cd4a8d73f4a35c1eaf2f353bcbcfd6f2f0486c160c03d518243dd,0x10f545b91834b0a883dd1413444b113a45b136946142c2ea1824205c1152420b0cc8b0ca8b0c88305b94e5e41c5410c2c32a2c3222c2ea0c13444b113a45b136946168460b0ca8b0ba85bd,0x44a90e84b0d19903d516e460d2c2a2104ca0c3d324f5708a42310d443494ce553c2194d04a1d32514f2b0a35d3250cf10244d9497acbc4e93f4a35c4d12c34615e4e0603b10ea41f10d044a9496a35f003a178,0x41790a6435911643910e0437917845d12c3464e35c3c5b915c600b0ca8b06e8b0ba83133954f497acbc349f008c42394c93d5d32514f4ca0a9d3250cf4d0021c4c93f8c617641e9496a35c84918ac91834107c700579,0x14e51b5c5e90d843c9172610b0cc8b0ca820139c0445a35d25a8d74df321d37ba87182be6e2975626a562beb2100ca536609f0985361d4f09e4abd193c8f2f4e2853d38e88f4dd833d37614f0ce42b10a04191062534d7574d35b5d38ea8f,0x10f443e15c2c32e1834203e90f24207ad2c3260804e7011168d7496a35d3910874e3fa1d38e90f4dd853c5f1445a55d25a9570ac4151e8064534d7574d35b5d398ca70e641790a643590e443810de5398d0f4e6cc1d39a107,0x43990a643910e05398a8f13e452118043d920bc61f9c60f042d91005307fd2114b0cb83134d6d74de9a3d375f4f4e5e43d34d7574e5155c2d906443f10a6438105e439113e4521180482f183c10f647e718401,0x420ae54811398d0f18646290c1824113946d718a420b0a88103f9188420891044e51d5c621082c2ea0417e4619082c3320418443e10f4430b0cb8113760cf4e6329d37a70f1744609,0x5398ca718a466919c4400134d6d719846590c0e1410399194420b0a7810179194420ae3181134d75719246410c2b90a040e4463908f8040644631]

theorem ok27 : run pk27 cert27 = true := by decide +kernel

def pk28 : List (Nat × Nat) := [(0,8),(1,7),(2,6),(3,5),(0,1),(2,5),(3,7),(4,6)]

theorem hpk28 : ∀ x, pre pk28 x = startAt 28 x := fun _ => rfl

def cert28 : List Nat := [0x446e9d704700fc208fd23d48ed23942a2685047421711ba8dc46e8370c0a80e05242125a9d7e963e082394a5e682125efafe963e082979a22442125a857496a0dc2014d2970e08497b8bd25a837082970ef808,0x43dd688e1081aa7e9c1a9c3f080f7522244206a9daf06a70fc203dd68849081aac05c6a5a371a958dc303db18101081aa789c6a5637080f6cef8081aa28bc6a5637080f6c6a8081aa20bc6a5637080f6c66008,0x14d3513d34d437082b8ba044d3493d34d237082b8b20424c7e9c1d243f081515222442093421724b70dc92d6370c150c60424210c9fa706cf8fc2097d4889108431595d0c5637080434105fc25ec6101aace9c1a9e3f08,0x4ae458ae5685c10c4d46c7ec020ae458ae5685790c4d3533e4020ae4081134d2cf88082b8fa044d46a7e2020ae338ae4482f10c4d3613d34d83708fc2b8ca084d3595d34d63708fc2b8c608,0x42135458707718fc20ae5788e9084d4ce1c1dc63f082b95e23842134d7d707710fc208952b952084d4767f401dc63f0c2b95e212421350baf07710fc20ae548841084d3553ee020ae52811351d1fb808,0x43025c7ae0203f6e2f0fd30dc2025c7960209d2baf09d08fc2059f4884108274f85c9cf837273d8dc3059d1be02134d9cf07718fc208952b95e084d5a61c1dc63f082b95e23e42135578707718fc20ae5788f1,0x420e14c5738530dc233312f2d2b07fc7860e1dc1738560dce14c370c1ff1ed0080fe56bc30203f08097ba2124203f83a70c078fc2025ea8841080fee05c3f54370fd30dc3025c7b00203fa6170fd48dc3f4c37,0x10c2b32a68084c9b8bd324c37082b31e58084c9b0bd324c37082b31e10082420e9c31623f0814baa21042090ca1724158dc904c370c14b1ec8083865e9c30c23f081ffb2224420e183a70c300fc207fea8841,0x5327faf0c810fc20acec87b1084ca027c199082b3262b36a0ba431324e4f4c938dc22b0acc8821324c574c930dc22d2b0acc78313282274c930dc20acc9aa021324a4f4c928dc20acc481132921f4c940dd324a37,0x12c98a041268e9c3a3e3f080ae2a21042049b427125b0dc202b6bac02049b417125c0dc496c370c0ad9eb0084c9473c32063f08225484d2b3be0c4c93f5c32043f082254acec8213283a70c810fc20acea884108,0x14f2827c209082c9a62c9ea0ba4313c9e9f07e420b2698b27a82a10c4f1b93d3c6e3708ac2c9a2084f1b15d3c6c3708ac2c99e084f1a93d3c6a37082c992044f238bd3c6c37082c99e58084f1a13d3c683708,0x1082ca362264213c6dd70f088fc208452ca2a084f2867c2410f090fc30b28d87f9084f23ebc3c223f082ca2a1fc4213c6b4f08c420b2888113ca11f08c420b27b8b28c85710c4f1ab3c209082c9da04,0x1580825638bc955e3708156661808255f0bc955c37081565e10084f1bf3c3c243f082114b28d8213cff870f090fc20b28d88b1084f3b61c3c243f082ca3622a4213cdb870f090fc20b28d88a1084f3261c3c243f,0x12563ebc45a23f08156f21ec420955c5725570dc23533312f2d2b0559787095922725570dc205599aa02095921725578dc955c370c1565ea80825640bc955e3708156666008255f8bc955c37081565e,0x5375c370c2be5ea8084dd693d375a37082be52044ddf8bd375c37082be5e58082564ebc45a23f08156f22104209593a711688fc2055ba88410825646bc45a23f08156f21fe420957faf11680fc2055ba87f108,0x12be86044dd915d376437082be7e044dd895d376237082be76044dd813d37603708fcb42be6a0c4dd795d375e3708fc2be66084de983d376037082be62f8084dd715d375c3708b4ac2be5e0c4de485d375e37,0x53768d70ce420afb58113766d70cc420afb38113764d70ca420afb18113762d70c8420afaf811375acf0bc420afa681137a29f0bc420af9b8afac82f10c4dda15d376837082be8e044dd995d37663708,0x1082bea22beee17843137db170d8420afa88afbb85d90c4df245c359082bea22beee17443137b7170d4420afa88afbb85c90c4de8c7c349082beb62befa15e43137911f0d2420afab8afbc85710c,0x4209f9e2f27df0dc205b37960209f9c2f27df0dc205b3784021375fcf11910fc208452bef6084de9e3c46443f082befe224421375dd711908fc2084d2114afba831377faf11908fc20afba87f1084dfb45c369,0x4209f9faf13f00fc205b5a87f10827f189c9f7e370816ceef80827f185c9f803727df8dc305b39be0209ffa1727e18dc9f7c370c16cdec80827fa05c9f843727df0dc305b37b00209fd61727e08dc9f7c370c16cdeb8,0x114930fc20307888910814ad69c52503f080c1da21642052a3a714938fc20307688510814a469c524c3f080c1da212420527fa714928fc203076884108149a89c524637080c14e580814958bc524637080c14608,0x5b19170a0d1850f44dd714bb8fc208ed23948a7a830f449d714ba8fc2085d215484d21148a76850f4562f3d118dc208a518202052b9a714940fc20307a88e90814a9e9c524e3f080c1ea2384205293a7,0x16c645c2b046104c458bd310637082b046080819b9e9c575e3f080eeea23842066d3a715d70fc203bb888910819b805c668e3719a18dc303b919c0211d13a7155d8fc20a0f8889108473195d1cc6370874,0x48533a717bd0fc204c988891082147e9c5ef23f081325a210420852e2721398dc204c779a020852e17213b0dc84e6370c131c668084c42f5c5a843f082254ac38821313fa716a10fc20ac368841084c4195d31063708,0x1299de0849b995d26e63708746c645c299c61449cb85d26ec3749b98dc30a6719a021270a2749b98dc20a6739602126f62f49b98dc20a6718202084ebd717bc8fc208b522b48a522748951326218,0x10c15ec67808266005c992e3726498dc3057b19c020996e17264b0dc9926370c15ec66808265289c9926370815ece5808264d8bc9926370815ec6080849c7e9c5f943f0829a5a21042126ec5749bb0dc2014d,0x457d6884108266b05c993237264b8dc3057b981a108266685c993037264b8dc3057b9819908266185c992e37264b0dc3057b7814908265c8bc992c370815edef808266905c99323726498dc3057b1a0020999217264c0dc992637,0x14eca0dc2170b1b28213b26574ec98dc219170b1b18313b6e174ecb0dd3b26370c2c6c668084ed703d3b2a37082c6c260084ed283d3b2837082c6c258084ecd8bd3b2637082c6c608082657e9c64023f08,0x4206bba271ae58dc203e63960206ba62f1ae58dc203e61820213b2bcf19290fc208451ff4b1d98313b29d719288fc208452c75a084ed2e9c64a23f082c7521fc4213b2a4f4eca8dc22b190b1b48313b284f,0x11af36bc6b9a3f080fa221fe4206bbba71ae60fc203e8487f1081af2ebc6b9a3f080fa221ec4206b9a571ae68dc2011d045410d0417f03e658606bce2f1ae68dc203e65aa0206bcc171ae68dc6b96370c0f98660,0x4206b9dd71ae70fc208fd23d48ed23943e8a8506be3af1ae70fc203e8a8891081af8e9c6b9c3f080fa222244206be1a71ae70fc203e868849081af3ebc6b9a3f080fa222104206bcfa71ae68fc203e86884108,0x143688dc20986d8110d9a5743668dc2010d0417f098658410dce2f43668dc209865aa0210d965743658dc21f1d1b1917098618610df01743678dd0d96370c26186700843698bd0d9637082618608,0x4209886884108436ee9c6c3a3f08262121fc4210e271719642098728988585990c438545c65108261ca262161644310da4d719242098818110da2d7190420987f8110da45743690dc20986f8110da257,0x12bb8660084d8e89d361637082bb8e58084d898bd361637082bb8608082513e9c6e223f081541a210420941a5725068dc2011d045410d0417f054e586094821725080dc9416370c1538678084373e9c6c3c3f,0x53620574d880dc20aeeb811361e574d878dc20aee9811361a574d868dc23f0aee5821364e2f4d868dc20aee5aa0213616574d858dc21b19170aee1841364c274d858dc20aee598021364c174d868dd3616370c,0x45a81980213619d71bb08fc2084d2114af06831363ba71bb08fc20af0487f1084da0c5c6e9082bbca2bc161624313671171b8420aef28af0585810c4d8835c6d9082bbf6044d87b5c6d1082bbee04,0x420b481820209e5ba71e100fc205aa487f10827a585c9e3e37278f0dc305a8781490827a00bc9e3c370816a1eb008279b8bc9e3a370816a16a808279f85c9e3c37278d8dc305a819a0209e6c17278e8dc9e36370c,0x4749082d24204500e95d403a37082d21604500e13d403837085c2d20a08502001d403837082d20ab008501b81d403837082d20aa808500d95d403637085c2d20608500d13d403437082d1fa0450118bd403637,0x4207f52d29208501b65c7911e380fc30b4a487f908501667c7891e388fc30b4a787a9085011ebc78e03f082d2921e8421403b571e0420b4a981140354f1de420b4a2811403ad71dc420b4978114034cf,0x42091c7a720988fc20539e88410824716bc82623f0814e821fe42091c3af20988fc2053a087b108246c89c918e370814dee5808246c85c91903724638dc30537996021406f871e388fc20b4a7884108500df5c78e03f,0x533da1f4ce50dd3392370c2b5faf8084ce415d33903708b4ac2b5ee0c4ce395d338e37086c645c2b5e6104cf109d338e37082b5f660084cec85d3390374ce38dc30ad799602091c7af20988fc2053a08841,0x14f6b8dc30b319960213393cf20c10fc208451ff4ada18313391d720c08fc2084d2114ad9e83133b3af20c08fc20ad9e87f1084ce513d33943708fcb46c2b5fa104ce493d33923708ac642b5f20c,0x4207fd1fd4b33c8313de59723480fc20b3408b33c87f90c4f6c93d3db23708ac642cc720c4f6c15d3db03708ac2cc6e084f6b95d3dae3708645c2cc660c4f7489d3dae37082cc6e58084f7485d3db037,0x538d78725d08fc20b06f8841084e2913d38a43708fcb46c2c13a104f6c73c8d223f081fd4b33f8213df98723488fc20b33f8849084f79e3c8d223f082cd062104213de78723488fc20b33f8841084f6bf5c8d203f,0x4841083a8b95cea2e3708069419d212e60c3aa185cea2e373a8b0dc3084b78149083a8995cea263708847c746c645c212c61c3a9b85cea2c373a898dc3084b19a02138d78f25d08fc20b071884108,0x1140c2b1a6144c6e05d31a8374c698dc30ac6982020f521a73d3b0fc208ad08841083d436bcf4ea3f0822b421fc420f4f8273d398dc208aab82020f4f8173d3a0dcf4e6370c22aa608083a97e9cb4603f082135a,0x430ac70ac02131e01f4c6b0dd31aa370c2b1baa8084c7c03d31ae37082b1aa68084c7783d31ac37082b1aa60084c7309d31a837082b1b658084c7303d31aa37082b1aa58084c6995d31a63708241c,0x129b2608084c6b73cfc843f0821147fd1ed4ac9384131cdaf3f208fc20ac9087f1084c7d07d31ae374c6b0dc30ac70be02131f4074c6b0dc20ac6ebe02131aa4f4c6a8dc217050ac6c83131f21f4c6b8dd31aa37,0x14eff83d3bcc37082c82a60084efb03d3bca37082c82a58084eff09d3bc637082c83e180849eb6bd01923f0829bc21fc42127d42f49e38dc20a6d1be02127d22f49e38dc20a6d1ac02127981749e20dd2786370c,0x4b20cb40213c48074ef28dc20b20cb20213c36074ef28dc20b20cb00213c24074ef28dc20b20cae0213c12074ef28dc20b20cac0213c001f4ef30dd3bca370c2c83aa8084f0001d3bca37082c832a808,0x14f1701d3bcc37082c83a0464213c4a074ef30dc20b20e8111084f0e01d3bcc37082c83a0424213c26074ef30dc20b20e8101084f0501d3bcc37082c83af8084ef293d3bca37085c142c8320c4f1681d3bca3708,0x42136dc0f4dae8dc20af3a960213bcbcf41a88fc207f51eb4b2318313c138741a88fc20b2318849084f0063d06a23f082c8ce2104213c018741a88fc20b2318841084ef313d3bcc3708ac641c2c83a10,0x42136f18744308fc20af618841084daf93d36be3708fcb46c242bd02144dc103d36be37082bcfaf8084dae93d36ba37085c142bcf20c4dbc01d36ba37082bcf2a8084dc003d36be37082bcea68,0x1085035f5d1ade3f081eb47a52d3f20c503ee5d1ade3f082d4022d3f21ea43140da4f50368dc217050b4dc83140d85750360dc2170b4db82140d65750358dc205030b4d983136f18f44308fc20af638841,0x149408fc20adf98841084d0d93d34363708fcb46c242b762144d0d13d34343708ac641c2b75a104d1f07d3436374d0d0dc30add8be02134660f4d0d0dc20add29802140fd8f46b80fc20b50187f1,0x4b3768119084fb481d3e5437082cdda0444213ec0074f950dc20b3768109084fab81d3e5437082cdda0404213e9c074f950dc20b376be0213e880f4f950dc20b374aa0213e860f4f950dc20b37298021346987,0x5394637082c2a205242139880f4e518dc20b0a29a0213e51cf4bc80fc207a52ce5e084f9d63d2f203f082ce661fc4213e75874bc80fc20b39787f1084f9513d3e543708ac641c2cdda104fb901d3e543708,0x1500dd5c60b4928b1c28aef28aef6856d141ec5403757164451d193b372f142d24a2c70a1464313941cf4e500fc207a52c31e084e5963d39403f082c3261fc42139464f4e518dc23f2d1b090b0a885139a007,0x48e91ec54037572d4540dacf146c6156c63d3e25d4046af3d15abc5256af10044491d048d92384a79146461564658080a442045110a442110644113d1ac9c526b271c0c18a2298a15a431364d174ec9d5c70116447b1,0x53616d74de9a3d39888f0dc539414f4ec9d5cb414ec9b5c5591a646c10c64b292b24628a4629a462c2462ce479916447b1500dd5d4036d71d043b91ee540394f500e33c769146468008a80b9456d0bb45140db4f3d42c9ca91,0x118241111af7c9f006b975719a46614d9345c6f91bc534d8cf437325c6bcc974d9325d364caf2a0c62d8470119c45d91ec540375716a46191a645c118c46c1a02b246500db5c7418008a80b9456d102d25361ad7,0x116e43070917e45e91aeec9d363b271af325d364c972dc4b6916a469917046c13408299daa80b9441272e974c41b5d270b274c4ac9c4f912645994ed2c9d3b26d712244d11564c020a67682e515a42ed14,0x47b1500dd5d4036d72e247417c08ac15b4b27a84045911044393d2449c5291274c4255c49916653b29572e053b4aa74c4aa9cf46aa7149aa9c4011124489156520202e10810c44a1149fc9d313f27100c1922b092,0x54038cf1da53b28cf2e245811464608445891e8468808ac15b4313792970c4430125c496949f3a5d31a6d749eac9d31cb274ddf4bd40db4f1eac6504421c2214f1bb3c8f92584a7914646156462d642190e8495125e4a91,0x4b9928042192de48d91f8461e84627445191855918b895c08299da083d4845cf51ea73d42a9d3b2acf5036b3d3b5f1f504441d3c6f4f4f28a9cb9116842812a448e91ee47b11ea540394f500dd5c8d92384a7915646500db5c741,0x4996e974c41b5c994b274c4ac9c55112645994ed2c9d3b26d71224501156453913c4ba12ea4b8944080bb420b992da4202e50815b4313bcacf3d42a9d3bed1f3d434bca0923c42814f1bd3c2294effa3cb711fd46,0x14effa3d3c6cd706a4a010844bb915cc62ec47f518ba93564613c4ba12e249d11e846146461f846156466c08041c245f917a5363b271aeec9d364c971af325c6c117045a91a64ba92e24bb13808a808,0x11ec5403757500db5c7511fc46d00b9456da80bb44131a8cf213dabc92112a4404c838ac7c9a03137bb07496a55c341497aabc403b1182be6e2244a5c282f1104f04a1d324cd74efb47d326f2f28241c909653c6d57,0x531df1f4c6b33c6a8aaf1aa1abc851d271aa24bc4c15825641d10705364d174ca04bd361ad74c93b5d37a68f0dc539414f4ec9d5cb414ec9b5ce01a11b0492915e4571183192b2462c2460ee47b9500e53d4038cf1d647a92ce47991644701,0x5364d170815b4af058aef6857d2bbca14200811ba35d25a8d74dfc21d37de874df321d37ba870de4472b2f497acbc3b1281804441090407e3c30140af9b8ae4585790c082c84bc94e6223d3616d71ae4bd1,0x12bb9215c46139414f2791cbd3940cf279b25cb191c646b94d9325cbe92f8534d8cf4d932bca83187a318bd91ce47012ce47b11e65403757500db5c319a01d44ac91857118b09187f1187211b05f02e515b6a031361757,0x47f116ce22cdde16cda0cc46137ba87496a35c379497acbc3b1101815e4a5c28af9b88911020c4621847514f79a3d4036d74f6c53d40375722447b11c05364d174d86b5d3cb6874f1bb3c2390864bf1440b9456d2bbca2ca32,0x14f1b55d3392cf4f1b35cc090744c010f241a915e4819212462a0462b448110fa68134d8cf2f842115c15b6b02ed2ca2e15e43851fc4b1b18ada08a5c28af9b8b09f9d2f4f94d3c9fb2974fa223c3f92c246056d,0x14f9533d33d88f4fa243d33c71f4f1b55d3392cf4f1b35c90130247b918a3918ad120443e90c64a7918299189110f2457920642112544b092f05c056dac0bb4b28b87f12c6c62b6822be6a64244c9335d33d88f4ca0c9d33c71f,0x12fc4259480b9456d0bb4aef288452bbda14745790e14b4928a01111827006bdf274d3633c6b96d7a04fa621d3ee0874fb3a1d3ebc874faaa1ca8118ac116e4f02e50bb45790e14b3849806131e1174c7729d31aad7,0x4c093044ad10fa4028134d8cf2f8421121642594415b6b02ed21145790e145b368b1b18b33c87f12be6e2ca0004d3633cc112f84c1930853e514f20e4b114ec9b5c7b11ea47992d25403757,0x12114aee48aef68af058813de7274f1b55d3db0d74f1b35cc0921a4ad10fa48390c64c1930c421121642593c15b6b02ed21145790e145b368b1b1992d0b33c87f1304f79c9d3c6d5721a53db0d74f1b35c839,0x10b9456d0bb4b28b87f5144f1b55d3c6cd74f79c9d3de68f21a53db14f21c489130e53daf5721853daed729e4620c4621045610f24751500db5cc294d98a9d365f174d85d5d36272f0844bf10964bf90a05d02e515b42ed2bbca,0x11fc45b388b377ad0571204d98a9d361ad74d97c5cc414d85d5cbf90a047013124259280b9456d0bb4aef288452bb92184f79c3d3c6d574f6cb3d3c6cd74f79a3c86120c461d454036d74f6c53d40375722447b10844bf13c,0x125043e91b246b13144b091c04591312428109642112fc4bc1940b9456d0bb4aef288451438604bce182a705a415907443e10f643d14ca04bcc094ca0a9d3c6ecf08e421906a4f056dac2ca32,0x6a02e515b42ed2104413bcccf2749abc9d90464402ed0cd459e38b220be05131dca74f9533d31f4874fa243cc394f1b55d3daf574f1b35c9014f6bb5cc090a64621043c915e53b26d74d85d5d3b27573164849187b918a3918ad1,0x1280537048f4f0521d34d6d79831a536ef1f4effc7d36b8cf4ef233c919eaf247149c9d292f4d424bd3de68f4f6bd5c8614f6bb5cab91883118a2926248411f047691d854038cf21c53db14f500e53c577187f718a6128448791fa47b9048760bf1,0x4c59212462b443e931e53c6ecf08e42192015b6b0b28c87f10e145711878684824c2abd0c8aaf1aa2abc93092f43224bc6a892f807058e84d424bd34d6d798400e145710cc7f040af918a51,0x10424101f8f02bc4ae92b84ad9c84fa223d3619574f94d3c7094de4c5d377d2f2225364e974de4a5d3db14f1a845b10ba53de68f15e48611b253792af0c460056dac2114afbb8b3988b1b18331fc2b9166428,0x14fa621c83118ac11c442a132253792af4d3633c311a00b243a11ce4b012c24a2b193b26d74ec9d5cc81200c60a04bf11644c490964c711eac62f07e02e515b42ed0bc4331fc181af849c6bce9718445c9,0x42e515b42ed0bc4331142564a5c955d570a2720a6904443990e443890e053793175035b5cbc94de4a5d40e917080c643012a247311ca47a11e649e7e97500e53d4037572791cbd40d8d7500e33d4036d74f9453ca711da4751,0x49e472f4ce435d3e514f4cf1c5d3e98874ce4b5cac11fe47111ce48292c0457b188031912b07f10bc433516e580603c915e4c092a0462b443e932453b26d74ec9d5cc81200c60a04bf11644c490964c7144,0x14ca0c9c8894f6bb5d3618d74c9335d3de70f21046a106253db2cf15e486132853de7274f1b55d3db0d74f1b35cc994ec9b5d3b275732048031857b182112164bf10a04591312425931c6a02e515b42ed0bc440729279fa5c809,0x4b0931242591aa53616d732a4c6131c5602e515b42ed0cc44134d8cf322680acb184056dac2114afbb8b3989903312c6c6fc24002f246c93065361ad720e5364f1721a41d11c253daf57,0x12b2460cd45b92ce222b1b2142b632f8244d8635d364f174cf623d361ad720846c9180cd45b92bc1e6c2bb8ab42b6320e17f090c092b443e932c43c915e53b26d74ec9d5cc812b2c62fc42810e84591,0x53db0d74f1bb3d3c6cd732e486120646a94d85b5cca92cc4b0925445913124c610a0425931c421108648592fc7b02e515b42ed0c4c7845d31dca74c6ab5c9014f9533d33d88f1ee4628e462b448112f04b02ed,0x45b9fc0c4f9533caf94d92abcaf919364f172ca53618d74e6323d33d88f33048211b24cc94cf1c7c83921a53daf574f6bb5ca79182991891121046a115e45711c253b26d722253b27574f79c9d39790f4fa243d3de70f08e53c6d574f6cb3d3392cf,0x533c4a72004573183f12a0462004620a49fb3170fe49fb0af0fa4cd9504441ca91500ba45b92b5ea1fc57051e1a1209308af43222bc6a88af24c2cbd0c8b2f1aa2cbe01c163a1350b2f4d35b5e60a8319102e9,0x4cd94f1b55c2594f1b35c57318cd10844bf1940b9456d21143133c7174ce435d33c4a727f125c7f10f24ce127ecc5c8290fe4573183f127ec2bc3e93364f02e916e4ad7a87f1100f04a7927f125d4122874ce435d33c717,0x11fa47b9d833c4a8318b0318cd1800b9456d084ce435d31f28f4cf1c5d31e11f20c495928647d91f453c010f2471cbd3bfe9f4c77a7d33c4a7247129c98924247f11f04751500db5d4037571ec4ce92024849189d92524941,0x12b04f02e50bb4845602ce121415e4571187f11830b1b1aa02138eb0f4d35d5d38a4cf4e3a23d34d6d7226660a494dbba7d36bd4f2470cbc91c52f2471cbc91c4a72ae4628a47c11da4761500e33d38a14f500e53ca6122a48a1,0x10864d014ec9b5d3b4b2716653c6f4f0a047f518cf9a0a00b942ed2117f1805134d94f1aa7c9f814040ae4583dc288490c17e47091aeec9d363b271ae5b5d3616d74fb821d3ece874faf21d3eaa874fa621ccf916e46a9,0x53c6f4f0a047f518cf9740b942ed2117f0413c00874efb47c9a94f0421c3014d85b5d3792974d8ec9d377f2f1c243a93444a21157c62c44b014f9453cd091aa2abc9911aa4c051d193c6cd708453c8f2f09643114d3633d3cb687,0x134853c6cd70844d014ec9b5d3b4b274f23cbc5990964cf9980b942ed2114303f97274d3653c149e00ea5377f2f4de4a5c3f82a70ba412915e4d194d3633c311a04f1b35c2114f23cbc2594f2da1c21934053b26d74ed2c9c599,0x571902f5142564a5c2b10aa43055a98331a80c4c93d5c1d10fe5c9c84f1814920c533b3274ce3b5d3c10874efb47ca21157c60fe0a9cb112c053282a726247f104a53e750f06a45794fa223d3c008f212462a0462b449d9,0x45291484ea6e97265ba5ca91188c114e48057c3884c3971902f16c0524708c915245413aa025c99809749b9b5c8b114444e112453106d74c4ac9c49949c2c9c4f92652c9c5513a92c9c8d134a4cf9540b942ed,0x149c2c9c4f92652c9c5513a92c9c8d134a4cf93c0b942ed182465d5c641819b4cbc66cea712044711813a525a95749cba5d25eaaf13c420d413029a0e15f0e2130e182465d5c640bc5b0908b9,0x681e02e50bb7f0331104f0021c9d14efb47c2894ef233c6ba6af2564a5c99116e42a13544a09255fcbc2d91aeec9c5e934a4cf9480b942ed0cc460919757060852e9712c44a93524d392142c9c4b9,0x4d390444acf18d29200b942ed2b8ce5c64144f0023ca014efb47c2914ef233c919eaf2564a5c831189891f042993564d314d4cc1d34d7574d3633d350aaf2b2c6d82824957f2f0b6491b3271f84cf90444acf18d2998,0x4a092ae5326f2f0724498f2f07c46bbb2717a4d2933e680d61740b942edfc5c102ac462744ab14f04a1d347a8f4c9335c1a91c2b366fc0cd572b1b0b21e8ade6ad090d514d4cc1d34d94fa8,0x4d814c0b942ed5c0c21847f11883118d794f6cb3cd614f6cd3c88134a4835187f518cf9300b942edfc0c4ef2b3c498caf26a41e135c534551f4efb47d3430cf4ef233c6ba6af15c457118a9926445b915a4d69,0x136253bed1f4f0023d3db2cf2184ac918a81189d936053db34f246cc9ca0922047e134a4835187f518cf9580b942ed0813a5272e9714644f1265ba5cd4134e5270b2713e4994b271544ea4b272344d2933e45312a04620046,0x14ddfcbc3a9344534d8cf29a53bfe8f1aa22be807a918ac926849990be4e03090845375ecf4f1b35d375f4f4f23cbc3b9096451d1829d187f518cf91e8c615cc62a0c63644bc1a40b94b50088450c4ef233c919eaf26247c1,0x4851ca74c9433c4b112a41912a0c6200ba44c9986092b37268144efb47d3bcacf4effa3c957caf26849990aa4d912824957f2f0b64cf9300b94841a80c2884a812c0540d7574f9d43d3bed1f5035b5d3e52cf4ef2b3d377caf,0x53c6f4f08a42193684d99503f49d40d8d729c4d911fd4633e7202e55c64fc101a046291884944c97437325c68918e49f927c49e92784b02e95c261ce153ce64fc6c2c83a20214cc5c8530af,0x10c4ef2b3c498caf26a41e135c534551f4d19a3d3bed1f2aa53bfe8f2604db136a532971f4d35d5d3508af9815cc6d82824ab94c9bcbc1c91263cbc1f1436ec9c679250ec9c6910764b0f181b906c44c90984acf1826909c4279,0x4a0907c41c9366540fd27503635ca7133e47a31857318d91780b957021347a8f4d1547d324cd74d19a3c1a92aa484918a3918aa136e457318d912ae5326f2f0724da1366540fd27503635ca7133e5502e55c64,0x14c9335c994b2f49c2cbd326f2f15444f907242594f23cbd3c6cd714244d90804189372457318d9133e5602e5044ef2b3c498caf26a41e135c534551f4efb47d3430cf4ef233c5712a0462a6499115a4dc13684498f2f4c9bcbcab9,0x457937461171908450c11c446119aaa9d1ceaa719afc9d1cff2711e44691285313f274c4aa9c4913744d171905b96c101fcc63744203310420cc63744202e90413c453949cc25c997097,0x137c4dd16015b57190ae33aa05134d6d74c7d21e6131e11f2004625642d10b04959327255fabd31cc9f24a42a924e41a90605326eaf4ca0c9d350b2f0747a04c12147c9c850aa715e4624844a937a53b295716653b4aa7,0x16cb41c4d1f27cab12aa4ab118829185193f2b03816c2b7aab410202569a9d34d8cf256945f213109574c4aa9c49128c536dc9f4daed3c957d2f2564c9c957eaf28e42b10aa42d90b8449929641112b3c6,0x460af918a51280537048f4ef333d36ef1f4effc7d36dc8f4efb23ca412744e012844a614d35b5d3506af4d424bf6261347b0f4c4255d312aa712453de70f4f6cb3c86121e44992ae4df13764de13746117193f2b0571,0x4df13744de137663056d5c64fc10126d45c49b6af1263abc1e90784e094c4255d312aa712441f112653de70f4f6cb3c86121e534d6d74d424bf60df1983744dd93785717193f2b05716c,0x4ab91264df137458056d5c640c214c45d32514f214cabc850aa74ca5a7c4b112a4191384534d6d74d424bd3dfb074f6bd5d3db2cf4f74a5c86121641b137e68260851d812e488121c47f718577181d92c3c62b3c6,0x41d1e8256460117845d11af3c9d3c6d5709653c8eaf0844dd15c5c2b1aeac0f9d22b8c221146180606a9d2f497b4bc6a58d7496a35d34c6874d2d21d34a2874d2421d347b0f4c4255d312aa737a4491200462a850000e19,0x126c49a94efb27d3bcb4f04446bcf271aee4bcacf18a0917c45e90b641c938a682606bbaa72a04615c46264491916e42a13884dd19415b5702131e11f4c7d23d31cc9f24c493906a41814c9babd34d6d74ca0c9d350b2f,0x53dd297246ca5d3c8eaf1fc4621248411f247c10804e313784dd16015b4104310744527f274ca0c9d326eaf0624526aaf1024dd1245816e42095a6a74d3633c95a517c84c9355c957eaf4c9babc2b906a49c927049b9,0x4102b90aa41e105c415104e4131255fabc498eaf241babce16eaf0fdbabc957f2f1263cbc906f2f385bcbc3f6f2f0b641f105e41610504dd139058084104247149d3daf571fa4871094425909253c6f4f4f1b55ce394f1bb3c219,0x10c000844e7108ac044ed2a9cdd139a430b1b08113c8eaf3744e610c2c99a044ed2cbce41396430b1c48113c8f2f3904e510c2c9e2041664e49082c75a040964e49082ca2a,0x4d0139e4e81]

theorem ok28 : run pk28 cert28 = true := by decide +kernel

def pk29 : List (Nat × Nat) := [(0,8),(1,7),(2,6),(3,5),(0,1),(2,5),(3,7),(4,8)]

theorem hpk29 : ∀ x, pre pk29 x = startAt 29 x := fun _ => rfl

def cert29 : List Nat := [0x48e1082b20e9eb30f820626688e1082b24ebeb38f820626a88a1082b0a15cac283708057415505346243841074bd77003e0824d4950882107a3af7003e0825422238421074a5741d28dc2019d2539608,0x1352b0dc2078c79e020fd2bd7c103e0824d48f68820fd83a7c103e0823d9a238420fd28573f4a0dc2015505348f43830ac2dd7ace3e082614626a820ac97a7ace3e08189a224c420ac83afacc3e08189a2,0x4d4ac57352b0dc201ed1e31e0835458bcd4ac37081e31e066420d4a857352a0dc2015d055414d1e30e10354505cd4ac37352a0dc3078c381510835448bcd4ac37081e31e042420d5102f352b0dc2078c7b0020d50e2f,0x1082970a297560f643125ac57496b0dc20a5c781125aa4f496a8dc2014d2971208496a15d25a837080534a5c382126020f496a8dc20a5c2814908497a0bd25a837082970e20083540e9f550f82078e688e108,0x42125a9d7e963e082394a5e6821260397e963e08297a22979a23843125efafe963e082979a22442125edafe963e082979a21242125ebafe963e082979a20042125e9afe963e082979a1ee421261497c0,0x11b6160c301a15cc0683708057415505346d83840c0c217301a8dcc068370c1b60e052420c0c02f301a8dc206d85810108302f8bcc06a37081b616b808302f0bcc06a37081b6167008302e8bcc06a37081b61628,0x105549a86831116a57445a8dc2019d26a1608445a15d11683708055414d26a0e0c447085d116a37445a0dc309a838149083030e9ff70f8206da688e108302bebff68f8206da6889108301a95cc06a3708069419d,0x121016066420e8e8573a3a0dc2015d055414d2100e10445af3c11203f0823949aa982111d78f04480fc209aab893108445a75c111e3f0823b48e526a9a0c446bebc111e3f0826a9a224421116c4f445b0dc2019d,0x41b403f0825f6625f562264310cc60f43170dc2097b4819908431613d0c583708fc25eca083a4bebc12623f082109a224420e92daf04988fc2084268849083a4aebc12623f082109a200420e956173a3b0dce8ea370c,0x4ae54821350baf07710fc20ae548841084d4727c1d1082b8ce2b9120ce43134d84f4d360dc23f0ae3282134d6574d358dc23f0ae3182134d44f4d350dc20ae2e8110c5bcf06d00fc208e5227497d98310cb19f,0x49d74841167857459e0dc2015505349d5383116d217459e8dd1678370c2754e052421167657459d8dc2010d0417f09d5184134d9cf07718fc208952b95e084d4ce1c1dc63f082b95e23842134d7d707710fc20895,0x42132961f4c940dd324e370c2b32af8084ca581d324e37082b322f8084c9315d324c3708b4ac2b31e0c4ca007d324e374c928dc30acc898021326e2f4c930dc20acc7960211677d709570fc208a52274895,0x48952b3b2084ca567c32063f082b3be2b3ae2124313283a70c810fc20acea8841084c9413d32503708fcb42b32a0c4c9393d324e3708ac2b322084cae81d324e37082b32204242132a8074c938dc20acc88101,0x13adc0dc2015d055414d215ae103af285ceb72373adc0dc30856b8149083adb15ceb6c3708ccc4bcb4ac2159e183ae38bceb6c37082159e58084c9473c32063f08225484d2b3be0c4c93f5c32043f08,0x12c9ae044f2d81d3c6e37082c9a2f8084f1b15d3c6c3708ac2c99e084f238bd3c6c37082c99e58083adbf5c3ae03f0822b48a5227489521632143adb75c3ade3f08219485d215484d2114858a860eb7057,0x14dd795d375e3708fc2be66084f1bf3c3c243f082114b28d8213c6dd70f088fc208452ca2a084f2d45c2f1082c9e22ca2e1704313c70d70b8420b27d8113cb4970b8420b2668b27983390c4f1c15d3c703708,0x4305396021375fcf11910fc208452bef6084df2e1c46443f082bef622842137b98711910fc20afbd8899084de9e3c46443f082befe22442137a78711910fc20afbd8891084dd813d37603708fcb42be6a0c,0x47b27a715358fc2046fa88e1081ed385c7ad2371eb40dc3046db81e9081ec389c7ac6370811b5e68083d13f5c52f03f0824d48a7c820f46a273d118dc208a539602052bba714940fc20307c893108149a89c52463708,0x14c5881d310837082b04ab8084c5407d310c374c420dc30ac16ac0213106574c418dc21b19170ac1184066e7a715d78fc203bba88e10819c305c66923719a38dc303b9981a10819b389c668637080ee5e6808,0x12b0ee104c4fe9c5a843f082b0da210421310a4f4c428dc22b190ac1483131521f4c430dd310a370c2b05af8084c4213d310837085c2b04a084c6181d310837082b04ac8084c5d01d310837082b04ac008,0x118437807d0d9c3743660dc309866ac02126edcf17e58fc20895213480529a6e1049d681d26ee3708299e206642127320749ba8dc20a674be02126e84f49ba0dc2170a672821310dcf16a18fc208952134805,0x1082bc2e224421361c4f4d870dc23f2d1b0aee684136184f4d860dc2170aee282136601f4d870dd3618370c2bb9ab008437de3c6c3e3f08262362384210da04f43680dc2019d055410dc47c261aa,0x10c278a61ec42117b54f1184209e2281117b4cf1124209e10811182a0f45f00dc209e0881990845f683d17b8370827802580845ed13d17b43708277fa044d86f3c6ec43f0821147fd2bc260c4d98e3c6ec43f,0x7f2d1b0b04e84133db8f20c10fc20ada38891084cf687d3394374ce48dc30ad7ebe021406f871e388fc20b4a7884108500e13d403837085c2d20a0845fb67c765c3f08278a6278961fe43117eb9f11a4765c3f,0x1084e2873c97423f081fd4b06f821391f8725d08fc20b06f8861084e4361c97423f082c1be21642138fb8725d08fc20b06f8851084e3a61c97423f082c1be21242138d78f25d08fc20b0718841084e2913d38a43708,0x48e10838c583ce29a37082020a07a420e2da1f38a50dce292370c201faf8082b71ebcaccc3f0818c72238420ad6c572b5b0dc2015d055414d18bde102b6709cad66370818bd660082b6289cad66370818bce58,0x1475c13d1d7037080534105bc742c284ca18477601d1d6c3708284ba0424211dc607475b0dc20a12e810108476d07d1d6e37475b0dc30a130be0211db21f475b8dd1d6a370c284c2b00838bbe3cd2c23f0820296,0x14ef30dd3bca370c2c83aa8083fd069cff0c3f08241c2210420ff0e573fc38dc2015505349051830ff2c273fc20dc20904d960211d6fcf3ddd8fc2089521348051ef4a1558511dc98f3ddd8fc20a15788e108,0x534a0074d0d0dc20add68109084d1f07d3436374d0d0dc30add8be021185dcf46170fc208451ff47b527a0e10462463d185a3f0827a0e21042118cc0f46188dc209e628199084f0063d06a23f082c8ce2104213c001f,0x421398c274e510dc20b0a9be021398c0f4e518dc20b0a6be021398a274e508dc20b0a9ac0213988274e500dc20b0a99a02134698749408fc20adf98841084d0d93d34363708fcb46c242b76214,0x539403f082c32e1fe42139658f4e500fc20b0c987f1084e5961d39403f082c31e1fc42139c4074e518dc20b0a88159084e6c81d394637082c2a205442139a0074e518dc20b0a88149084e5115d39443708fc2c29e,0x43294d3633d37614f368c64deea1c70ae338af9b85c518346590f44613945cf4e510fc208451ff47b52c32e104e6363d39443f082c33622442139798f4e508fc20b0cb8841084e5073d39403f081e94b0c782139778f,0x14d3633d37614f4de9a9c629188525a957497bcbd25ed2f0784311342c2a2fc2be6e2979e29752144dd833cac6eaf2b1b2bcac832738583f60c9cfd28d74df321d20605e117445d9382c2a22be6e19643d52beb2140825353307,0x1984980a9d25ab57f0f8b0174500b0a88a5e6878c68609104dd853d11ad2f0ca416907e534d7574de9c3d37ba874470a5d34d6d7496a35d25eeafb005445d9174500b0a88ae3089a848afbc8af9b8a5d58602094d4cc1c329,0x14d9dc1c43907e534d7574d35b5cac6eaf241890a2b8c22bb9e0f5460d19646255870fd29572b2549cfd6eaf2b1babd20605e117445d9242c2a223d9e1974626b838114354525cfd28d7353bcbcfd6f2f488017845d950,0x1477227c119044410904051d714f3030a5cde518c0af2f4d4cc1d34d94f2b1fcbcac7d2f2b1ecbc53908041413004a4ac82a71817845d1176590b0a88a13183d12b916238453c3e020a5e88a5e6820ac28d74da6a1d368887,0x1496a55c671497babcfd6eaf2b1babec1202211813a45e117445d909a740b0a8bf010dac0e045160e0fd83272b20c9c40625488f5486590c08244394d4cc1d367707102bbe62b916196430531,0x12bb9e10459dd5cadc52745afa5cadb29708444e114843d1476d27d31529f14443a109c42294ca5a7cb2d18811d6f4f4c9453d310d4f3f4a55c6493f5a4bcfd6f2f3f5b4bcac6b2f2c9c613c540a02910f84541f8e8e0d8d0,0x44210c646894d4cc1c66936946481817845d117641d9402c2a2fc26a122b91619645063118e41d9f80804321082470b0a8bf09a848ae578af9b850fd28d74da221d3676870c23d0a2bbe223d56,0x40016117644091445c0b0a8810d0674ae45865db01824704017941d2d5d116d4f4475c3d116ccf41d2b5d11d68fc8445ad3d25ef2f0607e102d18e0a5c2894e489a87865d18248e51819c46511a05367687,0x14d35d5c6a11086c015117645d1056530b0a8810d0674ae428ae45865db01c438227d0e0b0f1045074b57686041d2b5cd5149737ec63f4a35cd4ef2f3f5bcbc6611066614020699b0488017845d1,0x107840015905845d9b42c2a2fc043419d0e145066e6970e2438104c44a13030a5d38fe871c1b60afc0676d06d9583ba98b06083d1204d8753d11ab2f446b4bd3676874470a5d25a8d7496a55c43905a7a01f9,0x11ece25c3710da6404a1354525d3910873f4a35c6b14e3ac3c4a90d0537a70f4dd833cfd6caf19b4cbc7b132f302bcbcd4ef2f3f5bcbc3910de414198501a6534d94f1a243191aa46914d3633d34d6d7b0488004a45e117441d9,0x1084425908a532969f204c9453c6493f5bcbcfd6d2f4de9a3cb2719402910c642714f0521fe3a380b0918561496a55c67119e525eeaf3f5babcac6eafb0480884605e117445d9a82c2a2fc043438110,0x1102c2a22b90a1e31a2979a1019c46511a044210c646314980c3c66936946481817845d9076525a8d7b0496ab3ee05d14c2c2a2fc2b9160f54659140d045694dd7d3d3bcd4f45aa4bd16ab2f45a9cbd16be97,0x41f94d35d5cd3f0ae4283d1210521834506210c64e92d2f06a44213a50a5c2094d9da1c6c94d4cc1c6693694606245e117445d94d3633c1e106446b91b0550b0a8bf010d19644134d75707e4641e8,0x1432ca7ce94297462e23d25a8d7496a55c6d91b4457106e4191881ae534d8cf4d35b5d0c58cf1b06c018917845d117641b107641e1982c2a2fc0434304210c653676874deea1d361d4f4dd853ce92d2f3a4acbc4390ca41a9,0x1432ca7c1b91bc4de518da51880b0a8897b386090f4497d588e5181a64161001766c05d1369461c2c2a218248e50674405110c646614deea1c1c94de9c3c1c10d050c5b4f15e50c9f0f37946462943c6e1,0x518a50f4e3ac3c57912a43414de9c3d3760cf0c6451119b4cbcc0af2f198439105046f94327c3cd5b1934d8cf431633d25a8d7497babd25ef2f1906c012917845d117641b10785c06e98c2c2a2fc1824301c907050c5b4f,0x12c2a2fc0e04313676871085361d4f0c6511ab2f446b4bc6894470a5c159064443905a4e9429707e534d94f1b8534d7574d3633d34d6d7368c6054418917845d117641d90784701702c2a2fc0f4430571462e23c6b1,0x45d1382c2a2fc081444271476d27d32969f475bd3d32514f3f5a4bcfd6d2f2b1acbd40a02911507e3a383634125a95719c4fd6eaf2b1babd20605e1176426114a46e91c0525a8d71c26c05d188,0x14c9453cfd6f2f3f5b4bd40291f8e8e0496a55c6714ca5a7d25eeaf3f5babcac6eafb0481817845d1176424909447195c2c2a20e042125a9571b246d14d3633d34d6d71c4525a8d71c25c06e907841d9b0,0x48952b0ea2b3ba23d9e18c76227465d18348f54931074b5738c0c3d074ad738c027cdfb18501003f4a35e4220fd6f2f1905205d913e471908501427e12602a7496ad5c659b0174590b0a88a5e686090c,0x10c04ff0b574f1b55cadc3273ae8c9c2c13fd4a5cadb0973aed25d0471854913642a140200f043b90ec43a92b2549d31509f2b1b2bd3250cf4c4353cae51932514f3f5acbcfd29573f5b4bde09050862428856a862f68accb8ac17ab2d0b2788385,0x47294980c3d2602a7496ad5cb271850913c66140202910f84659f8e8e0d8b048154462002b113a45e117445d909443c913e4ac918849187191c8720b0a88b2788a5e6830559,0x1497b4bd25ef2f1ce590b0a88b2788a5d486255840ac28d74d0021d3412874cfba1c605e117445d91244719282c2a2189562b6420c38c0c3d074b5738c027d074ad71404024220d51497353b4bd32514f37ec64c9433cfd28d73f5b2bc731,0x5a0b0a88b2788a5d4830fd28d74d0021d33ee874817645d11244719202c2a223d562b6420c4f1b55c3014ca0c3cb0f182814c93d5c2910a244994cfbc1c7414c9453d3250cf2b1b2bc605e117445d909447191c8525a957,0x412914647192b20a9c605e117445d9802c2a22c9ee0f44609104f1b55c3014ca0c3cb0f182814c93d5c2910a244994cfbc1c7514c9453d3250cf3f5b2bc6711d2525ef2f497b4bd25a9574817645d109447191c84739,0x12b3761834895144c9453c2914d1ec3cb0f185a1142b7ae2b376183489521045053104641110424101477227cc0c297475c53cc0af2f2b1fcbcac7d2f2b1ecbc5390504c06f115c518b88f462943c5790c253cb7073694637946,0x10b642511c641890546c05e117645d18c2c2da2c2a20806441593a50a5d11c2973a4acbd11ab2f1826a0a2100a0f449aa7884278579180a042914ca0c3d32514f4f1b55c2f90c047694c93d5c289282c9e22b7ae,0x150f8a8497bcbd25a8cf3694640b46380f543dd0f94609297521416843014d1ec3c2f94ce553c77912641a905a47711d853250cf4cfba1cd5b19349087496a35c7591c853c6cd74f1bb3c2d14e5e23cac9185b91624491,0x10c4475c3d074b57445b33d074ad74475a3c41116b4f37fc606041710505116957302bcbc16100445a35cc068d741e4642e460524121b0496a35c78940b4636946680f543dd0f94609107848352a35cfd28d7353bcbcfd295798,0x10c645b117245c13c2c3222c31a2c2a62c2e6100486c0c068d7496a35cc0ad2f497b4bd37614f0ca4139f808242014d3653c7914dd833d34d8cf07843194e62a3d398c8f4e7121d39b2874e6821c5c116c4781682c2ea2c2e22c2da,0x13004a45191c64de518da518ac82a7496a35d25ef2f1ca6c0605e117445d9742c2a218248e10c1e847991e0430b0c88b0c68b0ba8b0b684034112a5375f4f4e28d3d37a68f4e3aa3d3944d74e5dc3d39790f12845a9,0x14605a3d27468f3a50a5c57111643f906446f11ec53c6ecf1d8525a8d7497bcbc729b006245e117445d90b643f11c6680b0a886090814c4119044410904051dc89f3030a5d1d714f302bcbcac7f2f2b1f4bcac7b2f14e4141,0x511c2973a4b4bd11ad2f4ce553c77912641a905a415106245e117445d91ee533ee871244719502c2a20f448910c114517b6cf0fa517b74f49c7a7c47949ccc7c581100457911c41a90684199462943d18030f3a4bcbd18b88f,0x14f1b35c759496a35c7c91ee42410b4484918ac91ac0719174560b0a88113282a74f1b35d324f571dc42891f053250cf356c64d2421c72109445890b442412b246212461c647b9482c2a20f44201910564e94297,0x4104a11fa47e11f6440b04e8104311fa47e11f6440aee68105c11f4423e0105b11f4422c0105a91f4421a0106711d447414cfbc1d25a9571267a02894c93d5d3282a7,0x452a7273d2429c5290a70d6434910a536609f4d9dc1c7f1302bc2a0ce46590c17247e9082c29e0407847e9082b8ca0407647e9082b8c6040c647e91f8430af9a8102711fa47e10c2b32a,0x10486c125a8d7496a55c8293ae34bc2b913244c112e44b14e2853d38e88f07c534d7574d35b5fe020104e4439082534d94f4d3633c7911fc47f920648119415b45210f543dd0f943850ce4703610d44f4a727,0x115b45212c2ea140486c0c068d7496a35cc0ad2f497b4bd37614f4dd833c8310ca4139f808242014d3653d34d8cf1e4480920653056d14843d50f743e50e1461361d4f302b4bd36609f10a4299302acbcebb497301a35c2a9,0x4b0c88b0c68407914e7121d39b2874e6821d398d0f1f4460b0ca8609084e51d3d39890f4e62c3d398d0f2104ab51939434f4e5943cd5b19398a8f4e6323c7a11f44d0b0cc8b0ca8b0c88b0c683391420e539c4874e6ca1c7d1100e143d5,0x43294d3653d37614f4d3633d398b0f4deea1cda31939a08720648091f44c060d2c3220f443139434f20e539650f4e7121d39b2874e6821c7a94e62c3d37614f0ca41f94d35d5d3760cf212534d6d74e6323c7a121447d12024811542c3322c32a,0x4d4ed2f3f5b4be6143e125ed2f497babea08694d1ec3d39b2874e7121c7d1440f54b0ba83812b7e22758e170460211164516be974d1f27cb21182191666c2807e91f647e1300e049d638adea8a5c3840209,0x121c540394f20d4645aa4bc2914e28d3cb0f185a112a44890f6427908a43410ce43310c85375f4f4e5e43d37a68f4e3aa3c84b18acb19398c8f21847d920048091fe47d1a41834b0c88b0ba8381107848352a35cfd6eaf,0x14e7121d39b28721847f11fe480920448191f462060d2c3222c1ba2c2ea100486c0c068d7496a35cc0ad2f497b4bc603d50f743e52979e1b69e1704614038cf4c4aa9c4810e6423108e5324cd74ca5a7d3109574c9355d32514f,0x539a107222486113445e9216485120248192085c0b0cc8b0ca8b0c88304294d9827c2c94d8753c2e92af464f23cbd38a14f4e3a23d3760cf4dd853c8810c044390ca4139f807c4209080534d7574d3653d34d6d74d3633c879,0x538fe874e3a43cb0d1882120247f92045a060d2c1ba17043088104e7a0305c10f543dd0f948911405251168d7b04df321d25a8d74dd853d116957496a55c32905a7e0209080534d94f4d3633d398ca74e62c3d39b307,0x48a11fc47f92024811601834b06e88910c4dd7d3d38d70f4de9a3d38ea8f20247f9182c1ba2bef20e04308714e6329d16a92f4e28d3c5a112a42290d043390cc5375f4f4de9a3d38ea8f4d35b5d34d75707e48994e48a1d391087,0x538d70f22a538ea8f2b2c607a534d6d74d3653d34d75708241f922c48a120448191fe47e11f663060d2c1ba0810a536609f0b25361d4f0ba4abd193c8f2f0c0538a14f07c538e88f4d35d5d3760cf4d35b5c8a94dd853c4390ca4321,0x537ba874d98c3d37a70f11045f90d046091fc4809302c32e1824208b913445f12244851142c3322c32a084c4aa9c399500e33c57118481500e53c24108c483519324cd74e28d3d3109574c9355c4a912243d909e4341,0x1044e51d5c8e9082c2ea0423048d9082c3320421448d9081824108d118245f90c2c32e0417c47a1134539455722e48c918047e7186191f44a07fd2114b0cb8307914da6a1d37cc87,0x14d35d5c8e1242491110004d35b5c811240430ae438101f923e420ae54811398ca720848f10c0e041061123a420891]

theorem ok29 : run pk29 cert29 = true := by decide +kernel

end TheoNine

theorem Bounds.d9_batch_5 : Bounds.d9_batch_5.Statement := by
  intro k hk hb m
  have hk2 : k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 := by omega
  rcases hk2 with rfl | rfl | rfl | rfl | rfl
  · exact TheoNine.none_of_run TheoNine.hpk25 TheoNine.ok25 m
  · exact TheoNine.none_of_run TheoNine.hpk26 TheoNine.ok26 m
  · exact TheoNine.none_of_run TheoNine.hpk27 TheoNine.ok27 m
  · exact TheoNine.none_of_run TheoNine.hpk28 TheoNine.ok28 m
  · exact TheoNine.none_of_run TheoNine.hpk29 TheoNine.ok29 m
