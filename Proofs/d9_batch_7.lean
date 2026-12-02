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

/-- `fb F l`: bit `l` of `F` is set (the literal `l` is known false). -/
def fb (F l : Nat) : Bool := Nat.beq (F / 2 ^ l % 2) 1

theorem fb_iff {F l : Nat} : fb F l = true ↔ F.testBit l = true := by
  simp [fb, Nat.testBit_eq_decide_div_mod_eq]

/-- The literals of `c` not known false. -/
noncomputable def live (F : Nat) (c : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun l _ ih => cond (fb F l) ih (l :: ih)) c

theorem live_cons (F : Nat) (l : Nat) (ls : List Nat) :
    live F (l :: ls) = cond (fb F l) (live F ls) (l :: live F ls) := rfl

def Inv (k : Nat) (m : Layers) (F : Nat) : Prop := ∀ l, F.testBit l = true → ¬ Lit k m l

theorem live_sat {k : Nat} {m : Layers} {F : Nat} (hF : Inv k m F) :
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

noncomputable def rup (db : Nat → List Nat) (hs : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => false)
    (fun h _ ih F => List.casesOn (motive := fun _ => Bool) (live F (db h)) true
      (fun u rest => List.casesOn (motive := fun _ => Bool) rest (ih (F ||| 2 ^ neg u))
        (fun _ _ => ih F))) hs

theorem rup_sound {k : Nat} {m : Layers} (db : Nat → List Nat) (hdb : ∀ h, Sat k m (db h)) :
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

noncomputable def mask (c : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun l _ ih => ih ||| 2 ^ l) c

theorem mask_mem : ∀ {c : List Nat} {l : Nat}, (mask c).testBit l = true → l ∈ c
  | [], l, h => by change (0 : Nat).testBit l = true at h; simp at h
  | x :: xs, l, h => by
    change (mask xs ||| 2 ^ x).testBit l = true at h
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
    rcases h with h | h
    · exact List.mem_cons_of_mem _ (mask_mem h)
    · subst h; simp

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
        (fun h s2 => rup (dbOf pk t) (split h s2).1 (mask (split n s1).1) &&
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

def pk35 : List (Nat × Nat) := [(0,8),(1,7),(2,6),(3,5),(0,5),(1,6),(2,7),(3,8)]

theorem hpk35 : ∀ x, pre pk35 x = startAt 35 x := fun _ => rfl

def cert35 : List Nat := [0x1b0084c93f5c32043f082254acec8213283af0c810fc20acec8841084ca0e9c32043f082b3aa210421324c574c930dc22d2b0acc7831326e2f4c930dc20acc796021326c2f4c930dc20acc7840209097a70c590fc2052ec889108242985c90523724130dc3052c7ae0211e11d70b3d8fc208e5286ba084795e9c2cf63f08286b22244211e0dd70b3c8fc208552134845286aa10478315d1e0c3708bcb4ac2861e1047a705d1e183747830dc30a187b40211e2c2f47830dc20a187840207c6ba70b158fc2047ae88e1081f15e9c2c543f0811eb22244207c67a70b158fc2047aa8851081f156bc2c543f0811eba2124207c55a70b150fc2047aa8849081f10e9c2c523f0811eaa2104207c0c571f030dc23533312f2d2b047878707c8a171f058dc7c0c370c11e1ec8081f1e05c7c14371f030dc304787b00207c2e2f1f030dc204787960207c2c2f1f030dc20478784020c577d709060fc208ad229489d22547074850c5bfa709068fc207074889108316aebc24183f081c1d2210420c5d217315e8dcc578370c1c14e052420c57657315d8dc201150434105fc1c14614316f85cc57837315d8dc307051be020c5aa2f315d8dc207051aa020c5ba2f315e0dc2070539a020c5a82f315d8dc2070519802134d9cf07718fc208952b95e084d35f5c1dc43f082254ae54821351d9fb807718fc30ae578849084d42ebc1dc43f082b95221042134d54fa8082b94a044d46c7e6020ae458ae5685790c4d3533de020ae40811351c9f78082b8ce2b9120ce43134d2cf70082b8fa044d46a7dc020ae338ae4482f10c4d3613d34d83708fc2b8ca084d3595d34d63708fc2b8c6084d3513d34d437082b8ba044d3493d34d237082b8b2044d4687d34d8374d348dc30ae329a02135082f4d358dc20ae3198020e41fa707208fc208154889108391085ce3dc3738f58dc3081318109084327e9c1b3e3f0825f522244210cd41743178dd0c56370c25ec6044420bb9fa7067e8fc206ad48891082ee76bc19fa3f081ab5a212420bbb0172ed68dcbb56370c1aac6040420bb882f2ed58dc206ab19802125a9d7e963e082394a5e682125a857496a0dc2014d2970e082da8ebd6f0f820680888e1082d9295cb64a3708069419d19f960c,0x430a0d4aa0211d561747350dd1cc6370c283468808473f09d1cc63708283566008473a89d1cc637082834e580847358bd1cc637082834608081ec9e9c54d63f0811bea2384207b25af15358fc2046fc8899081ec969c54d63f0811be22264207b13a715350fc2046f88891081ec469c54d43f0811bda2124207affa715348fc2046f68841081ed105c7ad2371eb18dc3046d1a00207b32171eb40dc7ac6370c11b4678081ebf09c7ac6370811b5660081eba89c7ac6370811b4e58081eb58bc7ac6370811b4608084dd7f3c46443f082114afbd821375dd711908fc2084d2114afba83137ed970d2446423f0c2beea21a42137db970d0446423f0c2beea21842137c9970ce446423f0c2beea21642137b7970cc446423f0c2beea2144213769570c8420afc78113767570c6420afc58113765570c4420afc38113763570c2420afc181137911f0c0420afab8afbc85710c4dda35c2f9082bed6044dd9b5c2f1082bece044dd935c2e9082bec6044dd8b5c2e1082bebe044dd6b3c2c1082be9a044dda15d376837082be8e044dd995d376637082be86044dd915d376437082be7e044dd895d376237082be76044dd813d37603708fcb42be6a0c4de489d375c37082be66a8084de485d375e374dd70dc30af97aa021375a4f4dd68dc20af948113c6fcf0f090fc208452ca36084f2de1c3c243f082ca362244213c6dd70f088fc208452ca2a084f2d45c291082c9e22ca2e1704313ca11f0a2420b27b8b28c85710c4f1c35c271082c9f6044f1ab3c259082c9da044f2827c259082c9a62c9ea0ba4313c9e9f090420b2698b27a82a10c4f1c15d3c7037082c9ae044f1b93d3c6e3708ac2c9a2084f1b15d3c6c3708ac2c99e084f1a93d3c6a37082c992044f2807d3c6e374f1a8dc30b268980213c8e2f4f1b0dc20b267960213c684f4f1a0dc20b2628112831cf0dc58fc208952134a74f831288b8f0dc58fc20a75188e1084a18ebc37143f0829d3221042128324f4a0c8dc2014d0416f0a72c841282c574a0b0dc22f2d2b0a72784128722f4a0c0dc20a72b9a0208677a70d9d0fc204d4c8891082198e9c36723f081352a210420862c57218b0dc23533312f2d2b04d27870867417218c0dc862c370c1349e,0x421403657500d8dc2170b481821406c17500e8dd4036370c2d206600850118bd403637082d20608084d8675c6ec23f0821348452bc1a0c4d8ee9c6ec23f082bc121fc421361a574d868dc23f0aee5821364e2f4d868dc20aee5aa0213616574d858dc21b19170aee1841364c274d858dc20aee598021364c174d868dd3616370c2bb8660084d898bd361637082bb8608084eca75c64a23f082114b1d68213b4baf19288fc20b1d687f1084ed2e9c64a23f082c7521fc4213b49af19288fc20b1d687a9084ec995d3b263708645c2c6c60c4edb85d3b2c374ec98dc30b1b19a0213b5c0f4eca8dc20b1b0980213b4a0f4eca0dc20b1b0960213b362f4ec98dc20b1b182020995fa719008fc2057d6884108266185c992e37264b0dc3057b781490826608bc992e370815ee6b808265b85c992c3726498dc3057b19a02099362f26498dc2057b182021271faf17e50fc20a69888410849c7e9c5f943f0829a5a21042126ec5749bb0dc2014d299de0849cb85d26ec3749b98dc30a6719a021271c2749b98dc20a6759802126f62f49b98dc20a671820208533a717bd0fc204c988891082147e9c5ef23f081325a210420852e17213b0dc84e6370c131c668084c42f5c5a843f082254ac388213109d716a08fc2084d2114ac36831313fa716a10fc20ac368841084c5825c4b1082b0422b08e0be431310e574c438dc20ac198113106574c418dc21b19170ac11841312a274c418dc20ac139602131162f4c418dc20ac11820208f09d716780fc2086d219485d215484d211452368708f3fa716788fc20523688410823d98bc8f0e3708148660524208f065723c18dc223211f1d1b1917052118808f601723c38dc8f06370c14846700823c58bc8f063708148460808473375c55763f082394a0fa8211ccbd7155d0fc2089d2254a0f88311d11a7155d8fc20a0f6884908473fe9c55743f08283da2104211d569710a420a0d08a0e383110c475125c42108283422838e0c24311d3297106420a0d08a0e383010c473515d1cd437082837e04473495d1cd237082837604473415d1cd037082836e04473313d1ccc3708fcb46c2835a10474981d1ccc37082835a0524211cca4f47328dc22b190a0d48311cfe1f47328dd1cc837,0x11647e0524209bd21726ec0dc9bae370c1646658084a64e9c88123f0829ff21fc4212974574a5d0dc2014d29f7e084a6485d2970374a5b8dc30a7d9960208771d721dc0fc2086d219485d215484d21144dfe87087a7af21dc8fc204e0088410821e9e9c87723f08137fa2104208793a721dc0fc204dfc87f10821ee8bc877437081377ef80821dc15c87703708d4ccc4bcb4ac1376e1c21ee09c877037081377eb00821ee05c87743721dc0dc304ddbac02087a62721dc0dc204dddaa02087b61721dd0dc876e370c13766680821e909c876e370813776600821e485c87703721db8dc304dd9960213391d720c08fc2084d2114ad9e83133b3af20c08fc20ad9e87f1084cece9c83023f082b6721fc4213390574ce40dc22d2b0ad7b831338e574ce38dc21b19170ad7984133c4274ce38dc20ad7d9802133b2274ce38dc20ad7b9602133b2174ce40dd338e370c2b5e658084ce78bd338e37082b5e608082471ebc82623f0814e8221042091c7a720988fc20539e884108248505c919a3724658dc30538181a108248085c91983724658dc305381819908247b8bc9196370814e0605242091ec2f24658dc205381810108247a85c91963724640dc30537bae02091c42724638dc20537d9802091b21724640dc918e370c14de6580847d4f5c7df43f082274895289820c47e1ebc7df43f08289822104211f87a71f7d0fc20a25e88410847d415d1f503708bcb4ac288ee1047f805d1f5c3747d40dc30a23bb40211f842747d38dc20a23d980211f721747d40dd1f4e370c288e658081f66ebc7d543f081218a2244207d9ba71f550fc2048608891081f6669c7d543f081217a2124207d87af1f548fc2048608841081f61e9c7d523f081217a2104207dce171f568dc7d50370c120eec8081f6f05c7d58371f540dc30483bb00207d86271f540dc20483daa0207d84271f538dc20483d980207d72271f538dc20483b960207d72171f540dc7d4e370c120e658081f578bc7d4e3708120e60808500e73c78e23f081fd4b4a7821406f871e388fc20b4a7884108500df5c78e03f081fd4b4a48214047af1e380fc20b4a487a108500e13d403837085c2d20a08502481d403837082d20ab808502001d403837082d20ab008501b81d403837082d20aa8,0x4de223f082cb962124213d458f37888fc20b2e78841084f5161cde223f082cb962104213d0dd737880fc207fd1fd4b2e28313d104f4f440dc22b19070b2c28413d58074f440dc20b2c2be0213d0e574f438dc22b0b2c18213d0c4f4f430dc2030b2be8213d421f4f440dd3d0c370c2cb0a60084f4295d3d0a37081c140c2caf6104cc469cd4023f082b50a1fc421330e174cbb8dd32ea370c2b47610084fe5f3cc9e23f081fd47ad2d1360c4ff7e1cc9e23f082d1362124213fcd8732788fc20b44d8841084fe969cc9e03f082d1221e84213f964f4fe58dc217050b4288314026074fe58dc20b428b40214014074fe58dc20b428b20214002074fe58dc20b428b00213ff0074fe58dc20b428ae0213fde074fe58dc20b428ac0213fcc074fe58dc20b428aa0213f944f4fe50dc2030b4268213fb81f4fe58dd3f94370c2d0a258084fe495d3f923708140c2d0960c4ff205d3f98374fe48dc30b4258602135c18f2ff10fc20aeb18891084d6669cbfc23f082baaa1fc42135be1f4d5e8dd3576370c2ba32b0084d6b0bd357837082ba2ea8084d5d13d357437080c2ba1a084d5c95d35723708241c140c2ba16142f0b69cbbf83f081acb2210420bc28172efe0dcbbf2370c1ac1618084ec1e1cb5a43f082c5fe22a4213af5872d690fc20b17f88a1084eb8e1cb5a43f082c5fe2264213ad1872d690fc20b17f8891084ea1f5cb5a23f082114b17c8213aa9a72d688fc20b17a87f1084eaf07d3a88374ea18dc30b15aaa0213abc074ea18dc20b158aa0213a844f4ea10dc2030b1568213a82574ea08dc20705030b1558413aca174ea28dd3a82370c2c55620084e35e3c97423f082c1c621042138d78725d08fc20b06f8841084e27f5c97403f0820147fd1fd4b06c84138a44f4e290dc23f2d1b0b04e84138fe074e290dc20b04e8149084e3589d38a037082c136a8084e3585d38a2374e280dc30b04baa021389e574e278dc21b19170b0498413db1cf23488fc207f52ccfe084f79e3c8d223f082cd062104213dafd723480fc207fd1fd4b33c8313db24f4f6c8dc22b190b31c8313dd2274f6b8dc20b31b960213dd2174f6c0dd3dae370c2cc66580826f4e9c8c803f08164f21fc4209c0e1726ed8dc9bb4370c,0x1500db5c5d10de4619500e53d4038cf2c24601146468408a815b42ed102be443910c4ae10f644992c243f91044b0918a2918ac918c022a014915a4404610f451d11271ec449d31095713045894eca55cb014ed2a9d312aa7473aa9c7aeaa70e043d9126454944080b84204590f043b9473fc9c7aff271411b922839216e4304910ec43a90da43610d6435123c255c7ac9574ddfcbc8f2aa71ebaa9d377eaf2bc549d1921518f8d18d0518a7d187f51838111a42c95c08a805243050c34569181f6125c9926d7265ba5c8f60971f5cc9c994b2723cac9c66115044892ba44412b843d911a449914846290fe46491044b0918a2918ac91848114e5a022a01490c1430d15a42e51c19c45c91f5cc9d363b271f6125d364c974ec9b5d3b4b271624549164462916c46493808a815a42e52114504c94c4ac9c45111253106d7473ac9d1d0e8f473f23c80ac108a0d58a0d785690b94a0e28613941cf4e500fc207a52c31e084e5963d39403f082c3261fc42139464f4e518dc23f2d1b090b0a885140fd8f46b80fc20b50187f108503f61d1ae03f082d3fe1fc42140d7d746b78fc207ad1e94b4fc83140da4f50368dc217050b4dc83141220750368dc20b4dcac021410e1750370dd40d8370c2d36e6008503f03d40da37082d36a5808504785d40de3750358dc30b4d9880213c018741a88fc20b2318841084ef275d06a03f081ff47f52c8ba0c4ef313d3bcc3708ac641c2c83a104ef293d3bca37085c142c8320c4ef215d3bc83708645c2c82e0c4ef195d3bc637081c140c2c826104c736bcfc823f082b2421fc42131b8274c698dc20ac6b8202131b8174c6a0dd31a6370c2b1a60808508773cf2603f081e94b5b38214265873c980fc20b5b38801085094e1cf2603f082d6ce1fe4214241873c980fc20b5b387f1085086f5cf25e3f081e94b5b0821426297280420b58c8b59f82a90c508fa5c9f9082d6322d67e0a643142225750888dc20b595811421e5750878dc20b591811421c4f50870dc2030b58e821421a5750868dc2030b58d8213d0fcf37888fc207f51eb4b2e58313d9f8737888fc20b2e58869084f6361cde223f082cb962184213d7b8737888fc20b2e58859084f5a61cde223f082cb962144213d5787,0x1104c42d5c4d11f15c9c84f181611d2533b3274ce3b5d313ea71f10a9c711128413115a4b994f1b35d3c8f2f0aa42612e453b26d74ed2c9c5895c15a42e50bb48450bd45134d94f2ee7c9f20c05c94d3633d363b27884d85b5cbb8aaf2a0461664813c6cd74f23cbc2a909853cb6874f1bd3c2b91fd4609a4b915c15a42e50bb48450bd5806050112a526e6d74c41b5d3fee874ff721d3fb91f4fe5b3d3beaa74efb45ca7949c2c9d312b2715dc614444c1256458916045714ed2c9d3bc8d74ec9b5ca6115a4a5915c4614a461fc461ea462424b712d66105690b942eda81027c4b59082d63a0427a4b59082d636042604b59082cafa042404b59082d09a042304b59082ba1a042184b59082c55a0411643c10ee51ccb571eb2d5d3cff074f3b41d3cdb074f3241d3cb707473f29c7afca70a04b510ae4619500e53cb4909a4b29500e33cb091804519183d90e05a020108491873116e533c6a74d93abd33c5174d9345d338ed74d85b5c2ab1931a6d74c6e25d31cb275036d3c7ab194110874f1bb3c2790a653b27574ec9b5c54916447092904a492aa4559182692ca457917047392944ac11845403757500db5c5d10ae4619500e53cb49500e33cb0918045191af0202ed0811843d14744c9c7b13274c42d5c4d10ac53c6f4f4c4f29d1cfca71ebf29c2812d047f5183810f6449909a4b294c0815a421272e974c41b5d270b274c4ac9c51113045894ed2c9d3b26d712644f11524b091424b393c0815a42ed0c4f04a1d324cd74efb47d326f2f2a041d90ae53c6f4f15cc64effa3c2812cc41d13564629a4559185191826929c4b291e8461f8461fd465c0815a41490c265ba5c8f06d723d825c994b2723cac9c54112245894ed2c9d3b26d711a4521152448114e443110e44412b844092c244012ca47a1184990f65a02056905242ed101f53b5c7d849749cba5c4b91f5cc9d270b274c4ac9c5091984511130444110e44312c44ae92b84b211044ac918b09186490fe43d912644f118a4a2918b097408a8081a07607d9727b04d85d5d34d8cf4d9345ca83187d84974d9329d364c972c645c118454037571644629500db5cb0917445b1192620ac9198022a056d0c4d9345d3616d74d86b5d39888f4de9a3d3977070ca53b27574ec9b5c54916445b10b64ac92c24628a4629a462b2462b6460915e45c11845403757,0x1302549d1921518f8d18d0518a7d187f51829d1851d18b592e26405690426649794f50a7d3d114f3004bf92f064bc9b122c4111c00aa53c6d574f1b35c2612fc53f93572504a39508753c573187a3194252872fa451d188351829d187f518b792e25e05690b9423e200c5a8af4d422bcc5a72f4d41cbc602e92b9561c1d614a4413f92d72f05a9c8e922a4402952d0de1ac6e181021e925c8793271d8479920448814e3525d3aa92f4e30c5d3aa6a74e302bc8594fe5b3c57118529187f1187a91890920848191da483928c4a294fee47c959157c628e4a21508753d425287147464ff2a1cbe92d64b712e26505690b96a0308291899924e53d448f4ff321d3d311f4fee47d3d54874ff721cbe14f6cb3c7f115645512f67613db34f2652c9d270b274c4ac9cacf189a92524801150451113042292ea4b9120d461fd462de4b718815a42e50bb430bb14c41b5c202e50bb6b0a74d8ac238a683857c38b32e8ae568b1b082f52c4fee47d3f94cf4fe5b3c7d5eaf1eac623e46314f6cb3c5691fc4bd11584b9125247d732719853db34f2004ba920d461fd462dc5605690b942ed2c6c6104fe533d3d1ca74fee47c9714fe5b3c864caf28c4624441f12f253d31174f43b5cbc11424bb92a0460a84625e44f92624b91c0044451925249b14c9bcbc1d92193cbc2011f5ccbc66147dccbc6a9246ccbc6f921e4cbc7994e28d3c84920d461fd462684577187f71b60acf18ba92dc4b59c815a42e50bb5b180513d6a8749bab5d3d590749ccc5d34d94f49cc2be8138ea8f4c9335c831074620c2b0a6998b2e68acd98b05e8ae569b0a6748b2c3bf0a6768335b4341e047711b44699196465121e9a5c91c69747e1a5c7d869719046911b2475938ac121362893614e36137b6600cc470c576d7316fc5d3d8e874f5f21d3d6a87316f2bd3d59074c9335d34d75747e1a5d34d6d71a841d14e3aa3cad918d59188290425838069125e562b0ae55870758b2e68acd98a24d8b05e980149244a18a9d28771708652830d714c4a93189980974d3653d26e6d74d3633c579185291404211684f6cb3d3dfa8712a47f11564551540b942edac29d3629a0e15f0e2ccba2b95a0bd4ac118b1b08b099925e53d448f23a53d311f4fe4b5c9e14fe4d5c55f1894128e4a21508753ca2b194264874f5521cba14f1b35d3c8caf4f23cbc2a9147460a7460984b912e24b796c15a42e50bb4845,0x10aac628ac6509921cc592b049691d04a391844609500dd5d4036d720c461c845d96031242690984c190de42b90aa4b693044b89cc0b942ed2114309612aa532ead7504421c52b187ab1861702950ab4ad2f8b4ee8331184e51b3d398a8f2b253662a72a24aa14e6243d365f17503a25d40dacf4d85d5d40d7574e5e41d4111070a653c8d2f4f1b55d3c6ecf4f1b35cc515086b5ca112825421b574d89cbd3616d70aa42b9098426930643791584c2916645a12a642a118a8118a192b645c121e4ac12b44ab10a7c61844609500dd5d4036d71764c493044b81dc0b942ed21142f51028c462b2485921453946cf4ea529d39890f4ea155d3617574d9345d364eaf2b2c62c2c62d64c113c6c2bb921cfc2c31a2bc162c5ee0bd4aef282ad0a44331304f79c3d3c6d574f6cb3d3c6cd74f79a3d3db14f2024c4130e47c91ec45691fc42a90984c190de4c293045302e50bb484564101f447b926fda5d29b69726efcbd297f2f508753ca211f647c1509921cb893029f62164620bc47f11013446814c4fc9c7d97274c4235c7d4ed74cf629d4168875055a1d414487504ca1d33d717503653d338f574ce7cbcab91ce48094f79c3c2994f1b55d3db2cf4f1bb3d3c6cd730c5338ed70aa42b909842691fc4c190de41c912846311c447192a4456930a4c11a80b942ed2115902f5141a041e91f65c9d324f571f53b5c805194168875055a1d414487504ca1d338f57503653d33c5174ce7cbcab91ce48094f6c53d33c6a74ca0a9d3de68f3045602e50bb4b31d8acc6848388ad7a8b4db82f52b62a0cc4a04e9d8214749d34d94f213dabd34d8cf1365a0c21508733d3c6ecf4f2da1ca85194253070a653b275715e4a391844609500dd5d4036d717853b26d715645510ae426930643792e24c11800b942ed2114b1b08408491873116e533c6a74d93abd33c5174d9345d338ed74d85b5c72916a45c11ce4611509921d42530728e4609500dd5d4036d71784b893045702e50bb6b171905710cc5b0802a9188b916a53584a74d89abd35ab174d9345d3578d74d86b5d37a68f508733c329508753d3b372f4ec9d5ca2123645c115e46214ec9b5d40394f0b64569500e33cac9185711852918b09187f1187a9188c917a45b12d64b893046502e50bb4afbcaa04019905a415905451e0d571f0355d1e2eaf1f0335c18104a48f14fe4b5d3f93572504a39508753d49b1921318f8b18d0318a7b187f31829b1851b19424087,0x610845225420b014f1b55d1ceaaf1ebaabd3c8eaf0f843890924cb1242ca2e58083364cc94eca55d3b4aa715a458932c470845645c0c07e41f106c418905041392193abc906eaf478babc7c2eaf2198c9c9083274790c9c7c432708241b906841713344cb1505c6416e6b040579184a90745312aa74c9babd313f274ca0c9c4d107a4cb128645c16e6b089514e812a4c5be974c4aa9cc5ab2f4c4fc9c12113448a1226489122253abd1f4ea233d375ed74de3abd3793170dc49514ff341d3fb89f4eaa27d377eaf242487121a42d10b27c13b29574ed2a9c5691624cb132e4cc12dc4b619821159172a0407f318cb1080cc41083318cb1080ba41138eb0f4e2933d34d7574e3a23d3508af20c6009914f50a7d3d114f1f614bd3ca30f1f6129c2813284ab91863109a460117c45e9500e33d38a14f500e53cc0126c484921046691864111c032a4a8318b0318c792de4c11980b94104590f043b9473fcbc7aff2f4f1bd3d1cfcaf1ebf2bc2810fa43910944c9932842b90aa4c79440b9484508473355c7b2727474429c7b10a74c9335c4614ca0c9cb27183c907a46b919e51f872f1f61cbd3c6d5747e129c7d84a74f1b35c68918c43e10e24249072457319902e92ca2e580c32453cb7074f1b55c2814f1b35c2690984c8121dfcbd36272f5086d5c7911704a191844609500dd5d4036d7178457319421ad71e8c631e42a90ae4c112e05b02e52115917040101f8504028316a2bce408af43222bcbb88af316acbce40b2f4322cbcbb8b2f04656120e0c8948645c0ba45b91834504a9684c4f29d34d8cf4c4fcbd34d94f134760a8318902e9645c16e460d22546076116a487a4974d9325c76916c4602e9645c2bbce137aea818881e264087b69747d3b5cc714d3653c87a527247149d1f8527343462a1464f6bd5d3daed71f847511b0468918045f9500e33c239d81fe540394f2b3c615dc62c3c61fdc61e847011ac461931a4c118c0b942ed084a0cd3cb69f2f08c4206125a9574a22c3cb69caf4a0cb3d25a8d7000884406f11ba46e11b64a931880b185831891e8975429d3abc14de21854538b82f9184d6f27d357b4f23448e11cc7413390d74d42cbd33c7174f2dc1c2a14f1b55d3c6ecf4f1b35cc615036d3ca6d1855d1932fd274d35b5d3392d7509941d421d4f200c615ec6,0x13644da9368430013283273424da10c16e411326eaf32c4d990c2b3660421934bd3f974f2193abd3fb89f07c493907441c13444d413044cb12dc4d793624f0acc78113fb89f35a53f974f4c9355d326d2f2dc4cb13504c113404a05bd2b3620815c46360422a010d7135e42190113daf571f6149d3dd2971f5ca5c7e91f8463918c4d593044d3932c4c16011324d573364d694c9babc1d124449094fee27d3f974f3584c113504b7132c4d013c645c0806a4179479549c7c5527478babc1911f0babc1492484909246491124a493132c4f0b42885c108136447911c43f10e843992142a9c8f2aa7473aa9c7aeaa721424bc8f292f473a4bc7ae92f32c4d3134a4d2134653191705210c1fe4d49354430b33c81057718cf9081fe4107f718cf9081fc41094933e420b44d81066933e42048608104e133e4204c9681048933e420523681044933e420a0f68103a933e42046f681020133e4204d4a8101e133e420acec8101d933e420acea8101f907c41b1062414104e4864eaf241babd1e2eaf1f0babc8663272420c9d1e43271f10c9c20906e41a105c4cf14f1bd3d3c6ecf15c460944ce133a42b90aa4cb13305d08450421e9c5c7a921eea5c8792af27649d127249c126e47791dc53d450f07453d58874c9babd34d6d74ca0c9d350b2f07a7418075925e4571193c6f4f4f1bb3c2513384ce90aa42b932c4cc1]

theorem ok35 : run pk35 cert35 = true := by decide +kernel

def pk36 : List (Nat × Nat) := [(0,8),(1,7),(2,6),(3,5),(0,5),(1,6),(2,8),(3,7)]

theorem hpk36 : ∀ x, pre pk36 x = startAt 36 x := fun _ => rfl

def cert36 : List Nat := [0x420437487f9081d29ebc24ba3f0810dd21ec4207478571d1e0dc201650574155053443538507476571d1d8dc2011d045410d0417f0435186074d0171d1e8dc7476370c10d4604042074be171d1e0dc7476370c10d46f8081d2f0bc7478370810d4eb0081d2a8bc7476370810d46a8081d2a0bc7476370810d4660081d2e0bc7478370810d4e20084d3673c1dc63f082254ae5782134d7d707710fc208952b952084d4727c179082b8ce2b9120ce43134d84f4d360dc23f0ae3282134d6574d358dc23f0ae3182134d44f4d350dc20ae2e811351c1f4d360dd34d4370c2b8cab0084d428bd34d637082b8c6a80824b675c1d243f0823f48f523b48e51515a1424c789c92d63708150cef808433a65c14106cf8fc3097d688f9084335e5c13906cf8fc3097d688f108431855c1310825f7e044317d5c1290825f7604431835c1210825f36044317b5c1190825f2e04431815d0c60370825eee04431795d0c5e370825ee604432789d0c56370825ecef8081aace9c1a9e3f080f75a2384206a9e271a958dc203db3be0206a8a2f1a958dc203db1aa020472faf04700fc202a2688910811d585c46ec3711ba8dc302a0581990811ba15c46e83708059415d055414d0a80e14445a75c111e3f0823b48e526a9a0c446bebc111e3f0826a9a224421116a57445a8dc2019d26a1608445a15d11683708055414d26a0e0c447085d116a37445a0dc309a8381490807b569fcf0f82013a688e90807b0e9fce8f82013a688e10807abebfce0f82013a6889108079a15c1e683708059415d055414d04e0e1407b085c1e6a37079a0dc301383814908496a75fa58f8208e52979a08497bebfa58f820a5e6889108496a15d25a837080534a5c382125ea2f496a0dc20a5c39a0203303a7cb23e0807b9a2384203314170cab0dc32a8370c07b0e054420fd2bd7c103e0824d48f68820fd83a7c103e0823d9a238420fd28573f4a0dc2015505348f43830fd6a2f3f4a0dc208f439a0205b83a7b6e3e080d59a2384205ba61716cb8dc5b28370c0d50e056420ac97a7ace3e08189a224c420ac83a7acc3e081899a238420acb8172b0c0dcac28370c1890e058420ac6a2f2b0a0dc2062439a022a569a8b0f82219923a4229b8ba8a0d82210df808,0x14dd78dd375c370c2be5ea8084dd693d375a37082be52044f1bf3c3c243f082114b28d8213cb7870f090fc20b28d8891084f1b75c3c223f082114b28a8213cb5170ea420b2788b28b85c10c4f1c35c399082c9f6044f2d25c399082c99a2c9e60ce4313c70574f1c0dc20b26b8113c6e4f4f1b8dc22b0b2688213cb6074f1b8dc20b268be0213c6c574f1b0dc22b0b2678213cb4174f1c0dd3c6c370c2c99eb0084f2807d3c6e374f1a8dc30b268980213c8e2f4f1b0dc20b267960213c9e1f4f1b8dd3c68370c2c9a218083adbf5c3ae03f0822b48a5227489521632143ae8e9c3ae03f082162a210420ebca173adc8dceb70370c215ae052420ebb62f3adc0dc20856bbe020ebc6173adc8dceb6c370c2159eb8083ae889ceb6c3708215a6a8084a0bf5c37143f08227489529d320c4a18e9c37143f0829d2a2104212830574a0c0dc2014d29cae084a1d8bd2830370829caef8084a0b15d282c3708bcb4ac29c9e104a1889d282c370829ca6a80835ddebc35d23f081e93a224420d777a70d748fc207a4c88910835dd6bc35d23f081e93a212420d773af0d748fc207a4e88010835cb15cd72c3708ccc4bcb4ac1e89e1835dd05cd7303735cb0dc307a27ac020d7702f35cc0dc207a2b880213251cf0c818fc208952134acef831324fd70c810fc208952b3b2084ca0e9c32043f082b3aa21042132504f4c940dc23f2d0acca831324e4f4c938dc22b0acc882132961f4c940dd324e370c2b32af8084c9315d324c3708b4ac2b31e0c478475c2cf63f082394a1ae8211e0c5747830dc22f2d2b0a1878411e542747830dc20a18bac0211e422747830dc20a189aa020cd6ba70aed0fc2074ae88e108334315ccd0c3708ccc4bcb4ac1d21e18335509ccd0c37081d22eb008274aebc27423f08167d22104209d6217273f0dc9cf6370c167460424209d3c2f273e0dc2059d3ac0211677d709570fc208a52274895275d21045aaebc255c3f08275d2210421167857459e0dc2015505349d5383116e40f459f0dc209d5281510845b485d167a37459e0dc309d53814908459d95d167637080434105fc275461045af0bd167837082754eb0081d2fe9c24bc3f0810dd222442074abaf092e8fc2043748841081d2a6bc24ba3f,0x42133ec074ce48dc20ad7c8101084cf687d3394374ce48dc30ad7ebe02133da074ce48dc20ad7cbe02133d80f4ce50dc20ad7aac02133c6274ce40dc20ad7daa02133c4274ce38dc20ad7d9802133c21f4ce48dd338c370c2b5f21808500e73c78e23f081fd4b4a78214037d71e380fc207f52d29208501b81d403837082d20aa808500d95d403637085c2d20608278e75c78403f0821b48652174855213484516a9a1c27a085c9e3c37278e8dc305a85be0209e5a27278d8dc205a8396021361bcf1bb10fc208451ff4af0983136638f1bb10fc20af0b8891084d8713d361c3708fcb46c2bb9a104d9d81d361c37082bb9a05242136184f4d860dc2170aee28213696074d860dc20aee2b20213684074d860dc20aee2b00213672074d860dc20aee2ae02136601f4d870dd3618370c2bb9ab0084d9801d361837082bb8ab0084d9381d361837082bb8aa8084d8e89d361637082bb8e58082513e9c6e223f081541a210420944c1725068dc9416370c1538660084ecaf3c64a43f0821147fd2c7660c4edce1c64a43f082c7662244213b29d719288fc208452c75a084eca93d3b2a3708ac642c6d20c4edc81d3b2a37082c6d2f8084eca13d3b2837085c2c6ca084edc01d3b2837082c6cab0084ec995d3b263708645c2c6c60c4c4373c5a863f08225484d2014ac3b841310bd716a10fc208952b0e2084c4313d310c3708fcb46c2b05a104c4293d310a3708ac642b0520c4c5407d310c374c420dc30ac16ac0213150074c420dc20ac12ac021313e1f4c428dd3108370c2b052a8084c4195d310637086c645c2b046104c4a89d310637082b04e58084c458bd310637082b046080823d4ebc59e43f08148ea2244208f601723c38dc8f06370c1484670084744ebc55763f08283ea2244211cc65747318dc21d1b19170a0d18507b13af15350fc2046fa8891081eb58bc7ac6370811b4608084dd7f3c46443f082114afbd82137dd8711910fc20afbd88a9084df2e1c46443f082bef622842137b98711910fc20afbd8899084de9e3c46443f082befe22442137a78711910fc20afbd8891084dd775c46423f0821348452beea0c4de8a7c3d1082be6e2beb20bc43137604f4dd80dc23f2d0af9a831379217,0x42132f1cf35010fc208451ff47b52b51e104cce07d32f2374cbc0dc30ad24be0213338074cbc0dc20ad22be02132ec4f4cbb0dc2030ad1e8213f97cf32788fc207f51eb4b44d8313fde074fe58dc20b428ac0213fca074fe50dc20b426980213579cf2ff10fc208451ff47b52babe104d7063cbfc43f082bac622442135764f4d5d8dc217050ae8883135be1f4d5e8dd3576370c2ba32b0084d6b01d357637082ba22a8084d6f07d357a374d5d0dc30ae8c9a02135bc074d5d0dc20ae869a02135aa074d5d0dc20ae86980213ad1872d690fc20b17f8891084ea1f5cb5a23f082114b17c8213ad0074ea20dc20b15abe0213ace074ea18dc20b158ac0213aba1f4ea20dd3a84370c2c56a60084eaa07d3a86374ea10dc30b158960213a82574ea08dc20705030b1558413069d72ae10fc208952af7a084c1895d30623708241c140c2aed6144c2189d306237082aee610084e2973c97463f08225484d2014b07384138a3cf25d10fc208451ff4b07183138eb8f25d10fc20b0738891084e2873c97423f081fd4b06f82139318725d08fc20b06f8869084e47e1c97423f082c1be218421390d8725d08fc20b06f8859084e3ee1c97423f082c1be21442138e98725d08fc20b06f8849084e35e3c97423f082c1c621042138d78725d08fc20b06f8841084e30e7c97423f082c1be2c1b61fc43138c19f1a0497423f0c2c1be1ea421389d4f19e420b06a811389ccf188420b05881138a44f4e290dc23f2d1b0b04e8413934074e290dc20b04e8161084e4881d38a437082c13a0564213910074e290dc20b04e8151084e3f81d38a437082c13a05242138ea274e288dc20b04fbe02138ea0f4e290dc20b04cbe02138e8274e280dc20b04fac02138e80f4e290dc20b04aac02138e60f4e290dc20b0489a021389c4f4e270dc20b04681138e41f4e290dd389c370c2c13a20084a5c75c88123f08215484d2114a7fe84129b8174a5d0dd2970370c29f6eb0084a6909d296e370829f7660084ce4f3c83043f0821147fd2b6860c4cf6e3c83043f082b68e22442133944f4ce50dc23f2d1b0ad7e84133924f4ce48dc22b190ad7c8313422074ce48dc20ad7c8119084d0401d339237082b5f204442133fe074ce48dc20ad7c8109,0x49692564b0b0cb8b0b78209712544207ad2c326084e6349d34d7574e5135d34d6d74e6329c929060492106653946d72605394757302c336044e5173d39443f0821147fd1ed4b0cb841398d8f4e510fc20b0cd8891084e6361d39443f082c32e2244213943cf4e508fc207f51eb4b0c983139798f4e508fc20b0cb8841084e5073d39403f081e94b0c782139778f4e500fc20b0cb87f9084e5963d39403f082c3261fc42139759f4e510fc20b0cb8b0c587b10c4e5193d39463708fcb46c242c2a2144e6c81d394637082c2a205442139a0074e518dc20b0a88149084e5115d39443708fc2c29e084e6309d394437082c2a6f8084e6303d394637082c29af8084e6289d394237082c2a6b0084e6283d394637082c292b0084e5e09d394237082c29ea8084f9d63d2f203f082ce661fc4213e9c074f950dc20b376be02134698749408fc20adf98841084d0d93d34363708fcb46c242b762144d2801d343437082b75a042421348e074d0d0dc20add68101084d1f07d3436374d0d0dc30add8be02140d9cf46b80fc207a52d3fe085043e1d1ae03f082d3fe1fe42140fd8f46b80fc20b50187f108503f61d1ae03f082d3fe1fc42141220750368dc20b4dcac02141100750368dc20b4dcaa02136bbcf44308fc207f51eb4af6183136f18f44308fc20af638841084dbc61d10c23f082bd86210421372a074daf8dc20af408151084dc601d36be37082bd020524213704274daf0dc20af41be02137040f4daf8dc20af3ebe02136ba4f4dae8dc217050af3c8313738074dae8dc20af3cb20213726074dae8dc20af3cb00213714074dae8dc20af3cae02137021f4daf8dd36ba370c2bd02b0084dc081d36ba37082bcf2b0084dbc01d36ba37082bcf2a8084dc009d36b837082bd0668084db709d36b837082bcf658084dbf89d36b637082bd0620084db689d36b637082bcf610084f0063d06a23f082c8ce2104213c38074ef30dc20b20e8109084f0981d3bcc37082c83a0404213bca4f4ef28dc217050b20c8313c001f4ef30dd3bca370c2c83aa8084e0d63ce8423f082c05e21042138024f4e008dc23f2d1b090aff485137fc4f4dff0dc2030afee82138441f4e008dd37fc370c2bfd268084e0801d37fc37082bfba58,0x1152445111041994d35d5d34d6d74de9a3d375f4f4f1bd3c84d18b0d183b1284418117a45410f8538e68f19246390ee43c9108469918a5389ecf4e27d3c6911b4650b06f8b04f82044910e437123caa9d1ceaa74f1bb3d3618cf4d93a1c4f9246c2c9ea28396148962bb8e2bbd2184cf647d33c68f4ce533c5e14f1b35c3a120c460e045311404a02f52b5fe1704b27983852b68a2bb8a1c14c43694d9827c3a14e2933d3c6d574de9a3cacd1936630f4de9c1ca0927843b9108455120dc61a6538e68f0f8454118e46294e27b3d389f4f1a446d11925b0b06f8b04f85c50c503f23d3618cf4d93c7c8991405375f4f0a8536628f4de9a3d32969f4d35b5d32514f4d35d5c2c10664a01504841c9f91aa442122a455120dc61a642a90f8454118e46294e27b3d389f4f1a446d106046494e3fa1d3910874e48a1d393487278680b06f8b04f85c518344241e01e68d7496a35c1eab2f497acbe8200803d50f743e50fb45792244602c92504d774974e62a3cd763274e50d3d3c6d574f234bc3a10b6438114a452114645014d9827d38a4cf27c533954f4d8753c5f115242f108049e926646890ee46994e30c9d38e68f150463918a5389ecf4e27d3c6911b44649278680b06f8b04f85c5183457d1406a49411d2fa5d398c8f076539790f1d2acbc5d917445c91705375f4f4cf6a7d37a68f266468910846990f845e918e46294e27b3d389f4f1a446d11925b0b06f8b04f843758ad9083811411c42a14c54a7d32969f4d35b5d310d4f4c9453d34d75712842c106646a92afc60aa449118e46294e27b3d389f4f1a446d106046495c2c1be2c13e171460d15f4895184e2953d38e70f4e3ac3c6911b84837186d11a649d9242c1be1714b0618306e91b646a92afc61b4450b06f8b07382137a70f4dd833c3e14e51d3d398a8f2445398ca74e62c3d39890f4e61c3d3946d7270491927249a1266496120bc61f9c6252498910849692564991642c32e044f1b35c3814e5e23c9014f1b55d39792726843b925a490b0cb8b0a7821398c9726c49a926e440b0cb8b0ba8b0a68313945574e6345c20b0cb8b0ba8b0b8831398d174d35d5d3944d74d35b5c19925e4181246480b0cb8b0ba8b0a68385104e6345d34d7574e5135d34d6d74de9a3c3e124a4181248491106649794dd7d3d397927268442125a510b0cb8b0ba8b0a983139434f4e5943d39630f25249611f9c6266482f18989,0x537cc874deea1c3e90f84a814dd853cd7632717c44010bc60138d7072b3462965e05c516e7f0891104ce533d38ea8f4e3a23c5e919c538d7074e35c3ca592016e7f2d02f52b6426c184e2833cd74eaf18c42d1102c1721e8e6b00c4c4aa9c4694e2833c579186310a441b906c474be971d2acbca710784669198465919444614c9335d38ea8f4c4235c1914d35b5d313f274ca0c9d34d94f4d35d5c4990ae41a1066538d7074e35c3cacd181810624a599016e7f033522544135989f1d0535ad1f178535c08f4e2833cb091876118c467129a459129845f91de41f907c41e94e35c1d3508af4e3aa3d34d6d74d35d5c199060538d70f4c9335d3283270ae47691bc53066d74c2749c70111853108d74c4fc9c499064534d94f0684acd181892966c05b9fc0cd489510dd2144d5db3d35989f4c21a9d35ad1f1be535c08f28a461d44749186538ea8f4e35c3ca593416e4abcb8381142ba262baba1c68204c4aa9c4694ce433c579185a94cf1c7c2914ce4b3c5a11664a05b90cd4ac2582ed2b31e5c2b6822b5f6204d42cbc1994d35b5c2f14d98a3cd763274d93c7cd72cd74d8633d411087505621d414687504d21d4122874e30a3c8a118c451114242d119c418129454111072924a2918a5389ecf1545389f4f20dc622c46911b446998c2c1be044c9453c2c14c9433c2014cf623c74ab2f4cf1c7c7476d74ce4b3d3ee4874fb4a1d3ec0874faba1d3e9c874fa223d38d48f23c464116e45b10a641c91aa5389f4f1a445f920dc61a64a394fa241d3e890f23e46d12b346292630b06fbe0202010ae47477574c93d5d3bbb074eea41d3b97074ee141d3b73074ed7a7c4b915649e6e97278e55c74aaaf4ca0a9d3ee3074fb441d3ebf074fab41c2914f1bb3ca31212462b24615844c10e241c929053c6f4f0f245691ac46a91ae46c11b248f91384837186d11a64a39b02c1be16f4202f10664d72f574d35d5d3411074cffc1d33ed074cf6c1d33c69f17846014a69a5d2971574e6741cd762a74d42abd3942cf4f1b35d3c8caf2c246242460916a43790b4467106049991a246111ac46a917e48371862928a53c6d570ee46994e30a9d38a15728e5389ecf4e27d3c6911b46e0b06f85bdfc0c504421d3c6cd7228437919c4a314f1bd3d3e9b075048c1cb0d183b10ee43c91a648b123e46294e27b3d389f4f1a446d128a560b06f85c1084fa223d3c6ecf23c4389102ce1a2c9eaf80c4d9827d361ccf4d9847ca2128648f5127474449c5f1,0x11fdc64e1243c7d94e3ac3c6a12206303311826d08412bcf6144db747d36f087500dd5c859500db5c559185711f247b94e1127d37008f4e2933c6711f4486920848111fcc62c2c62b2c6500cc6d0af608b0608b0068b4a58af418709426af4fe533c943b271e044e913c44891545313e9f4d98c3d31531f4d8733d310ccf4dc023d36dd1f4fee47c8911e4455f188c122e48a9128540fd0f0ba42e14e2853cd77727504421d36f0874ff321d38d68735d8a9cb09188a120e48311e24631144448111e42d12c2c62b2c62966e08950cc4609b0100a242694795cbccd572f478435ccd10d74dcf21d372a874dc621d37050f2b84889094423107e43b94f1b55d3c6cd720e437909e425909042090704ad92aa4aa10665d05c522543350c092421107449d3e9745afa5c74be97273dd5d1677571d1dd5d374d074dcec1d3729074dc5c1d37048f4d35b5d34d757060510ae55bf0435289d52859d28af418437589d75859f58af62860d2c0d243193aeda5d2876973adbd5d282f574f12c1d3c39074f09c1d3c14871f843310c042914c9335d324d5720042b10d64329108441910444094dd7d3d37a68f4d35b5d34d7572b443e12a841990604ac10624aa90686505c52254335b41050883f5bcbd25ef2f3f4a35d25a8d7487824e49314e6323d02b18da318ac94e6341c9d14017143350cf6d0609140a241094795c9c6a9f274783b5c6a56d74f09a1d3c5c874f12a1d3c38871f84271f80a45324cd74f0541d324d5720042b1108537a70f4dd833caa10f84aa96417143350cf6d06090e1460ab94d3653c1910c2b95a2b8ce0ce43362c111af2f07abcbd11acaf07ab2bee241e125ecaf497bcbe20ab1340ce460908989060301807ab2bc32ecaf16db2bcac6caf07abcbc32ef2f16dbcbcac6f2fa8683820440ce46092384303390c24ebb4974a1d25ceb6d574a0b55d34b1074d27c1d348d074d1ea3d324cd74c9355c8e90d443210ac43c94f1bd3c2914f1bb3c84918ac9188c90e243410c44aa16c1714335f80c4cc8a7c7994cc947c4594ccda3d313ca74c9335d310b574ca0c9c4990ae47b108041f907c41e91d2acbc74a8af0a4538a2cf4e35a3c84918ac9187a91e846410724a992b3464e35c3d38d7072966005c516e421350aaf4d35d5ca790664a910604acd18705c516e7f030a160ac83273f60c9d25a957496a35cfd28d72b0a35dc10040a894ce553ca014dfc21d37de87,0x50c58d71a9635d34c6874d2d21d34a2874d2421d347b0f23a43c94f1bd3d3c6ecf23243890564111040400b812ce4b417c0cd41138a4cf19c47b0ea728a4610a47094ea9a9d40dacf5048a1d41230722c4589502041d4038cf4ed2a9c4a91fc461ea4622645790e443710d853a87574eca55d37a68f4f1bb3c73113447b112f4dd7d3d3c6f4f2b3c610c43f90f04b790f84b612d44b392d06a0335fc0868880cbb4bd25ed2f0cbbabd25eeaf607808a42192dc534d6d74d35d5c1990604b392d2512d3f08950c50883f5b4bd25ed2f3f5babd25eeaf487821c4b69088534d6d74d35d5c1990604b392d2512d3f08952754a10084516be9723648d1459dd5d347c9f4dca41d371707238537048f208481108e441110248894d1ec3c8e91085375f4f4de9a3d34d6d74d35d5c19906043e12d24b392d05d2d3f08952754a2bd06142b84889094423107e41990ee42f90ec4d775274f1b35ca812124620e437909042090704b492ce4b59540cd6c02138e9072964b390c2c176044e3a43ca592ce430b06181084d18b3908182410b0d18b390816e4103792b453c6cd72ca537a70f2ae4b314f1b55c3b92b3c60fe4b192a84d05c5044d5ed3d25e92f4d6fa7d25ecaf1d45e054114e536609f4d8753ca014dfc21d37de874df321d37ba874dd735c3e11d645010f643790e453c6cd74f1bb3caa92ca537614f8010045491dc53c6f4f0f053c6d570ee5375d570fc484f18acf18b192a86905c518342071913253abc9f4ed7a7d3a894f4ecad3cd75f2f35d84bcd762a72c2461c844b10b443e12c853760cf2b2c62c2c62a842f113647392c65705c52beb20cc4304b91c453b5e9f4eaf27d3b2b4f4ea253c74a92f1d29cbc74aaaf1ca44c10724aa108044d91ce4b19441714331f80c0a4417105a53282a74d3633d350aaf4c93d5d34d94f4d35d5cb112b2c62ba42b906841993c1714895084ed2c9d3b26d74e2853c4a94e35a3ca81186410f853760cf4de9c3c4d11084b012064b092bc47f318b0b1857318acb18a595422543311824302690a24cd57274795c9ccd42a74790a9c2610a04851212484120a4c03311826d0af3c8407c119c53802cf4e2933d16baaf45ae2bd16bf1745aaabc2111fe47f14f0027c8611fa536f09f20648092c2c62b2c608c53c15072005370507222422921e48712be4581,0x7a0c513164300320c490806741047429730e4bf13104402a0481111c29730c4be93104409a8481125a8d72f84c290c0f541380c193044c093084502a0381300c113024309a83811e0c09082970e0419a4c0108058410661300420159041964c0108054410651300420149044e2933cb512e64b912fe450b04f812e1e111aaaf497aabcbe92f84602f10411cb4bcb392f64302a1481111ad2f2ce4bd10c26a5204497b4bcb392f2430a5d4813c0bc1080a89a04d02f04209aa681200bc1082979a042de4bb12ee430895041904ba908f80418c4ba108b0044e35a3cb592e2430b04d81138d6872d64b890c2c12e042b2c62e2420381042c2c62e2420339040805841510524109a6d2e24c74bd0c9d2f1aa74be8a35892d8d7]

theorem ok36 : run pk36 cert36 = true := by decide +kernel

end TheoNine

theorem Bounds.d9_batch_7 : Bounds.d9_batch_7.Statement := by
  intro k hk hb m
  have hk2 : k = 35 ∨ k = 36 := by omega
  rcases hk2 with rfl | rfl
  · exact TheoNine.none_of_run TheoNine.hpk35 TheoNine.ok35 m
  · exact TheoNine.none_of_run TheoNine.hpk36 TheoNine.ok36 m
