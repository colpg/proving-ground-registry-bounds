import Bounds.Statements

/-! Every sorting network on 9 wires of depth at most 6 gives six layers (`NinePrefix.Layers`) that sort
every 0-1 input. Comparators are placed in layers by their step (`LeapsInBounds.SortingNetwork.steps`),
one at a time, and the layered evaluation is shown to agree with the run of the network. -/

namespace TheoSched
open NinePrefix LeapsInBounds.SortingNetwork

/-- `W` with an explicit partner function. -/
def Wf (p : Nat → Nat → Nat) (r : Nat) : Nat → Nat → Prop
  | 0, i => r.testBit i = true
  | t + 1, i => if i < p t i then Wf p r t i ∧ Wf p r t (p t i) else Wf p r t i ∨ Wf p r t (p t i)

theorem W_eq (m : Layers) (r : Nat) : ∀ t i, W m r t i ↔ Wf m.partner r t i := by
  intro t
  induction t with
  | zero => intro i; exact Iff.rfl
  | succ t ih =>
    intro i
    show (if i < m.partner t i then W m r t i ∧ W m r t (m.partner t i)
      else W m r t i ∨ W m r t (m.partner t i)) ↔
      (if i < m.partner t i then Wf m.partner r t i ∧ Wf m.partner r t (m.partner t i)
      else Wf m.partner r t i ∨ Wf m.partner r t (m.partner t i))
    rw [ih i, ih (m.partner t i)]

theorem Wf_succ (p : Nat → Nat → Nat) (r t i : Nat) : Wf p r (t + 1) i =
    (if i < p t i then Wf p r t i ∧ Wf p r t (p t i) else Wf p r t i ∨ Wf p r t (p t i)) := rfl

/-- Place one comparator: its step is one more than the later of the steps of its wires. -/
def addC (st : (Nat → Nat) × (Nat → Nat → Nat)) (c : Nat × Nat) : (Nat → Nat) × (Nat → Nat → Nat) :=
  (fun k => if k = c.1 ∨ k = c.2 then max (st.1 c.1) (st.1 c.2) + 1 else st.1 k,
   fun d k => if d + 1 = max (st.1 c.1) (st.1 c.2) + 1 then
       (if k = c.1 then c.2 else if k = c.2 then c.1 else st.2 d k)
     else st.2 d k)

def st0 : (Nat → Nat) × (Nat → Nat → Nat) := (fun _ => 0, fun _ k => k)

theorem fst_foldl (cs : List (Nat × Nat)) : ∀ st : (Nat → Nat) × (Nat → Nat → Nat),
    (cs.foldl addC st).1 = cs.foldl (fun t c => let s := max (t c.1) (t c.2) + 1
      fun k => if k = c.1 ∨ k = c.2 then s else t k) st.1 := by
  induction cs with
  | nil => intro st; rfl
  | cons c cs ih => intro st; simp only [List.foldl_cons]; rw [ih]; rfl

/-- The 0-1 input of `x`. -/
def vx (x : Nat) : Nat → Nat := fun k => if x.testBit k = true then 1 else 0

/-- The invariant: `st` holds the steps and the layers of the comparators placed so far, and `w x`
the values the network has left on the wires for the input `x`. -/
structure Inv (st : (Nat → Nat) × (Nat → Nat → Nat)) (w : Nat → Nat → Nat) : Prop where
  bound : ∀ d k, k < 9 → st.2 d k < 9
  idle : ∀ d k, st.1 k ≤ d → st.2 d k = k
  inv : ∀ d k, k < 9 → st.2 d (st.2 d k) = k
  le1 : ∀ x k, w x k ≤ 1
  val : ∀ x i d, i < 9 → st.1 i ≤ d → (Wf st.2 x d i ↔ w x i = 1)

theorem inv0 : Inv st0 vx where
  bound := fun _ _ h => h
  idle := fun _ _ _ => rfl
  inv := fun _ _ _ => rfl
  le1 := by intro x k; unfold vx; split <;> omega
  val := by
    intro x i d _ _
    have h : ∀ d, Wf st0.2 x d i ↔ x.testBit i = true := by
      intro d
      induction d with
      | zero => exact Iff.rfl
      | succ d ih =>
        rw [Wf_succ]
        show (if i < i then Wf st0.2 x d i ∧ Wf st0.2 x d i else Wf st0.2 x d i ∨ Wf st0.2 x d i) ↔ _
        rw [if_neg (Nat.lt_irrefl i), or_self, ih]
    rw [h d]
    unfold vx
    split <;> simp_all

theorem applyC_lo {v : Nat → Nat} {a b : Nat} (hab : a < b) :
    applyComparator v (a, b) a = min (v a) (v b) := by
  simp [applyComparator, Nat.min_eq_left (Nat.le_of_lt hab), Nat.max_eq_right (Nat.le_of_lt hab)]

theorem applyC_hi {v : Nat → Nat} {a b : Nat} (hab : a < b) :
    applyComparator v (a, b) b = max (v a) (v b) := by
  simp [applyComparator, Nat.min_eq_left (Nat.le_of_lt hab), Nat.max_eq_right (Nat.le_of_lt hab)]
  intro h; omega

theorem applyC_lo' {v : Nat → Nat} {a b : Nat} (hab : b < a) :
    applyComparator v (a, b) b = min (v b) (v a) := by
  simp [applyComparator, Nat.min_eq_right (Nat.le_of_lt hab), Nat.max_eq_left (Nat.le_of_lt hab)]

theorem applyC_hi' {v : Nat → Nat} {a b : Nat} (hab : b < a) :
    applyComparator v (a, b) a = max (v b) (v a) := by
  simp [applyComparator, Nat.min_eq_right (Nat.le_of_lt hab), Nat.max_eq_left (Nat.le_of_lt hab)]
  intro h; omega

theorem applyC_other {v : Nat → Nat} {a b k : Nat} (ha : k ≠ a) (hb : k ≠ b) :
    applyComparator v (a, b) k = v k := by
  have h1 : k ≠ min a b := by omega
  have h2 : k ≠ max a b := by omega
  simp [applyComparator, h1, h2]

theorem step (st : (Nat → Nat) × (Nat → Nat → Nat)) (w : Nat → Nat → Nat) (a b : Nat)
    (ha : a < 9) (hb : b < 9) (hab : a ≠ b) (I : Inv st w) :
    Inv (addC st (a, b)) (fun x => applyComparator (w x) (a, b)) := by
  -- names
  set s := max (st.1 a) (st.1 b) + 1 with hs
  have ta : st.1 a < s := by omega
  have tb : st.1 b < s := by omega
  have p1 : ∀ d k, (addC st (a, b)).2 d k = if d + 1 = s then
      (if k = a then b else if k = b then a else st.2 d k) else st.2 d k := fun _ _ => rfl
  have t1 : ∀ k, (addC st (a, b)).1 k = if k = a ∨ k = b then s else st.1 k := fun _ => rfl
  -- partners of a and b in the old layers from step s - 1 on
  have ia : ∀ d, s ≤ d + 1 → st.2 d a = a := fun d h => I.idle d a (by omega)
  have ib : ∀ d, s ≤ d + 1 → st.2 d b = b := fun d h => I.idle d b (by omega)
  -- no old partner is a or b from step s - 1 on
  have na : ∀ d k, k < 9 → s ≤ d + 1 → st.2 d k = a → k = a := by
    intro d k hk hd h
    have := I.inv d k hk
    rw [h, ia d hd] at this
    exact this.symm
  have nb : ∀ d k, k < 9 → s ≤ d + 1 → st.2 d k = b → k = b := by
    intro d k hk hd h
    have := I.inv d k hk
    rw [h, ib d hd] at this
    exact this.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- bound
    intro d k hk
    rw [p1]
    split_ifs <;> first | exact hb | exact ha | exact I.bound d k hk
  · -- idle
    intro d k hk
    rw [t1] at hk
    rw [p1]
    by_cases hka : k = a ∨ k = b
    · rw [if_pos hka] at hk
      rw [if_neg (by omega)]
      rcases hka with h | h <;> subst h <;> exact I.idle d _ (by omega)
    · rw [if_neg hka] at hk
      have hk' := I.idle d k hk
      have hna : k ≠ a := fun h => hka (Or.inl h)
      have hnb : k ≠ b := fun h => hka (Or.inr h)
      by_cases hd : d + 1 = s
      · rw [if_pos hd, if_neg hna, if_neg hnb]; exact hk'
      · rw [if_neg hd]; exact hk'
  · -- inverse
    intro d k hk
    by_cases hd : d + 1 = s
    · rw [p1 d k, if_pos hd]
      by_cases hka : k = a
      · subst hka; rw [if_pos rfl, p1, if_pos hd, if_neg (Ne.symm hab), if_pos rfl]
      · rw [if_neg hka]
        by_cases hkb : k = b
        · subst hkb; rw [if_pos rfl, p1, if_pos hd, if_pos rfl]
        · rw [if_neg hkb, p1, if_pos hd]
          have q9 := I.bound d k hk
          have qa : st.2 d k ≠ a := fun h => hka (na d k hk (by omega) h)
          have qb : st.2 d k ≠ b := fun h => hkb (nb d k hk (by omega) h)
          rw [if_neg qa, if_neg qb]
          exact I.inv d k hk
    · rw [p1 d k, if_neg hd, p1, if_neg hd]
      exact I.inv d k hk
  · -- values stay 0 or 1
    intro x k
    have ha1 := I.le1 x a
    have hb1 := I.le1 x b
    by_cases hka : k = a
    · subst hka
      rcases Nat.lt_or_gt_of_ne hab with h | h
      · rw [applyC_lo h]; omega
      · rw [applyC_hi' h]; omega
    · by_cases hkb : k = b
      · subst hkb
        rcases Nat.lt_or_gt_of_ne hab with h | h
        · rw [applyC_hi h]; omega
        · rw [applyC_lo' h]; omega
      · rw [applyC_other hka hkb]; exact I.le1 x k
  · -- the layered values agree with the run
    intro x
    -- below layer s - 1 nothing changed
    have lowEq : ∀ d, d + 1 ≤ s → ∀ i, (Wf (addC st (a, b)).2 x d i ↔ Wf st.2 x d i) := by
      intro d
      induction d with
      | zero => intro _ i; exact Iff.rfl
      | succ d ih =>
        intro hd i
        have hne : d + 1 ≠ s := by omega
        have hp : ∀ k, (addC st (a, b)).2 d k = st.2 d k := fun k => by rw [p1, if_neg hne]
        rw [Wf_succ, Wf_succ, hp i, ih (by omega) i, ih (by omega) (st.2 d i)]
    -- the other wires never change
    have otherEq : ∀ d i, i < 9 → i ≠ a → i ≠ b → (Wf (addC st (a, b)).2 x d i ↔ Wf st.2 x d i) := by
      intro d
      induction d with
      | zero => intro i _ _ _; exact Iff.rfl
      | succ d ih =>
        intro i hi hia hib
        by_cases hlow : d + 2 ≤ s
        · exact lowEq (d + 1) (by omega) i
        · have hp : (addC st (a, b)).2 d i = st.2 d i := by
            rw [p1]; simp [hia, hib]
          have q9 := I.bound d i hi
          have qa : st.2 d i ≠ a := fun h => hia (na d i hi (by omega) h)
          have qb : st.2 d i ≠ b := fun h => hib (nb d i hi (by omega) h)
          rw [Wf_succ, Wf_succ, hp, ih i hi hia hib, ih (st.2 d i) q9 qa qb]
    -- a and b from layer s on
    have abEq : ∀ d, s ≤ d →
        ((Wf (addC st (a, b)).2 x d a ↔ (if a < b then Wf st.2 x (s - 1) a ∧ Wf st.2 x (s - 1) b
            else Wf st.2 x (s - 1) a ∨ Wf st.2 x (s - 1) b)) ∧
         (Wf (addC st (a, b)).2 x d b ↔ (if b < a then Wf st.2 x (s - 1) b ∧ Wf st.2 x (s - 1) a
            else Wf st.2 x (s - 1) b ∨ Wf st.2 x (s - 1) a))) := by
      intro d hd
      induction d with
      | zero => omega
      | succ d ih =>
        by_cases hds : d + 1 = s
        · have hpa : (addC st (a, b)).2 d a = b := by rw [p1, if_pos hds, if_pos rfl]
          have hpb : (addC st (a, b)).2 d b = a := by rw [p1, if_pos hds, if_neg (Ne.symm hab), if_pos rfl]
          have hd' : d = s - 1 := by omega
          rw [Wf_succ, Wf_succ, hpa, hpb, lowEq d (by omega) a, lowEq d (by omega) b, ← hd']
          exact ⟨Iff.rfl, Iff.rfl⟩
        · have hpa : (addC st (a, b)).2 d a = a := by rw [p1, if_neg hds]; exact ia d (by omega)
          have hpb : (addC st (a, b)).2 d b = b := by rw [p1, if_neg hds]; exact ib d (by omega)
          rw [Wf_succ, Wf_succ, hpa, hpb, if_neg (Nat.lt_irrefl a), if_neg (Nat.lt_irrefl b), or_self, or_self]
          exact ih (by omega)
    intro i d hi hd
    show Wf (addC st (a, b)).2 x d i ↔ applyComparator (w x) (a, b) i = 1
    rw [t1] at hd
    have va := I.val x a (s - 1) ha (by omega)
    have vb := I.val x b (s - 1) hb (by omega)
    have ha1 := I.le1 x a
    have hb1 := I.le1 x b
    by_cases hia : i = a
    · subst hia
      rw [if_pos (Or.inl rfl)] at hd
      rw [(abEq d hd).1]
      rcases Nat.lt_or_gt_of_ne hab with h | h
      · rw [if_pos h, applyC_lo h, va, vb]; omega
      · rw [if_neg (by omega), applyC_hi' h, va, vb]; omega
    · by_cases hib : i = b
      · subst hib
        rw [if_pos (Or.inr rfl)] at hd
        rw [(abEq d hd).2]
        rcases Nat.lt_or_gt_of_ne hab with h | h
        · rw [if_neg (by omega), applyC_hi h, va, vb]; omega
        · rw [if_pos h, applyC_lo' h, va, vb]; omega
      · rw [if_neg (by tauto)] at hd
        rw [otherEq d i hi hia hib, applyC_other hia hib]
        exact I.val x i d hi hd

theorem inv_foldl : ∀ (cs : List (Nat × Nat)), (∀ c ∈ cs, c.1 < 9 ∧ c.2 < 9 ∧ c.1 ≠ c.2) →
    ∀ st w, Inv st w → Inv (cs.foldl addC st) (fun x => cs.foldl applyComparator (w x)) := by
  intro cs
  induction cs with
  | nil => intro _ st w I; exact I
  | cons c cs ih =>
    intro hc st w I
    obtain ⟨c1, c2⟩ := c
    obtain ⟨h1, h2, h3⟩ := hc (c1, c2) (by simp)
    have I' := step st w c1 c2 h1 h2 h3 I
    exact ih (fun c' hc' => hc c' (List.mem_cons_of_mem _ hc')) _ _ I'

theorem le_foldr_max (f : Nat → Nat) : ∀ (l : List Nat) (a : Nat), a ∈ l → f a ≤ (l.map f).foldr max 0 := by
  intro l
  induction l with
  | nil => intro a h; simp at h
  | cons y ys ih =>
    intro a h
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih a h) (Nat.le_max_right _ _)

end TheoSched

open NinePrefix LeapsInBounds.SortingNetwork TheoSched in
theorem Bounds.d9_schedule : Bounds.d9_schedule.Statement := by
  intro net hn hsort hd
  have I := inv_foldl net hn st0 vx inv0
  let m : Layers := ⟨(net.foldl addC st0).2, fun t i hi => I.bound t i hi, fun t i hi => I.inv t i hi⟩
  refine ⟨m, ?_⟩
  intro x _ i j hij hj hw
  have hsteps : ∀ k, k < 9 → (net.foldl addC st0).1 k ≤ 6 := by
    intro k hk
    rw [fst_foldl]
    exact Nat.le_trans (le_foldr_max (steps net) (List.range 9) k (List.mem_range.mpr hk)) hd
  have hi : i < 9 := by omega
  rw [W_eq] at hw ⊢
  have e1 : net.foldl applyComparator (vx x) i = 1 := (I.val x i 6 hi (hsteps i hi)).mp hw
  have hj1 : net.foldl applyComparator (vx x) j ≤ 1 := I.le1 x j
  have hs : run net (vx x) i ≤ run net (vx x) j := hsort (vx x) i j hij hj
  unfold run at hs
  exact (I.val x j 6 hj (hsteps j hj)).mpr (show net.foldl applyComparator (vx x) j = 1 by omega)
