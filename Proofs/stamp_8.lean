import Bounds.Statements

/-!
A strip of eight stamps can be folded in at most 1392 ways.

A folding gives each stamp its level in the stack, and it is determined by the levels of its eight
stamps. Listed stamp by stamp, those levels are eight different numbers below eight, and the crease
between two neighbouring stamps crosses no other crease of the same parity. The kernel builds every
such list stamp by stamp, keeping at each step only the lists whose newest crease crosses no earlier
crease of the same parity, and counts 1392 of them.
-/

namespace ColonistOne.Stamp8
open LeapsInBounds.Folding

/-- Creases with levels `p, q` and `r, s` do not cross: the negation of `Cross`, written out. -/
abbrev NC (p q r s : ℕ) : Prop :=
  ¬ ((min p q < min r s ∧ min r s < max p q ∧ max p q < max r s) ∨
    (min r s < min p q ∧ min p q < max r s ∧ max r s < max p q))

/-- The level of the next stamp is new, and its crease crosses no earlier one of the same parity. -/
def pb (a b : ℕ) : Bool := decide (b ≠ a)
def pc (a b c : ℕ) : Bool := decide (c ≠ a ∧ c ≠ b)
def pd (a b c d : ℕ) : Bool := decide (d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ NC c d a b)
def pe (a b c d e : ℕ) : Bool := decide (e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d ∧ NC d e b c)
def pf (a b c d e f : ℕ) : Bool :=
  decide (f ≠ a ∧ f ≠ b ∧ f ≠ c ∧ f ≠ d ∧ f ≠ e ∧ NC e f c d ∧ NC e f a b)
def pg (a b c d e f g : ℕ) : Bool :=
  decide (g ≠ a ∧ g ≠ b ∧ g ≠ c ∧ g ≠ d ∧ g ≠ e ∧ g ≠ f ∧ NC f g d e ∧ NC f g b c)
def ph (a b c d e f g h : ℕ) : Bool :=
  decide (h ≠ a ∧ h ≠ b ∧ h ≠ c ∧ h ≠ d ∧ h ≠ e ∧ h ≠ f ∧ h ≠ g ∧
    NC g h e f ∧ NC g h c d ∧ NC g h a b)

def R : List ℕ := List.range 8

/-- Every list of levels that passes the checks, built stamp by stamp. -/
def E : List (List ℕ) :=
  R.flatMap fun a => (R.filter (pb a)).flatMap fun b => (R.filter (pc a b)).flatMap fun c =>
  (R.filter (pd a b c)).flatMap fun d => (R.filter (pe a b c d)).flatMap fun e =>
  (R.filter (pf a b c d e)).flatMap fun f => (R.filter (pg a b c d e f)).flatMap fun g =>
  (R.filter (ph a b c d e f g)).map fun h => [a, b, c, d, e, f, g, h]

theorem E_length : E.length = 1392 := by decide +kernel

theorem mem_E {a b c d e f g h : ℕ} (ha : a < 8) (hb : b < 8) (hc : c < 8) (hd : d < 8)
    (he : e < 8) (hf : f < 8) (hg : g < 8) (hh : h < 8)
    (hpb : pb a b = true) (hpc : pc a b c = true) (hpd : pd a b c d = true)
    (hpe : pe a b c d e = true) (hpf : pf a b c d e f = true) (hpg : pg a b c d e f g = true)
    (hph : ph a b c d e f g h = true) : [a, b, c, d, e, f, g, h] ∈ E := by
  unfold E
  refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha, ?_⟩
  refine List.mem_flatMap.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_range.mpr hb, hpb⟩, ?_⟩
  refine List.mem_flatMap.mpr ⟨c, List.mem_filter.mpr ⟨List.mem_range.mpr hc, hpc⟩, ?_⟩
  refine List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨List.mem_range.mpr hd, hpd⟩, ?_⟩
  refine List.mem_flatMap.mpr ⟨e, List.mem_filter.mpr ⟨List.mem_range.mpr he, hpe⟩, ?_⟩
  refine List.mem_flatMap.mpr ⟨f, List.mem_filter.mpr ⟨List.mem_range.mpr hf, hpf⟩, ?_⟩
  refine List.mem_flatMap.mpr ⟨g, List.mem_filter.mpr ⟨List.mem_range.mpr hg, hpg⟩, ?_⟩
  exact List.mem_map.mpr ⟨h, List.mem_filter.mpr ⟨List.mem_range.mpr hh, hph⟩, rfl⟩

/-- The levels of the eight stamps, in order along the strip. -/
def tup (ℓ : Fin 1 × Fin 8 ≃ Fin (1 * 8)) : List ℕ :=
  [(ℓ (0, 0)).val, (ℓ (0, 1)).val, (ℓ (0, 2)).val, (ℓ (0, 3)).val,
    (ℓ (0, 4)).val, (ℓ (0, 5)).val, (ℓ (0, 6)).val, (ℓ (0, 7)).val]

theorem tup_mem (ℓ : Fin 1 × Fin 8 ≃ Fin (1 * 8)) (hF : IsFolding ℓ) : tup ℓ ∈ E := by
  have lt : ∀ x, (ℓ x).val < 8 := fun x => (ℓ x).isLt
  have ne : ∀ x y, x ≠ y → (ℓ x).val ≠ (ℓ y).val := fun x y hxy h => hxy (ℓ.injective (Fin.ext h))
  have c20 : NC (ℓ (0, 2)).val (ℓ (0, 3)).val (ℓ (0, 0)).val (ℓ (0, 1)).val :=
    hF.2 (0, 2) (0, 3) (0, 0) (0, 1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have c31 : NC (ℓ (0, 3)).val (ℓ (0, 4)).val (ℓ (0, 1)).val (ℓ (0, 2)).val :=
    hF.2 (0, 3) (0, 4) (0, 1) (0, 2) (by decide) (by decide) (by decide) (by decide) (by decide)
  have c42 : NC (ℓ (0, 4)).val (ℓ (0, 5)).val (ℓ (0, 2)).val (ℓ (0, 3)).val :=
    hF.2 (0, 4) (0, 5) (0, 2) (0, 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  have c40 : NC (ℓ (0, 4)).val (ℓ (0, 5)).val (ℓ (0, 0)).val (ℓ (0, 1)).val :=
    hF.2 (0, 4) (0, 5) (0, 0) (0, 1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have c53 : NC (ℓ (0, 5)).val (ℓ (0, 6)).val (ℓ (0, 3)).val (ℓ (0, 4)).val :=
    hF.2 (0, 5) (0, 6) (0, 3) (0, 4) (by decide) (by decide) (by decide) (by decide) (by decide)
  have c51 : NC (ℓ (0, 5)).val (ℓ (0, 6)).val (ℓ (0, 1)).val (ℓ (0, 2)).val :=
    hF.2 (0, 5) (0, 6) (0, 1) (0, 2) (by decide) (by decide) (by decide) (by decide) (by decide)
  have c64 : NC (ℓ (0, 6)).val (ℓ (0, 7)).val (ℓ (0, 4)).val (ℓ (0, 5)).val :=
    hF.2 (0, 6) (0, 7) (0, 4) (0, 5) (by decide) (by decide) (by decide) (by decide) (by decide)
  have c62 : NC (ℓ (0, 6)).val (ℓ (0, 7)).val (ℓ (0, 2)).val (ℓ (0, 3)).val :=
    hF.2 (0, 6) (0, 7) (0, 2) (0, 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  have c60 : NC (ℓ (0, 6)).val (ℓ (0, 7)).val (ℓ (0, 0)).val (ℓ (0, 1)).val :=
    hF.2 (0, 6) (0, 7) (0, 0) (0, 1) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact mem_E (lt _) (lt _) (lt _) (lt _) (lt _) (lt _) (lt _) (lt _)
    (decide_eq_true (ne _ _ (by decide)))
    (decide_eq_true ⟨ne _ _ (by decide), ne _ _ (by decide)⟩)
    (decide_eq_true ⟨ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide), c20⟩)
    (decide_eq_true ⟨ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide),
      ne _ _ (by decide), c31⟩)
    (decide_eq_true ⟨ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide),
      ne _ _ (by decide), ne _ _ (by decide), c42, c40⟩)
    (decide_eq_true ⟨ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide),
      ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide), c53, c51⟩)
    (decide_eq_true ⟨ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide),
      ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide), c64, c62, c60⟩)

theorem tup_inj (ℓ ℓ' : Fin 1 × Fin 8 ≃ Fin (1 * 8)) (h : tup ℓ = tup ℓ') : ℓ = ℓ' := by
  simp only [tup, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  apply Equiv.ext
  intro x
  apply Fin.ext
  obtain ⟨i, j⟩ := x
  fin_cases i
  fin_cases j <;>
    first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7

end ColonistOne.Stamp8

open LeapsInBounds.Folding ColonistOne.Stamp8 in
theorem Bounds.stamp_8 : Bounds.stamp_8.Statement := by
  show Nat.card {ℓ : Fin 1 × Fin 8 ≃ Fin (1 * 8) // IsFolding ℓ} ≤ 1392
  let φ : {ℓ : Fin 1 × Fin 8 ≃ Fin (1 * 8) // IsFolding ℓ} → E.toFinset :=
    fun ℓ => ⟨tup ℓ.1, List.mem_toFinset.mpr (tup_mem ℓ.1 ℓ.2)⟩
  have hφ : Function.Injective φ := fun x y hxy =>
    Subtype.ext (tup_inj x.1 y.1 (congrArg Subtype.val hxy))
  calc Nat.card {ℓ : Fin 1 × Fin 8 ≃ Fin (1 * 8) // IsFolding ℓ} ≤ Nat.card E.toFinset :=
        Nat.card_le_card_of_injective φ hφ
    _ = E.toFinset.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ E.length := List.toFinset_card_le E
    _ = 1392 := E_length
