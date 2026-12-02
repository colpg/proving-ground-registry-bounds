import Bounds.DepthNineStatements
open NinePrefix
namespace DepthNineCase12
private theorem edge (m : Layers) {t i j} (hi : i < 9) :
    E m t i j ↔ m.partner t i = j := by
  unfold E
  by_cases h : i ≤ j
  · simp [h]
  · have h' : j ≤ i := by omega
    rw [Nat.min_eq_right h', Nat.max_eq_left h']
    constructor
    · intro hji
      simpa [hji] using m.inverse t j (by omega)
    · intro hij
      simpa [hij] using m.inverse t i hi

private theorem excl {m : Layers} {t i j k} (hi : i < 9) (hne : j ≠ k)
    (a : E m t i j) (b : E m t i k) : False :=
  hne (((edge m hi).mp a).symm.trans ((edge m hi).mp b))

private theorem lows {m : Layers} {r b}
    (h : ∀ i : Fin 9, i.val < b → r.testBit i.val = false) :
    ∀ t i, i < 9 → i < b → ¬ W m r t i := by
  intro t
  induction t with
  | zero =>
    intro i hi hc
    simp [W,h ⟨i,hi⟩ hc]
  | succ t ih =>
    intro i hi hc
    by_cases hlt : i < m.partner t i
    · simp [W,hlt,ih i hi hc]
    · have hx := ih (m.partner t i) (m.bound t i hi) (by omega)
      simp [W,hlt,ih i hi hc,hx]

private theorem highs {m : Layers} {r b}
    (h : ∀ i : Fin 9, b < i.val → r.testBit i.val = true) :
    ∀ t i, i < 9 → b < i → W m r t i := by
  intro t
  induction t with
  | zero => intro i hi hc; exact h ⟨i,hi⟩ hc
  | succ t ih =>
    intro i hi hc
    by_cases hlt : i < m.partner t i
    · have hx := ih (m.partner t i) (m.bound t i hi) (by omega)
      simp [W,hlt,ih i hi hc,hx]
    · simp [W,hlt,ih i hi hc]

private theorem lowerGate {m : Layers} {r t i j} (h : E m t i j) (lt : i < j)
    (hj : j < 9) : W m r (t+1) i ↔ W m r t i ∧ W m r t j := by
  simp [W,(edge m (by omega : i < 9)).mp h,lt]

private theorem upperGate {m : Layers} {r t i j} (h : E m t i j) (lt : i < j)
    (hj : j < 9) : W m r (t+1) j ↔ W m r t i ∨ W m r t j := by
  have e : E m t j i := by simpa [E,Nat.min_comm,Nat.max_comm] using h
  have hh := (edge m hj).mp e
  simp [W,hh,show ¬j < i by omega,or_comm]

private theorem drops {m : Layers} {r t i b} (hi : i < 9)
    (frozen : ∀ j : Fin 9, b < j.val → r.testBit j.val = true)
    (old : W m r t i) (new : ¬ W m r (t+1) i) :
    i < m.partner t i ∧ m.partner t i ≤ b := by
  by_cases lt : i < m.partner t i
  · refine ⟨lt,?_⟩
    by_contra! rev
    exact new (by simpa [W,lt] using And.intro old (highs frozen t _ (m.bound t i hi) rev))
  · exact False.elim (new (by simp [W,lt,old]))

private theorem rises {m : Layers} {r t i b} (hi : i < 9)
    (frozen : ∀ j : Fin 9, j.val < b → r.testBit j.val = false)
    (old : ¬ W m r t i) (new : W m r (t+1) i) :
    b ≤ m.partner t i ∧ m.partner t i < i := by
  by_cases lt : i < m.partner t i
  · exact False.elim (old ((show W m r t i ∧ _ from (by simpa [W,lt] using new)).1))
  · have hp : W m r t (m.partner t i) := by simpa [W,lt,old] using new
    constructor
    · by_contra! rev
      exact lows frozen t _ (m.bound t i hi) rev hp
    · by_contra! rev
      have hh : m.partner t i = i := by omega
      exact old (hh ▸ hp)

private theorem finalYes {m : Layers} (h : (CompletesAt 12) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 12 x = r) (hi : i < 9) (one : outputOne x i) : W m r 4 i := by
  subst r
  exact (h x hx i hi).mpr one

private theorem finalNo {m : Layers} (h : (CompletesAt 12) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 12 x = r) (hi : i < 9) (zero : ¬ outputOne x i) : ¬ W m r 4 i := by
  subst r
  exact fun w => zero ((h x hx i hi).mp w)

private theorem g0 {m : Layers} {r t i j} (ht : i < j) (hj : j < 9) (e : E m t i j)
    (x : W m r (t+1) i) (a : ¬ W m r t i) : False := a (((lowerGate e ht hj).mp x).1)
private theorem g1 {m : Layers} {r t i j} (ht : i < j) (hj : j < 9) (e : E m t i j)
    (x : W m r (t+1) i) (b : ¬ W m r t j) : False := b (((lowerGate e ht hj).mp x).2)
private theorem g2 {m : Layers} {r t i j} (ht : i < j) (hj : j < 9) (e : E m t i j)
    (x : ¬ W m r (t+1) i) (a : W m r t i) (b : W m r t j) : False :=
  x ((lowerGate e ht hj).mpr ⟨a,b⟩)
private theorem g3 {m : Layers} {r t i j} (ht : i < j) (hj : j < 9) (e : E m t i j)
    (x : ¬ W m r (t+1) j) (a : W m r t i) : False := x ((upperGate e ht hj).mpr (.inl a))
private theorem g4 {m : Layers} {r t i j} (ht : i < j) (hj : j < 9) (e : E m t i j)
    (x : ¬ W m r (t+1) j) (b : W m r t j) : False := x ((upperGate e ht hj).mpr (.inr b))
private theorem g5 {m : Layers} {r t i j} (ht : i < j) (hj : j < 9) (e : E m t i j)
    (x : W m r (t+1) j) (a : ¬ W m r t i) (b : ¬ W m r t j) : False :=
  ((upperGate e ht hj).mp x).elim a b

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 12000
variable {m : Layers}

private abbrev G0 (r t i j : Nat) {m : Layers} := @g0 m r t i j
private abbrev G1 (r t i j : Nat) {m : Layers} := @g1 m r t i j
private abbrev G2 (r t i j : Nat) {m : Layers} := @g2 m r t i j
private abbrev G3 (r t i j : Nat) {m : Layers} := @g3 m r t i j
private abbrev G4 (r t i j : Nat) {m : Layers} := @g4 m r t i j
private abbrev G5 (r t i j : Nat) {m : Layers} := @g5 m r t i j
private theorem bitZero : ¬ false = true := by decide
private theorem yes {p : Prop} (h : ¬p → False) : p := Classical.byContradiction h
private theorem lt01 : 0 < 1 := by decide
private theorem lt02 : 0 < 2 := by decide
private theorem lt03 : 0 < 3 := by decide
private theorem lt04 : 0 < 4 := by decide
private theorem lt05 : 0 < 5 := by decide
private theorem lt06 : 0 < 6 := by decide
private theorem lt07 : 0 < 7 := by decide
private theorem lt08 : 0 < 8 := by decide
private theorem lt09 : 0 < 9 := by decide
private theorem lt12 : 1 < 2 := by decide
private theorem lt13 : 1 < 3 := by decide
private theorem lt14 : 1 < 4 := by decide
private theorem lt15 : 1 < 5 := by decide
private theorem lt16 : 1 < 6 := by decide
private theorem lt17 : 1 < 7 := by decide
private theorem lt18 : 1 < 8 := by decide
private theorem lt19 : 1 < 9 := by decide
private theorem lt23 : 2 < 3 := by decide
private theorem lt24 : 2 < 4 := by decide
private theorem lt25 : 2 < 5 := by decide
private theorem lt26 : 2 < 6 := by decide
private theorem lt27 : 2 < 7 := by decide
private theorem lt28 : 2 < 8 := by decide
private theorem lt29 : 2 < 9 := by decide
private theorem lt34 : 3 < 4 := by decide
private theorem lt35 : 3 < 5 := by decide
private theorem lt36 : 3 < 6 := by decide
private theorem lt37 : 3 < 7 := by decide
private theorem lt38 : 3 < 8 := by decide
private theorem lt39 : 3 < 9 := by decide
private theorem lt45 : 4 < 5 := by decide
private theorem lt46 : 4 < 6 := by decide
private theorem lt47 : 4 < 7 := by decide
private theorem lt48 : 4 < 8 := by decide
private theorem lt49 : 4 < 9 := by decide
private theorem lt56 : 5 < 6 := by decide
private theorem lt57 : 5 < 7 := by decide
private theorem lt58 : 5 < 8 := by decide
private theorem lt59 : 5 < 9 := by decide
private theorem lt67 : 6 < 7 := by decide
private theorem lt68 : 6 < 8 := by decide
private theorem lt69 : 6 < 9 := by decide
private theorem lt78 : 7 < 8 := by decide
private theorem lt79 : 7 < 9 := by decide
private theorem lt89 : 8 < 9 := by decide
private abbrev X (i j k t : Nat) {m : Layers} := @excl m t i j k
private theorem f0 (h : (CompletesAt 12) m) : ¬ W m 464 4 4 :=
  finalNo h (x := 23) (by decide) (by decide) (by decide) (by decide)

private theorem f1 (h : (CompletesAt 12) m) : ¬ W m 488 4 3 :=
  finalNo h (x := 47) (by decide) (by decide) (by decide) (by decide)

private theorem f2 (h : (CompletesAt 12) m) : ¬ W m 500 4 2 :=
  finalNo h (x := 95) (by decide) (by decide) (by decide) (by decide)

private theorem f3 (h : (CompletesAt 12) m) : ¬ W m 416 4 5 :=
  finalNo h (x := 11) (by decide) (by decide) (by decide) (by decide)

private theorem f4 (h : (CompletesAt 12) m) : ¬ W m 484 4 3 :=
  finalNo h (x := 79) (by decide) (by decide) (by decide) (by decide)

private theorem f5 (h : (CompletesAt 12) m) : W m 484 4 4 :=
  finalYes h (x := 79) (by decide) (by decide) (by decide) (by decide)

private theorem f6 (h : (CompletesAt 12) m) : ¬ W m 400 4 5 :=
  finalNo h (x := 19) (by decide) (by decide) (by decide) (by decide)

private theorem f7 (h : (CompletesAt 12) m) : W m 492 4 3 :=
  finalYes h (x := 111) (by decide) (by decide) (by decide) (by decide)

private theorem f8 (h : (CompletesAt 12) m) : ¬ W m 432 4 4 :=
  finalNo h (x := 27) (by decide) (by decide) (by decide) (by decide)

private theorem f9 (h : (CompletesAt 12) m) : W m 432 4 5 :=
  finalYes h (x := 27) (by decide) (by decide) (by decide) (by decide)

private theorem f10 (h : (CompletesAt 12) m) : W m 490 4 3 :=
  finalYes h (x := 175) (by decide) (by decide) (by decide) (by decide)

private theorem f11 (h : (CompletesAt 12) m) : ¬ W m 452 4 4 :=
  finalNo h (x := 71) (by decide) (by decide) (by decide) (by decide)

private theorem f12 (h : (CompletesAt 12) m) : W m 494 4 2 :=
  finalYes h (x := 239) (by decide) (by decide) (by decide) (by decide)

private theorem f13 (h : (CompletesAt 12) m) : W m 494 4 3 :=
  finalYes h (x := 239) (by decide) (by decide) (by decide) (by decide)

private theorem f14 (h : (CompletesAt 12) m) : W m 482 4 4 :=
  finalYes h (x := 143) (by decide) (by decide) (by decide) (by decide)

private theorem f15 (h : (CompletesAt 12) m) : ¬ W m 336 4 5 :=
  finalNo h (x := 21) (by decide) (by decide) (by decide) (by decide)

private theorem f16 (h : (CompletesAt 12) m) : ¬ W m 304 4 5 :=
  finalNo h (x := 25) (by decide) (by decide) (by decide) (by decide)

private theorem f17 (h : (CompletesAt 12) m) : W m 486 4 3 :=
  finalYes h (x := 207) (by decide) (by decide) (by decide) (by decide)

private theorem f18 (h : (CompletesAt 12) m) : ¬ W m 486 4 2 :=
  finalNo h (x := 207) (by decide) (by decide) (by decide) (by decide)

private theorem f19 (h : (CompletesAt 12) m) : W m 468 4 4 :=
  finalYes h (x := 87) (by decide) (by decide) (by decide) (by decide)

private theorem f20 (h : (CompletesAt 12) m) : ¬ W m 468 4 3 :=
  finalNo h (x := 87) (by decide) (by decide) (by decide) (by decide)

private theorem f21 (h : (CompletesAt 12) m) : ¬ W m 272 4 6 :=
  finalNo h (x := 17) (by decide) (by decide) (by decide) (by decide)

private theorem f22 (h : (CompletesAt 12) m) : ¬ W m 368 4 4 :=
  finalNo h (x := 29) (by decide) (by decide) (by decide) (by decide)

private theorem f23 (h : (CompletesAt 12) m) : W m 491 4 2 :=
  finalYes h (x := 431) (by decide) (by decide) (by decide) (by decide)

private theorem f24 (h : (CompletesAt 12) m) : W m 376 4 4 :=
  finalYes h (x := 61) (by decide) (by decide) (by decide) (by decide)

private theorem f25 (h : (CompletesAt 12) m) : ¬ W m 376 4 3 :=
  finalNo h (x := 61) (by decide) (by decide) (by decide) (by decide)

private theorem f26 (h : (CompletesAt 12) m) : W m 495 4 1 :=
  finalYes h (x := 495) (by decide) (by decide) (by decide) (by decide)

private theorem f27 (h : (CompletesAt 12) m) : W m 495 4 2 :=
  finalYes h (x := 495) (by decide) (by decide) (by decide) (by decide)

private theorem f28 (h : (CompletesAt 12) m) : ¬ W m 360 4 4 :=
  finalNo h (x := 45) (by decide) (by decide) (by decide) (by decide)

private theorem f29 (h : (CompletesAt 12) m) : W m 487 4 2 :=
  finalYes h (x := 463) (by decide) (by decide) (by decide) (by decide)

private theorem f30 (h : (CompletesAt 12) m) : W m 489 4 3 :=
  finalYes h (x := 303) (by decide) (by decide) (by decide) (by decide)

private theorem f31 (h : (CompletesAt 12) m) : W m 493 4 2 :=
  finalYes h (x := 367) (by decide) (by decide) (by decide) (by decide)

private theorem f32 (h : (CompletesAt 12) m) : W m 481 4 4 :=
  finalYes h (x := 271) (by decide) (by decide) (by decide) (by decide)

private theorem f33 (h : (CompletesAt 12) m) : ¬ W m 449 4 4 :=
  finalNo h (x := 263) (by decide) (by decide) (by decide) (by decide)

private theorem b0 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 5) (a5 : ¬ E m t 4 5) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b1 {t : Nat} (lim : 4 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a4 : ¬ E m t 4 5) : False := by
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b2 {t : Nat} (lim : 4 ≤ m.partner t 4 ∧ m.partner t 4 < 4) : False := by
  omega

private theorem b3 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 4) (a4 : ¬ E m t 3 4) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b4 {t : Nat} (lim : 3 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a3 : ¬ E m t 3 4) : False := by
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b5 {t : Nat} (lim : 3 ≤ m.partner t 3 ∧ m.partner t 3 < 3) : False := by
  omega

private theorem b6 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 3) (a3 : ¬ E m t 2 3) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b7 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 6) (a6 : ¬ E m t 5 6) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b8 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 4) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b9 {t : Nat} (lim : 2 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a2 : ¬ E m t 2 3) : False := by
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b10 {t : Nat} (lim : 2 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b11 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 6) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b12 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 4) : False := by
  omega

private theorem b13 {t : Nat} (lim : 4 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b14 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 6) : False := by
  omega

private theorem b15 {t : Nat} (lim : 1 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a1 : ¬ E m t 1 2) : False := by
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b16 {t : Nat} (lim : 1 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b17 {t : Nat} (lim : 1 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b18 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 5) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b19 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 7) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b20 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 7) (a7 : ¬ E m t 6 7) : False := by
  have h7 : m.partner t 6 ≠ 7 := fun v => a7 ((edge m (by decide : 6 < 9)).mpr v)
  omega

private theorem b21 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 7) (a6 : ¬ E m t 5 6) (a7 : ¬ E m t 5 7) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  have h7 : m.partner t 5 ≠ 7 := fun v => a7 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b22 {t : Nat} (lim : 2 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b23 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 5) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b24 {t : Nat} (lim : 0 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a0 : ¬ E m t 0 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h0 : m.partner t 4 ≠ 0 := fun v => a0 ((show E m t 4 0 from (edge m (by decide : 4 < 9)).mpr v))
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b25 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 7) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) (a7 : ¬ E m t 3 7) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  have h7 : m.partner t 3 ≠ 7 := fun v => a7 ((edge m (by decide : 3 < 9)).mpr v)
  omega

variable (h : (CompletesAt 12) m)
include h

theorem c0 : E m 0 1 2 → E m 0 2 5 → False :=
  fun a0 a1 => X 2 1 5 0 lt29 (by decide) a0 a1

theorem c1 : E m 0 2 3 → E m 0 2 4 → False :=
  fun a0 a1 => X 2 3 4 0 lt29 (by decide) a0 a1

theorem c2 : E m 0 2 4 → E m 0 2 5 → False :=
  fun a0 a1 => X 2 4 5 0 lt29 (by decide) a0 a1

theorem c3 : E m 0 2 3 → E m 0 3 4 → False :=
  fun a0 a1 => X 3 2 4 0 lt39 (by decide) a0 a1

theorem c4 : E m 0 0 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 0 5 0 lt49 (by decide) a0 a1

theorem c5 : E m 0 0 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 0 6 0 lt49 (by decide) a0 a1

theorem c6 : E m 0 0 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 0 7 0 lt49 (by decide) a0 a1

theorem c7 : E m 0 1 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 1 5 0 lt49 (by decide) a0 a1

theorem c8 : E m 0 1 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 1 6 0 lt49 (by decide) a0 a1

theorem c9 : E m 0 1 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 1 7 0 lt49 (by decide) a0 a1

theorem c10 : E m 0 2 4 → E m 0 3 4 → False :=
  fun a0 a1 => X 4 2 3 0 lt49 (by decide) a0 a1

theorem c11 : E m 0 2 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 2 5 0 lt49 (by decide) a0 a1

theorem c12 : E m 0 2 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 2 6 0 lt49 (by decide) a0 a1

theorem c13 : E m 0 2 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 2 7 0 lt49 (by decide) a0 a1

theorem c14 : E m 0 3 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 3 5 0 lt49 (by decide) a0 a1

theorem c15 : E m 0 3 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 3 6 0 lt49 (by decide) a0 a1

theorem c16 : E m 0 3 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 3 7 0 lt49 (by decide) a0 a1

theorem c17 : E m 0 2 5 → E m 0 4 5 → False :=
  fun a0 a1 => X 5 2 4 0 lt59 (by decide) a0 a1

theorem c18 : E m 0 2 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 2 6 0 lt59 (by decide) a0 a1

theorem c19 : E m 0 3 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 3 6 0 lt59 (by decide) a0 a1

theorem c20 : E m 0 4 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 4 6 0 lt59 (by decide) a0 a1

theorem c21 : E m 0 5 7 → E m 0 6 7 → False :=
  fun a0 a1 => X 7 5 6 0 lt79 (by decide) a0 a1

theorem c22 : E m 1 2 3 → E m 1 3 6 → False :=
  fun a0 a1 => X 3 2 6 1 lt39 (by decide) a0 a1

theorem c23 : E m 1 2 3 → E m 1 3 7 → False :=
  fun a0 a1 => X 3 2 7 1 lt39 (by decide) a0 a1

theorem c24 : E m 1 0 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 0 5 1 lt49 (by decide) a0 a1

theorem c25 : E m 1 0 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 0 6 1 lt49 (by decide) a0 a1

theorem c26 : E m 1 0 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 0 7 1 lt49 (by decide) a0 a1

theorem c27 : E m 1 1 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 1 5 1 lt49 (by decide) a0 a1

theorem c28 : E m 1 1 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 1 6 1 lt49 (by decide) a0 a1

theorem c29 : E m 1 1 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 1 7 1 lt49 (by decide) a0 a1

theorem c30 : E m 1 2 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 2 5 1 lt49 (by decide) a0 a1

theorem c31 : E m 1 2 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 2 6 1 lt49 (by decide) a0 a1

theorem c32 : E m 1 2 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 2 7 1 lt49 (by decide) a0 a1

theorem c33 : E m 1 3 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 3 5 1 lt49 (by decide) a0 a1

theorem c34 : E m 1 3 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 3 6 1 lt49 (by decide) a0 a1

theorem c35 : E m 1 3 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 3 7 1 lt49 (by decide) a0 a1

theorem c36 : E m 1 2 5 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 2 7 1 lt59 (by decide) a0 a1

theorem c37 : E m 1 3 5 → E m 1 4 5 → False :=
  fun a0 a1 => X 5 3 4 1 lt59 (by decide) a0 a1

theorem c38 : E m 1 3 5 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 3 7 1 lt59 (by decide) a0 a1

theorem c39 : E m 1 4 6 → E m 1 5 6 → False :=
  fun a0 a1 => X 6 4 5 1 lt69 (by decide) a0 a1

theorem c40 : E m 2 1 3 → E m 2 1 4 → False :=
  fun a0 a1 => X 1 3 4 2 lt19 (by decide) a0 a1

theorem c41 : E m 2 2 3 → E m 2 2 4 → False :=
  fun a0 a1 => X 2 3 4 2 lt29 (by decide) a0 a1

theorem c42 : E m 2 2 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 2 4 2 lt39 (by decide) a0 a1

theorem c43 : E m 2 3 4 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 4 5 2 lt39 (by decide) a0 a1

theorem c44 : E m 2 0 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 0 5 2 lt49 (by decide) a0 a1

theorem c45 : E m 2 0 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 0 6 2 lt49 (by decide) a0 a1

theorem c46 : E m 2 1 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 1 5 2 lt49 (by decide) a0 a1

theorem c47 : E m 2 1 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 1 6 2 lt49 (by decide) a0 a1

theorem c48 : E m 2 1 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 1 7 2 lt49 (by decide) a0 a1

theorem c49 : E m 2 2 4 → E m 2 3 4 → False :=
  fun a0 a1 => X 4 2 3 2 lt49 (by decide) a0 a1

theorem c50 : E m 2 2 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 2 5 2 lt49 (by decide) a0 a1

theorem c51 : E m 2 2 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 2 6 2 lt49 (by decide) a0 a1

theorem c52 : E m 2 2 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 2 7 2 lt49 (by decide) a0 a1

theorem c53 : E m 2 3 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 3 5 2 lt49 (by decide) a0 a1

theorem c54 : E m 2 3 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 3 6 2 lt49 (by decide) a0 a1

theorem c55 : E m 2 3 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 3 7 2 lt49 (by decide) a0 a1

theorem c56 : E m 2 2 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 2 6 2 lt59 (by decide) a0 a1

theorem c57 : E m 2 4 6 → E m 2 5 6 → False :=
  fun a0 a1 => X 6 4 5 2 lt69 (by decide) a0 a1

theorem c58 : E m 3 1 2 → E m 3 1 3 → False :=
  fun a0 a1 => X 1 2 3 3 lt19 (by decide) a0 a1

theorem c59 : E m 3 2 3 → E m 3 2 4 → False :=
  fun a0 a1 => X 2 3 4 3 lt29 (by decide) a0 a1

theorem c60 : E m 3 1 3 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 1 5 3 lt39 (by decide) a0 a1

theorem c61 : E m 3 1 3 → E m 3 3 6 → False :=
  fun a0 a1 => X 3 1 6 3 lt39 (by decide) a0 a1

theorem c62 : E m 3 1 3 → E m 3 3 7 → False :=
  fun a0 a1 => X 3 1 7 3 lt39 (by decide) a0 a1

theorem c63 : E m 3 0 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 0 5 3 lt49 (by decide) a0 a1

theorem c64 : E m 3 1 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 1 5 3 lt49 (by decide) a0 a1

theorem c65 : E m 3 2 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 2 5 3 lt49 (by decide) a0 a1

theorem c66 : E m 3 2 4 → E m 3 4 6 → False :=
  fun a0 a1 => X 4 2 6 3 lt49 (by decide) a0 a1

theorem c67 : E m 3 2 4 → E m 3 4 7 → False :=
  fun a0 a1 => X 4 2 7 3 lt49 (by decide) a0 a1

theorem c68 : E m 3 3 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 3 5 3 lt49 (by decide) a0 a1

theorem c69 : E m 3 3 4 → E m 3 4 6 → False :=
  fun a0 a1 => X 4 3 6 3 lt49 (by decide) a0 a1

theorem c70 : E m 3 3 4 → E m 3 4 7 → False :=
  fun a0 a1 => X 4 3 7 3 lt49 (by decide) a0 a1

theorem c71 : E m 3 3 5 → E m 3 4 5 → False :=
  fun a0 a1 => X 5 3 4 3 lt59 (by decide) a0 a1

theorem c72 : E m 3 4 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 4 6 3 lt59 (by decide) a0 a1

theorem c73 : E m 3 4 6 → E m 3 5 6 → False :=
  fun a0 a1 => X 6 4 5 3 lt69 (by decide) a0 a1

theorem c74 : E m 0 4 5 → W m 464 1 4 → False :=
  fun a0 a1 => G1 464 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c75 : ¬ W m 464 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b0 (t := 0) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c76 : W m 464 1 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b1 (t := 0) (rises (r := 464) (i := 5) (b := 4) (by decide) (by decide) bitZero a0) a1

theorem c77 : E m 1 4 5 → W m 464 2 4 → ¬ W m 464 1 5 → False :=
  fun a0 a1 a2 => G1 464 1 4 5 lt45 lt59 a0 a1 a2

theorem c78 : W m 464 1 4 → ¬ W m 464 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b0 (t := 1) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c79 : ¬ W m 464 1 4 → W m 464 2 4 → False :=
  fun a0 a1 => b2 (t := 1) (rises (r := 464) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c80 : W m 464 2 4 → ¬ W m 464 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b0 (t := 2) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c81 : W m 464 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b0 (t := 3) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 (f0 h)) a1

theorem c82 : E m 0 3 4 → W m 488 1 3 → False :=
  fun a0 a1 => G1 488 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c83 : ¬ W m 488 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b3 (t := 0) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c84 : W m 488 1 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b4 (t := 0) (rises (r := 488) (i := 4) (b := 3) (by decide) (by decide) bitZero a0) a1

theorem c85 : E m 1 3 4 → W m 488 2 3 → ¬ W m 488 1 4 → False :=
  fun a0 a1 a2 => G1 488 1 3 4 lt34 lt49 a0 a1 a2

theorem c86 : W m 488 1 3 → ¬ W m 488 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b3 (t := 1) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c87 : ¬ W m 488 1 3 → W m 488 2 3 → False :=
  fun a0 a1 => b5 (t := 1) (rises (r := 488) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c88 : W m 488 2 3 → ¬ W m 488 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b3 (t := 2) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c89 : W m 488 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b3 (t := 3) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 (f1 h)) a1

theorem c90 : ¬ W m 500 1 2 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b6 (t := 0) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) rfl a0) a1

theorem c91 : W m 500 1 2 → ¬ W m 500 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b6 (t := 1) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c92 : W m 500 2 2 → ¬ W m 500 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b6 (t := 2) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c93 : W m 500 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b6 (t := 3) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 (f2 h)) a1

theorem c94 : ¬ W m 416 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b7 (t := 0) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c95 : W m 416 1 5 → ¬ W m 416 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b7 (t := 1) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c96 : W m 416 2 5 → ¬ W m 416 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b7 (t := 2) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c97 : W m 416 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b7 (t := 3) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 (f3 h)) a1

theorem c98 : E m 0 2 3 → ¬ W m 484 1 3 → False :=
  fun a0 a1 => G3 484 0 2 3 lt23 lt39 a0 a1 rfl

theorem c99 : E m 0 2 4 → ¬ W m 484 1 4 → False :=
  fun a0 a1 => G3 484 0 2 4 lt24 lt49 a0 a1 rfl

theorem c100 : E m 0 3 4 → W m 484 1 3 → False :=
  fun a0 a1 => G0 484 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c101 : E m 0 3 4 → W m 484 1 4 → False :=
  fun a0 a1 => G5 484 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c102 : ¬ W m 484 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b8 (t := 0) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c103 : W m 484 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b9 (t := 0) (rises (r := 484) (i := 3) (b := 2) (by decide) (by decide) bitZero a0) a1

theorem c104 : W m 484 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b10 (t := 0) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c105 : E m 1 2 3 → W m 484 2 2 → ¬ W m 484 1 3 → False :=
  fun a0 a1 a2 => G1 484 1 2 3 lt23 lt39 a0 a1 a2

theorem c106 : E m 1 2 3 → ¬ W m 484 2 3 → W m 484 1 2 → False :=
  fun a0 a1 a2 => G3 484 1 2 3 lt23 lt39 a0 a1 a2

theorem c107 : E m 1 3 4 → W m 484 2 4 → ¬ W m 484 1 3 → ¬ W m 484 1 4 → False :=
  fun a0 a1 a2 a3 => G5 484 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c108 : W m 484 1 2 → ¬ W m 484 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b8 (t := 1) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c109 : W m 484 1 3 → ¬ W m 484 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b3 (t := 1) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c110 : ¬ W m 484 1 3 → W m 484 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b9 (t := 1) (rises (r := 484) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c111 : ¬ W m 484 1 4 → W m 484 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b10 (t := 1) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c112 : E m 2 2 3 → W m 484 3 2 → ¬ W m 484 2 3 → False :=
  fun a0 a1 a2 => G1 484 2 2 3 lt23 lt39 a0 a1 a2

theorem c113 : E m 2 2 3 → ¬ W m 484 3 3 → W m 484 2 2 → False :=
  fun a0 a1 a2 => G3 484 2 2 3 lt23 lt39 a0 a1 a2

theorem c114 : E m 2 2 4 → W m 484 3 4 → ¬ W m 484 2 2 → ¬ W m 484 2 4 → False :=
  fun a0 a1 a2 a3 => G5 484 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c115 : E m 2 3 4 → W m 484 3 4 → ¬ W m 484 2 3 → ¬ W m 484 2 4 → False :=
  fun a0 a1 a2 a3 => G5 484 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c116 : W m 484 2 2 → ¬ W m 484 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b8 (t := 2) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c117 : W m 484 2 3 → ¬ W m 484 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b3 (t := 2) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c118 : ¬ W m 484 2 4 → W m 484 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b10 (t := 2) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c119 : E m 3 2 3 → W m 484 3 2 → False :=
  fun a0 a1 => G3 484 3 2 3 lt23 lt39 a0 (f4 h) a1

theorem c120 : E m 3 2 4 → ¬ W m 484 3 2 → ¬ W m 484 3 4 → False :=
  fun a0 a1 a2 => G5 484 3 2 4 lt24 lt49 a0 (f5 h) a1 a2

theorem c121 : W m 484 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b3 (t := 3) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 (f4 h)) a1

theorem c122 : ¬ W m 484 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b10 (t := 3) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 (f5 h)) a1 a2

theorem c123 : E m 0 4 5 → ¬ W m 400 1 5 → False :=
  fun a0 a1 => G3 400 0 4 5 lt45 lt59 a0 a1 rfl

theorem c124 : ¬ W m 400 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b11 (t := 0) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c125 : W m 400 1 4 → ¬ W m 400 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b11 (t := 1) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c126 : W m 400 1 5 → ¬ W m 400 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b7 (t := 1) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c127 : E m 2 4 5 → ¬ W m 400 3 5 → W m 400 2 4 → False :=
  fun a0 a1 a2 => G3 400 2 4 5 lt45 lt59 a0 a1 a2

theorem c128 : W m 400 2 4 → ¬ W m 400 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b11 (t := 2) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c129 : W m 400 2 5 → ¬ W m 400 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b7 (t := 2) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c130 : E m 3 4 5 → W m 400 3 4 → False :=
  fun a0 a1 => G3 400 3 4 5 lt45 lt59 a0 (f6 h) a1

theorem c131 : W m 400 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b7 (t := 3) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 (f6 h)) a1

theorem c132 : E m 0 3 4 → W m 492 1 3 → False :=
  fun a0 a1 => G1 492 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c133 : E m 0 3 4 → ¬ W m 492 1 4 → False :=
  fun a0 a1 => G3 492 0 3 4 lt34 lt49 a0 a1 rfl

theorem c134 : W m 492 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b10 (t := 0) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c135 : E m 1 3 4 → W m 492 2 3 → ¬ W m 492 1 4 → False :=
  fun a0 a1 a2 => G1 492 1 3 4 lt34 lt49 a0 a1 a2

theorem c136 : ¬ W m 492 1 3 → W m 492 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b9 (t := 1) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c137 : W m 492 1 4 → ¬ W m 492 2 4 → False :=
  fun a0 a1 => b12 (t := 1) (drops (r := 492) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c138 : ¬ W m 492 1 4 → W m 492 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b10 (t := 1) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c139 : E m 2 3 4 → W m 492 3 3 → ¬ W m 492 2 3 → False :=
  fun a0 a1 a2 => G0 492 2 3 4 lt34 lt49 a0 a1 a2

theorem c140 : E m 2 3 4 → W m 492 3 3 → ¬ W m 492 2 4 → False :=
  fun a0 a1 a2 => G1 492 2 3 4 lt34 lt49 a0 a1 a2

theorem c141 : ¬ W m 492 2 3 → W m 492 3 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b9 (t := 2) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c142 : ¬ W m 492 2 4 → W m 492 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b10 (t := 2) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c143 : E m 3 3 4 → ¬ W m 492 3 3 → False :=
  fun a0 a1 => G0 492 3 3 4 lt34 lt49 a0 (f7 h) a1

theorem c144 : E m 3 3 4 → ¬ W m 492 3 4 → False :=
  fun a0 a1 => G1 492 3 3 4 lt34 lt49 a0 (f7 h) a1

theorem c145 : ¬ W m 492 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b9 (t := 3) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 (f7 h)) a1

theorem c146 : E m 0 4 5 → ¬ W m 432 1 4 → False :=
  fun a0 a1 => G2 432 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c147 : E m 0 4 5 → ¬ W m 432 1 5 → False :=
  fun a0 a1 => G3 432 0 4 5 lt45 lt59 a0 a1 rfl

theorem c148 : E m 0 4 6 → W m 432 1 4 → False :=
  fun a0 a1 => G1 432 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c149 : E m 0 5 6 → W m 432 1 5 → False :=
  fun a0 a1 => G1 432 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c150 : E m 0 5 6 → ¬ W m 432 1 6 → False :=
  fun a0 a1 => G3 432 0 5 6 lt56 lt69 a0 a1 rfl

theorem c151 : ¬ W m 432 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b11 (t := 0) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c152 : ¬ W m 432 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b7 (t := 0) (drops (r := 432) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c153 : W m 432 1 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 => b13 (t := 0) (rises (r := 432) (i := 6) (b := 4) (by decide) (by decide) bitZero a0) a1 a2

theorem c154 : E m 1 4 5 → ¬ W m 432 2 4 → W m 432 1 4 → W m 432 1 5 → False :=
  fun a0 a1 a2 a3 => G2 432 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c155 : E m 1 4 5 → ¬ W m 432 2 5 → W m 432 1 4 → False :=
  fun a0 a1 a2 => G3 432 1 4 5 lt45 lt59 a0 a1 a2

theorem c156 : E m 1 4 6 → W m 432 2 4 → ¬ W m 432 1 6 → False :=
  fun a0 a1 a2 => G1 432 1 4 6 lt46 lt69 a0 a1 a2

theorem c157 : E m 1 5 6 → W m 432 2 5 → ¬ W m 432 1 6 → False :=
  fun a0 a1 a2 => G1 432 1 5 6 lt56 lt69 a0 a1 a2

theorem c158 : W m 432 1 4 → ¬ W m 432 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b11 (t := 1) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c159 : ¬ W m 432 1 4 → W m 432 2 4 → False :=
  fun a0 a1 => b2 (t := 1) (rises (r := 432) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c160 : ¬ W m 432 1 5 → W m 432 2 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b1 (t := 1) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c161 : W m 432 1 6 → ¬ W m 432 2 6 → False :=
  fun a0 a1 => b14 (t := 1) (drops (r := 432) (i := 6) (b := 6) (by decide) (by decide) a0 a1)

theorem c162 : E m 2 4 5 → ¬ W m 432 3 4 → W m 432 2 4 → W m 432 2 5 → False :=
  fun a0 a1 a2 a3 => G2 432 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c163 : E m 2 4 5 → ¬ W m 432 3 5 → W m 432 2 4 → False :=
  fun a0 a1 a2 => G3 432 2 4 5 lt45 lt59 a0 a1 a2

theorem c164 : E m 2 4 6 → ¬ W m 432 3 4 → W m 432 2 4 → W m 432 2 6 → False :=
  fun a0 a1 a2 a3 => G2 432 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c165 : E m 2 5 6 → ¬ W m 432 3 6 → W m 432 2 5 → False :=
  fun a0 a1 a2 => G3 432 2 5 6 lt56 lt69 a0 a1 a2

theorem c166 : W m 432 2 4 → ¬ W m 432 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b11 (t := 2) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c167 : ¬ W m 432 2 4 → W m 432 3 4 → False :=
  fun a0 a1 => b2 (t := 2) (rises (r := 432) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c168 : ¬ W m 432 2 5 → W m 432 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b1 (t := 2) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c169 : E m 3 4 5 → W m 432 3 4 → W m 432 3 5 → False :=
  fun a0 a1 a2 => G2 432 3 4 5 lt45 lt59 a0 (f8 h) a1 a2

theorem c170 : E m 3 4 5 → ¬ W m 432 3 4 → ¬ W m 432 3 5 → False :=
  fun a0 a1 a2 => G5 432 3 4 5 lt45 lt59 a0 (f9 h) a1 a2

theorem c171 : E m 3 4 6 → W m 432 3 4 → W m 432 3 6 → False :=
  fun a0 a1 a2 => G2 432 3 4 6 lt46 lt69 a0 (f8 h) a1 a2

theorem c172 : W m 432 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b11 (t := 3) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 (f8 h)) a1 a2

theorem c173 : ¬ W m 432 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b1 (t := 3) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 (f9 h)) a1

theorem c174 : E m 0 1 4 → ¬ W m 490 1 4 → False :=
  fun a0 a1 => G3 490 0 1 4 lt14 lt49 a0 a1 rfl

theorem c175 : E m 0 2 3 → W m 490 1 2 → False :=
  fun a0 a1 => G0 490 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c176 : E m 0 2 4 → W m 490 1 4 → False :=
  fun a0 a1 => G5 490 0 2 4 lt24 lt49 a0 a1 bitZero bitZero

theorem c177 : E m 0 3 4 → ¬ W m 490 1 4 → False :=
  fun a0 a1 => G3 490 0 3 4 lt34 lt49 a0 a1 rfl

theorem c178 : W m 490 1 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b15 (t := 0) (rises (r := 490) (i := 2) (b := 1) (by decide) (by decide) bitZero a0) a1

theorem c179 : W m 490 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b16 (t := 0) (rises (r := 490) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c180 : E m 1 2 4 → W m 490 2 4 → ¬ W m 490 1 2 → ¬ W m 490 1 4 → False :=
  fun a0 a1 a2 a3 => G5 490 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c181 : ¬ W m 490 1 4 → W m 490 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b16 (t := 1) (rises (r := 490) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c182 : E m 2 3 4 → W m 490 3 3 → ¬ W m 490 2 4 → False :=
  fun a0 a1 a2 => G1 490 2 3 4 lt34 lt49 a0 a1 a2

theorem c183 : ¬ W m 490 2 4 → W m 490 3 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b16 (t := 2) (rises (r := 490) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c184 : E m 3 3 4 → ¬ W m 490 3 4 → False :=
  fun a0 a1 => G1 490 3 3 4 lt34 lt49 a0 (f10 h) a1

theorem c185 : ¬ W m 490 3 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 => b17 (t := 3) (rises (r := 490) (i := 3) (b := 1) (by decide) (by decide) a0 (f10 h)) a1 a2

theorem c186 : E m 0 2 4 → ¬ W m 452 1 4 → False :=
  fun a0 a1 => G3 452 0 2 4 lt24 lt49 a0 a1 rfl

theorem c187 : ¬ W m 452 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → False :=
  fun a0 a1 a2 a3 => b18 (t := 0) (drops (r := 452) (i := 2) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c188 : E m 1 2 4 → ¬ W m 452 2 4 → W m 452 1 2 → False :=
  fun a0 a1 a2 => G3 452 1 2 4 lt24 lt49 a0 a1 a2

theorem c189 : W m 452 1 4 → ¬ W m 452 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b0 (t := 1) (drops (r := 452) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c190 : E m 2 2 4 → ¬ W m 452 3 4 → W m 452 2 4 → False :=
  fun a0 a1 a2 => G4 452 2 2 4 lt24 lt49 a0 a1 a2

theorem c191 : W m 452 2 4 → ¬ W m 452 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b0 (t := 2) (drops (r := 452) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c192 : E m 3 3 4 → W m 452 3 4 → False :=
  fun a0 a1 => G4 452 3 3 4 lt34 lt49 a0 (f11 h) a1

theorem c193 : E m 0 2 4 → W m 494 1 2 → False :=
  fun a0 a1 => G1 494 0 2 4 lt24 lt49 a0 a1 bitZero

theorem c194 : E m 0 3 4 → W m 494 1 3 → False :=
  fun a0 a1 => G1 494 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c195 : W m 494 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b16 (t := 0) (rises (r := 494) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c196 : E m 1 2 3 → W m 494 2 2 → ¬ W m 494 1 2 → False :=
  fun a0 a1 a2 => G0 494 1 2 3 lt23 lt39 a0 a1 a2

theorem c197 : E m 1 2 3 → W m 494 2 2 → ¬ W m 494 1 3 → False :=
  fun a0 a1 a2 => G1 494 1 2 3 lt23 lt39 a0 a1 a2

theorem c198 : E m 1 3 4 → W m 494 2 3 → ¬ W m 494 1 4 → False :=
  fun a0 a1 a2 => G1 494 1 3 4 lt34 lt49 a0 a1 a2

theorem c199 : ¬ W m 494 1 4 → W m 494 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b16 (t := 1) (rises (r := 494) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c200 : E m 2 2 3 → W m 494 3 2 → ¬ W m 494 2 3 → False :=
  fun a0 a1 a2 => G1 494 2 2 3 lt23 lt39 a0 a1 a2

theorem c201 : E m 2 2 4 → W m 494 3 2 → ¬ W m 494 2 4 → False :=
  fun a0 a1 a2 => G1 494 2 2 4 lt24 lt49 a0 a1 a2

theorem c202 : E m 2 3 4 → W m 494 3 3 → ¬ W m 494 2 3 → False :=
  fun a0 a1 a2 => G0 494 2 3 4 lt34 lt49 a0 a1 a2

theorem c203 : E m 2 3 4 → W m 494 3 3 → ¬ W m 494 2 4 → False :=
  fun a0 a1 a2 => G1 494 2 3 4 lt34 lt49 a0 a1 a2

theorem c204 : ¬ W m 494 2 2 → W m 494 3 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b15 (t := 2) (rises (r := 494) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c205 : ¬ W m 494 2 3 → W m 494 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b17 (t := 2) (rises (r := 494) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c206 : E m 3 2 3 → ¬ W m 494 3 3 → False :=
  fun a0 a1 => G1 494 3 2 3 lt23 lt39 a0 (f12 h) a1

theorem c207 : ¬ W m 494 3 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b15 (t := 3) (rises (r := 494) (i := 2) (b := 1) (by decide) (by decide) a0 (f12 h)) a1

theorem c208 : ¬ W m 494 3 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 => b17 (t := 3) (rises (r := 494) (i := 3) (b := 1) (by decide) (by decide) a0 (f13 h)) a1 a2

theorem c209 : E m 0 2 3 → W m 482 1 3 → False :=
  fun a0 a1 => G5 482 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c210 : E m 0 2 4 → W m 482 1 4 → False :=
  fun a0 a1 => G5 482 0 2 4 lt24 lt49 a0 a1 bitZero bitZero

theorem c211 : E m 0 3 4 → W m 482 1 3 → False :=
  fun a0 a1 => G0 482 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c212 : E m 0 3 4 → W m 482 1 4 → False :=
  fun a0 a1 => G5 482 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c213 : W m 482 1 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b15 (t := 0) (rises (r := 482) (i := 2) (b := 1) (by decide) (by decide) bitZero a0) a1

theorem c214 : W m 482 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b17 (t := 0) (rises (r := 482) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c215 : W m 482 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b16 (t := 0) (rises (r := 482) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c216 : E m 1 2 3 → W m 482 2 3 → ¬ W m 482 1 2 → ¬ W m 482 1 3 → False :=
  fun a0 a1 a2 a3 => G5 482 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c217 : E m 1 2 4 → W m 482 2 4 → ¬ W m 482 1 2 → ¬ W m 482 1 4 → False :=
  fun a0 a1 a2 a3 => G5 482 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c218 : E m 1 3 4 → W m 482 2 4 → ¬ W m 482 1 3 → ¬ W m 482 1 4 → False :=
  fun a0 a1 a2 a3 => G5 482 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c219 : ¬ W m 482 1 4 → W m 482 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b16 (t := 1) (rises (r := 482) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c220 : E m 2 3 4 → W m 482 3 4 → ¬ W m 482 2 3 → ¬ W m 482 2 4 → False :=
  fun a0 a1 a2 a3 => G5 482 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c221 : ¬ W m 482 2 4 → W m 482 3 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b16 (t := 2) (rises (r := 482) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c222 : ¬ W m 482 3 4 → ¬ E m 3 1 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 a3 => b16 (t := 3) (rises (r := 482) (i := 4) (b := 1) (by decide) (by decide) a0 (f14 h)) a1 a2 a3

theorem c223 : E m 0 4 6 → ¬ W m 336 1 4 → False :=
  fun a0 a1 => G2 336 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c224 : E m 0 5 6 → ¬ W m 336 1 6 → False :=
  fun a0 a1 => G4 336 0 5 6 lt56 lt69 a0 a1 rfl

theorem c225 : ¬ W m 336 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b19 (t := 0) (drops (r := 336) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c226 : ¬ W m 336 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b20 (t := 0) (drops (r := 336) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c227 : E m 1 4 6 → ¬ W m 336 2 4 → W m 336 1 4 → W m 336 1 6 → False :=
  fun a0 a1 a2 a3 => G2 336 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c228 : W m 336 1 4 → ¬ W m 336 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b19 (t := 1) (drops (r := 336) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c229 : W m 336 2 4 → ¬ W m 336 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b19 (t := 2) (drops (r := 336) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c230 : E m 3 4 5 → W m 336 3 4 → False :=
  fun a0 a1 => G3 336 3 4 5 lt45 lt59 a0 (f15 h) a1

theorem c231 : E m 0 4 5 → ¬ W m 304 1 4 → False :=
  fun a0 a1 => G2 304 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c232 : ¬ W m 304 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b19 (t := 0) (drops (r := 304) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c233 : ¬ W m 304 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b21 (t := 0) (drops (r := 304) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c234 : E m 1 4 6 → ¬ W m 304 2 6 → W m 304 1 4 → False :=
  fun a0 a1 a2 => G3 304 1 4 6 lt46 lt69 a0 a1 a2

theorem c235 : W m 304 1 4 → ¬ W m 304 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b19 (t := 1) (drops (r := 304) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c236 : W m 304 1 5 → ¬ W m 304 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → False :=
  fun a0 a1 a2 a3 => b21 (t := 1) (drops (r := 304) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c237 : E m 2 5 6 → ¬ W m 304 3 5 → W m 304 2 5 → W m 304 2 6 → False :=
  fun a0 a1 a2 a3 => G2 304 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c238 : W m 304 2 4 → ¬ W m 304 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b19 (t := 2) (drops (r := 304) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c239 : E m 3 4 5 → W m 304 3 4 → False :=
  fun a0 a1 => G3 304 3 4 5 lt45 lt59 a0 (f16 h) a1

theorem c240 : E m 3 4 5 → W m 304 3 5 → False :=
  fun a0 a1 => G4 304 3 4 5 lt45 lt59 a0 (f16 h) a1

theorem c241 : E m 0 3 4 → W m 486 1 4 → False :=
  fun a0 a1 => G5 486 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c242 : ¬ W m 486 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b8 (t := 0) (drops (r := 486) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c243 : E m 1 2 3 → ¬ W m 486 2 3 → W m 486 1 2 → False :=
  fun a0 a1 a2 => G3 486 1 2 3 lt23 lt39 a0 a1 a2

theorem c244 : ¬ W m 486 1 4 → W m 486 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b16 (t := 1) (rises (r := 486) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c245 : E m 2 1 2 → W m 486 3 1 → ¬ W m 486 2 2 → False :=
  fun a0 a1 a2 => G1 486 2 1 2 lt12 lt29 a0 a1 a2

theorem c246 : E m 2 3 4 → W m 486 3 3 → ¬ W m 486 2 4 → False :=
  fun a0 a1 a2 => G1 486 2 3 4 lt34 lt49 a0 a1 a2

theorem c247 : E m 2 3 4 → ¬ W m 486 3 4 → W m 486 2 3 → False :=
  fun a0 a1 a2 => G3 486 2 3 4 lt34 lt49 a0 a1 a2

theorem c248 : W m 486 2 2 → ¬ W m 486 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b8 (t := 2) (drops (r := 486) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c249 : ¬ W m 486 2 4 → W m 486 3 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b16 (t := 2) (rises (r := 486) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c250 : E m 3 1 3 → ¬ W m 486 3 1 → ¬ W m 486 3 3 → False :=
  fun a0 a1 a2 => G5 486 3 1 3 lt13 lt39 a0 (f17 h) a1 a2

theorem c251 : E m 3 2 4 → W m 486 3 2 → W m 486 3 4 → False :=
  fun a0 a1 a2 => G2 486 3 2 4 lt24 lt49 a0 (f18 h) a1 a2

theorem c252 : E m 3 3 4 → ¬ W m 486 3 4 → False :=
  fun a0 a1 => G1 486 3 3 4 lt34 lt49 a0 (f17 h) a1

theorem c253 : W m 486 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → False :=
  fun a0 a1 a2 => b8 (t := 3) (drops (r := 486) (i := 2) (b := 4) (by decide) (by decide) a0 (f18 h)) a1 a2

theorem c254 : ¬ W m 486 3 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 => b17 (t := 3) (rises (r := 486) (i := 3) (b := 1) (by decide) (by decide) a0 (f17 h)) a1 a2

theorem c255 : E m 0 2 3 → ¬ W m 468 1 3 → False :=
  fun a0 a1 => G3 468 0 2 3 lt23 lt39 a0 a1 rfl

theorem c256 : E m 0 3 5 → W m 468 1 5 → False :=
  fun a0 a1 => G5 468 0 3 5 lt35 lt59 a0 a1 bitZero bitZero

theorem c257 : ¬ W m 468 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b0 (t := 0) (drops (r := 468) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c258 : W m 468 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 => b22 (t := 0) (rises (r := 468) (i := 5) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c259 : E m 1 4 5 → W m 468 2 4 → ¬ W m 468 1 5 → False :=
  fun a0 a1 a2 => G1 468 1 4 5 lt45 lt59 a0 a1 a2

theorem c260 : W m 468 1 3 → ¬ W m 468 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b23 (t := 1) (drops (r := 468) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c261 : W m 468 1 4 → ¬ W m 468 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b0 (t := 1) (drops (r := 468) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c262 : ¬ W m 468 1 5 → W m 468 2 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b22 (t := 1) (rises (r := 468) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c263 : E m 2 3 4 → ¬ W m 468 3 3 → W m 468 2 3 → W m 468 2 4 → False :=
  fun a0 a1 a2 a3 => G2 468 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c264 : ¬ W m 468 2 4 → W m 468 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b10 (t := 2) (rises (r := 468) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c265 : ¬ W m 468 2 5 → W m 468 3 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b22 (t := 2) (rises (r := 468) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c266 : E m 3 4 5 → ¬ W m 468 3 4 → False :=
  fun a0 a1 => G0 468 3 4 5 lt45 lt59 a0 (f19 h) a1

theorem c267 : E m 3 4 5 → ¬ W m 468 3 5 → False :=
  fun a0 a1 => G1 468 3 4 5 lt45 lt59 a0 (f19 h) a1

theorem c268 : W m 468 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b23 (t := 3) (drops (r := 468) (i := 3) (b := 5) (by decide) (by decide) a0 (f20 h)) a1 a2

theorem c269 : ¬ W m 272 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b19 (t := 0) (drops (r := 272) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c270 : W m 272 1 4 → ¬ W m 272 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b19 (t := 1) (drops (r := 272) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c271 : E m 2 4 5 → ¬ W m 272 3 5 → W m 272 2 4 → False :=
  fun a0 a1 a2 => G3 272 2 4 5 lt45 lt59 a0 a1 a2

theorem c272 : E m 2 4 6 → ¬ W m 272 3 6 → W m 272 2 4 → False :=
  fun a0 a1 a2 => G3 272 2 4 6 lt46 lt69 a0 a1 a2

theorem c273 : E m 3 5 6 → W m 272 3 5 → False :=
  fun a0 a1 => G3 272 3 5 6 lt56 lt69 a0 (f21 h) a1

theorem c274 : E m 3 5 6 → W m 272 3 6 → False :=
  fun a0 a1 => G4 272 3 5 6 lt56 lt69 a0 (f21 h) a1

theorem c275 : E m 0 5 6 → ¬ W m 368 1 5 → False :=
  fun a0 a1 => G2 368 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c276 : ¬ W m 368 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b19 (t := 0) (drops (r := 368) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c277 : E m 1 4 5 → ¬ W m 368 2 4 → W m 368 1 4 → W m 368 1 5 → False :=
  fun a0 a1 a2 a3 => G2 368 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c278 : W m 368 2 4 → ¬ W m 368 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b19 (t := 2) (drops (r := 368) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c279 : W m 368 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → ¬ E m 3 4 7 → False :=
  fun a0 a1 a2 a3 => b19 (t := 3) (drops (r := 368) (i := 4) (b := 7) (by decide) (by decide) a0 (f22 h)) a1 a2 a3

theorem c280 : E m 0 2 4 → W m 491 1 4 → False :=
  fun a0 a1 => G5 491 0 2 4 lt24 lt49 a0 a1 bitZero bitZero

theorem c281 : W m 491 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b24 (t := 0) (rises (r := 491) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c282 : E m 1 3 4 → W m 491 2 3 → ¬ W m 491 1 4 → False :=
  fun a0 a1 a2 => G1 491 1 3 4 lt34 lt49 a0 a1 a2

theorem c283 : ¬ W m 491 1 4 → W m 491 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b24 (t := 1) (rises (r := 491) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c284 : E m 2 3 4 → W m 491 3 3 → ¬ W m 491 2 3 → False :=
  fun a0 a1 a2 => G0 491 2 3 4 lt34 lt49 a0 a1 a2

theorem c285 : E m 2 3 4 → W m 491 3 3 → ¬ W m 491 2 4 → False :=
  fun a0 a1 a2 => G1 491 2 3 4 lt34 lt49 a0 a1 a2

theorem c286 : E m 3 2 3 → ¬ W m 491 3 3 → False :=
  fun a0 a1 => G1 491 3 2 3 lt23 lt39 a0 (f23 h) a1

theorem c287 : E m 0 3 4 → ¬ W m 376 1 3 → False :=
  fun a0 a1 => G2 376 0 3 4 lt34 lt49 a0 a1 rfl rfl

theorem c288 : E m 0 3 4 → ¬ W m 376 1 4 → False :=
  fun a0 a1 => G3 376 0 3 4 lt34 lt49 a0 a1 rfl

theorem c289 : E m 0 4 6 → ¬ W m 376 1 4 → False :=
  fun a0 a1 => G2 376 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c290 : E m 0 4 7 → W m 376 1 4 → False :=
  fun a0 a1 => G1 376 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c291 : E m 0 5 6 → ¬ W m 376 1 5 → False :=
  fun a0 a1 => G2 376 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c292 : E m 0 6 7 → W m 376 1 6 → False :=
  fun a0 a1 => G1 376 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c293 : E m 1 3 4 → ¬ W m 376 2 4 → W m 376 1 4 → False :=
  fun a0 a1 a2 => G4 376 1 3 4 lt34 lt49 a0 a1 a2

theorem c294 : E m 1 4 5 → ¬ W m 376 2 4 → W m 376 1 4 → W m 376 1 5 → False :=
  fun a0 a1 a2 a3 => G2 376 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c295 : E m 1 4 6 → W m 376 2 4 → ¬ W m 376 1 6 → False :=
  fun a0 a1 a2 => G1 376 1 4 6 lt46 lt69 a0 a1 a2

theorem c296 : W m 376 1 3 → ¬ W m 376 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → ¬ E m 1 3 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b25 (t := 1) (drops (r := 376) (i := 3) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c297 : ¬ W m 376 1 4 → W m 376 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b4 (t := 1) (rises (r := 376) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c298 : E m 2 3 4 → ¬ W m 376 3 3 → W m 376 2 3 → W m 376 2 4 → False :=
  fun a0 a1 a2 a3 => G2 376 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c299 : ¬ W m 376 2 4 → W m 376 3 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b4 (t := 2) (rises (r := 376) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c300 : E m 3 4 5 → ¬ W m 376 3 4 → False :=
  fun a0 a1 => G0 376 3 4 5 lt45 lt59 a0 (f24 h) a1

theorem c301 : W m 376 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → ¬ E m 3 3 6 → ¬ E m 3 3 7 → False :=
  fun a0 a1 a2 a3 a4 => b25 (t := 3) (drops (r := 376) (i := 3) (b := 7) (by decide) (by decide) a0 (f25 h)) a1 a2 a3 a4

theorem c302 : ¬ W m 376 3 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b4 (t := 3) (rises (r := 376) (i := 4) (b := 3) (by decide) (by decide) a0 (f24 h)) a1

theorem c303 : E m 0 2 4 → W m 495 1 2 → False :=
  fun a0 a1 => G1 495 0 2 4 lt24 lt49 a0 a1 bitZero

theorem c304 : E m 0 2 4 → ¬ W m 495 1 4 → False :=
  fun a0 a1 => G3 495 0 2 4 lt24 lt49 a0 a1 rfl

theorem c305 : E m 0 3 4 → ¬ W m 495 1 4 → False :=
  fun a0 a1 => G3 495 0 3 4 lt34 lt49 a0 a1 rfl

theorem c306 : W m 495 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b24 (t := 0) (rises (r := 495) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c307 : E m 1 2 3 → W m 495 2 2 → ¬ W m 495 1 2 → False :=
  fun a0 a1 a2 => G0 495 1 2 3 lt23 lt39 a0 a1 a2

theorem c308 : E m 1 3 4 → W m 495 2 3 → ¬ W m 495 1 4 → False :=
  fun a0 a1 a2 => G1 495 1 3 4 lt34 lt49 a0 a1 a2

theorem c309 : W m 495 1 4 → ¬ W m 495 2 4 → False :=
  fun a0 a1 => b12 (t := 1) (drops (r := 495) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c310 : ¬ W m 495 1 4 → W m 495 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b24 (t := 1) (rises (r := 495) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c311 : E m 2 1 2 → W m 495 3 1 → ¬ W m 495 2 2 → False :=
  fun a0 a1 a2 => G1 495 2 1 2 lt12 lt29 a0 a1 a2

theorem c312 : E m 2 1 3 → W m 495 3 1 → ¬ W m 495 2 3 → False :=
  fun a0 a1 a2 => G1 495 2 1 3 lt13 lt39 a0 a1 a2

theorem c313 : E m 2 2 3 → W m 495 3 2 → ¬ W m 495 2 3 → False :=
  fun a0 a1 a2 => G1 495 2 2 3 lt23 lt39 a0 a1 a2

theorem c314 : E m 2 2 4 → W m 495 3 2 → ¬ W m 495 2 4 → False :=
  fun a0 a1 a2 => G1 495 2 2 4 lt24 lt49 a0 a1 a2

theorem c315 : E m 2 3 4 → W m 495 3 3 → ¬ W m 495 2 3 → False :=
  fun a0 a1 a2 => G0 495 2 3 4 lt34 lt49 a0 a1 a2

theorem c316 : E m 2 3 4 → W m 495 3 3 → ¬ W m 495 2 4 → False :=
  fun a0 a1 a2 => G1 495 2 3 4 lt34 lt49 a0 a1 a2

theorem c317 : E m 3 1 2 → ¬ W m 495 3 2 → False :=
  fun a0 a1 => G1 495 3 1 2 lt12 lt29 a0 (f26 h) a1

theorem c318 : E m 3 1 3 → ¬ W m 495 3 1 → False :=
  fun a0 a1 => G0 495 3 1 3 lt13 lt39 a0 (f26 h) a1

theorem c319 : E m 3 1 3 → ¬ W m 495 3 3 → False :=
  fun a0 a1 => G1 495 3 1 3 lt13 lt39 a0 (f26 h) a1

theorem c320 : E m 3 1 4 → ¬ W m 495 3 1 → False :=
  fun a0 a1 => G0 495 3 1 4 lt14 lt49 a0 (f26 h) a1

theorem c321 : E m 3 2 3 → ¬ W m 495 3 3 → False :=
  fun a0 a1 => G1 495 3 2 3 lt23 lt39 a0 (f27 h) a1

theorem c322 : E m 0 3 4 → ¬ W m 360 1 4 → False :=
  fun a0 a1 => G3 360 0 3 4 lt34 lt49 a0 a1 rfl

theorem c323 : E m 0 5 6 → ¬ W m 360 1 5 → False :=
  fun a0 a1 => G2 360 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c324 : E m 1 4 5 → ¬ W m 360 2 4 → W m 360 1 4 → W m 360 1 5 → False :=
  fun a0 a1 a2 a3 => G2 360 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c325 : E m 1 4 5 → ¬ W m 360 2 5 → W m 360 1 4 → False :=
  fun a0 a1 a2 => G3 360 1 4 5 lt45 lt59 a0 a1 a2

theorem c326 : E m 2 3 4 → ¬ W m 360 3 4 → W m 360 2 4 → False :=
  fun a0 a1 a2 => G4 360 2 3 4 lt34 lt49 a0 a1 a2

theorem c327 : E m 2 4 5 → ¬ W m 360 3 4 → W m 360 2 4 → W m 360 2 5 → False :=
  fun a0 a1 a2 a3 => G2 360 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c328 : W m 360 2 4 → ¬ W m 360 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b19 (t := 2) (drops (r := 360) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c329 : E m 3 3 4 → W m 360 3 4 → False :=
  fun a0 a1 => G4 360 3 3 4 lt34 lt49 a0 (f28 h) a1

theorem c330 : W m 360 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → ¬ E m 3 4 7 → False :=
  fun a0 a1 a2 a3 => b19 (t := 3) (drops (r := 360) (i := 4) (b := 7) (by decide) (by decide) a0 (f28 h)) a1 a2 a3

theorem c331 : E m 0 3 4 → W m 487 1 4 → False :=
  fun a0 a1 => G5 487 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c332 : E m 1 2 4 → W m 487 2 2 → ¬ W m 487 1 4 → False :=
  fun a0 a1 a2 => G1 487 1 2 4 lt24 lt49 a0 a1 a2

theorem c333 : ¬ W m 487 1 4 → W m 487 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b24 (t := 1) (rises (r := 487) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c334 : E m 2 2 4 → W m 487 3 2 → ¬ W m 487 2 2 → False :=
  fun a0 a1 a2 => G0 487 2 2 4 lt24 lt49 a0 a1 a2

theorem c335 : E m 2 2 4 → W m 487 3 2 → ¬ W m 487 2 4 → False :=
  fun a0 a1 a2 => G1 487 2 2 4 lt24 lt49 a0 a1 a2

theorem c336 : E m 2 3 4 → W m 487 3 3 → ¬ W m 487 2 4 → False :=
  fun a0 a1 a2 => G1 487 2 3 4 lt34 lt49 a0 a1 a2

theorem c337 : ¬ W m 487 2 4 → W m 487 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b24 (t := 2) (rises (r := 487) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c338 : E m 3 2 3 → ¬ W m 487 3 2 → False :=
  fun a0 a1 => G0 487 3 2 3 lt23 lt39 a0 (f29 h) a1

theorem c339 : E m 3 2 3 → ¬ W m 487 3 3 → False :=
  fun a0 a1 => G1 487 3 2 3 lt23 lt39 a0 (f29 h) a1

theorem c340 : E m 3 2 4 → ¬ W m 487 3 2 → False :=
  fun a0 a1 => G0 487 3 2 4 lt24 lt49 a0 (f29 h) a1

theorem c341 : E m 3 2 4 → ¬ W m 487 3 4 → False :=
  fun a0 a1 => G1 487 3 2 4 lt24 lt49 a0 (f29 h) a1

theorem c342 : E m 0 1 2 → W m 489 1 2 → False :=
  fun a0 a1 => G5 489 0 1 2 lt12 lt29 a0 a1 bitZero bitZero

theorem c343 : W m 489 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b24 (t := 0) (rises (r := 489) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c344 : E m 1 2 4 → W m 489 2 4 → ¬ W m 489 1 2 → ¬ W m 489 1 4 → False :=
  fun a0 a1 a2 a3 => G5 489 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c345 : ¬ W m 489 2 4 → W m 489 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b24 (t := 2) (rises (r := 489) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c346 : E m 3 3 4 → ¬ W m 489 3 4 → False :=
  fun a0 a1 => G1 489 3 3 4 lt34 lt49 a0 (f30 h) a1

theorem c347 : E m 0 1 4 → W m 493 1 4 → False :=
  fun a0 a1 => G5 493 0 1 4 lt14 lt49 a0 a1 bitZero bitZero

theorem c348 : ¬ W m 493 1 4 → W m 493 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b24 (t := 1) (rises (r := 493) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c349 : E m 2 3 4 → W m 493 3 3 → ¬ W m 493 2 4 → False :=
  fun a0 a1 a2 => G1 493 2 3 4 lt34 lt49 a0 a1 a2

theorem c350 : E m 3 2 3 → ¬ W m 493 3 3 → False :=
  fun a0 a1 => G1 493 3 2 3 lt23 lt39 a0 (f31 h) a1

theorem c351 : E m 0 1 2 → W m 481 1 2 → False :=
  fun a0 a1 => G5 481 0 1 2 lt12 lt29 a0 a1 bitZero bitZero

theorem c352 : E m 0 1 3 → W m 481 1 3 → False :=
  fun a0 a1 => G5 481 0 1 3 lt13 lt39 a0 a1 bitZero bitZero

theorem c353 : E m 0 1 4 → W m 481 1 4 → False :=
  fun a0 a1 => G5 481 0 1 4 lt14 lt49 a0 a1 bitZero bitZero

theorem c354 : E m 0 2 3 → W m 481 1 3 → False :=
  fun a0 a1 => G5 481 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c355 : E m 0 2 4 → W m 481 1 4 → False :=
  fun a0 a1 => G5 481 0 2 4 lt24 lt49 a0 a1 bitZero bitZero

theorem c356 : E m 0 3 4 → W m 481 1 4 → False :=
  fun a0 a1 => G5 481 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c357 : E m 1 2 4 → W m 481 2 4 → ¬ W m 481 1 2 → ¬ W m 481 1 4 → False :=
  fun a0 a1 a2 a3 => G5 481 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c358 : E m 1 3 4 → W m 481 2 4 → ¬ W m 481 1 3 → ¬ W m 481 1 4 → False :=
  fun a0 a1 a2 a3 => G5 481 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c359 : ¬ W m 481 2 4 → W m 481 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b24 (t := 2) (rises (r := 481) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c360 : ¬ W m 481 3 4 → ¬ E m 3 0 4 → ¬ E m 3 1 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b24 (t := 3) (rises (r := 481) (i := 4) (b := 0) (by decide) (by decide) a0 (f32 h)) a1 a2 a3 a4

theorem c361 : E m 0 0 4 → ¬ W m 449 1 4 → False :=
  fun a0 a1 => G3 449 0 0 4 lt04 lt49 a0 a1 rfl

theorem c362 : W m 449 1 4 → ¬ W m 449 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b0 (t := 1) (drops (r := 449) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c363 : E m 2 2 4 → ¬ W m 449 3 4 → W m 449 2 4 → False :=
  fun a0 a1 a2 => G4 449 2 2 4 lt24 lt49 a0 a1 a2

theorem c364 : W m 449 2 4 → ¬ W m 449 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b0 (t := 2) (drops (r := 449) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c365 : E m 3 1 4 → W m 449 3 4 → False :=
  fun a0 a1 => G4 449 3 1 4 lt14 lt49 a0 (f33 h) a1

theorem c366 : E m 3 2 4 → W m 449 3 4 → False :=
  fun a0 a1 => G4 449 3 2 4 lt24 lt49 a0 (f33 h) a1

theorem c367 : E m 3 3 4 → W m 449 3 4 → False :=
  fun a0 a1 => G4 449 3 3 4 lt34 lt49 a0 (f33 h) a1

theorem c368 : E m 0 5 6 → W m 468 2 4 → W m 432 2 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c18 h · a0)
    have u1 := (c19 h · a0)
    have u2 := (c20 h · a0)
    have u3 := (c149 h a0 ·)
    have u4 := (c258 h · u0 u1 u2)
    have u5 := yes (c160 h u3 a2 ·)
    exact c259 h u5 a1 u4

theorem c369 : E m 1 4 5 → W m 484 2 4 → ¬ W m 488 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c30 h · a0)
    have u1 := (c33 h · a0)
    have u2 := (c86 h · a2 u1)
    have u3 := yes (c111 h · a1 u0 u1)
    have u4 := yes (c83 h u2 ·)
    exact c101 h u4 u3

theorem c370 : ¬ E m 1 4 5 → ¬ W m 488 2 3 → ¬ W m 464 2 4 → ¬ W m 432 2 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c78 h · a2 a0)
    have u1 := yes (c75 h u0 ·)
    have u2 := (c14 h · u1)
    have u3 := yes (c146 h u1 ·)
    have u4 := yes (c83 h · u2)
    have u5 := yes (c158 h u3 a3 a0 ·)
    have u6 := yes (c86 h u4 a1 ·)
    exact c34 h u6 u5

theorem c371 : ¬ E m 2 3 4 → ¬ W m 464 2 4 → ¬ W m 432 2 4 → ¬ W m 500 3 2 → W m 484 3 4 → ¬ E m 3 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c121 h · a5)
    have u1 := (c89 h · a5)
    have u2 := (c117 h · u0 a0)
    have u3 := (c88 h · u1 a0)
    have u4 := yes (c370 h · u3 a1 a2)
    have u5 := (c33 h · u4)
    have u6 := (c369 h u4 · u3)
    have u7 := (c109 h · u2 u5)
    have u8 := yes (c118 h u6 a4 · a0)
    have u9 := (c98 h · u7)
    have u10 := (c41 h · u8)
    have u11 := yes (c114 h u8 a4 · u6)
    have u12 := yes (c90 h · u9)
    have u13 := (c92 h · a3 u10)
    have u14 := (c105 h · u11 u7)
    exact c91 h u12 u13 u14

theorem c372 : E m 0 3 4 → E m 1 3 4 → W m 484 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c100 h a0 ·)
    have u1 := (c101 h a0 ·)
    exact c107 h a1 a2 u0 u1

theorem c373 : ¬ W m 484 1 4 → ¬ E m 0 1 4 → E m 1 3 4 → W m 484 2 4 → W m 482 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c372 h · a2 a3)
    have u1 := (c99 h · a0)
    have u2 := yes (c107 h a2 a3 · a0)
    have u3 := (c215 h · a1 u1 u0)
    have u4 := yes (c103 h u2 ·)
    have u5 := yes (c218 h a2 a4 · u3)
    exact c209 h u4 u5

theorem c374 : E m 2 3 4 → ¬ W m 486 2 4 → ¬ W m 494 1 3 → ¬ W m 492 1 3 → E m 3 1 3 → ¬ W m 486 3 2 → W m 492 3 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c58 h · a4)
    have u1 := yes (c207 h · u0)
    have u2 := (c42 h · a0)
    have u3 := (c49 h · a0)
    have u4 := yes (c139 h a0 a6 ·)
    have u5 := (c246 h a0 · a1)
    have u6 := (c248 h · a5 u2 u3)
    have u7 := yes (c136 h a3 u4 ·)
    have u8 := yes (c250 h a4 · u5)
    have u9 := (c197 h u7 · a2)
    have u10 := (c245 h · u8 u6)
    exact c204 h u9 u1 u10

theorem c375 : E m 1 3 4 → ¬ W m 336 2 4 → ¬ E m 0 4 5 → ¬ W m 432 2 4 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c34 h a0 ·)
    have u1 := (c35 h a0 ·)
    have u2 := (c158 h · a3 a4 u0)
    have u3 := (c228 h · a1 a4 u0 u1)
    have u4 := yes (c151 h u2 a2 ·)
    exact c223 h u4 u3

theorem c376 : W m 487 3 2 → ¬ E m 1 1 4 → ¬ E m 1 0 4 → ¬ W m 487 1 4 → ¬ E m 1 3 4 → E m 2 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c334 h a5 a0 ·)
    have u1 := yes (c335 h a5 a0 ·)
    have u2 := (c332 h · u0 a3)
    exact c333 h a3 u1 a2 a1 u2 a4

theorem c377 : ¬ W m 432 2 4 → W m 376 2 4 → ¬ W m 488 2 3 → E m 2 2 4 → ¬ E m 1 4 5 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c52 h a3 ·)
    have u1 := (c51 h a3 ·)
    have u2 := yes (c370 h a4 a2 · a0)
    have u3 := yes (c79 h · u2)
    have u4 := yes (c80 h u2 · a5)
    have u5 := (c74 h · u3)
    have u6 := yes (c81 h u4 ·)
    have u7 := (c230 h u6 ·)
    have u8 := (c229 h · u7 a5 u1 u0)
    have u9 := (c375 h · u8 u5 a0 a4)
    have u10 := (c86 h · a2 u9)
    have u11 := yes (c297 h · a1 u9)
    have u12 := yes (c83 h u10 ·)
    have u13 := (c290 h · u11)
    have u14 := (c15 h u12 ·)
    have u15 := yes (c225 h · u5 u14 u13)
    have u16 := yes (c151 h · u5 u14)
    have u17 := yes (c158 h u16 a0 a4 ·)
    have u18 := (c227 h u17 u8 u15 ·)
    have u19 := yes (c295 h u17 a1 ·)
    have u20 := yes (c226 h u18 ·)
    exact c292 h u20 u19

theorem c378 : E m 2 2 4 → ¬ W m 494 2 4 → ¬ W m 495 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c314 h a0 · a2)
    have u1 := (c201 h a0 · a1)
    have u2 := (c317 h · u0)
    exact c207 h u1 u2

theorem c379 : ¬ E m 2 3 4 → ¬ E m 2 2 4 → ¬ W m 492 2 4 → ¬ W m 376 2 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c299 h a3 · a0)
    have u1 := (c142 h a2 · a1 a0)
    have u2 := yes (c302 h u0 ·)
    exact c144 h u2 u1

theorem c380 : E m 0 4 7 → E m 1 4 6 → ¬ E m 1 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c31 h · a1)
    have u1 := (c28 h · a1)
    have u2 := (c25 h · a1)
    have u3 := (c6 h · a0)
    have u4 := (c9 h · a0)
    have u5 := (c13 h · a0)
    have u6 := (c16 h · a0)
    have u7 := (c290 h a0 ·)
    have u8 := (c306 h · u3 u4 u5 u6)
    have u9 := (c195 h · u4 u5 u6)
    have u10 := (c134 h · u5 u6)
    have u11 := (c297 h u7 · a2)
    have u12 := (c310 h u8 · u2 u1 u0 a2)
    have u13 := (c199 h u9 · u1 u0 a2)
    have u14 := (c138 h u10 · u0 a2)
    have u15 := (c378 h · u13 u12)
    have u16 := yes (c379 h · u15 u14 u11)
    have u17 := (c140 h u16 · u14)
    have u18 := (c316 h u16 · u12)
    have u19 := yes (c145 h u17 ·)
    exact c321 h u19 u18

theorem c381 : E m 2 3 4 → ¬ W m 492 2 4 → ¬ W m 495 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c140 h a0 · a1)
    have u1 := (c316 h a0 · a2)
    have u2 := yes (c145 h u0 ·)
    exact c321 h u2 u1

theorem c382 : ¬ W m 495 2 4 → ¬ E m 2 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c309 h · a0)
    have u1 := (c304 h · u0)
    have u2 := (c305 h · u0)
    have u3 := (c134 h · u1 u2)
    have u4 := yes (c83 h · u2)
    have u5 := (c138 h u3 · a2 a3)
    have u6 := yes (c86 h u4 · a3)
    have u7 := (c381 h · u5 a0)
    have u8 := yes (c88 h u6 · u7)
    have u9 := (c142 h u5 · a1 u7)
    have u10 := yes (c89 h u8 ·)
    exact c144 h u10 u9

theorem c383 : ¬ W m 492 2 4 → ¬ E m 2 3 4 → ¬ E m 2 2 4 → ¬ E m 1 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c137 h · a0)
    have u1 := (c142 h a0 · a2 a1)
    have u2 := (c133 h · u0)
    have u3 := (c144 h · u1)
    have u4 := yes (c83 h · u2)
    have u5 := (c89 h · u3)
    have u6 := yes (c86 h u4 · a3)
    exact c88 h u6 u5 a1

theorem c384 : ¬ E m 0 3 4 → ¬ E m 2 3 4 → ¬ E m 2 2 4 → E m 1 4 6 → ¬ E m 1 3 4 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c31 h · a3)
    have u1 := yes (c383 h · a1 a2 a4)
    have u2 := yes (c138 h · u1 u0 a4)
    have u3 := (c28 h · a3)
    have u4 := yes (c83 h · a0)
    have u5 := yes (c134 h u2 · a0)
    have u6 := yes (c86 h u4 · a4)
    have u7 := (c176 h u5 ·)
    have u8 := yes (c186 h u5 ·)
    have u9 := yes (c88 h u6 · a1)
    have u10 := (c181 h u7 · u3 u0 a4)
    have u11 := yes (c189 h u8 · a5)
    have u12 := yes (c89 h u9 ·)
    have u13 := yes (c184 h u12 ·)
    have u14 := (c192 h u12 ·)
    have u15 := yes (c183 h u10 u13 · a2 a1)
    have u16 := yes (c191 h u11 u14 ·)
    exact c46 h u15 u16

theorem c385 : E m 3 3 4 → ¬ W m 486 2 4 → ¬ E m 2 3 4 → ¬ E m 2 2 4 → W m 464 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c68 h a0 ·)
    have u1 := yes (c252 h a0 ·)
    have u2 := (c81 h · u0)
    have u3 := yes (c249 h a1 u1 · a3 a2)
    have u4 := yes (c80 h a4 u2 ·)
    exact c46 h u3 u4

theorem c386 : ¬ E m 2 3 4 → ¬ E m 2 2 4 → E m 1 4 6 → W m 464 2 4 → ¬ E m 1 3 4 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c31 h · a2)
    have u1 := (c28 h · a2)
    have u2 := yes (c384 h · a0 a1 a2 a4 a5)
    have u3 := (c3 h · u2)
    have u4 := (c10 h · u2)
    have u5 := (c101 h u2 ·)
    have u6 := (c241 h u2 ·)
    have u7 := yes (c90 h · u3)
    have u8 := yes (c102 h · u3 u4)
    have u9 := (c111 h u5 · u0 a4)
    have u10 := (c244 h u6 · u1 u0 a4)
    have u11 := (c118 h u9 · a1 a0)
    have u12 := (c385 h · u10 a0 a1 a3)
    have u13 := (c121 h · u12)
    have u14 := yes (c122 h u11 · u12)
    have u15 := (c117 h · u13 a0)
    have u16 := (c59 h · u14)
    have u17 := yes (c120 h u14 · u11)
    have u18 := (c106 h · u15 u8)
    have u19 := (c93 h · u16)
    have u20 := (c112 h · u17 u15)
    have u21 := yes (c91 h u7 · u18)
    exact c92 h u21 u19 u20

theorem c387 : E m 2 3 4 → W m 336 2 4 → W m 464 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c53 h a0 ·)
    have u1 := (c54 h a0 ·)
    have u2 := (c55 h a0 ·)
    have u3 := yes (c80 h a2 · u0)
    have u4 := yes (c229 h a1 · u0 u1 u2)
    have u5 := yes (c81 h u3 ·)
    exact c230 h u5 u4

theorem c388 : E m 1 4 6 → ¬ E m 0 4 5 → ¬ E m 1 3 4 → W m 432 2 4 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c75 h · a1)
    have u1 := yes (c78 h u0 · a4)
    have u2 := yes (c159 h · a3)
    have u3 := (c148 h · u2)
    have u4 := yes (c156 h a0 a3 ·)
    have u5 := yes (c153 h u4 u3 ·)
    have u6 := yes (c224 h u5 ·)
    have u7 := (c380 h · a0 a2)
    have u8 := yes (c225 h · a1 u3 u7)
    have u9 := yes (c227 h a0 · u8 u6)
    have u10 := (c387 h · u9 u1)
    have u11 := yes (c386 h u10 · a0 u1 a2 a4)
    have u12 := (c50 h u11 ·)
    have u13 := (c51 h u11 ·)
    have u14 := (c52 h u11 ·)
    have u15 := yes (c80 h u1 · u12)
    have u16 := yes (c229 h u9 · u12 u13 u14)
    have u17 := yes (c81 h u15 ·)
    exact c230 h u17 u16

theorem c389 : E m 2 2 4 → W m 400 2 4 → W m 464 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c50 h a0 ·)
    have u1 := (c51 h a0 ·)
    have u2 := yes (c80 h a2 · u0)
    have u3 := yes (c128 h a1 · u0 u1)
    have u4 := yes (c81 h u2 ·)
    exact c130 h u4 u3

theorem c390 : ¬ E m 2 4 5 → ¬ E m 2 3 4 → W m 400 2 4 → W m 464 2 4 → ¬ E m 1 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c389 h · a2 a3)
    have u1 := yes (c80 h a3 · a0)
    have u2 := yes (c81 h u1 ·)
    have u3 := (c63 h · u2)
    have u4 := (c64 h · u2)
    have u5 := (c65 h · u2)
    have u6 := (c68 h · u2)
    have u7 := (c130 h u2 ·)
    have u8 := yes (c222 h · u4 u5 u6)
    have u9 := yes (c360 h · u3 u4 u5 u6)
    have u10 := (c89 h · u6)
    have u11 := yes (c122 h · u5 u6)
    have u12 := yes (c128 h a2 u7 a0 ·)
    have u13 := (c88 h · u10 a1)
    have u14 := yes (c118 h · u11 u0 a1)
    have u15 := (c45 h · u12)
    have u16 := (c47 h · u12)
    have u17 := (c86 h · u13 a4)
    have u18 := yes (c359 h · u9 u15 u16 u0 a1)
    have u19 := yes (c221 h · u8 u16 u0 a1)
    have u20 := yes (c83 h u17 ·)
    have u21 := (c101 h u20 ·)
    have u22 := (c212 h u20 ·)
    have u23 := (c356 h u20 ·)
    have u24 := yes (c111 h u21 u14 · a4)
    have u25 := yes (c217 h u24 u19 · u22)
    have u26 := yes (c357 h u24 u18 · u23)
    have u27 := yes (c213 h u25 ·)
    exact c351 h u27 u26

theorem c391 : ¬ E m 3 3 4 → ¬ E m 2 3 4 → ¬ E m 1 4 6 → ¬ E m 0 4 5 → ¬ E m 1 3 4 → ¬ E m 0 4 6 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c75 h · a3)
    have u1 := yes (c78 h u0 · a6)
    have u2 := yes (c124 h · a3 a5)
    have u3 := yes (c125 h u2 · a6 a2)
    have u4 := yes (c390 h · a1 u3 u1 a4)
    have u5 := yes (c127 h u4 · u3)
    have u6 := yes (c131 h u5 ·)
    have u7 := (c273 h u6 ·)
    have u8 := (c271 h u4 u7 ·)
    have u9 := (c46 h · u4)
    have u10 := (c44 h · u4)
    have u11 := (c389 h · u3 u1)
    have u12 := (c89 h · a0)
    have u13 := yes (c302 h · a0)
    have u14 := (c88 h · u12 a1)
    have u15 := yes (c299 h · u13 a1)
    have u16 := (c86 h · u14 a4)
    have u17 := yes (c297 h · u15 a4)
    have u18 := yes (c83 h u16 ·)
    have u19 := (c290 h · u17)
    have u20 := (c101 h u18 ·)
    have u21 := (c331 h u18 ·)
    have u22 := yes (c269 h · a3 a5 u19)
    have u23 := yes (c270 h u22 u8 a6 a2 ·)
    have u24 := (c26 h · u23)
    have u25 := (c29 h · u23)
    have u26 := (c32 h · u23)
    have u27 := (c111 h u20 · u26 a4)
    have u28 := (c333 h u21 · u24 u25 u26 a4)
    have u29 := (c118 h u27 · u11 a1)
    have u30 := (c337 h u28 · u10 u9 u11 a1)
    have u31 := yes (c122 h u29 · a0)
    exact c341 h u31 u30

theorem c392 : E m 0 3 4 → ¬ E m 1 2 4 → ¬ E m 2 3 4 → ¬ E m 1 4 6 → ¬ E m 0 4 5 → ¬ E m 1 3 4 → ¬ E m 0 4 6 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := yes (c75 h · a4)
    have u1 := yes (c78 h u0 · a7)
    have u2 := yes (c124 h · a4 a6)
    have u3 := yes (c125 h u2 · a7 a3)
    have u4 := (c389 h · u3 u1)
    have u5 := yes (c391 h · a2 a3 a4 a5 a6 a7)
    have u6 := yes (c385 h u5 · a2 u4 u1)
    have u7 := yes (c390 h · a2 u3 u1 a5)
    have u8 := yes (c127 h u7 · u3)
    have u9 := yes (c131 h u8 ·)
    have u10 := (c273 h u9 ·)
    have u11 := (c271 h u7 u10 ·)
    have u12 := (c16 h a0 ·)
    have u13 := (c241 h a0 ·)
    have u14 := yes (c269 h · a4 a6 u12)
    have u15 := yes (c244 h u13 u6 · a1 a5)
    have u16 := yes (c270 h u14 u11 a7 a3 ·)
    exact c29 h u15 u16

theorem c393 : ¬ E m 1 2 4 → ¬ E m 2 3 4 → ¬ E m 1 4 6 → ¬ E m 0 4 5 → ¬ E m 1 3 4 → ¬ E m 0 4 6 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c75 h · a3)
    have u1 := yes (c78 h u0 · a6)
    have u2 := yes (c124 h · a3 a5)
    have u3 := yes (c125 h u2 · a6 a2)
    have u4 := (c389 h · u3 u1)
    have u5 := yes (c390 h · a1 u3 u1 a4)
    have u6 := (c46 h · u5)
    have u7 := yes (c391 h · a1 a2 a3 a4 a5 a6)
    have u8 := yes (c184 h u7 ·)
    have u9 := yes (c183 h · u8 u6 u4 a1)
    have u10 := yes (c127 h u5 · u3)
    have u11 := yes (c131 h u10 ·)
    have u12 := (c273 h u11 ·)
    have u13 := (c271 h u5 u12 ·)
    have u14 := yes (c383 h · a1 u4 a4)
    have u15 := yes (c138 h · u14 a0 a4)
    have u16 := (c392 h · a0 a1 a2 a3 a4 a5 a6)
    have u17 := yes (c134 h u15 · u16)
    have u18 := (c13 h u17 ·)
    have u19 := (c176 h u17 ·)
    have u20 := yes (c269 h · a3 a5 u18)
    have u21 := yes (c181 h u19 u9 · a0 a4)
    have u22 := yes (c270 h u20 u13 a6 a2 ·)
    exact c29 h u21 u22

theorem c394 : ¬ E m 2 3 4 → ¬ E m 1 4 6 → ¬ E m 0 4 5 → ¬ E m 1 3 4 → ¬ E m 0 4 6 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c75 h · a2)
    have u1 := yes (c78 h u0 · a5)
    have u2 := yes (c124 h · a2 a4)
    have u3 := yes (c125 h u2 · a5 a1)
    have u4 := (c389 h · u3 u1)
    have u5 := yes (c390 h · a0 u3 u1 a3)
    have u6 := (c44 h · u5)
    have u7 := (c46 h · u5)
    have u8 := yes (c127 h u5 · u3)
    have u9 := yes (c131 h u8 ·)
    have u10 := (c273 h u9 ·)
    have u11 := (c271 h u5 u10 ·)
    have u12 := yes (c391 h · a0 a1 a2 a3 a4 a5)
    have u13 := yes (c184 h u12 ·)
    have u14 := yes (c346 h u12 ·)
    have u15 := yes (c183 h · u13 u7 u4 a0)
    have u16 := yes (c345 h · u14 u6 u7 u4 a0)
    have u17 := yes (c393 h · a0 a1 a2 a3 a4 a5)
    have u18 := (c32 h u17 ·)
    have u19 := (c270 h · u11 a5 a1 u18)
    have u20 := yes (c269 h u19 a2 a4 ·)
    have u21 := (c6 h · u20)
    have u22 := (c9 h · u20)
    have u23 := (c13 h · u20)
    have u24 := (c16 h · u20)
    have u25 := (c343 h · u21 u22 u23 u24)
    have u26 := (c179 h · u22 u23 u24)
    have u27 := yes (c344 h u17 u16 · u25)
    have u28 := yes (c180 h u17 u15 · u26)
    have u29 := (c342 h · u27)
    exact c178 h u28 u29

theorem c395 : ¬ E m 0 4 5 → ¬ E m 1 3 4 → W m 432 2 4 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c159 h · a2)
    have u1 := (c148 h · u0)
    have u2 := yes (c75 h · a0)
    have u3 := yes (c124 h · a0 u1)
    have u4 := yes (c78 h u2 · a3)
    have u5 := (c388 h · a0 a1 a2 a3)
    have u6 := yes (c125 h u3 · a3 u5)
    have u7 := yes (c394 h · u5 a0 a1 u1 a3)
    have u8 := (c53 h u7 ·)
    have u9 := (c54 h u7 ·)
    have u10 := yes (c80 h u4 · u8)
    have u11 := yes (c128 h u6 · u8 u9)
    have u12 := yes (c81 h u10 ·)
    exact c130 h u12 u11

theorem c396 : E m 1 4 7 → ¬ E m 2 2 4 → ¬ W m 495 1 4 → ¬ E m 1 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c26 h · a0)
    have u1 := (c29 h · a0)
    have u2 := (c32 h · a0)
    have u3 := yes (c382 h · a1 u2 a3)
    exact c310 h a2 u3 u0 u1 u2 a3

theorem c397 : E m 2 3 4 → ¬ E m 1 3 4 → W m 432 2 4 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c159 h · a2)
    have u1 := (c148 h · u0)
    have u2 := yes (c395 h · a1 a2 a3)
    have u3 := (c20 h u2 ·)
    have u4 := (c153 h · u1 u3)
    have u5 := (c156 h · a2 u4)
    have u6 := (c4 h · u2)
    have u7 := (c11 h · u2)
    have u8 := (c14 h · u2)
    have u9 := (c7 h · u2)
    have u10 := (c306 h · u6 u9 u7 u8)
    have u11 := yes (c231 h u2 ·)
    have u12 := yes (c123 h u2 ·)
    have u13 := (c49 h · a0)
    have u14 := (c53 h a0 ·)
    have u15 := (c54 h a0 ·)
    have u16 := (c55 h a0 ·)
    have u17 := yes (c166 h a2 · u14 u15)
    have u18 := (c396 h · u13 u10 a1)
    have u19 := yes (c235 h u11 · a3 u5 u18)
    have u20 := yes (c238 h u19 · u14 u15 u16)
    have u21 := (c239 h · u20)
    have u22 := yes (c173 h · u21)
    have u23 := yes (c172 h u17 u21 ·)
    have u24 := yes (c168 h · u22 u14)
    have u25 := (c73 h u23 ·)
    have u26 := (c171 h u23 u17 ·)
    have u27 := (c157 h · u24 u4)
    have u28 := (c131 h · u25)
    have u29 := (c165 h · u26 u24)
    have u30 := yes (c126 h u12 · u27)
    exact c129 h u30 u28 u29

theorem c398 : ¬ E m 2 4 5 → E m 1 2 4 → ¬ E m 2 2 4 → ¬ W m 432 3 4 → ¬ W m 452 3 4 → W m 490 3 4 → ¬ E m 2 3 4 → ¬ W m 490 1 4 → ¬ E m 0 2 5 → ¬ E m 0 2 4 → W m 432 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have u0 := (c191 h · a4 a0)
    have u1 := yes (c166 h a10 a3 a0 ·)
    have u2 := (c188 h a1 u0 ·)
    have u3 := (c47 h · u1)
    have u4 := yes (c187 h u2 · a9 a8)
    have u5 := yes (c183 h · a5 u3 a2 a6)
    have u6 := (c175 h u4 ·)
    exact c180 h a1 u5 u6 a7

theorem c399 : ¬ E m 2 2 4 → ¬ W m 432 3 4 → W m 489 3 4 → ¬ W m 452 3 4 → W m 490 3 4 → ¬ E m 2 3 4 → ¬ W m 492 1 4 → ¬ W m 490 1 4 → ¬ W m 489 1 4 → ¬ E m 0 2 5 → ¬ E m 0 2 4 → ¬ E m 1 3 4 → W m 432 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    have u0 := yes (c383 h · a5 a0 a11)
    have u1 := yes (c138 h a6 u0 · a11)
    have u2 := yes (c398 h · u1 a0 a1 a3 a4 a5 a7 a9 a10 a12)
    have u3 := (c44 h · u2)
    have u4 := (c46 h · u2)
    have u5 := yes (c183 h · a4 u4 a0 a5)
    have u6 := yes (c345 h · a2 u3 u4 a0 a5)
    have u7 := yes (c180 h u1 u5 · a7)
    have u8 := yes (c344 h u1 u6 · a8)
    have u9 := yes (c178 h u7 ·)
    exact c342 h u9 u8

theorem c400 : ¬ W m 432 3 4 → W m 489 3 4 → W m 432 2 4 → ¬ W m 452 3 4 → W m 490 3 4 → ¬ E m 2 3 4 → ¬ W m 492 1 4 → ¬ W m 490 1 4 → ¬ W m 489 1 4 → ¬ E m 0 2 5 → ¬ E m 0 2 4 → ¬ E m 1 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    have u0 := yes (c399 h · a0 a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a2)
    have u1 := (c50 h u0 ·)
    have u2 := (c51 h u0 ·)
    exact c166 h a2 a0 u1 u2

theorem c401 : ¬ E m 1 3 4 → W m 432 2 4 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c395 h · a0 a1 a2)
    have u1 := (c4 h · u0)
    have u2 := (c7 h · u0)
    have u3 := (c11 h · u0)
    have u4 := (c14 h · u0)
    have u5 := (c17 h · u0)
    have u6 := (c343 h · u1 u2 u3 u4)
    have u7 := (c179 h · u2 u3 u4)
    have u8 := yes (c83 h · u4)
    have u9 := (c134 h · u3 u4)
    have u10 := yes (c86 h u8 · a0)
    have u11 := (c397 h · a0 a1 a2)
    have u12 := yes (c88 h u10 · u11)
    have u13 := yes (c89 h u12 ·)
    have u14 := (c68 h u13 ·)
    have u15 := (c69 h u13 ·)
    have u16 := yes (c184 h u13 ·)
    have u17 := (c192 h u13 ·)
    have u18 := yes (c346 h u13 ·)
    have u19 := (c172 h · u14 u15)
    exact c400 h u19 u18 a1 u17 u16 u11 u9 u7 u6 u5 u3 a0

theorem c402 : E m 2 2 3 → ¬ W m 495 2 3 → ¬ W m 494 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c200 h a0 · a2)
    have u1 := (c313 h a0 · a1)
    have u2 := yes (c207 h u0 ·)
    exact c317 h u2 u1

theorem c403 : E m 2 2 4 → ¬ W m 432 3 4 → W m 432 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c50 h a0 ·)
    have u1 := (c51 h a0 ·)
    exact c166 h a2 a1 u0 u1

theorem c404 : ¬ W m 495 2 3 → ¬ W m 492 2 3 → ¬ W m 494 2 3 → ¬ W m 484 1 4 → ¬ E m 0 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → E m 1 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c402 h · a0 a2)
    have u1 := (c141 h a1 · u0)
    have u2 := (c143 h · u1)
    have u3 := yes (c145 h u1 ·)
    have u4 := (c59 h u3 ·)
    have u5 := yes (c206 h u3 ·)
    have u6 := yes (c122 h · u4 u2)
    have u7 := yes (c205 h a2 u5 · u0)
    have u8 := (c40 h u7 ·)
    have u9 := (c312 h u7 · a0)
    have u10 := (c320 h · u9)
    have u11 := yes (c222 h · u10 u4 u2)
    have u12 := yes (c118 h · u6 a5 a6)
    have u13 := yes (c221 h · u11 u8 a5 a6)
    exact c373 h a3 a4 a7 u12 u13

theorem c405 : E m 2 4 5 → W m 272 2 4 → W m 400 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c127 h a0 · a2)
    have u1 := yes (c271 h a0 · a1)
    have u2 := yes (c131 h u0 ·)
    exact c273 h u2 u1

theorem c406 : ¬ W m 490 1 4 → ¬ E m 0 2 4 → ¬ W m 432 3 4 → ¬ E m 2 3 4 → W m 432 2 4 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c403 h · a2 a4)
    have u1 := yes (c401 h · a4 a5)
    have u2 := (c35 h u1 ·)
    have u3 := (c34 h u1 ·)
    have u4 := yes (c159 h · a4)
    have u5 := (c148 h · u4)
    have u6 := (c174 h · a0)
    have u7 := (c177 h · a0)
    have u8 := (c195 h · u6 a1 u7)
    have u9 := (c134 h · a1 u7)
    have u10 := (c104 h · a1 u7)
    have u11 := (c198 h u1 · u8)
    have u12 := (c135 h u1 · u9)
    have u13 := yes (c404 h · u12 u11 u10 u6 u0 a3 u1)
    have u14 := yes (c308 h u1 u13 ·)
    have u15 := yes (c306 h u14 · u6 a1 u7)
    have u16 := (c4 h u15 ·)
    have u17 := (c6 h u15 ·)
    have u18 := yes (c361 h u15 ·)
    have u19 := yes (c124 h · u16 u5)
    have u20 := yes (c269 h · u16 u5 u17)
    have u21 := yes (c362 h u18 · a5)
    have u22 := yes (c125 h u19 · a5 u3)
    have u23 := yes (c270 h u20 · a5 u3 u2)
    have u24 := (c405 h · u23 u22)
    have u25 := yes (c364 h u21 · u24)
    have u26 := yes (c166 h a4 a2 u24 ·)
    have u27 := (c365 h · u25)
    have u28 := (c366 h · u25)
    have u29 := (c367 h · u25)
    have u30 := (c47 h · u26)
    have u31 := yes (c222 h · u27 u28 u29)
    have u32 := yes (c122 h · u28 u29)
    have u33 := yes (c221 h · u31 u30 u0 a3)
    have u34 := yes (c118 h · u32 u0 a3)
    exact c373 h u10 u6 u1 u34 u33

theorem c407 : E m 0 4 5 → W m 490 1 4 → ¬ E m 0 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c7 h · a0)
    have u1 := (c14 h · a0)
    exact c179 h a1 u0 a2 u1

theorem c408 : W m 272 2 4 → W m 400 2 4 → W m 464 2 4 → ¬ W m 432 3 4 → W m 432 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c405 h · a0 a1)
    have u1 := yes (c166 h a4 a3 u0 ·)
    have u2 := yes (c80 h a2 · u0)
    have u3 := (c57 h u1 ·)
    have u4 := (c164 h u1 a3 a4 ·)
    have u5 := yes (c272 h u1 · a0)
    have u6 := yes (c81 h u2 ·)
    have u7 := (c161 h · u4)
    have u8 := (c274 h · u5)
    have u9 := yes (c170 h u6 a3 ·)
    have u10 := (c150 h · u7)
    have u11 := (c97 h · u8)
    have u12 := yes (c168 h · u9 u0)
    have u13 := yes (c94 h · u10)
    have u14 := (c96 h · u11 u3)
    have u15 := (c157 h · u12 u7)
    exact c95 h u13 u14 u15

theorem c409 : ¬ E m 0 2 4 → ¬ W m 432 3 4 → ¬ E m 2 3 4 → W m 432 2 4 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c401 h · a3 a4)
    have u1 := (c35 h u0 ·)
    have u2 := (c34 h u0 ·)
    have u3 := yes (c159 h · a3)
    have u4 := (c148 h · u3)
    have u5 := yes (c406 h · a0 a1 a2 a3 a4)
    have u6 := (c407 h · u5 a0)
    have u7 := yes (c75 h · u6)
    have u8 := yes (c124 h · u6 u4)
    have u9 := yes (c78 h u7 · a4)
    have u10 := yes (c125 h u8 · a4 u2)
    have u11 := (c408 h · u10 u9 a1 a3)
    have u12 := (c270 h · u11 a4 u2 u1)
    have u13 := yes (c269 h u12 u6 u4 ·)
    have u14 := (c9 h · u13)
    have u15 := (c16 h · u13)
    exact c179 h u5 u14 a0 u15

theorem c410 : ¬ W m 432 3 4 → ¬ E m 2 3 4 → W m 432 2 4 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c401 h · a2 a3)
    have u1 := (c35 h u0 ·)
    have u2 := (c34 h u0 ·)
    have u3 := yes (c159 h · a2)
    have u4 := (c148 h · u3)
    have u5 := yes (c409 h · a0 a1 a2 a3)
    have u6 := (c11 h u5 ·)
    have u7 := (c13 h u5 ·)
    have u8 := yes (c75 h · u6)
    have u9 := yes (c124 h · u6 u4)
    have u10 := yes (c269 h · u6 u4 u7)
    have u11 := yes (c78 h u8 · a3)
    have u12 := yes (c125 h u9 · a3 u2)
    have u13 := yes (c270 h u10 · a3 u2 u1)
    exact c408 h u13 u12 u11 a0 a2

theorem c411 : E m 0 2 4 → W m 482 2 4 → W m 481 2 4 → E m 1 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c1 h · a0)
    have u1 := (c210 h a0 ·)
    have u2 := (c355 h a0 ·)
    have u3 := yes (c218 h a3 a1 · u1)
    have u4 := yes (c358 h a3 a2 · u2)
    have u5 := yes (c214 h u3 · u0)
    exact c352 h u5 u4

theorem c412 : ¬ E m 2 4 5 → W m 400 2 4 → W m 464 2 4 → ¬ E m 2 3 4 → E m 1 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c389 h · a1 a2)
    have u1 := yes (c80 h a2 · a0)
    have u2 := yes (c81 h u1 ·)
    have u3 := (c63 h · u2)
    have u4 := (c64 h · u2)
    have u5 := (c65 h · u2)
    have u6 := (c68 h · u2)
    have u7 := (c130 h u2 ·)
    have u8 := yes (c360 h · u3 u4 u5 u6)
    have u9 := yes (c222 h · u4 u5 u6)
    have u10 := yes (c122 h · u5 u6)
    have u11 := yes (c128 h a1 u7 a0 ·)
    have u12 := yes (c118 h · u10 u0 a3)
    have u13 := (c45 h · u11)
    have u14 := (c47 h · u11)
    have u15 := (c372 h · a4 u12)
    have u16 := yes (c359 h · u8 u13 u14 u0 a3)
    have u17 := yes (c221 h · u9 u14 u0 a3)
    have u18 := (c411 h · u17 u16 a4)
    have u19 := (c104 h · u18 u15)
    have u20 := yes (c107 h a4 u12 · u19)
    have u21 := yes (c373 h u19 · a4 u12 u17)
    have u22 := yes (c103 h u20 ·)
    have u23 := (c353 h u21 ·)
    have u24 := (c354 h u22 ·)
    exact c358 h a4 u16 u24 u23

theorem c413 : W m 464 1 4 → ¬ E m 2 3 4 → W m 432 2 4 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c410 h · a1 a2 a3)
    have u1 := yes (c401 h · a2 a3)
    have u2 := (c34 h u1 ·)
    have u3 := yes (c159 h · a2)
    have u4 := (c148 h · u3)
    have u5 := (c74 h · a0)
    have u6 := yes (c78 h a0 · a3)
    have u7 := yes (c124 h · u5 u4)
    have u8 := yes (c125 h u7 · a3 u2)
    have u9 := yes (c412 h · u8 u6 a1 u1)
    have u10 := yes (c163 h u9 · a2)
    have u11 := yes (c127 h u9 · u8)
    have u12 := (c169 h · u0 u10)
    have u13 := yes (c131 h u11 ·)
    have u14 := yes (c172 h u0 u12 ·)
    exact c73 h u14 u13

theorem c414 : ¬ E m 2 3 4 → W m 432 2 4 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c401 h · a1 a2)
    have u1 := (c35 h u0 ·)
    have u2 := (c34 h u0 ·)
    have u3 := yes (c159 h · a1)
    have u4 := (c148 h · u3)
    have u5 := yes (c410 h · a0 a1 a2)
    have u6 := (c413 h · a0 a1 a2)
    have u7 := yes (c75 h u6 ·)
    have u8 := (c4 h · u7)
    have u9 := (c7 h · u7)
    have u10 := (c11 h · u7)
    have u11 := (c14 h · u7)
    have u12 := (c20 h u7 ·)
    have u13 := yes (c231 h u7 ·)
    have u14 := (c306 h · u8 u9 u10 u11)
    have u15 := (c195 h · u9 u10 u11)
    have u16 := (c134 h · u10 u11)
    have u17 := (c104 h · u10 u11)
    have u18 := yes (c94 h · u12)
    have u19 := (c153 h · u4 u12)
    have u20 := yes (c235 h u13 · a2 u2 u1)
    have u21 := (c308 h u0 · u14)
    have u22 := (c198 h u0 · u15)
    have u23 := (c135 h u0 · u16)
    have u24 := yes (c404 h u21 u23 u22 u17 u9 · a0 u0)
    have u25 := (c50 h u24 ·)
    have u26 := (c51 h u24 ·)
    have u27 := (c52 h u24 ·)
    have u28 := yes (c238 h u20 · u25 u26 u27)
    have u29 := (c239 h · u28)
    have u30 := yes (c173 h · u29)
    have u31 := yes (c172 h u5 u29 ·)
    have u32 := yes (c168 h · u30 u25)
    have u33 := (c73 h u31 ·)
    have u34 := (c171 h u31 u5 ·)
    have u35 := (c157 h · u32 u19)
    have u36 := (c97 h · u33)
    have u37 := (c165 h · u34 u32)
    have u38 := yes (c95 h u18 · u35)
    exact c96 h u38 u36 u37

theorem c415 : E m 0 4 5 → E m 2 3 4 → E m 1 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c4 h · a0)
    have u1 := (c7 h · a0)
    have u2 := (c11 h · a0)
    have u3 := (c14 h · a0)
    have u4 := (c281 h · u0 u1 u2 u3)
    have u5 := (c306 h · u0 u1 u2 u3)
    have u6 := (c195 h · u1 u2 u3)
    have u7 := (c282 h a2 · u4)
    have u8 := (c308 h a2 · u5)
    have u9 := (c198 h a2 · u6)
    have u10 := (c284 h a1 · u7)
    have u11 := (c315 h a1 · u8)
    have u12 := (c202 h a1 · u9)
    have u13 := (c286 h · u10)
    have u14 := (c319 h · u11)
    exact c208 h u12 u14 u13

theorem c416 : W m 432 2 4 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1
    have u0 := yes (c159 h · a0)
    have u1 := (c148 h · u0)
    have u2 := yes (c401 h · a0 a1)
    have u3 := (c34 h u2 ·)
    have u4 := yes (c414 h · a0 a1)
    have u5 := (c53 h u4 ·)
    have u6 := (c54 h u4 ·)
    have u7 := (c415 h · u4 u2)
    have u8 := yes (c75 h · u7)
    have u9 := yes (c124 h · u7 u1)
    have u10 := yes (c78 h u8 · a1)
    have u11 := yes (c125 h u9 · a1 u3)
    have u12 := yes (c80 h u10 · u5)
    have u13 := yes (c128 h u11 · u5 u6)
    have u14 := yes (c81 h u12 ·)
    exact c130 h u14 u13

theorem c417 : E m 1 3 4 → E m 2 3 4 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c416 h · a2)
    have u1 := (c415 h · a1 a0)
    have u2 := yes (c75 h · u1)
    have u3 := yes (c375 h a0 · u1 u0 a2)
    have u4 := yes (c78 h u2 · a2)
    exact c387 h a1 u3 u4

theorem c418 : ¬ E m 1 4 6 → W m 464 1 4 → E m 2 3 4 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c78 h a1 · a3)
    have u1 := (c387 h a2 · u0)
    have u2 := (c74 h · a1)
    have u3 := (c417 h · a2 a3)
    have u4 := (c49 h · a2)
    have u5 := (c416 h · a3)
    have u6 := (c158 h · u5 a3 a0)
    have u7 := yes (c151 h u6 u2 ·)
    have u8 := (c5 h · u7)
    have u9 := (c8 h · u7)
    have u10 := (c12 h · u7)
    have u11 := (c15 h · u7)
    have u12 := yes (c223 h u7 ·)
    have u13 := (c306 h · u8 u9 u10 u11)
    have u14 := yes (c228 h u12 u1 a3 a0 ·)
    exact c396 h u14 u4 u13 u3

theorem c419 : E m 0 4 6 → W m 495 1 4 → False :=
  by
    intro a0 a1
    have u0 := (c5 h · a0)
    have u1 := (c8 h · a0)
    have u2 := (c12 h · a0)
    have u3 := (c15 h · a0)
    exact c306 h a1 u0 u1 u2 u3

theorem c420 : ¬ E m 0 3 4 → ¬ E m 0 2 4 → ¬ E m 1 2 4 → ¬ E m 1 1 4 → ¬ E m 1 0 4 → ¬ E m 1 3 4 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c134 h · a1 a0)
    have u1 := (c138 h u0 · a2 a5)
    have u2 := (c140 h a6 · u1)
    have u3 := yes (c145 h u2 ·)
    have u4 := yes (c206 h u3 ·)
    have u5 := yes (c350 h u3 ·)
    have u6 := yes (c203 h a6 u4 ·)
    have u7 := yes (c349 h a6 u5 ·)
    have u8 := yes (c199 h · u6 a3 a2 a5)
    have u9 := yes (c348 h · u7 a4 a3 a2 a5)
    have u10 := yes (c195 h u8 · a1 a0)
    exact c347 h u10 u9

theorem c421 : W m 464 1 4 → E m 2 3 4 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c417 h · a1 a2)
    have u1 := (c53 h a1 ·)
    have u2 := (c49 h · a1)
    have u3 := (c43 h a1 ·)
    have u4 := (c416 h · a2)
    have u5 := (c167 h u4 ·)
    have u6 := (c74 h · a0)
    have u7 := yes (c78 h a0 · a2)
    have u8 := yes (c257 h · u6)
    have u9 := (c387 h a1 · u7)
    have u10 := yes (c80 h u7 · u1)
    have u11 := yes (c261 h u8 · a2)
    have u12 := yes (c81 h u10 ·)
    have u13 := (c64 h · u12)
    have u14 := (c65 h · u12)
    have u15 := (c68 h · u12)
    have u16 := (c71 h · u12)
    have u17 := (c72 h u12 ·)
    have u18 := (c240 h u12 ·)
    have u19 := yes (c267 h u12 ·)
    have u20 := yes (c170 h u12 u5 ·)
    have u21 := yes (c222 h · u13 u14 u15)
    have u22 := yes (c122 h · u14 u15)
    have u23 := (c268 h · u15 u16)
    have u24 := (c97 h · u17)
    have u25 := yes (c168 h · u20 u1)
    have u26 := (c263 h a1 u23 · u11)
    have u27 := (c368 h · u11 u25)
    have u28 := yes (c94 h · u27)
    have u29 := yes (c418 h · a0 a1 a2)
    have u30 := (c25 h · u29)
    have u31 := (c28 h · u29)
    have u32 := (c31 h · u29)
    have u33 := (c39 h u29 ·)
    have u34 := (c380 h · u29 u0)
    have u35 := yes (c382 h · u2 u32 u0)
    have u36 := yes (c95 h u28 · u33)
    have u37 := yes (c310 h · u35 u30 u31 u32 u0)
    have u38 := yes (c96 h u36 u24 ·)
    have u39 := (c56 h · u38)
    have u40 := yes (c265 h · u19 u39 u3 u1)
    have u41 := (c419 h · u37)
    have u42 := yes (c225 h · u6 u41 u34)
    have u43 := yes (c232 h · u6 u41 u34)
    have u44 := (c227 h u29 u9 u42 ·)
    have u45 := yes (c234 h u29 · u43)
    have u46 := yes (c226 h u44 ·)
    have u47 := (c237 h u38 u18 · u45)
    have u48 := (c21 h · u46)
    have u49 := yes (c233 h · u27 u48)
    have u50 := yes (c236 h u49 u47 u33 ·)
    have u51 := (c36 h · u50)
    have u52 := (c38 h · u50)
    have u53 := yes (c262 h · u40 u51 u52 a2)
    have u54 := (c260 h · u26 u0 u52)
    have u55 := (c256 h · u53)
    have u56 := (c255 h · u54)
    have u57 := yes (c258 h u53 · u55 u6)
    have u58 := (c103 h · u56)
    have u59 := (c0 h · u57)
    have u60 := (c2 h · u57)
    have u61 := (c213 h · u59)
    have u62 := yes (c420 h · u60 u32 u31 u30 u0 a1)
    have u63 := (c101 h u62 ·)
    have u64 := (c211 h u62 ·)
    have u65 := (c212 h u62 ·)
    have u66 := (c111 h u63 · u32 u0)
    have u67 := (c219 h u65 · u31 u32 u0)
    have u68 := yes (c115 h a1 u22 · u66)
    have u69 := yes (c220 h a1 u21 · u67)
    have u70 := yes (c110 h u58 u68 ·)
    exact c216 h u70 u69 u61 u64

theorem c422 : E m 2 3 4 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1
    have u0 := (c416 h · a1)
    have u1 := (c417 h · a0 a1)
    have u2 := (c421 h · a0 a1)
    have u3 := yes (c75 h u2 ·)
    have u4 := (c11 h · u3)
    have u5 := (c14 h · u3)
    have u6 := yes (c146 h u3 ·)
    have u7 := yes (c158 h u6 u0 a1 ·)
    have u8 := (c25 h · u7)
    have u9 := (c28 h · u7)
    have u10 := (c31 h · u7)
    exact c420 h u5 u4 u10 u9 u8 u1 a0

theorem c423 : ¬ E m 1 2 4 → ¬ E m 0 3 4 → ¬ E m 0 2 4 → ¬ E m 1 3 4 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c422 h · a4)
    have u1 := yes (c83 h · a1)
    have u2 := yes (c86 h u1 · a3)
    have u3 := yes (c88 h u2 · u0)
    have u4 := yes (c89 h u3 ·)
    have u5 := (c68 h u4 ·)
    have u6 := (c81 h · u5)
    have u7 := (c367 h u4 ·)
    have u8 := yes (c144 h u4 ·)
    have u9 := (c134 h · a2 a1)
    have u10 := (c416 h · a4)
    have u11 := (c138 h u9 · a0 a3)
    have u12 := yes (c142 h u11 u8 · u0)
    have u13 := (c50 h u12 ·)
    have u14 := (c363 h u12 u7 ·)
    have u15 := (c80 h · u6 u13)
    have u16 := (c362 h · u14 a4)
    have u17 := (c78 h · u15 a4)
    have u18 := (c361 h · u16)
    have u19 := yes (c75 h u17 ·)
    have u20 := (c7 h · u19)
    have u21 := yes (c146 h u19 ·)
    have u22 := (c195 h · u20 a2 a1)
    have u23 := (c306 h · u18 u20 a2 a1)
    have u24 := yes (c158 h u21 u10 a4 ·)
    have u25 := (c25 h · u24)
    have u26 := (c28 h · u24)
    have u27 := (c310 h u23 · u25 u26 a0 a3)
    have u28 := (c199 h u22 · u26 a0 a3)
    exact c378 h u12 u28 u27

theorem c424 : ¬ E m 0 3 4 → ¬ E m 0 2 4 → ¬ E m 1 3 4 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c422 h · a3)
    have u1 := (c416 h · a3)
    have u2 := yes (c83 h · a0)
    have u3 := yes (c86 h u2 · a2)
    have u4 := yes (c88 h u3 · u0)
    have u5 := yes (c89 h u4 ·)
    have u6 := (c68 h u5 ·)
    have u7 := yes (c184 h u5 ·)
    have u8 := yes (c346 h u5 ·)
    have u9 := (c81 h · u6)
    have u10 := yes (c423 h · a0 a1 a2 a3)
    have u11 := (c31 h u10 ·)
    have u12 := (c158 h · u1 a3 u11)
    have u13 := (c146 h · u12)
    have u14 := yes (c151 h u12 u13 ·)
    have u15 := yes (c75 h · u13)
    have u16 := (c5 h · u14)
    have u17 := (c8 h · u14)
    have u18 := yes (c78 h u15 · a3)
    have u19 := (c179 h · u17 a1 a0)
    have u20 := (c343 h · u16 u17 a1 a0)
    have u21 := yes (c80 h u18 u9 ·)
    have u22 := (c44 h · u21)
    have u23 := (c46 h · u21)
    have u24 := (c50 h · u21)
    have u25 := yes (c183 h · u7 u23 u24 u0)
    have u26 := yes (c345 h · u8 u22 u23 u24 u0)
    have u27 := yes (c180 h u10 u25 · u19)
    have u28 := yes (c344 h u10 u26 · u20)
    have u29 := yes (c178 h u27 ·)
    exact c342 h u29 u28

theorem c425 : E m 0 3 4 → ¬ E m 1 3 4 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c422 h · a2)
    have u1 := (c416 h · a2)
    have u2 := (c14 h a0 ·)
    have u3 := (c15 h a0 ·)
    have u4 := (c82 h a0 ·)
    have u5 := yes (c75 h · u2)
    have u6 := yes (c394 h u0 · u2 a1 u3 a2)
    have u7 := (c87 h u4 ·)
    have u8 := yes (c78 h u5 · a2)
    have u9 := yes (c386 h u0 · u6 u8 a1 a2)
    have u10 := (c50 h u9 ·)
    have u11 := yes (c80 h u8 · u10)
    have u12 := (c377 h u1 · u7 u9 a2 u10)
    have u13 := yes (c81 h u11 ·)
    have u14 := (c299 h u12 · u0)
    exact c300 h u13 u14

theorem c426 : ¬ E m 1 3 4 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1
    have u0 := (c422 h · a1)
    have u1 := (c425 h · a0 a1)
    have u2 := yes (c83 h · u1)
    have u3 := yes (c424 h u1 · a0 a1)
    have u4 := yes (c86 h u2 · a0)
    have u5 := (c11 h u3 ·)
    have u6 := (c12 h u3 ·)
    have u7 := yes (c186 h u3 ·)
    have u8 := yes (c88 h u4 · u0)
    have u9 := yes (c394 h u0 · u5 a0 u6 a1)
    have u10 := yes (c189 h u7 · a1)
    have u11 := yes (c89 h u8 ·)
    have u12 := yes (c384 h u1 u0 · u9 a0 a1)
    have u13 := (c192 h u11 ·)
    exact c190 h u12 u13 u10

theorem c427 : ¬ E m 1 4 5 → False :=
  by
    intro a0
    have u0 := (c416 h · a0)
    have u1 := (c422 h · a0)
    have u2 := yes (c426 h · a0)
    have u3 := (c34 h u2 ·)
    have u4 := (c158 h · u0 a0 u3)
    have u5 := (c146 h · u4)
    have u6 := yes (c151 h u4 u5 ·)
    have u7 := (c8 h · u6)
    have u8 := (c12 h · u6)
    have u9 := (c15 h · u6)
    have u10 := yes (c289 h u6 ·)
    have u11 := (c419 h u6 ·)
    have u12 := (c195 h · u7 u8 u9)
    have u13 := (c134 h · u8 u9)
    have u14 := (c104 h · u8 u9)
    have u15 := (c84 h · u9)
    have u16 := yes (c293 h u2 · u10)
    have u17 := (c308 h u2 · u11)
    have u18 := (c198 h u2 · u12)
    have u19 := (c135 h u2 · u13)
    have u20 := (c85 h u2 · u15)
    have u21 := yes (c404 h u17 u19 u18 u14 u7 · u1 u2)
    have u22 := (c50 h u21 ·)
    exact c377 h u0 u16 u20 u21 a0 u22

theorem c428 : E m 1 0 4 → False :=
  by
    intro a0
    have u0 := yes (c427 h ·)
    exact c24 h a0 u0

theorem c429 : E m 1 1 4 → False :=
  by
    intro a0
    have u0 := yes (c427 h ·)
    exact c27 h a0 u0

theorem c430 : E m 1 2 4 → False :=
  by
    intro a0
    have u0 := yes (c427 h ·)
    exact c30 h a0 u0

theorem c431 : E m 1 3 4 → False :=
  by
    intro a0
    have u0 := yes (c427 h ·)
    exact c33 h a0 u0

theorem c432 : E m 1 3 5 → False :=
  by
    intro a0
    have u0 := yes (c427 h ·)
    exact c37 h a0 u0

theorem c433 : E m 0 4 6 → ¬ E m 0 3 4 → ¬ E m 0 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c428 h ·)
    have u1 := (c430 h ·)
    have u2 := (c431 h ·)
    have u3 := (c429 h ·)
    have u4 := (c420 h a1 a2 u1 u3 u0 u2 ·)
    have u5 := (c134 h · a2 a1)
    have u6 := (c138 h u5 · u1 u2)
    have u7 := yes (c383 h u6 u4 · u2)
    have u8 := (c8 h · a0)
    have u9 := (c419 h a0 ·)
    have u10 := (c195 h · u8 a2 a1)
    have u11 := (c310 h u9 · u0 u3 u1 u2)
    have u12 := (c199 h u10 · u3 u1 u2)
    exact c378 h u7 u12 u11

theorem c434 : E m 0 4 7 → ¬ E m 0 3 4 → ¬ E m 0 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c430 h ·)
    have u1 := (c428 h ·)
    have u2 := (c429 h ·)
    have u3 := (c431 h ·)
    have u4 := (c420 h a1 a2 u0 u2 u1 u3 ·)
    have u5 := (c134 h · a2 a1)
    have u6 := (c138 h u5 · u0 u3)
    have u7 := yes (c383 h u6 u4 · u3)
    have u8 := (c6 h · a0)
    have u9 := (c9 h · a0)
    have u10 := (c195 h · u9 a2 a1)
    have u11 := (c306 h · u8 u9 a2 a1)
    have u12 := (c199 h u10 · u2 u0 u3)
    have u13 := (c310 h u11 · u1 u2 u0 u3)
    exact c378 h u7 u12 u13

theorem c435 : ¬ E m 0 4 5 → ¬ E m 0 4 7 → ¬ E m 0 4 6 → ¬ W m 368 2 4 → ¬ W m 432 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c427 h ·)
    have u1 := yes (c151 h · a0 a2)
    have u2 := yes (c276 h · a0 a2 a1)
    have u3 := (c154 h u0 a4 u1 ·)
    have u4 := (c277 h u0 a3 u2 ·)
    have u5 := yes (c152 h u3 ·)
    exact c275 h u5 u4

theorem c436 : ¬ E m 0 4 7 → ¬ W m 432 2 4 → ¬ E m 0 4 6 → ¬ W m 368 2 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c427 h ·)
    have u1 := yes (c435 h · a0 a2 a3 a1)
    have u2 := yes (c146 h u1 ·)
    have u3 := yes (c147 h u1 ·)
    exact c154 h u0 a1 u2 u3

theorem c437 : ¬ E m 0 3 4 → ¬ E m 0 2 4 → False :=
  by
    intro a0 a1
    have u0 := (c428 h ·)
    have u1 := (c429 h ·)
    have u2 := (c430 h ·)
    have u3 := (c431 h ·)
    have u4 := yes (c83 h · a0)
    have u5 := (c134 h · a1 a0)
    have u6 := (c420 h a0 a1 u2 u1 u0 u3 ·)
    have u7 := yes (c86 h u4 · u3)
    have u8 := (c138 h u5 · u2 u3)
    have u9 := yes (c88 h u7 · u6)
    have u10 := yes (c383 h u8 u6 · u3)
    have u11 := yes (c89 h u9 ·)
    have u12 := (c50 h u10 ·)
    have u13 := (c51 h u10 ·)
    have u14 := (c52 h u10 ·)
    have u15 := (c68 h u11 ·)
    have u16 := (c69 h u11 ·)
    have u17 := (c70 h u11 ·)
    have u18 := (c172 h · u15 u16)
    have u19 := (c279 h · u15 u16 u17)
    have u20 := (c403 h u10 u18 ·)
    have u21 := (c278 h · u19 u12 u13 u14)
    have u22 := (c433 h · a0 a1)
    have u23 := (c434 h · a0 a1)
    exact c436 h u23 u20 u22 u21

theorem c438 : E m 2 2 4 → ¬ W m 432 2 4 → E m 0 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c427 h ·)
    have u1 := (c431 h ·)
    have u2 := (c429 h ·)
    have u3 := (c428 h ·)
    have u4 := yes (c322 h a2 ·)
    have u5 := (c15 h a2 ·)
    have u6 := (c14 h a2 ·)
    have u7 := yes (c151 h · u6 u5)
    have u8 := (c154 h u0 a1 u7 ·)
    have u9 := yes (c152 h u8 ·)
    have u10 := yes (c323 h u9 ·)
    have u11 := yes (c324 h u0 · u4 u10)
    have u12 := (c76 h · u6)
    have u13 := (c77 h u0 · u12)
    have u14 := (c331 h a2 ·)
    have u15 := (c49 h a0 ·)
    have u16 := (c50 h a0 ·)
    have u17 := (c51 h a0 ·)
    have u18 := (c52 h a0 ·)
    have u19 := (c376 h · u2 u3 u14 u1 a0)
    have u20 := yes (c328 h u11 · u16 u17 u18)
    have u21 := (c338 h · u19)
    have u22 := (c340 h · u19)
    have u23 := (c329 h · u20)
    have u24 := (c93 h · u21)
    have u25 := yes (c122 h · u22 u23)
    exact c371 h u15 u13 a1 u24 u25 u23

theorem c439 : ¬ E m 2 3 4 → W m 360 3 4 → ¬ E m 2 2 4 → ¬ W m 468 2 4 → ¬ W m 484 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c329 h · a1)
    have u1 := (c118 h a4 · a2 a0)
    have u2 := (c264 h a3 · a2 a0)
    have u3 := yes (c122 h u1 · u0)
    have u4 := (c266 h · u2)
    have u5 := (c66 h u3 ·)
    have u6 := (c67 h u3 ·)
    exact c330 h a1 u4 u5 u6

theorem c440 : W m 360 3 4 → ¬ W m 432 2 4 → E m 0 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c429 h ·)
    have u1 := (c428 h ·)
    have u2 := (c430 h ·)
    have u3 := yes (c427 h ·)
    have u4 := (c432 h ·)
    have u5 := (c431 h ·)
    have u6 := (c438 h · a1 a2)
    have u7 := yes (c288 h a2 ·)
    have u8 := (c15 h a2 ·)
    have u9 := (c14 h a2 ·)
    have u10 := yes (c151 h · u9 u8)
    have u11 := (c154 h u3 a1 u10 ·)
    have u12 := yes (c152 h u11 ·)
    have u13 := yes (c291 h u12 ·)
    have u14 := yes (c294 h u3 · u7 u13)
    have u15 := yes (c155 h u3 · u10)
    have u16 := (c368 h u12 · u15)
    have u17 := (c331 h a2 ·)
    have u18 := (c333 h u17 · u1 u0 u2 u5)
    have u19 := (c241 h a2 ·)
    have u20 := (c244 h u19 · u0 u2 u5)
    have u21 := (c101 h a2 ·)
    have u22 := (c111 h u21 · u2 u5)
    have u23 := (c3 h · a2)
    have u24 := yes (c90 h · u23)
    have u25 := yes (c287 h a2 ·)
    have u26 := (c329 h · a0)
    have u27 := yes (c439 h · a0 u6 u16 u22)
    have u28 := (c42 h · u27)
    have u29 := (c246 h u27 · u20)
    have u30 := (c336 h u27 · u18)
    have u31 := (c339 h · u30)
    have u32 := (c93 h · u31)
    have u33 := yes (c254 h u29 · u31)
    have u34 := (c92 h · u32 u28)
    have u35 := (c60 h u33 ·)
    have u36 := (c61 h u33 ·)
    have u37 := (c62 h u33 ·)
    have u38 := yes (c91 h u24 u34 ·)
    have u39 := (c301 h · u26 u35 u36 u37)
    have u40 := (c22 h u38 ·)
    have u41 := (c23 h u38 ·)
    have u42 := (c298 h u27 u39 · u14)
    exact c296 h u25 u42 u5 u4 u40 u41

theorem c441 : ¬ E m 3 3 4 → ¬ W m 432 2 4 → ¬ E m 0 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c427 h ·)
    have u1 := (c431 h ·)
    have u2 := (c430 h ·)
    have u3 := yes (c437 h · a2)
    have u4 := (c438 h · a1 u3)
    have u5 := (c101 h u3 ·)
    have u6 := (c111 h u5 · u2 u1)
    have u7 := yes (c322 h u3 ·)
    have u8 := (c15 h u3 ·)
    have u9 := (c14 h u3 ·)
    have u10 := yes (c151 h · u9 u8)
    have u11 := (c154 h u0 a1 u10 ·)
    have u12 := yes (c152 h u11 ·)
    have u13 := yes (c323 h u12 ·)
    have u14 := yes (c324 h u0 · u7 u13)
    have u15 := (c440 h · a1 u3)
    have u16 := (c326 h · u15 u14)
    have u17 := (c118 h u6 · u4 u16)
    have u18 := (c3 h · u3)
    have u19 := yes (c102 h · u18 a2)
    have u20 := yes (c90 h · u18)
    have u21 := (c121 h · a0)
    have u22 := yes (c122 h u17 · a0)
    have u23 := (c117 h · u21 u16)
    have u24 := (c59 h · u22)
    have u25 := yes (c120 h u22 · u17)
    have u26 := (c106 h · u23 u19)
    have u27 := (c93 h · u24)
    have u28 := (c112 h · u25 u23)
    have u29 := yes (c91 h u20 · u26)
    exact c92 h u29 u27 u28

theorem c442 : ¬ W m 432 2 4 → ¬ E m 0 2 4 → False :=
  by
    intro a0 a1
    have u0 := (c431 h ·)
    have u1 := (c429 h ·)
    have u2 := (c430 h ·)
    have u3 := yes (c427 h ·)
    have u4 := yes (c437 h · a1)
    have u5 := yes (c322 h u4 ·)
    have u6 := yes (c325 h u3 · u5)
    have u7 := (c241 h u4 ·)
    have u8 := (c244 h u7 · u1 u2 u0)
    have u9 := (c15 h u4 ·)
    have u10 := (c14 h u4 ·)
    have u11 := yes (c151 h · u10 u9)
    have u12 := (c154 h u3 a0 u11 ·)
    have u13 := yes (c152 h u12 ·)
    have u14 := yes (c323 h u13 ·)
    have u15 := yes (c324 h u3 · u5 u14)
    have u16 := (c438 h · a0 u4)
    have u17 := (c440 h · a0 u4)
    have u18 := (c326 h · u17 u15)
    have u19 := yes (c441 h · a0 a1)
    have u20 := yes (c252 h u19 ·)
    have u21 := yes (c249 h u8 u20 · u16 u18)
    have u22 := (c47 h u21 ·)
    have u23 := (c48 h u21 ·)
    have u24 := yes (c328 h u15 u17 · u22 u23)
    exact c327 h u24 u17 u15 u6

theorem c443 : E m 3 3 4 → ¬ E m 2 3 4 → ¬ E m 0 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c431 h ·)
    have u1 := (c429 h ·)
    have u2 := (c430 h ·)
    have u3 := yes (c427 h ·)
    have u4 := yes (c442 h · a2)
    have u5 := yes (c437 h · a2)
    have u6 := (c15 h u5 ·)
    have u7 := (c14 h u5 ·)
    have u8 := yes (c151 h · u7 u6)
    have u9 := yes (c155 h u3 · u8)
    have u10 := (c241 h u5 ·)
    have u11 := (c244 h u10 · u1 u2 u0)
    have u12 := (c68 h a0 ·)
    have u13 := (c69 h a0 ·)
    have u14 := yes (c252 h a0 ·)
    have u15 := (c172 h · u12 u13)
    have u16 := (c403 h · u15 u4)
    have u17 := (c162 h · u15 u4 u9)
    have u18 := yes (c249 h u11 u14 · u16 a1)
    have u19 := yes (c166 h u4 u15 u17 ·)
    exact c47 h u18 u19

theorem c444 : ¬ E m 2 3 4 → ¬ E m 0 2 4 → False :=
  by
    intro a0 a1
    have u0 := (c430 h ·)
    have u1 := (c431 h ·)
    have u2 := (c429 h ·)
    have u3 := (c428 h ·)
    have u4 := yes (c437 h · a1)
    have u5 := (c3 h · u4)
    have u6 := yes (c102 h · u5 a1)
    have u7 := (c331 h u4 ·)
    have u8 := (c132 h u4 ·)
    have u9 := (c443 h · a0 a1)
    have u10 := (c121 h · u9)
    have u11 := (c117 h · u10 a0)
    have u12 := (c106 h · u11 u6)
    have u13 := (c136 h u8 · u12)
    have u14 := yes (c108 h u6 · u12 u0)
    have u15 := (c113 h · u10 u14)
    have u16 := (c141 h u13 · u15)
    have u17 := yes (c145 h u16 ·)
    have u18 := (c119 h u17 ·)
    have u19 := yes (c338 h u17 ·)
    have u20 := yes (c116 h u14 u18 u15 ·)
    exact c376 h u19 u2 u3 u7 u1 u20

theorem c445 : ¬ E m 0 2 4 → False :=
  by
    intro a0
    have u0 := (c430 h ·)
    have u1 := (c428 h ·)
    have u2 := (c431 h ·)
    have u3 := (c429 h ·)
    have u4 := yes (c437 h · a0)
    have u5 := (c3 h · u4)
    have u6 := (c132 h u4 ·)
    have u7 := (c194 h u4 ·)
    have u8 := (c241 h u4 ·)
    have u9 := (c331 h u4 ·)
    have u10 := yes (c90 h · u5)
    have u11 := yes (c242 h · u5 a0)
    have u12 := (c244 h u8 · u3 u0 u2)
    have u13 := (c333 h u9 · u1 u3 u0 u2)
    have u14 := yes (c444 h · a0)
    have u15 := (c42 h · u14)
    have u16 := (c246 h u14 · u12)
    have u17 := (c336 h u14 · u13)
    have u18 := (c339 h · u17)
    have u19 := (c93 h · u18)
    have u20 := yes (c145 h · u18)
    have u21 := yes (c254 h u16 · u18)
    have u22 := (c92 h · u19 u15)
    have u23 := yes (c374 h u14 u12 u7 u6 u21 · u20)
    have u24 := yes (c91 h u10 u22 ·)
    have u25 := yes (c253 h u23 u18 ·)
    have u26 := (c251 h u25 u23 ·)
    have u27 := yes (c243 h u24 · u11)
    exact c247 h u14 u26 u27

theorem c446 : E m 0 2 3 → False :=
  by
    intro a0
    have u0 := yes (c445 h ·)
    exact c1 h a0 u0

theorem c447 : E m 0 3 4 → False :=
  by
    intro a0
    have u0 := yes (c445 h ·)
    exact c10 h u0 a0

theorem c448 : E m 0 4 6 → False :=
  by
    intro a0
    have u0 := yes (c445 h ·)
    exact c12 h u0 a0

theorem c449 : E m 0 4 7 → False :=
  by
    intro a0
    have u0 := yes (c445 h ·)
    exact c13 h u0 a0

theorem c450 : W m 490 1 4 → False :=
  by
    intro a0
    have u0 := yes (c445 h ·)
    exact c176 h u0 a0

theorem c451 : W m 494 1 2 → False :=
  by
    intro a0
    have u0 := yes (c445 h ·)
    exact c193 h u0 a0

theorem c452 : W m 491 1 4 → False :=
  by
    intro a0
    have u0 := yes (c445 h ·)
    exact c280 h u0 a0

theorem c453 : W m 495 1 2 → False :=
  by
    intro a0
    have u0 := yes (c445 h ·)
    exact c303 h u0 a0

theorem c454 : ¬ W m 500 1 2 → False :=
  by
    intro a0
    have u0 := (c446 h ·)
    exact c90 h a0 u0

theorem c455 : ¬ W m 488 1 3 → False :=
  by
    intro a0
    have u0 := (c447 h ·)
    exact c83 h a0 u0

theorem c456 : W m 490 2 4 → False :=
  by
    intro a0
    have u0 := (c450 h ·)
    have u1 := (c429 h ·)
    have u2 := (c431 h ·)
    have u3 := (c430 h ·)
    exact c181 h u0 a0 u1 u3 u2

theorem c457 : W m 491 2 4 → False :=
  by
    intro a0
    have u0 := (c452 h ·)
    have u1 := (c429 h ·)
    have u2 := (c431 h ·)
    have u3 := (c428 h ·)
    have u4 := (c430 h ·)
    exact c283 h u0 a0 u3 u1 u4 u2

theorem c458 : ¬ W m 488 2 3 → False :=
  by
    intro a0
    have u0 := yes (c455 h ·)
    have u1 := (c431 h ·)
    exact c86 h u0 a0 u1

theorem c459 : E m 2 3 4 → False :=
  by
    intro a0
    have u0 := (c456 h ·)
    have u1 := (c457 h ·)
    have u2 := yes (c454 h ·)
    have u3 := (c451 h ·)
    have u4 := (c453 h ·)
    have u5 := (c42 h · a0)
    have u6 := (c182 h a0 · u0)
    have u7 := (c285 h a0 · u1)
    have u8 := (c286 h · u7)
    have u9 := (c93 h · u8)
    have u10 := yes (c185 h u6 · u8)
    have u11 := (c92 h · u9 u5)
    have u12 := (c58 h · u10)
    have u13 := yes (c318 h u10 ·)
    have u14 := yes (c91 h u2 u11 ·)
    have u15 := yes (c207 h · u12)
    have u16 := (c196 h u14 · u3)
    have u17 := (c307 h u14 · u4)
    have u18 := yes (c204 h u16 u15 ·)
    exact c311 h u18 u13 u17

theorem c460 : ¬ W m 488 3 3 → False :=
  by
    intro a0
    have u0 := (c459 h ·)
    have u1 := yes (c458 h ·)
    exact c88 h u1 a0 u0

theorem c461 : ¬ E m 3 3 4 → False :=
  by
    intro a0
    have u0 := yes (c460 h ·)
    exact c89 h u0 a0

theorem c462 : E m 3 4 5 → False :=
  by
    intro a0
    have u0 := yes (c461 h ·)
    exact c68 h u0 a0

theorem c463 : E m 3 4 6 → False :=
  by
    intro a0
    have u0 := yes (c461 h ·)
    exact c69 h u0 a0

theorem c464 : E m 3 4 7 → False :=
  by
    intro a0
    have u0 := yes (c461 h ·)
    exact c70 h u0 a0

theorem c465 : ¬ W m 490 3 4 → False :=
  by
    intro a0
    have u0 := yes (c461 h ·)
    exact c184 h u0 a0

theorem c466 : W m 432 3 4 → False :=
  by
    intro a0
    have u0 := (c463 h ·)
    have u1 := (c462 h ·)
    exact c172 h a0 u1 u0

theorem c467 : W m 368 3 4 → False :=
  by
    intro a0
    have u0 := (c464 h ·)
    have u1 := (c463 h ·)
    have u2 := (c462 h ·)
    exact c279 h a0 u2 u1 u0

theorem c468 : E m 2 1 4 → False :=
  by
    intro a0
    have u0 := (c466 h ·)
    have u1 := (c467 h ·)
    have u2 := (c449 h ·)
    have u3 := (c448 h ·)
    have u4 := (c46 h a0 ·)
    have u5 := (c47 h a0 ·)
    have u6 := (c48 h a0 ·)
    have u7 := (c166 h · u0 u4 u5)
    have u8 := (c278 h · u1 u4 u5 u6)
    exact c436 h u2 u7 u3 u8

theorem c469 : ¬ E m 2 2 4 → False :=
  by
    intro a0
    have u0 := (c468 h ·)
    have u1 := yes (c465 h ·)
    have u2 := (c456 h ·)
    have u3 := (c459 h ·)
    exact c183 h u2 u1 u0 a0 u3

theorem c470 : E m 2 4 5 → False :=
  by
    intro a0
    have u0 := yes (c469 h ·)
    exact c50 h u0 a0

theorem c471 : E m 2 4 6 → False :=
  by
    intro a0
    have u0 := yes (c469 h ·)
    exact c51 h u0 a0

theorem c472 : E m 2 4 7 → False :=
  by
    intro a0
    have u0 := yes (c469 h ·)
    exact c52 h u0 a0

theorem c473 : W m 432 2 4 → False :=
  by
    intro a0
    have u0 := yes (c469 h ·)
    have u1 := (c466 h ·)
    exact c403 h u0 u1 a0

theorem c474 : W m 368 2 4 → False :=
  by
    intro a0
    have u0 := (c472 h ·)
    have u1 := (c467 h ·)
    have u2 := (c470 h ·)
    have u3 := (c471 h ·)
    exact c278 h a0 u1 u2 u3 u0

theorem c475 : False :=
  by
    have u0 := (c473 h ·)
    have u1 := (c474 h ·)
    have u2 := (c448 h ·)
    have u3 := (c449 h ·)
    exact c436 h u3 u0 u2 u1

end DepthNineCase12

theorem Bounds.d9_prefix_12 : Bounds.d9_prefix_12.Statement := fun _ => DepthNineCase12.c475
