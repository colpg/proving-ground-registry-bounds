import Bounds.DepthNineStatements
open NinePrefix
namespace DepthNineCase15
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

private theorem finalYes {m : Layers} (h : (CompletesAt 15) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 15 x = r) (hi : i < 9) (one : outputOne x i) : W m r 4 i := by
  subst r
  exact (h x hx i hi).mpr one

private theorem finalNo {m : Layers} (h : (CompletesAt 15) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 15 x = r) (hi : i < 9) (zero : ¬ outputOne x i) : ¬ W m r 4 i := by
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
private theorem f0 (h : (CompletesAt 15) m) : ¬ W m 488 4 3 :=
  finalNo h (x := 47) (by decide) (by decide) (by decide) (by decide)

private theorem f1 (h : (CompletesAt 15) m) : ¬ W m 352 4 5 :=
  finalNo h (x := 13) (by decide) (by decide) (by decide) (by decide)

private theorem f2 (h : (CompletesAt 15) m) : W m 352 4 6 :=
  finalYes h (x := 13) (by decide) (by decide) (by decide) (by decide)

private theorem f3 (h : (CompletesAt 15) m) : ¬ W m 80 4 5 :=
  finalNo h (x := 20) (by decide) (by decide) (by decide) (by decide)

private theorem f4 (h : (CompletesAt 15) m) : ¬ W m 386 4 5 :=
  finalNo h (x := 131) (by decide) (by decide) (by decide) (by decide)

private theorem f5 (h : (CompletesAt 15) m) : W m 494 4 2 :=
  finalYes h (x := 239) (by decide) (by decide) (by decide) (by decide)

private theorem f6 (h : (CompletesAt 15) m) : W m 494 4 3 :=
  finalYes h (x := 239) (by decide) (by decide) (by decide) (by decide)

private theorem f7 (h : (CompletesAt 15) m) : W m 472 4 4 :=
  finalYes h (x := 59) (by decide) (by decide) (by decide) (by decide)

private theorem f8 (h : (CompletesAt 15) m) : ¬ W m 472 4 3 :=
  finalNo h (x := 59) (by decide) (by decide) (by decide) (by decide)

private theorem f9 (h : (CompletesAt 15) m) : ¬ W m 466 4 3 :=
  finalNo h (x := 151) (by decide) (by decide) (by decide) (by decide)

private theorem f10 (h : (CompletesAt 15) m) : W m 483 4 3 :=
  finalYes h (x := 399) (by decide) (by decide) (by decide) (by decide)

private theorem f11 (h : (CompletesAt 15) m) : W m 483 4 4 :=
  finalYes h (x := 399) (by decide) (by decide) (by decide) (by decide)

private theorem f12 (h : (CompletesAt 15) m) : ¬ W m 72 4 6 :=
  finalNo h (x := 40) (by decide) (by decide) (by decide) (by decide)

private theorem f13 (h : (CompletesAt 15) m) : ¬ W m 482 4 3 :=
  finalNo h (x := 143) (by decide) (by decide) (by decide) (by decide)

private theorem f14 (h : (CompletesAt 15) m) : W m 482 4 4 :=
  finalYes h (x := 143) (by decide) (by decide) (by decide) (by decide)

private theorem f15 (h : (CompletesAt 15) m) : W m 364 4 4 :=
  finalYes h (x := 109) (by decide) (by decide) (by decide) (by decide)

private theorem f16 (h : (CompletesAt 15) m) : ¬ W m 272 4 6 :=
  finalNo h (x := 17) (by decide) (by decide) (by decide) (by decide)

private theorem f17 (h : (CompletesAt 15) m) : ¬ W m 336 4 5 :=
  finalNo h (x := 21) (by decide) (by decide) (by decide) (by decide)

private theorem f18 (h : (CompletesAt 15) m) : W m 490 4 3 :=
  finalYes h (x := 175) (by decide) (by decide) (by decide) (by decide)

private theorem f19 (h : (CompletesAt 15) m) : ¬ W m 16 4 7 :=
  finalNo h (x := 16) (by decide) (by decide) (by decide) (by decide)

private theorem f20 (h : (CompletesAt 15) m) : ¬ W m 120 4 4 :=
  finalNo h (x := 60) (by decide) (by decide) (by decide) (by decide)

private theorem f21 (h : (CompletesAt 15) m) : W m 467 4 3 :=
  finalYes h (x := 407) (by decide) (by decide) (by decide) (by decide)

private theorem f22 (h : (CompletesAt 15) m) : W m 491 4 2 :=
  finalYes h (x := 431) (by decide) (by decide) (by decide) (by decide)

private theorem f23 (h : (CompletesAt 15) m) : ¬ W m 450 4 4 :=
  finalNo h (x := 135) (by decide) (by decide) (by decide) (by decide)

private theorem f24 (h : (CompletesAt 15) m) : W m 450 4 5 :=
  finalYes h (x := 135) (by decide) (by decide) (by decide) (by decide)

private theorem f25 (h : (CompletesAt 15) m) : W m 474 4 3 :=
  finalYes h (x := 187) (by decide) (by decide) (by decide) (by decide)

private theorem f26 (h : (CompletesAt 15) m) : ¬ W m 344 4 4 :=
  finalNo h (x := 57) (by decide) (by decide) (by decide) (by decide)

private theorem f27 (h : (CompletesAt 15) m) : W m 376 4 4 :=
  finalYes h (x := 61) (by decide) (by decide) (by decide) (by decide)

private theorem f28 (h : (CompletesAt 15) m) : ¬ W m 376 4 3 :=
  finalNo h (x := 61) (by decide) (by decide) (by decide) (by decide)

private theorem f29 (h : (CompletesAt 15) m) : ¬ W m 498 4 2 :=
  finalNo h (x := 159) (by decide) (by decide) (by decide) (by decide)

private theorem f30 (h : (CompletesAt 15) m) : ¬ W m 402 4 4 :=
  finalNo h (x := 147) (by decide) (by decide) (by decide) (by decide)

private theorem f31 (h : (CompletesAt 15) m) : W m 492 4 3 :=
  finalYes h (x := 111) (by decide) (by decide) (by decide) (by decide)

private theorem f32 (h : (CompletesAt 15) m) : ¬ W m 456 4 4 :=
  finalNo h (x := 43) (by decide) (by decide) (by decide) (by decide)

private theorem f33 (h : (CompletesAt 15) m) : ¬ W m 456 4 3 :=
  finalNo h (x := 43) (by decide) (by decide) (by decide) (by decide)

private theorem f34 (h : (CompletesAt 15) m) : W m 495 4 1 :=
  finalYes h (x := 495) (by decide) (by decide) (by decide) (by decide)

private theorem f35 (h : (CompletesAt 15) m) : W m 495 4 2 :=
  finalYes h (x := 495) (by decide) (by decide) (by decide) (by decide)

private theorem f36 (h : (CompletesAt 15) m) : ¬ W m 368 4 4 :=
  finalNo h (x := 29) (by decide) (by decide) (by decide) (by decide)

private theorem f37 (h : (CompletesAt 15) m) : W m 368 4 5 :=
  finalYes h (x := 29) (by decide) (by decide) (by decide) (by decide)

private theorem f38 (h : (CompletesAt 15) m) : ¬ W m 400 4 5 :=
  finalNo h (x := 19) (by decide) (by decide) (by decide) (by decide)

private theorem f39 (h : (CompletesAt 15) m) : W m 400 4 6 :=
  finalYes h (x := 19) (by decide) (by decide) (by decide) (by decide)

private theorem f40 (h : (CompletesAt 15) m) : W m 458 4 4 :=
  finalYes h (x := 171) (by decide) (by decide) (by decide) (by decide)

private theorem f41 (h : (CompletesAt 15) m) : ¬ W m 464 4 4 :=
  finalNo h (x := 23) (by decide) (by decide) (by decide) (by decide)

private theorem b0 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 4) (a4 : ¬ E m t 3 4) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b1 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 7) (a6 : ¬ E m t 5 6) (a7 : ¬ E m t 5 7) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  have h7 : m.partner t 5 ≠ 7 := fun v => a7 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b2 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 7) (a7 : ¬ E m t 6 7) : False := by
  have h7 : m.partner t 6 ≠ 7 := fun v => a7 ((edge m (by decide : 6 < 9)).mpr v)
  omega

private theorem b3 {t : Nat} (lim : 5 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a5 : ¬ E m t 5 6) : False := by
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b4 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 8) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) (a8 : ¬ E m t 4 8) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  have h8 : m.partner t 4 ≠ 8 := fun v => a8 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b5 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 6) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b6 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 6) (a6 : ¬ E m t 5 6) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b7 {t : Nat} (lim : 1 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b8 {t : Nat} (lim : 1 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b9 {t : Nat} (lim : 1 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a1 : ¬ E m t 1 2) : False := by
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b10 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 5) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b11 {t : Nat} (lim : 3 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b12 {t : Nat} (lim : 3 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a3 : ¬ E m t 3 4) : False := by
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b13 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 5) : False := by
  omega

private theorem b14 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 5) (a5 : ¬ E m t 4 5) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b15 {t : Nat} (lim : 0 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a0 : ¬ E m t 0 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h0 : m.partner t 4 ≠ 0 := fun v => a0 ((show E m t 4 0 from (edge m (by decide : 4 < 9)).mpr v))
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b16 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 4) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b17 {t : Nat} (lim : 2 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b18 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 7) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b19 {t : Nat} (lim : 4 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a4 : ¬ E m t 4 5) : False := by
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b20 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 8) (a6 : ¬ E m t 5 6) (a7 : ¬ E m t 5 7) (a8 : ¬ E m t 5 8) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  have h7 : m.partner t 5 ≠ 7 := fun v => a7 ((edge m (by decide : 5 < 9)).mpr v)
  have h8 : m.partner t 5 ≠ 8 := fun v => a8 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b21 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 5) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) (a5 : ¬ E m t 1 5) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  have h5 : m.partner t 1 ≠ 5 := fun v => a5 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b22 {t : Nat} (lim : 1 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a1 : ¬ E m t 1 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h1 : m.partner t 5 ≠ 1 := fun v => a1 ((show E m t 5 1 from (edge m (by decide : 5 < 9)).mpr v))
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b23 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 7) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) (a7 : ¬ E m t 3 7) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  have h7 : m.partner t 3 ≠ 7 := fun v => a7 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b24 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 3) (a3 : ¬ E m t 2 3) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b25 {t : Nat} (lim : 2 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a2 : ¬ E m t 2 3) : False := by
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b26 {t : Nat} (lim : 0 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a0 : ¬ E m t 0 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h0 : m.partner t 3 ≠ 0 := fun v => a0 ((show E m t 3 0 from (edge m (by decide : 3 < 9)).mpr v))
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b27 {t : Nat} (lim : 0 ≤ m.partner t 1 ∧ m.partner t 1 < 1) (a0 : ¬ E m t 0 1) : False := by
  have h0 : m.partner t 1 ≠ 0 := fun v => a0 ((show E m t 1 0 from (edge m (by decide : 1 < 9)).mpr v))
  omega

private theorem b28 {t : Nat} (lim : 4 ≤ m.partner t 7 ∧ m.partner t 7 < 7) (a4 : ¬ E m t 4 7) (a5 : ¬ E m t 5 7) (a6 : ¬ E m t 6 7) : False := by
  have h4 : m.partner t 7 ≠ 4 := fun v => a4 ((show E m t 7 4 from (edge m (by decide : 7 < 9)).mpr v))
  have h5 : m.partner t 7 ≠ 5 := fun v => a5 ((show E m t 7 5 from (edge m (by decide : 7 < 9)).mpr v))
  have h6 : m.partner t 7 ≠ 6 := fun v => a6 ((show E m t 7 6 from (edge m (by decide : 7 < 9)).mpr v))
  omega

private theorem b29 {t : Nat} (lim : 4 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b30 {t : Nat} (lim : 4 ≤ m.partner t 4 ∧ m.partner t 4 < 4) : False := by
  omega

variable (h : (CompletesAt 15) m)
include h

theorem c0 : E m 0 1 3 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 1 6 0 lt39 (by decide) a0 a1

theorem c1 : E m 0 1 3 → E m 0 3 7 → False :=
  fun a0 a1 => X 3 1 7 0 lt39 (by decide) a0 a1

theorem c2 : E m 0 3 4 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 4 5 0 lt39 (by decide) a0 a1

theorem c3 : E m 0 0 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 0 5 0 lt49 (by decide) a0 a1

theorem c4 : E m 0 0 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 0 6 0 lt49 (by decide) a0 a1

theorem c5 : E m 0 0 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 0 7 0 lt49 (by decide) a0 a1

theorem c6 : E m 0 0 4 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 0 8 0 lt49 (by decide) a0 a1

theorem c7 : E m 0 1 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 1 5 0 lt49 (by decide) a0 a1

theorem c8 : E m 0 1 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 1 6 0 lt49 (by decide) a0 a1

theorem c9 : E m 0 1 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 1 7 0 lt49 (by decide) a0 a1

theorem c10 : E m 0 1 4 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 1 8 0 lt49 (by decide) a0 a1

theorem c11 : E m 0 2 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 2 5 0 lt49 (by decide) a0 a1

theorem c12 : E m 0 2 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 2 6 0 lt49 (by decide) a0 a1

theorem c13 : E m 0 2 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 2 7 0 lt49 (by decide) a0 a1

theorem c14 : E m 0 2 4 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 2 8 0 lt49 (by decide) a0 a1

theorem c15 : E m 0 3 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 3 5 0 lt49 (by decide) a0 a1

theorem c16 : E m 0 3 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 3 6 0 lt49 (by decide) a0 a1

theorem c17 : E m 0 3 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 3 7 0 lt49 (by decide) a0 a1

theorem c18 : E m 0 3 4 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 3 8 0 lt49 (by decide) a0 a1

theorem c19 : E m 0 4 5 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 5 6 0 lt49 (by decide) a0 a1

theorem c20 : E m 0 1 5 → E m 0 4 5 → False :=
  fun a0 a1 => X 5 1 4 0 lt59 (by decide) a0 a1

theorem c21 : E m 0 3 5 → E m 0 4 5 → False :=
  fun a0 a1 => X 5 3 4 0 lt59 (by decide) a0 a1

theorem c22 : E m 0 3 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 3 6 0 lt59 (by decide) a0 a1

theorem c23 : E m 0 3 5 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 3 7 0 lt59 (by decide) a0 a1

theorem c24 : E m 0 4 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 4 6 0 lt59 (by decide) a0 a1

theorem c25 : E m 0 4 5 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 4 7 0 lt59 (by decide) a0 a1

theorem c26 : E m 1 2 3 → E m 1 2 4 → False :=
  fun a0 a1 => X 2 3 4 1 lt29 (by decide) a0 a1

theorem c27 : E m 1 0 3 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 0 5 1 lt39 (by decide) a0 a1

theorem c28 : E m 1 1 3 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 1 5 1 lt39 (by decide) a0 a1

theorem c29 : E m 1 2 3 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 2 5 1 lt39 (by decide) a0 a1

theorem c30 : E m 1 3 4 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 4 5 1 lt39 (by decide) a0 a1

theorem c31 : E m 1 0 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 0 5 1 lt49 (by decide) a0 a1

theorem c32 : E m 1 0 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 0 6 1 lt49 (by decide) a0 a1

theorem c33 : E m 1 0 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 0 7 1 lt49 (by decide) a0 a1

theorem c34 : E m 1 1 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 1 5 1 lt49 (by decide) a0 a1

theorem c35 : E m 1 1 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 1 6 1 lt49 (by decide) a0 a1

theorem c36 : E m 1 1 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 1 7 1 lt49 (by decide) a0 a1

theorem c37 : E m 1 1 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 1 8 1 lt49 (by decide) a0 a1

theorem c38 : E m 1 2 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 2 5 1 lt49 (by decide) a0 a1

theorem c39 : E m 1 2 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 2 6 1 lt49 (by decide) a0 a1

theorem c40 : E m 1 2 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 2 7 1 lt49 (by decide) a0 a1

theorem c41 : E m 1 2 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 2 8 1 lt49 (by decide) a0 a1

theorem c42 : E m 1 3 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 3 5 1 lt49 (by decide) a0 a1

theorem c43 : E m 1 3 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 3 6 1 lt49 (by decide) a0 a1

theorem c44 : E m 1 3 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 3 7 1 lt49 (by decide) a0 a1

theorem c45 : E m 1 3 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 3 8 1 lt49 (by decide) a0 a1

theorem c46 : E m 1 4 5 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 5 6 1 lt49 (by decide) a0 a1

theorem c47 : E m 1 1 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 1 6 1 lt59 (by decide) a0 a1

theorem c48 : E m 1 1 5 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 1 7 1 lt59 (by decide) a0 a1

theorem c49 : E m 1 1 5 → E m 1 5 8 → False :=
  fun a0 a1 => X 5 1 8 1 lt59 (by decide) a0 a1

theorem c50 : E m 1 2 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 2 6 1 lt59 (by decide) a0 a1

theorem c51 : E m 1 2 5 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 2 7 1 lt59 (by decide) a0 a1

theorem c52 : E m 1 2 5 → E m 1 5 8 → False :=
  fun a0 a1 => X 5 2 8 1 lt59 (by decide) a0 a1

theorem c53 : E m 1 3 5 → E m 1 4 5 → False :=
  fun a0 a1 => X 5 3 4 1 lt59 (by decide) a0 a1

theorem c54 : E m 1 3 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 3 6 1 lt59 (by decide) a0 a1

theorem c55 : E m 1 3 5 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 3 7 1 lt59 (by decide) a0 a1

theorem c56 : E m 1 3 5 → E m 1 5 8 → False :=
  fun a0 a1 => X 5 3 8 1 lt59 (by decide) a0 a1

theorem c57 : E m 1 4 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 4 6 1 lt59 (by decide) a0 a1

theorem c58 : E m 1 4 6 → E m 1 5 6 → False :=
  fun a0 a1 => X 6 4 5 1 lt69 (by decide) a0 a1

theorem c59 : E m 2 1 3 → E m 2 1 5 → False :=
  fun a0 a1 => X 1 3 5 2 lt19 (by decide) a0 a1

theorem c60 : E m 2 1 3 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 1 5 2 lt39 (by decide) a0 a1

theorem c61 : E m 2 1 3 → E m 2 3 6 → False :=
  fun a0 a1 => X 3 1 6 2 lt39 (by decide) a0 a1

theorem c62 : E m 2 1 3 → E m 2 3 7 → False :=
  fun a0 a1 => X 3 1 7 2 lt39 (by decide) a0 a1

theorem c63 : E m 2 2 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 2 4 2 lt39 (by decide) a0 a1

theorem c64 : E m 2 3 4 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 4 5 2 lt39 (by decide) a0 a1

theorem c65 : E m 2 0 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 0 5 2 lt49 (by decide) a0 a1

theorem c66 : E m 2 0 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 0 6 2 lt49 (by decide) a0 a1

theorem c67 : E m 2 0 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 0 7 2 lt49 (by decide) a0 a1

theorem c68 : E m 2 1 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 1 5 2 lt49 (by decide) a0 a1

theorem c69 : E m 2 1 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 1 6 2 lt49 (by decide) a0 a1

theorem c70 : E m 2 1 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 1 7 2 lt49 (by decide) a0 a1

theorem c71 : E m 2 1 4 → E m 2 4 8 → False :=
  fun a0 a1 => X 4 1 8 2 lt49 (by decide) a0 a1

theorem c72 : E m 2 2 4 → E m 2 3 4 → False :=
  fun a0 a1 => X 4 2 3 2 lt49 (by decide) a0 a1

theorem c73 : E m 2 2 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 2 5 2 lt49 (by decide) a0 a1

theorem c74 : E m 2 2 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 2 6 2 lt49 (by decide) a0 a1

theorem c75 : E m 2 2 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 2 7 2 lt49 (by decide) a0 a1

theorem c76 : E m 2 2 4 → E m 2 4 8 → False :=
  fun a0 a1 => X 4 2 8 2 lt49 (by decide) a0 a1

theorem c77 : E m 2 3 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 3 5 2 lt49 (by decide) a0 a1

theorem c78 : E m 2 3 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 3 6 2 lt49 (by decide) a0 a1

theorem c79 : E m 2 3 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 3 7 2 lt49 (by decide) a0 a1

theorem c80 : E m 2 3 4 → E m 2 4 8 → False :=
  fun a0 a1 => X 4 3 8 2 lt49 (by decide) a0 a1

theorem c81 : E m 2 1 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 1 6 2 lt59 (by decide) a0 a1

theorem c82 : E m 2 1 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 1 7 2 lt59 (by decide) a0 a1

theorem c83 : E m 2 2 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 2 6 2 lt59 (by decide) a0 a1

theorem c84 : E m 2 2 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 2 7 2 lt59 (by decide) a0 a1

theorem c85 : E m 2 3 5 → E m 2 4 5 → False :=
  fun a0 a1 => X 5 3 4 2 lt59 (by decide) a0 a1

theorem c86 : E m 2 3 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 3 6 2 lt59 (by decide) a0 a1

theorem c87 : E m 2 3 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 3 7 2 lt59 (by decide) a0 a1

theorem c88 : E m 2 4 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 4 6 2 lt59 (by decide) a0 a1

theorem c89 : E m 2 4 7 → E m 2 5 7 → False :=
  fun a0 a1 => X 7 4 5 2 lt79 (by decide) a0 a1

theorem c90 : E m 3 0 1 → E m 3 0 4 → False :=
  fun a0 a1 => X 0 1 4 3 lt09 (by decide) a0 a1

theorem c91 : E m 3 2 3 → E m 3 2 4 → False :=
  fun a0 a1 => X 2 3 4 3 lt29 (by decide) a0 a1

theorem c92 : E m 3 2 3 → E m 3 3 4 → False :=
  fun a0 a1 => X 3 2 4 3 lt39 (by decide) a0 a1

theorem c93 : E m 3 2 3 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 2 5 3 lt39 (by decide) a0 a1

theorem c94 : E m 3 2 3 → E m 3 3 6 → False :=
  fun a0 a1 => X 3 2 6 3 lt39 (by decide) a0 a1

theorem c95 : E m 3 2 3 → E m 3 3 7 → False :=
  fun a0 a1 => X 3 2 7 3 lt39 (by decide) a0 a1

theorem c96 : E m 3 3 4 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 4 5 3 lt39 (by decide) a0 a1

theorem c97 : E m 3 0 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 0 5 3 lt49 (by decide) a0 a1

theorem c98 : E m 3 1 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 1 5 3 lt49 (by decide) a0 a1

theorem c99 : E m 3 2 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 2 5 3 lt49 (by decide) a0 a1

theorem c100 : E m 3 3 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 3 5 3 lt49 (by decide) a0 a1

theorem c101 : E m 3 3 4 → E m 3 4 6 → False :=
  fun a0 a1 => X 4 3 6 3 lt49 (by decide) a0 a1

theorem c102 : E m 3 3 4 → E m 3 4 7 → False :=
  fun a0 a1 => X 4 3 7 3 lt49 (by decide) a0 a1

theorem c103 : E m 3 1 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 1 6 3 lt59 (by decide) a0 a1

theorem c104 : E m 3 2 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 2 6 3 lt59 (by decide) a0 a1

theorem c105 : E m 3 3 5 → E m 3 4 5 → False :=
  fun a0 a1 => X 5 3 4 3 lt59 (by decide) a0 a1

theorem c106 : E m 3 3 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 3 6 3 lt59 (by decide) a0 a1

theorem c107 : E m 3 4 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 4 6 3 lt59 (by decide) a0 a1

theorem c108 : E m 3 4 5 → E m 3 5 7 → False :=
  fun a0 a1 => X 5 4 7 3 lt59 (by decide) a0 a1

theorem c109 : E m 3 4 6 → E m 3 5 6 → False :=
  fun a0 a1 => X 6 4 5 3 lt69 (by decide) a0 a1

theorem c110 : E m 3 5 7 → E m 3 6 7 → False :=
  fun a0 a1 => X 7 5 6 3 lt79 (by decide) a0 a1

theorem c111 : ¬ W m 488 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b0 (t := 0) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c112 : W m 488 1 3 → ¬ W m 488 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b0 (t := 1) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c113 : W m 488 2 3 → ¬ W m 488 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b0 (t := 2) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c114 : W m 488 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b0 (t := 3) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 (f0 h)) a1

theorem c115 : E m 0 6 7 → W m 352 1 6 → False :=
  fun a0 a1 => G1 352 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c116 : ¬ W m 352 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b1 (t := 0) (drops (r := 352) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c117 : ¬ W m 352 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b2 (t := 0) (drops (r := 352) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c118 : E m 1 5 6 → ¬ W m 352 2 5 → W m 352 1 5 → W m 352 1 6 → False :=
  fun a0 a1 a2 a3 => G2 352 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c119 : E m 1 5 6 → ¬ W m 352 2 6 → W m 352 1 5 → False :=
  fun a0 a1 a2 => G3 352 1 5 6 lt56 lt69 a0 a1 a2

theorem c120 : ¬ W m 352 1 6 → W m 352 2 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b3 (t := 1) (rises (r := 352) (i := 6) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c121 : E m 2 5 6 → ¬ W m 352 3 5 → W m 352 2 5 → W m 352 2 6 → False :=
  fun a0 a1 a2 a3 => G2 352 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c122 : E m 2 6 7 → W m 352 3 6 → ¬ W m 352 2 6 → False :=
  fun a0 a1 a2 => G0 352 2 6 7 lt67 lt79 a0 a1 a2

theorem c123 : ¬ W m 352 2 6 → W m 352 3 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b3 (t := 2) (rises (r := 352) (i := 6) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c124 : W m 352 3 5 → ¬ E m 3 5 6 → ¬ E m 3 5 7 → False :=
  fun a0 a1 a2 => b1 (t := 3) (drops (r := 352) (i := 5) (b := 7) (by decide) (by decide) a0 (f1 h)) a1 a2

theorem c125 : ¬ W m 352 3 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b3 (t := 3) (rises (r := 352) (i := 6) (b := 5) (by decide) (by decide) a0 (f2 h)) a1

theorem c126 : E m 0 4 6 → ¬ W m 80 1 4 → False :=
  fun a0 a1 => G2 80 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c127 : E m 0 4 6 → ¬ W m 80 1 6 → False :=
  fun a0 a1 => G3 80 0 4 6 lt46 lt69 a0 a1 rfl

theorem c128 : E m 1 4 6 → ¬ W m 80 2 4 → W m 80 1 4 → W m 80 1 6 → False :=
  fun a0 a1 a2 a3 => G2 80 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c129 : W m 80 2 4 → ¬ W m 80 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → ¬ E m 2 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b4 (t := 2) (drops (r := 80) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c130 : E m 3 4 5 → W m 80 3 4 → False :=
  fun a0 a1 => G3 80 3 4 5 lt45 lt59 a0 (f3 h) a1

theorem c131 : E m 0 1 4 → ¬ W m 386 1 4 → False :=
  fun a0 a1 => G3 386 0 1 4 lt14 lt49 a0 a1 rfl

theorem c132 : W m 386 1 4 → ¬ W m 386 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b5 (t := 1) (drops (r := 386) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c133 : E m 2 4 5 → ¬ W m 386 3 5 → W m 386 2 4 → False :=
  fun a0 a1 a2 => G3 386 2 4 5 lt45 lt59 a0 a1 a2

theorem c134 : W m 386 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b6 (t := 3) (drops (r := 386) (i := 5) (b := 6) (by decide) (by decide) a0 (f4 h)) a1

theorem c135 : E m 0 3 4 → W m 494 1 3 → False :=
  fun a0 a1 => G1 494 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c136 : W m 494 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b7 (t := 0) (rises (r := 494) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c137 : E m 1 2 4 → W m 494 2 2 → ¬ W m 494 1 4 → False :=
  fun a0 a1 a2 => G1 494 1 2 4 lt24 lt49 a0 a1 a2

theorem c138 : E m 1 3 4 → W m 494 2 3 → ¬ W m 494 1 4 → False :=
  fun a0 a1 a2 => G1 494 1 3 4 lt34 lt49 a0 a1 a2

theorem c139 : ¬ W m 494 1 3 → W m 494 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b8 (t := 1) (rises (r := 494) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c140 : ¬ W m 494 1 4 → W m 494 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b7 (t := 1) (rises (r := 494) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c141 : E m 2 2 3 → W m 494 3 2 → ¬ W m 494 2 2 → False :=
  fun a0 a1 a2 => G0 494 2 2 3 lt23 lt39 a0 a1 a2

theorem c142 : E m 2 2 3 → W m 494 3 2 → ¬ W m 494 2 3 → False :=
  fun a0 a1 a2 => G1 494 2 2 3 lt23 lt39 a0 a1 a2

theorem c143 : E m 2 2 4 → W m 494 3 2 → ¬ W m 494 2 4 → False :=
  fun a0 a1 a2 => G1 494 2 2 4 lt24 lt49 a0 a1 a2

theorem c144 : E m 2 3 4 → W m 494 3 3 → ¬ W m 494 2 3 → False :=
  fun a0 a1 a2 => G0 494 2 3 4 lt34 lt49 a0 a1 a2

theorem c145 : E m 2 3 4 → W m 494 3 3 → ¬ W m 494 2 4 → False :=
  fun a0 a1 a2 => G1 494 2 3 4 lt34 lt49 a0 a1 a2

theorem c146 : ¬ W m 494 2 3 → W m 494 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b8 (t := 2) (rises (r := 494) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c147 : E m 3 2 3 → ¬ W m 494 3 3 → False :=
  fun a0 a1 => G1 494 3 2 3 lt23 lt39 a0 (f5 h) a1

theorem c148 : ¬ W m 494 3 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b9 (t := 3) (rises (r := 494) (i := 2) (b := 1) (by decide) (by decide) a0 (f5 h)) a1

theorem c149 : ¬ W m 494 3 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 => b8 (t := 3) (rises (r := 494) (i := 3) (b := 1) (by decide) (by decide) a0 (f6 h)) a1 a2

theorem c150 : E m 0 3 4 → ¬ W m 472 1 3 → False :=
  fun a0 a1 => G2 472 0 3 4 lt34 lt49 a0 a1 rfl rfl

theorem c151 : E m 0 4 5 → W m 472 1 4 → False :=
  fun a0 a1 => G1 472 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c152 : E m 0 4 5 → ¬ W m 472 1 5 → False :=
  fun a0 a1 => G3 472 0 4 5 lt45 lt59 a0 a1 rfl

theorem c153 : ¬ W m 472 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → False :=
  fun a0 a1 a2 => b10 (t := 0) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) rfl a0) a1 a2

theorem c154 : W m 472 1 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 => b11 (t := 0) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) bitZero a0) a1 a2

theorem c155 : W m 472 1 3 → ¬ W m 472 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b10 (t := 1) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c156 : ¬ W m 472 1 4 → W m 472 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b12 (t := 1) (rises (r := 472) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c157 : W m 472 1 5 → ¬ W m 472 2 5 → False :=
  fun a0 a1 => b13 (t := 1) (drops (r := 472) (i := 5) (b := 5) (by decide) (by decide) a0 a1)

theorem c158 : ¬ W m 472 1 5 → W m 472 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 => b11 (t := 1) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c159 : E m 2 3 5 → ¬ W m 472 3 3 → W m 472 2 3 → W m 472 2 5 → False :=
  fun a0 a1 a2 a3 => G2 472 2 3 5 lt35 lt59 a0 a1 a2 a3

theorem c160 : E m 2 4 5 → W m 472 3 4 → ¬ W m 472 2 4 → False :=
  fun a0 a1 a2 => G0 472 2 4 5 lt45 lt59 a0 a1 a2

theorem c161 : E m 2 4 5 → W m 472 3 4 → ¬ W m 472 2 5 → False :=
  fun a0 a1 a2 => G1 472 2 4 5 lt45 lt59 a0 a1 a2

theorem c162 : W m 472 2 3 → ¬ W m 472 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b10 (t := 2) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c163 : ¬ W m 472 2 5 → W m 472 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b11 (t := 2) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c164 : E m 3 4 5 → ¬ W m 472 3 5 → False :=
  fun a0 a1 => G1 472 3 4 5 lt45 lt59 a0 (f7 h) a1

theorem c165 : W m 472 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b10 (t := 3) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) a0 (f8 h)) a1 a2

theorem c166 : ¬ W m 472 3 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b12 (t := 3) (rises (r := 472) (i := 4) (b := 3) (by decide) (by decide) a0 (f7 h)) a1

theorem c167 : E m 0 1 3 → ¬ W m 466 1 3 → False :=
  fun a0 a1 => G3 466 0 1 3 lt13 lt39 a0 a1 rfl

theorem c168 : ¬ W m 466 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b14 (t := 0) (drops (r := 466) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c169 : E m 1 3 4 → ¬ W m 466 2 3 → W m 466 1 3 → W m 466 1 4 → False :=
  fun a0 a1 a2 a3 => G2 466 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c170 : E m 2 1 3 → ¬ W m 466 3 3 → W m 466 2 3 → False :=
  fun a0 a1 a2 => G4 466 2 1 3 lt13 lt39 a0 a1 a2

theorem c171 : W m 466 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b10 (t := 3) (drops (r := 466) (i := 3) (b := 5) (by decide) (by decide) a0 (f9 h)) a1 a2

theorem c172 : E m 0 0 4 → ¬ W m 483 1 4 → False :=
  fun a0 a1 => G3 483 0 0 4 lt04 lt49 a0 a1 rfl

theorem c173 : E m 0 1 4 → ¬ W m 483 1 4 → False :=
  fun a0 a1 => G3 483 0 1 4 lt14 lt49 a0 a1 rfl

theorem c174 : E m 0 2 3 → W m 483 1 3 → False :=
  fun a0 a1 => G5 483 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c175 : E m 0 2 4 → W m 483 1 4 → False :=
  fun a0 a1 => G5 483 0 2 4 lt24 lt49 a0 a1 bitZero bitZero

theorem c176 : E m 0 3 4 → W m 483 1 3 → False :=
  fun a0 a1 => G0 483 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c177 : E m 0 3 4 → W m 483 1 4 → False :=
  fun a0 a1 => G5 483 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c178 : W m 483 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b15 (t := 0) (rises (r := 483) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c179 : E m 1 3 4 → W m 483 2 4 → ¬ W m 483 1 3 → ¬ W m 483 1 4 → False :=
  fun a0 a1 a2 a3 => G5 483 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c180 : ¬ W m 483 1 4 → W m 483 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b15 (t := 1) (rises (r := 483) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c181 : ¬ W m 483 2 4 → W m 483 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b15 (t := 2) (rises (r := 483) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c182 : E m 3 3 4 → ¬ W m 483 3 4 → False :=
  fun a0 a1 => G1 483 3 3 4 lt34 lt49 a0 (f10 h) a1

theorem c183 : ¬ W m 483 3 4 → ¬ E m 3 0 4 → ¬ E m 3 1 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b15 (t := 3) (rises (r := 483) (i := 4) (b := 0) (by decide) (by decide) a0 (f11 h)) a1 a2 a3 a4

theorem c184 : E m 0 3 4 → ¬ W m 72 1 4 → False :=
  fun a0 a1 => G3 72 0 3 4 lt34 lt49 a0 a1 rfl

theorem c185 : E m 0 3 5 → ¬ W m 72 1 5 → False :=
  fun a0 a1 => G3 72 0 3 5 lt35 lt59 a0 a1 rfl

theorem c186 : E m 1 4 5 → ¬ W m 72 2 5 → W m 72 1 4 → False :=
  fun a0 a1 a2 => G3 72 1 4 5 lt45 lt59 a0 a1 a2

theorem c187 : E m 1 4 5 → ¬ W m 72 2 5 → W m 72 1 5 → False :=
  fun a0 a1 a2 => G4 72 1 4 5 lt45 lt59 a0 a1 a2

theorem c188 : E m 2 4 5 → ¬ W m 72 3 5 → W m 72 2 5 → False :=
  fun a0 a1 a2 => G4 72 2 4 5 lt45 lt59 a0 a1 a2

theorem c189 : E m 3 5 6 → W m 72 3 5 → False :=
  fun a0 a1 => G3 72 3 5 6 lt56 lt69 a0 (f12 h) a1

theorem c190 : E m 0 1 2 → ¬ W m 482 1 2 → False :=
  fun a0 a1 => G3 482 0 1 2 lt12 lt29 a0 a1 rfl

theorem c191 : E m 0 3 4 → W m 482 1 4 → False :=
  fun a0 a1 => G5 482 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c192 : W m 482 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b8 (t := 0) (rises (r := 482) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c193 : W m 482 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b7 (t := 0) (rises (r := 482) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c194 : E m 1 2 4 → W m 482 2 2 → ¬ W m 482 1 4 → False :=
  fun a0 a1 a2 => G1 482 1 2 4 lt24 lt49 a0 a1 a2

theorem c195 : E m 1 3 4 → W m 482 2 4 → ¬ W m 482 1 3 → ¬ W m 482 1 4 → False :=
  fun a0 a1 a2 a3 => G5 482 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c196 : W m 482 1 2 → ¬ W m 482 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b16 (t := 1) (drops (r := 482) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c197 : ¬ W m 482 1 4 → W m 482 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b7 (t := 1) (rises (r := 482) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c198 : W m 482 2 2 → ¬ W m 482 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b16 (t := 2) (drops (r := 482) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c199 : ¬ W m 482 2 4 → W m 482 3 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b7 (t := 2) (rises (r := 482) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c200 : E m 3 2 3 → W m 482 3 2 → False :=
  fun a0 a1 => G3 482 3 2 3 lt23 lt39 a0 (f13 h) a1

theorem c201 : ¬ W m 482 3 4 → ¬ E m 3 1 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 a3 => b7 (t := 3) (rises (r := 482) (i := 4) (b := 1) (by decide) (by decide) a0 (f14 h)) a1 a2 a3

theorem c202 : E m 0 6 7 → W m 364 1 6 → False :=
  fun a0 a1 => G1 364 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c203 : W m 364 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b17 (t := 0) (rises (r := 364) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c204 : E m 1 4 6 → W m 364 2 6 → ¬ W m 364 1 4 → ¬ W m 364 1 6 → False :=
  fun a0 a1 a2 a3 => G5 364 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c205 : E m 2 5 6 → W m 364 3 5 → ¬ W m 364 2 6 → False :=
  fun a0 a1 a2 => G1 364 2 5 6 lt56 lt69 a0 a1 a2

theorem c206 : E m 3 4 5 → ¬ W m 364 3 5 → False :=
  fun a0 a1 => G1 364 3 4 5 lt45 lt59 a0 (f15 h) a1

theorem c207 : E m 0 4 5 → ¬ W m 272 1 5 → False :=
  fun a0 a1 => G3 272 0 4 5 lt45 lt59 a0 a1 rfl

theorem c208 : E m 0 4 6 → W m 272 1 4 → False :=
  fun a0 a1 => G1 272 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c209 : E m 0 4 7 → W m 272 1 4 → False :=
  fun a0 a1 => G1 272 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c210 : ¬ W m 272 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b18 (t := 0) (drops (r := 272) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c211 : W m 272 1 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b19 (t := 0) (rises (r := 272) (i := 5) (b := 4) (by decide) (by decide) bitZero a0) a1

theorem c212 : E m 1 4 5 → ¬ W m 272 2 5 → W m 272 1 4 → False :=
  fun a0 a1 a2 => G3 272 1 4 5 lt45 lt59 a0 a1 a2

theorem c213 : E m 1 4 5 → ¬ W m 272 2 5 → W m 272 1 5 → False :=
  fun a0 a1 a2 => G4 272 1 4 5 lt45 lt59 a0 a1 a2

theorem c214 : E m 1 4 5 → W m 272 2 5 → ¬ W m 272 1 4 → ¬ W m 272 1 5 → False :=
  fun a0 a1 a2 a3 => G5 272 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c215 : E m 1 4 6 → ¬ W m 272 2 6 → W m 272 1 4 → False :=
  fun a0 a1 a2 => G3 272 1 4 6 lt46 lt69 a0 a1 a2

theorem c216 : W m 272 1 4 → ¬ W m 272 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b18 (t := 1) (drops (r := 272) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c217 : W m 272 1 5 → ¬ W m 272 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → False :=
  fun a0 a1 a2 a3 => b1 (t := 1) (drops (r := 272) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c218 : E m 2 4 5 → ¬ W m 272 3 5 → W m 272 2 4 → False :=
  fun a0 a1 a2 => G3 272 2 4 5 lt45 lt59 a0 a1 a2

theorem c219 : E m 2 4 5 → ¬ W m 272 3 5 → W m 272 2 5 → False :=
  fun a0 a1 a2 => G4 272 2 4 5 lt45 lt59 a0 a1 a2

theorem c220 : E m 2 4 6 → ¬ W m 272 3 6 → W m 272 2 4 → False :=
  fun a0 a1 a2 => G3 272 2 4 6 lt46 lt69 a0 a1 a2

theorem c221 : E m 2 5 6 → ¬ W m 272 3 6 → W m 272 2 5 → False :=
  fun a0 a1 a2 => G3 272 2 5 6 lt56 lt69 a0 a1 a2

theorem c222 : W m 272 2 5 → ¬ W m 272 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → False :=
  fun a0 a1 a2 a3 => b1 (t := 2) (drops (r := 272) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c223 : W m 272 2 6 → ¬ W m 272 3 6 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 => b2 (t := 2) (drops (r := 272) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c224 : E m 3 5 6 → W m 272 3 5 → False :=
  fun a0 a1 => G3 272 3 5 6 lt56 lt69 a0 (f16 h) a1

theorem c225 : E m 3 5 6 → W m 272 3 6 → False :=
  fun a0 a1 => G4 272 3 5 6 lt56 lt69 a0 (f16 h) a1

theorem c226 : W m 272 3 6 → ¬ E m 3 6 7 → False :=
  fun a0 a1 => b2 (t := 3) (drops (r := 272) (i := 6) (b := 7) (by decide) (by decide) a0 (f16 h)) a1

theorem c227 : E m 0 4 5 → ¬ W m 336 1 5 → False :=
  fun a0 a1 => G3 336 0 4 5 lt45 lt59 a0 a1 rfl

theorem c228 : E m 0 4 6 → ¬ W m 336 1 4 → False :=
  fun a0 a1 => G2 336 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c229 : ¬ W m 336 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b18 (t := 0) (drops (r := 336) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c230 : ¬ W m 336 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b2 (t := 0) (drops (r := 336) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c231 : E m 1 4 5 → ¬ W m 336 2 5 → W m 336 1 4 → False :=
  fun a0 a1 a2 => G3 336 1 4 5 lt45 lt59 a0 a1 a2

theorem c232 : E m 1 4 6 → ¬ W m 336 2 4 → W m 336 1 4 → W m 336 1 6 → False :=
  fun a0 a1 a2 a3 => G2 336 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c233 : E m 1 4 6 → ¬ W m 336 2 6 → W m 336 1 4 → False :=
  fun a0 a1 a2 => G3 336 1 4 6 lt46 lt69 a0 a1 a2

theorem c234 : E m 1 5 6 → ¬ W m 336 2 5 → W m 336 1 5 → W m 336 1 6 → False :=
  fun a0 a1 a2 a3 => G2 336 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c235 : W m 336 1 4 → ¬ W m 336 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b18 (t := 1) (drops (r := 336) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c236 : W m 336 1 6 → ¬ W m 336 2 6 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 => b2 (t := 1) (drops (r := 336) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c237 : E m 2 4 6 → ¬ W m 336 3 4 → W m 336 2 4 → W m 336 2 6 → False :=
  fun a0 a1 a2 a3 => G2 336 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c238 : E m 2 5 6 → ¬ W m 336 3 5 → W m 336 2 5 → W m 336 2 6 → False :=
  fun a0 a1 a2 a3 => G2 336 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c239 : W m 336 2 4 → ¬ W m 336 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b18 (t := 2) (drops (r := 336) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c240 : W m 336 2 5 → ¬ W m 336 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → False :=
  fun a0 a1 a2 a3 => b1 (t := 2) (drops (r := 336) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c241 : E m 3 4 5 → W m 336 3 4 → False :=
  fun a0 a1 => G3 336 3 4 5 lt45 lt59 a0 (f17 h) a1

theorem c242 : E m 3 4 5 → W m 336 3 5 → False :=
  fun a0 a1 => G4 336 3 4 5 lt45 lt59 a0 (f17 h) a1

theorem c243 : W m 336 3 5 → ¬ E m 3 5 6 → ¬ E m 3 5 7 → False :=
  fun a0 a1 a2 => b1 (t := 3) (drops (r := 336) (i := 5) (b := 7) (by decide) (by decide) a0 (f17 h)) a1 a2

theorem c244 : W m 490 1 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b9 (t := 0) (rises (r := 490) (i := 2) (b := 1) (by decide) (by decide) bitZero a0) a1

theorem c245 : W m 490 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b7 (t := 0) (rises (r := 490) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c246 : E m 1 2 4 → W m 490 2 2 → ¬ W m 490 1 4 → False :=
  fun a0 a1 a2 => G1 490 1 2 4 lt24 lt49 a0 a1 a2

theorem c247 : E m 1 2 4 → W m 490 2 4 → ¬ W m 490 1 2 → ¬ W m 490 1 4 → False :=
  fun a0 a1 a2 a3 => G5 490 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c248 : E m 2 2 4 → W m 490 3 4 → ¬ W m 490 2 2 → ¬ W m 490 2 4 → False :=
  fun a0 a1 a2 a3 => G5 490 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c249 : ¬ W m 490 2 4 → W m 490 3 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b7 (t := 2) (rises (r := 490) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c250 : E m 3 3 4 → ¬ W m 490 3 4 → False :=
  fun a0 a1 => G1 490 3 3 4 lt34 lt49 a0 (f18 h) a1

theorem c251 : E m 0 4 5 → ¬ W m 16 1 5 → False :=
  fun a0 a1 => G3 16 0 4 5 lt45 lt59 a0 a1 rfl

theorem c252 : ¬ W m 16 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → ¬ E m 0 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 0) (drops (r := 16) (i := 4) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c253 : E m 1 4 5 → ¬ W m 16 2 5 → W m 16 1 4 → False :=
  fun a0 a1 a2 => G3 16 1 4 5 lt45 lt59 a0 a1 a2

theorem c254 : E m 1 4 5 → ¬ W m 16 2 5 → W m 16 1 5 → False :=
  fun a0 a1 a2 => G4 16 1 4 5 lt45 lt59 a0 a1 a2

theorem c255 : E m 1 4 6 → ¬ W m 16 2 6 → W m 16 1 4 → False :=
  fun a0 a1 a2 => G3 16 1 4 6 lt46 lt69 a0 a1 a2

theorem c256 : W m 16 1 4 → ¬ W m 16 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b4 (t := 1) (drops (r := 16) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c257 : W m 16 1 5 → ¬ W m 16 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → ¬ E m 1 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b20 (t := 1) (drops (r := 16) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c258 : E m 2 4 6 → ¬ W m 16 3 6 → W m 16 2 4 → False :=
  fun a0 a1 a2 => G3 16 2 4 6 lt46 lt69 a0 a1 a2

theorem c259 : E m 2 5 6 → ¬ W m 16 3 6 → W m 16 2 5 → False :=
  fun a0 a1 a2 => G3 16 2 5 6 lt56 lt69 a0 a1 a2

theorem c260 : E m 2 5 6 → ¬ W m 16 3 6 → W m 16 2 6 → False :=
  fun a0 a1 a2 => G4 16 2 5 6 lt56 lt69 a0 a1 a2

theorem c261 : E m 3 6 7 → W m 16 3 6 → False :=
  fun a0 a1 => G3 16 3 6 7 lt67 lt79 a0 (f19 h) a1

theorem c262 : E m 0 3 5 → ¬ W m 120 1 5 → False :=
  fun a0 a1 => G3 120 0 3 5 lt35 lt59 a0 a1 rfl

theorem c263 : E m 0 4 5 → ¬ W m 120 1 4 → False :=
  fun a0 a1 => G2 120 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c264 : E m 0 4 5 → ¬ W m 120 1 5 → False :=
  fun a0 a1 => G3 120 0 4 5 lt45 lt59 a0 a1 rfl

theorem c265 : ¬ W m 120 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → ¬ E m 0 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 0) (drops (r := 120) (i := 4) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c266 : E m 1 4 5 → ¬ W m 120 2 4 → W m 120 1 4 → W m 120 1 5 → False :=
  fun a0 a1 a2 a3 => G2 120 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c267 : E m 1 4 5 → ¬ W m 120 2 5 → W m 120 1 5 → False :=
  fun a0 a1 a2 => G4 120 1 4 5 lt45 lt59 a0 a1 a2

theorem c268 : W m 120 1 4 → ¬ W m 120 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b4 (t := 1) (drops (r := 120) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c269 : E m 2 3 4 → ¬ W m 120 3 4 → W m 120 2 4 → False :=
  fun a0 a1 a2 => G4 120 2 3 4 lt34 lt49 a0 a1 a2

theorem c270 : E m 2 5 7 → ¬ W m 120 3 7 → W m 120 2 5 → False :=
  fun a0 a1 a2 => G3 120 2 5 7 lt57 lt79 a0 a1 a2

theorem c271 : W m 120 2 4 → ¬ W m 120 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → ¬ E m 2 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b4 (t := 2) (drops (r := 120) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c272 : E m 3 3 4 → W m 120 3 4 → False :=
  fun a0 a1 => G4 120 3 3 4 lt34 lt49 a0 (f20 h) a1

theorem c273 : E m 3 4 7 → W m 120 3 4 → W m 120 3 7 → False :=
  fun a0 a1 a2 => G2 120 3 4 7 lt47 lt79 a0 (f20 h) a1 a2

theorem c274 : E m 0 3 5 → W m 467 1 5 → False :=
  fun a0 a1 => G5 467 0 3 5 lt35 lt59 a0 a1 bitZero bitZero

theorem c275 : E m 1 4 5 → W m 467 2 4 → ¬ W m 467 1 5 → False :=
  fun a0 a1 a2 => G1 467 1 4 5 lt45 lt59 a0 a1 a2

theorem c276 : ¬ W m 467 2 4 → W m 467 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b15 (t := 2) (rises (r := 467) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c277 : E m 3 3 4 → ¬ W m 467 3 4 → False :=
  fun a0 a1 => G1 467 3 3 4 lt34 lt49 a0 (f21 h) a1

theorem c278 : W m 491 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b15 (t := 0) (rises (r := 491) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c279 : ¬ W m 491 1 4 → W m 491 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b15 (t := 1) (rises (r := 491) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c280 : E m 2 3 4 → W m 491 3 3 → ¬ W m 491 2 4 → False :=
  fun a0 a1 a2 => G1 491 2 3 4 lt34 lt49 a0 a1 a2

theorem c281 : E m 3 2 3 → ¬ W m 491 3 3 → False :=
  fun a0 a1 => G1 491 3 2 3 lt23 lt39 a0 (f22 h) a1

theorem c282 : E m 0 1 2 → ¬ W m 450 1 2 → False :=
  fun a0 a1 => G3 450 0 1 2 lt12 lt29 a0 a1 rfl

theorem c283 : E m 0 2 3 → W m 450 1 3 → False :=
  fun a0 a1 => G5 450 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c284 : E m 0 2 5 → W m 450 1 5 → False :=
  fun a0 a1 => G5 450 0 2 5 lt25 lt59 a0 a1 bitZero bitZero

theorem c285 : E m 0 3 4 → W m 450 1 4 → False :=
  fun a0 a1 => G5 450 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c286 : E m 0 4 5 → W m 450 1 4 → False :=
  fun a0 a1 => G0 450 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c287 : E m 0 4 5 → W m 450 1 5 → False :=
  fun a0 a1 => G5 450 0 4 5 lt45 lt59 a0 a1 bitZero bitZero

theorem c288 : ¬ W m 450 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 5 → False :=
  fun a0 a1 a2 a3 a4 => b21 (t := 0) (drops (r := 450) (i := 1) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c289 : W m 450 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b8 (t := 0) (rises (r := 450) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c290 : W m 450 1 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b22 (t := 0) (rises (r := 450) (i := 5) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c291 : E m 1 1 4 → ¬ W m 450 2 4 → W m 450 1 1 → False :=
  fun a0 a1 a2 => G3 450 1 1 4 lt14 lt49 a0 a1 a2

theorem c292 : E m 1 2 4 → ¬ W m 450 2 4 → W m 450 1 2 → False :=
  fun a0 a1 a2 => G3 450 1 2 4 lt24 lt49 a0 a1 a2

theorem c293 : E m 1 3 4 → W m 450 2 4 → ¬ W m 450 1 3 → ¬ W m 450 1 4 → False :=
  fun a0 a1 a2 a3 => G5 450 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c294 : E m 1 3 5 → W m 450 2 5 → ¬ W m 450 1 3 → ¬ W m 450 1 5 → False :=
  fun a0 a1 a2 a3 => G5 450 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c295 : E m 1 4 5 → W m 450 2 5 → ¬ W m 450 1 4 → ¬ W m 450 1 5 → False :=
  fun a0 a1 a2 a3 => G5 450 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c296 : ¬ W m 450 1 5 → W m 450 2 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b22 (t := 1) (rises (r := 450) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c297 : E m 2 4 5 → W m 450 3 5 → ¬ W m 450 2 4 → ¬ W m 450 2 5 → False :=
  fun a0 a1 a2 a3 => G5 450 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c298 : W m 450 2 4 → ¬ W m 450 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b14 (t := 2) (drops (r := 450) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c299 : ¬ W m 450 2 5 → W m 450 3 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b22 (t := 2) (rises (r := 450) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c300 : W m 450 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b14 (t := 3) (drops (r := 450) (i := 4) (b := 5) (by decide) (by decide) a0 (f23 h)) a1

theorem c301 : ¬ W m 450 3 5 → ¬ E m 3 1 5 → ¬ E m 3 2 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b22 (t := 3) (rises (r := 450) (i := 5) (b := 1) (by decide) (by decide) a0 (f24 h)) a1 a2 a3 a4

theorem c302 : E m 0 4 5 → W m 474 1 4 → False :=
  fun a0 a1 => G1 474 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c303 : W m 474 1 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b9 (t := 0) (rises (r := 474) (i := 2) (b := 1) (by decide) (by decide) bitZero a0) a1

theorem c304 : E m 1 2 4 → W m 474 2 4 → ¬ W m 474 1 2 → ¬ W m 474 1 4 → False :=
  fun a0 a1 a2 a3 => G5 474 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c305 : ¬ W m 474 2 4 → W m 474 3 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b7 (t := 2) (rises (r := 474) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c306 : E m 3 3 4 → ¬ W m 474 3 4 → False :=
  fun a0 a1 => G1 474 3 3 4 lt34 lt49 a0 (f25 h) a1

theorem c307 : E m 0 3 5 → ¬ W m 344 1 5 → False :=
  fun a0 a1 => G3 344 0 3 5 lt35 lt59 a0 a1 rfl

theorem c308 : ¬ W m 344 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b18 (t := 0) (drops (r := 344) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c309 : E m 1 4 5 → ¬ W m 344 2 4 → W m 344 1 4 → W m 344 1 5 → False :=
  fun a0 a1 a2 a3 => G2 344 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c310 : W m 344 2 4 → ¬ W m 344 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b18 (t := 2) (drops (r := 344) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c311 : E m 3 3 4 → W m 344 3 4 → False :=
  fun a0 a1 => G4 344 3 3 4 lt34 lt49 a0 (f26 h) a1

theorem c312 : W m 344 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → ¬ E m 3 4 7 → False :=
  fun a0 a1 a2 a3 => b18 (t := 3) (drops (r := 344) (i := 4) (b := 7) (by decide) (by decide) a0 (f26 h)) a1 a2 a3

theorem c313 : E m 0 3 5 → ¬ W m 376 1 3 → False :=
  fun a0 a1 => G2 376 0 3 5 lt35 lt59 a0 a1 rfl rfl

theorem c314 : E m 0 4 5 → ¬ W m 376 1 4 → False :=
  fun a0 a1 => G2 376 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c315 : E m 0 4 5 → ¬ W m 376 1 5 → False :=
  fun a0 a1 => G3 376 0 4 5 lt45 lt59 a0 a1 rfl

theorem c316 : E m 0 4 6 → ¬ W m 376 1 4 → False :=
  fun a0 a1 => G2 376 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c317 : E m 0 4 7 → W m 376 1 4 → False :=
  fun a0 a1 => G1 376 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c318 : E m 0 6 7 → W m 376 1 6 → False :=
  fun a0 a1 => G1 376 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c319 : ¬ W m 376 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → ¬ E m 0 3 7 → False :=
  fun a0 a1 a2 a3 a4 => b23 (t := 0) (drops (r := 376) (i := 3) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c320 : E m 1 3 4 → ¬ W m 376 2 3 → W m 376 1 3 → W m 376 1 4 → False :=
  fun a0 a1 a2 a3 => G2 376 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c321 : E m 1 3 5 → ¬ W m 376 2 3 → W m 376 1 3 → W m 376 1 5 → False :=
  fun a0 a1 a2 a3 => G2 376 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c322 : E m 1 4 6 → W m 376 2 4 → ¬ W m 376 1 6 → False :=
  fun a0 a1 a2 => G1 376 1 4 6 lt46 lt69 a0 a1 a2

theorem c323 : E m 1 5 6 → W m 376 2 5 → ¬ W m 376 1 6 → False :=
  fun a0 a1 a2 => G1 376 1 5 6 lt56 lt69 a0 a1 a2

theorem c324 : W m 376 1 4 → ¬ W m 376 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b18 (t := 1) (drops (r := 376) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c325 : ¬ W m 376 1 4 → W m 376 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b12 (t := 1) (rises (r := 376) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c326 : E m 2 3 4 → ¬ W m 376 3 3 → W m 376 2 3 → W m 376 2 4 → False :=
  fun a0 a1 a2 a3 => G2 376 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c327 : W m 376 2 3 → ¬ W m 376 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b23 (t := 2) (drops (r := 376) (i := 3) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c328 : ¬ W m 376 2 4 → W m 376 3 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b12 (t := 2) (rises (r := 376) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c329 : ¬ W m 376 2 5 → W m 376 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b11 (t := 2) (rises (r := 376) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c330 : E m 3 4 5 → ¬ W m 376 3 4 → False :=
  fun a0 a1 => G0 376 3 4 5 lt45 lt59 a0 (f27 h) a1

theorem c331 : E m 3 4 5 → ¬ W m 376 3 5 → False :=
  fun a0 a1 => G1 376 3 4 5 lt45 lt59 a0 (f27 h) a1

theorem c332 : W m 376 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → ¬ E m 3 3 6 → ¬ E m 3 3 7 → False :=
  fun a0 a1 a2 a3 a4 => b23 (t := 3) (drops (r := 376) (i := 3) (b := 7) (by decide) (by decide) a0 (f28 h)) a1 a2 a3 a4

theorem c333 : E m 0 1 2 → ¬ W m 498 1 2 → False :=
  fun a0 a1 => G3 498 0 1 2 lt12 lt29 a0 a1 rfl

theorem c334 : W m 498 1 2 → ¬ W m 498 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b24 (t := 1) (drops (r := 498) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c335 : W m 498 2 2 → ¬ W m 498 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b24 (t := 2) (drops (r := 498) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c336 : W m 498 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b24 (t := 3) (drops (r := 498) (i := 2) (b := 3) (by decide) (by decide) a0 (f29 h)) a1

theorem c337 : E m 0 1 3 → ¬ W m 402 1 3 → False :=
  fun a0 a1 => G3 402 0 1 3 lt13 lt39 a0 a1 rfl

theorem c338 : E m 0 1 5 → ¬ W m 402 1 5 → False :=
  fun a0 a1 => G3 402 0 1 5 lt15 lt59 a0 a1 rfl

theorem c339 : E m 0 4 5 → ¬ W m 402 1 5 → False :=
  fun a0 a1 => G3 402 0 4 5 lt45 lt59 a0 a1 rfl

theorem c340 : ¬ W m 402 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b5 (t := 0) (drops (r := 402) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c341 : E m 1 3 4 → ¬ W m 402 2 4 → W m 402 1 3 → False :=
  fun a0 a1 a2 => G3 402 1 3 4 lt34 lt49 a0 a1 a2

theorem c342 : E m 1 3 5 → ¬ W m 402 2 3 → W m 402 1 3 → W m 402 1 5 → False :=
  fun a0 a1 a2 a3 => G2 402 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c343 : E m 1 4 5 → ¬ W m 402 2 4 → W m 402 1 4 → W m 402 1 5 → False :=
  fun a0 a1 a2 a3 => G2 402 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c344 : W m 402 1 5 → ¬ W m 402 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b6 (t := 1) (drops (r := 402) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c345 : E m 2 1 3 → ¬ W m 402 3 3 → W m 402 2 3 → False :=
  fun a0 a1 a2 => G4 402 2 1 3 lt13 lt39 a0 a1 a2

theorem c346 : E m 2 1 4 → ¬ W m 402 3 4 → W m 402 2 4 → False :=
  fun a0 a1 a2 => G4 402 2 1 4 lt14 lt49 a0 a1 a2

theorem c347 : E m 2 2 4 → ¬ W m 402 3 4 → W m 402 2 4 → False :=
  fun a0 a1 a2 => G4 402 2 2 4 lt24 lt49 a0 a1 a2

theorem c348 : E m 2 3 4 → ¬ W m 402 3 4 → W m 402 2 3 → False :=
  fun a0 a1 a2 => G3 402 2 3 4 lt34 lt49 a0 a1 a2

theorem c349 : E m 2 3 4 → ¬ W m 402 3 4 → W m 402 2 4 → False :=
  fun a0 a1 a2 => G4 402 2 3 4 lt34 lt49 a0 a1 a2

theorem c350 : E m 2 4 5 → ¬ W m 402 3 4 → W m 402 2 4 → W m 402 2 5 → False :=
  fun a0 a1 a2 a3 => G2 402 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c351 : W m 402 2 4 → ¬ W m 402 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b5 (t := 2) (drops (r := 402) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c352 : E m 3 3 4 → W m 402 3 3 → False :=
  fun a0 a1 => G3 402 3 3 4 lt34 lt49 a0 (f30 h) a1

theorem c353 : W m 402 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b5 (t := 3) (drops (r := 402) (i := 4) (b := 6) (by decide) (by decide) a0 (f30 h)) a1 a2

theorem c354 : E m 0 3 4 → W m 492 1 3 → False :=
  fun a0 a1 => G1 492 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c355 : ¬ W m 492 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b0 (t := 0) (drops (r := 492) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c356 : W m 492 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b17 (t := 0) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c357 : E m 1 3 4 → W m 492 2 3 → ¬ W m 492 1 4 → False :=
  fun a0 a1 a2 => G1 492 1 3 4 lt34 lt49 a0 a1 a2

theorem c358 : W m 492 1 3 → ¬ W m 492 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b0 (t := 1) (drops (r := 492) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c359 : ¬ W m 492 1 3 → W m 492 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b25 (t := 1) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c360 : ¬ W m 492 1 4 → W m 492 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b17 (t := 1) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c361 : E m 2 3 4 → W m 492 3 3 → ¬ W m 492 2 4 → False :=
  fun a0 a1 a2 => G1 492 2 3 4 lt34 lt49 a0 a1 a2

theorem c362 : W m 492 2 3 → ¬ W m 492 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b0 (t := 2) (drops (r := 492) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c363 : ¬ W m 492 2 3 → W m 492 3 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b25 (t := 2) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c364 : ¬ W m 492 2 4 → W m 492 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b17 (t := 2) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c365 : E m 3 3 4 → ¬ W m 492 3 3 → False :=
  fun a0 a1 => G0 492 3 3 4 lt34 lt49 a0 (f31 h) a1

theorem c366 : E m 3 3 4 → ¬ W m 492 3 4 → False :=
  fun a0 a1 => G1 492 3 3 4 lt34 lt49 a0 (f31 h) a1

theorem c367 : ¬ W m 492 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b25 (t := 3) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 (f31 h)) a1

theorem c368 : E m 0 4 5 → W m 456 1 4 → False :=
  fun a0 a1 => G0 456 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c369 : E m 0 4 5 → W m 456 1 5 → False :=
  fun a0 a1 => G5 456 0 4 5 lt45 lt59 a0 a1 bitZero bitZero

theorem c370 : ¬ W m 456 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → False :=
  fun a0 a1 a2 => b10 (t := 0) (drops (r := 456) (i := 3) (b := 5) (by decide) (by decide) rfl a0) a1 a2

theorem c371 : E m 1 3 4 → ¬ W m 456 2 4 → W m 456 1 3 → False :=
  fun a0 a1 a2 => G3 456 1 3 4 lt34 lt49 a0 a1 a2

theorem c372 : E m 1 3 5 → ¬ W m 456 2 5 → W m 456 1 3 → False :=
  fun a0 a1 a2 => G3 456 1 3 5 lt35 lt59 a0 a1 a2

theorem c373 : E m 1 4 5 → W m 456 2 5 → ¬ W m 456 1 4 → ¬ W m 456 1 5 → False :=
  fun a0 a1 a2 a3 => G5 456 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c374 : W m 456 1 3 → ¬ W m 456 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b10 (t := 1) (drops (r := 456) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c375 : E m 2 3 4 → ¬ W m 456 3 4 → W m 456 2 3 → False :=
  fun a0 a1 a2 => G3 456 2 3 4 lt34 lt49 a0 a1 a2

theorem c376 : W m 456 2 3 → ¬ W m 456 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b10 (t := 2) (drops (r := 456) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c377 : W m 456 2 4 → ¬ W m 456 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b14 (t := 2) (drops (r := 456) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c378 : W m 456 2 5 → ¬ W m 456 3 5 → False :=
  fun a0 a1 => b13 (t := 2) (drops (r := 456) (i := 5) (b := 5) (by decide) (by decide) a0 a1)

theorem c379 : ¬ W m 456 2 5 → W m 456 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b11 (t := 2) (rises (r := 456) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c380 : E m 3 3 4 → W m 456 3 3 → False :=
  fun a0 a1 => G3 456 3 3 4 lt34 lt49 a0 (f32 h) a1

theorem c381 : W m 456 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b10 (t := 3) (drops (r := 456) (i := 3) (b := 5) (by decide) (by decide) a0 (f33 h)) a1 a2

theorem c382 : W m 456 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b14 (t := 3) (drops (r := 456) (i := 4) (b := 5) (by decide) (by decide) a0 (f32 h)) a1

theorem c383 : E m 0 1 4 → ¬ W m 495 1 4 → False :=
  fun a0 a1 => G3 495 0 1 4 lt14 lt49 a0 a1 rfl

theorem c384 : E m 0 2 4 → ¬ W m 495 1 4 → False :=
  fun a0 a1 => G3 495 0 2 4 lt24 lt49 a0 a1 rfl

theorem c385 : E m 0 3 4 → W m 495 1 3 → False :=
  fun a0 a1 => G1 495 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c386 : E m 0 3 4 → ¬ W m 495 1 4 → False :=
  fun a0 a1 => G3 495 0 3 4 lt34 lt49 a0 a1 rfl

theorem c387 : W m 495 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b15 (t := 0) (rises (r := 495) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c388 : E m 1 2 4 → W m 495 2 2 → ¬ W m 495 1 4 → False :=
  fun a0 a1 a2 => G1 495 1 2 4 lt24 lt49 a0 a1 a2

theorem c389 : E m 1 3 4 → W m 495 2 3 → ¬ W m 495 1 4 → False :=
  fun a0 a1 a2 => G1 495 1 3 4 lt34 lt49 a0 a1 a2

theorem c390 : ¬ W m 495 1 3 → W m 495 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b26 (t := 1) (rises (r := 495) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c391 : ¬ W m 495 1 4 → W m 495 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b15 (t := 1) (rises (r := 495) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c392 : E m 2 1 3 → W m 495 3 1 → ¬ W m 495 2 3 → False :=
  fun a0 a1 a2 => G1 495 2 1 3 lt13 lt39 a0 a1 a2

theorem c393 : E m 2 2 3 → W m 495 3 2 → ¬ W m 495 2 2 → False :=
  fun a0 a1 a2 => G0 495 2 2 3 lt23 lt39 a0 a1 a2

theorem c394 : E m 2 2 3 → W m 495 3 2 → ¬ W m 495 2 3 → False :=
  fun a0 a1 a2 => G1 495 2 2 3 lt23 lt39 a0 a1 a2

theorem c395 : E m 2 2 4 → W m 495 3 2 → ¬ W m 495 2 4 → False :=
  fun a0 a1 a2 => G1 495 2 2 4 lt24 lt49 a0 a1 a2

theorem c396 : E m 2 3 4 → W m 495 3 3 → ¬ W m 495 2 4 → False :=
  fun a0 a1 a2 => G1 495 2 3 4 lt34 lt49 a0 a1 a2

theorem c397 : E m 3 1 2 → ¬ W m 495 3 2 → False :=
  fun a0 a1 => G1 495 3 1 2 lt12 lt29 a0 (f34 h) a1

theorem c398 : E m 3 1 3 → ¬ W m 495 3 3 → False :=
  fun a0 a1 => G1 495 3 1 3 lt13 lt39 a0 (f34 h) a1

theorem c399 : E m 3 1 4 → ¬ W m 495 3 1 → False :=
  fun a0 a1 => G0 495 3 1 4 lt14 lt49 a0 (f34 h) a1

theorem c400 : E m 3 2 3 → ¬ W m 495 3 3 → False :=
  fun a0 a1 => G1 495 3 2 3 lt23 lt39 a0 (f35 h) a1

theorem c401 : ¬ W m 495 3 1 → ¬ E m 3 0 1 → False :=
  fun a0 a1 => b27 (t := 3) (rises (r := 495) (i := 1) (b := 0) (by decide) (by decide) a0 (f34 h)) a1

theorem c402 : E m 0 4 5 → ¬ W m 368 1 4 → False :=
  fun a0 a1 => G2 368 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c403 : E m 0 6 7 → W m 368 1 6 → False :=
  fun a0 a1 => G1 368 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c404 : W m 368 1 7 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 a3 => b28 (t := 0) (rises (r := 368) (i := 7) (b := 4) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c405 : E m 1 6 7 → W m 368 2 6 → ¬ W m 368 1 7 → False :=
  fun a0 a1 a2 => G1 368 1 6 7 lt67 lt79 a0 a1 a2

theorem c406 : W m 368 1 4 → ¬ W m 368 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b18 (t := 1) (drops (r := 368) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c407 : ¬ W m 368 1 6 → W m 368 2 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 => b29 (t := 1) (rises (r := 368) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c408 : E m 2 5 6 → W m 368 3 5 → ¬ W m 368 2 6 → False :=
  fun a0 a1 a2 => G1 368 2 5 6 lt56 lt69 a0 a1 a2

theorem c409 : W m 368 2 4 → ¬ W m 368 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b18 (t := 2) (drops (r := 368) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c410 : W m 368 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → ¬ E m 3 4 7 → False :=
  fun a0 a1 a2 a3 => b18 (t := 3) (drops (r := 368) (i := 4) (b := 7) (by decide) (by decide) a0 (f36 h)) a1 a2 a3

theorem c411 : ¬ W m 368 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b19 (t := 3) (rises (r := 368) (i := 5) (b := 4) (by decide) (by decide) a0 (f37 h)) a1

theorem c412 : E m 0 4 5 → ¬ W m 400 1 5 → False :=
  fun a0 a1 => G3 400 0 4 5 lt45 lt59 a0 a1 rfl

theorem c413 : E m 0 4 6 → W m 400 1 4 → False :=
  fun a0 a1 => G1 400 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c414 : ¬ W m 400 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b5 (t := 0) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c415 : W m 400 1 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b19 (t := 0) (rises (r := 400) (i := 5) (b := 4) (by decide) (by decide) bitZero a0) a1

theorem c416 : W m 400 1 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 => b29 (t := 0) (rises (r := 400) (i := 6) (b := 4) (by decide) (by decide) bitZero a0) a1 a2

theorem c417 : E m 1 4 5 → W m 400 2 4 → ¬ W m 400 1 5 → False :=
  fun a0 a1 a2 => G1 400 1 4 5 lt45 lt59 a0 a1 a2

theorem c418 : E m 1 4 5 → ¬ W m 400 2 5 → W m 400 1 4 → False :=
  fun a0 a1 a2 => G3 400 1 4 5 lt45 lt59 a0 a1 a2

theorem c419 : E m 1 4 5 → ¬ W m 400 2 5 → W m 400 1 5 → False :=
  fun a0 a1 a2 => G4 400 1 4 5 lt45 lt59 a0 a1 a2

theorem c420 : E m 1 5 6 → W m 400 2 5 → ¬ W m 400 1 6 → False :=
  fun a0 a1 a2 => G1 400 1 5 6 lt56 lt69 a0 a1 a2

theorem c421 : W m 400 1 4 → ¬ W m 400 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b5 (t := 1) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c422 : W m 400 1 5 → ¬ W m 400 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b6 (t := 1) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c423 : ¬ W m 400 1 6 → W m 400 2 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 => b29 (t := 1) (rises (r := 400) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c424 : E m 2 4 5 → ¬ W m 400 3 5 → W m 400 2 4 → False :=
  fun a0 a1 a2 => G3 400 2 4 5 lt45 lt59 a0 a1 a2

theorem c425 : E m 2 4 5 → ¬ W m 400 3 5 → W m 400 2 5 → False :=
  fun a0 a1 a2 => G4 400 2 4 5 lt45 lt59 a0 a1 a2

theorem c426 : E m 2 5 6 → ¬ W m 400 3 6 → W m 400 2 5 → False :=
  fun a0 a1 a2 => G3 400 2 5 6 lt56 lt69 a0 a1 a2

theorem c427 : W m 400 2 4 → ¬ W m 400 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b5 (t := 2) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c428 : ¬ W m 400 2 4 → W m 400 3 4 → False :=
  fun a0 a1 => b30 (t := 2) (rises (r := 400) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c429 : W m 400 2 5 → ¬ W m 400 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b6 (t := 2) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c430 : ¬ W m 400 2 5 → W m 400 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b19 (t := 2) (rises (r := 400) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c431 : ¬ W m 400 2 6 → W m 400 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 => b29 (t := 2) (rises (r := 400) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c432 : E m 3 4 5 → W m 400 3 4 → False :=
  fun a0 a1 => G3 400 3 4 5 lt45 lt59 a0 (f38 h) a1

theorem c433 : E m 3 4 5 → W m 400 3 5 → False :=
  fun a0 a1 => G4 400 3 4 5 lt45 lt59 a0 (f38 h) a1

theorem c434 : E m 3 4 6 → ¬ W m 400 3 4 → ¬ W m 400 3 6 → False :=
  fun a0 a1 a2 => G5 400 3 4 6 lt46 lt69 a0 (f39 h) a1 a2

theorem c435 : E m 3 5 6 → W m 400 3 5 → W m 400 3 6 → False :=
  fun a0 a1 a2 => G2 400 3 5 6 lt56 lt69 a0 (f38 h) a1 a2

theorem c436 : W m 400 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b6 (t := 3) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 (f38 h)) a1

theorem c437 : E m 0 1 2 → ¬ W m 458 1 2 → False :=
  fun a0 a1 => G3 458 0 1 2 lt12 lt29 a0 a1 rfl

theorem c438 : E m 0 3 5 → W m 458 1 3 → False :=
  fun a0 a1 => G1 458 0 3 5 lt35 lt59 a0 a1 bitZero

theorem c439 : E m 0 4 5 → W m 458 1 4 → False :=
  fun a0 a1 => G0 458 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c440 : E m 0 4 5 → W m 458 1 5 → False :=
  fun a0 a1 => G5 458 0 4 5 lt45 lt59 a0 a1 bitZero bitZero

theorem c441 : W m 458 1 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b9 (t := 0) (rises (r := 458) (i := 2) (b := 1) (by decide) (by decide) bitZero a0) a1

theorem c442 : W m 458 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b7 (t := 0) (rises (r := 458) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c443 : E m 1 2 4 → W m 458 2 2 → ¬ W m 458 1 4 → False :=
  fun a0 a1 a2 => G1 458 1 2 4 lt24 lt49 a0 a1 a2

theorem c444 : E m 1 2 4 → W m 458 2 4 → ¬ W m 458 1 2 → ¬ W m 458 1 4 → False :=
  fun a0 a1 a2 a3 => G5 458 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c445 : E m 1 3 4 → W m 458 2 3 → ¬ W m 458 1 4 → False :=
  fun a0 a1 a2 => G1 458 1 3 4 lt34 lt49 a0 a1 a2

theorem c446 : E m 1 3 4 → W m 458 2 4 → ¬ W m 458 1 3 → ¬ W m 458 1 4 → False :=
  fun a0 a1 a2 a3 => G5 458 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c447 : E m 1 3 5 → W m 458 2 3 → ¬ W m 458 1 5 → False :=
  fun a0 a1 a2 => G1 458 1 3 5 lt35 lt59 a0 a1 a2

theorem c448 : ¬ W m 458 1 4 → W m 458 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b7 (t := 1) (rises (r := 458) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c449 : ¬ W m 458 1 5 → W m 458 2 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b22 (t := 1) (rises (r := 458) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c450 : E m 2 2 3 → W m 458 3 3 → ¬ W m 458 2 2 → ¬ W m 458 2 3 → False :=
  fun a0 a1 a2 a3 => G5 458 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c451 : E m 2 2 4 → W m 458 3 4 → ¬ W m 458 2 2 → ¬ W m 458 2 4 → False :=
  fun a0 a1 a2 a3 => G5 458 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c452 : E m 2 3 4 → W m 458 3 4 → ¬ W m 458 2 3 → ¬ W m 458 2 4 → False :=
  fun a0 a1 a2 a3 => G5 458 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c453 : E m 2 3 5 → W m 458 3 3 → ¬ W m 458 2 5 → False :=
  fun a0 a1 a2 => G1 458 2 3 5 lt35 lt59 a0 a1 a2

theorem c454 : E m 2 3 5 → W m 458 3 5 → ¬ W m 458 2 3 → ¬ W m 458 2 5 → False :=
  fun a0 a1 a2 a3 => G5 458 2 3 5 lt35 lt59 a0 a1 a2 a3

theorem c455 : E m 2 4 5 → W m 458 3 4 → ¬ W m 458 2 4 → False :=
  fun a0 a1 a2 => G0 458 2 4 5 lt45 lt59 a0 a1 a2

theorem c456 : E m 2 4 5 → W m 458 3 4 → ¬ W m 458 2 5 → False :=
  fun a0 a1 a2 => G1 458 2 4 5 lt45 lt59 a0 a1 a2

theorem c457 : ¬ W m 458 2 3 → W m 458 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b8 (t := 2) (rises (r := 458) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c458 : ¬ W m 458 2 5 → W m 458 3 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b22 (t := 2) (rises (r := 458) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c459 : E m 3 3 4 → ¬ W m 458 3 3 → ¬ W m 458 3 4 → False :=
  fun a0 a1 a2 => G5 458 3 3 4 lt34 lt49 a0 (f40 h) a1 a2

theorem c460 : E m 3 4 5 → ¬ W m 458 3 5 → False :=
  fun a0 a1 => G1 458 3 4 5 lt45 lt59 a0 (f40 h) a1

theorem c461 : ¬ W m 458 3 4 → ¬ E m 3 1 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 a3 => b7 (t := 3) (rises (r := 458) (i := 4) (b := 1) (by decide) (by decide) a0 (f40 h)) a1 a2 a3

theorem c462 : E m 0 4 5 → W m 464 1 4 → False :=
  fun a0 a1 => G1 464 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c463 : ¬ W m 464 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b14 (t := 0) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c464 : W m 464 1 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b19 (t := 0) (rises (r := 464) (i := 5) (b := 4) (by decide) (by decide) bitZero a0) a1

theorem c465 : E m 1 4 5 → W m 464 2 4 → ¬ W m 464 1 5 → False :=
  fun a0 a1 a2 => G1 464 1 4 5 lt45 lt59 a0 a1 a2

theorem c466 : E m 1 4 5 → ¬ W m 464 2 5 → W m 464 1 4 → False :=
  fun a0 a1 a2 => G3 464 1 4 5 lt45 lt59 a0 a1 a2

theorem c467 : W m 464 1 4 → ¬ W m 464 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b14 (t := 1) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c468 : ¬ W m 464 1 4 → W m 464 2 4 → False :=
  fun a0 a1 => b30 (t := 1) (rises (r := 464) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c469 : E m 2 4 5 → ¬ W m 464 3 4 → W m 464 2 4 → W m 464 2 5 → False :=
  fun a0 a1 a2 a3 => G2 464 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c470 : E m 2 4 5 → ¬ W m 464 3 5 → W m 464 2 4 → False :=
  fun a0 a1 a2 => G3 464 2 4 5 lt45 lt59 a0 a1 a2

theorem c471 : W m 464 2 4 → ¬ W m 464 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b14 (t := 2) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c472 : E m 3 4 5 → W m 464 3 4 → W m 464 3 5 → False :=
  fun a0 a1 a2 => G2 464 3 4 5 lt45 lt59 a0 (f41 h) a1 a2

theorem c473 : W m 464 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b14 (t := 3) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 (f41 h)) a1

theorem c474 : W m 464 3 4 → W m 464 3 5 → False :=
  by
    intro a0 a1
    have u0 := (c472 h · a0 a1)
    exact c473 h a0 u0

theorem c475 : W m 464 2 4 → W m 464 2 5 → ¬ W m 464 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c469 h · a2 a0 a1)
    exact c471 h a0 a2 u0

theorem c476 : ¬ E m 3 2 3 → W m 458 2 4 → ¬ E m 1 2 3 → E m 2 3 4 → ¬ E m 1 3 4 → ¬ W m 492 1 4 → ¬ W m 458 1 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c63 h · a3)
    have u1 := (c336 h · a0)
    have u2 := yes (c367 h · a0)
    have u3 := (c335 h · u1 u0)
    have u4 := yes (c361 h a3 u2 ·)
    have u5 := (c334 h · u3 a2)
    have u6 := yes (c360 h a5 u4 · a4)
    have u7 := (c333 h · u5)
    have u8 := yes (c444 h u6 a1 · a6)
    exact c441 h u8 u7

theorem c477 : E m 0 1 2 → ¬ W m 482 2 2 → ¬ E m 1 2 3 → ¬ W m 450 2 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c190 h a0 ·)
    have u1 := yes (c282 h a0 ·)
    have u2 := yes (c196 h u0 a1 a2 ·)
    exact c292 h u2 a3 u1

theorem c478 : ¬ E m 3 3 4 → W m 456 3 5 → ¬ E m 3 3 5 → W m 458 3 4 → E m 0 4 5 → ¬ W m 450 2 4 → ¬ E m 2 4 5 → ¬ W m 456 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c15 h · a4)
    have u1 := yes (c111 h · u0)
    have u2 := (c377 h · a7 a6)
    have u3 := (c21 h · a4)
    have u4 := yes (c370 h · u0 u3)
    have u5 := (c371 h · u2 u4)
    have u6 := yes (c112 h u1 · u5)
    have u7 := (c11 h · a4)
    have u8 := (c356 h · u7 u0)
    have u9 := (c440 h a4 ·)
    have u10 := (c439 h a4 ·)
    have u11 := (c369 h a4 ·)
    have u12 := (c368 h a4 ·)
    have u13 := yes (c315 h a4 ·)
    have u14 := yes (c314 h a4 ·)
    have u15 := (c20 h · a4)
    have u16 := (c7 h · a4)
    have u17 := (c114 h · a0)
    have u18 := yes (c113 h u6 u17 ·)
    have u19 := (c63 h · u18)
    have u20 := (c64 h u18 ·)
    have u21 := (c72 h · u18)
    have u22 := (c375 h u18 a7 ·)
    have u23 := yes (c379 h · a1 u20 a6)
    have u24 := yes (c374 h u4 u22 u5 ·)
    have u25 := (c373 h · u23 u12 u11)
    have u26 := (c29 h · u24)
    have u27 := (c447 h u24 · u9)
    have u28 := yes (c452 h u18 a3 u27 ·)
    have u29 := yes (c476 h · u28 u26 u18 u5 u8 u10)
    have u30 := (c94 h u29 ·)
    have u31 := (c95 h u29 ·)
    have u32 := (c200 h u29 ·)
    have u33 := (c332 h · a0 a2 u30 u31)
    have u34 := (c198 h · u32 u19 u21)
    have u35 := (c477 h · u34 u26 a5)
    have u36 := (c441 h · u35)
    have u37 := (c444 h · u28 u36 u10)
    have u38 := yes (c448 h u10 u28 · u37 u5)
    have u39 := (c35 h u38 ·)
    have u40 := (c36 h u38 ·)
    have u41 := (c291 h u38 a5 ·)
    have u42 := yes (c324 h u14 · u25 u39 u40)
    have u43 := yes (c288 h u41 u35 · u16 u15)
    have u44 := (c326 h u18 u33 · u42)
    have u45 := (c0 h u43 ·)
    have u46 := (c1 h u43 ·)
    have u47 := (c321 h u24 u44 · u13)
    exact c319 h u47 u0 u3 u45 u46

theorem c479 : E m 1 1 4 → ¬ W m 368 2 4 → ¬ E m 1 4 5 → W m 368 1 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c35 h a0 ·)
    have u1 := (c36 h a0 ·)
    exact c406 h a3 a1 a2 u0 u1

theorem c480 : ¬ E m 1 2 4 → ¬ E m 1 4 5 → ¬ W m 368 3 4 → W m 492 3 4 → W m 492 3 3 → ¬ E m 1 3 4 → ¬ W m 494 1 4 → ¬ W m 495 1 4 → ¬ W m 492 1 4 → W m 368 1 4 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have u0 := (c360 h a8 · a0 a5)
    have u1 := (c361 h · a4 u0)
    have u2 := yes (c364 h u0 a3 · u1)
    have u3 := (c74 h u2 ·)
    have u4 := (c75 h u2 ·)
    have u5 := (c409 h · a2 a10 u3 u4)
    have u6 := (c479 h · u5 a1 a9)
    have u7 := (c140 h a6 · u6 a0 a5)
    have u8 := (c143 h u2 · u7)
    have u9 := yes (c148 h u8 ·)
    have u10 := yes (c397 h u9 ·)
    have u11 := yes (c395 h u2 u10 ·)
    have u12 := yes (c391 h a7 u11 · u6 a0 a5)
    have u13 := (c32 h u12 ·)
    have u14 := (c33 h u12 ·)
    exact c406 h a9 u5 a1 u13 u14

theorem c481 : E m 1 3 5 → ¬ W m 458 1 2 → ¬ W m 368 3 4 → W m 492 3 4 → W m 492 3 3 → ¬ W m 120 3 4 → W m 490 3 4 → W m 458 3 4 → ¬ E m 1 3 4 → ¬ W m 490 1 4 → ¬ W m 494 1 4 → ¬ W m 495 1 4 → ¬ W m 492 1 4 → ¬ W m 458 1 5 → ¬ W m 458 1 4 → W m 368 1 4 → W m 120 1 4 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17
    have u0 := (c437 h · a1)
    have u1 := (c244 h · u0)
    have u2 := (c53 h a0 ·)
    have u3 := (c447 h a0 · a13)
    have u4 := yes (c480 h · u2 a2 a3 a4 a8 a10 a11 a12 a15 a17)
    have u5 := (c39 h u4 ·)
    have u6 := (c40 h u4 ·)
    have u7 := (c41 h u4 ·)
    have u8 := (c443 h u4 · a14)
    have u9 := (c444 h u4 · a1 a14)
    have u10 := (c247 h u4 · u1 a9)
    have u11 := yes (c268 h a16 · u2 u5 u6 u7)
    have u12 := (c452 h · a7 u3 u9)
    have u13 := (c451 h · a7 u8 u9)
    have u14 := yes (c249 h u10 a6 · u13 u12)
    have u15 := (c69 h u14 ·)
    have u16 := (c70 h u14 ·)
    have u17 := (c71 h u14 ·)
    exact c271 h u11 a5 a17 u15 u16 u17

theorem c482 : E m 1 2 4 → ¬ E m 2 3 4 → ¬ W m 458 1 2 → E m 3 3 4 → W m 458 3 4 → E m 0 4 5 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c437 h · a2)
    have u1 := (c244 h · u0)
    have u2 := (c272 h a3 ·)
    have u3 := yes (c250 h a3 ·)
    have u4 := (c11 h · a5)
    have u5 := (c7 h · a5)
    have u6 := (c15 h · a5)
    have u7 := (c245 h · u5 u4 u6)
    have u8 := (c439 h a5 ·)
    have u9 := yes (c263 h a5 ·)
    have u10 := (c38 h a0 ·)
    have u11 := (c39 h a0 ·)
    have u12 := (c40 h a0 ·)
    have u13 := (c41 h a0 ·)
    have u14 := (c443 h a0 · u8)
    have u15 := (c444 h a0 · a2 u8)
    have u16 := (c247 h a0 · u1 u7)
    have u17 := yes (c268 h u9 · u10 u11 u12 u13)
    have u18 := (c451 h · a4 u14 u15)
    have u19 := yes (c249 h u16 u3 · u18 a1)
    have u20 := (c69 h u19 ·)
    have u21 := (c70 h u19 ·)
    have u22 := (c71 h u19 ·)
    exact c271 h u17 u2 a6 u20 u21 u22

theorem c483 : ¬ W m 458 1 2 → ¬ W m 368 3 4 → E m 3 3 4 → W m 458 3 4 → E m 0 4 5 → ¬ E m 2 4 5 → ¬ W m 456 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c366 h a2 ·)
    have u1 := yes (c365 h a2 ·)
    have u2 := (c272 h a2 ·)
    have u3 := yes (c250 h a2 ·)
    have u4 := (c377 h · a6 a5)
    have u5 := (c15 h · a4)
    have u6 := (c21 h · a4)
    have u7 := yes (c370 h · u5 u6)
    have u8 := (c371 h · u4 u7)
    have u9 := (c11 h · a4)
    have u10 := (c7 h · a4)
    have u11 := (c245 h · u10 u9 u5)
    have u12 := (c136 h · u10 u9 u5)
    have u13 := (c3 h · a4)
    have u14 := (c387 h · u13 u10 u9 u5)
    have u15 := (c356 h · u9 u5)
    have u16 := (c440 h a4 ·)
    have u17 := (c439 h a4 ·)
    have u18 := yes (c402 h a4 ·)
    have u19 := yes (c264 h a4 ·)
    have u20 := yes (c263 h a4 ·)
    have u21 := (c481 h · a0 a1 u0 u1 u2 u3 a3 u8 u11 u12 u14 u15 u16 u17 u18 u20 a5)
    have u22 := yes (c374 h u7 · u8 u21)
    have u23 := (c375 h · a6 u22)
    have u24 := (c482 h · u23 a0 a2 a3 a4 a5)
    have u25 := (c360 h u15 · u24 u8)
    have u26 := yes (c480 h u24 · a1 u0 u1 u8 u12 u14 u15 u18 a5)
    have u27 := yes (c364 h u25 u0 · u23)
    have u28 := yes (c266 h u26 · u20 u19)
    have u29 := (c74 h u27 ·)
    have u30 := (c75 h u27 ·)
    have u31 := (c76 h u27 ·)
    exact c271 h u28 u2 a5 u29 u30 u31

theorem c484 : E m 3 3 4 → W m 458 3 4 → E m 0 4 5 → ¬ E m 2 4 5 → ¬ E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c382 h · a4)
    have u1 := (c377 h · u0 a3)
    have u2 := (c15 h · a2)
    have u3 := (c21 h · a2)
    have u4 := yes (c370 h · u2 u3)
    have u5 := (c371 h · u1 u4)
    have u6 := (c11 h · a2)
    have u7 := (c7 h · a2)
    have u8 := (c136 h · u7 u6 u2)
    have u9 := (c3 h · a2)
    have u10 := (c387 h · u9 u7 u6 u2)
    have u11 := (c356 h · u6 u2)
    have u12 := yes (c402 h a2 ·)
    have u13 := yes (c264 h a2 ·)
    have u14 := yes (c263 h a2 ·)
    have u15 := (c300 h · a4)
    have u16 := (c298 h · u15 a3)
    have u17 := (c101 h a0 ·)
    have u18 := (c102 h a0 ·)
    have u19 := (c272 h a0 ·)
    have u20 := yes (c365 h a0 ·)
    have u21 := yes (c366 h a0 ·)
    have u22 := (c410 h · a4 u17 u18)
    have u23 := yes (c483 h · u22 a0 a1 a2 a3 u0)
    have u24 := yes (c441 h u23 ·)
    have u25 := yes (c282 h u24 ·)
    have u26 := (c292 h · u16 u25)
    have u27 := (c360 h u11 · u26 u5)
    have u28 := yes (c480 h u26 · u22 u21 u20 u5 u8 u10 u11 u12 a3)
    have u29 := (c361 h · u20 u27)
    have u30 := yes (c364 h u27 u21 · u29)
    have u31 := yes (c266 h u28 · u14 u13)
    have u32 := (c74 h u30 ·)
    have u33 := (c75 h u30 ·)
    have u34 := (c76 h u30 ·)
    exact c271 h u31 u19 a3 u32 u33 u34

theorem c485 : W m 458 3 4 → E m 0 4 5 → ¬ E m 2 4 5 → ¬ E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c15 h · a1)
    have u1 := yes (c111 h · u0)
    have u2 := (c382 h · a3)
    have u3 := (c377 h · u2 a2)
    have u4 := (c21 h · a1)
    have u5 := yes (c370 h · u0 u4)
    have u6 := (c371 h · u3 u5)
    have u7 := yes (c112 h u1 · u6)
    have u8 := (c11 h · a1)
    have u9 := (c356 h · u8 u0)
    have u10 := (c440 h a1 ·)
    have u11 := (c439 h a1 ·)
    have u12 := (c300 h · a3)
    have u13 := (c298 h · u12 a2)
    have u14 := (c484 h · a0 a1 a2 a3)
    have u15 := (c114 h · u14)
    have u16 := yes (c113 h u7 u15 ·)
    have u17 := (c375 h u16 u2 ·)
    have u18 := yes (c374 h u5 u17 u6 ·)
    have u19 := (c29 h · u18)
    have u20 := yes (c372 h u18 · u5)
    have u21 := (c447 h u18 · u10)
    have u22 := yes (c378 h u20 ·)
    have u23 := yes (c452 h u16 a0 u21 ·)
    have u24 := yes (c478 h u14 u22 · a0 a1 u13 a2 u2)
    have u25 := yes (c476 h · u23 u19 u16 u6 u9 u11)
    exact c93 h u25 u24

theorem c486 : E m 2 5 6 → W m 16 2 5 → W m 272 2 5 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c221 h a0 · a2)
    have u1 := yes (c259 h a0 · a1)
    have u2 := yes (c226 h u0 ·)
    exact c261 h u2 u1

theorem c487 : E m 2 3 4 → E m 0 4 5 → ¬ E m 2 4 5 → ¬ E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c382 h · a3)
    have u1 := (c377 h · u0 a2)
    have u2 := (c15 h · a1)
    have u3 := (c21 h · a1)
    have u4 := yes (c370 h · u2 u3)
    have u5 := (c371 h · u1 u4)
    have u6 := yes (c412 h a1 ·)
    have u7 := yes (c339 h a1 ·)
    have u8 := (c287 h a1 ·)
    have u9 := yes (c251 h a1 ·)
    have u10 := yes (c207 h a1 ·)
    have u11 := (c64 h a0 ·)
    have u12 := (c375 h a0 u0 ·)
    have u13 := yes (c374 h u4 u12 u5 ·)
    have u14 := (c54 h u13 ·)
    have u15 := (c55 h u13 ·)
    have u16 := (c56 h u13 ·)
    have u17 := yes (c217 h u10 · u14 u15)
    have u18 := yes (c257 h u9 · u14 u15 u16)
    have u19 := yes (c422 h u6 · u14)
    have u20 := (c486 h · u18 u17)
    have u21 := yes (c429 h u19 · u20)
    have u22 := yes (c436 h u21 ·)
    have u23 := (c103 h · u22)
    have u24 := (c104 h · u22)
    have u25 := (c106 h · u22)
    have u26 := (c109 h · u22)
    have u27 := (c224 h u22 ·)
    have u28 := yes (c301 h · u23 u24 u25 a3)
    have u29 := (c353 h · a3 u26)
    have u30 := yes (c222 h u17 u27 u20 ·)
    have u31 := (c348 h a0 u29 ·)
    have u32 := (c82 h · u30)
    have u33 := (c84 h · u30)
    have u34 := (c342 h u13 u31 · u7)
    have u35 := yes (c299 h · u28 u32 u33 u11 a2)
    have u36 := (c337 h · u34)
    have u37 := yes (c294 h u13 u35 · u8)
    have u38 := (c283 h · u37)
    exact c289 h u37 u36 u38

theorem c488 : E m 2 5 7 → W m 450 3 5 → ¬ W m 368 3 4 → W m 458 3 3 → ¬ W m 456 3 3 → W m 492 3 4 → ¬ W m 402 3 3 → W m 492 3 3 → ¬ E m 2 3 4 → ¬ E m 1 3 4 → W m 456 1 3 → ¬ W m 494 1 4 → ¬ W m 495 1 4 → ¬ W m 492 1 4 → ¬ W m 458 1 5 → ¬ W m 458 1 4 → W m 368 1 4 → W m 402 1 5 → ¬ W m 450 1 5 → ¬ W m 450 1 4 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
    have u0 := (c82 h · a0)
    have u1 := (c84 h · a0)
    have u2 := (c87 h · a0)
    have u3 := yes (c299 h · a1 u0 u1 u2 a20)
    have u4 := (c376 h · a4 a8 u2)
    have u5 := (c295 h · u3 a19 a18)
    have u6 := yes (c374 h a10 u4 a9 ·)
    have u7 := yes (c480 h · u5 a2 a5 a7 a9 a11 a12 a13 a16 a20)
    have u8 := (c447 h u6 · a14)
    have u9 := yes (c294 h u6 u3 · a18)
    have u10 := (c443 h u7 · a15)
    have u11 := (c283 h · u9)
    have u12 := (c450 h · a3 u10 u8)
    have u13 := yes (c289 h u9 · u11)
    have u14 := yes (c457 h u8 a3 · u12)
    have u15 := yes (c337 h u13 ·)
    have u16 := (c345 h u14 a6 ·)
    exact c342 h u6 u16 u15 a17

theorem c489 : W m 400 3 5 → E m 0 4 5 → ¬ E m 2 4 5 → ¬ E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c15 h · a1)
    have u1 := yes (c111 h · u0)
    have u2 := (c382 h · a3)
    have u3 := (c377 h · u2 a2)
    have u4 := (c21 h · a1)
    have u5 := yes (c370 h · u0 u4)
    have u6 := (c371 h · u3 u5)
    have u7 := yes (c112 h u1 · u6)
    have u8 := (c487 h · a1 a2 a3)
    have u9 := yes (c113 h u7 · u8)
    have u10 := yes (c114 h u9 ·)
    have u11 := (c101 h u10 ·)
    have u12 := (c102 h u10 ·)
    have u13 := (c410 h · a3 u11 u12)
    have u14 := (c485 h · a1 a2 a3)
    have u15 := yes (c459 h u10 · u14)
    have u16 := (c380 h u10 ·)
    have u17 := yes (c366 h u10 ·)
    have u18 := (c352 h u10 ·)
    have u19 := (c96 h u10 ·)
    have u20 := yes (c355 h · u0)
    have u21 := yes (c358 h u20 · u6)
    have u22 := yes (c362 h u21 · u8)
    have u23 := (c19 h a1 ·)
    have u24 := (c24 h a1 ·)
    have u25 := (c416 h · u23 u24)
    have u26 := (c11 h · a1)
    have u27 := (c7 h · a1)
    have u28 := (c136 h · u27 u26 u0)
    have u29 := (c3 h · a1)
    have u30 := (c387 h · u29 u27 u26 u0)
    have u31 := (c356 h · u26 u0)
    have u32 := (c440 h a1 ·)
    have u33 := (c439 h a1 ·)
    have u34 := yes (c402 h a1 ·)
    have u35 := yes (c339 h a1 ·)
    have u36 := (c287 h a1 ·)
    have u37 := (c286 h a1 ·)
    have u38 := yes (c207 h a1 ·)
    have u39 := yes (c430 h · a0 a2)
    have u40 := yes (c436 h a0 ·)
    have u41 := (c420 h · u39 u25)
    have u42 := (c103 h · u40)
    have u43 := (c104 h · u40)
    have u44 := (c224 h u40 ·)
    have u45 := (c435 h u40 a0 ·)
    have u46 := yes (c301 h · u42 u43 u19 a3)
    have u47 := (c426 h · u45 u39)
    have u48 := (c488 h · u46 u13 u15 u16 u17 u18 u22 u8 u6 u5 u28 u30 u31 u32 u33 u34 u35 u36 u37 a2)
    have u49 := (c222 h · u44 u47 u48)
    have u50 := (c213 h · u49 u38)
    have u51 := yes (c217 h u38 u49 u41 ·)
    have u52 := (c48 h · u51)
    have u53 := (c51 h · u51)
    have u54 := (c55 h · u51)
    have u55 := yes (c374 h u5 · u6 u54)
    have u56 := (c449 h u32 · u52 u53 u54 u50)
    have u57 := yes (c376 h u55 u16 u8 ·)
    exact c453 h u57 u15 u56

theorem c490 : ¬ E m 1 4 5 → ¬ W m 368 3 4 → W m 492 3 4 → W m 474 3 4 → ¬ W m 120 3 4 → W m 490 3 4 → W m 492 3 3 → ¬ E m 2 3 4 → ¬ E m 1 3 4 → ¬ W m 490 1 4 → ¬ W m 482 1 4 → ¬ W m 494 1 4 → ¬ W m 495 1 4 → ¬ W m 492 1 4 → W m 368 1 4 → ¬ W m 474 1 4 → W m 120 1 4 → ¬ W m 450 2 4 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18
    have u0 := yes (c480 h · a0 a1 a2 a6 a8 a11 a12 a13 a14 a18)
    have u1 := (c26 h · u0)
    have u2 := (c39 h u0 ·)
    have u3 := (c40 h u0 ·)
    have u4 := (c41 h u0 ·)
    have u5 := (c194 h u0 · a10)
    have u6 := (c246 h u0 · a9)
    have u7 := yes (c268 h a16 · a0 u2 u3 u4)
    have u8 := (c477 h · u5 u1 a17)
    have u9 := (c244 h · u8)
    have u10 := (c303 h · u8)
    have u11 := (c247 h u0 · u9 a9)
    have u12 := (c304 h u0 · u10 a15)
    have u13 := (c248 h · a5 u6 u11)
    have u14 := yes (c305 h u12 a3 · u13 a7)
    have u15 := (c69 h u14 ·)
    have u16 := (c70 h u14 ·)
    have u17 := (c71 h u14 ·)
    exact c271 h u7 a4 a18 u15 u16 u17

theorem c491 : E m 0 4 5 → ¬ E m 2 4 5 → ¬ E m 3 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c382 h · a2)
    have u1 := (c377 h · u0 a1)
    have u2 := (c300 h · a2)
    have u3 := (c298 h · u2 a1)
    have u4 := (c3 h · a0)
    have u5 := (c7 h · a0)
    have u6 := (c11 h · a0)
    have u7 := (c15 h · a0)
    have u8 := (c21 h · a0)
    have u9 := yes (c207 h a0 ·)
    have u10 := yes (c251 h a0 ·)
    have u11 := yes (c263 h a0 ·)
    have u12 := (c302 h a0 ·)
    have u13 := yes (c402 h a0 ·)
    have u14 := yes (c412 h a0 ·)
    have u15 := yes (c111 h · u7)
    have u16 := yes (c355 h · u7)
    have u17 := (c356 h · u6 u7)
    have u18 := (c387 h · u4 u5 u6 u7)
    have u19 := (c136 h · u5 u6 u7)
    have u20 := (c193 h · u5 u6 u7)
    have u21 := (c245 h · u5 u6 u7)
    have u22 := yes (c370 h · u7 u8)
    have u23 := (c371 h · u1 u22)
    have u24 := yes (c358 h u16 · u23)
    have u25 := yes (c112 h u15 · u23)
    have u26 := (c487 h · a0 a1 a2)
    have u27 := yes (c362 h u24 · u26)
    have u28 := yes (c113 h u25 · u26)
    have u29 := yes (c114 h u28 ·)
    have u30 := (c101 h u29 ·)
    have u31 := (c102 h u29 ·)
    have u32 := yes (c250 h u29 ·)
    have u33 := (c272 h u29 ·)
    have u34 := yes (c306 h u29 ·)
    have u35 := yes (c366 h u29 ·)
    have u36 := (c410 h · a2 u30 u31)
    have u37 := (c489 h · a0 a1 a2)
    have u38 := yes (c490 h · u36 u35 u34 u33 u32 u27 u26 u23 u21 u20 u19 u18 u17 u13 u12 u11 u3 a1)
    have u39 := yes (c213 h u38 · u9)
    have u40 := yes (c254 h u38 · u10)
    have u41 := yes (c419 h u38 · u14)
    have u42 := (c486 h · u40 u39)
    exact c429 h u41 u37 u42

theorem c492 : E m 2 3 5 → W m 400 2 5 → W m 272 2 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c86 h a0 ·)
    have u1 := (c87 h a0 ·)
    have u2 := yes (c429 h a1 · u0)
    have u3 := yes (c222 h a2 · u0 u1)
    have u4 := yes (c436 h u2 ·)
    exact c224 h u4 u3

theorem c493 : W m 456 3 3 → ¬ E m 3 3 5 → False :=
  by
    intro a0 a1
    have u0 := (c380 h · a0)
    exact c381 h a0 u0 a1

theorem c494 : ¬ E m 3 3 4 → ¬ E m 3 3 5 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c53 h · a4)
    have u1 := (c42 h · a4)
    have u2 := (c114 h · a0)
    have u3 := (c165 h · a0 a1)
    have u4 := (c113 h · u2 a2)
    have u5 := (c162 h · u3 a2 a3)
    have u6 := (c112 h · u4 u1)
    have u7 := (c155 h · u5 u1 u0)
    have u8 := yes (c111 h u6 ·)
    exact c150 h u8 u7

theorem c495 : E m 0 3 4 → W m 483 3 4 → W m 450 2 5 → ¬ W m 402 3 4 → ¬ E m 2 3 4 → W m 402 1 4 → E m 1 4 5 → ¬ E m 0 4 5 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c42 h · a6)
    have u1 := (c38 h · a6)
    have u2 := (c34 h · a6)
    have u3 := (c31 h · a6)
    have u4 := (c2 h a0 ·)
    have u5 := (c177 h a0 ·)
    have u6 := (c285 h a0 ·)
    have u7 := (c180 h u5 · u3 u2 u1 u0)
    have u8 := yes (c295 h a6 a2 u6 ·)
    have u9 := (c284 h · u8)
    have u10 := yes (c290 h u8 · u9 u4 a7)
    have u11 := yes (c338 h u10 ·)
    have u12 := yes (c343 h a6 · a5 u11)
    have u13 := yes (c351 h u12 a3 a8 ·)
    have u14 := (c346 h · a3 u12)
    have u15 := (c347 h · a3 u12)
    have u16 := (c66 h · u13)
    exact c181 h u7 a1 u16 u14 u15 a4

theorem c496 : ¬ E m 2 5 6 → ¬ E m 2 3 4 → W m 272 2 5 → E m 1 4 5 → ¬ E m 2 4 5 → ¬ E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c491 h · a4 a5)
    have u1 := (c211 h · u0)
    have u2 := yes (c214 h a3 a2 · u1)
    have u3 := (c208 h · u2)
    have u4 := yes (c414 h · u0 u3)
    have u5 := yes (c418 h a3 · u4)
    have u6 := (c492 h · u5 a2)
    have u7 := (c209 h · u2)
    have u8 := yes (c308 h · u0 u3 u7)
    have u9 := yes (c340 h · u0 u3)
    have u10 := (c53 h · a3)
    have u11 := (c42 h · a3)
    have u12 := yes (c429 h u5 · a0)
    have u13 := yes (c436 h u12 ·)
    have u14 := (c103 h · u13)
    have u15 := (c104 h · u13)
    have u16 := (c106 h · u13)
    have u17 := (c109 h · u13)
    have u18 := (c224 h u13 ·)
    have u19 := yes (c301 h · u14 u15 u16 a5)
    have u20 := (c353 h · a5 u17)
    have u21 := yes (c222 h a2 u18 a0 ·)
    have u22 := (c82 h · u21)
    have u23 := (c84 h · u21)
    have u24 := (c89 h · u21)
    have u25 := yes (c299 h · u19 u22 u23 u6 a4)
    have u26 := (c493 h · u16)
    have u27 := (c376 h · u26 a1 u6)
    have u28 := (c374 h · u27 u11 u10)
    have u29 := yes (c494 h · u16 a1 u6 a3)
    have u30 := yes (c182 h u29 ·)
    have u31 := yes (c277 h u29 ·)
    have u32 := (c311 h u29 ·)
    have u33 := (c495 h · u30 u25 u20 a1 u9 a3 u0 a4)
    have u34 := yes (c370 h u28 u33 ·)
    have u35 := (c274 h u34 ·)
    have u36 := yes (c307 h u34 ·)
    have u37 := (c275 h a3 · u35)
    have u38 := yes (c309 h a3 · u8 u36)
    have u39 := yes (c310 h u38 u32 a4 · u24)
    have u40 := (c66 h · u39)
    have u41 := (c69 h · u39)
    have u42 := (c74 h · u39)
    exact c276 h u37 u31 u40 u41 u42 a1

theorem c497 : ¬ E m 2 3 4 → W m 272 2 5 → E m 1 4 5 → ¬ E m 2 4 5 → ¬ E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c491 h · a3 a4)
    have u1 := (c211 h · u0)
    have u2 := yes (c214 h a2 a1 · u1)
    have u3 := (c208 h · u2)
    have u4 := yes (c414 h · u0 u3)
    have u5 := yes (c418 h a2 · u4)
    have u6 := (c492 h · u5 a1)
    have u7 := (c209 h · u2)
    have u8 := yes (c229 h · u0 u3 u7)
    have u9 := yes (c231 h a2 · u8)
    have u10 := (c57 h a2 ·)
    have u11 := (c53 h · a2)
    have u12 := (c46 h a2 ·)
    have u13 := (c42 h · a2)
    have u14 := yes (c411 h · a4)
    have u15 := yes (c496 h · a0 a1 a2 a3 a4)
    have u16 := yes (c221 h u15 · a1)
    have u17 := yes (c408 h u15 u14 ·)
    have u18 := (c486 h u15 · a1)
    have u19 := (c225 h · u16)
    have u20 := yes (c226 h u16 ·)
    have u21 := yes (c407 h · u17 u12 u10)
    have u22 := (c253 h a2 u18 ·)
    have u23 := (c110 h · u20)
    have u24 := (c403 h · u21)
    have u25 := yes (c252 h u22 u0 u3 u7 ·)
    have u26 := (c243 h · u19 u23)
    have u27 := yes (c230 h · u24)
    have u28 := (c18 h · u25)
    have u29 := (c238 h u15 u26 u9 ·)
    have u30 := yes (c111 h · u28)
    have u31 := yes (c236 h u27 u29 ·)
    have u32 := yes (c112 h u30 · u13)
    have u33 := yes (c405 h u31 u17 ·)
    have u34 := yes (c113 h u32 · a0)
    have u35 := yes (c404 h u33 u7 · u24)
    have u36 := yes (c114 h u34 ·)
    have u37 := (c23 h · u35)
    have u38 := (c380 h u36 ·)
    have u39 := yes (c370 h · u28 u37)
    have u40 := (c376 h · u38 a0 u6)
    exact c374 h u39 u40 u13 u11

theorem c498 : ¬ E m 0 4 8 → W m 344 3 4 → ¬ W m 400 2 6 → W m 120 1 5 → E m 2 3 4 → W m 272 2 5 → E m 1 4 5 → ¬ E m 0 4 5 → ¬ E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := yes (c267 h a6 · a3)
    have u1 := (c78 h a4 ·)
    have u2 := (c211 h · a7)
    have u3 := yes (c214 h a6 a5 · u2)
    have u4 := (c208 h · u3)
    have u5 := yes (c414 h · a7 u4)
    have u6 := yes (c418 h a6 · u5)
    have u7 := (c209 h · u3)
    have u8 := (c415 h · a7)
    have u9 := (c417 h a6 · u8)
    have u10 := (c428 h u9 ·)
    have u11 := yes (c252 h · a7 u4 u7 a0)
    have u12 := yes (c265 h · a7 u4 u7 a0)
    have u13 := yes (c253 h a6 · u11)
    have u14 := yes (c266 h a6 · u12 a3)
    have u15 := (c486 h · u13 a5)
    have u16 := yes (c269 h a4 · u14)
    have u17 := yes (c429 h u6 · u15)
    have u18 := (c431 h a2 · u1 u15)
    have u19 := yes (c436 h u17 ·)
    have u20 := (c434 h · u10 u18)
    have u21 := (c224 h u19 ·)
    have u22 := yes (c312 h a1 a8 u20 ·)
    have u23 := yes (c222 h a5 u21 u15 ·)
    have u24 := (c273 h u22 u16 ·)
    exact c270 h u23 u24 u0

theorem c499 : ¬ E m 0 3 4 → W m 272 2 5 → E m 1 4 5 → ¬ E m 2 4 5 → ¬ E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c42 h · a2)
    have u1 := (c53 h · a2)
    have u2 := (c382 h · a4)
    have u3 := yes (c497 h · a1 a2 a3 a4)
    have u4 := (c375 h u3 u2 ·)
    have u5 := (c374 h · u4 u0 u1)
    have u6 := (c79 h u3 ·)
    have u7 := (c78 h u3 ·)
    have u8 := (c491 h · a3 a4)
    have u9 := (c211 h · u8)
    have u10 := yes (c214 h a2 a1 · u9)
    have u11 := (c208 h · u10)
    have u12 := (c209 h · u10)
    have u13 := yes (c308 h · u8 u11 u12)
    have u14 := (c57 h a2 ·)
    have u15 := (c46 h a2 ·)
    have u16 := (c38 h · a2)
    have u17 := (c34 h · a2)
    have u18 := (c31 h · a2)
    have u19 := yes (c370 h u5 a0 ·)
    have u20 := (c22 h u19 ·)
    have u21 := yes (c262 h u19 ·)
    have u22 := yes (c307 h u19 ·)
    have u23 := (c416 h · u11 u20)
    have u24 := yes (c309 h a2 · u13 u22)
    have u25 := (c423 h u23 · u15 u14)
    have u26 := yes (c310 h u24 · a3 u7 u6)
    have u27 := yes (c498 h · u26 u25 u21 u3 a1 a2 u8 a4)
    have u28 := (c6 h · u27)
    have u29 := (c10 h · u27)
    have u30 := (c14 h · u27)
    have u31 := (c278 h · u28 u29 u30 a0)
    have u32 := (c387 h · u28 u29 u30 a0)
    have u33 := (c136 h · u29 u30 a0)
    have u34 := (c279 h u31 · u18 u17 u16 u0)
    have u35 := (c391 h u32 · u18 u17 u16 u0)
    have u36 := (c140 h u33 · u17 u16 u0)
    have u37 := (c280 h u3 · u34)
    have u38 := (c396 h u3 · u35)
    have u39 := (c145 h u3 · u36)
    have u40 := (c281 h · u37)
    have u41 := (c398 h · u38)
    exact c149 h u39 u41 u40

theorem c500 : W m 272 2 5 → E m 1 4 5 → ¬ E m 2 4 5 → ¬ E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c491 h · a2 a3)
    have u1 := (c211 h · u0)
    have u2 := yes (c214 h a1 a0 · u1)
    have u3 := (c208 h · u2)
    have u4 := (c209 h · u2)
    have u5 := yes (c340 h · u0 u3)
    have u6 := yes (c414 h · u0 u3)
    have u7 := yes (c418 h a1 · u6)
    have u8 := (c492 h · u7 a0)
    have u9 := yes (c497 h · a0 a1 a2 a3)
    have u10 := yes (c499 h · a0 a1 a2 a3)
    have u11 := (c2 h u10 ·)
    have u12 := (c18 h u10 ·)
    have u13 := (c285 h u10 ·)
    have u14 := yes (c252 h · u0 u3 u4 u12)
    have u15 := yes (c253 h a1 · u14)
    have u16 := (c486 h · u15 a0)
    have u17 := yes (c429 h u7 · u16)
    have u18 := yes (c436 h u17 ·)
    have u19 := (c103 h · u18)
    have u20 := (c104 h · u18)
    have u21 := (c106 h · u18)
    have u22 := (c109 h · u18)
    have u23 := (c224 h u18 ·)
    have u24 := yes (c301 h · u19 u20 u21 a3)
    have u25 := (c353 h · a3 u22)
    have u26 := yes (c222 h a0 u23 u16 ·)
    have u27 := (c349 h u9 u25 ·)
    have u28 := (c82 h · u26)
    have u29 := (c84 h · u26)
    have u30 := (c343 h a1 u27 u5 ·)
    have u31 := yes (c299 h · u24 u28 u29 u8 a2)
    have u32 := (c338 h · u30)
    have u33 := yes (c295 h a1 u31 u13 ·)
    have u34 := (c284 h · u33)
    exact c290 h u33 u32 u34 u11 u0

theorem c501 : E m 0 3 4 → ¬ W m 272 1 4 → ¬ E m 0 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c16 h a0 ·)
    have u1 := (c17 h a0 ·)
    exact c210 h a1 a2 u0 u1

theorem c502 : E m 0 4 7 → E m 2 3 4 → ¬ E m 0 3 4 → ¬ E m 1 3 4 → ¬ E m 1 2 4 → ¬ E m 1 1 4 → ¬ E m 1 0 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c5 h · a0)
    have u1 := (c9 h · a0)
    have u2 := (c13 h · a0)
    have u3 := (c278 h · u0 u1 u2 a2)
    have u4 := (c387 h · u0 u1 u2 a2)
    have u5 := (c136 h · u1 u2 a2)
    have u6 := (c279 h u3 · a6 a5 a4 a3)
    have u7 := (c391 h u4 · a6 a5 a4 a3)
    have u8 := (c140 h u5 · a5 a4 a3)
    have u9 := (c280 h a1 · u6)
    have u10 := (c396 h a1 · u7)
    have u11 := (c145 h a1 · u8)
    have u12 := (c281 h · u9)
    have u13 := (c398 h · u10)
    exact c149 h u11 u13 u12

theorem c503 : E m 2 3 4 → ¬ W m 272 1 4 → ¬ E m 1 3 4 → ¬ E m 1 2 4 → ¬ E m 1 1 4 → ¬ E m 1 0 4 → ¬ E m 0 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c501 h · a1 a6)
    have u1 := (c502 h · a0 u0 a2 a3 a4 a5)
    have u2 := yes (c210 h a1 a6 · u1)
    have u3 := (c4 h · u2)
    have u4 := (c8 h · u2)
    have u5 := (c12 h · u2)
    have u6 := (c278 h · u3 u4 u5 u0)
    have u7 := (c387 h · u3 u4 u5 u0)
    have u8 := (c136 h · u4 u5 u0)
    have u9 := (c279 h u6 · a5 a4 a3 a2)
    have u10 := (c391 h u7 · a5 a4 a3 a2)
    have u11 := (c140 h u8 · a4 a3 a2)
    have u12 := (c280 h a0 · u9)
    have u13 := (c396 h a0 · u10)
    have u14 := (c145 h a0 · u11)
    have u15 := (c281 h · u12)
    have u16 := (c398 h · u13)
    exact c149 h u14 u16 u15

theorem c504 : E m 0 4 6 → ¬ E m 2 3 4 → ¬ E m 0 3 4 → ¬ E m 1 3 4 → ¬ E m 1 2 4 → ¬ E m 1 1 4 → ¬ E m 1 0 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c111 h · a2)
    have u1 := yes (c112 h u0 · a3)
    have u2 := yes (c113 h u1 · a1)
    have u3 := yes (c114 h u2 ·)
    have u4 := yes (c366 h u3 ·)
    have u5 := (c4 h · a0)
    have u6 := (c8 h · a0)
    have u7 := (c12 h · a0)
    have u8 := (c387 h · u5 u6 u7 a2)
    have u9 := (c136 h · u6 u7 a2)
    have u10 := (c356 h · u7 a2)
    have u11 := (c391 h u8 · a6 a5 a4 a3)
    have u12 := (c140 h u9 · a5 a4 a3)
    have u13 := (c360 h u10 · a4 a3)
    have u14 := yes (c364 h u13 u4 · a1)
    have u15 := (c395 h u14 · u11)
    have u16 := (c143 h u14 · u12)
    have u17 := (c397 h · u15)
    exact c148 h u16 u17

theorem c505 : ¬ E m 2 4 5 → ¬ W m 464 2 4 → ¬ E m 3 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c491 h · a0 a2)
    have u1 := yes (c463 h · u0)
    have u2 := yes (c467 h u1 a1 ·)
    have u3 := (c31 h · u2)
    have u4 := (c34 h · u2)
    have u5 := (c38 h · u2)
    have u6 := (c42 h · u2)
    have u7 := (c500 h · u2 a0 a2)
    have u8 := (c212 h u2 u7 ·)
    have u9 := (c501 h · u8 u0)
    have u10 := yes (c111 h · u9)
    have u11 := yes (c112 h u10 · u6)
    have u12 := (c503 h · u8 u6 u5 u4 u3 u0)
    have u13 := yes (c113 h u11 · u12)
    have u14 := yes (c114 h u13 ·)
    have u15 := yes (c366 h u14 ·)
    have u16 := (c504 h · u12 u9 u6 u5 u4 u3)
    have u17 := yes (c210 h u8 u0 u16 ·)
    have u18 := (c5 h · u17)
    have u19 := (c9 h · u17)
    have u20 := (c13 h · u17)
    have u21 := (c387 h · u18 u19 u20 u9)
    have u22 := (c136 h · u19 u20 u9)
    have u23 := (c356 h · u20 u9)
    have u24 := (c391 h u21 · u3 u4 u5 u6)
    have u25 := (c140 h u22 · u4 u5 u6)
    have u26 := (c360 h u23 · u5 u6)
    have u27 := yes (c364 h u26 u15 · u12)
    have u28 := (c395 h u27 · u24)
    have u29 := (c143 h u27 · u25)
    have u30 := (c397 h · u28)
    exact c148 h u29 u30

theorem c506 : E m 3 5 6 → E m 1 4 5 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c53 h · a1)
    have u1 := (c42 h · a1)
    have u2 := (c85 h · a2)
    have u3 := (c77 h · a2)
    have u4 := (c106 h · a0)
    have u5 := (c189 h a0 ·)
    have u6 := (c493 h · u4)
    have u7 := (c188 h a2 u5 ·)
    have u8 := (c376 h · u6 u3 u2)
    have u9 := (c186 h a1 u7 ·)
    have u10 := (c187 h a1 u7 ·)
    have u11 := (c374 h · u8 u1 u0)
    have u12 := (c184 h · u9)
    have u13 := (c185 h · u10)
    exact c370 h u11 u12 u13

theorem c507 : E m 0 4 6 → E m 1 4 5 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c42 h · a1)
    have u1 := (c38 h · a1)
    have u2 := (c34 h · a1)
    have u3 := (c31 h · a1)
    have u4 := (c16 h · a0)
    exact c504 h a0 a2 u4 u0 u1 u2 u3

theorem c508 : E m 1 4 5 → E m 2 4 5 → False :=
  by
    intro a0 a1
    have u0 := (c88 h a1 ·)
    have u1 := (c77 h · a1)
    have u2 := (c506 h · a0 a1)
    have u3 := (c436 h · u2)
    have u4 := (c429 h · u3 u0)
    have u5 := (c418 h a0 u4 ·)
    have u6 := (c507 h · a0 u1)
    have u7 := (c419 h a0 u4 ·)
    have u8 := yes (c414 h u5 · u6)
    exact c412 h u8 u7

theorem c509 : ¬ E m 1 3 4 → ¬ E m 1 3 5 → W m 456 1 3 → ¬ W m 472 1 4 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c85 h · a4)
    have u1 := (c77 h · a4)
    have u2 := (c156 h a3 · a0)
    have u3 := yes (c374 h a2 · a0 a1)
    have u4 := (c160 h a4 · u2)
    have u5 := yes (c376 h u3 · u1 u0)
    have u6 := yes (c166 h u4 ·)
    exact c380 h u6 u5

theorem c510 : E m 2 2 3 → ¬ W m 495 2 3 → ¬ W m 494 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c142 h a0 · a2)
    have u1 := (c394 h a0 · a1)
    have u2 := yes (c148 h u0 ·)
    exact c397 h u2 u1

theorem c511 : E m 1 5 6 → W m 456 1 3 → ¬ W m 494 1 4 → ¬ W m 495 1 4 → ¬ W m 492 1 4 → ¬ W m 458 1 5 → ¬ W m 472 1 4 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c508 h · a7)
    have u1 := (c47 h · a0)
    have u2 := (c50 h · a0)
    have u3 := (c54 h · a0)
    have u4 := (c449 h a5 · u1 u2 u3 u0)
    have u5 := (c456 h a7 · u4)
    have u6 := yes (c509 h · u3 a1 a6 a7)
    have u7 := (c138 h u6 · a2)
    have u8 := (c357 h u6 · a4)
    have u9 := (c389 h u6 · a3)
    have u10 := (c510 h · u9 u7)
    have u11 := (c363 h u8 · u10)
    have u12 := (c365 h · u11)
    have u13 := yes (c367 h u11 ·)
    have u14 := (c91 h u13 ·)
    have u15 := yes (c147 h u13 ·)
    have u16 := yes (c461 h u5 · u14 u12)
    have u17 := yes (c146 h u7 u15 · u10)
    have u18 := yes (c399 h u16 ·)
    exact c392 h u17 u18 u9

theorem c512 : ¬ W m 464 2 4 → ¬ E m 3 4 5 → False :=
  by
    intro a0 a1
    have u0 := yes (c505 h · a0 a1)
    have u1 := (c508 h · u0)
    have u2 := (c467 h · a0 u1)
    have u3 := yes (c463 h u2 ·)
    have u4 := (c3 h · u3)
    have u5 := (c7 h · u3)
    have u6 := (c11 h · u3)
    have u7 := (c15 h · u3)
    have u8 := (c21 h · u3)
    have u9 := (c151 h u3 ·)
    have u10 := yes (c207 h u3 ·)
    have u11 := (c286 h u3 ·)
    have u12 := (c287 h u3 ·)
    have u13 := yes (c339 h u3 ·)
    have u14 := yes (c412 h u3 ·)
    have u15 := (c440 h u3 ·)
    have u16 := (c356 h · u6 u7)
    have u17 := (c387 h · u4 u5 u6 u7)
    have u18 := (c136 h · u5 u6 u7)
    have u19 := yes (c370 h · u7 u8)
    have u20 := (c511 h · u19 u18 u17 u16 u15 u9 u0)
    have u21 := yes (c344 h u13 · u20)
    have u22 := yes (c422 h u14 · u20)
    have u23 := yes (c425 h u0 · u22)
    have u24 := yes (c436 h u23 ·)
    have u25 := (c103 h · u24)
    have u26 := (c104 h · u24)
    have u27 := (c106 h · u24)
    have u28 := (c109 h · u24)
    have u29 := (c224 h u24 ·)
    have u30 := yes (c301 h · u25 u26 u27 a1)
    have u31 := (c353 h · a1 u28)
    have u32 := (c219 h u0 u29 ·)
    have u33 := (c350 h u0 u31 · u21)
    have u34 := yes (c217 h u10 u32 u20 ·)
    have u35 := (c48 h · u34)
    have u36 := (c51 h · u34)
    have u37 := (c55 h · u34)
    have u38 := (c296 h u12 · u35 u36 u37 u1)
    have u39 := yes (c509 h · u37 u19 u9 u0)
    have u40 := yes (c297 h u0 u30 · u38)
    have u41 := (c341 h u39 u33 ·)
    have u42 := yes (c293 h u39 u40 · u11)
    have u43 := (c337 h · u41)
    have u44 := (c283 h · u42)
    exact c289 h u42 u43 u44

theorem c513 : ¬ W m 495 1 4 → E m 1 3 4 → ¬ E m 1 4 5 → ¬ E m 0 4 5 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c30 h a1 ·)
    have u1 := (c383 h · a0)
    have u2 := (c384 h · a0)
    have u3 := (c386 h · a0)
    have u4 := (c389 h a1 · a0)
    have u5 := (c356 h · u2 u3)
    have u6 := (c442 h · u1 u2 u3)
    have u7 := (c136 h · u1 u2 u3)
    have u8 := (c357 h a1 · u5)
    have u9 := (c138 h a1 · u7)
    have u10 := (c510 h · u4 u9)
    have u11 := (c363 h u8 · u10)
    have u12 := (c365 h · u11)
    have u13 := yes (c367 h u11 ·)
    have u14 := yes (c166 h · u12)
    have u15 := (c91 h u13 ·)
    have u16 := yes (c147 h u13 ·)
    have u17 := yes (c161 h a4 u14 ·)
    have u18 := yes (c146 h u9 u16 · u10)
    have u19 := yes (c158 h · u17 u0 a2)
    have u20 := (c392 h u18 · u4)
    have u21 := yes (c154 h u19 · a3)
    have u22 := (c399 h · u20)
    have u23 := (c438 h u21 ·)
    have u24 := yes (c461 h · u22 u15 u12)
    have u25 := (c446 h a1 · u23 u6)
    exact c455 h a4 u24 u25

theorem c514 : E m 0 0 4 → E m 1 3 4 → ¬ E m 1 4 5 → ¬ E m 0 4 5 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c44 h a1 ·)
    have u1 := (c43 h a1 ·)
    have u2 := (c4 h a0 ·)
    have u3 := (c5 h a0 ·)
    have u4 := yes (c414 h · a3 u2)
    have u5 := yes (c210 h · a3 u2 u3)
    have u6 := yes (c421 h u4 · a2 u1)
    have u7 := yes (c216 h u5 · a2 u1 u0)
    have u8 := yes (c424 h a4 · u6)
    have u9 := yes (c218 h a4 · u7)
    have u10 := yes (c436 h u8 ·)
    exact c224 h u10 u9

theorem c515 : E m 0 2 4 → E m 1 3 4 → ¬ E m 1 4 5 → ¬ E m 0 4 5 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c44 h a1 ·)
    have u1 := (c43 h a1 ·)
    have u2 := (c12 h a0 ·)
    have u3 := (c13 h a0 ·)
    have u4 := yes (c414 h · a3 u2)
    have u5 := yes (c210 h · a3 u2 u3)
    have u6 := yes (c421 h u4 · a2 u1)
    have u7 := yes (c216 h u5 · a2 u1 u0)
    have u8 := yes (c424 h a4 · u6)
    have u9 := yes (c218 h a4 · u7)
    have u10 := yes (c436 h u8 ·)
    exact c224 h u10 u9

theorem c516 : E m 0 1 4 → E m 1 3 4 → ¬ E m 1 4 5 → ¬ E m 0 4 5 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c44 h a1 ·)
    have u1 := (c43 h a1 ·)
    have u2 := (c8 h a0 ·)
    have u3 := (c9 h a0 ·)
    have u4 := yes (c131 h a0 ·)
    have u5 := yes (c210 h · a3 u2 u3)
    have u6 := yes (c132 h u4 · a2 u1)
    have u7 := yes (c216 h u5 · a2 u1 u0)
    have u8 := yes (c133 h a4 · u6)
    have u9 := yes (c218 h a4 · u7)
    have u10 := yes (c134 h u8 ·)
    exact c224 h u10 u9

theorem c517 : E m 1 3 4 → ¬ E m 1 4 5 → ¬ E m 0 4 5 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c77 h · a3)
    have u1 := (c73 h · a3)
    have u2 := (c68 h · a3)
    have u3 := (c65 h · a3)
    have u4 := (c30 h a0 ·)
    have u5 := yes (c513 h · a0 a1 a2 a3)
    have u6 := (c514 h · a0 a1 a2 a3)
    have u7 := (c515 h · a0 a1 a2 a3)
    have u8 := (c516 h · a0 a1 a2 a3)
    have u9 := yes (c387 h u5 u6 u8 u7 ·)
    have u10 := (c2 h u9 ·)
    have u11 := (c176 h u9 ·)
    have u12 := (c177 h u9 ·)
    have u13 := (c154 h · u10 a2)
    have u14 := (c179 h a0 · u11 u12)
    have u15 := (c158 h u13 · u4 a1)
    have u16 := (c181 h u14 · u3 u2 u1 u0)
    have u17 := (c161 h a3 · u15)
    have u18 := (c182 h · u16)
    exact c166 h u17 u18

theorem c518 : E m 1 4 6 → W m 483 2 4 → ¬ W m 483 1 4 → ¬ E m 1 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c32 h · a0)
    have u1 := (c35 h · a0)
    have u2 := (c39 h · a0)
    exact c180 h a2 a1 u0 u1 u2 a3

theorem c519 : W m 483 2 4 → W m 400 1 4 → W m 272 1 4 → ¬ W m 483 1 4 → ¬ E m 1 3 4 → ¬ E m 1 4 5 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c518 h · a0 a3 a4)
    have u1 := yes (c421 h a1 · a5 u0)
    have u2 := yes (c424 h a6 · u1)
    have u3 := yes (c436 h u2 ·)
    have u4 := (c224 h u3 ·)
    have u5 := (c218 h a6 u4 ·)
    have u6 := yes (c216 h a2 u5 a5 u0 ·)
    have u7 := (c33 h · u6)
    have u8 := (c36 h · u6)
    have u9 := (c40 h · u6)
    exact c180 h a3 a0 u7 u8 u9 a4

theorem c520 : E m 0 3 4 → ¬ E m 1 4 5 → ¬ E m 0 4 5 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c517 h · a1 a2 a3)
    have u1 := (c77 h · a3)
    have u2 := (c73 h · a3)
    have u3 := (c68 h · a3)
    have u4 := (c65 h · a3)
    have u5 := (c2 h a0 ·)
    have u6 := (c16 h a0 ·)
    have u7 := (c135 h a0 ·)
    have u8 := (c177 h a0 ·)
    have u9 := (c354 h a0 ·)
    have u10 := (c385 h a0 ·)
    have u11 := yes (c501 h a0 · a2)
    have u12 := (c154 h · u5 a2)
    have u13 := yes (c414 h · a2 u6)
    have u14 := (c519 h · u13 u11 u8 u0 a1 a3)
    have u15 := (c181 h u14 · u4 u3 u2 u1)
    have u16 := (c182 h · u15)
    have u17 := yes (c166 h · u16)
    have u18 := yes (c161 h a3 u17 ·)
    have u19 := yes (c158 h u12 u18 · a1)
    have u20 := (c27 h · u19)
    have u21 := (c28 h · u19)
    have u22 := (c29 h · u19)
    have u23 := (c390 h u10 · u20 u21 u22)
    have u24 := (c139 h u7 · u21 u22)
    have u25 := (c359 h u9 · u22)
    have u26 := (c510 h · u23 u24)
    have u27 := (c363 h u25 · u26)
    have u28 := yes (c367 h u27 ·)
    have u29 := (c91 h u28 ·)
    have u30 := yes (c147 h u28 ·)
    have u31 := yes (c146 h u24 u30 · u26)
    have u32 := (c392 h u31 · u23)
    have u33 := (c399 h · u32)
    have u34 := yes (c401 h u32 ·)
    have u35 := yes (c183 h u15 · u33 u29 u16)
    exact c90 h u34 u35

theorem c521 : ¬ W m 483 1 4 → W m 495 1 4 → ¬ E m 1 4 5 → ¬ E m 0 4 5 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c73 h · a4)
    have u1 := (c68 h · a4)
    have u2 := (c65 h · a4)
    have u3 := (c77 h · a4)
    have u4 := (c517 h · a2 a3 a4)
    have u5 := (c520 h · a2 a3 a4)
    have u6 := yes (c111 h · u5)
    have u7 := yes (c112 h u6 · u4)
    have u8 := yes (c113 h u7 · u3)
    have u9 := yes (c114 h u8 ·)
    have u10 := yes (c182 h u9 ·)
    have u11 := yes (c181 h · u10 u2 u1 u0 u3)
    have u12 := (c172 h · a0)
    have u13 := (c173 h · a0)
    have u14 := yes (c387 h a1 u12 u13 · u5)
    have u15 := (c12 h u14 ·)
    have u16 := (c13 h u14 ·)
    have u17 := yes (c414 h · a3 u15)
    have u18 := yes (c210 h · a3 u15 u16)
    exact c519 h u11 u17 u18 a0 u4 a2 a4

theorem c522 : E m 0 4 7 → ¬ E m 0 2 4 → W m 495 1 4 → ¬ E m 0 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c5 h · a0)
    have u1 := (c9 h · a0)
    exact c387 h a2 u0 u1 a1 a3

theorem c523 : ¬ E m 0 4 6 → W m 495 1 4 → ¬ E m 1 4 5 → ¬ E m 0 4 5 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c520 h · a2 a3 a4)
    have u1 := yes (c521 h · a1 a2 a3 a4)
    have u2 := (c175 h · u1)
    have u3 := (c522 h · u2 a1 u0)
    have u4 := (c517 h · a2 a3 a4)
    have u5 := (c73 h · a4)
    have u6 := (c77 h · a4)
    have u7 := yes (c111 h · u0)
    have u8 := yes (c112 h u7 · u4)
    have u9 := yes (c113 h u8 · u6)
    have u10 := yes (c114 h u9 ·)
    have u11 := yes (c366 h u10 ·)
    have u12 := yes (c364 h · u11 u5 u6)
    have u13 := (c356 h · u2 u0)
    have u14 := yes (c360 h u13 u12 · u4)
    have u15 := (c40 h u14 ·)
    have u16 := (c39 h u14 ·)
    have u17 := yes (c414 h · a3 a0)
    have u18 := yes (c210 h · a3 a0 u3)
    have u19 := yes (c421 h u17 · a2 u16)
    have u20 := yes (c216 h u18 · a2 u16 u15)
    have u21 := yes (c424 h a4 · u19)
    have u22 := yes (c218 h a4 · u20)
    have u23 := yes (c436 h u21 ·)
    exact c224 h u23 u22

theorem c524 : W m 495 1 4 → ¬ E m 1 4 5 → ¬ E m 0 4 5 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c520 h · a1 a2 a3)
    have u1 := yes (c521 h · a0 a1 a2 a3)
    have u2 := (c175 h · u1)
    have u3 := yes (c523 h · a0 a1 a2 a3)
    have u4 := (c4 h · u3)
    have u5 := (c8 h · u3)
    exact c387 h a0 u4 u5 u2 u0

theorem c525 : W m 464 2 4 → ¬ W m 464 3 4 → False :=
  by
    intro a0 a1
    have u0 := yes (c468 h · a0)
    have u1 := (c475 h a0 · a1)
    have u2 := yes (c471 h a0 a1 ·)
    have u3 := (c462 h · u0)
    have u4 := (c466 h · u1 u0)
    have u5 := (c68 h · u2)
    have u6 := (c73 h · u2)
    have u7 := (c77 h · u2)
    have u8 := (c517 h · u4 u3 u2)
    have u9 := (c520 h · u4 u3 u2)
    have u10 := yes (c111 h · u9)
    have u11 := yes (c112 h u10 · u8)
    have u12 := yes (c113 h u11 · u7)
    have u13 := yes (c114 h u12 ·)
    have u14 := (c92 h · u13)
    have u15 := yes (c250 h u13 ·)
    have u16 := yes (c366 h u13 ·)
    have u17 := (c336 h · u14)
    have u18 := yes (c249 h · u15 u5 u6 u7)
    have u19 := yes (c364 h · u16 u6 u7)
    have u20 := (c524 h · u4 u3 u2)
    have u21 := (c383 h · u20)
    have u22 := (c384 h · u20)
    have u23 := (c136 h · u21 u22 u9)
    have u24 := (c245 h · u21 u22 u9)
    have u25 := (c356 h · u22 u9)
    have u26 := yes (c360 h u25 u19 · u8)
    have u27 := (c26 h · u26)
    have u28 := (c388 h u26 · u20)
    have u29 := (c137 h u26 · u23)
    have u30 := yes (c247 h u26 u18 · u24)
    have u31 := yes (c244 h u30 ·)
    have u32 := yes (c333 h u31 ·)
    have u33 := yes (c334 h u32 · u27)
    have u34 := yes (c335 h u33 u17 ·)
    have u35 := (c393 h u34 · u28)
    have u36 := (c141 h u34 · u29)
    have u37 := (c397 h · u35)
    exact c148 h u36 u37

theorem c526 : E m 2 4 5 → ¬ W m 464 2 4 → False :=
  by
    intro a0 a1
    have u0 := yes (c512 h a1 ·)
    have u1 := (c433 h u0 ·)
    have u2 := (c508 h · a0)
    have u3 := (c425 h a0 u1 ·)
    have u4 := (c467 h · a1 u2)
    have u5 := yes (c463 h u4 ·)
    have u6 := (c3 h · u5)
    have u7 := (c7 h · u5)
    have u8 := (c11 h · u5)
    have u9 := (c15 h · u5)
    have u10 := (c21 h · u5)
    have u11 := (c151 h u5 ·)
    have u12 := yes (c412 h u5 ·)
    have u13 := (c440 h u5 ·)
    have u14 := (c387 h · u6 u7 u8 u9)
    have u15 := (c136 h · u7 u8 u9)
    have u16 := (c356 h · u8 u9)
    have u17 := yes (c370 h · u9 u10)
    have u18 := yes (c422 h u12 u3 ·)
    exact c511 h u18 u17 u15 u14 u16 u13 u11 a0

theorem c527 : E m 1 3 4 → ¬ W m 458 2 5 → E m 1 5 6 → E m 0 4 5 → ¬ W m 464 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c25 h a3 ·)
    have u1 := (c24 h a3 ·)
    have u2 := yes (c116 h · u1 u0)
    have u3 := yes (c119 h a2 · u2)
    have u4 := (c15 h · a3)
    have u5 := (c11 h · a3)
    have u6 := (c356 h · u5 u4)
    have u7 := (c7 h · a3)
    have u8 := (c136 h · u7 u5 u4)
    have u9 := (c3 h · a3)
    have u10 := (c387 h · u9 u7 u5 u4)
    have u11 := (c439 h a3 ·)
    have u12 := yes (c227 h a3 ·)
    have u13 := (c526 h · a4)
    have u14 := yes (c512 h a4 ·)
    have u15 := (c107 h u14 ·)
    have u16 := (c108 h u14 ·)
    have u17 := (c124 h · u15 u16)
    have u18 := yes (c460 h u14 ·)
    have u19 := yes (c331 h u14 ·)
    have u20 := (c242 h u14 ·)
    have u21 := (c445 h a0 · u11)
    have u22 := (c389 h a0 · u10)
    have u23 := (c138 h a0 · u8)
    have u24 := (c357 h a0 · u6)
    have u25 := (c454 h · u18 u21 a1)
    have u26 := (c510 h · u22 u23)
    have u27 := yes (c329 h · u19 u25 u13)
    have u28 := (c363 h u24 · u26)
    have u29 := yes (c323 h a2 u27 ·)
    have u30 := yes (c367 h u28 ·)
    have u31 := (c318 h · u29)
    have u32 := yes (c147 h u30 ·)
    have u33 := yes (c117 h · u31)
    have u34 := yes (c230 h · u31)
    have u35 := yes (c146 h u23 u32 · u26)
    have u36 := yes (c118 h a2 · u2 u33)
    have u37 := yes (c234 h a2 · u12 u34)
    have u38 := (c59 h u35 ·)
    have u39 := (c121 h · u17 u36 u3)
    have u40 := yes (c240 h u37 u20 u39 ·)
    have u41 := yes (c458 h a1 u18 u38 · u25 u13)
    exact c84 h u41 u40

theorem c528 : E m 1 5 6 → ¬ E m 1 4 5 → E m 0 4 5 → ¬ W m 464 2 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c152 h a2 ·)
    have u1 := yes (c157 h u0 ·)
    have u2 := (c25 h a2 ·)
    have u3 := (c24 h a2 ·)
    have u4 := yes (c116 h · u3 u2)
    have u5 := (c15 h · a2)
    have u6 := (c21 h · a2)
    have u7 := yes (c153 h · u5 u6)
    have u8 := (c440 h a2 ·)
    have u9 := yes (c227 h a2 ·)
    have u10 := (c526 h · a3)
    have u11 := yes (c512 h a3 ·)
    have u12 := (c107 h u11 ·)
    have u13 := (c108 h u11 ·)
    have u14 := (c124 h · u12 u13)
    have u15 := (c100 h · u11)
    have u16 := (c105 h · u11)
    have u17 := (c165 h · u15 u16)
    have u18 := yes (c460 h u11 ·)
    have u19 := yes (c331 h u11 ·)
    have u20 := (c242 h u11 ·)
    have u21 := (c47 h · a0)
    have u22 := (c50 h · a0)
    have u23 := (c54 h · a0)
    have u24 := yes (c119 h a0 · u4)
    have u25 := (c449 h u8 · u21 u22 u23 a1)
    have u26 := (c527 h · u25 a0 a2 a3)
    have u27 := yes (c155 h u7 · u26 u23)
    have u28 := (c159 h · u17 u27 u1)
    have u29 := yes (c329 h · u19 u28 u10)
    have u30 := yes (c323 h a0 u29 ·)
    have u31 := (c318 h · u30)
    have u32 := yes (c117 h · u31)
    have u33 := yes (c230 h · u31)
    have u34 := yes (c118 h a0 · u4 u32)
    have u35 := yes (c234 h a0 · u9 u33)
    have u36 := (c121 h · u14 u34 u24)
    have u37 := yes (c240 h u35 u20 u36 ·)
    have u38 := (c82 h · u37)
    have u39 := (c84 h · u37)
    exact c458 h u25 u18 u38 u39 u28 u10

theorem c529 : E m 1 1 5 → E m 2 5 6 → ¬ E m 1 5 6 → E m 0 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c251 h a3 ·)
    have u1 := yes (c207 h a3 ·)
    have u2 := (c48 h a0 ·)
    have u3 := (c49 h a0 ·)
    have u4 := yes (c217 h u1 · a2 u2)
    have u5 := yes (c257 h u0 · a2 u2 u3)
    exact c486 h a1 u5 u4

theorem c530 : E m 1 2 5 → E m 2 5 6 → ¬ E m 1 5 6 → E m 0 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c251 h a3 ·)
    have u1 := yes (c207 h a3 ·)
    have u2 := (c51 h a0 ·)
    have u3 := (c52 h a0 ·)
    have u4 := yes (c217 h u1 · a2 u2)
    have u5 := yes (c257 h u0 · a2 u2 u3)
    exact c486 h a1 u5 u4

theorem c531 : ¬ E m 1 4 5 → E m 0 4 5 → ¬ W m 464 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c440 h a1 ·)
    have u1 := yes (c412 h a1 ·)
    have u2 := yes (c251 h a1 ·)
    have u3 := yes (c207 h a1 ·)
    have u4 := (c526 h · a2)
    have u5 := yes (c512 h a2 ·)
    have u6 := yes (c460 h u5 ·)
    have u7 := (c433 h u5 ·)
    have u8 := (c528 h · a0 a1 a2)
    have u9 := yes (c422 h u1 · u8)
    have u10 := yes (c429 h u9 u7 ·)
    have u11 := (c81 h · u10)
    have u12 := (c83 h · u10)
    have u13 := (c86 h · u10)
    have u14 := yes (c458 h · u6 u11 u12 u13 u4)
    have u15 := (c529 h · u10 u8 a1)
    have u16 := (c530 h · u10 u8 a1)
    have u17 := yes (c449 h u0 u14 u15 u16 · a0)
    have u18 := (c55 h u17 ·)
    have u19 := (c56 h u17 ·)
    have u20 := yes (c217 h u3 · u8 u18)
    have u21 := yes (c257 h u2 · u8 u18 u19)
    exact c486 h u10 u21 u20

theorem c532 : E m 0 4 5 → ¬ W m 464 2 4 → False :=
  by
    intro a0 a1
    have u0 := yes (c512 h a1 ·)
    have u1 := (c433 h u0 ·)
    have u2 := yes (c207 h a0 ·)
    have u3 := yes (c251 h a0 ·)
    have u4 := yes (c412 h a0 ·)
    have u5 := yes (c531 h · a0 a1)
    have u6 := yes (c213 h u5 · u2)
    have u7 := yes (c254 h u5 · u3)
    have u8 := yes (c419 h u5 · u4)
    have u9 := (c486 h · u7 u6)
    exact c429 h u8 u1 u9

theorem c533 : E m 0 4 6 → ¬ W m 464 2 4 → False :=
  by
    intro a0 a1
    have u0 := (c532 h · a1)
    have u1 := yes (c463 h · u0)
    have u2 := yes (c467 h u1 a1 ·)
    have u3 := (c42 h · u2)
    have u4 := (c38 h · u2)
    have u5 := (c34 h · u2)
    have u6 := (c31 h · u2)
    have u7 := (c208 h a0 ·)
    have u8 := yes (c507 h a0 u2 ·)
    exact c503 h u8 u7 u3 u4 u5 u6 u0

theorem c534 : ¬ W m 464 2 4 → False :=
  by
    intro a0
    have u0 := yes (c512 h a0 ·)
    have u1 := (c100 h · u0)
    have u2 := (c105 h · u0)
    have u3 := (c433 h u0 ·)
    have u4 := (c532 h · a0)
    have u5 := yes (c463 h · u4)
    have u6 := yes (c467 h u5 a0 ·)
    have u7 := (c31 h · u6)
    have u8 := (c34 h · u6)
    have u9 := (c38 h · u6)
    have u10 := (c42 h · u6)
    have u11 := (c533 h · a0)
    have u12 := yes (c414 h · u4 u11)
    have u13 := yes (c418 h u6 · u12)
    have u14 := yes (c429 h u13 u3 ·)
    have u15 := (c86 h · u14)
    have u16 := yes (c494 h u1 u2 · u15 u6)
    have u17 := yes (c503 h u16 · u10 u9 u8 u7 u4)
    have u18 := (c209 h · u17)
    have u19 := yes (c212 h u6 · u17)
    have u20 := (c486 h u14 · u19)
    have u21 := (c253 h u6 u20 ·)
    have u22 := yes (c252 h u21 u4 u11 u18 ·)
    have u23 := (c6 h · u22)
    have u24 := (c10 h · u22)
    have u25 := (c14 h · u22)
    have u26 := (c18 h · u22)
    have u27 := (c387 h · u23 u24 u25 u26)
    have u28 := (c356 h · u25 u26)
    have u29 := (c391 h u27 · u7 u8 u9 u10)
    have u30 := (c360 h u28 · u9 u10)
    have u31 := (c396 h u16 · u29)
    have u32 := (c361 h u16 · u30)
    have u33 := (c400 h · u31)
    exact c367 h u32 u33

theorem c535 : ¬ W m 464 1 4 → False :=
  by
    intro a0
    have u0 := yes (c534 h ·)
    exact c468 h a0 u0

theorem c536 : ¬ W m 464 3 4 → False :=
  by
    intro a0
    have u0 := yes (c534 h ·)
    exact c525 h u0 a0

theorem c537 : E m 0 4 5 → False :=
  by
    intro a0
    have u0 := yes (c535 h ·)
    exact c462 h a0 u0

theorem c538 : W m 464 3 5 → False :=
  by
    intro a0
    have u0 := yes (c536 h ·)
    exact c474 h u0 a0

theorem c539 : ¬ E m 3 4 5 → False :=
  by
    intro a0
    have u0 := yes (c536 h ·)
    exact c473 h u0 a0

theorem c540 : ¬ W m 466 1 4 → False :=
  by
    intro a0
    have u0 := (c537 h ·)
    exact c168 h a0 u0

theorem c541 : W m 464 1 5 → False :=
  by
    intro a0
    have u0 := (c537 h ·)
    exact c464 h a0 u0

theorem c542 : E m 2 4 5 → False :=
  by
    intro a0
    have u0 := (c538 h ·)
    have u1 := yes (c534 h ·)
    exact c470 h a0 u0 u1

theorem c543 : E m 3 0 4 → False :=
  by
    intro a0
    have u0 := yes (c539 h ·)
    exact c97 h a0 u0

theorem c544 : E m 3 1 4 → False :=
  by
    intro a0
    have u0 := yes (c539 h ·)
    exact c98 h a0 u0

theorem c545 : E m 3 2 4 → False :=
  by
    intro a0
    have u0 := yes (c539 h ·)
    exact c99 h a0 u0

theorem c546 : E m 3 3 4 → False :=
  by
    intro a0
    have u0 := yes (c539 h ·)
    exact c100 h a0 u0

theorem c547 : E m 3 3 5 → False :=
  by
    intro a0
    have u0 := yes (c539 h ·)
    exact c105 h a0 u0

theorem c548 : E m 3 5 6 → False :=
  by
    intro a0
    have u0 := yes (c539 h ·)
    exact c107 h u0 a0

theorem c549 : W m 80 3 4 → False :=
  by
    intro a0
    have u0 := yes (c539 h ·)
    exact c130 h u0 a0

theorem c550 : ¬ W m 472 3 5 → False :=
  by
    intro a0
    have u0 := yes (c539 h ·)
    exact c164 h u0 a0

theorem c551 : ¬ W m 364 3 5 → False :=
  by
    intro a0
    have u0 := yes (c539 h ·)
    exact c206 h u0 a0

theorem c552 : W m 336 3 4 → False :=
  by
    intro a0
    have u0 := yes (c539 h ·)
    exact c241 h u0 a0

theorem c553 : ¬ W m 376 3 4 → False :=
  by
    intro a0
    have u0 := yes (c539 h ·)
    exact c330 h u0 a0

theorem c554 : W m 400 3 4 → False :=
  by
    intro a0
    have u0 := yes (c539 h ·)
    exact c432 h u0 a0

theorem c555 : E m 1 4 5 → False :=
  by
    intro a0
    have u0 := (c541 h ·)
    have u1 := yes (c534 h ·)
    exact c465 h a0 u1 u0

theorem c556 : ¬ W m 482 3 4 → False :=
  by
    intro a0
    have u0 := (c544 h ·)
    have u1 := (c545 h ·)
    have u2 := (c546 h ·)
    exact c201 h a0 u0 u1 u2

theorem c557 : ¬ W m 483 3 4 → False :=
  by
    intro a0
    have u0 := (c544 h ·)
    have u1 := (c543 h ·)
    have u2 := (c545 h ·)
    have u3 := (c546 h ·)
    exact c183 h a0 u1 u0 u2 u3

theorem c558 : W m 488 3 3 → False :=
  by
    intro a0
    have u0 := (c546 h ·)
    exact c114 h a0 u0

theorem c559 : W m 466 3 3 → False :=
  by
    intro a0
    have u0 := (c547 h ·)
    have u1 := (c546 h ·)
    exact c171 h a0 u1 u0

theorem c560 : ¬ W m 352 3 6 → False :=
  by
    intro a0
    have u0 := (c548 h ·)
    exact c125 h a0 u0

theorem c561 : ¬ E m 0 4 6 → ¬ E m 1 2 4 → E m 2 3 4 → ¬ E m 1 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c554 h ·)
    have u1 := (c552 h ·)
    have u2 := (c542 h ·)
    have u3 := (c555 h ·)
    have u4 := yes (c560 h ·)
    have u5 := yes (c551 h ·)
    have u6 := (c537 h ·)
    have u7 := (c79 h a2 ·)
    have u8 := (c78 h a2 ·)
    have u9 := (c239 h · u1 u2 u8 u7)
    have u10 := (c427 h · u0 u2 u8)
    have u11 := yes (c414 h · u6 a0)
    have u12 := yes (c421 h u11 u10 u3 ·)
    have u13 := (c32 h · u12)
    have u14 := (c35 h · u12)
    have u15 := (c58 h u12 ·)
    have u16 := yes (c503 h a2 · a3 a1 u14 u13 u6)
    have u17 := (c209 h · u16)
    have u18 := yes (c215 h u12 · u16)
    have u19 := yes (c229 h · u6 a0 u17)
    have u20 := (c232 h u12 u9 u19 ·)
    have u21 := yes (c230 h u20 ·)
    have u22 := (c115 h u21 ·)
    have u23 := (c202 h u21 ·)
    have u24 := (c120 h u22 · u15)
    have u25 := (c122 h · u4 u24)
    have u26 := yes (c123 h u24 u4 ·)
    have u27 := yes (c223 h u18 · u25)
    have u28 := yes (c205 h u26 u5 ·)
    have u29 := yes (c226 h u27 ·)
    have u30 := yes (c204 h u12 u28 · u23)
    have u31 := (c261 h u29 ·)
    have u32 := (c260 h u26 u31 ·)
    have u33 := (c255 h u12 u32 ·)
    have u34 := yes (c252 h u33 u6 a0 u17 ·)
    have u35 := (c14 h · u34)
    have u36 := (c18 h · u34)
    exact c203 h u30 u35 u36

theorem c562 : ¬ E m 1 2 4 → E m 2 3 4 → ¬ E m 1 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c552 h ·)
    have u1 := (c549 h ·)
    have u2 := (c542 h ·)
    have u3 := (c555 h ·)
    have u4 := (c537 h ·)
    have u5 := (c80 h a1 ·)
    have u6 := (c79 h a1 ·)
    have u7 := (c78 h a1 ·)
    have u8 := (c129 h · u1 u2 u7 u6 u5)
    have u9 := (c239 h · u0 u2 u7 u6)
    have u10 := yes (c561 h · a0 a1 a2)
    have u11 := yes (c126 h u10 ·)
    have u12 := yes (c127 h u10 ·)
    have u13 := (c208 h u10 ·)
    have u14 := yes (c228 h u10 ·)
    have u15 := (c128 h · u8 u11 u12)
    have u16 := yes (c235 h u14 u9 u3 u15 ·)
    have u17 := (c33 h · u16)
    have u18 := (c36 h · u16)
    exact c503 h a1 u13 a2 a0 u18 u17 u4

theorem c563 : E m 2 3 4 → ¬ E m 1 3 4 → False :=
  by
    intro a0 a1
    have u0 := (c554 h ·)
    have u1 := (c542 h ·)
    have u2 := (c552 h ·)
    have u3 := (c555 h ·)
    have u4 := (c537 h ·)
    have u5 := (c78 h a0 ·)
    have u6 := (c79 h a0 ·)
    have u7 := (c427 h · u0 u1 u5)
    have u8 := (c239 h · u2 u1 u5 u6)
    have u9 := yes (c562 h · a0 a1)
    have u10 := (c39 h u9 ·)
    have u11 := (c40 h u9 ·)
    have u12 := (c421 h · u7 u3 u10)
    have u13 := (c235 h · u8 u3 u10 u11)
    have u14 := yes (c414 h u12 u4 ·)
    exact c228 h u14 u13

theorem c564 : E m 1 2 4 → ¬ E m 1 3 4 → False :=
  by
    intro a0 a1
    have u0 := (c537 h ·)
    have u1 := (c558 h ·)
    have u2 := yes (c553 h ·)
    have u3 := (c555 h ·)
    have u4 := (c542 h ·)
    have u5 := (c554 h ·)
    have u6 := (c563 h · a1)
    have u7 := yes (c328 h · u2 u6)
    have u8 := yes (c325 h · u7 a1)
    have u9 := (c317 h · u8)
    have u10 := (c113 h · u1 u6)
    have u11 := (c112 h · u10 a1)
    have u12 := yes (c111 h u11 ·)
    have u13 := (c16 h u12 ·)
    have u14 := (c18 h u12 ·)
    have u15 := yes (c252 h · u0 u13 u9 u14)
    have u16 := yes (c414 h · u0 u13)
    have u17 := yes (c501 h u12 · u0)
    have u18 := (c39 h a0 ·)
    have u19 := (c40 h a0 ·)
    have u20 := (c41 h a0 ·)
    have u21 := yes (c421 h u16 · u3 u18)
    have u22 := yes (c216 h u17 · u3 u18 u19)
    have u23 := yes (c256 h u15 · u3 u18 u19 u20)
    have u24 := yes (c427 h u21 u5 u4 ·)
    have u25 := yes (c220 h u24 · u22)
    have u26 := yes (c258 h u24 · u23)
    have u27 := yes (c226 h u25 ·)
    exact c261 h u27 u26

theorem c565 : ¬ E m 1 4 6 → ¬ E m 1 3 4 → False :=
  by
    intro a0 a1
    have u0 := (c537 h ·)
    have u1 := (c558 h ·)
    have u2 := yes (c553 h ·)
    have u3 := (c542 h ·)
    have u4 := (c554 h ·)
    have u5 := yes (c556 h ·)
    have u6 := (c555 h ·)
    have u7 := (c564 h · a1)
    have u8 := (c563 h · a1)
    have u9 := yes (c328 h · u2 u8)
    have u10 := yes (c325 h · u9 a1)
    have u11 := (c317 h · u10)
    have u12 := (c113 h · u1 u8)
    have u13 := (c112 h · u12 a1)
    have u14 := yes (c111 h u13 ·)
    have u15 := (c16 h u14 ·)
    have u16 := (c18 h u14 ·)
    have u17 := yes (c252 h · u0 u15 u11 u16)
    have u18 := yes (c414 h · u0 u15)
    have u19 := yes (c501 h u14 · u0)
    have u20 := (c191 h u14 ·)
    have u21 := yes (c421 h u18 · u6 a0)
    have u22 := yes (c427 h u21 u4 u3 ·)
    have u23 := (c69 h · u22)
    have u24 := (c74 h · u22)
    have u25 := yes (c199 h · u5 u23 u24 u8)
    have u26 := yes (c197 h u20 u25 · u7 a1)
    have u27 := (c36 h u26 ·)
    have u28 := (c37 h u26 ·)
    have u29 := yes (c216 h u19 · u6 a0 u27)
    have u30 := yes (c256 h u17 · u6 a0 u27 u28)
    have u31 := yes (c220 h u22 · u29)
    have u32 := yes (c258 h u22 · u30)
    have u33 := yes (c226 h u31 ·)
    exact c261 h u33 u32

theorem c566 : ¬ E m 1 3 4 → False :=
  by
    intro a0
    have u0 := yes (c553 h ·)
    have u1 := (c558 h ·)
    have u2 := (c537 h ·)
    have u3 := (c542 h ·)
    have u4 := (c552 h ·)
    have u5 := yes (c557 h ·)
    have u6 := (c563 h · a0)
    have u7 := yes (c328 h · u0 u6)
    have u8 := (c113 h · u1 u6)
    have u9 := yes (c325 h · u7 a0)
    have u10 := (c112 h · u8 a0)
    have u11 := (c317 h · u9)
    have u12 := yes (c111 h u10 ·)
    have u13 := (c16 h u12 ·)
    have u14 := (c177 h u12 ·)
    have u15 := yes (c229 h · u2 u13 u11)
    have u16 := yes (c565 h · a0)
    have u17 := yes (c322 h u16 u7 ·)
    have u18 := (c518 h u16 · u14 a0)
    have u19 := yes (c233 h u16 · u15)
    have u20 := (c318 h · u17)
    have u21 := yes (c230 h · u20)
    have u22 := yes (c232 h u16 · u15 u21)
    have u23 := (c237 h · u4 u22 u19)
    have u24 := yes (c239 h u22 u4 u3 u23 ·)
    have u25 := (c67 h · u24)
    have u26 := (c70 h · u24)
    have u27 := (c75 h · u24)
    exact c181 h u18 u5 u25 u26 u27 u6

theorem c567 : E m 1 3 5 → False :=
  by
    intro a0
    have u0 := yes (c566 h ·)
    exact c30 h u0 a0

theorem c568 : E m 1 4 6 → False :=
  by
    intro a0
    have u0 := yes (c566 h ·)
    exact c43 h u0 a0

theorem c569 : E m 1 4 7 → False :=
  by
    intro a0
    have u0 := yes (c566 h ·)
    exact c44 h u0 a0

theorem c570 : E m 1 4 8 → False :=
  by
    intro a0
    have u0 := yes (c566 h ·)
    exact c45 h u0 a0

theorem c571 : E m 0 4 8 → E m 2 4 6 → False :=
  by
    intro a0 a1
    have u0 := yes (c556 h ·)
    have u1 := yes (c557 h ·)
    have u2 := yes (c540 h ·)
    have u3 := yes (c566 h ·)
    have u4 := (c559 h ·)
    have u5 := (c69 h · a1)
    have u6 := (c66 h · a1)
    have u7 := (c78 h · a1)
    have u8 := (c74 h · a1)
    have u9 := yes (c181 h · u1 u6 u5 u8 u7)
    have u10 := yes (c199 h · u0 u5 u8 u7)
    have u11 := (c6 h · a0)
    have u12 := (c10 h · a0)
    have u13 := (c14 h · a0)
    have u14 := (c18 h · a0)
    have u15 := (c387 h · u11 u12 u13 u14)
    have u16 := (c178 h · u11 u12 u13 u14)
    have u17 := (c356 h · u13 u14)
    have u18 := (c136 h · u12 u13 u14)
    have u19 := (c193 h · u12 u13 u14)
    have u20 := (c389 h u3 · u15)
    have u21 := yes (c179 h u3 u9 · u16)
    have u22 := (c357 h u3 · u17)
    have u23 := (c138 h u3 · u18)
    have u24 := yes (c195 h u3 u10 · u19)
    have u25 := (c510 h · u20 u23)
    have u26 := (c174 h · u21)
    have u27 := (c363 h u22 · u25)
    have u28 := yes (c192 h u24 · u26)
    have u29 := yes (c367 h u27 ·)
    have u30 := yes (c167 h u28 ·)
    have u31 := yes (c147 h u29 ·)
    have u32 := yes (c169 h u3 · u30 u2)
    have u33 := yes (c146 h u23 u31 · u25)
    exact c170 h u33 u4 u32

theorem c572 : E m 0 4 7 → E m 2 4 6 → False :=
  by
    intro a0 a1
    have u0 := yes (c556 h ·)
    have u1 := yes (c557 h ·)
    have u2 := yes (c540 h ·)
    have u3 := yes (c566 h ·)
    have u4 := (c559 h ·)
    have u5 := (c69 h · a1)
    have u6 := (c66 h · a1)
    have u7 := (c78 h · a1)
    have u8 := (c74 h · a1)
    have u9 := yes (c181 h · u1 u6 u5 u8 u7)
    have u10 := yes (c199 h · u0 u5 u8 u7)
    have u11 := (c5 h · a0)
    have u12 := (c9 h · a0)
    have u13 := (c13 h · a0)
    have u14 := (c17 h · a0)
    have u15 := (c387 h · u11 u12 u13 u14)
    have u16 := (c178 h · u11 u12 u13 u14)
    have u17 := (c356 h · u13 u14)
    have u18 := (c136 h · u12 u13 u14)
    have u19 := (c193 h · u12 u13 u14)
    have u20 := (c389 h u3 · u15)
    have u21 := yes (c179 h u3 u9 · u16)
    have u22 := (c357 h u3 · u17)
    have u23 := (c138 h u3 · u18)
    have u24 := yes (c195 h u3 u10 · u19)
    have u25 := (c510 h · u20 u23)
    have u26 := (c174 h · u21)
    have u27 := (c363 h u22 · u25)
    have u28 := yes (c192 h u24 · u26)
    have u29 := yes (c367 h u27 ·)
    have u30 := yes (c167 h u28 ·)
    have u31 := yes (c147 h u29 ·)
    have u32 := yes (c169 h u3 · u30 u2)
    have u33 := yes (c146 h u23 u31 · u25)
    exact c170 h u33 u4 u32

theorem c573 : W m 400 1 4 → False :=
  by
    intro a0
    have u0 := (c542 h ·)
    have u1 := (c554 h ·)
    have u2 := (c537 h ·)
    have u3 := (c569 h ·)
    have u4 := (c568 h ·)
    have u5 := (c555 h ·)
    have u6 := (c570 h ·)
    have u7 := (c413 h · a0)
    have u8 := yes (c421 h a0 · u5 u4)
    have u9 := yes (c427 h u8 u1 u0 ·)
    have u10 := (c571 h · u9)
    have u11 := (c572 h · u9)
    have u12 := yes (c210 h · u2 u7 u11)
    have u13 := yes (c252 h · u2 u7 u11 u10)
    have u14 := yes (c216 h u12 · u5 u4 u3)
    have u15 := yes (c256 h u13 · u5 u4 u3 u6)
    have u16 := yes (c220 h u9 · u14)
    have u17 := yes (c258 h u9 · u15)
    have u18 := yes (c226 h u16 ·)
    exact c261 h u18 u17

theorem c574 : ¬ E m 0 4 6 → False :=
  by
    intro a0
    have u0 := (c573 h ·)
    have u1 := (c537 h ·)
    exact c414 h u0 u1 a0

theorem c575 : E m 0 0 4 → False :=
  by
    intro a0
    have u0 := yes (c574 h ·)
    exact c4 h a0 u0

theorem c576 : E m 0 1 4 → False :=
  by
    intro a0
    have u0 := yes (c574 h ·)
    exact c8 h a0 u0

theorem c577 : E m 0 2 4 → False :=
  by
    intro a0
    have u0 := yes (c574 h ·)
    exact c12 h a0 u0

theorem c578 : E m 0 3 4 → False :=
  by
    intro a0
    have u0 := yes (c574 h ·)
    exact c16 h a0 u0

theorem c579 : ¬ W m 376 1 4 → False :=
  by
    intro a0
    have u0 := yes (c574 h ·)
    exact c316 h u0 a0

theorem c580 : W m 495 1 4 → False :=
  by
    intro a0
    have u0 := (c575 h ·)
    have u1 := (c578 h ·)
    have u2 := (c577 h ·)
    have u3 := (c576 h ·)
    exact c387 h a0 u0 u3 u2 u1

theorem c581 : W m 492 1 4 → False :=
  by
    intro a0
    have u0 := (c577 h ·)
    have u1 := (c578 h ·)
    exact c356 h a0 u0 u1

theorem c582 : W m 494 1 4 → False :=
  by
    intro a0
    have u0 := (c577 h ·)
    have u1 := (c576 h ·)
    have u2 := (c578 h ·)
    exact c136 h a0 u1 u0 u2

theorem c583 : W m 495 2 3 → False :=
  by
    intro a0
    have u0 := (c580 h ·)
    have u1 := yes (c566 h ·)
    exact c389 h u1 a0 u0

theorem c584 : W m 492 2 3 → False :=
  by
    intro a0
    have u0 := (c581 h ·)
    have u1 := yes (c566 h ·)
    exact c357 h u1 a0 u0

theorem c585 : W m 494 2 3 → False :=
  by
    intro a0
    have u0 := (c582 h ·)
    have u1 := yes (c566 h ·)
    exact c138 h u1 a0 u0

theorem c586 : E m 2 2 3 → False :=
  by
    intro a0
    have u0 := (c583 h ·)
    have u1 := (c585 h ·)
    exact c510 h a0 u0 u1

theorem c587 : W m 492 3 3 → False :=
  by
    intro a0
    have u0 := (c586 h ·)
    have u1 := (c584 h ·)
    exact c363 h u1 a0 u0

theorem c588 : ¬ E m 3 2 3 → False :=
  by
    intro a0
    have u0 := (c587 h ·)
    exact c367 h u0 a0

theorem c589 : E m 3 3 6 → False :=
  by
    intro a0
    have u0 := yes (c588 h ·)
    exact c94 h u0 a0

theorem c590 : E m 3 3 7 → False :=
  by
    intro a0
    have u0 := yes (c588 h ·)
    exact c95 h u0 a0

theorem c591 : ¬ W m 494 3 3 → False :=
  by
    intro a0
    have u0 := yes (c588 h ·)
    exact c147 h u0 a0

theorem c592 : W m 376 3 3 → False :=
  by
    intro a0
    have u0 := (c590 h ·)
    have u1 := (c547 h ·)
    have u2 := (c546 h ·)
    have u3 := (c589 h ·)
    exact c332 h a0 u2 u1 u3 u0

theorem c593 : E m 2 3 4 → False :=
  by
    intro a0
    have u0 := yes (c591 h ·)
    have u1 := (c585 h ·)
    exact c144 h a0 u0 u1

theorem c594 : ¬ E m 2 1 3 → False :=
  by
    intro a0
    have u0 := yes (c591 h ·)
    have u1 := (c585 h ·)
    have u2 := (c586 h ·)
    exact c146 h u1 u0 a0 u2

theorem c595 : E m 2 3 5 → False :=
  by
    intro a0
    have u0 := yes (c594 h ·)
    exact c60 h u0 a0

theorem c596 : E m 2 3 6 → False :=
  by
    intro a0
    have u0 := yes (c594 h ·)
    exact c61 h u0 a0

theorem c597 : E m 2 3 7 → False :=
  by
    intro a0
    have u0 := yes (c594 h ·)
    exact c62 h u0 a0

theorem c598 : ¬ W m 472 2 5 → False :=
  by
    intro a0
    have u0 := (c595 h ·)
    have u1 := (c542 h ·)
    have u2 := yes (c550 h ·)
    exact c163 h a0 u2 u0 u1

theorem c599 : W m 376 2 3 → False :=
  by
    intro a0
    have u0 := (c595 h ·)
    have u1 := (c593 h ·)
    have u2 := (c592 h ·)
    have u3 := (c596 h ·)
    have u4 := (c597 h ·)
    exact c327 h a0 u2 u1 u0 u3 u4

theorem c600 : ¬ W m 472 1 5 → False :=
  by
    intro a0
    have u0 := yes (c598 h ·)
    have u1 := (c555 h ·)
    have u2 := (c567 h ·)
    exact c158 h a0 u0 u2 u1

theorem c601 : W m 376 1 3 → False :=
  by
    intro a0
    have u0 := (c599 h ·)
    have u1 := yes (c566 h ·)
    have u2 := yes (c579 h ·)
    exact c320 h u1 u0 a0 u2

theorem c602 : ¬ E m 0 3 5 → False :=
  by
    intro a0
    have u0 := yes (c600 h ·)
    have u1 := (c537 h ·)
    exact c154 h u0 a0 u1

theorem c603 : False :=
  by
    have u0 := yes (c602 h ·)
    have u1 := (c601 h ·)
    exact c313 h u0 u1

end DepthNineCase15

theorem Bounds.d9_prefix_15 : Bounds.d9_prefix_15.Statement := fun _ => DepthNineCase15.c603
