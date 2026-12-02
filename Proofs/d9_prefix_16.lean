import Bounds.DepthNineStatements
open NinePrefix
namespace DepthNineCase16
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

private theorem finalYes {m : Layers} (h : (CompletesAt 16) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 16 x = r) (hi : i < 9) (one : outputOne x i) : W m r 4 i := by
  subst r
  exact (h x hx i hi).mpr one

private theorem finalNo {m : Layers} (h : (CompletesAt 16) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 16 x = r) (hi : i < 9) (zero : ¬ outputOne x i) : ¬ W m r 4 i := by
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
private theorem f0 (h : (CompletesAt 16) m) : ¬ W m 392 4 5 :=
  finalNo h (x := 41) (by decide) (by decide) (by decide) (by decide)

private theorem f1 (h : (CompletesAt 16) m) : ¬ W m 408 4 4 :=
  finalNo h (x := 57) (by decide) (by decide) (by decide) (by decide)

private theorem f2 (h : (CompletesAt 16) m) : W m 408 4 5 :=
  finalYes h (x := 57) (by decide) (by decide) (by decide) (by decide)

private theorem f3 (h : (CompletesAt 16) m) : ¬ W m 440 4 3 :=
  finalNo h (x := 59) (by decide) (by decide) (by decide) (by decide)

private theorem f4 (h : (CompletesAt 16) m) : ¬ W m 264 4 6 :=
  finalNo h (x := 68) (by decide) (by decide) (by decide) (by decide)

private theorem f5 (h : (CompletesAt 16) m) : ¬ W m 428 4 3 :=
  finalNo h (x := 110) (by decide) (by decide) (by decide) (by decide)

private theorem f6 (h : (CompletesAt 16) m) : W m 428 4 4 :=
  finalYes h (x := 110) (by decide) (by decide) (by decide) (by decide)

private theorem f7 (h : (CompletesAt 16) m) : ¬ W m 464 4 4 :=
  finalNo h (x := 23) (by decide) (by decide) (by decide) (by decide)

private theorem f8 (h : (CompletesAt 16) m) : ¬ W m 280 4 4 :=
  finalNo h (x := 84) (by decide) (by decide) (by decide) (by decide)

private theorem f9 (h : (CompletesAt 16) m) : ¬ W m 280 4 5 :=
  finalNo h (x := 84) (by decide) (by decide) (by decide) (by decide)

private theorem f10 (h : (CompletesAt 16) m) : ¬ W m 462 4 2 :=
  finalNo h (x := 365) (by decide) (by decide) (by decide) (by decide)

private theorem f11 (h : (CompletesAt 16) m) : W m 462 4 3 :=
  finalYes h (x := 365) (by decide) (by decide) (by decide) (by decide)

private theorem f12 (h : (CompletesAt 16) m) : ¬ W m 498 4 2 :=
  finalNo h (x := 159) (by decide) (by decide) (by decide) (by decide)

private theorem f13 (h : (CompletesAt 16) m) : W m 494 4 2 :=
  finalYes h (x := 239) (by decide) (by decide) (by decide) (by decide)

private theorem f14 (h : (CompletesAt 16) m) : W m 494 4 3 :=
  finalYes h (x := 239) (by decide) (by decide) (by decide) (by decide)

private theorem f15 (h : (CompletesAt 16) m) : ¬ W m 400 4 5 :=
  finalNo h (x := 19) (by decide) (by decide) (by decide) (by decide)

private theorem f16 (h : (CompletesAt 16) m) : W m 491 4 2 :=
  finalYes h (x := 431) (by decide) (by decide) (by decide) (by decide)

private theorem f17 (h : (CompletesAt 16) m) : ¬ W m 344 4 4 :=
  finalNo h (x := 85) (by decide) (by decide) (by decide) (by decide)

private theorem f18 (h : (CompletesAt 16) m) : ¬ W m 450 4 4 :=
  finalNo h (x := 135) (by decide) (by decide) (by decide) (by decide)

private theorem f19 (h : (CompletesAt 16) m) : ¬ W m 450 4 3 :=
  finalNo h (x := 135) (by decide) (by decide) (by decide) (by decide)

private theorem f20 (h : (CompletesAt 16) m) : ¬ W m 168 4 4 :=
  finalNo h (x := 42) (by decide) (by decide) (by decide) (by decide)

private theorem f21 (h : (CompletesAt 16) m) : ¬ W m 168 4 5 :=
  finalNo h (x := 42) (by decide) (by decide) (by decide) (by decide)

private theorem f22 (h : (CompletesAt 16) m) : W m 476 4 3 :=
  finalYes h (x := 125) (by decide) (by decide) (by decide) (by decide)

private theorem f23 (h : (CompletesAt 16) m) : ¬ W m 16 4 7 :=
  finalNo h (x := 16) (by decide) (by decide) (by decide) (by decide)

private theorem f24 (h : (CompletesAt 16) m) : ¬ W m 272 4 6 :=
  finalNo h (x := 17) (by decide) (by decide) (by decide) (by decide)

private theorem f25 (h : (CompletesAt 16) m) : W m 460 4 4 :=
  finalYes h (x := 109) (by decide) (by decide) (by decide) (by decide)

private theorem f26 (h : (CompletesAt 16) m) : ¬ W m 424 4 4 :=
  finalNo h (x := 43) (by decide) (by decide) (by decide) (by decide)

private theorem f27 (h : (CompletesAt 16) m) : W m 424 4 5 :=
  finalYes h (x := 43) (by decide) (by decide) (by decide) (by decide)

private theorem f28 (h : (CompletesAt 16) m) : ¬ W m 416 4 5 :=
  finalNo h (x := 11) (by decide) (by decide) (by decide) (by decide)

private theorem f29 (h : (CompletesAt 16) m) : ¬ W m 412 4 3 :=
  finalNo h (x := 124) (by decide) (by decide) (by decide) (by decide)

private theorem f30 (h : (CompletesAt 16) m) : W m 412 4 4 :=
  finalYes h (x := 124) (by decide) (by decide) (by decide) (by decide)

private theorem f31 (h : (CompletesAt 16) m) : ¬ W m 184 4 4 :=
  finalNo h (x := 58) (by decide) (by decide) (by decide) (by decide)

private theorem f32 (h : (CompletesAt 16) m) : W m 499 4 2 :=
  finalYes h (x := 415) (by decide) (by decide) (by decide) (by decide)

private theorem f33 (h : (CompletesAt 16) m) : ¬ W m 144 4 6 :=
  finalNo h (x := 18) (by decide) (by decide) (by decide) (by decide)

private theorem f34 (h : (CompletesAt 16) m) : ¬ W m 456 4 4 :=
  finalNo h (x := 45) (by decide) (by decide) (by decide) (by decide)

private theorem f35 (h : (CompletesAt 16) m) : W m 456 4 5 :=
  finalYes h (x := 45) (by decide) (by decide) (by decide) (by decide)

private theorem f36 (h : (CompletesAt 16) m) : W m 474 4 3 :=
  finalYes h (x := 215) (by decide) (by decide) (by decide) (by decide)

private theorem f37 (h : (CompletesAt 16) m) : ¬ W m 176 4 5 :=
  finalNo h (x := 26) (by decide) (by decide) (by decide) (by decide)

private theorem f38 (h : (CompletesAt 16) m) : W m 490 4 3 :=
  finalYes h (x := 175) (by decide) (by decide) (by decide) (by decide)

private theorem f39 (h : (CompletesAt 16) m) : W m 492 4 3 :=
  finalYes h (x := 111) (by decide) (by decide) (by decide) (by decide)

private theorem f40 (h : (CompletesAt 16) m) : ¬ W m 432 4 4 :=
  finalNo h (x := 27) (by decide) (by decide) (by decide) (by decide)

private theorem f41 (h : (CompletesAt 16) m) : W m 432 4 5 :=
  finalYes h (x := 27) (by decide) (by decide) (by decide) (by decide)

private theorem f42 (h : (CompletesAt 16) m) : ¬ W m 482 4 3 :=
  finalNo h (x := 143) (by decide) (by decide) (by decide) (by decide)

private theorem f43 (h : (CompletesAt 16) m) : W m 478 4 3 :=
  finalYes h (x := 381) (by decide) (by decide) (by decide) (by decide)

private theorem f44 (h : (CompletesAt 16) m) : W m 478 4 2 :=
  finalYes h (x := 381) (by decide) (by decide) (by decide) (by decide)

private theorem f45 (h : (CompletesAt 16) m) : ¬ W m 488 4 3 :=
  finalNo h (x := 47) (by decide) (by decide) (by decide) (by decide)

private theorem f46 (h : (CompletesAt 16) m) : W m 444 4 3 :=
  finalYes h (x := 126) (by decide) (by decide) (by decide) (by decide)

private theorem f47 (h : (CompletesAt 16) m) : W m 483 4 3 :=
  finalYes h (x := 399) (by decide) (by decide) (by decide) (by decide)

private theorem f48 (h : (CompletesAt 16) m) : ¬ W m 160 4 6 :=
  finalNo h (x := 10) (by decide) (by decide) (by decide) (by decide)

private theorem f49 (h : (CompletesAt 16) m) : W m 495 4 1 :=
  finalYes h (x := 495) (by decide) (by decide) (by decide) (by decide)

private theorem f50 (h : (CompletesAt 16) m) : W m 466 4 4 :=
  finalYes h (x := 151) (by decide) (by decide) (by decide) (by decide)

private theorem f51 (h : (CompletesAt 16) m) : ¬ W m 466 4 3 :=
  finalNo h (x := 151) (by decide) (by decide) (by decide) (by decide)

private theorem f52 (h : (CompletesAt 16) m) : ¬ W m 410 4 3 :=
  finalNo h (x := 214) (by decide) (by decide) (by decide) (by decide)

private theorem f53 (h : (CompletesAt 16) m) : W m 410 4 4 :=
  finalYes h (x := 214) (by decide) (by decide) (by decide) (by decide)

private theorem f54 (h : (CompletesAt 16) m) : ¬ W m 472 4 3 :=
  finalNo h (x := 61) (by decide) (by decide) (by decide) (by decide)

private theorem f55 (h : (CompletesAt 16) m) : W m 472 4 4 :=
  finalYes h (x := 61) (by decide) (by decide) (by decide) (by decide)

private theorem b0 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 6) (a6 : ¬ E m t 5 6) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b1 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 6) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b2 {t : Nat} (lim : 3 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a3 : ¬ E m t 3 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h3 : m.partner t 6 ≠ 3 := fun v => a3 ((show E m t 6 3 from (edge m (by decide : 6 < 9)).mpr v))
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b3 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 6) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b4 {t : Nat} (lim : 3 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b5 {t : Nat} (lim : 2 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b6 {t : Nat} (lim : 2 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b7 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 5) (a5 : ¬ E m t 4 5) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b8 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 7) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b9 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 7) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) (a7 : ¬ E m t 3 7) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  have h7 : m.partner t 3 ≠ 7 := fun v => a7 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b10 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 7) (a6 : ¬ E m t 5 6) (a7 : ¬ E m t 5 7) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  have h7 : m.partner t 5 ≠ 7 := fun v => a7 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b11 {t : Nat} (lim : 1 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b12 {t : Nat} (lim : 1 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a1 : ¬ E m t 1 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h1 : m.partner t 5 ≠ 1 := fun v => a1 ((show E m t 5 1 from (edge m (by decide : 5 < 9)).mpr v))
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b13 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 5) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) (a5 : ¬ E m t 1 5) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  have h5 : m.partner t 1 ≠ 5 := fun v => a5 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b14 {t : Nat} (lim : 1 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a1 : ¬ E m t 1 2) : False := by
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b15 {t : Nat} (lim : 1 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b16 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 3) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b17 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 3) (a3 : ¬ E m t 2 3) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b18 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 4) (a4 : ¬ E m t 3 4) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b19 {t : Nat} (lim : 0 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a0 : ¬ E m t 0 2) (a1 : ¬ E m t 1 2) : False := by
  have h0 : m.partner t 2 ≠ 0 := fun v => a0 ((show E m t 2 0 from (edge m (by decide : 2 < 9)).mpr v))
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b20 {t : Nat} (lim : 0 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a0 : ¬ E m t 0 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h0 : m.partner t 4 ≠ 0 := fun v => a0 ((show E m t 4 0 from (edge m (by decide : 4 < 9)).mpr v))
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b21 {t : Nat} (lim : 0 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a0 : ¬ E m t 0 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h0 : m.partner t 3 ≠ 0 := fun v => a0 ((show E m t 3 0 from (edge m (by decide : 3 < 9)).mpr v))
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b22 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 5) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b23 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 8) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) (a7 : ¬ E m t 3 7) (a8 : ¬ E m t 3 8) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  have h7 : m.partner t 3 ≠ 7 := fun v => a7 ((edge m (by decide : 3 < 9)).mpr v)
  have h8 : m.partner t 3 ≠ 8 := fun v => a8 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b24 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 8) (a6 : ¬ E m t 5 6) (a7 : ¬ E m t 5 7) (a8 : ¬ E m t 5 8) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  have h7 : m.partner t 5 ≠ 7 := fun v => a7 ((edge m (by decide : 5 < 9)).mpr v)
  have h8 : m.partner t 5 ≠ 8 := fun v => a8 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b25 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 8) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) (a8 : ¬ E m t 4 8) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  have h8 : m.partner t 4 ≠ 8 := fun v => a8 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b26 {t : Nat} (lim : 2 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a2 : ¬ E m t 2 3) : False := by
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b27 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 7) (a7 : ¬ E m t 6 7) : False := by
  have h7 : m.partner t 6 ≠ 7 := fun v => a7 ((edge m (by decide : 6 < 9)).mpr v)
  omega

private theorem b28 {t : Nat} (lim : 3 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a3 : ¬ E m t 3 4) : False := by
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b29 {t : Nat} (lim : 3 ≤ m.partner t 3 ∧ m.partner t 3 < 3) : False := by
  omega

private theorem b30 {t : Nat} (lim : 4 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b31 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 4) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b32 {t : Nat} (lim : 4 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a4 : ¬ E m t 4 5) : False := by
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b33 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 5) : False := by
  omega

variable (h : (CompletesAt 16) m)
include h

theorem c0 : E m 0 1 3 → E m 0 1 5 → False :=
  fun a0 a1 => X 1 3 5 0 lt19 (by decide) a0 a1

theorem c1 : E m 0 1 4 → E m 0 1 5 → False :=
  fun a0 a1 => X 1 4 5 0 lt19 (by decide) a0 a1

theorem c2 : E m 0 0 2 → E m 0 2 5 → False :=
  fun a0 a1 => X 2 0 5 0 lt29 (by decide) a0 a1

theorem c3 : E m 0 1 2 → E m 0 2 5 → False :=
  fun a0 a1 => X 2 1 5 0 lt29 (by decide) a0 a1

theorem c4 : E m 0 2 4 → E m 0 2 5 → False :=
  fun a0 a1 => X 2 4 5 0 lt29 (by decide) a0 a1

theorem c5 : E m 0 0 3 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 0 5 0 lt39 (by decide) a0 a1

theorem c6 : E m 0 0 3 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 0 6 0 lt39 (by decide) a0 a1

theorem c7 : E m 0 0 3 → E m 0 3 7 → False :=
  fun a0 a1 => X 3 0 7 0 lt39 (by decide) a0 a1

theorem c8 : E m 0 0 3 → E m 0 3 8 → False :=
  fun a0 a1 => X 3 0 8 0 lt39 (by decide) a0 a1

theorem c9 : E m 0 1 3 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 1 5 0 lt39 (by decide) a0 a1

theorem c10 : E m 0 1 3 → E m 0 3 8 → False :=
  fun a0 a1 => X 3 1 8 0 lt39 (by decide) a0 a1

theorem c11 : E m 0 2 3 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 2 5 0 lt39 (by decide) a0 a1

theorem c12 : E m 0 3 4 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 4 5 0 lt39 (by decide) a0 a1

theorem c13 : E m 0 3 5 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 5 6 0 lt39 (by decide) a0 a1

theorem c14 : E m 0 0 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 0 5 0 lt49 (by decide) a0 a1

theorem c15 : E m 0 0 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 0 6 0 lt49 (by decide) a0 a1

theorem c16 : E m 0 0 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 0 7 0 lt49 (by decide) a0 a1

theorem c17 : E m 0 1 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 1 5 0 lt49 (by decide) a0 a1

theorem c18 : E m 0 1 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 1 6 0 lt49 (by decide) a0 a1

theorem c19 : E m 0 1 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 1 7 0 lt49 (by decide) a0 a1

theorem c20 : E m 0 1 4 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 1 8 0 lt49 (by decide) a0 a1

theorem c21 : E m 0 2 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 2 5 0 lt49 (by decide) a0 a1

theorem c22 : E m 0 2 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 2 6 0 lt49 (by decide) a0 a1

theorem c23 : E m 0 2 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 2 7 0 lt49 (by decide) a0 a1

theorem c24 : E m 0 2 4 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 2 8 0 lt49 (by decide) a0 a1

theorem c25 : E m 0 3 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 3 5 0 lt49 (by decide) a0 a1

theorem c26 : E m 0 4 5 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 5 6 0 lt49 (by decide) a0 a1

theorem c27 : E m 0 1 5 → E m 0 3 5 → False :=
  fun a0 a1 => X 5 1 3 0 lt59 (by decide) a0 a1

theorem c28 : E m 0 1 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 1 6 0 lt59 (by decide) a0 a1

theorem c29 : E m 0 1 5 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 1 7 0 lt59 (by decide) a0 a1

theorem c30 : E m 0 1 5 → E m 0 5 8 → False :=
  fun a0 a1 => X 5 1 8 0 lt59 (by decide) a0 a1

theorem c31 : E m 0 2 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 2 6 0 lt59 (by decide) a0 a1

theorem c32 : E m 0 2 5 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 2 7 0 lt59 (by decide) a0 a1

theorem c33 : E m 0 2 5 → E m 0 5 8 → False :=
  fun a0 a1 => X 5 2 8 0 lt59 (by decide) a0 a1

theorem c34 : E m 0 3 5 → E m 0 4 5 → False :=
  fun a0 a1 => X 5 3 4 0 lt59 (by decide) a0 a1

theorem c35 : E m 0 3 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 3 6 0 lt59 (by decide) a0 a1

theorem c36 : E m 0 4 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 4 6 0 lt59 (by decide) a0 a1

theorem c37 : E m 1 1 2 → E m 1 1 4 → False :=
  fun a0 a1 => X 1 2 4 1 lt19 (by decide) a0 a1

theorem c38 : E m 1 1 2 → E m 1 2 4 → False :=
  fun a0 a1 => X 2 1 4 1 lt29 (by decide) a0 a1

theorem c39 : E m 1 0 3 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 0 5 1 lt39 (by decide) a0 a1

theorem c40 : E m 1 0 3 → E m 1 3 6 → False :=
  fun a0 a1 => X 3 0 6 1 lt39 (by decide) a0 a1

theorem c41 : E m 1 1 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 1 4 1 lt39 (by decide) a0 a1

theorem c42 : E m 1 1 3 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 1 5 1 lt39 (by decide) a0 a1

theorem c43 : E m 1 1 3 → E m 1 3 6 → False :=
  fun a0 a1 => X 3 1 6 1 lt39 (by decide) a0 a1

theorem c44 : E m 1 1 3 → E m 1 3 7 → False :=
  fun a0 a1 => X 3 1 7 1 lt39 (by decide) a0 a1

theorem c45 : E m 1 1 3 → E m 1 3 8 → False :=
  fun a0 a1 => X 3 1 8 1 lt39 (by decide) a0 a1

theorem c46 : E m 1 2 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 2 4 1 lt39 (by decide) a0 a1

theorem c47 : E m 1 2 3 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 2 5 1 lt39 (by decide) a0 a1

theorem c48 : E m 1 2 3 → E m 1 3 6 → False :=
  fun a0 a1 => X 3 2 6 1 lt39 (by decide) a0 a1

theorem c49 : E m 1 2 3 → E m 1 3 7 → False :=
  fun a0 a1 => X 3 2 7 1 lt39 (by decide) a0 a1

theorem c50 : E m 1 2 3 → E m 1 3 8 → False :=
  fun a0 a1 => X 3 2 8 1 lt39 (by decide) a0 a1

theorem c51 : E m 1 3 4 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 4 5 1 lt39 (by decide) a0 a1

theorem c52 : E m 1 0 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 0 5 1 lt49 (by decide) a0 a1

theorem c53 : E m 1 1 4 → E m 1 2 4 → False :=
  fun a0 a1 => X 4 1 2 1 lt49 (by decide) a0 a1

theorem c54 : E m 1 1 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 1 5 1 lt49 (by decide) a0 a1

theorem c55 : E m 1 1 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 1 6 1 lt49 (by decide) a0 a1

theorem c56 : E m 1 1 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 1 7 1 lt49 (by decide) a0 a1

theorem c57 : E m 1 1 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 1 8 1 lt49 (by decide) a0 a1

theorem c58 : E m 1 2 4 → E m 1 3 4 → False :=
  fun a0 a1 => X 4 2 3 1 lt49 (by decide) a0 a1

theorem c59 : E m 1 2 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 2 5 1 lt49 (by decide) a0 a1

theorem c60 : E m 1 2 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 2 6 1 lt49 (by decide) a0 a1

theorem c61 : E m 1 2 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 2 7 1 lt49 (by decide) a0 a1

theorem c62 : E m 1 2 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 2 8 1 lt49 (by decide) a0 a1

theorem c63 : E m 1 3 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 3 5 1 lt49 (by decide) a0 a1

theorem c64 : E m 1 3 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 3 6 1 lt49 (by decide) a0 a1

theorem c65 : E m 1 3 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 3 7 1 lt49 (by decide) a0 a1

theorem c66 : E m 1 3 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 3 8 1 lt49 (by decide) a0 a1

theorem c67 : E m 1 1 5 → E m 1 3 5 → False :=
  fun a0 a1 => X 5 1 3 1 lt59 (by decide) a0 a1

theorem c68 : E m 1 1 5 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 1 7 1 lt59 (by decide) a0 a1

theorem c69 : E m 1 2 5 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 2 7 1 lt59 (by decide) a0 a1

theorem c70 : E m 1 3 5 → E m 1 4 5 → False :=
  fun a0 a1 => X 5 3 4 1 lt59 (by decide) a0 a1

theorem c71 : E m 1 3 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 3 6 1 lt59 (by decide) a0 a1

theorem c72 : E m 1 3 5 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 3 7 1 lt59 (by decide) a0 a1

theorem c73 : E m 1 3 5 → E m 1 5 8 → False :=
  fun a0 a1 => X 5 3 8 1 lt59 (by decide) a0 a1

theorem c74 : E m 1 3 6 → E m 1 5 6 → False :=
  fun a0 a1 => X 6 3 5 1 lt69 (by decide) a0 a1

theorem c75 : E m 2 1 2 → E m 2 2 3 → False :=
  fun a0 a1 => X 2 1 3 2 lt29 (by decide) a0 a1

theorem c76 : E m 2 2 3 → E m 2 2 4 → False :=
  fun a0 a1 => X 2 3 4 2 lt29 (by decide) a0 a1

theorem c77 : E m 2 0 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 0 4 2 lt39 (by decide) a0 a1

theorem c78 : E m 2 1 3 → E m 2 2 3 → False :=
  fun a0 a1 => X 3 1 2 2 lt39 (by decide) a0 a1

theorem c79 : E m 2 1 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 1 4 2 lt39 (by decide) a0 a1

theorem c80 : E m 2 1 3 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 1 5 2 lt39 (by decide) a0 a1

theorem c81 : E m 2 1 3 → E m 2 3 6 → False :=
  fun a0 a1 => X 3 1 6 2 lt39 (by decide) a0 a1

theorem c82 : E m 2 2 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 2 4 2 lt39 (by decide) a0 a1

theorem c83 : E m 2 2 3 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 2 5 2 lt39 (by decide) a0 a1

theorem c84 : E m 2 2 3 → E m 2 3 6 → False :=
  fun a0 a1 => X 3 2 6 2 lt39 (by decide) a0 a1

theorem c85 : E m 2 2 3 → E m 2 3 7 → False :=
  fun a0 a1 => X 3 2 7 2 lt39 (by decide) a0 a1

theorem c86 : E m 2 2 3 → E m 2 3 8 → False :=
  fun a0 a1 => X 3 2 8 2 lt39 (by decide) a0 a1

theorem c87 : E m 2 3 4 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 4 5 2 lt39 (by decide) a0 a1

theorem c88 : E m 2 0 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 0 5 2 lt49 (by decide) a0 a1

theorem c89 : E m 2 1 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 1 5 2 lt49 (by decide) a0 a1

theorem c90 : E m 2 1 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 1 6 2 lt49 (by decide) a0 a1

theorem c91 : E m 2 2 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 2 5 2 lt49 (by decide) a0 a1

theorem c92 : E m 2 2 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 2 7 2 lt49 (by decide) a0 a1

theorem c93 : E m 2 2 4 → E m 2 4 8 → False :=
  fun a0 a1 => X 4 2 8 2 lt49 (by decide) a0 a1

theorem c94 : E m 2 3 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 3 5 2 lt49 (by decide) a0 a1

theorem c95 : E m 2 3 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 3 6 2 lt49 (by decide) a0 a1

theorem c96 : E m 2 3 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 3 7 2 lt49 (by decide) a0 a1

theorem c97 : E m 2 3 4 → E m 2 4 8 → False :=
  fun a0 a1 => X 4 3 8 2 lt49 (by decide) a0 a1

theorem c98 : E m 2 4 5 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 5 6 2 lt49 (by decide) a0 a1

theorem c99 : E m 2 1 5 → E m 2 4 5 → False :=
  fun a0 a1 => X 5 1 4 2 lt59 (by decide) a0 a1

theorem c100 : E m 2 1 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 1 6 2 lt59 (by decide) a0 a1

theorem c101 : E m 2 2 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 2 6 2 lt59 (by decide) a0 a1

theorem c102 : E m 2 2 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 2 7 2 lt59 (by decide) a0 a1

theorem c103 : E m 2 3 5 → E m 2 4 5 → False :=
  fun a0 a1 => X 5 3 4 2 lt59 (by decide) a0 a1

theorem c104 : E m 2 3 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 3 6 2 lt59 (by decide) a0 a1

theorem c105 : E m 2 3 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 3 7 2 lt59 (by decide) a0 a1

theorem c106 : E m 2 3 5 → E m 2 5 8 → False :=
  fun a0 a1 => X 5 3 8 2 lt59 (by decide) a0 a1

theorem c107 : E m 2 4 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 4 6 2 lt59 (by decide) a0 a1

theorem c108 : E m 2 4 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 4 7 2 lt59 (by decide) a0 a1

theorem c109 : E m 2 4 5 → E m 2 5 8 → False :=
  fun a0 a1 => X 5 4 8 2 lt59 (by decide) a0 a1

theorem c110 : E m 3 1 2 → E m 3 1 3 → False :=
  fun a0 a1 => X 1 2 3 3 lt19 (by decide) a0 a1

theorem c111 : E m 3 2 3 → E m 3 2 4 → False :=
  fun a0 a1 => X 2 3 4 3 lt29 (by decide) a0 a1

theorem c112 : E m 3 0 3 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 0 5 3 lt39 (by decide) a0 a1

theorem c113 : E m 3 1 3 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 1 5 3 lt39 (by decide) a0 a1

theorem c114 : E m 3 2 3 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 2 5 3 lt39 (by decide) a0 a1

theorem c115 : E m 3 2 3 → E m 3 3 6 → False :=
  fun a0 a1 => X 3 2 6 3 lt39 (by decide) a0 a1

theorem c116 : E m 3 3 4 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 4 5 3 lt39 (by decide) a0 a1

theorem c117 : E m 3 3 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 3 5 3 lt49 (by decide) a0 a1

theorem c118 : E m 3 3 5 → E m 3 4 5 → False :=
  fun a0 a1 => X 5 3 4 3 lt59 (by decide) a0 a1

theorem c119 : E m 3 4 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 4 6 3 lt59 (by decide) a0 a1

theorem c120 : E m 3 3 6 → E m 3 4 6 → False :=
  fun a0 a1 => X 6 3 4 3 lt69 (by decide) a0 a1

theorem c121 : E m 3 4 6 → E m 3 5 6 → False :=
  fun a0 a1 => X 6 4 5 3 lt69 (by decide) a0 a1

theorem c122 : E m 0 3 5 → ¬ W m 392 1 5 → False :=
  fun a0 a1 => G3 392 0 3 5 lt35 lt59 a0 a1 rfl

theorem c123 : E m 1 4 5 → ¬ W m 392 2 5 → W m 392 1 5 → False :=
  fun a0 a1 a2 => G4 392 1 4 5 lt45 lt59 a0 a1 a2

theorem c124 : W m 392 1 5 → ¬ W m 392 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b0 (t := 1) (drops (r := 392) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c125 : E m 2 3 5 → ¬ W m 392 3 5 → W m 392 2 5 → False :=
  fun a0 a1 a2 => G4 392 2 3 5 lt35 lt59 a0 a1 a2

theorem c126 : W m 392 2 5 → ¬ W m 392 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b0 (t := 2) (drops (r := 392) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c127 : W m 392 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b0 (t := 3) (drops (r := 392) (i := 5) (b := 6) (by decide) (by decide) a0 (f0 h)) a1

theorem c128 : E m 0 3 4 → ¬ W m 408 1 3 → False :=
  fun a0 a1 => G2 408 0 3 4 lt34 lt49 a0 a1 rfl rfl

theorem c129 : E m 0 3 5 → W m 408 1 3 → False :=
  fun a0 a1 => G1 408 0 3 5 lt35 lt59 a0 a1 bitZero

theorem c130 : E m 0 4 5 → ¬ W m 408 1 5 → False :=
  fun a0 a1 => G3 408 0 4 5 lt45 lt59 a0 a1 rfl

theorem c131 : ¬ W m 408 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → False :=
  fun a0 a1 a2 a3 => b1 (t := 0) (drops (r := 408) (i := 3) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c132 : W m 408 1 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 => b2 (t := 0) (rises (r := 408) (i := 6) (b := 3) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c133 : E m 1 3 5 → ¬ W m 408 2 3 → W m 408 1 3 → W m 408 1 5 → False :=
  fun a0 a1 a2 a3 => G2 408 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c134 : E m 1 3 6 → W m 408 2 6 → ¬ W m 408 1 3 → ¬ W m 408 1 6 → False :=
  fun a0 a1 a2 a3 => G5 408 1 3 6 lt36 lt69 a0 a1 a2 a3

theorem c135 : W m 408 1 3 → ¬ W m 408 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b1 (t := 1) (drops (r := 408) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c136 : E m 2 3 4 → ¬ W m 408 3 4 → W m 408 2 3 → False :=
  fun a0 a1 a2 => G3 408 2 3 4 lt34 lt49 a0 a1 a2

theorem c137 : E m 2 5 6 → W m 408 3 5 → ¬ W m 408 2 6 → False :=
  fun a0 a1 a2 => G1 408 2 5 6 lt56 lt69 a0 a1 a2

theorem c138 : W m 408 2 3 → ¬ W m 408 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b1 (t := 2) (drops (r := 408) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c139 : ¬ W m 408 2 6 → W m 408 3 6 → ¬ E m 2 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b2 (t := 2) (rises (r := 408) (i := 6) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c140 : E m 3 3 4 → W m 408 3 3 → False :=
  fun a0 a1 => G3 408 3 3 4 lt34 lt49 a0 (f1 h) a1

theorem c141 : E m 3 3 4 → W m 408 3 4 → False :=
  fun a0 a1 => G4 408 3 3 4 lt34 lt49 a0 (f1 h) a1

theorem c142 : E m 3 5 6 → ¬ W m 408 3 6 → False :=
  fun a0 a1 => G1 408 3 5 6 lt56 lt69 a0 (f2 h) a1

theorem c143 : W m 408 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b3 (t := 3) (drops (r := 408) (i := 4) (b := 6) (by decide) (by decide) a0 (f1 h)) a1 a2

theorem c144 : ¬ W m 408 3 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 => b4 (t := 3) (rises (r := 408) (i := 5) (b := 3) (by decide) (by decide) a0 (f2 h)) a1 a2

theorem c145 : E m 0 3 4 → ¬ W m 440 1 3 → False :=
  fun a0 a1 => G2 440 0 3 4 lt34 lt49 a0 a1 rfl rfl

theorem c146 : E m 0 3 5 → ¬ W m 440 1 3 → False :=
  fun a0 a1 => G2 440 0 3 5 lt35 lt59 a0 a1 rfl rfl

theorem c147 : E m 0 4 5 → ¬ W m 440 1 4 → False :=
  fun a0 a1 => G2 440 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c148 : ¬ W m 440 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → False :=
  fun a0 a1 a2 a3 => b1 (t := 0) (drops (r := 440) (i := 3) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c149 : ¬ W m 440 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b3 (t := 0) (drops (r := 440) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c150 : ¬ W m 440 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b0 (t := 0) (drops (r := 440) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c151 : E m 1 3 4 → ¬ W m 440 2 3 → W m 440 1 3 → W m 440 1 4 → False :=
  fun a0 a1 a2 a3 => G2 440 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c152 : E m 1 3 5 → ¬ W m 440 2 3 → W m 440 1 3 → W m 440 1 5 → False :=
  fun a0 a1 a2 a3 => G2 440 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c153 : W m 440 2 3 → ¬ W m 440 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b1 (t := 2) (drops (r := 440) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c154 : W m 440 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → ¬ E m 3 3 6 → False :=
  fun a0 a1 a2 a3 => b1 (t := 3) (drops (r := 440) (i := 3) (b := 6) (by decide) (by decide) a0 (f3 h)) a1 a2 a3

theorem c155 : E m 0 3 5 → ¬ W m 264 1 5 → False :=
  fun a0 a1 => G3 264 0 3 5 lt35 lt59 a0 a1 rfl

theorem c156 : E m 1 4 5 → ¬ W m 264 2 5 → W m 264 1 5 → False :=
  fun a0 a1 a2 => G4 264 1 4 5 lt45 lt59 a0 a1 a2

theorem c157 : E m 2 3 5 → ¬ W m 264 3 5 → W m 264 2 5 → False :=
  fun a0 a1 a2 => G4 264 2 3 5 lt35 lt59 a0 a1 a2

theorem c158 : E m 2 5 6 → ¬ W m 264 3 6 → W m 264 2 5 → False :=
  fun a0 a1 a2 => G3 264 2 5 6 lt56 lt69 a0 a1 a2

theorem c159 : E m 3 4 6 → W m 264 3 6 → False :=
  fun a0 a1 => G4 264 3 4 6 lt46 lt69 a0 (f4 h) a1

theorem c160 : E m 3 5 6 → W m 264 3 5 → False :=
  fun a0 a1 => G3 264 3 5 6 lt56 lt69 a0 (f4 h) a1

theorem c161 : E m 0 2 4 → ¬ W m 428 1 4 → False :=
  fun a0 a1 => G3 428 0 2 4 lt24 lt49 a0 a1 rfl

theorem c162 : E m 0 2 5 → ¬ W m 428 1 2 → False :=
  fun a0 a1 => G2 428 0 2 5 lt25 lt59 a0 a1 rfl rfl

theorem c163 : E m 0 2 5 → ¬ W m 428 1 5 → False :=
  fun a0 a1 => G3 428 0 2 5 lt25 lt59 a0 a1 rfl

theorem c164 : E m 0 3 4 → W m 428 1 3 → False :=
  fun a0 a1 => G1 428 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c165 : E m 0 3 4 → ¬ W m 428 1 4 → False :=
  fun a0 a1 => G3 428 0 3 4 lt34 lt49 a0 a1 rfl

theorem c166 : E m 0 3 5 → ¬ W m 428 1 3 → False :=
  fun a0 a1 => G2 428 0 3 5 lt35 lt59 a0 a1 rfl rfl

theorem c167 : E m 0 3 5 → ¬ W m 428 1 5 → False :=
  fun a0 a1 => G3 428 0 3 5 lt35 lt59 a0 a1 rfl

theorem c168 : E m 0 3 6 → W m 428 1 3 → False :=
  fun a0 a1 => G1 428 0 3 6 lt36 lt69 a0 a1 bitZero

theorem c169 : E m 0 4 5 → W m 428 1 4 → False :=
  fun a0 a1 => G0 428 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c170 : E m 0 5 6 → W m 428 1 5 → False :=
  fun a0 a1 => G1 428 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c171 : W m 428 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b5 (t := 0) (rises (r := 428) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c172 : E m 1 2 3 → ¬ W m 428 2 3 → W m 428 1 2 → False :=
  fun a0 a1 a2 => G3 428 1 2 3 lt23 lt39 a0 a1 a2

theorem c173 : E m 1 3 4 → ¬ W m 428 2 3 → W m 428 1 3 → W m 428 1 4 → False :=
  fun a0 a1 a2 a3 => G2 428 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c174 : E m 1 3 4 → W m 428 2 4 → ¬ W m 428 1 3 → ¬ W m 428 1 4 → False :=
  fun a0 a1 a2 a3 => G5 428 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c175 : E m 1 3 5 → W m 428 2 3 → ¬ W m 428 1 3 → False :=
  fun a0 a1 a2 => G0 428 1 3 5 lt35 lt59 a0 a1 a2

theorem c176 : E m 1 3 5 → W m 428 2 5 → ¬ W m 428 1 3 → ¬ W m 428 1 5 → False :=
  fun a0 a1 a2 a3 => G5 428 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c177 : E m 1 4 5 → ¬ W m 428 2 4 → W m 428 1 4 → W m 428 1 5 → False :=
  fun a0 a1 a2 a3 => G2 428 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c178 : W m 428 1 3 → ¬ W m 428 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b1 (t := 1) (drops (r := 428) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c179 : ¬ W m 428 1 4 → W m 428 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b5 (t := 1) (rises (r := 428) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c180 : E m 2 3 4 → ¬ W m 428 3 3 → W m 428 2 3 → W m 428 2 4 → False :=
  fun a0 a1 a2 a3 => G2 428 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c181 : E m 2 3 4 → W m 428 3 4 → ¬ W m 428 2 3 → ¬ W m 428 2 4 → False :=
  fun a0 a1 a2 a3 => G5 428 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c182 : E m 2 4 5 → W m 428 3 4 → ¬ W m 428 2 4 → False :=
  fun a0 a1 a2 => G0 428 2 4 5 lt45 lt59 a0 a1 a2

theorem c183 : E m 2 4 5 → W m 428 3 4 → ¬ W m 428 2 5 → False :=
  fun a0 a1 a2 => G1 428 2 4 5 lt45 lt59 a0 a1 a2

theorem c184 : E m 2 4 6 → W m 428 3 4 → ¬ W m 428 2 4 → False :=
  fun a0 a1 a2 => G0 428 2 4 6 lt46 lt69 a0 a1 a2

theorem c185 : E m 2 5 6 → W m 428 3 5 → ¬ W m 428 2 5 → False :=
  fun a0 a1 a2 => G0 428 2 5 6 lt56 lt69 a0 a1 a2

theorem c186 : W m 428 2 3 → ¬ W m 428 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b1 (t := 2) (drops (r := 428) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c187 : ¬ W m 428 2 4 → W m 428 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b5 (t := 2) (rises (r := 428) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c188 : ¬ W m 428 2 5 → W m 428 3 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b6 (t := 2) (rises (r := 428) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c189 : E m 3 2 3 → W m 428 3 3 → False :=
  fun a0 a1 => G4 428 3 2 3 lt23 lt39 a0 (f5 h) a1

theorem c190 : E m 3 4 5 → ¬ W m 428 3 4 → False :=
  fun a0 a1 => G0 428 3 4 5 lt45 lt59 a0 (f6 h) a1

theorem c191 : E m 3 4 5 → ¬ W m 428 3 5 → False :=
  fun a0 a1 => G1 428 3 4 5 lt45 lt59 a0 (f6 h) a1

theorem c192 : W m 428 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → ¬ E m 3 3 6 → False :=
  fun a0 a1 a2 a3 => b1 (t := 3) (drops (r := 428) (i := 3) (b := 6) (by decide) (by decide) a0 (f5 h)) a1 a2 a3

theorem c193 : ¬ W m 428 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b5 (t := 3) (rises (r := 428) (i := 4) (b := 2) (by decide) (by decide) a0 (f6 h)) a1 a2

theorem c194 : ¬ W m 464 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b7 (t := 0) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c195 : W m 464 1 4 → ¬ W m 464 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b7 (t := 1) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c196 : W m 464 2 4 → ¬ W m 464 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b7 (t := 2) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c197 : W m 464 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b7 (t := 3) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 (f7 h)) a1

theorem c198 : E m 0 3 4 → ¬ W m 280 1 3 → False :=
  fun a0 a1 => G2 280 0 3 4 lt34 lt49 a0 a1 rfl rfl

theorem c199 : E m 0 3 4 → ¬ W m 280 1 4 → False :=
  fun a0 a1 => G3 280 0 3 4 lt34 lt49 a0 a1 rfl

theorem c200 : E m 0 4 5 → W m 280 1 4 → False :=
  fun a0 a1 => G1 280 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c201 : E m 0 4 6 → W m 280 1 4 → False :=
  fun a0 a1 => G1 280 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c202 : E m 0 4 7 → W m 280 1 4 → False :=
  fun a0 a1 => G1 280 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c203 : ¬ W m 280 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b8 (t := 0) (drops (r := 280) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c204 : E m 1 3 4 → ¬ W m 280 2 3 → W m 280 1 3 → W m 280 1 4 → False :=
  fun a0 a1 a2 a3 => G2 280 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c205 : E m 1 3 5 → ¬ W m 280 2 5 → W m 280 1 3 → False :=
  fun a0 a1 a2 => G3 280 1 3 5 lt35 lt59 a0 a1 a2

theorem c206 : W m 280 1 3 → ¬ W m 280 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → ¬ E m 1 3 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b9 (t := 1) (drops (r := 280) (i := 3) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c207 : E m 2 3 4 → ¬ W m 280 3 4 → W m 280 2 3 → False :=
  fun a0 a1 a2 => G3 280 2 3 4 lt34 lt49 a0 a1 a2

theorem c208 : E m 2 3 5 → ¬ W m 280 3 5 → W m 280 2 3 → False :=
  fun a0 a1 a2 => G3 280 2 3 5 lt35 lt59 a0 a1 a2

theorem c209 : E m 2 3 5 → ¬ W m 280 3 5 → W m 280 2 5 → False :=
  fun a0 a1 a2 => G4 280 2 3 5 lt35 lt59 a0 a1 a2

theorem c210 : W m 280 2 3 → ¬ W m 280 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b9 (t := 2) (drops (r := 280) (i := 3) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c211 : W m 280 2 5 → ¬ W m 280 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → False :=
  fun a0 a1 a2 a3 => b10 (t := 2) (drops (r := 280) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c212 : E m 3 3 4 → W m 280 3 3 → False :=
  fun a0 a1 => G3 280 3 3 4 lt34 lt49 a0 (f8 h) a1

theorem c213 : E m 3 4 5 → W m 280 3 4 → False :=
  fun a0 a1 => G3 280 3 4 5 lt45 lt59 a0 (f9 h) a1

theorem c214 : E m 3 4 5 → W m 280 3 5 → False :=
  fun a0 a1 => G4 280 3 4 5 lt45 lt59 a0 (f9 h) a1

theorem c215 : E m 0 1 2 → ¬ W m 462 1 1 → False :=
  fun a0 a1 => G2 462 0 1 2 lt12 lt29 a0 a1 rfl rfl

theorem c216 : E m 0 2 4 → W m 462 1 2 → False :=
  fun a0 a1 => G1 462 0 2 4 lt24 lt49 a0 a1 bitZero

theorem c217 : E m 0 3 5 → W m 462 1 3 → False :=
  fun a0 a1 => G1 462 0 3 5 lt35 lt59 a0 a1 bitZero

theorem c218 : E m 0 4 5 → W m 462 1 4 → False :=
  fun a0 a1 => G0 462 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c219 : E m 0 4 5 → W m 462 1 5 → False :=
  fun a0 a1 => G5 462 0 4 5 lt45 lt59 a0 a1 bitZero bitZero

theorem c220 : W m 462 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b11 (t := 0) (rises (r := 462) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c221 : W m 462 1 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b12 (t := 0) (rises (r := 462) (i := 5) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c222 : E m 1 3 4 → W m 462 2 4 → ¬ W m 462 1 3 → ¬ W m 462 1 4 → False :=
  fun a0 a1 a2 a3 => G5 462 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c223 : E m 1 3 5 → W m 462 2 3 → ¬ W m 462 1 5 → False :=
  fun a0 a1 a2 => G1 462 1 3 5 lt35 lt59 a0 a1 a2

theorem c224 : E m 1 4 5 → W m 462 2 5 → ¬ W m 462 1 4 → ¬ W m 462 1 5 → False :=
  fun a0 a1 a2 a3 => G5 462 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c225 : W m 462 1 1 → ¬ W m 462 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → ¬ E m 1 1 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b13 (t := 1) (drops (r := 462) (i := 1) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c226 : ¬ W m 462 1 2 → W m 462 2 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b14 (t := 1) (rises (r := 462) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c227 : ¬ W m 462 1 5 → W m 462 2 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b12 (t := 1) (rises (r := 462) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c228 : E m 2 2 3 → W m 462 3 3 → ¬ W m 462 2 2 → ¬ W m 462 2 3 → False :=
  fun a0 a1 a2 a3 => G5 462 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c229 : E m 2 3 5 → W m 462 3 3 → ¬ W m 462 2 3 → False :=
  fun a0 a1 a2 => G0 462 2 3 5 lt35 lt59 a0 a1 a2

theorem c230 : E m 2 3 5 → W m 462 3 3 → ¬ W m 462 2 5 → False :=
  fun a0 a1 a2 => G1 462 2 3 5 lt35 lt59 a0 a1 a2

theorem c231 : E m 2 4 5 → W m 462 3 4 → ¬ W m 462 2 4 → False :=
  fun a0 a1 a2 => G0 462 2 4 5 lt45 lt59 a0 a1 a2

theorem c232 : W m 462 2 1 → ¬ W m 462 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → ¬ E m 2 1 4 → ¬ E m 2 1 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b13 (t := 2) (drops (r := 462) (i := 1) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c233 : ¬ W m 462 2 3 → W m 462 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b15 (t := 2) (rises (r := 462) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c234 : E m 3 1 2 → W m 462 3 1 → False :=
  fun a0 a1 => G3 462 3 1 2 lt12 lt29 a0 (f10 h) a1

theorem c235 : E m 3 3 4 → ¬ W m 462 3 3 → False :=
  fun a0 a1 => G0 462 3 3 4 lt34 lt49 a0 (f11 h) a1

theorem c236 : E m 3 3 4 → ¬ W m 462 3 4 → False :=
  fun a0 a1 => G1 462 3 3 4 lt34 lt49 a0 (f11 h) a1

theorem c237 : E m 0 1 2 → ¬ W m 498 1 2 → False :=
  fun a0 a1 => G3 498 0 1 2 lt12 lt29 a0 a1 rfl

theorem c238 : ¬ W m 498 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → False :=
  fun a0 a1 a2 => b16 (t := 0) (drops (r := 498) (i := 1) (b := 3) (by decide) (by decide) rfl a0) a1 a2

theorem c239 : W m 498 1 1 → ¬ W m 498 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → False :=
  fun a0 a1 a2 a3 => b16 (t := 1) (drops (r := 498) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c240 : W m 498 1 2 → ¬ W m 498 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b17 (t := 1) (drops (r := 498) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c241 : W m 498 2 1 → ¬ W m 498 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → False :=
  fun a0 a1 a2 a3 => b16 (t := 2) (drops (r := 498) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c242 : W m 498 2 2 → ¬ W m 498 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b17 (t := 2) (drops (r := 498) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c243 : E m 3 1 2 → W m 498 3 1 → False :=
  fun a0 a1 => G3 498 3 1 2 lt12 lt29 a0 (f12 h) a1

theorem c244 : W m 498 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b17 (t := 3) (drops (r := 498) (i := 2) (b := 3) (by decide) (by decide) a0 (f12 h)) a1

theorem c245 : E m 0 3 4 → W m 494 1 3 → False :=
  fun a0 a1 => G1 494 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c246 : ¬ W m 494 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b18 (t := 0) (drops (r := 494) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c247 : W m 494 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b11 (t := 0) (rises (r := 494) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c248 : E m 1 3 4 → W m 494 2 3 → ¬ W m 494 1 4 → False :=
  fun a0 a1 a2 => G1 494 1 3 4 lt34 lt49 a0 a1 a2

theorem c249 : W m 494 1 3 → ¬ W m 494 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b18 (t := 1) (drops (r := 494) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c250 : ¬ W m 494 1 3 → W m 494 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b15 (t := 1) (rises (r := 494) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c251 : ¬ W m 494 1 4 → W m 494 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b11 (t := 1) (rises (r := 494) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c252 : E m 2 2 3 → W m 494 3 2 → ¬ W m 494 2 3 → False :=
  fun a0 a1 a2 => G1 494 2 2 3 lt23 lt39 a0 a1 a2

theorem c253 : E m 2 2 4 → W m 494 3 2 → ¬ W m 494 2 4 → False :=
  fun a0 a1 a2 => G1 494 2 2 4 lt24 lt49 a0 a1 a2

theorem c254 : E m 2 3 4 → W m 494 3 3 → ¬ W m 494 2 3 → False :=
  fun a0 a1 a2 => G0 494 2 3 4 lt34 lt49 a0 a1 a2

theorem c255 : E m 2 3 4 → W m 494 3 3 → ¬ W m 494 2 4 → False :=
  fun a0 a1 a2 => G1 494 2 3 4 lt34 lt49 a0 a1 a2

theorem c256 : ¬ W m 494 2 3 → W m 494 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b15 (t := 2) (rises (r := 494) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c257 : E m 3 2 3 → ¬ W m 494 3 3 → False :=
  fun a0 a1 => G1 494 3 2 3 lt23 lt39 a0 (f13 h) a1

theorem c258 : ¬ W m 494 3 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b14 (t := 3) (rises (r := 494) (i := 2) (b := 1) (by decide) (by decide) a0 (f13 h)) a1

theorem c259 : ¬ W m 494 3 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 => b15 (t := 3) (rises (r := 494) (i := 3) (b := 1) (by decide) (by decide) a0 (f14 h)) a1 a2

theorem c260 : E m 0 4 5 → ¬ W m 400 1 5 → False :=
  fun a0 a1 => G3 400 0 4 5 lt45 lt59 a0 a1 rfl

theorem c261 : ¬ W m 400 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b3 (t := 0) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c262 : E m 1 4 5 → ¬ W m 400 2 5 → W m 400 1 4 → False :=
  fun a0 a1 a2 => G3 400 1 4 5 lt45 lt59 a0 a1 a2

theorem c263 : W m 400 1 4 → ¬ W m 400 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b3 (t := 1) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c264 : W m 400 1 5 → ¬ W m 400 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b0 (t := 1) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c265 : E m 2 4 5 → ¬ W m 400 3 5 → W m 400 2 4 → False :=
  fun a0 a1 a2 => G3 400 2 4 5 lt45 lt59 a0 a1 a2

theorem c266 : W m 400 2 4 → ¬ W m 400 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b3 (t := 2) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c267 : W m 400 2 5 → ¬ W m 400 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b0 (t := 2) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c268 : E m 3 4 5 → W m 400 3 4 → False :=
  fun a0 a1 => G3 400 3 4 5 lt45 lt59 a0 (f15 h) a1

theorem c269 : W m 400 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b0 (t := 3) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 (f15 h)) a1

theorem c270 : E m 0 2 4 → W m 491 1 4 → False :=
  fun a0 a1 => G5 491 0 2 4 lt24 lt49 a0 a1 bitZero bitZero

theorem c271 : E m 0 3 4 → W m 491 1 3 → False :=
  fun a0 a1 => G1 491 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c272 : W m 491 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b19 (t := 0) (rises (r := 491) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c273 : W m 491 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b20 (t := 0) (rises (r := 491) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c274 : E m 1 2 3 → W m 491 2 3 → ¬ W m 491 1 2 → ¬ W m 491 1 3 → False :=
  fun a0 a1 a2 a3 => G5 491 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c275 : E m 1 3 4 → W m 491 2 3 → ¬ W m 491 1 4 → False :=
  fun a0 a1 a2 => G1 491 1 3 4 lt34 lt49 a0 a1 a2

theorem c276 : ¬ W m 491 1 4 → W m 491 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b20 (t := 1) (rises (r := 491) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c277 : E m 2 3 4 → W m 491 3 3 → ¬ W m 491 2 3 → False :=
  fun a0 a1 a2 => G0 491 2 3 4 lt34 lt49 a0 a1 a2

theorem c278 : E m 2 3 4 → W m 491 3 3 → ¬ W m 491 2 4 → False :=
  fun a0 a1 a2 => G1 491 2 3 4 lt34 lt49 a0 a1 a2

theorem c279 : ¬ W m 491 2 3 → W m 491 3 3 → ¬ E m 2 0 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b21 (t := 2) (rises (r := 491) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c280 : E m 3 2 3 → ¬ W m 491 3 3 → False :=
  fun a0 a1 => G1 491 3 2 3 lt23 lt39 a0 (f16 h) a1

theorem c281 : E m 0 3 6 → ¬ W m 344 1 3 → False :=
  fun a0 a1 => G2 344 0 3 6 lt36 lt69 a0 a1 rfl rfl

theorem c282 : E m 0 4 5 → ¬ W m 344 1 5 → False :=
  fun a0 a1 => G3 344 0 4 5 lt45 lt59 a0 a1 rfl

theorem c283 : E m 1 3 5 → ¬ W m 344 2 3 → W m 344 1 3 → W m 344 1 5 → False :=
  fun a0 a1 a2 a3 => G2 344 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c284 : W m 344 2 3 → ¬ W m 344 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b9 (t := 2) (drops (r := 344) (i := 3) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c285 : E m 3 3 4 → W m 344 3 3 → False :=
  fun a0 a1 => G3 344 3 3 4 lt34 lt49 a0 (f17 h) a1

theorem c286 : E m 0 1 2 → ¬ W m 450 1 2 → False :=
  fun a0 a1 => G3 450 0 1 2 lt12 lt29 a0 a1 rfl

theorem c287 : ¬ W m 450 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 5 → False :=
  fun a0 a1 a2 a3 a4 => b13 (t := 0) (drops (r := 450) (i := 1) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c288 : E m 1 1 2 → ¬ W m 450 2 2 → W m 450 1 1 → False :=
  fun a0 a1 a2 => G3 450 1 1 2 lt12 lt29 a0 a1 a2

theorem c289 : E m 1 2 3 → ¬ W m 450 2 3 → W m 450 1 2 → False :=
  fun a0 a1 a2 => G3 450 1 2 3 lt23 lt39 a0 a1 a2

theorem c290 : E m 2 2 3 → ¬ W m 450 3 3 → W m 450 2 2 → False :=
  fun a0 a1 a2 => G3 450 2 2 3 lt23 lt39 a0 a1 a2

theorem c291 : W m 450 2 3 → ¬ W m 450 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b22 (t := 2) (drops (r := 450) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c292 : E m 3 3 4 → W m 450 3 3 → False :=
  fun a0 a1 => G3 450 3 3 4 lt34 lt49 a0 (f18 h) a1

theorem c293 : W m 450 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b22 (t := 3) (drops (r := 450) (i := 3) (b := 5) (by decide) (by decide) a0 (f19 h)) a1 a2

theorem c294 : E m 0 3 5 → ¬ W m 168 1 3 → False :=
  fun a0 a1 => G2 168 0 3 5 lt35 lt59 a0 a1 rfl rfl

theorem c295 : E m 0 3 5 → ¬ W m 168 1 5 → False :=
  fun a0 a1 => G3 168 0 3 5 lt35 lt59 a0 a1 rfl

theorem c296 : E m 0 3 7 → ¬ W m 168 1 3 → False :=
  fun a0 a1 => G2 168 0 3 7 lt37 lt79 a0 a1 rfl rfl

theorem c297 : ¬ W m 168 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → ¬ E m 0 3 7 → ¬ E m 0 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b23 (t := 0) (drops (r := 168) (i := 3) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c298 : ¬ W m 168 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → ¬ E m 0 5 8 → False :=
  fun a0 a1 a2 a3 => b24 (t := 0) (drops (r := 168) (i := 5) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c299 : E m 1 3 4 → ¬ W m 168 2 4 → W m 168 1 3 → False :=
  fun a0 a1 a2 => G3 168 1 3 4 lt34 lt49 a0 a1 a2

theorem c300 : E m 1 3 5 → ¬ W m 168 2 3 → W m 168 1 3 → W m 168 1 5 → False :=
  fun a0 a1 a2 a3 => G2 168 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c301 : W m 168 1 3 → ¬ W m 168 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → ¬ E m 1 3 7 → ¬ E m 1 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b23 (t := 1) (drops (r := 168) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c302 : E m 2 3 4 → ¬ W m 168 3 4 → W m 168 2 3 → False :=
  fun a0 a1 a2 => G3 168 2 3 4 lt34 lt49 a0 a1 a2

theorem c303 : E m 2 3 4 → ¬ W m 168 3 4 → W m 168 2 4 → False :=
  fun a0 a1 a2 => G4 168 2 3 4 lt34 lt49 a0 a1 a2

theorem c304 : E m 2 4 5 → ¬ W m 168 3 5 → W m 168 2 4 → False :=
  fun a0 a1 a2 => G3 168 2 4 5 lt45 lt59 a0 a1 a2

theorem c305 : W m 168 2 3 → ¬ W m 168 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → ¬ E m 2 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b23 (t := 2) (drops (r := 168) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c306 : W m 168 2 4 → ¬ W m 168 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → ¬ E m 2 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b25 (t := 2) (drops (r := 168) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c307 : E m 3 3 4 → W m 168 3 3 → False :=
  fun a0 a1 => G3 168 3 3 4 lt34 lt49 a0 (f20 h) a1

theorem c308 : E m 3 3 5 → W m 168 3 5 → False :=
  fun a0 a1 => G4 168 3 3 5 lt35 lt59 a0 (f21 h) a1

theorem c309 : E m 3 4 5 → W m 168 3 4 → False :=
  fun a0 a1 => G3 168 3 4 5 lt45 lt59 a0 (f21 h) a1

theorem c310 : E m 0 3 5 → W m 476 1 3 → False :=
  fun a0 a1 => G1 476 0 3 5 lt35 lt59 a0 a1 bitZero

theorem c311 : E m 0 4 5 → W m 476 1 4 → False :=
  fun a0 a1 => G1 476 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c312 : W m 476 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 => b6 (t := 0) (rises (r := 476) (i := 5) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c313 : E m 1 3 4 → W m 476 2 3 → ¬ W m 476 1 3 → False :=
  fun a0 a1 a2 => G0 476 1 3 4 lt34 lt49 a0 a1 a2

theorem c314 : E m 1 3 4 → W m 476 2 3 → ¬ W m 476 1 4 → False :=
  fun a0 a1 a2 => G1 476 1 3 4 lt34 lt49 a0 a1 a2

theorem c315 : E m 1 3 5 → W m 476 2 3 → ¬ W m 476 1 3 → False :=
  fun a0 a1 a2 => G0 476 1 3 5 lt35 lt59 a0 a1 a2

theorem c316 : E m 1 3 5 → W m 476 2 3 → ¬ W m 476 1 5 → False :=
  fun a0 a1 a2 => G1 476 1 3 5 lt35 lt59 a0 a1 a2

theorem c317 : E m 1 4 5 → W m 476 2 4 → ¬ W m 476 1 5 → False :=
  fun a0 a1 a2 => G1 476 1 4 5 lt45 lt59 a0 a1 a2

theorem c318 : ¬ W m 476 1 3 → W m 476 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b26 (t := 1) (rises (r := 476) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c319 : ¬ W m 476 1 4 → W m 476 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b5 (t := 1) (rises (r := 476) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c320 : E m 2 3 4 → W m 476 3 3 → ¬ W m 476 2 3 → False :=
  fun a0 a1 a2 => G0 476 2 3 4 lt34 lt49 a0 a1 a2

theorem c321 : E m 2 3 4 → W m 476 3 3 → ¬ W m 476 2 4 → False :=
  fun a0 a1 a2 => G1 476 2 3 4 lt34 lt49 a0 a1 a2

theorem c322 : E m 2 3 5 → W m 476 3 3 → ¬ W m 476 2 3 → False :=
  fun a0 a1 a2 => G0 476 2 3 5 lt35 lt59 a0 a1 a2

theorem c323 : ¬ W m 476 2 3 → W m 476 3 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b26 (t := 2) (rises (r := 476) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c324 : E m 3 3 4 → ¬ W m 476 3 3 → False :=
  fun a0 a1 => G0 476 3 3 4 lt34 lt49 a0 (f22 h) a1

theorem c325 : E m 3 3 5 → ¬ W m 476 3 3 → False :=
  fun a0 a1 => G0 476 3 3 5 lt35 lt59 a0 (f22 h) a1

theorem c326 : ¬ W m 476 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b26 (t := 3) (rises (r := 476) (i := 3) (b := 2) (by decide) (by decide) a0 (f22 h)) a1

theorem c327 : ¬ W m 16 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → ¬ E m 0 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b25 (t := 0) (drops (r := 16) (i := 4) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c328 : W m 16 1 4 → ¬ W m 16 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b25 (t := 1) (drops (r := 16) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c329 : E m 2 4 6 → ¬ W m 16 3 6 → W m 16 2 4 → False :=
  fun a0 a1 a2 => G3 16 2 4 6 lt46 lt69 a0 a1 a2

theorem c330 : E m 3 6 7 → W m 16 3 6 → False :=
  fun a0 a1 => G3 16 3 6 7 lt67 lt79 a0 (f23 h) a1

theorem c331 : E m 0 4 5 → ¬ W m 272 1 5 → False :=
  fun a0 a1 => G3 272 0 4 5 lt45 lt59 a0 a1 rfl

theorem c332 : ¬ W m 272 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b8 (t := 0) (drops (r := 272) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c333 : E m 1 4 5 → ¬ W m 272 2 5 → W m 272 1 4 → False :=
  fun a0 a1 a2 => G3 272 1 4 5 lt45 lt59 a0 a1 a2

theorem c334 : W m 272 1 4 → ¬ W m 272 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b8 (t := 1) (drops (r := 272) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c335 : W m 272 1 5 → ¬ W m 272 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → False :=
  fun a0 a1 a2 a3 => b10 (t := 1) (drops (r := 272) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c336 : E m 2 4 5 → ¬ W m 272 3 5 → W m 272 2 4 → False :=
  fun a0 a1 a2 => G3 272 2 4 5 lt45 lt59 a0 a1 a2

theorem c337 : E m 2 4 6 → ¬ W m 272 3 6 → W m 272 2 4 → False :=
  fun a0 a1 a2 => G3 272 2 4 6 lt46 lt69 a0 a1 a2

theorem c338 : W m 272 2 5 → ¬ W m 272 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → False :=
  fun a0 a1 a2 a3 => b10 (t := 2) (drops (r := 272) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c339 : E m 3 5 6 → W m 272 3 5 → False :=
  fun a0 a1 => G3 272 3 5 6 lt56 lt69 a0 (f24 h) a1

theorem c340 : W m 272 3 6 → ¬ E m 3 6 7 → False :=
  fun a0 a1 => b27 (t := 3) (drops (r := 272) (i := 6) (b := 7) (by decide) (by decide) a0 (f24 h)) a1

theorem c341 : E m 0 3 4 → W m 460 1 3 → False :=
  fun a0 a1 => G1 460 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c342 : E m 0 3 5 → W m 460 1 3 → False :=
  fun a0 a1 => G1 460 0 3 5 lt35 lt59 a0 a1 bitZero

theorem c343 : W m 460 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b5 (t := 0) (rises (r := 460) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c344 : W m 460 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 => b6 (t := 0) (rises (r := 460) (i := 5) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c345 : E m 1 3 4 → W m 460 2 4 → ¬ W m 460 1 3 → ¬ W m 460 1 4 → False :=
  fun a0 a1 a2 a3 => G5 460 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c346 : E m 1 4 5 → W m 460 2 4 → ¬ W m 460 1 4 → False :=
  fun a0 a1 a2 => G0 460 1 4 5 lt45 lt59 a0 a1 a2

theorem c347 : E m 1 4 5 → W m 460 2 4 → ¬ W m 460 1 5 → False :=
  fun a0 a1 a2 => G1 460 1 4 5 lt45 lt59 a0 a1 a2

theorem c348 : ¬ W m 460 1 3 → W m 460 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b26 (t := 1) (rises (r := 460) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c349 : E m 2 3 4 → W m 460 3 4 → ¬ W m 460 2 3 → ¬ W m 460 2 4 → False :=
  fun a0 a1 a2 a3 => G5 460 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c350 : E m 2 4 5 → W m 460 3 4 → ¬ W m 460 2 4 → False :=
  fun a0 a1 a2 => G0 460 2 4 5 lt45 lt59 a0 a1 a2

theorem c351 : ¬ W m 460 2 4 → W m 460 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b5 (t := 2) (rises (r := 460) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c352 : ¬ W m 460 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b5 (t := 3) (rises (r := 460) (i := 4) (b := 2) (by decide) (by decide) a0 (f25 h)) a1 a2

theorem c353 : E m 0 3 4 → W m 424 1 3 → False :=
  fun a0 a1 => G1 424 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c354 : E m 0 3 5 → ¬ W m 424 1 3 → False :=
  fun a0 a1 => G2 424 0 3 5 lt35 lt59 a0 a1 rfl rfl

theorem c355 : E m 0 5 6 → W m 424 1 5 → False :=
  fun a0 a1 => G1 424 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c356 : ¬ W m 424 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → False :=
  fun a0 a1 a2 a3 => b1 (t := 0) (drops (r := 424) (i := 3) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c357 : ¬ W m 424 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b0 (t := 0) (drops (r := 424) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c358 : E m 1 3 5 → ¬ W m 424 2 3 → W m 424 1 3 → W m 424 1 5 → False :=
  fun a0 a1 a2 a3 => G2 424 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c359 : E m 1 3 5 → W m 424 2 5 → ¬ W m 424 1 3 → ¬ W m 424 1 5 → False :=
  fun a0 a1 a2 a3 => G5 424 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c360 : W m 424 1 3 → ¬ W m 424 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b1 (t := 1) (drops (r := 424) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c361 : E m 2 3 4 → ¬ W m 424 3 4 → W m 424 2 3 → False :=
  fun a0 a1 a2 => G3 424 2 3 4 lt34 lt49 a0 a1 a2

theorem c362 : W m 424 2 3 → ¬ W m 424 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b1 (t := 2) (drops (r := 424) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c363 : ¬ W m 424 2 5 → W m 424 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b4 (t := 2) (rises (r := 424) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c364 : E m 3 3 4 → W m 424 3 3 → False :=
  fun a0 a1 => G3 424 3 3 4 lt34 lt49 a0 (f26 h) a1

theorem c365 : W m 424 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b3 (t := 3) (drops (r := 424) (i := 4) (b := 6) (by decide) (by decide) a0 (f26 h)) a1 a2

theorem c366 : ¬ W m 424 3 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 => b4 (t := 3) (rises (r := 424) (i := 5) (b := 3) (by decide) (by decide) a0 (f27 h)) a1 a2

theorem c367 : ¬ W m 416 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b0 (t := 0) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c368 : W m 416 1 5 → ¬ W m 416 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b0 (t := 1) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c369 : W m 416 2 5 → ¬ W m 416 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b0 (t := 2) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c370 : W m 416 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b0 (t := 3) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 (f28 h)) a1

theorem c371 : E m 0 2 5 → ¬ W m 412 1 5 → False :=
  fun a0 a1 => G3 412 0 2 5 lt25 lt59 a0 a1 rfl

theorem c372 : E m 0 3 4 → ¬ W m 412 1 3 → False :=
  fun a0 a1 => G2 412 0 3 4 lt34 lt49 a0 a1 rfl rfl

theorem c373 : E m 0 3 4 → ¬ W m 412 1 4 → False :=
  fun a0 a1 => G3 412 0 3 4 lt34 lt49 a0 a1 rfl

theorem c374 : E m 0 3 5 → W m 412 1 3 → False :=
  fun a0 a1 => G1 412 0 3 5 lt35 lt59 a0 a1 bitZero

theorem c375 : E m 0 4 6 → W m 412 1 4 → False :=
  fun a0 a1 => G1 412 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c376 : E m 1 3 4 → W m 412 2 4 → ¬ W m 412 1 3 → ¬ W m 412 1 4 → False :=
  fun a0 a1 a2 a3 => G5 412 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c377 : E m 1 4 5 → ¬ W m 412 2 4 → W m 412 1 4 → W m 412 1 5 → False :=
  fun a0 a1 a2 a3 => G2 412 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c378 : W m 412 1 3 → ¬ W m 412 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b1 (t := 1) (drops (r := 412) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c379 : E m 2 3 4 → ¬ W m 412 3 3 → W m 412 2 3 → W m 412 2 4 → False :=
  fun a0 a1 a2 a3 => G2 412 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c380 : E m 2 4 6 → W m 412 3 4 → ¬ W m 412 2 4 → False :=
  fun a0 a1 a2 => G0 412 2 4 6 lt46 lt69 a0 a1 a2

theorem c381 : E m 3 2 3 → W m 412 3 3 → False :=
  fun a0 a1 => G4 412 3 2 3 lt23 lt39 a0 (f29 h) a1

theorem c382 : ¬ W m 412 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b5 (t := 3) (rises (r := 412) (i := 4) (b := 2) (by decide) (by decide) a0 (f30 h)) a1 a2

theorem c383 : E m 0 3 4 → ¬ W m 184 1 3 → False :=
  fun a0 a1 => G2 184 0 3 4 lt34 lt49 a0 a1 rfl rfl

theorem c384 : E m 0 3 4 → ¬ W m 184 1 4 → False :=
  fun a0 a1 => G3 184 0 3 4 lt34 lt49 a0 a1 rfl

theorem c385 : E m 0 3 5 → ¬ W m 184 1 3 → False :=
  fun a0 a1 => G2 184 0 3 5 lt35 lt59 a0 a1 rfl rfl

theorem c386 : E m 0 4 6 → ¬ W m 184 1 6 → False :=
  fun a0 a1 => G3 184 0 4 6 lt46 lt69 a0 a1 rfl

theorem c387 : E m 1 3 6 → ¬ W m 184 2 3 → W m 184 1 3 → W m 184 1 6 → False :=
  fun a0 a1 a2 a3 => G2 184 1 3 6 lt36 lt69 a0 a1 a2 a3

theorem c388 : E m 1 4 5 → ¬ W m 184 2 5 → W m 184 1 4 → False :=
  fun a0 a1 a2 => G3 184 1 4 5 lt45 lt59 a0 a1 a2

theorem c389 : W m 184 1 3 → ¬ W m 184 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → ¬ E m 1 3 7 → ¬ E m 1 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b23 (t := 1) (drops (r := 184) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c390 : E m 2 3 5 → ¬ W m 184 3 3 → W m 184 2 3 → W m 184 2 5 → False :=
  fun a0 a1 a2 a3 => G2 184 2 3 5 lt35 lt59 a0 a1 a2 a3

theorem c391 : W m 184 2 3 → ¬ W m 184 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → ¬ E m 2 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b23 (t := 2) (drops (r := 184) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c392 : E m 3 3 4 → W m 184 3 3 → False :=
  fun a0 a1 => G3 184 3 3 4 lt34 lt49 a0 (f31 h) a1

theorem c393 : E m 0 2 3 → W m 499 1 3 → False :=
  fun a0 a1 => G5 499 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c394 : W m 499 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b21 (t := 0) (rises (r := 499) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c395 : ¬ W m 499 1 3 → W m 499 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b21 (t := 1) (rises (r := 499) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c396 : ¬ W m 499 2 3 → W m 499 3 3 → ¬ E m 2 0 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b21 (t := 2) (rises (r := 499) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c397 : E m 3 2 3 → ¬ W m 499 3 3 → False :=
  fun a0 a1 => G1 499 3 2 3 lt23 lt39 a0 (f32 h) a1

theorem c398 : E m 0 4 7 → ¬ W m 144 1 4 → False :=
  fun a0 a1 => G2 144 0 4 7 lt47 lt79 a0 a1 rfl rfl

theorem c399 : E m 1 4 5 → ¬ W m 144 2 5 → W m 144 1 4 → False :=
  fun a0 a1 a2 => G3 144 1 4 5 lt45 lt59 a0 a1 a2

theorem c400 : W m 144 2 5 → ¬ W m 144 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → ¬ E m 2 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b24 (t := 2) (drops (r := 144) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c401 : E m 3 5 6 → W m 144 3 5 → False :=
  fun a0 a1 => G3 144 3 5 6 lt56 lt69 a0 (f33 h) a1

theorem c402 : E m 0 3 4 → W m 456 1 3 → False :=
  fun a0 a1 => G1 456 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c403 : ¬ W m 456 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → False :=
  fun a0 a1 a2 => b22 (t := 0) (drops (r := 456) (i := 3) (b := 5) (by decide) (by decide) rfl a0) a1 a2

theorem c404 : W m 456 1 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b28 (t := 0) (rises (r := 456) (i := 4) (b := 3) (by decide) (by decide) bitZero a0) a1

theorem c405 : W m 456 1 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 => b4 (t := 0) (rises (r := 456) (i := 5) (b := 3) (by decide) (by decide) bitZero a0) a1 a2

theorem c406 : E m 1 3 4 → ¬ W m 456 2 4 → W m 456 1 3 → False :=
  fun a0 a1 a2 => G3 456 1 3 4 lt34 lt49 a0 a1 a2

theorem c407 : E m 1 3 5 → W m 456 2 5 → ¬ W m 456 1 3 → ¬ W m 456 1 5 → False :=
  fun a0 a1 a2 a3 => G5 456 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c408 : E m 1 4 5 → W m 456 2 5 → ¬ W m 456 1 4 → ¬ W m 456 1 5 → False :=
  fun a0 a1 a2 a3 => G5 456 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c409 : W m 456 1 3 → ¬ W m 456 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b22 (t := 1) (drops (r := 456) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c410 : ¬ W m 456 1 3 → W m 456 2 3 → False :=
  fun a0 a1 => b29 (t := 1) (rises (r := 456) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c411 : ¬ W m 456 1 5 → W m 456 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 => b4 (t := 1) (rises (r := 456) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c412 : E m 2 3 5 → W m 456 3 5 → ¬ W m 456 2 3 → ¬ W m 456 2 5 → False :=
  fun a0 a1 a2 a3 => G5 456 2 3 5 lt35 lt59 a0 a1 a2 a3

theorem c413 : W m 456 2 3 → ¬ W m 456 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b22 (t := 2) (drops (r := 456) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c414 : W m 456 2 4 → ¬ W m 456 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b7 (t := 2) (drops (r := 456) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c415 : ¬ W m 456 2 5 → W m 456 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b4 (t := 2) (rises (r := 456) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c416 : E m 3 3 4 → W m 456 3 3 → False :=
  fun a0 a1 => G3 456 3 3 4 lt34 lt49 a0 (f34 h) a1

theorem c417 : W m 456 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b7 (t := 3) (drops (r := 456) (i := 4) (b := 5) (by decide) (by decide) a0 (f34 h)) a1

theorem c418 : ¬ W m 456 3 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 => b4 (t := 3) (rises (r := 456) (i := 5) (b := 3) (by decide) (by decide) a0 (f35 h)) a1 a2

theorem c419 : E m 0 1 5 → ¬ W m 474 1 5 → False :=
  fun a0 a1 => G3 474 0 1 5 lt15 lt59 a0 a1 rfl

theorem c420 : E m 0 2 5 → W m 474 1 2 → False :=
  fun a0 a1 => G0 474 0 2 5 lt25 lt59 a0 a1 bitZero

theorem c421 : E m 0 2 5 → W m 474 1 5 → False :=
  fun a0 a1 => G5 474 0 2 5 lt25 lt59 a0 a1 bitZero bitZero

theorem c422 : E m 0 3 5 → W m 474 1 3 → False :=
  fun a0 a1 => G1 474 0 3 5 lt35 lt59 a0 a1 bitZero

theorem c423 : W m 474 1 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b14 (t := 0) (rises (r := 474) (i := 2) (b := 1) (by decide) (by decide) bitZero a0) a1

theorem c424 : ¬ W m 474 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → False :=
  fun a0 a1 a2 => b22 (t := 0) (drops (r := 474) (i := 3) (b := 5) (by decide) (by decide) rfl a0) a1 a2

theorem c425 : W m 474 1 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b12 (t := 0) (rises (r := 474) (i := 5) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c426 : E m 1 2 3 → W m 474 2 3 → ¬ W m 474 1 2 → ¬ W m 474 1 3 → False :=
  fun a0 a1 a2 a3 => G5 474 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c427 : E m 1 2 4 → W m 474 2 2 → ¬ W m 474 1 2 → False :=
  fun a0 a1 a2 => G0 474 1 2 4 lt24 lt49 a0 a1 a2

theorem c428 : E m 1 3 5 → W m 474 2 3 → ¬ W m 474 1 5 → False :=
  fun a0 a1 a2 => G1 474 1 3 5 lt35 lt59 a0 a1 a2

theorem c429 : E m 1 3 5 → ¬ W m 474 2 3 → W m 474 1 3 → W m 474 1 5 → False :=
  fun a0 a1 a2 a3 => G2 474 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c430 : E m 2 2 3 → W m 474 3 3 → ¬ W m 474 2 2 → ¬ W m 474 2 3 → False :=
  fun a0 a1 a2 a3 => G5 474 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c431 : ¬ W m 474 2 3 → W m 474 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b15 (t := 2) (rises (r := 474) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c432 : E m 3 3 4 → ¬ W m 474 3 3 → False :=
  fun a0 a1 => G0 474 3 3 4 lt34 lt49 a0 (f36 h) a1

theorem c433 : E m 0 4 5 → ¬ W m 176 1 4 → False :=
  fun a0 a1 => G2 176 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c434 : ¬ W m 176 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → ¬ E m 0 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b25 (t := 0) (drops (r := 176) (i := 4) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c435 : ¬ W m 176 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → ¬ E m 0 5 8 → False :=
  fun a0 a1 a2 a3 => b24 (t := 0) (drops (r := 176) (i := 5) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c436 : W m 176 1 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 => b30 (t := 0) (rises (r := 176) (i := 6) (b := 4) (by decide) (by decide) bitZero a0) a1 a2

theorem c437 : E m 1 4 5 → ¬ W m 176 2 4 → W m 176 1 4 → W m 176 1 5 → False :=
  fun a0 a1 a2 a3 => G2 176 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c438 : E m 1 4 6 → W m 176 2 4 → ¬ W m 176 1 6 → False :=
  fun a0 a1 a2 => G1 176 1 4 6 lt46 lt69 a0 a1 a2

theorem c439 : W m 176 1 4 → ¬ W m 176 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b25 (t := 1) (drops (r := 176) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c440 : W m 176 2 4 → ¬ W m 176 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → ¬ E m 2 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b25 (t := 2) (drops (r := 176) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c441 : E m 3 4 5 → W m 176 3 4 → False :=
  fun a0 a1 => G3 176 3 4 5 lt45 lt59 a0 (f37 h) a1

theorem c442 : E m 0 2 4 → W m 490 1 4 → False :=
  fun a0 a1 => G5 490 0 2 4 lt24 lt49 a0 a1 bitZero bitZero

theorem c443 : E m 0 3 4 → W m 490 1 3 → False :=
  fun a0 a1 => G1 490 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c444 : W m 490 1 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b14 (t := 0) (rises (r := 490) (i := 2) (b := 1) (by decide) (by decide) bitZero a0) a1

theorem c445 : E m 1 2 3 → W m 490 2 3 → ¬ W m 490 1 2 → ¬ W m 490 1 3 → False :=
  fun a0 a1 a2 a3 => G5 490 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c446 : ¬ W m 490 1 4 → W m 490 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b11 (t := 1) (rises (r := 490) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c447 : E m 2 3 4 → W m 490 3 3 → ¬ W m 490 2 4 → False :=
  fun a0 a1 a2 => G1 490 2 3 4 lt34 lt49 a0 a1 a2

theorem c448 : ¬ W m 490 2 3 → W m 490 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b15 (t := 2) (rises (r := 490) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c449 : ¬ W m 490 2 4 → W m 490 3 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b11 (t := 2) (rises (r := 490) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c450 : E m 3 3 4 → ¬ W m 490 3 3 → False :=
  fun a0 a1 => G0 490 3 3 4 lt34 lt49 a0 (f38 h) a1

theorem c451 : E m 3 3 4 → ¬ W m 490 3 4 → False :=
  fun a0 a1 => G1 490 3 3 4 lt34 lt49 a0 (f38 h) a1

theorem c452 : ¬ W m 490 3 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 => b15 (t := 3) (rises (r := 490) (i := 3) (b := 1) (by decide) (by decide) a0 (f38 h)) a1 a2

theorem c453 : E m 0 3 4 → W m 492 1 3 → False :=
  fun a0 a1 => G1 492 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c454 : ¬ W m 492 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b31 (t := 0) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c455 : W m 492 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b5 (t := 0) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c456 : E m 1 2 4 → ¬ W m 492 2 4 → W m 492 1 2 → False :=
  fun a0 a1 a2 => G3 492 1 2 4 lt24 lt49 a0 a1 a2

theorem c457 : E m 1 3 4 → W m 492 2 3 → ¬ W m 492 1 4 → False :=
  fun a0 a1 a2 => G1 492 1 3 4 lt34 lt49 a0 a1 a2

theorem c458 : ¬ W m 492 1 3 → W m 492 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b26 (t := 1) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c459 : ¬ W m 492 1 4 → W m 492 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b5 (t := 1) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c460 : E m 2 3 4 → W m 492 3 3 → ¬ W m 492 2 4 → False :=
  fun a0 a1 a2 => G1 492 2 3 4 lt34 lt49 a0 a1 a2

theorem c461 : ¬ W m 492 2 3 → W m 492 3 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b26 (t := 2) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c462 : ¬ W m 492 2 4 → W m 492 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b5 (t := 2) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c463 : E m 3 3 4 → ¬ W m 492 3 3 → False :=
  fun a0 a1 => G0 492 3 3 4 lt34 lt49 a0 (f39 h) a1

theorem c464 : E m 3 3 4 → ¬ W m 492 3 4 → False :=
  fun a0 a1 => G1 492 3 3 4 lt34 lt49 a0 (f39 h) a1

theorem c465 : ¬ W m 492 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b26 (t := 3) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 (f39 h)) a1

theorem c466 : E m 0 4 5 → ¬ W m 432 1 4 → False :=
  fun a0 a1 => G2 432 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c467 : W m 432 1 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 => b30 (t := 0) (rises (r := 432) (i := 6) (b := 4) (by decide) (by decide) bitZero a0) a1 a2

theorem c468 : E m 1 5 6 → W m 432 2 5 → ¬ W m 432 1 6 → False :=
  fun a0 a1 a2 => G1 432 1 5 6 lt56 lt69 a0 a1 a2

theorem c469 : W m 432 1 4 → ¬ W m 432 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b3 (t := 1) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c470 : E m 2 5 6 → ¬ W m 432 3 6 → W m 432 2 5 → False :=
  fun a0 a1 a2 => G3 432 2 5 6 lt56 lt69 a0 a1 a2

theorem c471 : W m 432 2 4 → ¬ W m 432 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b3 (t := 2) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c472 : ¬ W m 432 2 5 → W m 432 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b32 (t := 2) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c473 : E m 3 4 6 → W m 432 3 4 → W m 432 3 6 → False :=
  fun a0 a1 a2 => G2 432 3 4 6 lt46 lt69 a0 (f40 h) a1 a2

theorem c474 : W m 432 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b3 (t := 3) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 (f40 h)) a1 a2

theorem c475 : ¬ W m 432 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b32 (t := 3) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 (f41 h)) a1

theorem c476 : E m 0 1 2 → ¬ W m 482 1 2 → False :=
  fun a0 a1 => G3 482 0 1 2 lt12 lt29 a0 a1 rfl

theorem c477 : W m 482 1 2 → ¬ W m 482 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b31 (t := 1) (drops (r := 482) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c478 : E m 2 2 3 → ¬ W m 482 3 3 → W m 482 2 2 → False :=
  fun a0 a1 a2 => G3 482 2 2 3 lt23 lt39 a0 a1 a2

theorem c479 : W m 482 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b18 (t := 3) (drops (r := 482) (i := 3) (b := 4) (by decide) (by decide) a0 (f42 h)) a1

theorem c480 : E m 0 2 5 → ¬ W m 478 1 5 → False :=
  fun a0 a1 => G3 478 0 2 5 lt25 lt59 a0 a1 rfl

theorem c481 : E m 0 3 5 → W m 478 1 3 → False :=
  fun a0 a1 => G1 478 0 3 5 lt35 lt59 a0 a1 bitZero

theorem c482 : E m 0 4 5 → W m 478 1 4 → False :=
  fun a0 a1 => G1 478 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c483 : ¬ W m 478 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b7 (t := 0) (drops (r := 478) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c484 : W m 478 1 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b12 (t := 0) (rises (r := 478) (i := 5) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c485 : E m 1 2 4 → W m 478 2 2 → ¬ W m 478 1 4 → False :=
  fun a0 a1 a2 => G1 478 1 2 4 lt24 lt49 a0 a1 a2

theorem c486 : E m 1 3 4 → W m 478 2 3 → ¬ W m 478 1 3 → False :=
  fun a0 a1 a2 => G0 478 1 3 4 lt34 lt49 a0 a1 a2

theorem c487 : E m 1 3 4 → W m 478 2 3 → ¬ W m 478 1 4 → False :=
  fun a0 a1 a2 => G1 478 1 3 4 lt34 lt49 a0 a1 a2

theorem c488 : E m 1 3 5 → W m 478 2 3 → ¬ W m 478 1 5 → False :=
  fun a0 a1 a2 => G1 478 1 3 5 lt35 lt59 a0 a1 a2

theorem c489 : E m 1 4 5 → W m 478 2 4 → ¬ W m 478 1 4 → False :=
  fun a0 a1 a2 => G0 478 1 4 5 lt45 lt59 a0 a1 a2

theorem c490 : E m 1 4 5 → W m 478 2 4 → ¬ W m 478 1 5 → False :=
  fun a0 a1 a2 => G1 478 1 4 5 lt45 lt59 a0 a1 a2

theorem c491 : E m 1 4 5 → ¬ W m 478 2 4 → W m 478 1 4 → W m 478 1 5 → False :=
  fun a0 a1 a2 a3 => G2 478 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c492 : ¬ W m 478 1 3 → W m 478 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b15 (t := 1) (rises (r := 478) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c493 : ¬ W m 478 1 4 → W m 478 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b11 (t := 1) (rises (r := 478) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c494 : E m 2 1 2 → W m 478 3 1 → ¬ W m 478 2 2 → False :=
  fun a0 a1 a2 => G1 478 2 1 2 lt12 lt29 a0 a1 a2

theorem c495 : E m 2 2 3 → W m 478 3 2 → ¬ W m 478 2 3 → False :=
  fun a0 a1 a2 => G1 478 2 2 3 lt23 lt39 a0 a1 a2

theorem c496 : E m 2 3 4 → W m 478 3 3 → ¬ W m 478 2 3 → False :=
  fun a0 a1 a2 => G0 478 2 3 4 lt34 lt49 a0 a1 a2

theorem c497 : E m 2 3 4 → W m 478 3 3 → ¬ W m 478 2 4 → False :=
  fun a0 a1 a2 => G1 478 2 3 4 lt34 lt49 a0 a1 a2

theorem c498 : E m 2 3 5 → W m 478 3 3 → ¬ W m 478 2 3 → False :=
  fun a0 a1 a2 => G0 478 2 3 5 lt35 lt59 a0 a1 a2

theorem c499 : ¬ W m 478 2 2 → W m 478 3 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b14 (t := 2) (rises (r := 478) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c500 : ¬ W m 478 2 3 → W m 478 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b15 (t := 2) (rises (r := 478) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c501 : E m 3 1 3 → ¬ W m 478 3 1 → ¬ W m 478 3 3 → False :=
  fun a0 a1 a2 => G5 478 3 1 3 lt13 lt39 a0 (f43 h) a1 a2

theorem c502 : E m 3 2 3 → ¬ W m 478 3 3 → False :=
  fun a0 a1 => G1 478 3 2 3 lt23 lt39 a0 (f44 h) a1

theorem c503 : ¬ W m 478 3 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b14 (t := 3) (rises (r := 478) (i := 2) (b := 1) (by decide) (by decide) a0 (f44 h)) a1

theorem c504 : ¬ W m 478 3 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 => b15 (t := 3) (rises (r := 478) (i := 3) (b := 1) (by decide) (by decide) a0 (f43 h)) a1 a2

theorem c505 : ¬ W m 488 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b18 (t := 0) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c506 : W m 488 1 3 → ¬ W m 488 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b18 (t := 1) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c507 : W m 488 2 3 → ¬ W m 488 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b18 (t := 2) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c508 : W m 488 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b18 (t := 3) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 (f45 h)) a1

theorem c509 : E m 0 3 6 → W m 444 1 3 → False :=
  fun a0 a1 => G1 444 0 3 6 lt36 lt69 a0 a1 bitZero

theorem c510 : E m 0 4 6 → W m 444 1 4 → False :=
  fun a0 a1 => G1 444 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c511 : E m 0 5 6 → W m 444 1 5 → False :=
  fun a0 a1 => G1 444 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c512 : E m 1 3 5 → W m 444 2 3 → ¬ W m 444 1 3 → False :=
  fun a0 a1 a2 => G0 444 1 3 5 lt35 lt59 a0 a1 a2

theorem c513 : E m 1 3 5 → W m 444 2 3 → ¬ W m 444 1 5 → False :=
  fun a0 a1 a2 => G1 444 1 3 5 lt35 lt59 a0 a1 a2

theorem c514 : ¬ W m 444 1 3 → W m 444 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b26 (t := 1) (rises (r := 444) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c515 : ¬ W m 444 1 4 → W m 444 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b5 (t := 1) (rises (r := 444) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c516 : ¬ W m 444 2 3 → W m 444 3 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b26 (t := 2) (rises (r := 444) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c517 : ¬ W m 444 2 4 → W m 444 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b5 (t := 2) (rises (r := 444) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c518 : E m 3 3 4 → ¬ W m 444 3 3 → False :=
  fun a0 a1 => G0 444 3 3 4 lt34 lt49 a0 (f46 h) a1

theorem c519 : E m 3 3 4 → ¬ W m 444 3 4 → False :=
  fun a0 a1 => G1 444 3 3 4 lt34 lt49 a0 (f46 h) a1

theorem c520 : E m 0 2 4 → W m 483 1 4 → False :=
  fun a0 a1 => G5 483 0 2 4 lt24 lt49 a0 a1 bitZero bitZero

theorem c521 : E m 0 3 4 → W m 483 1 4 → False :=
  fun a0 a1 => G5 483 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c522 : W m 483 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b21 (t := 0) (rises (r := 483) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c523 : E m 1 3 4 → W m 483 2 4 → ¬ W m 483 1 3 → ¬ W m 483 1 4 → False :=
  fun a0 a1 a2 a3 => G5 483 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c524 : ¬ W m 483 1 4 → W m 483 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b20 (t := 1) (rises (r := 483) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c525 : E m 2 3 4 → W m 483 3 3 → ¬ W m 483 2 4 → False :=
  fun a0 a1 a2 => G1 483 2 3 4 lt34 lt49 a0 a1 a2

theorem c526 : ¬ W m 483 2 4 → W m 483 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b20 (t := 2) (rises (r := 483) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c527 : E m 3 3 4 → ¬ W m 483 3 4 → False :=
  fun a0 a1 => G1 483 3 3 4 lt34 lt49 a0 (f47 h) a1

theorem c528 : ¬ W m 483 3 3 → ¬ E m 3 0 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 a3 => b21 (t := 3) (rises (r := 483) (i := 3) (b := 0) (by decide) (by decide) a0 (f47 h)) a1 a2 a3

theorem c529 : ¬ W m 160 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → ¬ E m 0 5 8 → False :=
  fun a0 a1 a2 a3 => b24 (t := 0) (drops (r := 160) (i := 5) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c530 : W m 160 1 5 → ¬ W m 160 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → ¬ E m 1 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b24 (t := 1) (drops (r := 160) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c531 : W m 160 2 5 → ¬ W m 160 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → ¬ E m 2 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b24 (t := 2) (drops (r := 160) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c532 : E m 3 5 6 → W m 160 3 5 → False :=
  fun a0 a1 => G3 160 3 5 6 lt56 lt69 a0 (f48 h) a1

theorem c533 : E m 0 3 4 → W m 495 1 3 → False :=
  fun a0 a1 => G1 495 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c534 : W m 495 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b20 (t := 0) (rises (r := 495) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c535 : E m 1 3 4 → W m 495 2 3 → ¬ W m 495 1 4 → False :=
  fun a0 a1 a2 => G1 495 1 3 4 lt34 lt49 a0 a1 a2

theorem c536 : ¬ W m 495 1 3 → W m 495 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b21 (t := 1) (rises (r := 495) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c537 : ¬ W m 495 1 4 → W m 495 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b20 (t := 1) (rises (r := 495) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c538 : E m 2 2 3 → W m 495 3 2 → ¬ W m 495 2 3 → False :=
  fun a0 a1 a2 => G1 495 2 2 3 lt23 lt39 a0 a1 a2

theorem c539 : E m 2 2 4 → W m 495 3 2 → ¬ W m 495 2 4 → False :=
  fun a0 a1 a2 => G1 495 2 2 4 lt24 lt49 a0 a1 a2

theorem c540 : E m 2 3 4 → W m 495 3 3 → ¬ W m 495 2 3 → False :=
  fun a0 a1 a2 => G0 495 2 3 4 lt34 lt49 a0 a1 a2

theorem c541 : E m 3 1 2 → ¬ W m 495 3 2 → False :=
  fun a0 a1 => G1 495 3 1 2 lt12 lt29 a0 (f49 h) a1

theorem c542 : E m 3 1 3 → ¬ W m 495 3 3 → False :=
  fun a0 a1 => G1 495 3 1 3 lt13 lt39 a0 (f49 h) a1

theorem c543 : E m 0 1 4 → ¬ W m 466 1 1 → False :=
  fun a0 a1 => G2 466 0 1 4 lt14 lt49 a0 a1 rfl rfl

theorem c544 : E m 0 2 5 → W m 466 1 5 → False :=
  fun a0 a1 => G5 466 0 2 5 lt25 lt59 a0 a1 bitZero bitZero

theorem c545 : W m 466 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b15 (t := 0) (rises (r := 466) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c546 : E m 1 1 2 → ¬ W m 466 2 2 → W m 466 1 1 → False :=
  fun a0 a1 a2 => G3 466 1 1 2 lt12 lt29 a0 a1 a2

theorem c547 : E m 1 3 5 → W m 466 2 5 → ¬ W m 466 1 3 → ¬ W m 466 1 5 → False :=
  fun a0 a1 a2 a3 => G5 466 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c548 : E m 2 2 3 → ¬ W m 466 3 3 → W m 466 2 2 → False :=
  fun a0 a1 a2 => G3 466 2 2 3 lt23 lt39 a0 a1 a2

theorem c549 : ¬ W m 466 2 5 → W m 466 3 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b12 (t := 2) (rises (r := 466) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c550 : E m 3 4 5 → ¬ W m 466 3 5 → False :=
  fun a0 a1 => G1 466 3 4 5 lt45 lt59 a0 (f50 h) a1

theorem c551 : W m 466 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b22 (t := 3) (drops (r := 466) (i := 3) (b := 5) (by decide) (by decide) a0 (f51 h)) a1 a2

theorem c552 : E m 0 1 5 → ¬ W m 410 1 5 → False :=
  fun a0 a1 => G3 410 0 1 5 lt15 lt59 a0 a1 rfl

theorem c553 : E m 0 2 5 → W m 410 1 2 → False :=
  fun a0 a1 => G0 410 0 2 5 lt25 lt59 a0 a1 bitZero

theorem c554 : E m 0 2 5 → W m 410 1 5 → False :=
  fun a0 a1 => G5 410 0 2 5 lt25 lt59 a0 a1 bitZero bitZero

theorem c555 : E m 0 3 4 → ¬ W m 410 1 3 → False :=
  fun a0 a1 => G2 410 0 3 4 lt34 lt49 a0 a1 rfl rfl

theorem c556 : E m 0 3 4 → ¬ W m 410 1 4 → False :=
  fun a0 a1 => G3 410 0 3 4 lt34 lt49 a0 a1 rfl

theorem c557 : E m 0 4 6 → W m 410 1 4 → False :=
  fun a0 a1 => G1 410 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c558 : W m 410 1 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b14 (t := 0) (rises (r := 410) (i := 2) (b := 1) (by decide) (by decide) bitZero a0) a1

theorem c559 : E m 1 2 3 → ¬ W m 410 2 3 → W m 410 1 3 → False :=
  fun a0 a1 a2 => G4 410 1 2 3 lt23 lt39 a0 a1 a2

theorem c560 : E m 1 2 4 → W m 410 2 4 → ¬ W m 410 1 2 → ¬ W m 410 1 4 → False :=
  fun a0 a1 a2 a3 => G5 410 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c561 : E m 1 3 5 → W m 410 2 3 → ¬ W m 410 1 5 → False :=
  fun a0 a1 a2 => G1 410 1 3 5 lt35 lt59 a0 a1 a2

theorem c562 : E m 1 4 5 → ¬ W m 410 2 4 → W m 410 1 4 → W m 410 1 5 → False :=
  fun a0 a1 a2 a3 => G2 410 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c563 : E m 2 3 4 → ¬ W m 410 3 3 → W m 410 2 3 → W m 410 2 4 → False :=
  fun a0 a1 a2 a3 => G2 410 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c564 : E m 2 3 4 → W m 410 3 4 → ¬ W m 410 2 3 → ¬ W m 410 2 4 → False :=
  fun a0 a1 a2 a3 => G5 410 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c565 : E m 3 2 3 → W m 410 3 3 → False :=
  fun a0 a1 => G4 410 3 2 3 lt23 lt39 a0 (f52 h) a1

theorem c566 : E m 3 4 5 → ¬ W m 410 3 4 → False :=
  fun a0 a1 => G0 410 3 4 5 lt45 lt59 a0 (f53 h) a1

theorem c567 : E m 0 3 4 → ¬ W m 472 1 3 → False :=
  fun a0 a1 => G2 472 0 3 4 lt34 lt49 a0 a1 rfl rfl

theorem c568 : E m 0 3 5 → W m 472 1 3 → False :=
  fun a0 a1 => G1 472 0 3 5 lt35 lt59 a0 a1 bitZero

theorem c569 : E m 0 3 5 → ¬ W m 472 1 5 → False :=
  fun a0 a1 => G3 472 0 3 5 lt35 lt59 a0 a1 rfl

theorem c570 : E m 0 4 5 → W m 472 1 4 → False :=
  fun a0 a1 => G1 472 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c571 : E m 0 4 5 → ¬ W m 472 1 5 → False :=
  fun a0 a1 => G3 472 0 4 5 lt45 lt59 a0 a1 rfl

theorem c572 : ¬ W m 472 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → False :=
  fun a0 a1 a2 => b22 (t := 0) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) rfl a0) a1 a2

theorem c573 : ¬ W m 472 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b7 (t := 0) (drops (r := 472) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c574 : W m 472 1 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 => b4 (t := 0) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) bitZero a0) a1 a2

theorem c575 : E m 1 3 4 → W m 472 2 3 → ¬ W m 472 1 4 → False :=
  fun a0 a1 a2 => G1 472 1 3 4 lt34 lt49 a0 a1 a2

theorem c576 : E m 1 3 4 → ¬ W m 472 2 4 → W m 472 1 3 → False :=
  fun a0 a1 a2 => G3 472 1 3 4 lt34 lt49 a0 a1 a2

theorem c577 : E m 1 3 5 → W m 472 2 3 → ¬ W m 472 1 5 → False :=
  fun a0 a1 a2 => G1 472 1 3 5 lt35 lt59 a0 a1 a2

theorem c578 : E m 1 4 5 → W m 472 2 4 → ¬ W m 472 1 4 → False :=
  fun a0 a1 a2 => G0 472 1 4 5 lt45 lt59 a0 a1 a2

theorem c579 : E m 1 4 5 → W m 472 2 4 → ¬ W m 472 1 5 → False :=
  fun a0 a1 a2 => G1 472 1 4 5 lt45 lt59 a0 a1 a2

theorem c580 : E m 1 4 5 → ¬ W m 472 2 5 → W m 472 1 4 → False :=
  fun a0 a1 a2 => G3 472 1 4 5 lt45 lt59 a0 a1 a2

theorem c581 : W m 472 1 3 → ¬ W m 472 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b22 (t := 1) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c582 : ¬ W m 472 1 3 → W m 472 2 3 → False :=
  fun a0 a1 => b29 (t := 1) (rises (r := 472) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c583 : W m 472 1 4 → ¬ W m 472 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b7 (t := 1) (drops (r := 472) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c584 : ¬ W m 472 1 4 → W m 472 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b28 (t := 1) (rises (r := 472) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c585 : W m 472 1 5 → ¬ W m 472 2 5 → False :=
  fun a0 a1 => b33 (t := 1) (drops (r := 472) (i := 5) (b := 5) (by decide) (by decide) a0 a1)

theorem c586 : ¬ W m 472 1 5 → W m 472 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 => b4 (t := 1) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c587 : E m 2 3 4 → ¬ W m 472 3 3 → W m 472 2 3 → W m 472 2 4 → False :=
  fun a0 a1 a2 a3 => G2 472 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c588 : E m 2 3 4 → ¬ W m 472 3 4 → W m 472 2 3 → False :=
  fun a0 a1 a2 => G3 472 2 3 4 lt34 lt49 a0 a1 a2

theorem c589 : E m 2 3 4 → W m 472 3 4 → ¬ W m 472 2 3 → ¬ W m 472 2 4 → False :=
  fun a0 a1 a2 a3 => G5 472 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c590 : E m 2 3 5 → W m 472 3 3 → ¬ W m 472 2 5 → False :=
  fun a0 a1 a2 => G1 472 2 3 5 lt35 lt59 a0 a1 a2

theorem c591 : E m 2 3 5 → ¬ W m 472 3 3 → W m 472 2 3 → W m 472 2 5 → False :=
  fun a0 a1 a2 a3 => G2 472 2 3 5 lt35 lt59 a0 a1 a2 a3

theorem c592 : E m 2 3 5 → W m 472 3 5 → ¬ W m 472 2 3 → ¬ W m 472 2 5 → False :=
  fun a0 a1 a2 a3 => G5 472 2 3 5 lt35 lt59 a0 a1 a2 a3

theorem c593 : E m 2 4 5 → W m 472 3 4 → ¬ W m 472 2 4 → False :=
  fun a0 a1 a2 => G0 472 2 4 5 lt45 lt59 a0 a1 a2

theorem c594 : E m 2 4 5 → W m 472 3 4 → ¬ W m 472 2 5 → False :=
  fun a0 a1 a2 => G1 472 2 4 5 lt45 lt59 a0 a1 a2

theorem c595 : W m 472 2 3 → ¬ W m 472 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b22 (t := 2) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c596 : ¬ W m 472 2 3 → W m 472 3 3 → False :=
  fun a0 a1 => b29 (t := 2) (rises (r := 472) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c597 : ¬ W m 472 2 4 → W m 472 3 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b28 (t := 2) (rises (r := 472) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c598 : W m 472 2 5 → ¬ W m 472 3 5 → False :=
  fun a0 a1 => b33 (t := 2) (drops (r := 472) (i := 5) (b := 5) (by decide) (by decide) a0 a1)

theorem c599 : ¬ W m 472 2 5 → W m 472 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b4 (t := 2) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c600 : E m 3 3 4 → W m 472 3 3 → W m 472 3 4 → False :=
  fun a0 a1 a2 => G2 472 3 3 4 lt34 lt49 a0 (f54 h) a1 a2

theorem c601 : E m 3 3 4 → ¬ W m 472 3 3 → ¬ W m 472 3 4 → False :=
  fun a0 a1 a2 => G5 472 3 3 4 lt34 lt49 a0 (f55 h) a1 a2

theorem c602 : E m 3 3 5 → W m 472 3 3 → W m 472 3 5 → False :=
  fun a0 a1 a2 => G2 472 3 3 5 lt35 lt59 a0 (f54 h) a1 a2

theorem c603 : E m 3 4 5 → ¬ W m 472 3 4 → False :=
  fun a0 a1 => G0 472 3 4 5 lt45 lt59 a0 (f55 h) a1

theorem c604 : E m 3 4 5 → ¬ W m 472 3 5 → False :=
  fun a0 a1 => G1 472 3 4 5 lt45 lt59 a0 (f55 h) a1

theorem c605 : W m 472 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b22 (t := 3) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) a0 (f54 h)) a1 a2

theorem c606 : ¬ W m 472 3 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b28 (t := 3) (rises (r := 472) (i := 4) (b := 3) (by decide) (by decide) a0 (f55 h)) a1

theorem c607 : W m 472 3 3 → W m 472 3 4 → W m 472 3 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c600 h · a0 a1)
    have u1 := (c602 h · a0 a2)
    exact c605 h a0 u0 u1

theorem c608 : W m 472 2 3 → W m 472 2 4 → W m 472 2 5 → ¬ W m 472 3 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c587 h · a3 a0 a1)
    have u1 := (c591 h · a3 a0 a2)
    exact c595 h a0 a3 u0 u1

theorem c609 : ¬ E m 2 2 3 → ¬ W m 478 2 3 → ¬ W m 476 2 3 → W m 168 2 4 → ¬ W m 412 1 3 → ¬ W m 460 1 3 → W m 428 1 3 → W m 440 1 3 → ¬ E m 0 3 4 → ¬ E m 0 4 5 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
    have u0 := yes (c194 h · a9)
    have u1 := (c508 h · a12)
    have u2 := (c507 h · u1 a10)
    have u3 := yes (c505 h · a8)
    have u4 := yes (c506 h u3 u2 ·)
    have u5 := (c63 h u4 ·)
    have u6 := yes (c195 h u0 · u5)
    have u7 := (c323 h a2 · a0)
    have u8 := yes (c326 h u7 ·)
    have u9 := (c111 h u8 ·)
    have u10 := (c115 h u8 ·)
    have u11 := (c189 h u8 ·)
    have u12 := yes (c502 h u8 ·)
    have u13 := yes (c352 h · u9 a12)
    have u14 := yes (c382 h · u9 a12)
    have u15 := (c154 h · a12 a13 u10)
    have u16 := yes (c500 h a1 u12 · a0)
    have u17 := (c81 h u16 ·)
    have u18 := (c186 h · u11 a10 a11 u17)
    have u19 := (c153 h · u15 a10 a11 u17)
    have u20 := (c173 h u4 u18 a6 ·)
    have u21 := (c151 h u4 u19 a7 ·)
    have u22 := (c161 h · u20)
    have u23 := yes (c149 h u21 a9 ·)
    have u24 := (c343 h · u22 a8)
    have u25 := (c375 h u23 ·)
    have u26 := (c345 h u4 · a5 u24)
    have u27 := (c376 h u4 · a4 u25)
    have u28 := (c350 h · u13 u26)
    have u29 := yes (c351 h u26 u13 · a10)
    have u30 := (c380 h · u14 u27)
    have u31 := yes (c196 h u6 · u28)
    have u32 := (c92 h u29 ·)
    have u33 := (c93 h u29 ·)
    have u34 := yes (c197 h u31 ·)
    have u35 := yes (c306 h a3 · u28 u30 u32 u33)
    exact c309 h u34 u35

theorem c610 : E m 1 1 2 → ¬ E m 0 1 2 → ¬ W m 466 2 2 → ¬ W m 450 2 2 → ¬ E m 0 1 5 → ¬ E m 0 1 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c288 h a0 a3 ·)
    have u1 := (c546 h a0 a2 ·)
    have u2 := yes (c287 h u0 a1 a5 · a4)
    exact c543 h u2 u1

theorem c611 : ¬ E m 0 4 5 → W m 472 1 5 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c508 h · a4)
    have u1 := (c507 h · u0 a2)
    have u2 := (c551 h · a4 a5)
    have u3 := (c479 h · a4)
    have u4 := (c293 h · a4 a5)
    have u5 := yes (c574 h a1 · a0)
    have u6 := (c9 h · u5)
    have u7 := (c12 h · u5)
    have u8 := (c27 h · u5)
    have u9 := yes (c146 h u5 ·)
    have u10 := yes (c166 h u5 ·)
    have u11 := yes (c294 h u5 ·)
    have u12 := (c310 h u5 ·)
    have u13 := (c342 h u5 ·)
    have u14 := (c374 h u5 ·)
    have u15 := (c481 h u5 ·)
    have u16 := yes (c505 h · u7)
    have u17 := yes (c506 h u16 u1 ·)
    have u18 := (c41 h · u17)
    have u19 := (c46 h · u17)
    have u20 := (c58 h · u17)
    have u21 := yes (c299 h u17 · u11)
    have u22 := (c313 h u17 · u12)
    have u23 := (c486 h u17 · u15)
    have u24 := yes (c609 h · u23 u22 u21 u14 u13 u10 u9 u7 a0 a2 a3 a4 a5)
    have u25 := (c75 h · u24)
    have u26 := (c78 h · u24)
    have u27 := (c290 h u24 u4 ·)
    have u28 := (c478 h u24 u3 ·)
    have u29 := (c495 h u24 · u23)
    have u30 := (c548 h u24 u2 ·)
    have u31 := (c477 h · u28 u19 u20)
    have u32 := yes (c503 h u29 ·)
    have u33 := (c476 h · u31)
    have u34 := (c243 h u32 ·)
    have u35 := yes (c238 h · u33 u6)
    have u36 := (c241 h · u34 u25 u26)
    have u37 := (c610 h · u33 u30 u27 u8 u6)
    exact c239 h u35 u36 u37 u18

theorem c612 : E m 2 2 3 → ¬ W m 478 2 3 → ¬ W m 495 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c495 h a0 · a1)
    have u1 := (c538 h a0 · a2)
    have u2 := yes (c503 h u0 ·)
    exact c541 h u2 u1

theorem c613 : E m 0 4 5 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → W m 472 2 4 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c14 h · a0)
    have u1 := (c17 h · a0)
    have u2 := (c21 h · a0)
    have u3 := (c25 h · a0)
    have u4 := (c34 h · a0)
    have u5 := yes (c147 h a0 ·)
    have u6 := (c169 h a0 ·)
    have u7 := (c311 h a0 ·)
    have u8 := yes (c433 h a0 ·)
    have u9 := (c482 h a0 ·)
    have u10 := (c570 h a0 ·)
    have u11 := (c534 h · u0 u1 u2 u3)
    have u12 := (c247 h · u1 u2 u3)
    have u13 := yes (c403 h · u3 u4)
    have u14 := (c578 h · a3 u10)
    have u15 := yes (c584 h u10 a3 ·)
    have u16 := (c535 h u15 · u11)
    have u17 := (c248 h u15 · u12)
    have u18 := (c64 h u15 ·)
    have u19 := (c65 h u15 ·)
    have u20 := (c66 h u15 ·)
    have u21 := (c314 h u15 · u7)
    have u22 := yes (c406 h u15 · u13)
    have u23 := (c487 h u15 · u9)
    have u24 := yes (c439 h u8 · u14 u18 u19 u20)
    have u25 := (c612 h · u23 u16)
    have u26 := (c323 h u21 · u25)
    have u27 := yes (c326 h u26 ·)
    have u28 := (c111 h u27 ·)
    have u29 := (c115 h u27 ·)
    have u30 := yes (c257 h u27 ·)
    have u31 := yes (c193 h · u28 a4)
    have u32 := (c154 h · a4 a5 u29)
    have u33 := yes (c256 h u17 u30 · u25)
    have u34 := (c81 h u33 ·)
    have u35 := (c153 h · u32 a1 a2 u34)
    have u36 := (c151 h u15 u35 · u5)
    have u37 := yes (c148 h u36 u3 u4 ·)
    have u38 := (c168 h u37 ·)
    have u39 := (c174 h u15 · u38 u6)
    have u40 := yes (c187 h u39 u31 · a1)
    have u41 := (c182 h · u31 u39)
    have u42 := (c184 h · u31 u39)
    have u43 := (c92 h u40 ·)
    have u44 := (c93 h u40 ·)
    have u45 := yes (c414 h u22 · u41)
    have u46 := yes (c440 h u24 · u41 u42 u43 u44)
    have u47 := yes (c417 h u45 ·)
    exact c441 h u47 u46

theorem c614 : ¬ E m 2 2 3 → E m 1 3 5 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c47 h · a1)
    have u1 := (c508 h · a4)
    have u2 := (c507 h · u1 a2)
    have u3 := (c51 h · a1)
    have u4 := (c506 h · u2 u3)
    have u5 := yes (c505 h u4 ·)
    have u6 := (c453 h u5 ·)
    have u7 := (c458 h u6 · u0)
    have u8 := (c42 h · a1)
    have u9 := (c245 h u5 ·)
    have u10 := (c250 h u9 · u8 u0)
    have u11 := yes (c198 h u5 ·)
    have u12 := yes (c205 h a1 · u11)
    have u13 := (c353 h u5 ·)
    have u14 := (c164 h u5 ·)
    have u15 := yes (c145 h u5 ·)
    have u16 := (c461 h u7 · a0)
    have u17 := yes (c465 h u16 ·)
    have u18 := (c111 h u17 ·)
    have u19 := (c115 h u17 ·)
    have u20 := yes (c257 h u17 ·)
    have u21 := yes (c193 h · u18 a4)
    have u22 := (c154 h · a4 a5 u19)
    have u23 := yes (c256 h u10 u20 · a0)
    have u24 := (c81 h u23 ·)
    have u25 := (c153 h · u22 a2 a3 u24)
    have u26 := (c152 h a1 u25 u15 ·)
    have u27 := yes (c150 h u26 ·)
    have u28 := (c170 h u27 ·)
    have u29 := (c355 h u27 ·)
    have u30 := (c176 h a1 · u14 u28)
    have u31 := (c359 h a1 · u13 u29)
    have u32 := (c183 h · u21 u30)
    have u33 := (c363 h u31 · a3 u32)
    have u34 := yes (c366 h u33 a5 ·)
    have u35 := yes (c191 h u34 ·)
    have u36 := (c214 h u34 ·)
    have u37 := (c185 h · u35 u30)
    have u38 := yes (c188 h u30 u35 · a3 u32)
    have u39 := yes (c211 h u12 u36 u37 ·)
    exact c102 h u38 u39

theorem c615 : ¬ E m 2 3 4 → ¬ E m 2 3 5 → W m 472 2 4 → W m 472 2 5 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c508 h · a4)
    have u1 := (c507 h · u0 a0)
    have u2 := (c613 h · a0 a1 a2 a4 a5)
    have u3 := (c611 h u2 · a0 a1 a4 a5)
    have u4 := (c579 h · a2 u3)
    have u5 := yes (c586 h u3 a3 · u4)
    have u6 := (c39 h · u5)
    have u7 := (c42 h · u5)
    have u8 := (c47 h · u5)
    have u9 := (c51 h · u5)
    have u10 := (c506 h · u1 u9)
    have u11 := yes (c505 h u10 ·)
    have u12 := (c245 h u11 ·)
    have u13 := (c533 h u11 ·)
    have u14 := (c250 h u12 · u7 u8)
    have u15 := (c536 h u13 · u6 u7 u8)
    have u16 := yes (c614 h · u5 a0 a1 a4 a5)
    have u17 := (c538 h u16 · u15)
    have u18 := (c252 h u16 · u14)
    have u19 := (c541 h · u17)
    exact c258 h u18 u19

theorem c616 : ¬ W m 494 2 3 → E m 1 3 5 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c51 h · a1)
    have u1 := (c47 h · a1)
    have u2 := (c82 h · a2)
    have u3 := (c249 h · a0 u0)
    have u4 := (c254 h a2 · a0)
    have u5 := yes (c246 h u3 ·)
    have u6 := (c257 h · u4)
    have u7 := (c453 h u5 ·)
    have u8 := yes (c465 h · u6)
    have u9 := (c458 h u7 · u1)
    exact c461 h u9 u8 u2

theorem c617 : ¬ E m 3 2 3 → E m 1 3 5 → ¬ E m 1 4 5 → ¬ E m 0 4 5 → ¬ E m 0 3 5 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c47 h · a1)
    have u1 := (c42 h · a1)
    have u2 := yes (c616 h · a1 a5)
    have u3 := yes (c250 h · u2 u1 u0)
    have u4 := (c245 h · u3)
    have u5 := (c95 h a5 ·)
    have u6 := (c94 h a5 ·)
    have u7 := yes (c194 h · a3)
    have u8 := yes (c195 h u7 · a2)
    have u9 := yes (c196 h u8 · u6)
    have u10 := yes (c197 h u9 ·)
    have u11 := (c268 h u10 ·)
    have u12 := (c266 h · u11 u6 u5)
    have u13 := yes (c566 h u10 ·)
    have u14 := (c51 h · a1)
    have u15 := (c82 h · a5)
    have u16 := (c244 h · a0)
    have u17 := yes (c326 h · a0)
    have u18 := yes (c465 h · a0)
    have u19 := (c242 h · u16 u15)
    have u20 := yes (c323 h · u17 u15)
    have u21 := yes (c460 h a5 u18 ·)
    have u22 := (c240 h · u19 u0)
    have u23 := yes (c316 h a1 u20 ·)
    have u24 := (c237 h · u22)
    have u25 := yes (c312 h u23 · a4 a3)
    have u26 := (c558 h · u24)
    have u27 := (c4 h · u25)
    have u28 := (c554 h u25 ·)
    have u29 := (c455 h · u27 u4)
    have u30 := (c561 h a1 · u28)
    have u31 := yes (c459 h u29 u21 · u14)
    have u32 := yes (c564 h a5 u13 u30 ·)
    have u33 := (c60 h u31 ·)
    have u34 := yes (c560 h u31 u32 u26 ·)
    have u35 := (c263 h · u12 a2 u33)
    have u36 := (c557 h · u34)
    exact c261 h u35 a3 u36

theorem c618 : E m 0 2 5 → W m 492 2 4 → E m 1 3 5 → ¬ E m 1 4 5 → ¬ E m 0 4 5 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c47 h · a2)
    have u1 := (c42 h · a2)
    have u2 := yes (c616 h · a2 a5)
    have u3 := yes (c250 h · u2 u1 u0)
    have u4 := (c245 h · u3)
    have u5 := (c95 h a5 ·)
    have u6 := (c94 h a5 ·)
    have u7 := yes (c194 h · a4)
    have u8 := yes (c195 h u7 · a3)
    have u9 := yes (c196 h u8 · u6)
    have u10 := yes (c197 h u9 ·)
    have u11 := (c268 h u10 ·)
    have u12 := (c266 h · u11 u6 u5)
    have u13 := yes (c566 h u10 ·)
    have u14 := (c51 h · a2)
    have u15 := (c4 h · a0)
    have u16 := (c553 h a0 ·)
    have u17 := (c554 h a0 ·)
    have u18 := (c455 h · u15 u4)
    have u19 := (c561 h a2 · u17)
    have u20 := yes (c459 h u18 a1 · u14)
    have u21 := yes (c564 h a5 u13 u19 ·)
    have u22 := (c60 h u20 ·)
    have u23 := yes (c560 h u20 u21 u16 ·)
    have u24 := (c263 h · u12 a3 u22)
    have u25 := (c557 h · u23)
    exact c261 h u24 a4 u25

theorem c619 : E m 0 1 5 → W m 499 1 3 → ¬ E m 0 3 4 → ¬ W m 168 2 3 → E m 1 3 5 → ¬ E m 0 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c393 h · a1)
    have u1 := (c0 h · a0)
    have u2 := (c28 h a0 ·)
    have u3 := (c29 h a0 ·)
    have u4 := (c30 h a0 ·)
    have u5 := yes (c394 h a1 · u1 u0)
    have u6 := yes (c298 h · u2 u3 u4)
    have u7 := (c6 h u5 ·)
    have u8 := (c7 h u5 ·)
    have u9 := (c8 h u5 ·)
    have u10 := (c300 h a4 a3 · u6)
    exact c297 h u10 a2 a5 u7 u8 u9

theorem c620 : ¬ W m 472 1 5 → E m 2 3 4 → ¬ E m 2 3 5 → W m 472 2 4 → W m 472 2 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c94 h a1 ·)
    have u1 := (c82 h · a1)
    have u2 := (c79 h · a1)
    have u3 := (c77 h · a1)
    have u4 := (c569 h · a0)
    have u5 := (c571 h · a0)
    have u6 := (c579 h · a3 a0)
    have u7 := yes (c194 h · u5)
    have u8 := yes (c195 h u7 · u6)
    have u9 := yes (c586 h a0 a4 · u6)
    have u10 := yes (c196 h u8 · u0)
    have u11 := (c39 h · u9)
    have u12 := (c42 h · u9)
    have u13 := (c47 h · u9)
    have u14 := (c51 h · u9)
    have u15 := (c71 h u9 ·)
    have u16 := yes (c197 h u10 ·)
    have u17 := (c119 h u16 ·)
    have u18 := yes (c190 h u16 ·)
    have u19 := (c309 h u16 ·)
    have u20 := yes (c550 h u16 ·)
    have u21 := (c370 h · u17)
    have u22 := (c302 h a1 u19 ·)
    have u23 := yes (c616 h · u9 a1)
    have u24 := yes (c250 h · u23 u12 u13)
    have u25 := (c245 h · u24)
    have u26 := yes (c617 h · u9 u6 u5 u4 a1)
    have u27 := yes (c397 h u26 ·)
    have u28 := yes (c502 h u26 ·)
    have u29 := yes (c396 h · u27 u3 u2 u1)
    have u30 := yes (c500 h · u28 u2 u1)
    have u31 := yes (c395 h · u29 u11 u12 u13)
    have u32 := yes (c488 h u9 u30 ·)
    have u33 := (c393 h · u31)
    have u34 := (c619 h · u31 u25 u22 u9 u4)
    have u35 := yes (c484 h u32 u34 · u4 u5)
    have u36 := (c4 h · u35)
    have u37 := (c31 h u35 ·)
    have u38 := (c32 h u35 ·)
    have u39 := (c33 h u35 ·)
    have u40 := (c544 h u35 ·)
    have u41 := (c618 h u35 · u9 u6 u5 a1)
    have u42 := (c171 h · u36 u25)
    have u43 := yes (c454 h · u33 u36)
    have u44 := yes (c367 h · u37)
    have u45 := yes (c298 h · u37 u38 u39)
    have u46 := (c456 h · u41 u43)
    have u47 := yes (c368 h u44 · u15)
    have u48 := (c300 h u9 u22 · u45)
    have u49 := (c179 h u42 · u46 u14)
    have u50 := yes (c369 h u47 u21 ·)
    have u51 := (c296 h · u48)
    have u52 := yes (c181 h a1 u18 · u49)
    have u53 := (c100 h · u50)
    have u54 := (c101 h · u50)
    have u55 := yes (c175 h u9 u52 ·)
    have u56 := yes (c549 h · u20 u53 u54 a2 u0)
    have u57 := (c168 h · u55)
    have u58 := yes (c547 h u9 u56 · u40)
    have u59 := yes (c297 h u48 u25 u4 u57 u51 ·)
    have u60 := yes (c545 h u58 · u33)
    exact c10 h u60 u59

theorem c621 : E m 1 1 3 → ¬ E m 1 3 4 → ¬ W m 168 2 3 → W m 168 1 3 → ¬ E m 1 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c43 h a0 ·)
    have u1 := (c44 h a0 ·)
    have u2 := (c45 h a0 ·)
    exact c301 h a3 a2 a1 a4 u0 u1 u2

theorem c622 : ¬ E m 1 2 3 → ¬ E m 1 1 3 → ¬ W m 478 1 3 → ¬ W m 476 1 3 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c318 h a3 · a0)
    have u1 := (c492 h a2 · a1 a0)
    have u2 := (c320 h a4 · u0)
    have u3 := (c496 h a4 · u1)
    have u4 := yes (c326 h u2 ·)
    exact c502 h u4 u3

theorem c623 : ¬ E m 0 4 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → W m 472 1 5 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c94 h a4 ·)
    have u1 := yes (c194 h · a0)
    have u2 := yes (c574 h a3 · a0)
    have u3 := yes (c195 h u1 · a2)
    have u4 := yes (c294 h u2 ·)
    have u5 := (c310 h u2 ·)
    have u6 := (c481 h u2 ·)
    have u7 := yes (c196 h u3 · u0)
    have u8 := yes (c197 h u7 ·)
    have u9 := (c309 h u8 ·)
    have u10 := (c302 h a4 u9 ·)
    have u11 := (c303 h a4 u9 ·)
    have u12 := (c299 h · u11 u4)
    have u13 := (c621 h · u12 u10 u4 a1)
    have u14 := yes (c622 h · u13 u6 u5 a4)
    have u15 := (c48 h u14 ·)
    have u16 := (c49 h u14 ·)
    have u17 := (c50 h u14 ·)
    exact c301 h u4 u10 u12 a1 u15 u16 u17

theorem c624 : ¬ E m 0 3 4 → E m 1 3 4 → ¬ E m 0 2 4 → ¬ E m 0 1 4 → ¬ E m 0 0 4 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c273 h · a4 a3 a2 a0)
    have u1 := (c534 h · a4 a3 a2 a0)
    have u2 := (c247 h · a3 a2 a0)
    have u3 := (c275 h a1 · u0)
    have u4 := (c535 h a1 · u1)
    have u5 := (c248 h a1 · u2)
    have u6 := (c277 h a5 · u3)
    have u7 := (c540 h a5 · u4)
    have u8 := (c254 h a5 · u5)
    have u9 := (c280 h · u6)
    have u10 := (c542 h · u7)
    exact c259 h u8 u10 u9

theorem c625 : E m 0 4 5 → E m 2 3 4 → W m 472 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c14 h · a0)
    have u1 := (c17 h · a0)
    have u2 := (c21 h · a0)
    have u3 := (c570 h a0 ·)
    have u4 := yes (c584 h u3 a2 ·)
    have u5 := yes (c624 h · u4 u2 u1 u0 a1)
    exact c25 h u5 a0

theorem c626 : E m 1 3 4 → ¬ W m 478 1 3 → ¬ W m 476 1 3 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c41 h · a0)
    have u1 := (c46 h · a0)
    exact c622 h u1 u0 a1 a2 a3

theorem c627 : ¬ E m 1 2 3 → ¬ E m 0 4 5 → W m 472 1 5 → E m 2 3 4 → ¬ E m 3 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c574 h a2 · a1)
    have u1 := (c310 h u0 ·)
    have u2 := (c481 h u0 ·)
    have u3 := (c626 h · u2 u1 a3)
    have u4 := (c342 h u0 ·)
    have u5 := yes (c167 h u0 ·)
    have u6 := yes (c166 h u0 ·)
    have u7 := (c12 h · u0)
    have u8 := (c318 h u1 · a0)
    have u9 := (c348 h u4 · a0)
    have u10 := yes (c622 h a0 · u2 u1 a3)
    have u11 := (c320 h a3 · u8)
    have u12 := (c42 h u10 ·)
    have u13 := (c43 h u10 ·)
    have u14 := yes (c326 h u11 ·)
    have u15 := yes (c623 h a1 u12 · a2 a3)
    have u16 := yes (c178 h u6 · u3 u12 u13)
    have u17 := (c111 h u14 ·)
    have u18 := (c189 h u14 ·)
    have u19 := (c180 h a3 u18 u16 ·)
    have u20 := yes (c352 h · u17 a4)
    have u21 := (c177 h u15 u19 · u5)
    have u22 := yes (c349 h a3 u20 u9 ·)
    have u23 := (c161 h · u21)
    have u24 := yes (c346 h u15 u22 ·)
    exact c343 h u24 u23 u7

theorem c628 : ¬ E m 2 3 5 → W m 472 2 4 → ¬ E m 3 3 5 → W m 472 2 5 → ¬ E m 3 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c615 h · a0 a1 a3 a4 a2)
    have u1 := yes (c620 h · u0 a0 a1 a3)
    have u2 := (c625 h · u0 a1)
    have u3 := yes (c574 h u1 · u2)
    have u4 := yes (c122 h u3 ·)
    have u5 := yes (c155 h u3 ·)
    have u6 := yes (c294 h u3 ·)
    have u7 := (c310 h u3 ·)
    have u8 := yes (c354 h u3 ·)
    have u9 := (c481 h u3 ·)
    have u10 := (c626 h · u9 u7 u0)
    have u11 := yes (c627 h · u2 u1 u0 a4)
    have u12 := (c47 h u11 ·)
    have u13 := (c48 h u11 ·)
    have u14 := (c49 h u11 ·)
    have u15 := (c50 h u11 ·)
    have u16 := yes (c623 h u2 u12 · u1 u0)
    have u17 := yes (c360 h u8 · u10 u12 u13)
    have u18 := yes (c301 h u6 · u10 u12 u13 u14 u15)
    have u19 := yes (c123 h u16 · u4)
    have u20 := yes (c156 h u16 · u5)
    have u21 := yes (c361 h u0 · u17)
    have u22 := yes (c302 h u0 · u18)
    have u23 := (c309 h · u22)
    have u24 := yes (c365 h u21 u23 ·)
    have u25 := (c121 h u24 ·)
    have u26 := (c159 h u24 ·)
    have u27 := (c127 h · u25)
    have u28 := (c158 h · u26 u20)
    exact c126 h u19 u27 u28

theorem c629 : ¬ E m 1 3 4 → ¬ W m 488 2 3 → E m 2 3 5 → ¬ W m 472 2 3 → W m 472 2 4 → ¬ E m 3 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c584 h · a4 a0)
    have u1 := (c506 h · a1 a0)
    have u2 := (c570 h · u0)
    have u3 := yes (c505 h u1 ·)
    have u4 := (c12 h u3 ·)
    have u5 := yes (c198 h u3 ·)
    have u6 := (c402 h u3 ·)
    have u7 := yes (c567 h u3 ·)
    have u8 := (c405 h · u4 u2)
    have u9 := (c410 h u6 ·)
    have u10 := yes (c581 h u7 a3 a0 ·)
    have u11 := yes (c205 h u10 · u5)
    have u12 := (c407 h u10 · u6 u8)
    have u13 := yes (c209 h a2 · u11)
    have u14 := (c412 h a2 · u9 u12)
    have u15 := (c214 h · u13)
    exact c418 h u14 a5 u15

theorem c630 : E m 0 3 5 → E m 1 3 4 → E m 2 3 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c310 h a0 ·)
    have u1 := (c481 h a0 ·)
    have u2 := (c313 h a1 · u0)
    have u3 := (c486 h a1 · u1)
    have u4 := (c322 h a2 · u2)
    have u5 := (c498 h a2 · u3)
    have u6 := yes (c326 h u4 ·)
    exact c502 h u6 u5

theorem c631 : W m 472 2 4 → W m 472 2 5 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → ¬ W m 472 3 3 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c508 h · a2)
    have u1 := (c608 h · a0 a1 a4)
    have u2 := yes (c628 h · a0 a3 a1 a2)
    have u3 := (c87 h · u2)
    have u4 := (c507 h · u0 u3)
    have u5 := yes (c629 h · u4 u2 u1 a0 a3)
    have u6 := (c51 h u5 ·)
    have u7 := (c63 h u5 ·)
    have u8 := yes (c586 h · a1 u6 u7)
    have u9 := (c630 h · u5 u2)
    have u10 := yes (c574 h u8 u9 ·)
    have u11 := (c311 h u10 ·)
    have u12 := (c482 h u10 ·)
    have u13 := (c314 h u5 · u11)
    have u14 := (c487 h u5 · u12)
    have u15 := (c322 h u2 · u13)
    have u16 := (c498 h u2 · u14)
    have u17 := yes (c326 h u15 ·)
    exact c502 h u17 u16

theorem c632 : E m 1 1 4 → ¬ W m 176 2 4 → ¬ E m 1 4 5 → W m 176 1 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c55 h a0 ·)
    have u1 := (c56 h a0 ·)
    have u2 := (c57 h a0 ·)
    exact c439 h a3 a1 a2 u0 u1 u2

theorem c633 : ¬ W m 176 2 4 → W m 478 2 4 → E m 0 4 5 → ¬ E m 1 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c482 h a2 ·)
    have u1 := (c489 h · a1 u0)
    have u2 := yes (c433 h a2 ·)
    have u3 := (c632 h · a0 u1 u2)
    have u4 := yes (c493 h u0 a1 u3 · a3)
    have u5 := (c60 h u4 ·)
    have u6 := (c61 h u4 ·)
    have u7 := (c62 h u4 ·)
    exact c439 h u2 a0 u1 u5 u6 u7

theorem c634 : W m 478 2 4 → E m 0 4 5 → ¬ E m 1 3 4 → ¬ E m 2 4 8 → ¬ E m 2 4 7 → ¬ E m 2 4 6 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c36 h a1 ·)
    have u1 := (c26 h a1 ·)
    have u2 := (c467 h · u1 u0)
    have u3 := (c436 h · u1 u0)
    have u4 := (c482 h a1 ·)
    have u5 := yes (c466 h a1 ·)
    have u6 := yes (c260 h a1 ·)
    have u7 := (c489 h · a0 u4)
    have u8 := yes (c633 h · a0 a1 a2)
    have u9 := (c438 h · u8 u3)
    have u10 := yes (c440 h u8 · a6 a5 a4 a3)
    have u11 := yes (c469 h u5 · u7 u9)
    have u12 := (c441 h · u10)
    have u13 := yes (c471 h u11 · a6 a5)
    have u14 := yes (c475 h · u12)
    have u15 := yes (c474 h u13 u12 ·)
    have u16 := (c473 h u15 u13 ·)
    have u17 := yes (c472 h · u14 a6)
    have u18 := (c121 h u15 ·)
    have u19 := (c470 h · u16 u17)
    have u20 := (c468 h · u17 u2)
    have u21 := (c269 h · u18)
    have u22 := (c267 h · u21 u19)
    exact c264 h u6 u22 u20

theorem c635 : E m 0 4 5 → ¬ E m 1 3 4 → E m 2 3 4 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c97 h a2 ·)
    have u1 := (c96 h a2 ·)
    have u2 := (c95 h a2 ·)
    have u3 := (c311 h a0 ·)
    have u4 := (c482 h a0 ·)
    have u5 := (c634 h · a0 a1 u0 u1 u2 a3)
    have u6 := (c497 h a2 · u5)
    have u7 := (c502 h · u6)
    have u8 := yes (c504 h u6 · u7)
    have u9 := yes (c501 h u8 · u6)
    have u10 := yes (c326 h · u7)
    have u11 := (c110 h · u8)
    have u12 := yes (c321 h a2 u10 ·)
    have u13 := yes (c503 h · u11)
    have u14 := yes (c319 h u3 u12 · a1)
    have u15 := (c485 h u14 · u4)
    have u16 := yes (c499 h u15 u13 ·)
    exact c494 h u16 u9 u15

theorem c636 : ¬ W m 478 2 4 → E m 1 4 5 → ¬ E m 0 4 5 → ¬ E m 0 3 5 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c483 h · a2)
    have u1 := (c491 h a1 a0 u0 ·)
    have u2 := (c497 h a4 · a0)
    have u3 := (c480 h · u1)
    have u4 := (c502 h · u2)
    have u5 := (c312 h · u3 a3 a2)
    have u6 := yes (c326 h · u4)
    have u7 := (c317 h a1 · u5)
    exact c321 h a4 u6 u7

theorem c637 : ¬ E m 3 2 3 → ¬ E m 0 3 4 → E m 1 4 5 → ¬ E m 0 4 5 → ¬ E m 1 3 4 → ¬ E m 0 3 5 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c59 h · a2)
    have u1 := yes (c326 h · a0)
    have u2 := yes (c465 h · a0)
    have u3 := yes (c321 h a6 u1 ·)
    have u4 := yes (c460 h a6 u2 ·)
    have u5 := yes (c317 h a2 u3 ·)
    have u6 := yes (c459 h · u4 u0 a4)
    have u7 := yes (c312 h u5 · a5 a3)
    have u8 := yes (c455 h u6 · a1)
    exact c4 h u8 u7

theorem c638 : ¬ E m 0 3 4 → E m 1 4 5 → ¬ E m 1 3 4 → ¬ E m 0 3 5 → E m 2 3 4 → ¬ E m 2 4 5 → ¬ E m 3 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c635 h · a2 a4 a5)
    have u1 := yes (c636 h · a1 u0 a3 a4)
    have u2 := yes (c490 h a1 u1 ·)
    have u3 := (c59 h · a1)
    have u4 := (c54 h · a1)
    have u5 := (c52 h · a1)
    have u6 := (c405 h · a3 u0)
    have u7 := (c97 h a4 ·)
    have u8 := (c96 h a4 ·)
    have u9 := (c95 h a4 ·)
    have u10 := (c87 h a4 ·)
    have u11 := (c404 h · a0)
    have u12 := (c408 h a1 · u11 u6)
    have u13 := (c415 h u12 · u10 a5)
    have u14 := yes (c418 h u13 a6 ·)
    have u15 := (c441 h u14 ·)
    have u16 := (c440 h · u15 a5 u9 u8 u7)
    have u17 := yes (c637 h · a0 a1 u0 a2 a3 a4)
    have u18 := yes (c257 h u17 ·)
    have u19 := yes (c280 h u17 ·)
    have u20 := yes (c255 h a4 u18 ·)
    have u21 := yes (c278 h a4 u19 ·)
    have u22 := yes (c251 h · u20 u4 u3 a2)
    have u23 := yes (c276 h · u21 u5 u4 u3 a2)
    have u24 := (c270 h · u23)
    have u25 := yes (c247 h u22 · u24 a0)
    have u26 := (c1 h u25 ·)
    have u27 := (c18 h u25 ·)
    have u28 := (c19 h u25 ·)
    have u29 := (c20 h u25 ·)
    have u30 := yes (c484 h u2 u26 · a3 u0)
    have u31 := yes (c434 h · u0 u27 u28 u29)
    have u32 := (c31 h u30 ·)
    have u33 := (c32 h u30 ·)
    have u34 := (c33 h u30 ·)
    have u35 := (c437 h a1 u16 u31 ·)
    exact c435 h u35 u32 u33 u34

theorem c639 : E m 0 2 5 → E m 3 2 3 → W m 412 1 4 → W m 412 1 3 → ¬ W m 491 1 3 → ¬ W m 494 1 3 → ¬ E m 1 3 5 → E m 1 4 5 → ¬ E m 1 3 4 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c77 h · a9)
    have u1 := (c79 h · a9)
    have u2 := (c82 h · a9)
    have u3 := yes (c280 h a1 ·)
    have u4 := yes (c279 h · u3 u0 u1 u2)
    have u5 := yes (c257 h a1 ·)
    have u6 := yes (c256 h · u5 u1 u2)
    have u7 := (c381 h a1 ·)
    have u8 := (c2 h · a0)
    have u9 := (c3 h · a0)
    have u10 := yes (c371 h a0 ·)
    have u11 := (c272 h · u8 u9)
    have u12 := yes (c377 h a7 · a2 u10)
    have u13 := (c274 h · u4 u11 a4)
    have u14 := (c379 h a9 u7 · u12)
    have u15 := yes (c250 h a5 u6 · u13)
    have u16 := yes (c378 h a3 u14 a8 a6 ·)
    exact c43 h u15 u16

theorem c640 : E m 3 2 3 → W m 410 1 4 → W m 410 1 3 → W m 412 1 4 → W m 412 1 3 → ¬ W m 460 1 3 → ¬ W m 491 1 3 → ¬ W m 494 1 3 → ¬ E m 1 3 5 → E m 1 4 5 → ¬ E m 0 4 5 → ¬ E m 1 3 4 → ¬ E m 0 3 5 → E m 2 3 4 → ¬ E m 3 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
    have u0 := yes (c636 h · a9 a10 a12 a13)
    have u1 := yes (c490 h a9 u0 ·)
    have u2 := (c111 h a0 ·)
    have u3 := (c565 h a0 ·)
    have u4 := yes (c352 h · u2 a14)
    have u5 := (c639 h · a0 a3 a4 a6 a7 a8 a9 a11 a13)
    have u6 := (c344 h · u5 a12 a10)
    have u7 := yes (c484 h u1 · u5 a12 a10)
    have u8 := (c347 h a9 · u6)
    have u9 := yes (c552 h u7 ·)
    have u10 := yes (c349 h a13 u4 · u8)
    have u11 := yes (c562 h a9 · a1 u9)
    have u12 := yes (c348 h a5 u10 ·)
    have u13 := (c563 h a13 u3 · u11)
    exact c559 h u12 u13 a2

theorem c641 : ¬ W m 472 2 4 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → W m 472 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c593 h · a3 a0)
    have u1 := yes (c597 h a0 a3 ·)
    have u2 := (c82 h · u1)
    have u3 := yes (c589 h u1 a3 · a0)
    have u4 := yes (c582 h · u3)
    have u5 := (c568 h · u4)
    have u6 := (c576 h · a0 u4)
    have u7 := (c635 h · u6 u1 u0)
    have u8 := yes (c573 h · u7)
    have u9 := (c574 h · u5 u7)
    have u10 := yes (c583 h u8 a0 ·)
    have u11 := (c577 h · u3 u9)
    have u12 := yes (c638 h · u10 u6 u5 u1 u0 a2)
    have u13 := yes (c128 h u12 ·)
    have u14 := yes (c165 h u12 ·)
    have u15 := yes (c198 h u12 ·)
    have u16 := (c245 h u12 ·)
    have u17 := (c271 h u12 ·)
    have u18 := (c341 h u12 ·)
    have u19 := yes (c372 h u12 ·)
    have u20 := yes (c373 h u12 ·)
    have u21 := (c453 h u12 ·)
    have u22 := yes (c555 h u12 ·)
    have u23 := yes (c556 h u12 ·)
    have u24 := (c640 h · u23 u22 u20 u19 u18 u17 u16 u11 u10 u7 u6 u5 u1 a1)
    have u25 := yes (c326 h · u24)
    have u26 := yes (c465 h · u24)
    have u27 := yes (c321 h u1 u25 ·)
    have u28 := yes (c461 h · u26 u2)
    have u29 := yes (c317 h u10 u27 ·)
    have u30 := yes (c458 h u21 u28 ·)
    have u31 := yes (c312 h u29 · u5 u7)
    have u32 := (c48 h u30 ·)
    have u33 := (c49 h u30 ·)
    have u34 := yes (c162 h u31 ·)
    have u35 := yes (c163 h u31 ·)
    have u36 := yes (c206 h u15 · u6 u11 u32 u33)
    have u37 := yes (c135 h u13 · u6 u11 u32)
    have u38 := yes (c172 h u30 · u34)
    have u39 := yes (c177 h u10 · u14 u35)
    have u40 := yes (c207 h u1 · u36)
    have u41 := yes (c136 h u1 · u37)
    have u42 := yes (c180 h u1 · u38 u39)
    have u43 := (c213 h · u40)
    have u44 := yes (c143 h u41 u43 ·)
    have u45 := yes (c192 h u42 a1 a2 ·)
    exact c120 h u45 u44

theorem c642 : E m 1 2 3 → W m 280 1 3 → ¬ E m 1 3 4 → ¬ W m 280 2 3 → ¬ E m 1 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c48 h a0 ·)
    have u1 := (c49 h a0 ·)
    exact c206 h a1 a3 a2 a4 u0 u1

theorem c643 : ¬ E m 1 3 4 → ¬ W m 280 2 3 → ¬ E m 1 3 5 → ¬ W m 488 2 3 → ¬ E m 2 2 3 → ¬ E m 2 1 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c506 h · a3 a0)
    have u1 := yes (c505 h u0 ·)
    have u2 := yes (c198 h u1 ·)
    have u3 := (c245 h u1 ·)
    have u4 := (c453 h u1 ·)
    have u5 := (c642 h · u2 a0 a1 a2)
    have u6 := (c458 h u4 · u5)
    have u7 := (c461 h u6 · a4)
    have u8 := yes (c465 h u7 ·)
    have u9 := yes (c257 h u8 ·)
    have u10 := yes (c256 h · u9 a5 a4)
    have u11 := yes (c250 h u3 u10 · u5)
    have u12 := (c43 h u11 ·)
    have u13 := (c44 h u11 ·)
    exact c206 h u2 a1 a0 a2 u12 u13

theorem c644 : E m 0 3 4 → E m 1 3 4 → ¬ W m 280 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c198 h a0 ·)
    have u1 := yes (c199 h a0 ·)
    exact c204 h a1 a2 u0 u1

theorem c645 : E m 0 1 4 → ¬ W m 280 1 4 → ¬ E m 0 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c18 h a0 ·)
    have u1 := (c19 h a0 ·)
    exact c203 h a1 a2 u0 u1

theorem c646 : ¬ E m 0 2 4 → ¬ E m 0 1 4 → ¬ E m 0 3 4 → E m 1 3 4 → ¬ E m 2 2 3 → ¬ E m 2 1 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c455 h · a0 a2)
    have u1 := (c247 h · a1 a0 a2)
    have u2 := (c457 h a3 · u0)
    have u3 := (c248 h a3 · u1)
    have u4 := (c461 h u2 · a4)
    have u5 := (c256 h u3 · a5 a4)
    have u6 := yes (c465 h u4 ·)
    exact c257 h u6 u5

theorem c647 : ¬ W m 280 1 4 → ¬ E m 0 3 4 → E m 1 3 4 → ¬ E m 2 2 3 → ¬ E m 2 1 3 → ¬ E m 0 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c645 h · a0 a5)
    have u1 := yes (c646 h · u0 a1 a2 a3 a4)
    have u2 := (c22 h u1 ·)
    have u3 := (c23 h u1 ·)
    exact c203 h a0 a5 u2 u3

theorem c648 : ¬ E m 3 3 4 → ¬ E m 3 3 5 → W m 472 3 4 → W m 472 3 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c607 h · a2 a3)
    have u1 := (c508 h · a0)
    have u2 := yes (c641 h · a0 a1 a2)
    have u3 := (c631 h u2 · a0 a1 u0)
    have u4 := (c585 h · u3)
    have u5 := (c594 h · a2 u3)
    have u6 := (c571 h · u4)
    have u7 := (c579 h · u2 u4)
    have u8 := yes (c599 h u3 a3 · u5)
    have u9 := yes (c194 h · u6)
    have u10 := yes (c195 h u9 · u7)
    have u11 := (c80 h · u8)
    have u12 := (c83 h · u8)
    have u13 := (c87 h · u8)
    have u14 := yes (c592 h u8 a3 · u3)
    have u15 := yes (c196 h u10 · u5)
    have u16 := (c507 h · u1 u13)
    have u17 := (c577 h · u14 u4)
    have u18 := yes (c197 h u15 ·)
    have u19 := (c214 h u18 ·)
    have u20 := (c268 h u18 ·)
    have u21 := (c208 h u8 u19 ·)
    have u22 := yes (c643 h · u21 u17 u16 u12 u11)
    have u23 := (c64 h u22 ·)
    have u24 := (c65 h u22 ·)
    have u25 := (c66 h u22 ·)
    have u26 := (c644 h · u22 u21)
    have u27 := yes (c647 h · u26 u22 u12 u11 u6)
    have u28 := (c201 h · u27)
    have u29 := (c202 h · u27)
    have u30 := yes (c261 h · u6 u28)
    have u31 := yes (c332 h · u6 u28 u29)
    have u32 := yes (c263 h u30 · u7 u23)
    have u33 := yes (c334 h u31 · u7 u23 u24)
    have u34 := yes (c266 h u32 u20 u5 ·)
    have u35 := yes (c337 h u34 · u33)
    have u36 := yes (c340 h u35 ·)
    have u37 := (c330 h u36 ·)
    have u38 := (c329 h u34 u37 ·)
    have u39 := (c328 h · u38 u7 u23 u24 u25)
    have u40 := yes (c327 h u39 u6 u28 u29 ·)
    have u41 := (c20 h · u40)
    have u42 := (c24 h · u40)
    exact c646 h u42 u41 u26 u22 u12 u11

theorem c649 : W m 280 1 4 → E m 1 3 4 → ¬ W m 464 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c65 h a1 ·)
    have u1 := (c64 h a1 ·)
    have u2 := (c63 h a1 ·)
    have u3 := (c200 h · a0)
    have u4 := (c201 h · a0)
    have u5 := (c202 h · a0)
    have u6 := yes (c194 h · u3)
    have u7 := yes (c261 h · u3 u4)
    have u8 := yes (c332 h · u3 u4 u5)
    have u9 := yes (c195 h u6 · u2)
    have u10 := yes (c263 h u7 · u2 u1)
    have u11 := yes (c334 h u8 · u2 u1 u0)
    have u12 := yes (c196 h u9 a2 ·)
    have u13 := yes (c265 h u12 · u10)
    have u14 := yes (c336 h u12 · u11)
    have u15 := yes (c269 h u13 ·)
    exact c339 h u15 u14

theorem c650 : ¬ E m 0 4 5 → ¬ E m 0 3 4 → E m 1 3 4 → E m 3 3 4 → W m 472 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c117 h a3 ·)
    have u1 := (c197 h · u0)
    have u2 := (c649 h · a2 u1)
    have u3 := (c63 h a2 ·)
    have u4 := (c51 h a2 ·)
    have u5 := yes (c527 h a3 ·)
    have u6 := yes (c236 h a3 ·)
    have u7 := yes (c194 h · a0)
    have u8 := (c645 h · u2 a0)
    have u9 := yes (c195 h u7 · u3)
    have u10 := yes (c196 h u9 u1 ·)
    have u11 := (c88 h · u10)
    have u12 := (c89 h · u10)
    have u13 := (c91 h · u10)
    have u14 := (c94 h · u10)
    have u15 := yes (c231 h u10 u6 ·)
    have u16 := yes (c594 h u10 a4 ·)
    have u17 := yes (c526 h · u5 u11 u12 u13 u14)
    have u18 := yes (c586 h · u16 u4 u3)
    have u19 := yes (c574 h u18 · a0)
    have u20 := (c5 h · u19)
    have u21 := (c9 h · u19)
    have u22 := (c11 h · u19)
    have u23 := (c217 h u19 ·)
    have u24 := (c522 h · u20 u21 u22)
    have u25 := yes (c222 h a2 u15 u23 ·)
    have u26 := yes (c523 h a2 u17 u24 ·)
    have u27 := yes (c220 h u25 u8 · a1)
    exact c520 h u27 u26

theorem c651 : ¬ E m 0 3 4 → E m 1 3 4 → E m 3 3 4 → W m 472 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c324 h a2 ·)
    have u1 := yes (c650 h · a0 a1 a2 a3)
    have u2 := (c14 h · u1)
    have u3 := (c17 h · u1)
    have u4 := (c21 h · u1)
    have u5 := (c311 h u1 ·)
    have u6 := (c482 h u1 ·)
    have u7 := (c534 h · u2 u3 u4 a0)
    have u8 := (c314 h a1 · u5)
    have u9 := (c487 h a1 · u6)
    have u10 := (c535 h a1 · u7)
    have u11 := yes (c323 h u8 u0 ·)
    exact c612 h u11 u9 u10

theorem c652 : E m 1 3 4 → E m 3 3 4 → W m 472 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c117 h a1 ·)
    have u1 := (c197 h · u0)
    have u2 := (c649 h · a0 u1)
    have u3 := yes (c651 h · a0 a1 a2)
    exact c199 h u3 u2

theorem c653 : E m 2 2 3 → E m 0 3 4 → ¬ E m 1 3 4 → ¬ W m 472 3 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c567 h a1 ·)
    have u1 := (c533 h a1 ·)
    have u2 := (c245 h a1 ·)
    have u3 := (c82 h a0 ·)
    have u4 := (c83 h a0 ·)
    have u5 := (c595 h · a3 u3 u4)
    have u6 := yes (c581 h u0 u5 a2 ·)
    have u7 := (c39 h · u6)
    have u8 := (c42 h · u6)
    have u9 := (c47 h · u6)
    have u10 := (c250 h u2 · u8 u9)
    have u11 := (c536 h u1 · u7 u8 u9)
    have u12 := (c252 h a0 · u10)
    have u13 := (c538 h a0 · u11)
    have u14 := yes (c258 h u12 ·)
    exact c541 h u14 u13

theorem c654 : E m 0 3 4 → ¬ E m 1 3 4 → W m 456 3 5 → W m 492 3 3 → ¬ W m 408 3 4 → ¬ W m 472 3 3 → W m 472 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c12 h a0 ·)
    have u1 := (c25 h a0 ·)
    have u2 := yes (c128 h a0 ·)
    have u3 := (c402 h a0 ·)
    have u4 := (c453 h a0 ·)
    have u5 := yes (c567 h a0 ·)
    have u6 := (c574 h · u0 u1)
    have u7 := (c405 h · u0 u1)
    have u8 := (c410 h u3 ·)
    have u9 := (c653 h · a0 a1 a5)
    have u10 := yes (c461 h · a3 u9)
    have u11 := yes (c458 h u4 u10 ·)
    have u12 := (c47 h u11 ·)
    have u13 := (c48 h u11 ·)
    have u14 := yes (c581 h u5 · a1 u12)
    have u15 := yes (c135 h u2 · a1 u12 u13)
    have u16 := (c136 h · a4 u15)
    have u17 := yes (c597 h · a6 u16)
    have u18 := yes (c595 h u14 a5 u16 ·)
    have u19 := (c579 h · u17 u6)
    have u20 := yes (c412 h u18 a2 u8 ·)
    exact c411 h u7 u20 u12 u19

theorem c655 : E m 2 3 5 → ¬ E m 0 4 5 → W m 472 2 4 → ¬ W m 464 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c194 h · a1)
    have u1 := (c103 h a0 ·)
    have u2 := (c196 h · a3 u1)
    have u3 := yes (c195 h u0 u2 ·)
    have u4 := yes (c579 h u3 a2 ·)
    have u5 := yes (c574 h u4 · a1)
    have u6 := yes (c122 h u5 ·)
    have u7 := yes (c155 h u5 ·)
    have u8 := yes (c123 h u3 · u6)
    have u9 := yes (c156 h u3 · u7)
    have u10 := yes (c125 h a0 · u8)
    have u11 := yes (c157 h a0 · u9)
    have u12 := yes (c127 h u10 ·)
    exact c160 h u12 u11

theorem c656 : ¬ E m 2 3 4 → ¬ E m 1 3 5 → W m 476 2 3 → ¬ E m 2 2 3 → ¬ E m 0 3 4 → ¬ E m 1 3 4 → ¬ W m 464 3 4 → W m 474 3 3 → ¬ W m 424 3 3 → ¬ W m 450 3 3 → ¬ W m 472 3 3 → W m 472 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    have u0 := yes (c597 h · a11 a0)
    have u1 := yes (c584 h · u0 a5)
    have u2 := (c570 h · u1)
    have u3 := (c655 h · u2 u0 a6)
    have u4 := (c595 h · a10 a0 u3)
    have u5 := (c291 h · a9 a0 u3)
    have u6 := (c581 h · u4 a5 a1)
    have u7 := yes (c572 h u6 a4 ·)
    have u8 := (c310 h u7 ·)
    have u9 := yes (c354 h u7 ·)
    have u10 := (c422 h u7 ·)
    have u11 := yes (c318 h u8 a2 ·)
    have u12 := (c48 h u11 ·)
    have u13 := (c289 h u11 u5 ·)
    have u14 := yes (c360 h u9 · a5 a1 u12)
    have u15 := (c286 h · u13)
    have u16 := yes (c362 h u14 a8 a0 u3 ·)
    have u17 := (c423 h · u15)
    have u18 := (c81 h · u16)
    have u19 := (c426 h u11 · u17 u10)
    exact c431 h u19 a7 u18 a3

theorem c657 : E m 2 3 4 → ¬ E m 0 3 4 → ¬ E m 1 3 4 → ¬ W m 464 3 4 → W m 492 3 3 → W m 490 3 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c94 h a0 ·)
    have u1 := yes (c447 h a0 a5 ·)
    have u2 := yes (c460 h a0 a4 ·)
    have u3 := (c635 h · a2 a0 u0)
    have u4 := (c196 h · a3 u0)
    have u5 := yes (c194 h · u3)
    have u6 := yes (c195 h u5 u4 ·)
    have u7 := (c54 h · u6)
    have u8 := (c59 h · u6)
    have u9 := yes (c446 h · u1 u7 u8 a2)
    have u10 := yes (c459 h · u2 u8 a2)
    have u11 := (c442 h · u9)
    exact c455 h u10 u11 a1

theorem c658 : ¬ E m 2 2 3 → ¬ E m 2 3 4 → ¬ E m 0 3 4 → ¬ E m 1 3 4 → ¬ W m 464 3 4 → W m 444 3 3 → W m 474 3 3 → ¬ W m 424 3 3 → W m 476 3 3 → ¬ W m 450 3 3 → ¬ W m 472 3 3 → W m 472 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    have u0 := yes (c597 h · a11 a1)
    have u1 := yes (c584 h · u0 a3)
    have u2 := (c570 h · u1)
    have u3 := (c655 h · u2 u0 a4)
    have u4 := yes (c323 h · a8 a0)
    have u5 := yes (c516 h · a5 a0)
    have u6 := yes (c656 h a1 · u4 a0 a2 a3 a4 a6 a7 a9 a10 a11)
    have u7 := yes (c315 h u6 u4 ·)
    have u8 := yes (c512 h u6 u5 ·)
    have u9 := yes (c316 h u6 u4 ·)
    have u10 := yes (c513 h u6 u5 ·)
    have u11 := (c310 h · u7)
    have u12 := (c509 h · u8)
    have u13 := yes (c312 h u9 · u11 u2)
    have u14 := (c511 h · u10)
    have u15 := yes (c356 h · a2 u11 u12)
    have u16 := (c421 h u13 ·)
    have u17 := yes (c357 h · u14)
    have u18 := yes (c358 h u6 · u15 u17)
    have u19 := (c428 h u6 · u16)
    have u20 := yes (c362 h u18 a7 a1 u3 ·)
    have u21 := yes (c431 h u19 a6 · a0)
    exact c81 h u21 u20

theorem c659 : E m 0 2 5 → E m 1 3 5 → W m 492 2 4 → E m 2 2 3 → ¬ E m 0 3 4 → ¬ E m 1 3 4 → W m 474 3 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c4 h · a0)
    have u1 := (c420 h a0 ·)
    have u2 := (c421 h a0 ·)
    have u3 := (c455 h · u0 a4)
    have u4 := (c428 h a1 · u2)
    have u5 := yes (c459 h u3 a2 · a5)
    have u6 := yes (c430 h a3 a6 · u4)
    exact c427 h u5 u6 u1

theorem c660 : E m 1 2 4 → ¬ W m 462 2 1 → W m 474 2 2 → E m 1 3 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c67 h · a3)
    have u1 := (c42 h · a3)
    have u2 := (c38 h · a0)
    have u3 := (c53 h · a0)
    have u4 := yes (c427 h a0 a2 ·)
    have u5 := (c225 h · a1 u2 u1 u3 u0)
    have u6 := yes (c423 h u4 ·)
    exact c215 h u6 u5

theorem c661 : ¬ W m 474 2 3 → ¬ E m 0 3 5 → W m 490 2 4 → ¬ E m 2 1 5 → ¬ E m 2 1 4 → E m 1 3 5 → W m 492 2 4 → E m 2 2 3 → ¬ E m 0 4 5 → ¬ E m 0 3 4 → ¬ E m 1 3 4 → W m 474 3 3 → W m 462 3 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    have u0 := yes (c424 h · a9 a1)
    have u1 := (c659 h · a5 a6 a7 a9 a10 a11)
    have u2 := (c78 h · a7)
    have u3 := (c75 h · a7)
    have u4 := (c429 h a5 a0 u0 ·)
    have u5 := yes (c430 h a7 a11 · a0)
    have u6 := (c419 h · u4)
    have u7 := (c484 h · u6 u1 a1 a8)
    have u8 := (c221 h · u6 u1 a1 a8)
    have u9 := (c488 h a5 · u7)
    have u10 := (c223 h a5 · u8)
    have u11 := (c495 h a7 · u9)
    have u12 := yes (c228 h a7 a12 · u10)
    have u13 := yes (c503 h u11 ·)
    have u14 := (c234 h u13 ·)
    have u15 := (c232 h · u14 u3 u2 a4 a3)
    have u16 := (c660 h · u15 u5 a5)
    have u17 := yes (c459 h · a6 u16 a10)
    have u18 := yes (c455 h u17 · a9)
    have u19 := (c216 h u18 ·)
    have u20 := (c442 h u18 ·)
    have u21 := yes (c226 h u19 u12 ·)
    have u22 := yes (c446 h u20 a2 · u16 a10)
    exact c37 h u21 u22

theorem c662 : E m 0 1 5 → ¬ E m 2 5 8 → ¬ E m 2 5 7 → ¬ E m 2 5 6 → ¬ E m 1 5 8 → ¬ E m 1 5 7 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c28 h a0 ·)
    have u1 := (c29 h a0 ·)
    have u2 := (c30 h a0 ·)
    have u3 := yes (c367 h · u0)
    have u4 := yes (c529 h · u0 u1 u2)
    have u5 := yes (c368 h u3 · a6)
    have u6 := yes (c530 h u4 · a6 a5 a4)
    have u7 := yes (c369 h u5 · a3)
    have u8 := yes (c531 h u6 · a3 a2 a1)
    have u9 := yes (c370 h u7 ·)
    exact c532 h u9 u8

theorem c663 : ¬ E m 0 3 5 → ¬ E m 0 1 5 → W m 490 2 4 → ¬ E m 2 1 5 → ¬ E m 2 1 4 → E m 1 3 5 → W m 492 2 4 → E m 2 2 3 → ¬ E m 0 4 5 → ¬ E m 0 3 4 → ¬ E m 1 3 4 → W m 474 3 3 → W m 462 3 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    have u0 := (c659 h · a5 a6 a7 a9 a10 a11)
    have u1 := yes (c661 h · a0 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)
    have u2 := (c425 h · a1 u0 a0 a8)
    exact c428 h a5 u1 u2

theorem c664 : E m 1 3 5 → ¬ W m 168 2 3 → W m 492 2 4 → E m 2 2 3 → ¬ E m 0 4 5 → ¬ E m 2 3 4 → ¬ E m 0 3 4 → ¬ E m 1 3 4 → ¬ W m 464 3 4 → W m 490 3 4 → W m 474 3 3 → W m 462 3 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    have u0 := (c76 h a3 ·)
    have u1 := yes (c194 h · a4)
    have u2 := (c70 h a0 ·)
    have u3 := (c71 h a0 ·)
    have u4 := (c72 h a0 ·)
    have u5 := (c73 h a0 ·)
    have u6 := yes (c195 h u1 · u2)
    have u7 := yes (c196 h u6 a8 ·)
    have u8 := (c89 h · u7)
    have u9 := (c99 h · u7)
    have u10 := (c107 h u7 ·)
    have u11 := (c108 h u7 ·)
    have u12 := (c109 h u7 ·)
    have u13 := yes (c449 h · a9 u8 u0 a5)
    have u14 := (c662 h · u12 u11 u10 u5 u4 u3)
    have u15 := yes (c663 h · u14 u13 u9 u8 a0 a2 a3 a4 a6 a7 a10 a11)
    have u16 := yes (c294 h u15 ·)
    have u17 := yes (c295 h u15 ·)
    exact c300 h a0 a1 u16 u17

theorem c665 : ¬ E m 3 3 5 → W m 472 3 4 → W m 472 3 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c607 h · a1 a2)
    have u1 := yes (c648 h · a0 a1 a2)
    have u2 := (c117 h u1 ·)
    have u3 := (c141 h u1 ·)
    have u4 := yes (c235 h u1 ·)
    have u5 := (c292 h u1 ·)
    have u6 := (c307 h u1 ·)
    have u7 := yes (c324 h u1 ·)
    have u8 := (c364 h u1 ·)
    have u9 := (c392 h u1 ·)
    have u10 := yes (c432 h u1 ·)
    have u11 := yes (c450 h u1 ·)
    have u12 := yes (c451 h u1 ·)
    have u13 := yes (c463 h u1 ·)
    have u14 := yes (c464 h u1 ·)
    have u15 := yes (c518 h u1 ·)
    have u16 := (c197 h · u2)
    have u17 := yes (c144 h · a0 u2)
    have u18 := yes (c418 h · a0 u2)
    have u19 := (c652 h · u1 a1)
    have u20 := (c654 h · u19 u18 u13 u3 u0 a1)
    have u21 := (c657 h · u20 u19 u16 u13 u11)
    have u22 := yes (c597 h · a1 u21)
    have u23 := yes (c584 h · u22 u19)
    have u24 := (c570 h · u23)
    have u25 := yes (c194 h · u24)
    have u26 := (c655 h · u24 u22 u16)
    have u27 := (c595 h · u0 u21 u26)
    have u28 := yes (c658 h · u21 u20 u19 u16 u15 u10 u8 u7 u5 u0 a1)
    have u29 := (c76 h u28 ·)
    have u30 := (c84 h u28 ·)
    have u31 := (c85 h u28 ·)
    have u32 := (c86 h u28 ·)
    have u33 := yes (c462 h · u14 u29 u21)
    have u34 := (c391 h · u9 u21 u26 u30 u31 u32)
    have u35 := (c305 h · u6 u21 u26 u30 u31 u32)
    have u36 := (c362 h · u8 u21 u26 u30)
    have u37 := (c664 h · u35 u33 u28 u24 u21 u20 u19 u16 u12 u10 u4)
    have u38 := (c581 h · u27 u19 u37)
    have u39 := yes (c572 h u38 u20 ·)
    have u40 := (c13 h u39 ·)
    have u41 := (c35 h u39 ·)
    have u42 := yes (c122 h u39 ·)
    have u43 := (c129 h u39 ·)
    have u44 := yes (c354 h u39 ·)
    have u45 := yes (c385 h u39 ·)
    have u46 := yes (c360 h u44 u36 u19 u37 ·)
    have u47 := (c74 h u46 ·)
    have u48 := (c387 h u46 u34 u45 ·)
    have u49 := yes (c124 h u42 · u47)
    have u50 := (c386 h · u48)
    have u51 := (c132 h · u40 u50 u41)
    have u52 := (c134 h u46 · u43 u51)
    have u53 := (c137 h · u17 u52)
    have u54 := yes (c126 h u49 · u53)
    have u55 := yes (c127 h u54 ·)
    have u56 := yes (c142 h u55 ·)
    have u57 := yes (c139 h u52 u56 u30 · u53)
    have u58 := (c90 h · u57)
    have u59 := (c98 h · u57)
    have u60 := yes (c449 h · u12 u58 u29 u21)
    have u61 := (c196 h · u16 u59)
    have u62 := yes (c195 h u25 u61 ·)
    have u63 := (c54 h · u62)
    have u64 := (c59 h · u62)
    have u65 := yes (c446 h · u60 u63 u64 u19)
    have u66 := yes (c459 h · u33 u64 u19)
    have u67 := (c442 h · u65)
    exact c455 h u66 u67 u20

theorem c666 : ¬ E m 1 3 4 → ¬ E m 0 3 4 → E m 3 3 5 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c505 h · a1)
    have u1 := (c118 h a2 ·)
    have u2 := (c197 h · u1)
    have u3 := (c116 h · a2)
    have u4 := (c508 h · u3)
    have u5 := (c114 h · a2)
    have u6 := yes (c465 h · u5)
    have u7 := (c113 h · a2)
    have u8 := yes (c452 h · u7 u5)
    have u9 := (c657 h · a1 a0 u2 u6 u8)
    have u10 := yes (c506 h u0 · a0)
    exact c507 h u10 u4 u9

theorem c667 : E m 0 3 5 → W m 464 1 4 → E m 3 3 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c118 h a2 ·)
    have u1 := (c197 h · u0)
    have u2 := (c308 h a2 ·)
    have u3 := (c12 h · a0)
    have u4 := yes (c294 h a0 ·)
    have u5 := yes (c666 h · u3 a2)
    have u6 := (c63 h u5 ·)
    have u7 := yes (c299 h u5 · u4)
    have u8 := yes (c195 h a1 · u6)
    have u9 := (c304 h · u2 u7)
    exact c196 h u8 u1 u9

theorem c668 : ¬ E m 1 4 5 → ¬ W m 472 1 5 → W m 464 1 4 → ¬ E m 1 3 5 → ¬ W m 464 3 4 → W m 472 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c195 h a2 · a0)
    have u1 := (c586 h a1 · a3 a0)
    have u2 := yes (c196 h u0 a4 ·)
    exact c594 h u2 a5 u1

theorem c669 : ¬ E m 0 4 5 → ¬ E m 1 3 5 → E m 3 3 5 → W m 472 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c118 h a2 ·)
    have u1 := (c197 h · u0)
    have u2 := (c112 h · a2)
    have u3 := (c114 h · a2)
    have u4 := (c113 h · a2)
    have u5 := yes (c528 h · u2 u4 u3)
    have u6 := yes (c194 h · a0)
    have u7 := (c667 h · u6 a2)
    have u8 := (c574 h · u7 a0)
    have u9 := yes (c668 h · u8 u6 a1 u1 a3)
    have u10 := (c52 h · u9)
    have u11 := (c54 h · u9)
    have u12 := (c59 h · u9)
    have u13 := (c63 h · u9)
    have u14 := (c579 h u9 · u8)
    have u15 := yes (c666 h u13 · a2)
    have u16 := yes (c597 h u14 a3 ·)
    have u17 := (c521 h u15 ·)
    have u18 := yes (c525 h u16 u5 ·)
    exact c524 h u17 u18 u10 u11 u12 u13

theorem c670 : E m 0 4 5 → E m 3 3 5 → False :=
  by
    intro a0 a1
    have u0 := yes (c325 h a1 ·)
    have u1 := (c14 h · a0)
    have u2 := (c17 h · a0)
    have u3 := (c21 h · a0)
    have u4 := (c25 h · a0)
    have u5 := (c311 h a0 ·)
    have u6 := (c482 h a0 ·)
    have u7 := (c534 h · u1 u2 u3 u4)
    have u8 := yes (c666 h · u4 a1)
    have u9 := (c314 h u8 · u5)
    have u10 := (c487 h u8 · u6)
    have u11 := (c535 h u8 · u7)
    have u12 := yes (c323 h u9 u0 ·)
    exact c612 h u12 u10 u11

theorem c671 : W m 472 3 4 → W m 472 3 5 → False :=
  by
    intro a0 a1
    have u0 := (c607 h · a0 a1)
    have u1 := yes (c665 h · a0 a1)
    have u2 := (c114 h · u1)
    have u3 := yes (c465 h · u2)
    have u4 := (c670 h · u1)
    have u5 := yes (c669 h u4 · u1 a0)
    have u6 := (c47 h · u5)
    have u7 := (c51 h · u5)
    have u8 := yes (c666 h u7 · u1)
    have u9 := (c453 h u8 ·)
    have u10 := (c653 h · u8 u7 u0)
    have u11 := (c458 h u9 · u6)
    exact c461 h u11 u3 u10

theorem c672 : ¬ E m 2 3 5 → W m 408 2 3 → E m 1 2 3 → ¬ E m 2 2 3 → ¬ W m 490 1 3 → ¬ W m 472 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c606 h a5 ·)
    have u1 := yes (c601 h u0 · a5)
    have u2 := yes (c596 h · u1)
    have u3 := (c588 h · a5 u2)
    have u4 := yes (c450 h u0 ·)
    have u5 := (c292 h u0 ·)
    have u6 := (c140 h u0 ·)
    have u7 := (c291 h · u5 u3 a0)
    have u8 := yes (c138 h a1 u6 u3 a0 ·)
    have u9 := (c289 h a2 u7 ·)
    have u10 := (c81 h · u8)
    have u11 := (c286 h · u9)
    have u12 := yes (c448 h · u4 u10 a3)
    have u13 := (c444 h · u11)
    exact c445 h a2 u12 u13 a4

theorem c673 : ¬ E m 2 2 3 → E m 0 3 4 → ¬ W m 472 1 5 → ¬ E m 1 3 4 → ¬ W m 472 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c453 h a1 ·)
    have u1 := (c443 h a1 ·)
    have u2 := yes (c384 h a1 ·)
    have u3 := yes (c383 h a1 ·)
    have u4 := yes (c128 h a1 ·)
    have u5 := yes (c606 h a4 ·)
    have u6 := yes (c601 h u5 · a4)
    have u7 := yes (c596 h · u6)
    have u8 := (c577 h · u7 a2)
    have u9 := yes (c463 h u5 ·)
    have u10 := (c392 h u5 ·)
    have u11 := yes (c461 h · u9 a0)
    have u12 := yes (c458 h u0 u11 ·)
    have u13 := (c48 h u12 ·)
    have u14 := (c49 h u12 ·)
    have u15 := (c50 h u12 ·)
    have u16 := yes (c389 h u3 · a3 u8 u13 u14 u15)
    have u17 := yes (c135 h u4 · a3 u8 u13)
    have u18 := yes (c672 h · u17 u12 a0 u1 a4)
    have u19 := yes (c590 h u18 u6 ·)
    have u20 := (c390 h u18 u10 u16 ·)
    have u21 := yes (c586 h a2 u19 u8 ·)
    exact c388 h u21 u20 u2

theorem c674 : E m 0 3 4 → ¬ W m 472 1 5 → ¬ E m 1 3 4 → ¬ W m 472 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c606 h a3 ·)
    have u1 := yes (c601 h u0 · a3)
    have u2 := yes (c596 h · u1)
    have u3 := (c577 h · u2 a1)
    have u4 := (c588 h · a3 u2)
    have u5 := (c212 h u0 ·)
    have u6 := (c140 h u0 ·)
    have u7 := yes (c128 h a0 ·)
    have u8 := yes (c198 h a0 ·)
    have u9 := (c245 h a0 ·)
    have u10 := (c533 h a0 ·)
    have u11 := yes (c673 h · a0 a1 a2 a3)
    have u12 := (c83 h u11 ·)
    have u13 := (c84 h u11 ·)
    have u14 := (c85 h u11 ·)
    have u15 := (c138 h · u6 u4 u12 u13)
    have u16 := (c210 h · u5 u4 u12 u13 u14)
    have u17 := yes (c135 h u7 u15 a2 u3 ·)
    have u18 := (c642 h · u8 a2 u16 u3)
    have u19 := (c40 h · u17)
    have u20 := (c43 h · u17)
    have u21 := (c250 h u9 · u20 u18)
    have u22 := (c536 h u10 · u19 u20 u18)
    have u23 := (c252 h u11 · u21)
    have u24 := (c538 h u11 · u22)
    have u25 := yes (c258 h u23 ·)
    exact c541 h u25 u24

theorem c675 : ¬ E m 0 4 6 → E m 1 4 5 → ¬ E m 2 5 8 → ¬ E m 2 5 7 → ¬ E m 2 5 6 → ¬ E m 0 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c261 h · a5 a0)
    have u1 := yes (c262 h a1 · u0)
    have u2 := yes (c267 h u1 · a4)
    have u3 := yes (c269 h u2 ·)
    have u4 := (c339 h u3 ·)
    have u5 := (c401 h u3 ·)
    have u6 := (c338 h · u4 a4 a3)
    have u7 := (c400 h · u5 a4 a3 a2)
    have u8 := (c333 h a1 u6 ·)
    have u9 := (c399 h a1 u7 ·)
    have u10 := yes (c332 h u8 a5 a0 ·)
    exact c398 h u10 u9

theorem c676 : ¬ E m 0 4 5 → ¬ E m 1 3 4 → ¬ W m 472 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c606 h a2 ·)
    have u1 := yes (c601 h u0 · a2)
    have u2 := yes (c596 h · u1)
    have u3 := yes (c582 h · u2)
    have u4 := (c568 h · u3)
    have u5 := (c588 h · a2 u2)
    have u6 := yes (c519 h u0 ·)
    have u7 := (c416 h u0 ·)
    have u8 := (c574 h · u4 a0)
    have u9 := (c577 h · u2 u8)
    have u10 := (c674 h · u8 a1 a2)
    have u11 := yes (c403 h · u10 u4)
    have u12 := yes (c409 h u11 · a1 u9)
    have u13 := yes (c413 h u12 u7 u5 ·)
    have u14 := (c104 h u13 ·)
    have u15 := (c105 h u13 ·)
    have u16 := (c106 h u13 ·)
    have u17 := yes (c590 h u13 u1 ·)
    have u18 := yes (c586 h u8 u17 u9 ·)
    have u19 := (c52 h · u18)
    have u20 := (c54 h · u18)
    have u21 := (c59 h · u18)
    have u22 := yes (c675 h · u18 u16 u15 u14 a0)
    have u23 := (c15 h · u22)
    have u24 := (c22 h · u22)
    have u25 := (c510 h u22 ·)
    have u26 := (c515 h u25 · u21 a1)
    have u27 := (c18 h · u22)
    have u28 := (c534 h · u23 u27 u24 u10)
    have u29 := (c247 h · u27 u24 u10)
    have u30 := yes (c517 h u26 u6 · u5)
    have u31 := (c537 h u28 · u19 u20 u21 a1)
    have u32 := (c251 h u29 · u20 u21 a1)
    have u33 := (c253 h u30 · u32)
    have u34 := (c539 h u30 · u31)
    have u35 := yes (c258 h u33 ·)
    exact c541 h u35 u34

theorem c677 : ¬ E m 1 3 5 → ¬ E m 1 3 4 → ¬ W m 472 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c676 h · a1 a2)
    have u1 := (c26 h u0 ·)
    have u2 := (c36 h u0 ·)
    have u3 := (c467 h · u1 u2)
    have u4 := yes (c606 h a2 ·)
    have u5 := yes (c601 h u4 · a2)
    have u6 := yes (c596 h · u5)
    have u7 := yes (c582 h · u6)
    have u8 := (c568 h · u7)
    have u9 := (c25 h · u0)
    have u10 := yes (c403 h · u9 u8)
    have u11 := yes (c331 h u0 ·)
    have u12 := yes (c260 h u0 ·)
    have u13 := (c219 h u0 ·)
    have u14 := (c218 h u0 ·)
    have u15 := (c588 h · a2 u6)
    have u16 := (c416 h u4 ·)
    have u17 := yes (c235 h u4 ·)
    have u18 := (c603 h · a2)
    have u19 := yes (c475 h · u18)
    have u20 := yes (c409 h u10 · a1 a0)
    have u21 := yes (c413 h u20 u16 u15 ·)
    have u22 := (c103 h u21 ·)
    have u23 := (c104 h u21 ·)
    have u24 := (c105 h u21 ·)
    have u25 := yes (c230 h u21 u17 ·)
    have u26 := yes (c472 h · u19 u22)
    have u27 := (c224 h · u25 u14 u13)
    have u28 := (c468 h · u26 u3)
    have u29 := yes (c264 h u12 · u28)
    have u30 := yes (c267 h u29 · u23)
    have u31 := yes (c269 h u30 ·)
    have u32 := (c339 h u31 ·)
    have u33 := (c338 h · u32 u23 u24)
    have u34 := yes (c335 h u11 u33 u28 ·)
    have u35 := (c68 h · u34)
    have u36 := (c69 h · u34)
    exact c227 h u13 u25 u35 u36 a0 u27

theorem c678 : E m 2 3 6 → ¬ W m 462 2 3 → W m 462 3 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c81 h · a0)
    have u1 := (c84 h · a0)
    exact c233 h a1 a2 u0 u1

theorem c679 : ¬ E m 1 3 4 → ¬ W m 472 3 4 → False :=
  by
    intro a0 a1
    have u0 := yes (c606 h a1 ·)
    have u1 := yes (c601 h u0 · a1)
    have u2 := yes (c596 h · u1)
    have u3 := yes (c582 h · u2)
    have u4 := (c568 h · u3)
    have u5 := (c588 h · a1 u2)
    have u6 := yes (c518 h u0 ·)
    have u7 := (c285 h u0 ·)
    have u8 := yes (c235 h u0 ·)
    have u9 := (c140 h u0 ·)
    have u10 := yes (c676 h · a0 a1)
    have u11 := (c25 h · u10)
    have u12 := yes (c130 h u10 ·)
    have u13 := (c219 h u10 ·)
    have u14 := yes (c282 h u10 ·)
    have u15 := yes (c677 h · a0 a1)
    have u16 := (c47 h · u15)
    have u17 := (c223 h u15 · u13)
    have u18 := (c229 h · u8 u17)
    have u19 := (c678 h · u17 u8)
    have u20 := (c138 h · u9 u5 u18 u19)
    have u21 := (c133 h u15 u20 · u12)
    have u22 := yes (c131 h u21 u11 u4 ·)
    have u23 := yes (c281 h u22 ·)
    have u24 := (c509 h u22 ·)
    have u25 := yes (c283 h u15 · u23 u14)
    have u26 := (c514 h u24 · u16)
    have u27 := yes (c284 h u25 u7 u5 u18 u19 ·)
    have u28 := yes (c516 h u26 u6 ·)
    exact c85 h u28 u27

theorem c680 : E m 0 0 4 → ¬ W m 472 3 4 → False :=
  by
    intro a0 a1
    have u0 := yes (c606 h a1 ·)
    have u1 := yes (c601 h u0 · a1)
    have u2 := yes (c596 h · u1)
    have u3 := yes (c679 h · a1)
    have u4 := yes (c575 h u3 u2 ·)
    have u5 := (c570 h · u4)
    have u6 := (c603 h · a1)
    have u7 := (c197 h · u6)
    have u8 := (c649 h · u3 u7)
    have u9 := (c15 h a0 ·)
    have u10 := (c16 h a0 ·)
    exact c203 h u8 u5 u9 u10

theorem c681 : ¬ E m 0 2 4 → E m 2 2 3 → ¬ W m 472 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c680 h · a2)
    have u1 := (c603 h · a2)
    have u2 := (c197 h · u1)
    have u3 := yes (c679 h · a2)
    have u4 := (c649 h · u3 u2)
    have u5 := yes (c606 h a2 ·)
    have u6 := yes (c601 h u5 · a2)
    have u7 := yes (c596 h · u6)
    have u8 := yes (c575 h u3 u7 ·)
    have u9 := (c570 h · u8)
    have u10 := (c645 h · u4 u9)
    have u11 := (c199 h · u4)
    have u12 := (c247 h · u10 a0 u11)
    have u13 := (c534 h · u0 u10 a0 u11)
    have u14 := (c248 h u3 · u12)
    have u15 := (c535 h u3 · u13)
    have u16 := (c252 h a1 · u14)
    have u17 := (c538 h a1 · u15)
    have u18 := yes (c258 h u16 ·)
    exact c541 h u18 u17

theorem c682 : E m 0 2 4 → ¬ W m 472 3 4 → False :=
  by
    intro a0 a1
    have u0 := yes (c606 h a1 ·)
    have u1 := yes (c601 h u0 · a1)
    have u2 := yes (c596 h · u1)
    have u3 := yes (c679 h · a1)
    have u4 := yes (c575 h u3 u2 ·)
    have u5 := (c570 h · u4)
    have u6 := (c603 h · a1)
    have u7 := (c197 h · u6)
    have u8 := (c649 h · u3 u7)
    have u9 := (c22 h a0 ·)
    have u10 := (c23 h a0 ·)
    exact c203 h u8 u5 u9 u10

theorem c683 : ¬ W m 472 3 4 → False :=
  by
    intro a0
    have u0 := (c603 h · a0)
    have u1 := yes (c606 h a0 ·)
    have u2 := (c197 h · u0)
    have u3 := yes (c463 h u1 ·)
    have u4 := yes (c679 h · a0)
    have u5 := (c649 h · u4 u2)
    have u6 := (c199 h · u5)
    have u7 := (c682 h · a0)
    have u8 := (c455 h · u7 u6)
    have u9 := (c681 h u7 · a0)
    have u10 := (c457 h u4 · u8)
    exact c461 h u10 u3 u9

theorem c684 : W m 472 3 5 → False :=
  by
    intro a0
    have u0 := yes (c683 h ·)
    exact c671 h u0 a0

theorem c685 : W m 472 2 5 → False :=
  by
    intro a0
    have u0 := (c684 h ·)
    exact c598 h a0 u0

theorem c686 : E m 3 4 5 → False :=
  by
    intro a0
    have u0 := (c684 h ·)
    exact c604 h a0 u0

theorem c687 : W m 472 1 5 → False :=
  by
    intro a0
    have u0 := (c685 h ·)
    exact c585 h a0 u0

theorem c688 : E m 2 4 5 → False :=
  by
    intro a0
    have u0 := (c685 h ·)
    have u1 := yes (c683 h ·)
    exact c594 h a0 u1 u0

theorem c689 : W m 464 3 4 → False :=
  by
    intro a0
    have u0 := (c686 h ·)
    exact c197 h a0 u0

theorem c690 : E m 0 4 5 → False :=
  by
    intro a0
    have u0 := (c687 h ·)
    exact c571 h a0 u0

theorem c691 : W m 464 2 4 → False :=
  by
    intro a0
    have u0 := (c688 h ·)
    have u1 := (c689 h ·)
    exact c196 h a0 u1 u0

theorem c692 : ¬ W m 464 1 4 → False :=
  by
    intro a0
    have u0 := (c690 h ·)
    exact c194 h a0 u0

theorem c693 : ¬ W m 472 1 4 → False :=
  by
    intro a0
    have u0 := (c690 h ·)
    exact c573 h a0 u0

theorem c694 : ¬ E m 1 4 5 → False :=
  by
    intro a0
    have u0 := yes (c692 h ·)
    have u1 := (c691 h ·)
    exact c195 h u0 u1 a0

theorem c695 : False :=
  by
    have u0 := yes (c694 h ·)
    have u1 := yes (c693 h ·)
    have u2 := (c685 h ·)
    exact c580 h u0 u2 u1

end DepthNineCase16

theorem Bounds.d9_prefix_16 : Bounds.d9_prefix_16.Statement := fun _ => DepthNineCase16.c695
