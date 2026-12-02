import Bounds.DepthNineStatements
open NinePrefix
namespace DepthNineCase17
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

private theorem finalYes {m : Layers} (h : (CompletesAt 17) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 17 x = r) (hi : i < 9) (one : outputOne x i) : W m r 4 i := by
  subst r
  exact (h x hx i hi).mpr one

private theorem finalNo {m : Layers} (h : (CompletesAt 17) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 17 x = r) (hi : i < 9) (zero : ¬ outputOne x i) : ¬ W m r 4 i := by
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
private theorem f0 (h : (CompletesAt 17) m) : W m 492 4 3 :=
  finalYes h (x := 111) (by decide) (by decide) (by decide) (by decide)

private theorem f1 (h : (CompletesAt 17) m) : ¬ W m 352 4 5 :=
  finalNo h (x := 13) (by decide) (by decide) (by decide) (by decide)

private theorem f2 (h : (CompletesAt 17) m) : W m 352 4 6 :=
  finalYes h (x := 13) (by decide) (by decide) (by decide) (by decide)

private theorem f3 (h : (CompletesAt 17) m) : W m 370 4 4 :=
  finalYes h (x := 158) (by decide) (by decide) (by decide) (by decide)

private theorem f4 (h : (CompletesAt 17) m) : W m 451 4 4 :=
  finalYes h (x := 391) (by decide) (by decide) (by decide) (by decide)

private theorem f5 (h : (CompletesAt 17) m) : ¬ W m 304 4 5 :=
  finalNo h (x := 25) (by decide) (by decide) (by decide) (by decide)

private theorem f6 (h : (CompletesAt 17) m) : W m 304 4 6 :=
  finalYes h (x := 25) (by decide) (by decide) (by decide) (by decide)

private theorem f7 (h : (CompletesAt 17) m) : W m 380 4 3 :=
  finalYes h (x := 125) (by decide) (by decide) (by decide) (by decide)

private theorem f8 (h : (CompletesAt 17) m) : W m 380 4 4 :=
  finalYes h (x := 125) (by decide) (by decide) (by decide) (by decide)

private theorem f9 (h : (CompletesAt 17) m) : W m 427 4 3 :=
  finalYes h (x := 427) (by decide) (by decide) (by decide) (by decide)

private theorem f10 (h : (CompletesAt 17) m) : W m 427 4 4 :=
  finalYes h (x := 427) (by decide) (by decide) (by decide) (by decide)

private theorem f11 (h : (CompletesAt 17) m) : W m 427 4 5 :=
  finalYes h (x := 427) (by decide) (by decide) (by decide) (by decide)

private theorem f12 (h : (CompletesAt 17) m) : ¬ W m 64 4 7 :=
  finalNo h (x := 4) (by decide) (by decide) (by decide) (by decide)

private theorem f13 (h : (CompletesAt 17) m) : ¬ W m 328 4 4 :=
  finalNo h (x := 69) (by decide) (by decide) (by decide) (by decide)

private theorem f14 (h : (CompletesAt 17) m) : ¬ W m 328 4 5 :=
  finalNo h (x := 69) (by decide) (by decide) (by decide) (by decide)

private theorem f15 (h : (CompletesAt 17) m) : W m 434 4 4 :=
  finalYes h (x := 155) (by decide) (by decide) (by decide) (by decide)

private theorem f16 (h : (CompletesAt 17) m) : ¬ W m 48 4 6 :=
  finalNo h (x := 24) (by decide) (by decide) (by decide) (by decide)

private theorem f17 (h : (CompletesAt 17) m) : ¬ W m 386 4 5 :=
  finalNo h (x := 131) (by decide) (by decide) (by decide) (by decide)

private theorem f18 (h : (CompletesAt 17) m) : ¬ W m 72 4 6 :=
  finalNo h (x := 68) (by decide) (by decide) (by decide) (by decide)

private theorem f19 (h : (CompletesAt 17) m) : W m 382 4 2 :=
  finalYes h (x := 254) (by decide) (by decide) (by decide) (by decide)

private theorem f20 (h : (CompletesAt 17) m) : W m 382 4 3 :=
  finalYes h (x := 254) (by decide) (by decide) (by decide) (by decide)

private theorem f21 (h : (CompletesAt 17) m) : ¬ W m 456 4 4 :=
  finalNo h (x := 71) (by decide) (by decide) (by decide) (by decide)

private theorem f22 (h : (CompletesAt 17) m) : W m 456 4 5 :=
  finalYes h (x := 71) (by decide) (by decide) (by decide) (by decide)

private theorem f23 (h : (CompletesAt 17) m) : ¬ W m 424 4 4 :=
  finalNo h (x := 43) (by decide) (by decide) (by decide) (by decide)

private theorem f24 (h : (CompletesAt 17) m) : W m 424 4 5 :=
  finalYes h (x := 43) (by decide) (by decide) (by decide) (by decide)

private theorem f25 (h : (CompletesAt 17) m) : W m 120 4 5 :=
  finalYes h (x := 60) (by decide) (by decide) (by decide) (by decide)

private theorem f26 (h : (CompletesAt 17) m) : ¬ W m 96 4 6 :=
  finalNo h (x := 12) (by decide) (by decide) (by decide) (by decide)

private theorem f27 (h : (CompletesAt 17) m) : W m 435 4 3 :=
  finalYes h (x := 411) (by decide) (by decide) (by decide) (by decide)

private theorem f28 (h : (CompletesAt 17) m) : W m 56 4 7 :=
  finalYes h (x := 56) (by decide) (by decide) (by decide) (by decide)

private theorem f29 (h : (CompletesAt 17) m) : ¬ W m 482 4 3 :=
  finalNo h (x := 143) (by decide) (by decide) (by decide) (by decide)

private theorem f30 (h : (CompletesAt 17) m) : ¬ W m 258 4 6 :=
  finalNo h (x := 130) (by decide) (by decide) (by decide) (by decide)

private theorem f31 (h : (CompletesAt 17) m) : W m 458 4 4 :=
  finalYes h (x := 199) (by decide) (by decide) (by decide) (by decide)

private theorem f32 (h : (CompletesAt 17) m) : ¬ W m 354 4 4 :=
  finalNo h (x := 142) (by decide) (by decide) (by decide) (by decide)

private theorem f33 (h : (CompletesAt 17) m) : ¬ W m 288 4 6 :=
  finalNo h (x := 9) (by decide) (by decide) (by decide) (by decide)

private theorem f34 (h : (CompletesAt 17) m) : W m 440 4 4 :=
  finalYes h (x := 59) (by decide) (by decide) (by decide) (by decide)

private theorem f35 (h : (CompletesAt 17) m) : W m 368 4 5 :=
  finalYes h (x := 29) (by decide) (by decide) (by decide) (by decide)

private theorem f36 (h : (CompletesAt 17) m) : ¬ W m 498 4 2 :=
  finalNo h (x := 159) (by decide) (by decide) (by decide) (by decide)

private theorem f37 (h : (CompletesAt 17) m) : ¬ W m 112 4 5 :=
  finalNo h (x := 28) (by decide) (by decide) (by decide) (by decide)

private theorem f38 (h : (CompletesAt 17) m) : W m 112 4 6 :=
  finalYes h (x := 28) (by decide) (by decide) (by decide) (by decide)

private theorem f39 (h : (CompletesAt 17) m) : ¬ W m 418 4 4 :=
  finalNo h (x := 139) (by decide) (by decide) (by decide) (by decide)

private theorem f40 (h : (CompletesAt 17) m) : W m 376 4 4 :=
  finalYes h (x := 61) (by decide) (by decide) (by decide) (by decide)

private theorem f41 (h : (CompletesAt 17) m) : W m 443 4 2 :=
  finalYes h (x := 443) (by decide) (by decide) (by decide) (by decide)

private theorem f42 (h : (CompletesAt 17) m) : W m 419 4 5 :=
  finalYes h (x := 395) (by decide) (by decide) (by decide) (by decide)

private theorem f43 (h : (CompletesAt 17) m) : W m 366 4 3 :=
  finalYes h (x := 238) (by decide) (by decide) (by decide) (by decide)

private theorem f44 (h : (CompletesAt 17) m) : W m 366 4 4 :=
  finalYes h (x := 238) (by decide) (by decide) (by decide) (by decide)

private theorem f45 (h : (CompletesAt 17) m) : W m 124 4 4 :=
  finalYes h (x := 124) (by decide) (by decide) (by decide) (by decide)

private theorem f46 (h : (CompletesAt 17) m) : W m 108 4 5 :=
  finalYes h (x := 108) (by decide) (by decide) (by decide) (by decide)

private theorem f47 (h : (CompletesAt 17) m) : ¬ W m 330 4 4 :=
  finalNo h (x := 198) (by decide) (by decide) (by decide) (by decide)

private theorem f48 (h : (CompletesAt 17) m) : W m 330 4 5 :=
  finalYes h (x := 198) (by decide) (by decide) (by decide) (by decide)

private theorem f49 (h : (CompletesAt 17) m) : ¬ W m 320 4 6 :=
  finalNo h (x := 5) (by decide) (by decide) (by decide) (by decide)

private theorem f50 (h : (CompletesAt 17) m) : W m 495 4 1 :=
  finalYes h (x := 495) (by decide) (by decide) (by decide) (by decide)

private theorem f51 (h : (CompletesAt 17) m) : ¬ W m 450 4 4 :=
  finalNo h (x := 135) (by decide) (by decide) (by decide) (by decide)

private theorem f52 (h : (CompletesAt 17) m) : W m 450 4 5 :=
  finalYes h (x := 135) (by decide) (by decide) (by decide) (by decide)

private theorem f53 (h : (CompletesAt 17) m) : ¬ W m 488 4 3 :=
  finalNo h (x := 47) (by decide) (by decide) (by decide) (by decide)

private theorem f54 (h : (CompletesAt 17) m) : ¬ W m 416 4 5 :=
  finalNo h (x := 11) (by decide) (by decide) (by decide) (by decide)

private theorem f55 (h : (CompletesAt 17) m) : W m 360 4 5 :=
  finalYes h (x := 45) (by decide) (by decide) (by decide) (by decide)

private theorem f56 (h : (CompletesAt 17) m) : W m 432 4 5 :=
  finalYes h (x := 27) (by decide) (by decide) (by decide) (by decide)

private theorem f57 (h : (CompletesAt 17) m) : ¬ W m 432 4 4 :=
  finalNo h (x := 27) (by decide) (by decide) (by decide) (by decide)

private theorem f58 (h : (CompletesAt 17) m) : ¬ W m 104 4 5 :=
  finalNo h (x := 44) (by decide) (by decide) (by decide) (by decide)

private theorem f59 (h : (CompletesAt 17) m) : W m 459 4 3 :=
  finalYes h (x := 455) (by decide) (by decide) (by decide) (by decide)

private theorem f60 (h : (CompletesAt 17) m) : W m 387 4 5 :=
  finalYes h (x := 387) (by decide) (by decide) (by decide) (by decide)

private theorem f61 (h : (CompletesAt 17) m) : W m 298 4 5 :=
  finalYes h (x := 170) (by decide) (by decide) (by decide) (by decide)

private theorem f62 (h : (CompletesAt 17) m) : W m 312 4 5 :=
  finalYes h (x := 57) (by decide) (by decide) (by decide) (by decide)

private theorem f63 (h : (CompletesAt 17) m) : ¬ W m 40 4 6 :=
  finalNo h (x := 40) (by decide) (by decide) (by decide) (by decide)

private theorem f64 (h : (CompletesAt 17) m) : ¬ W m 296 4 5 :=
  finalNo h (x := 41) (by decide) (by decide) (by decide) (by decide)

private theorem f65 (h : (CompletesAt 17) m) : W m 442 4 3 :=
  finalYes h (x := 187) (by decide) (by decide) (by decide) (by decide)

private theorem f66 (h : (CompletesAt 17) m) : W m 306 4 5 :=
  finalYes h (x := 154) (by decide) (by decide) (by decide) (by decide)

private theorem f67 (h : (CompletesAt 17) m) : W m 314 4 4 :=
  finalYes h (x := 186) (by decide) (by decide) (by decide) (by decide)

private theorem f68 (h : (CompletesAt 17) m) : ¬ W m 290 4 5 :=
  finalNo h (x := 138) (by decide) (by decide) (by decide) (by decide)

private theorem b0 {t : Nat} (lim : 2 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a2 : ¬ E m t 2 3) : False := by
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b1 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 7) (a6 : ¬ E m t 5 6) (a7 : ¬ E m t 5 7) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  have h7 : m.partner t 5 ≠ 7 := fun v => a7 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b2 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 7) (a7 : ¬ E m t 6 7) : False := by
  have h7 : m.partner t 6 ≠ 7 := fun v => a7 ((edge m (by decide : 6 < 9)).mpr v)
  omega

private theorem b3 {t : Nat} (lim : 5 ≤ m.partner t 7 ∧ m.partner t 7 < 7) (a5 : ¬ E m t 5 7) (a6 : ¬ E m t 6 7) : False := by
  have h5 : m.partner t 7 ≠ 5 := fun v => a5 ((show E m t 7 5 from (edge m (by decide : 7 < 9)).mpr v))
  have h6 : m.partner t 7 ≠ 6 := fun v => a6 ((show E m t 7 6 from (edge m (by decide : 7 < 9)).mpr v))
  omega

private theorem b4 {t : Nat} (lim : 5 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a5 : ¬ E m t 5 6) : False := by
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b5 {t : Nat} (lim : 1 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a1 : ¬ E m t 1 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h1 : m.partner t 5 ≠ 1 := fun v => a1 ((show E m t 5 1 from (edge m (by decide : 5 < 9)).mpr v))
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b6 {t : Nat} (lim : 0 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a0 : ¬ E m t 0 5) (a1 : ¬ E m t 1 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h0 : m.partner t 5 ≠ 0 := fun v => a0 ((show E m t 5 0 from (edge m (by decide : 5 < 9)).mpr v))
  have h1 : m.partner t 5 ≠ 1 := fun v => a1 ((show E m t 5 1 from (edge m (by decide : 5 < 9)).mpr v))
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b7 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 7) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b8 {t : Nat} (lim : 4 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b9 {t : Nat} (lim : 4 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a4 : ¬ E m t 4 5) : False := by
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b10 {t : Nat} (lim : 2 ≤ m.partner t 7 ∧ m.partner t 7 < 7) (a2 : ¬ E m t 2 7) (a3 : ¬ E m t 3 7) (a4 : ¬ E m t 4 7) (a5 : ¬ E m t 5 7) (a6 : ¬ E m t 6 7) : False := by
  have h2 : m.partner t 7 ≠ 2 := fun v => a2 ((show E m t 7 2 from (edge m (by decide : 7 < 9)).mpr v))
  have h3 : m.partner t 7 ≠ 3 := fun v => a3 ((show E m t 7 3 from (edge m (by decide : 7 < 9)).mpr v))
  have h4 : m.partner t 7 ≠ 4 := fun v => a4 ((show E m t 7 4 from (edge m (by decide : 7 < 9)).mpr v))
  have h5 : m.partner t 7 ≠ 5 := fun v => a5 ((show E m t 7 5 from (edge m (by decide : 7 < 9)).mpr v))
  have h6 : m.partner t 7 ≠ 6 := fun v => a6 ((show E m t 7 6 from (edge m (by decide : 7 < 9)).mpr v))
  omega

private theorem b11 {t : Nat} (lim : 2 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b12 {t : Nat} (lim : 2 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b13 {t : Nat} (lim : 0 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a0 : ¬ E m t 0 6) (a1 : ¬ E m t 1 6) (a2 : ¬ E m t 2 6) (a3 : ¬ E m t 3 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h0 : m.partner t 6 ≠ 0 := fun v => a0 ((show E m t 6 0 from (edge m (by decide : 6 < 9)).mpr v))
  have h1 : m.partner t 6 ≠ 1 := fun v => a1 ((show E m t 6 1 from (edge m (by decide : 6 < 9)).mpr v))
  have h2 : m.partner t 6 ≠ 2 := fun v => a2 ((show E m t 6 2 from (edge m (by decide : 6 < 9)).mpr v))
  have h3 : m.partner t 6 ≠ 3 := fun v => a3 ((show E m t 6 3 from (edge m (by decide : 6 < 9)).mpr v))
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b14 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 8) (a7 : ¬ E m t 6 7) (a8 : ¬ E m t 6 8) : False := by
  have h7 : m.partner t 6 ≠ 7 := fun v => a7 ((edge m (by decide : 6 < 9)).mpr v)
  have h8 : m.partner t 6 ≠ 8 := fun v => a8 ((edge m (by decide : 6 < 9)).mpr v)
  omega

private theorem b15 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 7) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) (a7 : ¬ E m t 3 7) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  have h7 : m.partner t 3 ≠ 7 := fun v => a7 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b16 {t : Nat} (lim : 1 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b17 {t : Nat} (lim : 1 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a1 : ¬ E m t 1 6) (a2 : ¬ E m t 2 6) (a3 : ¬ E m t 3 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h1 : m.partner t 6 ≠ 1 := fun v => a1 ((show E m t 6 1 from (edge m (by decide : 6 < 9)).mpr v))
  have h2 : m.partner t 6 ≠ 2 := fun v => a2 ((show E m t 6 2 from (edge m (by decide : 6 < 9)).mpr v))
  have h3 : m.partner t 6 ≠ 3 := fun v => a3 ((show E m t 6 3 from (edge m (by decide : 6 < 9)).mpr v))
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b18 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 8) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) (a8 : ¬ E m t 4 8) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  have h8 : m.partner t 4 ≠ 8 := fun v => a8 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b19 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 8) (a6 : ¬ E m t 5 6) (a7 : ¬ E m t 5 7) (a8 : ¬ E m t 5 8) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  have h7 : m.partner t 5 ≠ 7 := fun v => a7 ((edge m (by decide : 5 < 9)).mpr v)
  have h8 : m.partner t 5 ≠ 8 := fun v => a8 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b20 {t : Nat} (lim : 7 < m.partner t 7 ∧ m.partner t 7 ≤ 8) (a8 : ¬ E m t 7 8) : False := by
  have h8 : m.partner t 7 ≠ 8 := fun v => a8 ((edge m (by decide : 7 < 9)).mpr v)
  omega

private theorem b21 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 6) (a6 : ¬ E m t 5 6) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b22 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 8) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) (a7 : ¬ E m t 3 7) (a8 : ¬ E m t 3 8) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  have h7 : m.partner t 3 ≠ 7 := fun v => a7 ((edge m (by decide : 3 < 9)).mpr v)
  have h8 : m.partner t 3 ≠ 8 := fun v => a8 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b23 {t : Nat} (lim : 1 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a1 : ¬ E m t 1 2) : False := by
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b24 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 5) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b25 {t : Nat} (lim : 3 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a3 : ¬ E m t 3 4) : False := by
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b26 {t : Nat} (lim : 3 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b27 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 5) (a5 : ¬ E m t 4 5) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b28 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 6) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b29 {t : Nat} (lim : 3 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a3 : ¬ E m t 3 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h3 : m.partner t 6 ≠ 3 := fun v => a3 ((show E m t 6 3 from (edge m (by decide : 6 < 9)).mpr v))
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b30 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 6) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b31 {t : Nat} (lim : 3 ≤ m.partner t 7 ∧ m.partner t 7 < 7) (a3 : ¬ E m t 3 7) (a4 : ¬ E m t 4 7) (a5 : ¬ E m t 5 7) (a6 : ¬ E m t 6 7) : False := by
  have h3 : m.partner t 7 ≠ 3 := fun v => a3 ((show E m t 7 3 from (edge m (by decide : 7 < 9)).mpr v))
  have h4 : m.partner t 7 ≠ 4 := fun v => a4 ((show E m t 7 4 from (edge m (by decide : 7 < 9)).mpr v))
  have h5 : m.partner t 7 ≠ 5 := fun v => a5 ((show E m t 7 5 from (edge m (by decide : 7 < 9)).mpr v))
  have h6 : m.partner t 7 ≠ 6 := fun v => a6 ((show E m t 7 6 from (edge m (by decide : 7 < 9)).mpr v))
  omega

private theorem b32 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 4) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b33 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 4) (a4 : ¬ E m t 3 4) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b34 {t : Nat} (lim : 1 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b35 {t : Nat} (lim : 4 ≤ m.partner t 7 ∧ m.partner t 7 < 7) (a4 : ¬ E m t 4 7) (a5 : ¬ E m t 5 7) (a6 : ¬ E m t 6 7) : False := by
  have h4 : m.partner t 7 ≠ 4 := fun v => a4 ((show E m t 7 4 from (edge m (by decide : 7 < 9)).mpr v))
  have h5 : m.partner t 7 ≠ 5 := fun v => a5 ((show E m t 7 5 from (edge m (by decide : 7 < 9)).mpr v))
  have h6 : m.partner t 7 ≠ 6 := fun v => a6 ((show E m t 7 6 from (edge m (by decide : 7 < 9)).mpr v))
  omega

private theorem b36 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 3) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b37 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 3) (a3 : ¬ E m t 2 3) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b38 {t : Nat} (lim : 4 ≤ m.partner t 8 ∧ m.partner t 8 < 8) (a4 : ¬ E m t 4 8) (a5 : ¬ E m t 5 8) (a6 : ¬ E m t 6 8) (a7 : ¬ E m t 7 8) : False := by
  have h4 : m.partner t 8 ≠ 4 := fun v => a4 ((show E m t 8 4 from (edge m (by decide : 8 < 9)).mpr v))
  have h5 : m.partner t 8 ≠ 5 := fun v => a5 ((show E m t 8 5 from (edge m (by decide : 8 < 9)).mpr v))
  have h6 : m.partner t 8 ≠ 6 := fun v => a6 ((show E m t 8 6 from (edge m (by decide : 8 < 9)).mpr v))
  have h7 : m.partner t 8 ≠ 7 := fun v => a7 ((show E m t 8 7 from (edge m (by decide : 8 < 9)).mpr v))
  omega

private theorem b39 {t : Nat} (lim : 1 ≤ m.partner t 7 ∧ m.partner t 7 < 7) (a1 : ¬ E m t 1 7) (a2 : ¬ E m t 2 7) (a3 : ¬ E m t 3 7) (a4 : ¬ E m t 4 7) (a5 : ¬ E m t 5 7) (a6 : ¬ E m t 6 7) : False := by
  have h1 : m.partner t 7 ≠ 1 := fun v => a1 ((show E m t 7 1 from (edge m (by decide : 7 < 9)).mpr v))
  have h2 : m.partner t 7 ≠ 2 := fun v => a2 ((show E m t 7 2 from (edge m (by decide : 7 < 9)).mpr v))
  have h3 : m.partner t 7 ≠ 3 := fun v => a3 ((show E m t 7 3 from (edge m (by decide : 7 < 9)).mpr v))
  have h4 : m.partner t 7 ≠ 4 := fun v => a4 ((show E m t 7 4 from (edge m (by decide : 7 < 9)).mpr v))
  have h5 : m.partner t 7 ≠ 5 := fun v => a5 ((show E m t 7 5 from (edge m (by decide : 7 < 9)).mpr v))
  have h6 : m.partner t 7 ≠ 6 := fun v => a6 ((show E m t 7 6 from (edge m (by decide : 7 < 9)).mpr v))
  omega

private theorem b40 {t : Nat} (lim : 0 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a0 : ¬ E m t 0 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h0 : m.partner t 4 ≠ 0 := fun v => a0 ((show E m t 4 0 from (edge m (by decide : 4 < 9)).mpr v))
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b41 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 5) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b42 {t : Nat} (lim : 1 ≤ m.partner t 1 ∧ m.partner t 1 < 1) : False := by
  omega

variable (h : (CompletesAt 17) m)
include h

theorem c0 : E m 0 1 5 → E m 0 1 6 → False :=
  fun a0 a1 => X 1 5 6 0 lt19 (by decide) a0 a1

theorem c1 : E m 0 3 4 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 4 6 0 lt39 (by decide) a0 a1

theorem c2 : E m 0 3 5 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 5 6 0 lt39 (by decide) a0 a1

theorem c3 : E m 0 3 5 → E m 0 3 7 → False :=
  fun a0 a1 => X 3 5 7 0 lt39 (by decide) a0 a1

theorem c4 : E m 0 0 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 0 6 0 lt49 (by decide) a0 a1

theorem c5 : E m 0 0 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 0 7 0 lt49 (by decide) a0 a1

theorem c6 : E m 0 2 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 2 6 0 lt49 (by decide) a0 a1

theorem c7 : E m 0 2 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 2 7 0 lt49 (by decide) a0 a1

theorem c8 : E m 0 3 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 3 6 0 lt49 (by decide) a0 a1

theorem c9 : E m 0 3 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 3 7 0 lt49 (by decide) a0 a1

theorem c10 : E m 0 4 6 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 6 7 0 lt49 (by decide) a0 a1

theorem c11 : E m 0 4 6 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 6 8 0 lt49 (by decide) a0 a1

theorem c12 : E m 0 0 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 0 6 0 lt59 (by decide) a0 a1

theorem c13 : E m 0 0 5 → E m 0 5 8 → False :=
  fun a0 a1 => X 5 0 8 0 lt59 (by decide) a0 a1

theorem c14 : E m 0 1 5 → E m 0 5 8 → False :=
  fun a0 a1 => X 5 1 8 0 lt59 (by decide) a0 a1

theorem c15 : E m 0 2 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 2 6 0 lt59 (by decide) a0 a1

theorem c16 : E m 0 2 5 → E m 0 5 8 → False :=
  fun a0 a1 => X 5 2 8 0 lt59 (by decide) a0 a1

theorem c17 : E m 0 3 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 3 6 0 lt59 (by decide) a0 a1

theorem c18 : E m 0 3 5 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 3 7 0 lt59 (by decide) a0 a1

theorem c19 : E m 0 3 5 → E m 0 5 8 → False :=
  fun a0 a1 => X 5 3 8 0 lt59 (by decide) a0 a1

theorem c20 : E m 0 4 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 4 6 0 lt59 (by decide) a0 a1

theorem c21 : E m 0 4 5 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 4 7 0 lt59 (by decide) a0 a1

theorem c22 : E m 0 4 5 → E m 0 5 8 → False :=
  fun a0 a1 => X 5 4 8 0 lt59 (by decide) a0 a1

theorem c23 : E m 0 5 6 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 6 7 0 lt59 (by decide) a0 a1

theorem c24 : E m 0 5 7 → E m 0 5 8 → False :=
  fun a0 a1 => X 5 7 8 0 lt59 (by decide) a0 a1

theorem c25 : E m 0 0 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 0 7 0 lt69 (by decide) a0 a1

theorem c26 : E m 0 1 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 1 7 0 lt69 (by decide) a0 a1

theorem c27 : E m 0 1 6 → E m 0 6 8 → False :=
  fun a0 a1 => X 6 1 8 0 lt69 (by decide) a0 a1

theorem c28 : E m 0 2 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 2 7 0 lt69 (by decide) a0 a1

theorem c29 : E m 0 2 6 → E m 0 6 8 → False :=
  fun a0 a1 => X 6 2 8 0 lt69 (by decide) a0 a1

theorem c30 : E m 0 3 6 → E m 0 4 6 → False :=
  fun a0 a1 => X 6 3 4 0 lt69 (by decide) a0 a1

theorem c31 : E m 0 3 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 3 7 0 lt69 (by decide) a0 a1

theorem c32 : E m 0 3 6 → E m 0 6 8 → False :=
  fun a0 a1 => X 6 3 8 0 lt69 (by decide) a0 a1

theorem c33 : E m 0 4 6 → E m 0 5 6 → False :=
  fun a0 a1 => X 6 4 5 0 lt69 (by decide) a0 a1

theorem c34 : E m 0 4 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 4 7 0 lt69 (by decide) a0 a1

theorem c35 : E m 0 4 6 → E m 0 6 8 → False :=
  fun a0 a1 => X 6 4 8 0 lt69 (by decide) a0 a1

theorem c36 : E m 0 5 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 5 7 0 lt69 (by decide) a0 a1

theorem c37 : E m 0 3 7 → E m 0 5 7 → False :=
  fun a0 a1 => X 7 3 5 0 lt79 (by decide) a0 a1

theorem c38 : E m 0 3 7 → E m 0 6 7 → False :=
  fun a0 a1 => X 7 3 6 0 lt79 (by decide) a0 a1

theorem c39 : E m 0 4 7 → E m 0 5 7 → False :=
  fun a0 a1 => X 7 4 5 0 lt79 (by decide) a0 a1

theorem c40 : E m 0 5 7 → E m 0 6 7 → False :=
  fun a0 a1 => X 7 5 6 0 lt79 (by decide) a0 a1

theorem c41 : E m 0 5 7 → E m 0 7 8 → False :=
  fun a0 a1 => X 7 5 8 0 lt79 (by decide) a0 a1

theorem c42 : E m 0 3 8 → E m 0 5 8 → False :=
  fun a0 a1 => X 8 3 5 0 lt89 (by decide) a0 a1

theorem c43 : E m 0 4 8 → E m 0 6 8 → False :=
  fun a0 a1 => X 8 4 6 0 lt89 (by decide) a0 a1

theorem c44 : E m 0 5 8 → E m 0 6 8 → False :=
  fun a0 a1 => X 8 5 6 0 lt89 (by decide) a0 a1

theorem c45 : E m 1 2 3 → E m 1 3 7 → False :=
  fun a0 a1 => X 3 2 7 1 lt39 (by decide) a0 a1

theorem c46 : E m 1 3 4 → E m 1 3 6 → False :=
  fun a0 a1 => X 3 4 6 1 lt39 (by decide) a0 a1

theorem c47 : E m 1 3 4 → E m 1 3 7 → False :=
  fun a0 a1 => X 3 4 7 1 lt39 (by decide) a0 a1

theorem c48 : E m 1 3 5 → E m 1 3 6 → False :=
  fun a0 a1 => X 3 5 6 1 lt39 (by decide) a0 a1

theorem c49 : E m 1 3 6 → E m 1 3 7 → False :=
  fun a0 a1 => X 3 6 7 1 lt39 (by decide) a0 a1

theorem c50 : E m 1 0 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 0 5 1 lt49 (by decide) a0 a1

theorem c51 : E m 1 1 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 1 5 1 lt49 (by decide) a0 a1

theorem c52 : E m 1 2 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 2 5 1 lt49 (by decide) a0 a1

theorem c53 : E m 1 2 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 2 6 1 lt49 (by decide) a0 a1

theorem c54 : E m 1 3 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 3 5 1 lt49 (by decide) a0 a1

theorem c55 : E m 1 3 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 3 6 1 lt49 (by decide) a0 a1

theorem c56 : E m 1 3 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 3 7 1 lt49 (by decide) a0 a1

theorem c57 : E m 1 4 5 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 5 6 1 lt49 (by decide) a0 a1

theorem c58 : E m 1 4 5 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 5 7 1 lt49 (by decide) a0 a1

theorem c59 : E m 1 4 6 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 6 7 1 lt49 (by decide) a0 a1

theorem c60 : E m 1 0 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 0 6 1 lt59 (by decide) a0 a1

theorem c61 : E m 1 0 5 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 0 7 1 lt59 (by decide) a0 a1

theorem c62 : E m 1 0 5 → E m 1 5 8 → False :=
  fun a0 a1 => X 5 0 8 1 lt59 (by decide) a0 a1

theorem c63 : E m 1 1 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 1 6 1 lt59 (by decide) a0 a1

theorem c64 : E m 1 1 5 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 1 7 1 lt59 (by decide) a0 a1

theorem c65 : E m 1 1 5 → E m 1 5 8 → False :=
  fun a0 a1 => X 5 1 8 1 lt59 (by decide) a0 a1

theorem c66 : E m 1 2 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 2 6 1 lt59 (by decide) a0 a1

theorem c67 : E m 1 2 5 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 2 7 1 lt59 (by decide) a0 a1

theorem c68 : E m 1 2 5 → E m 1 5 8 → False :=
  fun a0 a1 => X 5 2 8 1 lt59 (by decide) a0 a1

theorem c69 : E m 1 3 5 → E m 1 4 5 → False :=
  fun a0 a1 => X 5 3 4 1 lt59 (by decide) a0 a1

theorem c70 : E m 1 3 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 3 6 1 lt59 (by decide) a0 a1

theorem c71 : E m 1 3 5 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 3 7 1 lt59 (by decide) a0 a1

theorem c72 : E m 1 3 5 → E m 1 5 8 → False :=
  fun a0 a1 => X 5 3 8 1 lt59 (by decide) a0 a1

theorem c73 : E m 1 4 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 4 6 1 lt59 (by decide) a0 a1

theorem c74 : E m 1 4 5 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 4 7 1 lt59 (by decide) a0 a1

theorem c75 : E m 1 4 5 → E m 1 5 8 → False :=
  fun a0 a1 => X 5 4 8 1 lt59 (by decide) a0 a1

theorem c76 : E m 1 5 6 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 6 7 1 lt59 (by decide) a0 a1

theorem c77 : E m 1 0 6 → E m 1 6 7 → False :=
  fun a0 a1 => X 6 0 7 1 lt69 (by decide) a0 a1

theorem c78 : E m 1 1 6 → E m 1 6 7 → False :=
  fun a0 a1 => X 6 1 7 1 lt69 (by decide) a0 a1

theorem c79 : E m 1 2 6 → E m 1 6 7 → False :=
  fun a0 a1 => X 6 2 7 1 lt69 (by decide) a0 a1

theorem c80 : E m 1 3 6 → E m 1 6 7 → False :=
  fun a0 a1 => X 6 3 7 1 lt69 (by decide) a0 a1

theorem c81 : E m 1 4 6 → E m 1 5 6 → False :=
  fun a0 a1 => X 6 4 5 1 lt69 (by decide) a0 a1

theorem c82 : E m 1 4 6 → E m 1 6 7 → False :=
  fun a0 a1 => X 6 4 7 1 lt69 (by decide) a0 a1

theorem c83 : E m 1 4 6 → E m 1 6 8 → False :=
  fun a0 a1 => X 6 4 8 1 lt69 (by decide) a0 a1

theorem c84 : E m 1 5 6 → E m 1 6 7 → False :=
  fun a0 a1 => X 6 5 7 1 lt69 (by decide) a0 a1

theorem c85 : E m 1 1 7 → E m 1 7 8 → False :=
  fun a0 a1 => X 7 1 8 1 lt79 (by decide) a0 a1

theorem c86 : E m 1 2 7 → E m 1 7 8 → False :=
  fun a0 a1 => X 7 2 8 1 lt79 (by decide) a0 a1

theorem c87 : E m 1 3 7 → E m 1 7 8 → False :=
  fun a0 a1 => X 7 3 8 1 lt79 (by decide) a0 a1

theorem c88 : E m 1 4 7 → E m 1 5 7 → False :=
  fun a0 a1 => X 7 4 5 1 lt79 (by decide) a0 a1

theorem c89 : E m 1 5 7 → E m 1 6 7 → False :=
  fun a0 a1 => X 7 5 6 1 lt79 (by decide) a0 a1

theorem c90 : E m 2 2 3 → E m 2 2 4 → False :=
  fun a0 a1 => X 2 3 4 2 lt29 (by decide) a0 a1

theorem c91 : E m 2 2 3 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 2 5 2 lt39 (by decide) a0 a1

theorem c92 : E m 2 3 4 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 4 5 2 lt39 (by decide) a0 a1

theorem c93 : E m 2 3 5 → E m 2 3 6 → False :=
  fun a0 a1 => X 3 5 6 2 lt39 (by decide) a0 a1

theorem c94 : E m 2 3 5 → E m 2 3 7 → False :=
  fun a0 a1 => X 3 5 7 2 lt39 (by decide) a0 a1

theorem c95 : E m 2 3 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 3 5 2 lt49 (by decide) a0 a1

theorem c96 : E m 2 3 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 3 6 2 lt49 (by decide) a0 a1

theorem c97 : E m 2 4 5 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 5 6 2 lt49 (by decide) a0 a1

theorem c98 : E m 2 4 6 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 6 7 2 lt49 (by decide) a0 a1

theorem c99 : E m 2 0 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 0 7 2 lt59 (by decide) a0 a1

theorem c100 : E m 2 0 5 → E m 2 5 8 → False :=
  fun a0 a1 => X 5 0 8 2 lt59 (by decide) a0 a1

theorem c101 : E m 2 1 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 1 6 2 lt59 (by decide) a0 a1

theorem c102 : E m 2 1 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 1 7 2 lt59 (by decide) a0 a1

theorem c103 : E m 2 1 5 → E m 2 5 8 → False :=
  fun a0 a1 => X 5 1 8 2 lt59 (by decide) a0 a1

theorem c104 : E m 2 2 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 2 6 2 lt59 (by decide) a0 a1

theorem c105 : E m 2 2 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 2 7 2 lt59 (by decide) a0 a1

theorem c106 : E m 2 2 5 → E m 2 5 8 → False :=
  fun a0 a1 => X 5 2 8 2 lt59 (by decide) a0 a1

theorem c107 : E m 2 3 5 → E m 2 4 5 → False :=
  fun a0 a1 => X 5 3 4 2 lt59 (by decide) a0 a1

theorem c108 : E m 2 3 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 3 6 2 lt59 (by decide) a0 a1

theorem c109 : E m 2 3 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 3 7 2 lt59 (by decide) a0 a1

theorem c110 : E m 2 3 5 → E m 2 5 8 → False :=
  fun a0 a1 => X 5 3 8 2 lt59 (by decide) a0 a1

theorem c111 : E m 2 4 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 4 6 2 lt59 (by decide) a0 a1

theorem c112 : E m 2 4 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 4 7 2 lt59 (by decide) a0 a1

theorem c113 : E m 2 4 5 → E m 2 5 8 → False :=
  fun a0 a1 => X 5 4 8 2 lt59 (by decide) a0 a1

theorem c114 : E m 2 5 6 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 6 7 2 lt59 (by decide) a0 a1

theorem c115 : E m 2 0 6 → E m 2 6 7 → False :=
  fun a0 a1 => X 6 0 7 2 lt69 (by decide) a0 a1

theorem c116 : E m 2 1 6 → E m 2 6 7 → False :=
  fun a0 a1 => X 6 1 7 2 lt69 (by decide) a0 a1

theorem c117 : E m 2 2 6 → E m 2 6 7 → False :=
  fun a0 a1 => X 6 2 7 2 lt69 (by decide) a0 a1

theorem c118 : E m 2 3 6 → E m 2 4 6 → False :=
  fun a0 a1 => X 6 3 4 2 lt69 (by decide) a0 a1

theorem c119 : E m 2 3 6 → E m 2 6 7 → False :=
  fun a0 a1 => X 6 3 7 2 lt69 (by decide) a0 a1

theorem c120 : E m 2 4 6 → E m 2 5 6 → False :=
  fun a0 a1 => X 6 4 5 2 lt69 (by decide) a0 a1

theorem c121 : E m 2 5 6 → E m 2 6 7 → False :=
  fun a0 a1 => X 6 5 7 2 lt69 (by decide) a0 a1

theorem c122 : E m 2 5 6 → E m 2 6 8 → False :=
  fun a0 a1 => X 6 5 8 2 lt69 (by decide) a0 a1

theorem c123 : E m 2 3 7 → E m 2 5 7 → False :=
  fun a0 a1 => X 7 3 5 2 lt79 (by decide) a0 a1

theorem c124 : E m 2 3 7 → E m 2 6 7 → False :=
  fun a0 a1 => X 7 3 6 2 lt79 (by decide) a0 a1

theorem c125 : E m 2 5 7 → E m 2 6 7 → False :=
  fun a0 a1 => X 7 5 6 2 lt79 (by decide) a0 a1

theorem c126 : E m 3 2 3 → E m 3 3 4 → False :=
  fun a0 a1 => X 3 2 4 3 lt39 (by decide) a0 a1

theorem c127 : E m 3 3 4 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 4 5 3 lt39 (by decide) a0 a1

theorem c128 : E m 3 3 4 → E m 3 3 7 → False :=
  fun a0 a1 => X 3 4 7 3 lt39 (by decide) a0 a1

theorem c129 : E m 3 3 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 3 5 3 lt49 (by decide) a0 a1

theorem c130 : E m 3 3 4 → E m 3 4 7 → False :=
  fun a0 a1 => X 4 3 7 3 lt49 (by decide) a0 a1

theorem c131 : E m 3 1 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 1 6 3 lt59 (by decide) a0 a1

theorem c132 : E m 3 2 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 2 6 3 lt59 (by decide) a0 a1

theorem c133 : E m 3 3 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 3 6 3 lt59 (by decide) a0 a1

theorem c134 : E m 3 4 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 4 6 3 lt59 (by decide) a0 a1

theorem c135 : E m 3 4 5 → E m 3 5 7 → False :=
  fun a0 a1 => X 5 4 7 3 lt59 (by decide) a0 a1

theorem c136 : E m 3 5 6 → E m 3 5 7 → False :=
  fun a0 a1 => X 5 6 7 3 lt59 (by decide) a0 a1

theorem c137 : E m 3 4 6 → E m 3 5 6 → False :=
  fun a0 a1 => X 6 4 5 3 lt69 (by decide) a0 a1

theorem c138 : E m 3 4 6 → E m 3 6 7 → False :=
  fun a0 a1 => X 6 4 7 3 lt69 (by decide) a0 a1

theorem c139 : E m 3 5 6 → E m 3 6 7 → False :=
  fun a0 a1 => X 6 5 7 3 lt69 (by decide) a0 a1

theorem c140 : E m 3 5 7 → E m 3 6 7 → False :=
  fun a0 a1 => X 7 5 6 3 lt79 (by decide) a0 a1

theorem c141 : E m 0 3 4 → W m 492 1 3 → False :=
  fun a0 a1 => G1 492 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c142 : ¬ W m 492 1 3 → W m 492 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b0 (t := 1) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c143 : ¬ W m 492 2 3 → W m 492 3 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b0 (t := 2) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c144 : ¬ W m 492 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b0 (t := 3) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 (f0 h)) a1

theorem c145 : E m 0 5 6 → ¬ W m 352 1 5 → False :=
  fun a0 a1 => G2 352 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c146 : E m 0 6 7 → W m 352 1 6 → False :=
  fun a0 a1 => G1 352 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c147 : ¬ W m 352 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b1 (t := 0) (drops (r := 352) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c148 : ¬ W m 352 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b2 (t := 0) (drops (r := 352) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c149 : W m 352 1 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 => b3 (t := 0) (rises (r := 352) (i := 7) (b := 5) (by decide) (by decide) bitZero a0) a1 a2

theorem c150 : E m 1 5 6 → ¬ W m 352 2 5 → W m 352 1 5 → W m 352 1 6 → False :=
  fun a0 a1 a2 a3 => G2 352 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c151 : E m 1 5 6 → ¬ W m 352 2 6 → W m 352 1 5 → False :=
  fun a0 a1 a2 => G3 352 1 5 6 lt56 lt69 a0 a1 a2

theorem c152 : E m 1 5 6 → ¬ W m 352 2 6 → W m 352 1 6 → False :=
  fun a0 a1 a2 => G4 352 1 5 6 lt56 lt69 a0 a1 a2

theorem c153 : E m 1 6 7 → W m 352 2 6 → ¬ W m 352 1 7 → False :=
  fun a0 a1 a2 => G1 352 1 6 7 lt67 lt79 a0 a1 a2

theorem c154 : W m 352 1 5 → ¬ W m 352 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → False :=
  fun a0 a1 a2 a3 => b1 (t := 1) (drops (r := 352) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c155 : ¬ W m 352 1 6 → W m 352 2 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b4 (t := 1) (rises (r := 352) (i := 6) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c156 : ¬ W m 352 1 7 → W m 352 2 7 → ¬ E m 1 5 7 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 a3 => b3 (t := 1) (rises (r := 352) (i := 7) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c157 : E m 2 6 7 → W m 352 3 6 → ¬ W m 352 2 7 → False :=
  fun a0 a1 a2 => G1 352 2 6 7 lt67 lt79 a0 a1 a2

theorem c158 : E m 2 6 7 → ¬ W m 352 3 7 → W m 352 2 6 → False :=
  fun a0 a1 a2 => G3 352 2 6 7 lt67 lt79 a0 a1 a2

theorem c159 : W m 352 2 5 → ¬ W m 352 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → False :=
  fun a0 a1 a2 a3 => b1 (t := 2) (drops (r := 352) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c160 : W m 352 2 6 → ¬ W m 352 3 6 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 => b2 (t := 2) (drops (r := 352) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c161 : ¬ W m 352 2 6 → W m 352 3 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b4 (t := 2) (rises (r := 352) (i := 6) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c162 : ¬ W m 352 2 7 → W m 352 3 7 → ¬ E m 2 5 7 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 a3 => b3 (t := 2) (rises (r := 352) (i := 7) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c163 : E m 3 5 6 → W m 352 3 5 → W m 352 3 6 → False :=
  fun a0 a1 a2 => G2 352 3 5 6 lt56 lt69 a0 (f1 h) a1 a2

theorem c164 : E m 3 5 7 → W m 352 3 5 → W m 352 3 7 → False :=
  fun a0 a1 a2 => G2 352 3 5 7 lt57 lt79 a0 (f1 h) a1 a2

theorem c165 : E m 3 6 7 → ¬ W m 352 3 6 → False :=
  fun a0 a1 => G0 352 3 6 7 lt67 lt79 a0 (f2 h) a1

theorem c166 : E m 3 6 7 → ¬ W m 352 3 7 → False :=
  fun a0 a1 => G1 352 3 6 7 lt67 lt79 a0 (f2 h) a1

theorem c167 : W m 352 3 5 → ¬ E m 3 5 6 → ¬ E m 3 5 7 → False :=
  fun a0 a1 a2 => b1 (t := 3) (drops (r := 352) (i := 5) (b := 7) (by decide) (by decide) a0 (f1 h)) a1 a2

theorem c168 : ¬ W m 352 3 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b4 (t := 3) (rises (r := 352) (i := 6) (b := 5) (by decide) (by decide) a0 (f2 h)) a1

theorem c169 : E m 0 2 7 → W m 370 1 7 → False :=
  fun a0 a1 => G5 370 0 2 7 lt27 lt79 a0 a1 bitZero bitZero

theorem c170 : E m 0 3 5 → W m 370 1 3 → False :=
  fun a0 a1 => G0 370 0 3 5 lt35 lt59 a0 a1 bitZero

theorem c171 : E m 0 3 6 → W m 370 1 3 → False :=
  fun a0 a1 => G0 370 0 3 6 lt36 lt69 a0 a1 bitZero

theorem c172 : E m 0 3 7 → W m 370 1 7 → False :=
  fun a0 a1 => G5 370 0 3 7 lt37 lt79 a0 a1 bitZero bitZero

theorem c173 : E m 0 5 7 → W m 370 1 5 → False :=
  fun a0 a1 => G1 370 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c174 : E m 0 6 7 → W m 370 1 6 → False :=
  fun a0 a1 => G1 370 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c175 : E m 1 3 5 → W m 370 2 5 → ¬ W m 370 1 3 → ¬ W m 370 1 5 → False :=
  fun a0 a1 a2 a3 => G5 370 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c176 : E m 1 3 6 → W m 370 2 6 → ¬ W m 370 1 3 → ¬ W m 370 1 6 → False :=
  fun a0 a1 a2 a3 => G5 370 1 3 6 lt36 lt69 a0 a1 a2 a3

theorem c177 : E m 1 5 6 → W m 370 2 5 → ¬ W m 370 1 5 → False :=
  fun a0 a1 a2 => G0 370 1 5 6 lt56 lt69 a0 a1 a2

theorem c178 : E m 1 5 6 → W m 370 2 5 → ¬ W m 370 1 6 → False :=
  fun a0 a1 a2 => G1 370 1 5 6 lt56 lt69 a0 a1 a2

theorem c179 : E m 1 5 7 → W m 370 2 5 → ¬ W m 370 1 7 → False :=
  fun a0 a1 a2 => G1 370 1 5 7 lt57 lt79 a0 a1 a2

theorem c180 : E m 1 6 7 → W m 370 2 6 → ¬ W m 370 1 7 → False :=
  fun a0 a1 a2 => G1 370 1 6 7 lt67 lt79 a0 a1 a2

theorem c181 : E m 2 4 5 → W m 370 3 4 → ¬ W m 370 2 5 → False :=
  fun a0 a1 a2 => G1 370 2 4 5 lt45 lt59 a0 a1 a2

theorem c182 : E m 2 5 6 → W m 370 3 5 → ¬ W m 370 2 5 → False :=
  fun a0 a1 a2 => G0 370 2 5 6 lt56 lt69 a0 a1 a2

theorem c183 : E m 2 5 6 → W m 370 3 5 → ¬ W m 370 2 6 → False :=
  fun a0 a1 a2 => G1 370 2 5 6 lt56 lt69 a0 a1 a2

theorem c184 : ¬ W m 370 2 5 → W m 370 3 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b5 (t := 2) (rises (r := 370) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c185 : E m 3 4 5 → ¬ W m 370 3 4 → False :=
  fun a0 a1 => G0 370 3 4 5 lt45 lt59 a0 (f3 h) a1

theorem c186 : E m 3 4 5 → ¬ W m 370 3 5 → False :=
  fun a0 a1 => G1 370 3 4 5 lt45 lt59 a0 (f3 h) a1

theorem c187 : E m 0 3 4 → W m 451 1 4 → False :=
  fun a0 a1 => G5 451 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c188 : W m 451 1 5 → ¬ E m 0 0 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b6 (t := 0) (rises (r := 451) (i := 5) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c189 : E m 1 4 5 → W m 451 2 5 → ¬ W m 451 1 4 → ¬ W m 451 1 5 → False :=
  fun a0 a1 a2 a3 => G5 451 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c190 : ¬ W m 451 2 5 → W m 451 3 5 → ¬ E m 2 0 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b6 (t := 2) (rises (r := 451) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c191 : E m 3 4 5 → ¬ W m 451 3 5 → False :=
  fun a0 a1 => G1 451 3 4 5 lt45 lt59 a0 (f4 h) a1

theorem c192 : E m 0 4 6 → ¬ W m 304 1 6 → False :=
  fun a0 a1 => G3 304 0 4 6 lt46 lt69 a0 a1 rfl

theorem c193 : E m 0 5 6 → ¬ W m 304 1 6 → False :=
  fun a0 a1 => G3 304 0 5 6 lt56 lt69 a0 a1 rfl

theorem c194 : E m 0 5 7 → W m 304 1 5 → False :=
  fun a0 a1 => G1 304 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c195 : ¬ W m 304 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b7 (t := 0) (drops (r := 304) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c196 : ¬ W m 304 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b1 (t := 0) (drops (r := 304) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c197 : W m 304 1 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 => b8 (t := 0) (rises (r := 304) (i := 6) (b := 4) (by decide) (by decide) bitZero a0) a1 a2

theorem c198 : E m 1 5 6 → ¬ W m 304 2 5 → W m 304 1 5 → W m 304 1 6 → False :=
  fun a0 a1 a2 a3 => G2 304 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c199 : W m 304 1 4 → ¬ W m 304 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b7 (t := 1) (drops (r := 304) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c200 : ¬ W m 304 1 5 → W m 304 2 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b9 (t := 1) (rises (r := 304) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c201 : W m 304 1 6 → ¬ W m 304 2 6 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 => b2 (t := 1) (drops (r := 304) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c202 : ¬ W m 304 1 6 → W m 304 2 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 => b8 (t := 1) (rises (r := 304) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c203 : E m 2 4 6 → ¬ W m 304 3 4 → W m 304 2 4 → W m 304 2 6 → False :=
  fun a0 a1 a2 a3 => G2 304 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c204 : E m 2 5 6 → W m 304 3 6 → ¬ W m 304 2 5 → ¬ W m 304 2 6 → False :=
  fun a0 a1 a2 a3 => G5 304 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c205 : W m 304 2 4 → ¬ W m 304 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b7 (t := 2) (drops (r := 304) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c206 : W m 304 2 5 → ¬ W m 304 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → False :=
  fun a0 a1 a2 a3 => b1 (t := 2) (drops (r := 304) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c207 : E m 3 4 5 → W m 304 3 4 → False :=
  fun a0 a1 => G3 304 3 4 5 lt45 lt59 a0 (f5 h) a1

theorem c208 : E m 3 4 5 → W m 304 3 5 → False :=
  fun a0 a1 => G4 304 3 4 5 lt45 lt59 a0 (f5 h) a1

theorem c209 : E m 3 6 7 → ¬ W m 304 3 6 → False :=
  fun a0 a1 => G0 304 3 6 7 lt67 lt79 a0 (f6 h) a1

theorem c210 : E m 0 5 7 → W m 380 1 5 → False :=
  fun a0 a1 => G1 380 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c211 : E m 0 6 7 → W m 380 1 6 → False :=
  fun a0 a1 => G1 380 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c212 : W m 380 1 7 → ¬ E m 0 2 7 → ¬ E m 0 3 7 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b10 (t := 0) (rises (r := 380) (i := 7) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c213 : E m 1 3 5 → W m 380 2 3 → ¬ W m 380 1 5 → False :=
  fun a0 a1 a2 => G1 380 1 3 5 lt35 lt59 a0 a1 a2

theorem c214 : E m 1 4 5 → W m 380 2 4 → ¬ W m 380 1 5 → False :=
  fun a0 a1 a2 => G1 380 1 4 5 lt45 lt59 a0 a1 a2

theorem c215 : E m 1 4 6 → W m 380 2 4 → ¬ W m 380 1 6 → False :=
  fun a0 a1 a2 => G1 380 1 4 6 lt46 lt69 a0 a1 a2

theorem c216 : E m 1 5 6 → W m 380 2 5 → ¬ W m 380 1 5 → False :=
  fun a0 a1 a2 => G0 380 1 5 6 lt56 lt69 a0 a1 a2

theorem c217 : E m 1 5 6 → W m 380 2 5 → ¬ W m 380 1 6 → False :=
  fun a0 a1 a2 => G1 380 1 5 6 lt56 lt69 a0 a1 a2

theorem c218 : E m 1 5 7 → W m 380 2 5 → ¬ W m 380 1 7 → False :=
  fun a0 a1 a2 => G1 380 1 5 7 lt57 lt79 a0 a1 a2

theorem c219 : ¬ W m 380 1 5 → W m 380 2 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b11 (t := 1) (rises (r := 380) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c220 : E m 2 3 4 → W m 380 3 3 → ¬ W m 380 2 4 → False :=
  fun a0 a1 a2 => G1 380 2 3 4 lt34 lt49 a0 a1 a2

theorem c221 : E m 2 3 5 → W m 380 3 3 → ¬ W m 380 2 5 → False :=
  fun a0 a1 a2 => G1 380 2 3 5 lt35 lt59 a0 a1 a2

theorem c222 : E m 2 3 6 → W m 380 3 3 → ¬ W m 380 2 3 → False :=
  fun a0 a1 a2 => G0 380 2 3 6 lt36 lt69 a0 a1 a2

theorem c223 : E m 2 4 5 → W m 380 3 4 → ¬ W m 380 2 5 → False :=
  fun a0 a1 a2 => G1 380 2 4 5 lt45 lt59 a0 a1 a2

theorem c224 : E m 2 4 6 → W m 380 3 4 → ¬ W m 380 2 4 → False :=
  fun a0 a1 a2 => G0 380 2 4 6 lt46 lt69 a0 a1 a2

theorem c225 : E m 2 5 6 → W m 380 3 5 → ¬ W m 380 2 5 → False :=
  fun a0 a1 a2 => G0 380 2 5 6 lt56 lt69 a0 a1 a2

theorem c226 : ¬ W m 380 2 4 → W m 380 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b12 (t := 2) (rises (r := 380) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c227 : E m 3 3 4 → ¬ W m 380 3 3 → False :=
  fun a0 a1 => G0 380 3 3 4 lt34 lt49 a0 (f7 h) a1

theorem c228 : E m 3 3 4 → ¬ W m 380 3 4 → False :=
  fun a0 a1 => G1 380 3 3 4 lt34 lt49 a0 (f7 h) a1

theorem c229 : E m 3 3 5 → ¬ W m 380 3 3 → False :=
  fun a0 a1 => G0 380 3 3 5 lt35 lt59 a0 (f7 h) a1

theorem c230 : E m 3 4 5 → ¬ W m 380 3 5 → False :=
  fun a0 a1 => G1 380 3 4 5 lt45 lt59 a0 (f8 h) a1

theorem c231 : ¬ W m 380 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b0 (t := 3) (rises (r := 380) (i := 3) (b := 2) (by decide) (by decide) a0 (f7 h)) a1

theorem c232 : ¬ W m 380 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b12 (t := 3) (rises (r := 380) (i := 4) (b := 2) (by decide) (by decide) a0 (f8 h)) a1 a2

theorem c233 : E m 0 2 4 → W m 427 1 4 → False :=
  fun a0 a1 => G5 427 0 2 4 lt24 lt49 a0 a1 bitZero bitZero

theorem c234 : E m 0 2 6 → W m 427 1 6 → False :=
  fun a0 a1 => G5 427 0 2 6 lt26 lt69 a0 a1 bitZero bitZero

theorem c235 : E m 0 3 6 → ¬ W m 427 1 6 → False :=
  fun a0 a1 => G3 427 0 3 6 lt36 lt69 a0 a1 rfl

theorem c236 : E m 0 4 6 → W m 427 1 4 → False :=
  fun a0 a1 => G0 427 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c237 : E m 0 4 6 → W m 427 1 6 → False :=
  fun a0 a1 => G5 427 0 4 6 lt46 lt69 a0 a1 bitZero bitZero

theorem c238 : E m 0 5 6 → W m 427 1 5 → False :=
  fun a0 a1 => G1 427 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c239 : E m 0 5 6 → ¬ W m 427 1 6 → False :=
  fun a0 a1 => G3 427 0 5 6 lt56 lt69 a0 a1 rfl

theorem c240 : W m 427 1 6 → ¬ E m 0 0 6 → ¬ E m 0 1 6 → ¬ E m 0 2 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b13 (t := 0) (rises (r := 427) (i := 6) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5 a6

theorem c241 : E m 1 4 5 → W m 427 2 5 → ¬ W m 427 1 4 → ¬ W m 427 1 5 → False :=
  fun a0 a1 a2 a3 => G5 427 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c242 : E m 1 4 6 → W m 427 2 6 → ¬ W m 427 1 4 → ¬ W m 427 1 6 → False :=
  fun a0 a1 a2 a3 => G5 427 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c243 : E m 1 5 6 → W m 427 2 5 → ¬ W m 427 1 6 → False :=
  fun a0 a1 a2 => G1 427 1 5 6 lt56 lt69 a0 a1 a2

theorem c244 : ¬ W m 427 1 5 → W m 427 2 5 → ¬ E m 1 0 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b6 (t := 1) (rises (r := 427) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c245 : ¬ W m 427 1 6 → W m 427 2 6 → ¬ E m 1 0 6 → ¬ E m 1 1 6 → ¬ E m 1 2 6 → ¬ E m 1 3 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b13 (t := 1) (rises (r := 427) (i := 6) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c246 : E m 2 3 5 → W m 427 3 3 → ¬ W m 427 2 5 → False :=
  fun a0 a1 a2 => G1 427 2 3 5 lt35 lt59 a0 a1 a2

theorem c247 : E m 2 4 5 → W m 427 3 4 → ¬ W m 427 2 5 → False :=
  fun a0 a1 a2 => G1 427 2 4 5 lt45 lt59 a0 a1 a2

theorem c248 : E m 2 5 6 → W m 427 3 5 → ¬ W m 427 2 6 → False :=
  fun a0 a1 a2 => G1 427 2 5 6 lt56 lt69 a0 a1 a2

theorem c249 : ¬ W m 427 2 5 → W m 427 3 5 → ¬ E m 2 0 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b6 (t := 2) (rises (r := 427) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c250 : ¬ W m 427 2 6 → W m 427 3 6 → ¬ E m 2 0 6 → ¬ E m 2 1 6 → ¬ E m 2 2 6 → ¬ E m 2 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b13 (t := 2) (rises (r := 427) (i := 6) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c251 : E m 3 3 4 → ¬ W m 427 3 3 → False :=
  fun a0 a1 => G0 427 3 3 4 lt34 lt49 a0 (f9 h) a1

theorem c252 : E m 3 3 4 → ¬ W m 427 3 4 → False :=
  fun a0 a1 => G1 427 3 3 4 lt34 lt49 a0 (f9 h) a1

theorem c253 : E m 3 4 5 → ¬ W m 427 3 5 → False :=
  fun a0 a1 => G1 427 3 4 5 lt45 lt59 a0 (f10 h) a1

theorem c254 : E m 3 5 6 → ¬ W m 427 3 5 → False :=
  fun a0 a1 => G0 427 3 5 6 lt56 lt69 a0 (f11 h) a1

theorem c255 : E m 3 5 6 → ¬ W m 427 3 6 → False :=
  fun a0 a1 => G1 427 3 5 6 lt56 lt69 a0 (f11 h) a1

theorem c256 : ¬ W m 64 1 6 → ¬ E m 0 6 7 → ¬ E m 0 6 8 → False :=
  fun a0 a1 a2 => b14 (t := 0) (drops (r := 64) (i := 6) (b := 8) (by decide) (by decide) rfl a0) a1 a2

theorem c257 : W m 64 1 6 → ¬ W m 64 2 6 → ¬ E m 1 6 7 → ¬ E m 1 6 8 → False :=
  fun a0 a1 a2 a3 => b14 (t := 1) (drops (r := 64) (i := 6) (b := 8) (by decide) (by decide) a0 a1) a2 a3

theorem c258 : W m 64 2 6 → ¬ W m 64 3 6 → ¬ E m 2 6 7 → ¬ E m 2 6 8 → False :=
  fun a0 a1 a2 a3 => b14 (t := 2) (drops (r := 64) (i := 6) (b := 8) (by decide) (by decide) a0 a1) a2 a3

theorem c259 : E m 3 6 7 → W m 64 3 6 → False :=
  fun a0 a1 => G3 64 3 6 7 lt67 lt79 a0 (f12 h) a1

theorem c260 : E m 0 3 4 → ¬ W m 328 1 4 → False :=
  fun a0 a1 => G3 328 0 3 4 lt34 lt49 a0 a1 rfl

theorem c261 : E m 0 4 6 → W m 328 1 4 → False :=
  fun a0 a1 => G0 328 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c262 : E m 0 5 7 → W m 328 1 5 → False :=
  fun a0 a1 => G0 328 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c263 : E m 0 6 7 → ¬ W m 328 1 7 → False :=
  fun a0 a1 => G3 328 0 6 7 lt67 lt79 a0 a1 rfl

theorem c264 : ¬ W m 328 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → ¬ E m 0 3 7 → False :=
  fun a0 a1 a2 a3 a4 => b15 (t := 0) (drops (r := 328) (i := 3) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c265 : ¬ W m 328 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b2 (t := 0) (drops (r := 328) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c266 : E m 1 3 5 → ¬ W m 328 2 5 → W m 328 1 3 → False :=
  fun a0 a1 a2 => G3 328 1 3 5 lt35 lt59 a0 a1 a2

theorem c267 : E m 1 3 6 → ¬ W m 328 2 3 → W m 328 1 3 → W m 328 1 6 → False :=
  fun a0 a1 a2 a3 => G2 328 1 3 6 lt36 lt69 a0 a1 a2 a3

theorem c268 : E m 1 3 7 → ¬ W m 328 2 3 → W m 328 1 3 → W m 328 1 7 → False :=
  fun a0 a1 a2 a3 => G2 328 1 3 7 lt37 lt79 a0 a1 a2 a3

theorem c269 : E m 1 4 5 → ¬ W m 328 2 5 → W m 328 1 4 → False :=
  fun a0 a1 a2 => G3 328 1 4 5 lt45 lt59 a0 a1 a2

theorem c270 : E m 1 4 5 → W m 328 2 5 → ¬ W m 328 1 4 → ¬ W m 328 1 5 → False :=
  fun a0 a1 a2 a3 => G5 328 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c271 : E m 1 4 6 → ¬ W m 328 2 6 → W m 328 1 6 → False :=
  fun a0 a1 a2 => G4 328 1 4 6 lt46 lt69 a0 a1 a2

theorem c272 : W m 328 1 6 → ¬ W m 328 2 6 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 => b2 (t := 1) (drops (r := 328) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c273 : E m 2 5 6 → ¬ W m 328 3 5 → W m 328 2 5 → W m 328 2 6 → False :=
  fun a0 a1 a2 a3 => G2 328 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c274 : W m 328 2 3 → ¬ W m 328 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b15 (t := 2) (drops (r := 328) (i := 3) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c275 : E m 3 3 4 → W m 328 3 3 → False :=
  fun a0 a1 => G3 328 3 3 4 lt34 lt49 a0 (f13 h) a1

theorem c276 : W m 328 3 5 → ¬ E m 3 5 6 → ¬ E m 3 5 7 → False :=
  fun a0 a1 a2 => b1 (t := 3) (drops (r := 328) (i := 5) (b := 7) (by decide) (by decide) a0 (f14 h)) a1 a2

theorem c277 : E m 0 2 3 → W m 434 1 3 → False :=
  fun a0 a1 => G5 434 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c278 : E m 0 3 6 → W m 434 1 6 → False :=
  fun a0 a1 => G5 434 0 3 6 lt36 lt69 a0 a1 bitZero bitZero

theorem c279 : E m 0 5 6 → W m 434 1 5 → False :=
  fun a0 a1 => G1 434 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c280 : W m 434 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b16 (t := 0) (rises (r := 434) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c281 : E m 1 3 5 → W m 434 2 5 → ¬ W m 434 1 3 → ¬ W m 434 1 5 → False :=
  fun a0 a1 a2 a3 => G5 434 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c282 : E m 1 5 6 → W m 434 2 5 → ¬ W m 434 1 6 → False :=
  fun a0 a1 a2 => G1 434 1 5 6 lt56 lt69 a0 a1 a2

theorem c283 : ¬ W m 434 1 6 → W m 434 2 6 → ¬ E m 1 1 6 → ¬ E m 1 2 6 → ¬ E m 1 3 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b17 (t := 1) (rises (r := 434) (i := 6) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c284 : E m 2 5 6 → W m 434 3 5 → ¬ W m 434 2 6 → False :=
  fun a0 a1 a2 => G1 434 2 5 6 lt56 lt69 a0 a1 a2

theorem c285 : ¬ W m 434 2 5 → W m 434 3 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b5 (t := 2) (rises (r := 434) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c286 : E m 3 4 5 → ¬ W m 434 3 5 → False :=
  fun a0 a1 => G1 434 3 4 5 lt45 lt59 a0 (f15 h) a1

theorem c287 : E m 0 4 5 → ¬ W m 48 1 4 → False :=
  fun a0 a1 => G2 48 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c288 : E m 0 4 7 → ¬ W m 48 1 7 → False :=
  fun a0 a1 => G3 48 0 4 7 lt47 lt79 a0 a1 rfl

theorem c289 : E m 0 5 7 → ¬ W m 48 1 7 → False :=
  fun a0 a1 => G3 48 0 5 7 lt57 lt79 a0 a1 rfl

theorem c290 : ¬ W m 48 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → ¬ E m 0 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b18 (t := 0) (drops (r := 48) (i := 4) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c291 : ¬ W m 48 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → ¬ E m 0 5 8 → False :=
  fun a0 a1 a2 a3 => b19 (t := 0) (drops (r := 48) (i := 5) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c292 : E m 1 4 6 → ¬ W m 48 2 6 → W m 48 1 4 → False :=
  fun a0 a1 a2 => G3 48 1 4 6 lt46 lt69 a0 a1 a2

theorem c293 : E m 1 5 7 → ¬ W m 48 2 5 → W m 48 1 5 → W m 48 1 7 → False :=
  fun a0 a1 a2 a3 => G2 48 1 5 7 lt57 lt79 a0 a1 a2 a3

theorem c294 : E m 1 5 7 → ¬ W m 48 2 7 → W m 48 1 5 → False :=
  fun a0 a1 a2 => G3 48 1 5 7 lt57 lt79 a0 a1 a2

theorem c295 : E m 1 6 7 → ¬ W m 48 2 7 → W m 48 1 7 → False :=
  fun a0 a1 a2 => G4 48 1 6 7 lt67 lt79 a0 a1 a2

theorem c296 : W m 48 1 5 → ¬ W m 48 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → ¬ E m 1 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b19 (t := 1) (drops (r := 48) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c297 : W m 48 1 7 → ¬ W m 48 2 7 → ¬ E m 1 7 8 → False :=
  fun a0 a1 a2 => b20 (t := 1) (drops (r := 48) (i := 7) (b := 8) (by decide) (by decide) a0 a1) a2

theorem c298 : E m 2 4 5 → ¬ W m 48 3 5 → W m 48 2 5 → False :=
  fun a0 a1 a2 => G4 48 2 4 5 lt45 lt59 a0 a1 a2

theorem c299 : E m 2 5 7 → ¬ W m 48 3 5 → W m 48 2 5 → W m 48 2 7 → False :=
  fun a0 a1 a2 a3 => G2 48 2 5 7 lt57 lt79 a0 a1 a2 a3

theorem c300 : E m 2 6 7 → ¬ W m 48 3 6 → W m 48 2 6 → W m 48 2 7 → False :=
  fun a0 a1 a2 a3 => G2 48 2 6 7 lt67 lt79 a0 a1 a2 a3

theorem c301 : E m 3 5 6 → W m 48 3 5 → False :=
  fun a0 a1 => G3 48 3 5 6 lt56 lt69 a0 (f16 h) a1

theorem c302 : E m 3 5 6 → W m 48 3 6 → False :=
  fun a0 a1 => G4 48 3 5 6 lt56 lt69 a0 (f16 h) a1

theorem c303 : E m 0 1 3 → ¬ W m 386 1 3 → False :=
  fun a0 a1 => G3 386 0 1 3 lt13 lt39 a0 a1 rfl

theorem c304 : E m 0 1 4 → ¬ W m 386 1 4 → False :=
  fun a0 a1 => G3 386 0 1 4 lt14 lt49 a0 a1 rfl

theorem c305 : E m 0 1 5 → ¬ W m 386 1 5 → False :=
  fun a0 a1 => G3 386 0 1 5 lt15 lt59 a0 a1 rfl

theorem c306 : E m 1 3 5 → ¬ W m 386 2 5 → W m 386 1 3 → False :=
  fun a0 a1 a2 => G3 386 1 3 5 lt35 lt59 a0 a1 a2

theorem c307 : E m 1 4 5 → ¬ W m 386 2 5 → W m 386 1 4 → False :=
  fun a0 a1 a2 => G3 386 1 4 5 lt45 lt59 a0 a1 a2

theorem c308 : W m 386 1 5 → ¬ W m 386 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b21 (t := 1) (drops (r := 386) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c309 : W m 386 2 5 → ¬ W m 386 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b21 (t := 2) (drops (r := 386) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c310 : E m 3 4 5 → W m 386 3 5 → False :=
  fun a0 a1 => G4 386 3 4 5 lt45 lt59 a0 (f17 h) a1

theorem c311 : W m 386 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b21 (t := 3) (drops (r := 386) (i := 5) (b := 6) (by decide) (by decide) a0 (f17 h)) a1

theorem c312 : E m 0 3 5 → ¬ W m 72 1 5 → False :=
  fun a0 a1 => G3 72 0 3 5 lt35 lt59 a0 a1 rfl

theorem c313 : E m 0 3 6 → ¬ W m 72 1 3 → False :=
  fun a0 a1 => G2 72 0 3 6 lt36 lt69 a0 a1 rfl rfl

theorem c314 : E m 0 3 7 → ¬ W m 72 1 7 → False :=
  fun a0 a1 => G3 72 0 3 7 lt37 lt79 a0 a1 rfl

theorem c315 : ¬ W m 72 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → ¬ E m 0 3 7 → ¬ E m 0 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b22 (t := 0) (drops (r := 72) (i := 3) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c316 : ¬ W m 72 1 6 → ¬ E m 0 6 7 → ¬ E m 0 6 8 → False :=
  fun a0 a1 a2 => b14 (t := 0) (drops (r := 72) (i := 6) (b := 8) (by decide) (by decide) rfl a0) a1 a2

theorem c317 : E m 1 3 4 → ¬ W m 72 2 4 → W m 72 1 3 → False :=
  fun a0 a1 a2 => G3 72 1 3 4 lt34 lt49 a0 a1 a2

theorem c318 : E m 1 3 5 → ¬ W m 72 2 5 → W m 72 1 3 → False :=
  fun a0 a1 a2 => G3 72 1 3 5 lt35 lt59 a0 a1 a2

theorem c319 : E m 1 4 6 → ¬ W m 72 2 6 → W m 72 1 6 → False :=
  fun a0 a1 a2 => G4 72 1 4 6 lt46 lt69 a0 a1 a2

theorem c320 : E m 1 5 6 → ¬ W m 72 2 5 → W m 72 1 5 → W m 72 1 6 → False :=
  fun a0 a1 a2 a3 => G2 72 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c321 : E m 1 5 7 → ¬ W m 72 2 7 → W m 72 1 7 → False :=
  fun a0 a1 a2 => G4 72 1 5 7 lt57 lt79 a0 a1 a2

theorem c322 : E m 1 6 7 → ¬ W m 72 2 7 → W m 72 1 6 → False :=
  fun a0 a1 a2 => G3 72 1 6 7 lt67 lt79 a0 a1 a2

theorem c323 : W m 72 1 5 → ¬ W m 72 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → ¬ E m 1 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b19 (t := 1) (drops (r := 72) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c324 : E m 2 4 5 → ¬ W m 72 3 5 → W m 72 2 4 → False :=
  fun a0 a1 a2 => G3 72 2 4 5 lt45 lt59 a0 a1 a2

theorem c325 : E m 2 4 5 → ¬ W m 72 3 5 → W m 72 2 5 → False :=
  fun a0 a1 a2 => G4 72 2 4 5 lt45 lt59 a0 a1 a2

theorem c326 : E m 2 5 7 → ¬ W m 72 3 5 → W m 72 2 5 → W m 72 2 7 → False :=
  fun a0 a1 a2 a3 => G2 72 2 5 7 lt57 lt79 a0 a1 a2 a3

theorem c327 : E m 2 6 7 → ¬ W m 72 3 6 → W m 72 2 6 → W m 72 2 7 → False :=
  fun a0 a1 a2 a3 => G2 72 2 6 7 lt67 lt79 a0 a1 a2 a3

theorem c328 : E m 3 5 6 → W m 72 3 5 → False :=
  fun a0 a1 => G3 72 3 5 6 lt56 lt69 a0 (f18 h) a1

theorem c329 : E m 3 5 6 → W m 72 3 6 → False :=
  fun a0 a1 => G4 72 3 5 6 lt56 lt69 a0 (f18 h) a1

theorem c330 : E m 0 5 7 → W m 382 1 5 → False :=
  fun a0 a1 => G1 382 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c331 : E m 0 6 7 → W m 382 1 6 → False :=
  fun a0 a1 => G1 382 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c332 : E m 1 2 5 → W m 382 2 2 → ¬ W m 382 1 5 → False :=
  fun a0 a1 a2 => G1 382 1 2 5 lt25 lt59 a0 a1 a2

theorem c333 : E m 1 4 5 → W m 382 2 4 → ¬ W m 382 1 5 → False :=
  fun a0 a1 a2 => G1 382 1 4 5 lt45 lt59 a0 a1 a2

theorem c334 : E m 1 4 6 → W m 382 2 4 → ¬ W m 382 1 6 → False :=
  fun a0 a1 a2 => G1 382 1 4 6 lt46 lt69 a0 a1 a2

theorem c335 : E m 1 5 6 → W m 382 2 5 → ¬ W m 382 1 5 → False :=
  fun a0 a1 a2 => G0 382 1 5 6 lt56 lt69 a0 a1 a2

theorem c336 : E m 1 5 6 → W m 382 2 5 → ¬ W m 382 1 6 → False :=
  fun a0 a1 a2 => G1 382 1 5 6 lt56 lt69 a0 a1 a2

theorem c337 : ¬ W m 382 1 5 → W m 382 2 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b5 (t := 1) (rises (r := 382) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c338 : E m 2 2 4 → W m 382 3 2 → ¬ W m 382 2 4 → False :=
  fun a0 a1 a2 => G1 382 2 2 4 lt24 lt49 a0 a1 a2

theorem c339 : E m 2 2 4 → W m 382 3 4 → ¬ W m 382 2 2 → ¬ W m 382 2 4 → False :=
  fun a0 a1 a2 a3 => G5 382 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c340 : E m 2 3 4 → W m 382 3 3 → ¬ W m 382 2 4 → False :=
  fun a0 a1 a2 => G1 382 2 3 4 lt34 lt49 a0 a1 a2

theorem c341 : E m 2 3 5 → W m 382 3 3 → ¬ W m 382 2 5 → False :=
  fun a0 a1 a2 => G1 382 2 3 5 lt35 lt59 a0 a1 a2

theorem c342 : E m 2 4 5 → W m 382 3 4 → ¬ W m 382 2 5 → False :=
  fun a0 a1 a2 => G1 382 2 4 5 lt45 lt59 a0 a1 a2

theorem c343 : E m 3 2 3 → ¬ W m 382 3 3 → False :=
  fun a0 a1 => G1 382 3 2 3 lt23 lt39 a0 (f19 h) a1

theorem c344 : E m 3 2 4 → ¬ W m 382 3 4 → False :=
  fun a0 a1 => G1 382 3 2 4 lt24 lt49 a0 (f19 h) a1

theorem c345 : E m 3 3 4 → ¬ W m 382 3 4 → False :=
  fun a0 a1 => G1 382 3 3 4 lt34 lt49 a0 (f20 h) a1

theorem c346 : ¬ W m 382 3 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b23 (t := 3) (rises (r := 382) (i := 2) (b := 1) (by decide) (by decide) a0 (f19 h)) a1

theorem c347 : E m 0 3 4 → ¬ W m 456 1 4 → False :=
  fun a0 a1 => G3 456 0 3 4 lt34 lt49 a0 a1 rfl

theorem c348 : E m 0 4 5 → W m 456 1 5 → False :=
  fun a0 a1 => G5 456 0 4 5 lt45 lt59 a0 a1 bitZero bitZero

theorem c349 : ¬ W m 456 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → False :=
  fun a0 a1 a2 => b24 (t := 0) (drops (r := 456) (i := 3) (b := 5) (by decide) (by decide) rfl a0) a1 a2

theorem c350 : W m 456 1 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b25 (t := 0) (rises (r := 456) (i := 4) (b := 3) (by decide) (by decide) bitZero a0) a1

theorem c351 : W m 456 1 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 => b26 (t := 0) (rises (r := 456) (i := 5) (b := 3) (by decide) (by decide) bitZero a0) a1 a2

theorem c352 : E m 1 3 4 → ¬ W m 456 2 4 → W m 456 1 3 → False :=
  fun a0 a1 a2 => G3 456 1 3 4 lt34 lt49 a0 a1 a2

theorem c353 : E m 1 4 5 → W m 456 2 5 → ¬ W m 456 1 4 → ¬ W m 456 1 5 → False :=
  fun a0 a1 a2 a3 => G5 456 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c354 : W m 456 1 3 → ¬ W m 456 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b24 (t := 1) (drops (r := 456) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c355 : W m 456 1 4 → ¬ W m 456 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b27 (t := 1) (drops (r := 456) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c356 : ¬ W m 456 1 5 → W m 456 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 => b26 (t := 1) (rises (r := 456) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c357 : W m 456 2 3 → ¬ W m 456 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b24 (t := 2) (drops (r := 456) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c358 : W m 456 2 4 → ¬ W m 456 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b27 (t := 2) (drops (r := 456) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c359 : ¬ W m 456 2 5 → W m 456 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b26 (t := 2) (rises (r := 456) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c360 : E m 3 3 4 → W m 456 3 3 → False :=
  fun a0 a1 => G3 456 3 3 4 lt34 lt49 a0 (f21 h) a1

theorem c361 : W m 456 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b27 (t := 3) (drops (r := 456) (i := 4) (b := 5) (by decide) (by decide) a0 (f21 h)) a1

theorem c362 : ¬ W m 456 3 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 => b26 (t := 3) (rises (r := 456) (i := 5) (b := 3) (by decide) (by decide) a0 (f22 h)) a1 a2

theorem c363 : E m 0 3 4 → ¬ W m 424 1 4 → False :=
  fun a0 a1 => G3 424 0 3 4 lt34 lt49 a0 a1 rfl

theorem c364 : E m 0 4 6 → W m 424 1 6 → False :=
  fun a0 a1 => G5 424 0 4 6 lt46 lt69 a0 a1 bitZero bitZero

theorem c365 : ¬ W m 424 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → False :=
  fun a0 a1 a2 a3 => b28 (t := 0) (drops (r := 424) (i := 3) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c366 : W m 424 1 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b25 (t := 0) (rises (r := 424) (i := 4) (b := 3) (by decide) (by decide) bitZero a0) a1

theorem c367 : ¬ W m 424 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b21 (t := 0) (drops (r := 424) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c368 : W m 424 1 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 => b29 (t := 0) (rises (r := 424) (i := 6) (b := 3) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c369 : E m 1 3 4 → ¬ W m 424 2 4 → W m 424 1 3 → False :=
  fun a0 a1 a2 => G3 424 1 3 4 lt34 lt49 a0 a1 a2

theorem c370 : E m 1 3 5 → ¬ W m 424 2 3 → W m 424 1 3 → W m 424 1 5 → False :=
  fun a0 a1 a2 a3 => G2 424 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c371 : E m 1 4 5 → ¬ W m 424 2 4 → W m 424 1 4 → W m 424 1 5 → False :=
  fun a0 a1 a2 a3 => G2 424 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c372 : E m 1 4 6 → W m 424 2 6 → ¬ W m 424 1 4 → ¬ W m 424 1 6 → False :=
  fun a0 a1 a2 a3 => G5 424 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c373 : E m 1 5 6 → W m 424 2 5 → ¬ W m 424 1 6 → False :=
  fun a0 a1 a2 => G1 424 1 5 6 lt56 lt69 a0 a1 a2

theorem c374 : W m 424 1 4 → ¬ W m 424 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b30 (t := 1) (drops (r := 424) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c375 : ¬ W m 424 1 4 → W m 424 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b25 (t := 1) (rises (r := 424) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c376 : W m 424 1 5 → ¬ W m 424 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b21 (t := 1) (drops (r := 424) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c377 : ¬ W m 424 1 6 → W m 424 2 6 → ¬ E m 1 3 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b29 (t := 1) (rises (r := 424) (i := 6) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c378 : E m 2 3 4 → W m 424 3 3 → ¬ W m 424 2 4 → False :=
  fun a0 a1 a2 => G1 424 2 3 4 lt34 lt49 a0 a1 a2

theorem c379 : E m 2 4 5 → ¬ W m 424 3 4 → W m 424 2 4 → W m 424 2 5 → False :=
  fun a0 a1 a2 a3 => G2 424 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c380 : E m 2 5 6 → W m 424 3 5 → ¬ W m 424 2 6 → False :=
  fun a0 a1 a2 => G1 424 2 5 6 lt56 lt69 a0 a1 a2

theorem c381 : W m 424 2 3 → ¬ W m 424 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b28 (t := 2) (drops (r := 424) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c382 : W m 424 2 4 → ¬ W m 424 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b30 (t := 2) (drops (r := 424) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c383 : ¬ W m 424 2 5 → W m 424 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b26 (t := 2) (rises (r := 424) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c384 : ¬ W m 424 2 6 → W m 424 3 6 → ¬ E m 2 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b29 (t := 2) (rises (r := 424) (i := 6) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c385 : E m 3 3 4 → W m 424 3 3 → False :=
  fun a0 a1 => G3 424 3 3 4 lt34 lt49 a0 (f23 h) a1

theorem c386 : E m 3 3 5 → ¬ W m 424 3 3 → ¬ W m 424 3 5 → False :=
  fun a0 a1 a2 => G5 424 3 3 5 lt35 lt59 a0 (f24 h) a1 a2

theorem c387 : E m 3 5 6 → ¬ W m 424 3 6 → False :=
  fun a0 a1 => G1 424 3 5 6 lt56 lt69 a0 (f24 h) a1

theorem c388 : W m 424 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b30 (t := 3) (drops (r := 424) (i := 4) (b := 6) (by decide) (by decide) a0 (f23 h)) a1 a2

theorem c389 : ¬ W m 424 3 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 => b26 (t := 3) (rises (r := 424) (i := 5) (b := 3) (by decide) (by decide) a0 (f24 h)) a1 a2

theorem c390 : E m 0 5 8 → W m 120 1 5 → False :=
  fun a0 a1 => G1 120 0 5 8 lt58 lt89 a0 a1 bitZero

theorem c391 : E m 0 6 8 → W m 120 1 6 → False :=
  fun a0 a1 => G1 120 0 6 8 lt68 lt89 a0 a1 bitZero

theorem c392 : W m 120 1 7 → ¬ E m 0 3 7 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 a3 a4 => b31 (t := 0) (rises (r := 120) (i := 7) (b := 3) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c393 : E m 1 5 7 → W m 120 2 7 → ¬ W m 120 1 5 → ¬ W m 120 1 7 → False :=
  fun a0 a1 a2 a3 => G5 120 1 5 7 lt57 lt79 a0 a1 a2 a3

theorem c394 : E m 1 6 7 → W m 120 2 7 → ¬ W m 120 1 6 → ¬ W m 120 1 7 → False :=
  fun a0 a1 a2 a3 => G5 120 1 6 7 lt67 lt79 a0 a1 a2 a3

theorem c395 : ¬ W m 120 1 5 → W m 120 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 => b26 (t := 1) (rises (r := 120) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c396 : ¬ W m 120 1 7 → W m 120 2 7 → ¬ E m 1 3 7 → ¬ E m 1 4 7 → ¬ E m 1 5 7 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b31 (t := 1) (rises (r := 120) (i := 7) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c397 : E m 2 5 7 → W m 120 3 5 → ¬ W m 120 2 7 → False :=
  fun a0 a1 a2 => G1 120 2 5 7 lt57 lt79 a0 a1 a2

theorem c398 : E m 2 6 7 → W m 120 3 6 → ¬ W m 120 2 7 → False :=
  fun a0 a1 a2 => G1 120 2 6 7 lt67 lt79 a0 a1 a2

theorem c399 : ¬ W m 120 2 5 → W m 120 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b26 (t := 2) (rises (r := 120) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c400 : E m 3 5 6 → ¬ W m 120 3 5 → False :=
  fun a0 a1 => G0 120 3 5 6 lt56 lt69 a0 (f25 h) a1

theorem c401 : E m 3 5 6 → ¬ W m 120 3 6 → False :=
  fun a0 a1 => G1 120 3 5 6 lt56 lt69 a0 (f25 h) a1

theorem c402 : E m 0 5 6 → ¬ W m 96 1 5 → False :=
  fun a0 a1 => G2 96 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c403 : E m 0 5 6 → ¬ W m 96 1 6 → False :=
  fun a0 a1 => G3 96 0 5 6 lt56 lt69 a0 a1 rfl

theorem c404 : E m 0 5 7 → ¬ W m 96 1 7 → False :=
  fun a0 a1 => G3 96 0 5 7 lt57 lt79 a0 a1 rfl

theorem c405 : E m 0 5 8 → W m 96 1 5 → False :=
  fun a0 a1 => G1 96 0 5 8 lt58 lt89 a0 a1 bitZero

theorem c406 : E m 0 6 7 → ¬ W m 96 1 7 → False :=
  fun a0 a1 => G3 96 0 6 7 lt67 lt79 a0 a1 rfl

theorem c407 : ¬ W m 96 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → ¬ E m 0 5 8 → False :=
  fun a0 a1 a2 a3 => b19 (t := 0) (drops (r := 96) (i := 5) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c408 : ¬ W m 96 1 6 → ¬ E m 0 6 7 → ¬ E m 0 6 8 → False :=
  fun a0 a1 a2 => b14 (t := 0) (drops (r := 96) (i := 6) (b := 8) (by decide) (by decide) rfl a0) a1 a2

theorem c409 : W m 96 1 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 => b3 (t := 0) (rises (r := 96) (i := 7) (b := 5) (by decide) (by decide) bitZero a0) a1 a2

theorem c410 : E m 1 5 6 → ¬ W m 96 2 5 → W m 96 1 5 → W m 96 1 6 → False :=
  fun a0 a1 a2 a3 => G2 96 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c411 : E m 1 5 7 → ¬ W m 96 2 5 → W m 96 1 5 → W m 96 1 7 → False :=
  fun a0 a1 a2 a3 => G2 96 1 5 7 lt57 lt79 a0 a1 a2 a3

theorem c412 : E m 1 5 7 → ¬ W m 96 2 7 → W m 96 1 5 → False :=
  fun a0 a1 a2 => G3 96 1 5 7 lt57 lt79 a0 a1 a2

theorem c413 : E m 1 6 7 → ¬ W m 96 2 7 → W m 96 1 6 → False :=
  fun a0 a1 a2 => G3 96 1 6 7 lt67 lt79 a0 a1 a2

theorem c414 : W m 96 1 5 → ¬ W m 96 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → ¬ E m 1 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b19 (t := 1) (drops (r := 96) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c415 : W m 96 1 6 → ¬ W m 96 2 6 → ¬ E m 1 6 7 → ¬ E m 1 6 8 → False :=
  fun a0 a1 a2 a3 => b14 (t := 1) (drops (r := 96) (i := 6) (b := 8) (by decide) (by decide) a0 a1) a2 a3

theorem c416 : W m 96 1 7 → ¬ W m 96 2 7 → ¬ E m 1 7 8 → False :=
  fun a0 a1 a2 => b20 (t := 1) (drops (r := 96) (i := 7) (b := 8) (by decide) (by decide) a0 a1) a2

theorem c417 : E m 2 5 7 → ¬ W m 96 3 5 → W m 96 2 5 → W m 96 2 7 → False :=
  fun a0 a1 a2 a3 => G2 96 2 5 7 lt57 lt79 a0 a1 a2 a3

theorem c418 : E m 2 6 7 → ¬ W m 96 3 6 → W m 96 2 6 → W m 96 2 7 → False :=
  fun a0 a1 a2 a3 => G2 96 2 6 7 lt67 lt79 a0 a1 a2 a3

theorem c419 : W m 96 2 5 → ¬ W m 96 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → ¬ E m 2 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b19 (t := 2) (drops (r := 96) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c420 : E m 3 5 6 → W m 96 3 5 → False :=
  fun a0 a1 => G3 96 3 5 6 lt56 lt69 a0 (f26 h) a1

theorem c421 : E m 3 5 6 → W m 96 3 6 → False :=
  fun a0 a1 => G4 96 3 5 6 lt56 lt69 a0 (f26 h) a1

theorem c422 : E m 0 3 6 → W m 435 1 6 → False :=
  fun a0 a1 => G5 435 0 3 6 lt36 lt69 a0 a1 bitZero bitZero

theorem c423 : E m 1 5 6 → W m 435 2 5 → ¬ W m 435 1 6 → False :=
  fun a0 a1 a2 => G1 435 1 5 6 lt56 lt69 a0 a1 a2

theorem c424 : E m 2 4 5 → W m 435 3 4 → ¬ W m 435 2 5 → False :=
  fun a0 a1 a2 => G1 435 2 4 5 lt45 lt59 a0 a1 a2

theorem c425 : E m 3 3 4 → ¬ W m 435 3 4 → False :=
  fun a0 a1 => G1 435 3 3 4 lt34 lt49 a0 (f27 h) a1

theorem c426 : E m 0 5 8 → W m 56 1 5 → False :=
  fun a0 a1 => G1 56 0 5 8 lt58 lt89 a0 a1 bitZero

theorem c427 : E m 0 6 7 → W m 56 1 7 → False :=
  fun a0 a1 => G5 56 0 6 7 lt67 lt79 a0 a1 bitZero bitZero

theorem c428 : E m 1 5 7 → W m 56 2 7 → ¬ W m 56 1 5 → ¬ W m 56 1 7 → False :=
  fun a0 a1 a2 a3 => G5 56 1 5 7 lt57 lt79 a0 a1 a2 a3

theorem c429 : ¬ W m 56 2 7 → W m 56 3 7 → ¬ E m 2 3 7 → ¬ E m 2 4 7 → ¬ E m 2 5 7 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b31 (t := 2) (rises (r := 56) (i := 7) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c430 : ¬ W m 56 3 7 → ¬ E m 3 3 7 → ¬ E m 3 4 7 → ¬ E m 3 5 7 → ¬ E m 3 6 7 → False :=
  fun a0 a1 a2 a3 a4 => b31 (t := 3) (rises (r := 56) (i := 7) (b := 3) (by decide) (by decide) a0 (f28 h)) a1 a2 a3 a4

theorem c431 : E m 0 1 2 → ¬ W m 482 1 2 → False :=
  fun a0 a1 => G3 482 0 1 2 lt12 lt29 a0 a1 rfl

theorem c432 : W m 482 1 2 → ¬ W m 482 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b32 (t := 1) (drops (r := 482) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c433 : E m 2 2 3 → ¬ W m 482 3 3 → W m 482 2 2 → False :=
  fun a0 a1 a2 => G3 482 2 2 3 lt23 lt39 a0 a1 a2

theorem c434 : W m 482 2 2 → ¬ W m 482 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b32 (t := 2) (drops (r := 482) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c435 : E m 3 2 3 → W m 482 3 2 → False :=
  fun a0 a1 => G3 482 3 2 3 lt23 lt39 a0 (f29 h) a1

theorem c436 : W m 482 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b33 (t := 3) (drops (r := 482) (i := 3) (b := 4) (by decide) (by decide) a0 (f29 h)) a1

theorem c437 : E m 0 1 4 → ¬ W m 258 1 4 → False :=
  fun a0 a1 => G3 258 0 1 4 lt14 lt49 a0 a1 rfl

theorem c438 : E m 1 4 5 → ¬ W m 258 2 5 → W m 258 1 4 → False :=
  fun a0 a1 a2 => G3 258 1 4 5 lt45 lt59 a0 a1 a2

theorem c439 : W m 258 2 5 → ¬ W m 258 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → False :=
  fun a0 a1 a2 a3 => b1 (t := 2) (drops (r := 258) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c440 : E m 3 5 6 → W m 258 3 5 → False :=
  fun a0 a1 => G3 258 3 5 6 lt56 lt69 a0 (f30 h) a1

theorem c441 : E m 0 3 4 → W m 458 1 3 → False :=
  fun a0 a1 => G1 458 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c442 : W m 458 1 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b23 (t := 0) (rises (r := 458) (i := 2) (b := 1) (by decide) (by decide) bitZero a0) a1

theorem c443 : W m 458 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b34 (t := 0) (rises (r := 458) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c444 : W m 458 1 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b5 (t := 0) (rises (r := 458) (i := 5) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c445 : E m 1 2 3 → W m 458 2 3 → ¬ W m 458 1 2 → ¬ W m 458 1 3 → False :=
  fun a0 a1 a2 a3 => G5 458 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c446 : E m 1 4 5 → W m 458 2 5 → ¬ W m 458 1 4 → ¬ W m 458 1 5 → False :=
  fun a0 a1 a2 a3 => G5 458 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c447 : ¬ W m 458 1 5 → W m 458 2 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b5 (t := 1) (rises (r := 458) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c448 : E m 2 3 5 → W m 458 3 5 → ¬ W m 458 2 3 → ¬ W m 458 2 5 → False :=
  fun a0 a1 a2 a3 => G5 458 2 3 5 lt35 lt59 a0 a1 a2 a3

theorem c449 : ¬ W m 458 2 5 → W m 458 3 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b5 (t := 2) (rises (r := 458) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c450 : E m 3 4 5 → ¬ W m 458 3 5 → False :=
  fun a0 a1 => G1 458 3 4 5 lt45 lt59 a0 (f31 h) a1

theorem c451 : E m 0 1 2 → ¬ W m 354 1 2 → False :=
  fun a0 a1 => G3 354 0 1 2 lt12 lt29 a0 a1 rfl

theorem c452 : E m 0 5 6 → ¬ W m 354 1 5 → False :=
  fun a0 a1 => G2 354 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c453 : ¬ W m 354 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b1 (t := 0) (drops (r := 354) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c454 : E m 1 2 5 → ¬ W m 354 2 2 → W m 354 1 2 → W m 354 1 5 → False :=
  fun a0 a1 a2 a3 => G2 354 1 2 5 lt25 lt59 a0 a1 a2 a3

theorem c455 : E m 2 2 3 → ¬ W m 354 3 3 → W m 354 2 2 → False :=
  fun a0 a1 a2 => G3 354 2 2 3 lt23 lt39 a0 a1 a2

theorem c456 : E m 2 2 4 → ¬ W m 354 3 4 → W m 354 2 2 → False :=
  fun a0 a1 a2 => G3 354 2 2 4 lt24 lt49 a0 a1 a2

theorem c457 : E m 3 3 4 → W m 354 3 3 → False :=
  fun a0 a1 => G3 354 3 3 4 lt34 lt49 a0 (f32 h) a1

theorem c458 : E m 3 3 4 → W m 354 3 4 → False :=
  fun a0 a1 => G4 354 3 3 4 lt34 lt49 a0 (f32 h) a1

theorem c459 : ¬ W m 288 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b1 (t := 0) (drops (r := 288) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c460 : W m 288 1 5 → ¬ W m 288 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → False :=
  fun a0 a1 a2 a3 => b1 (t := 1) (drops (r := 288) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c461 : W m 288 2 5 → ¬ W m 288 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → False :=
  fun a0 a1 a2 a3 => b1 (t := 2) (drops (r := 288) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c462 : E m 3 5 6 → W m 288 3 5 → False :=
  fun a0 a1 => G3 288 3 5 6 lt56 lt69 a0 (f33 h) a1

theorem c463 : E m 0 4 6 → W m 440 1 4 → False :=
  fun a0 a1 => G1 440 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c464 : E m 0 5 6 → W m 440 1 5 → False :=
  fun a0 a1 => G1 440 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c465 : W m 440 1 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 => b29 (t := 0) (rises (r := 440) (i := 6) (b := 3) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c466 : E m 1 4 6 → W m 440 2 4 → ¬ W m 440 1 6 → False :=
  fun a0 a1 a2 => G1 440 1 4 6 lt46 lt69 a0 a1 a2

theorem c467 : E m 1 5 6 → W m 440 2 5 → ¬ W m 440 1 5 → False :=
  fun a0 a1 a2 => G0 440 1 5 6 lt56 lt69 a0 a1 a2

theorem c468 : E m 1 5 6 → W m 440 2 5 → ¬ W m 440 1 6 → False :=
  fun a0 a1 a2 => G1 440 1 5 6 lt56 lt69 a0 a1 a2

theorem c469 : ¬ W m 440 1 4 → W m 440 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b25 (t := 1) (rises (r := 440) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c470 : ¬ W m 440 1 5 → W m 440 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 => b26 (t := 1) (rises (r := 440) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c471 : ¬ W m 440 1 6 → W m 440 2 6 → ¬ E m 1 3 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b29 (t := 1) (rises (r := 440) (i := 6) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c472 : E m 2 4 5 → W m 440 3 4 → ¬ W m 440 2 4 → False :=
  fun a0 a1 a2 => G0 440 2 4 5 lt45 lt59 a0 a1 a2

theorem c473 : E m 2 4 5 → W m 440 3 4 → ¬ W m 440 2 5 → False :=
  fun a0 a1 a2 => G1 440 2 4 5 lt45 lt59 a0 a1 a2

theorem c474 : E m 2 4 6 → W m 440 3 4 → ¬ W m 440 2 6 → False :=
  fun a0 a1 a2 => G1 440 2 4 6 lt46 lt69 a0 a1 a2

theorem c475 : E m 2 5 6 → W m 440 3 5 → ¬ W m 440 2 6 → False :=
  fun a0 a1 a2 => G1 440 2 5 6 lt56 lt69 a0 a1 a2

theorem c476 : ¬ W m 440 2 4 → W m 440 3 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b25 (t := 2) (rises (r := 440) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c477 : ¬ W m 440 2 5 → W m 440 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b26 (t := 2) (rises (r := 440) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c478 : E m 3 4 5 → ¬ W m 440 3 4 → False :=
  fun a0 a1 => G0 440 3 4 5 lt45 lt59 a0 (f34 h) a1

theorem c479 : E m 3 4 5 → ¬ W m 440 3 5 → False :=
  fun a0 a1 => G1 440 3 4 5 lt45 lt59 a0 (f34 h) a1

theorem c480 : ¬ W m 440 3 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b25 (t := 3) (rises (r := 440) (i := 4) (b := 3) (by decide) (by decide) a0 (f34 h)) a1

theorem c481 : E m 0 5 7 → W m 368 1 5 → False :=
  fun a0 a1 => G1 368 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c482 : E m 0 6 7 → W m 368 1 6 → False :=
  fun a0 a1 => G1 368 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c483 : W m 368 1 7 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 a3 => b35 (t := 0) (rises (r := 368) (i := 7) (b := 4) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c484 : E m 1 5 6 → W m 368 2 5 → ¬ W m 368 1 5 → False :=
  fun a0 a1 a2 => G0 368 1 5 6 lt56 lt69 a0 a1 a2

theorem c485 : E m 1 5 6 → W m 368 2 5 → ¬ W m 368 1 6 → False :=
  fun a0 a1 a2 => G1 368 1 5 6 lt56 lt69 a0 a1 a2

theorem c486 : E m 1 5 7 → W m 368 2 5 → ¬ W m 368 1 5 → False :=
  fun a0 a1 a2 => G0 368 1 5 7 lt57 lt79 a0 a1 a2

theorem c487 : E m 1 5 7 → W m 368 2 5 → ¬ W m 368 1 7 → False :=
  fun a0 a1 a2 => G1 368 1 5 7 lt57 lt79 a0 a1 a2

theorem c488 : E m 1 6 7 → W m 368 2 6 → ¬ W m 368 1 7 → False :=
  fun a0 a1 a2 => G1 368 1 6 7 lt67 lt79 a0 a1 a2

theorem c489 : ¬ W m 368 1 5 → W m 368 2 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b9 (t := 1) (rises (r := 368) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c490 : ¬ W m 368 1 6 → W m 368 2 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 => b8 (t := 1) (rises (r := 368) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c491 : ¬ W m 368 1 7 → W m 368 2 7 → ¬ E m 1 4 7 → ¬ E m 1 5 7 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 a3 a4 => b35 (t := 1) (rises (r := 368) (i := 7) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c492 : E m 2 5 6 → W m 368 3 5 → ¬ W m 368 2 5 → False :=
  fun a0 a1 a2 => G0 368 2 5 6 lt56 lt69 a0 a1 a2

theorem c493 : E m 2 5 6 → W m 368 3 5 → ¬ W m 368 2 6 → False :=
  fun a0 a1 a2 => G1 368 2 5 6 lt56 lt69 a0 a1 a2

theorem c494 : E m 2 5 7 → W m 368 3 5 → ¬ W m 368 2 7 → False :=
  fun a0 a1 a2 => G1 368 2 5 7 lt57 lt79 a0 a1 a2

theorem c495 : E m 2 6 7 → W m 368 3 6 → ¬ W m 368 2 6 → False :=
  fun a0 a1 a2 => G0 368 2 6 7 lt67 lt79 a0 a1 a2

theorem c496 : E m 2 6 7 → W m 368 3 6 → ¬ W m 368 2 7 → False :=
  fun a0 a1 a2 => G1 368 2 6 7 lt67 lt79 a0 a1 a2

theorem c497 : ¬ W m 368 2 5 → W m 368 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b9 (t := 2) (rises (r := 368) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c498 : E m 3 5 6 → ¬ W m 368 3 5 → False :=
  fun a0 a1 => G0 368 3 5 6 lt56 lt69 a0 (f35 h) a1

theorem c499 : E m 3 5 6 → ¬ W m 368 3 6 → False :=
  fun a0 a1 => G1 368 3 5 6 lt56 lt69 a0 (f35 h) a1

theorem c500 : E m 3 5 7 → ¬ W m 368 3 5 → False :=
  fun a0 a1 => G0 368 3 5 7 lt57 lt79 a0 (f35 h) a1

theorem c501 : ¬ W m 368 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b9 (t := 3) (rises (r := 368) (i := 5) (b := 4) (by decide) (by decide) a0 (f35 h)) a1

theorem c502 : E m 0 1 2 → ¬ W m 498 1 2 → False :=
  fun a0 a1 => G3 498 0 1 2 lt12 lt29 a0 a1 rfl

theorem c503 : ¬ W m 498 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → False :=
  fun a0 a1 a2 => b36 (t := 0) (drops (r := 498) (i := 1) (b := 3) (by decide) (by decide) rfl a0) a1 a2

theorem c504 : E m 1 1 2 → ¬ W m 498 2 2 → W m 498 1 1 → False :=
  fun a0 a1 a2 => G3 498 1 1 2 lt12 lt29 a0 a1 a2

theorem c505 : W m 498 1 2 → ¬ W m 498 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b37 (t := 1) (drops (r := 498) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c506 : W m 498 2 2 → ¬ W m 498 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b37 (t := 2) (drops (r := 498) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c507 : W m 498 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b37 (t := 3) (drops (r := 498) (i := 2) (b := 3) (by decide) (by decide) a0 (f36 h)) a1

theorem c508 : E m 0 4 7 → ¬ W m 112 1 7 → False :=
  fun a0 a1 => G3 112 0 4 7 lt47 lt79 a0 a1 rfl

theorem c509 : E m 0 5 6 → ¬ W m 112 1 5 → False :=
  fun a0 a1 => G2 112 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c510 : E m 0 5 7 → W m 112 1 5 → False :=
  fun a0 a1 => G1 112 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c511 : E m 0 6 7 → W m 112 1 6 → False :=
  fun a0 a1 => G1 112 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c512 : E m 0 6 8 → W m 112 1 6 → False :=
  fun a0 a1 => G1 112 0 6 8 lt68 lt89 a0 a1 bitZero

theorem c513 : W m 112 1 8 → ¬ E m 0 4 8 → ¬ E m 0 5 8 → ¬ E m 0 6 8 → ¬ E m 0 7 8 → False :=
  fun a0 a1 a2 a3 a4 => b38 (t := 0) (rises (r := 112) (i := 8) (b := 4) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c514 : E m 1 5 7 → ¬ W m 112 2 5 → W m 112 1 5 → W m 112 1 7 → False :=
  fun a0 a1 a2 a3 => G2 112 1 5 7 lt57 lt79 a0 a1 a2 a3

theorem c515 : E m 1 6 8 → W m 112 2 6 → ¬ W m 112 1 8 → False :=
  fun a0 a1 a2 => G1 112 1 6 8 lt68 lt89 a0 a1 a2

theorem c516 : ¬ W m 112 1 5 → W m 112 2 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b9 (t := 1) (rises (r := 112) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c517 : ¬ W m 112 1 6 → W m 112 2 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 => b8 (t := 1) (rises (r := 112) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c518 : E m 2 5 6 → W m 112 3 6 → ¬ W m 112 2 5 → ¬ W m 112 2 6 → False :=
  fun a0 a1 a2 a3 => G5 112 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c519 : W m 112 2 5 → ¬ W m 112 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → ¬ E m 2 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b19 (t := 2) (drops (r := 112) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c520 : ¬ W m 112 2 6 → W m 112 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 => b8 (t := 2) (rises (r := 112) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c521 : E m 3 4 5 → W m 112 3 5 → False :=
  fun a0 a1 => G4 112 3 4 5 lt45 lt59 a0 (f37 h) a1

theorem c522 : E m 3 6 7 → ¬ W m 112 3 6 → False :=
  fun a0 a1 => G0 112 3 6 7 lt67 lt79 a0 (f38 h) a1

theorem c523 : ¬ W m 112 3 6 → ¬ E m 3 4 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 a2 => b8 (t := 3) (rises (r := 112) (i := 6) (b := 4) (by decide) (by decide) a0 (f38 h)) a1 a2

theorem c524 : E m 0 1 4 → ¬ W m 418 1 4 → False :=
  fun a0 a1 => G3 418 0 1 4 lt14 lt49 a0 a1 rfl

theorem c525 : ¬ W m 418 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b21 (t := 0) (drops (r := 418) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c526 : E m 1 4 5 → ¬ W m 418 2 4 → W m 418 1 4 → W m 418 1 5 → False :=
  fun a0 a1 a2 a3 => G2 418 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c527 : W m 418 2 4 → ¬ W m 418 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b30 (t := 2) (drops (r := 418) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c528 : W m 418 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b30 (t := 3) (drops (r := 418) (i := 4) (b := 6) (by decide) (by decide) a0 (f39 h)) a1 a2

theorem c529 : E m 0 4 7 → W m 376 1 4 → False :=
  fun a0 a1 => G1 376 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c530 : E m 0 5 7 → W m 376 1 5 → False :=
  fun a0 a1 => G1 376 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c531 : E m 0 6 7 → W m 376 1 6 → False :=
  fun a0 a1 => G1 376 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c532 : E m 1 4 5 → W m 376 2 4 → ¬ W m 376 1 5 → False :=
  fun a0 a1 a2 => G1 376 1 4 5 lt45 lt59 a0 a1 a2

theorem c533 : E m 1 5 6 → W m 376 2 5 → ¬ W m 376 1 5 → False :=
  fun a0 a1 a2 => G0 376 1 5 6 lt56 lt69 a0 a1 a2

theorem c534 : E m 1 5 6 → W m 376 2 5 → ¬ W m 376 1 6 → False :=
  fun a0 a1 a2 => G1 376 1 5 6 lt56 lt69 a0 a1 a2

theorem c535 : ¬ W m 376 1 4 → W m 376 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b25 (t := 1) (rises (r := 376) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c536 : ¬ W m 376 1 5 → W m 376 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 => b26 (t := 1) (rises (r := 376) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c537 : ¬ W m 376 1 6 → W m 376 2 6 → ¬ E m 1 3 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b29 (t := 1) (rises (r := 376) (i := 6) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c538 : E m 2 4 5 → W m 376 3 4 → ¬ W m 376 2 5 → False :=
  fun a0 a1 a2 => G1 376 2 4 5 lt45 lt59 a0 a1 a2

theorem c539 : E m 2 4 6 → W m 376 3 4 → ¬ W m 376 2 6 → False :=
  fun a0 a1 a2 => G1 376 2 4 6 lt46 lt69 a0 a1 a2

theorem c540 : E m 2 5 6 → W m 376 3 5 → ¬ W m 376 2 5 → False :=
  fun a0 a1 a2 => G0 376 2 5 6 lt56 lt69 a0 a1 a2

theorem c541 : ¬ W m 376 2 4 → W m 376 3 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b25 (t := 2) (rises (r := 376) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c542 : ¬ W m 376 2 5 → W m 376 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b26 (t := 2) (rises (r := 376) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c543 : E m 3 4 5 → ¬ W m 376 3 5 → False :=
  fun a0 a1 => G1 376 3 4 5 lt45 lt59 a0 (f40 h) a1

theorem c544 : E m 3 4 6 → ¬ W m 376 3 4 → False :=
  fun a0 a1 => G0 376 3 4 6 lt46 lt69 a0 (f40 h) a1

theorem c545 : ¬ W m 376 3 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b25 (t := 3) (rises (r := 376) (i := 4) (b := 3) (by decide) (by decide) a0 (f40 h)) a1

theorem c546 : E m 0 5 6 → W m 443 1 5 → False :=
  fun a0 a1 => G1 443 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c547 : ¬ W m 443 1 5 → W m 443 2 5 → ¬ E m 1 0 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b6 (t := 1) (rises (r := 443) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c548 : E m 2 3 5 → W m 443 3 3 → ¬ W m 443 2 5 → False :=
  fun a0 a1 a2 => G1 443 2 3 5 lt35 lt59 a0 a1 a2

theorem c549 : E m 3 2 3 → ¬ W m 443 3 3 → False :=
  fun a0 a1 => G1 443 3 2 3 lt23 lt39 a0 (f41 h) a1

theorem c550 : E m 0 3 4 → W m 419 1 4 → False :=
  fun a0 a1 => G5 419 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c551 : E m 0 3 5 → W m 419 1 3 → False :=
  fun a0 a1 => G0 419 0 3 5 lt35 lt59 a0 a1 bitZero

theorem c552 : E m 0 4 6 → W m 419 1 6 → False :=
  fun a0 a1 => G5 419 0 4 6 lt46 lt69 a0 a1 bitZero bitZero

theorem c553 : E m 0 5 6 → W m 419 1 5 → False :=
  fun a0 a1 => G1 419 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c554 : E m 1 3 6 → W m 419 2 6 → ¬ W m 419 1 3 → ¬ W m 419 1 6 → False :=
  fun a0 a1 a2 a3 => G5 419 1 3 6 lt36 lt69 a0 a1 a2 a3

theorem c555 : E m 1 4 5 → W m 419 2 5 → ¬ W m 419 1 4 → ¬ W m 419 1 5 → False :=
  fun a0 a1 a2 a3 => G5 419 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c556 : ¬ W m 419 2 5 → W m 419 3 5 → ¬ E m 2 0 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b6 (t := 2) (rises (r := 419) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c557 : ¬ W m 419 2 6 → W m 419 3 6 → ¬ E m 2 0 6 → ¬ E m 2 1 6 → ¬ E m 2 2 6 → ¬ E m 2 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b13 (t := 2) (rises (r := 419) (i := 6) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c558 : E m 3 5 6 → ¬ W m 419 3 5 → False :=
  fun a0 a1 => G0 419 3 5 6 lt56 lt69 a0 (f42 h) a1

theorem c559 : E m 3 5 6 → ¬ W m 419 3 6 → False :=
  fun a0 a1 => G1 419 3 5 6 lt56 lt69 a0 (f42 h) a1

theorem c560 : E m 0 3 4 → W m 366 1 3 → False :=
  fun a0 a1 => G1 366 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c561 : E m 0 4 7 → W m 366 1 7 → False :=
  fun a0 a1 => G5 366 0 4 7 lt47 lt79 a0 a1 bitZero bitZero

theorem c562 : E m 0 5 7 → W m 366 1 5 → False :=
  fun a0 a1 => G1 366 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c563 : E m 0 6 7 → W m 366 1 6 → False :=
  fun a0 a1 => G1 366 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c564 : E m 1 3 5 → W m 366 2 5 → ¬ W m 366 1 3 → ¬ W m 366 1 5 → False :=
  fun a0 a1 a2 a3 => G5 366 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c565 : E m 1 3 6 → W m 366 2 6 → ¬ W m 366 1 3 → ¬ W m 366 1 6 → False :=
  fun a0 a1 a2 a3 => G5 366 1 3 6 lt36 lt69 a0 a1 a2 a3

theorem c566 : E m 1 5 6 → W m 366 2 5 → ¬ W m 366 1 5 → False :=
  fun a0 a1 a2 => G0 366 1 5 6 lt56 lt69 a0 a1 a2

theorem c567 : E m 1 5 7 → W m 366 2 5 → ¬ W m 366 1 7 → False :=
  fun a0 a1 a2 => G1 366 1 5 7 lt57 lt79 a0 a1 a2

theorem c568 : E m 1 6 7 → W m 366 2 6 → ¬ W m 366 1 7 → False :=
  fun a0 a1 a2 => G1 366 1 6 7 lt67 lt79 a0 a1 a2

theorem c569 : E m 2 3 5 → W m 366 3 3 → ¬ W m 366 2 5 → False :=
  fun a0 a1 a2 => G1 366 2 3 5 lt35 lt59 a0 a1 a2

theorem c570 : E m 2 4 5 → W m 366 3 4 → ¬ W m 366 2 5 → False :=
  fun a0 a1 a2 => G1 366 2 4 5 lt45 lt59 a0 a1 a2

theorem c571 : E m 2 5 6 → W m 366 3 5 → ¬ W m 366 2 5 → False :=
  fun a0 a1 a2 => G0 366 2 5 6 lt56 lt69 a0 a1 a2

theorem c572 : E m 2 5 6 → W m 366 3 5 → ¬ W m 366 2 6 → False :=
  fun a0 a1 a2 => G1 366 2 5 6 lt56 lt69 a0 a1 a2

theorem c573 : E m 3 3 4 → ¬ W m 366 3 3 → False :=
  fun a0 a1 => G0 366 3 3 4 lt34 lt49 a0 (f43 h) a1

theorem c574 : E m 3 3 4 → ¬ W m 366 3 4 → False :=
  fun a0 a1 => G1 366 3 3 4 lt34 lt49 a0 (f43 h) a1

theorem c575 : E m 3 3 5 → ¬ W m 366 3 3 → False :=
  fun a0 a1 => G0 366 3 3 5 lt35 lt59 a0 (f43 h) a1

theorem c576 : E m 3 3 5 → ¬ W m 366 3 5 → False :=
  fun a0 a1 => G1 366 3 3 5 lt35 lt59 a0 (f43 h) a1

theorem c577 : E m 3 4 5 → ¬ W m 366 3 5 → False :=
  fun a0 a1 => G1 366 3 4 5 lt45 lt59 a0 (f44 h) a1

theorem c578 : W m 124 1 7 → ¬ E m 0 2 7 → ¬ E m 0 3 7 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b10 (t := 0) (rises (r := 124) (i := 7) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c579 : E m 1 5 7 → W m 124 2 5 → ¬ W m 124 1 7 → False :=
  fun a0 a1 a2 => G1 124 1 5 7 lt57 lt79 a0 a1 a2

theorem c580 : E m 1 6 7 → W m 124 2 6 → ¬ W m 124 1 7 → False :=
  fun a0 a1 a2 => G1 124 1 6 7 lt67 lt79 a0 a1 a2

theorem c581 : E m 2 5 6 → W m 124 3 5 → ¬ W m 124 2 5 → False :=
  fun a0 a1 a2 => G0 124 2 5 6 lt56 lt69 a0 a1 a2

theorem c582 : E m 2 5 6 → W m 124 3 5 → ¬ W m 124 2 6 → False :=
  fun a0 a1 a2 => G1 124 2 5 6 lt56 lt69 a0 a1 a2

theorem c583 : E m 3 4 5 → ¬ W m 124 3 5 → False :=
  fun a0 a1 => G1 124 3 4 5 lt45 lt59 a0 (f45 h) a1

theorem c584 : E m 0 4 7 → W m 108 1 7 → False :=
  fun a0 a1 => G5 108 0 4 7 lt47 lt79 a0 a1 bitZero bitZero

theorem c585 : E m 0 5 8 → W m 108 1 5 → False :=
  fun a0 a1 => G1 108 0 5 8 lt58 lt89 a0 a1 bitZero

theorem c586 : E m 0 6 8 → W m 108 1 6 → False :=
  fun a0 a1 => G1 108 0 6 8 lt68 lt89 a0 a1 bitZero

theorem c587 : E m 1 5 7 → W m 108 2 7 → ¬ W m 108 1 5 → ¬ W m 108 1 7 → False :=
  fun a0 a1 a2 a3 => G5 108 1 5 7 lt57 lt79 a0 a1 a2 a3

theorem c588 : E m 1 6 7 → W m 108 2 7 → ¬ W m 108 1 6 → ¬ W m 108 1 7 → False :=
  fun a0 a1 a2 a3 => G5 108 1 6 7 lt67 lt79 a0 a1 a2 a3

theorem c589 : E m 2 5 7 → W m 108 3 5 → ¬ W m 108 2 7 → False :=
  fun a0 a1 a2 => G1 108 2 5 7 lt57 lt79 a0 a1 a2

theorem c590 : E m 2 6 7 → W m 108 3 6 → ¬ W m 108 2 7 → False :=
  fun a0 a1 a2 => G1 108 2 6 7 lt67 lt79 a0 a1 a2

theorem c591 : E m 3 5 6 → ¬ W m 108 3 5 → False :=
  fun a0 a1 => G0 108 3 5 6 lt56 lt69 a0 (f46 h) a1

theorem c592 : E m 3 5 6 → ¬ W m 108 3 6 → False :=
  fun a0 a1 => G1 108 3 5 6 lt56 lt69 a0 (f46 h) a1

theorem c593 : E m 0 1 3 → ¬ W m 330 1 1 → False :=
  fun a0 a1 => G2 330 0 1 3 lt13 lt39 a0 a1 rfl rfl

theorem c594 : E m 0 3 7 → W m 330 1 3 → False :=
  fun a0 a1 => G1 330 0 3 7 lt37 lt79 a0 a1 bitZero

theorem c595 : E m 0 4 5 → W m 330 1 5 → False :=
  fun a0 a1 => G5 330 0 4 5 lt45 lt59 a0 a1 bitZero bitZero

theorem c596 : E m 0 5 6 → W m 330 1 5 → False :=
  fun a0 a1 => G0 330 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c597 : E m 0 5 7 → W m 330 1 5 → False :=
  fun a0 a1 => G0 330 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c598 : E m 0 5 7 → W m 330 1 7 → False :=
  fun a0 a1 => G5 330 0 5 7 lt57 lt79 a0 a1 bitZero bitZero

theorem c599 : W m 330 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b34 (t := 0) (rises (r := 330) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c600 : W m 330 1 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b5 (t := 0) (rises (r := 330) (i := 5) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c601 : E m 1 1 2 → ¬ W m 330 2 2 → W m 330 1 1 → False :=
  fun a0 a1 a2 => G3 330 1 1 2 lt12 lt29 a0 a1 a2

theorem c602 : E m 1 3 5 → W m 330 2 5 → ¬ W m 330 1 3 → ¬ W m 330 1 5 → False :=
  fun a0 a1 a2 a3 => G5 330 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c603 : E m 1 4 5 → W m 330 2 5 → ¬ W m 330 1 4 → ¬ W m 330 1 5 → False :=
  fun a0 a1 a2 a3 => G5 330 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c604 : E m 1 5 7 → W m 330 2 7 → ¬ W m 330 1 5 → ¬ W m 330 1 7 → False :=
  fun a0 a1 a2 a3 => G5 330 1 5 7 lt57 lt79 a0 a1 a2 a3

theorem c605 : ¬ W m 330 1 5 → W m 330 2 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b5 (t := 1) (rises (r := 330) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c606 : ¬ W m 330 1 7 → W m 330 2 7 → ¬ E m 1 1 7 → ¬ E m 1 2 7 → ¬ E m 1 3 7 → ¬ E m 1 4 7 → ¬ E m 1 5 7 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b39 (t := 1) (rises (r := 330) (i := 7) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c607 : E m 2 2 4 → ¬ W m 330 3 4 → W m 330 2 2 → False :=
  fun a0 a1 a2 => G3 330 2 2 4 lt24 lt49 a0 a1 a2

theorem c608 : E m 2 5 7 → W m 330 3 5 → ¬ W m 330 2 5 → False :=
  fun a0 a1 a2 => G0 330 2 5 7 lt57 lt79 a0 a1 a2

theorem c609 : E m 2 6 7 → W m 330 3 6 → ¬ W m 330 2 7 → False :=
  fun a0 a1 a2 => G1 330 2 6 7 lt67 lt79 a0 a1 a2

theorem c610 : ¬ W m 330 2 5 → W m 330 3 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b5 (t := 2) (rises (r := 330) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c611 : E m 3 3 4 → W m 330 3 4 → False :=
  fun a0 a1 => G4 330 3 3 4 lt34 lt49 a0 (f47 h) a1

theorem c612 : E m 3 5 6 → ¬ W m 330 3 5 → False :=
  fun a0 a1 => G0 330 3 5 6 lt56 lt69 a0 (f48 h) a1

theorem c613 : E m 3 5 6 → ¬ W m 330 3 6 → False :=
  fun a0 a1 => G1 330 3 5 6 lt56 lt69 a0 (f48 h) a1

theorem c614 : ¬ W m 320 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b2 (t := 0) (drops (r := 320) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c615 : W m 320 1 6 → ¬ W m 320 2 6 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 => b2 (t := 1) (drops (r := 320) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c616 : W m 320 2 6 → ¬ W m 320 3 6 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 => b2 (t := 2) (drops (r := 320) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c617 : W m 320 3 6 → ¬ E m 3 6 7 → False :=
  fun a0 a1 => b2 (t := 3) (drops (r := 320) (i := 6) (b := 7) (by decide) (by decide) a0 (f49 h)) a1

theorem c618 : W m 495 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b40 (t := 0) (rises (r := 495) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c619 : ¬ W m 495 1 4 → W m 495 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b40 (t := 1) (rises (r := 495) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c620 : E m 2 2 4 → W m 495 3 2 → ¬ W m 495 2 4 → False :=
  fun a0 a1 a2 => G1 495 2 2 4 lt24 lt49 a0 a1 a2

theorem c621 : E m 3 1 2 → ¬ W m 495 3 2 → False :=
  fun a0 a1 => G1 495 3 1 2 lt12 lt29 a0 (f50 h) a1

theorem c622 : E m 0 1 2 → ¬ W m 450 1 2 → False :=
  fun a0 a1 => G3 450 0 1 2 lt12 lt29 a0 a1 rfl

theorem c623 : E m 0 3 5 → W m 450 1 5 → False :=
  fun a0 a1 => G5 450 0 3 5 lt35 lt59 a0 a1 bitZero bitZero

theorem c624 : W m 450 1 2 → ¬ W m 450 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b41 (t := 1) (drops (r := 450) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c625 : ¬ W m 450 1 5 → W m 450 2 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b5 (t := 1) (rises (r := 450) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c626 : E m 2 2 3 → ¬ W m 450 3 3 → W m 450 2 2 → False :=
  fun a0 a1 a2 => G3 450 2 2 3 lt23 lt39 a0 a1 a2

theorem c627 : E m 2 2 4 → ¬ W m 450 3 4 → W m 450 2 2 → False :=
  fun a0 a1 a2 => G3 450 2 2 4 lt24 lt49 a0 a1 a2

theorem c628 : ¬ W m 450 2 5 → W m 450 3 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b5 (t := 2) (rises (r := 450) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c629 : E m 3 3 4 → W m 450 3 3 → False :=
  fun a0 a1 => G3 450 3 3 4 lt34 lt49 a0 (f51 h) a1

theorem c630 : W m 450 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b27 (t := 3) (drops (r := 450) (i := 4) (b := 5) (by decide) (by decide) a0 (f51 h)) a1

theorem c631 : ¬ W m 450 3 5 → ¬ E m 3 1 5 → ¬ E m 3 2 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b5 (t := 3) (rises (r := 450) (i := 5) (b := 1) (by decide) (by decide) a0 (f52 h)) a1 a2 a3 a4

theorem c632 : ¬ W m 488 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b33 (t := 0) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c633 : W m 488 1 3 → ¬ W m 488 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b33 (t := 1) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c634 : W m 488 2 3 → ¬ W m 488 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b33 (t := 2) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c635 : W m 488 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b33 (t := 3) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 (f53 h)) a1

theorem c636 : ¬ W m 416 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b21 (t := 0) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c637 : W m 416 1 5 → ¬ W m 416 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b21 (t := 1) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c638 : W m 416 2 5 → ¬ W m 416 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b21 (t := 2) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c639 : W m 416 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b21 (t := 3) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 (f54 h)) a1

theorem c640 : E m 0 4 6 → W m 360 1 4 → False :=
  fun a0 a1 => G0 360 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c641 : E m 0 4 7 → W m 360 1 7 → False :=
  fun a0 a1 => G5 360 0 4 7 lt47 lt79 a0 a1 bitZero bitZero

theorem c642 : E m 0 5 7 → W m 360 1 5 → False :=
  fun a0 a1 => G1 360 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c643 : E m 0 6 7 → W m 360 1 6 → False :=
  fun a0 a1 => G1 360 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c644 : W m 360 1 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b25 (t := 0) (rises (r := 360) (i := 4) (b := 3) (by decide) (by decide) bitZero a0) a1

theorem c645 : E m 1 3 4 → W m 360 2 3 → ¬ W m 360 1 4 → False :=
  fun a0 a1 a2 => G1 360 1 3 4 lt34 lt49 a0 a1 a2

theorem c646 : E m 1 4 5 → W m 360 2 5 → ¬ W m 360 1 4 → ¬ W m 360 1 5 → False :=
  fun a0 a1 a2 a3 => G5 360 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c647 : E m 1 4 6 → W m 360 2 4 → ¬ W m 360 1 4 → False :=
  fun a0 a1 a2 => G0 360 1 4 6 lt46 lt69 a0 a1 a2

theorem c648 : E m 1 4 6 → W m 360 2 6 → ¬ W m 360 1 4 → ¬ W m 360 1 6 → False :=
  fun a0 a1 a2 a3 => G5 360 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c649 : E m 1 5 7 → W m 360 2 5 → ¬ W m 360 1 7 → False :=
  fun a0 a1 a2 => G1 360 1 5 7 lt57 lt79 a0 a1 a2

theorem c650 : E m 1 6 7 → W m 360 2 6 → ¬ W m 360 1 7 → False :=
  fun a0 a1 a2 => G1 360 1 6 7 lt67 lt79 a0 a1 a2

theorem c651 : ¬ W m 360 1 4 → W m 360 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b25 (t := 1) (rises (r := 360) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c652 : E m 2 3 5 → W m 360 3 5 → ¬ W m 360 2 3 → ¬ W m 360 2 5 → False :=
  fun a0 a1 a2 a3 => G5 360 2 3 5 lt35 lt59 a0 a1 a2 a3

theorem c653 : E m 2 4 5 → W m 360 3 5 → ¬ W m 360 2 4 → ¬ W m 360 2 5 → False :=
  fun a0 a1 a2 a3 => G5 360 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c654 : E m 2 4 6 → W m 360 3 6 → ¬ W m 360 2 4 → ¬ W m 360 2 6 → False :=
  fun a0 a1 a2 a3 => G5 360 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c655 : E m 2 5 6 → W m 360 3 5 → ¬ W m 360 2 6 → False :=
  fun a0 a1 a2 => G1 360 2 5 6 lt56 lt69 a0 a1 a2

theorem c656 : ¬ W m 360 2 5 → W m 360 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b26 (t := 2) (rises (r := 360) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c657 : ¬ W m 360 2 6 → W m 360 3 6 → ¬ E m 2 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b29 (t := 2) (rises (r := 360) (i := 6) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c658 : E m 3 5 6 → ¬ W m 360 3 5 → False :=
  fun a0 a1 => G0 360 3 5 6 lt56 lt69 a0 (f55 h) a1

theorem c659 : E m 3 5 6 → ¬ W m 360 3 6 → False :=
  fun a0 a1 => G1 360 3 5 6 lt56 lt69 a0 (f55 h) a1

theorem c660 : ¬ W m 360 3 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 => b26 (t := 3) (rises (r := 360) (i := 5) (b := 3) (by decide) (by decide) a0 (f55 h)) a1 a2

theorem c661 : E m 0 4 5 → ¬ W m 432 1 4 → False :=
  fun a0 a1 => G2 432 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c662 : E m 0 5 6 → W m 432 1 5 → False :=
  fun a0 a1 => G1 432 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c663 : ¬ W m 432 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b30 (t := 0) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c664 : ¬ W m 432 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b21 (t := 0) (drops (r := 432) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c665 : W m 432 1 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 => b8 (t := 0) (rises (r := 432) (i := 6) (b := 4) (by decide) (by decide) bitZero a0) a1 a2

theorem c666 : E m 1 4 5 → ¬ W m 432 2 4 → W m 432 1 4 → W m 432 1 5 → False :=
  fun a0 a1 a2 a3 => G2 432 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c667 : E m 1 5 6 → W m 432 2 5 → ¬ W m 432 1 5 → False :=
  fun a0 a1 a2 => G0 432 1 5 6 lt56 lt69 a0 a1 a2

theorem c668 : E m 1 5 6 → W m 432 2 5 → ¬ W m 432 1 6 → False :=
  fun a0 a1 a2 => G1 432 1 5 6 lt56 lt69 a0 a1 a2

theorem c669 : W m 432 1 4 → ¬ W m 432 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b30 (t := 1) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c670 : ¬ W m 432 1 5 → W m 432 2 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b9 (t := 1) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c671 : ¬ W m 432 1 6 → W m 432 2 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 => b8 (t := 1) (rises (r := 432) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c672 : E m 2 5 6 → W m 432 3 5 → ¬ W m 432 2 6 → False :=
  fun a0 a1 a2 => G1 432 2 5 6 lt56 lt69 a0 a1 a2

theorem c673 : W m 432 2 4 → ¬ W m 432 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b30 (t := 2) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c674 : ¬ W m 432 2 5 → W m 432 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b9 (t := 2) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c675 : ¬ W m 432 2 6 → W m 432 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 => b8 (t := 2) (rises (r := 432) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c676 : E m 3 5 6 → ¬ W m 432 3 6 → False :=
  fun a0 a1 => G1 432 3 5 6 lt56 lt69 a0 (f56 h) a1

theorem c677 : W m 432 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b30 (t := 3) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 (f57 h)) a1 a2

theorem c678 : ¬ W m 432 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b9 (t := 3) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 (f56 h)) a1

theorem c679 : E m 0 3 7 → ¬ W m 104 1 7 → False :=
  fun a0 a1 => G3 104 0 3 7 lt37 lt79 a0 a1 rfl

theorem c680 : E m 0 5 6 → ¬ W m 104 1 5 → False :=
  fun a0 a1 => G2 104 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c681 : E m 0 5 6 → ¬ W m 104 1 6 → False :=
  fun a0 a1 => G3 104 0 5 6 lt56 lt69 a0 a1 rfl

theorem c682 : E m 1 3 5 → ¬ W m 104 2 5 → W m 104 1 5 → False :=
  fun a0 a1 a2 => G4 104 1 3 5 lt35 lt59 a0 a1 a2

theorem c683 : E m 1 4 5 → ¬ W m 104 2 5 → W m 104 1 5 → False :=
  fun a0 a1 a2 => G4 104 1 4 5 lt45 lt59 a0 a1 a2

theorem c684 : E m 1 5 6 → ¬ W m 104 2 5 → W m 104 1 5 → W m 104 1 6 → False :=
  fun a0 a1 a2 a3 => G2 104 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c685 : E m 1 5 7 → ¬ W m 104 2 5 → W m 104 1 5 → W m 104 1 7 → False :=
  fun a0 a1 a2 a3 => G2 104 1 5 7 lt57 lt79 a0 a1 a2 a3

theorem c686 : E m 2 3 5 → ¬ W m 104 3 5 → W m 104 2 5 → False :=
  fun a0 a1 a2 => G4 104 2 3 5 lt35 lt59 a0 a1 a2

theorem c687 : E m 3 4 5 → W m 104 3 5 → False :=
  fun a0 a1 => G4 104 3 4 5 lt45 lt59 a0 (f58 h) a1

theorem c688 : E m 0 2 5 → W m 459 1 5 → False :=
  fun a0 a1 => G5 459 0 2 5 lt25 lt59 a0 a1 bitZero bitZero

theorem c689 : E m 0 4 5 → W m 459 1 5 → False :=
  fun a0 a1 => G5 459 0 4 5 lt45 lt59 a0 a1 bitZero bitZero

theorem c690 : W m 459 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b40 (t := 0) (rises (r := 459) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c691 : W m 459 1 5 → ¬ E m 0 0 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b6 (t := 0) (rises (r := 459) (i := 5) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c692 : E m 1 4 5 → W m 459 2 5 → ¬ W m 459 1 4 → ¬ W m 459 1 5 → False :=
  fun a0 a1 a2 a3 => G5 459 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c693 : ¬ W m 459 1 5 → W m 459 2 5 → ¬ E m 1 0 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b6 (t := 1) (rises (r := 459) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c694 : E m 2 4 5 → W m 459 3 4 → ¬ W m 459 2 5 → False :=
  fun a0 a1 a2 => G1 459 2 4 5 lt45 lt59 a0 a1 a2

theorem c695 : ¬ W m 459 2 5 → W m 459 3 5 → ¬ E m 2 0 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b6 (t := 2) (rises (r := 459) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c696 : E m 3 3 4 → ¬ W m 459 3 4 → False :=
  fun a0 a1 => G1 459 3 3 4 lt34 lt49 a0 (f59 h) a1

theorem c697 : E m 3 3 5 → ¬ W m 459 3 5 → False :=
  fun a0 a1 => G1 459 3 3 5 lt35 lt59 a0 (f59 h) a1

theorem c698 : E m 0 3 4 → W m 387 1 4 → False :=
  fun a0 a1 => G5 387 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c699 : W m 387 1 5 → ¬ E m 0 0 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b6 (t := 0) (rises (r := 387) (i := 5) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c700 : E m 1 4 5 → W m 387 2 5 → ¬ W m 387 1 4 → ¬ W m 387 1 5 → False :=
  fun a0 a1 a2 a3 => G5 387 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c701 : ¬ W m 387 2 5 → W m 387 3 5 → ¬ E m 2 0 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b6 (t := 2) (rises (r := 387) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c702 : E m 3 5 6 → ¬ W m 387 3 5 → False :=
  fun a0 a1 => G0 387 3 5 6 lt56 lt69 a0 (f60 h) a1

theorem c703 : E m 0 3 4 → W m 298 1 3 → False :=
  fun a0 a1 => G1 298 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c704 : E m 0 3 7 → W m 298 1 3 → False :=
  fun a0 a1 => G1 298 0 3 7 lt37 lt79 a0 a1 bitZero

theorem c705 : E m 0 4 5 → W m 298 1 4 → False :=
  fun a0 a1 => G0 298 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c706 : E m 0 4 6 → W m 298 1 6 → False :=
  fun a0 a1 => G5 298 0 4 6 lt46 lt69 a0 a1 bitZero bitZero

theorem c707 : E m 0 6 7 → W m 298 1 6 → False :=
  fun a0 a1 => G0 298 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c708 : E m 0 6 7 → W m 298 1 7 → False :=
  fun a0 a1 => G5 298 0 6 7 lt67 lt79 a0 a1 bitZero bitZero

theorem c709 : E m 1 3 6 → W m 298 2 3 → ¬ W m 298 1 6 → False :=
  fun a0 a1 a2 => G1 298 1 3 6 lt36 lt69 a0 a1 a2

theorem c710 : E m 1 3 6 → W m 298 2 6 → ¬ W m 298 1 3 → ¬ W m 298 1 6 → False :=
  fun a0 a1 a2 a3 => G5 298 1 3 6 lt36 lt69 a0 a1 a2 a3

theorem c711 : E m 1 3 7 → W m 298 2 7 → ¬ W m 298 1 3 → ¬ W m 298 1 7 → False :=
  fun a0 a1 a2 a3 => G5 298 1 3 7 lt37 lt79 a0 a1 a2 a3

theorem c712 : E m 1 4 6 → W m 298 2 4 → ¬ W m 298 1 6 → False :=
  fun a0 a1 a2 => G1 298 1 4 6 lt46 lt69 a0 a1 a2

theorem c713 : E m 1 4 7 → W m 298 2 7 → ¬ W m 298 1 4 → ¬ W m 298 1 7 → False :=
  fun a0 a1 a2 a3 => G5 298 1 4 7 lt47 lt79 a0 a1 a2 a3

theorem c714 : E m 1 5 7 → W m 298 2 5 → ¬ W m 298 1 7 → False :=
  fun a0 a1 a2 => G1 298 1 5 7 lt57 lt79 a0 a1 a2

theorem c715 : E m 1 6 7 → W m 298 2 7 → ¬ W m 298 1 6 → ¬ W m 298 1 7 → False :=
  fun a0 a1 a2 a3 => G5 298 1 6 7 lt67 lt79 a0 a1 a2 a3

theorem c716 : E m 2 3 5 → W m 298 3 5 → ¬ W m 298 2 3 → ¬ W m 298 2 5 → False :=
  fun a0 a1 a2 a3 => G5 298 2 3 5 lt35 lt59 a0 a1 a2 a3

theorem c717 : E m 2 4 5 → W m 298 3 5 → ¬ W m 298 2 4 → ¬ W m 298 2 5 → False :=
  fun a0 a1 a2 a3 => G5 298 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c718 : E m 2 5 7 → W m 298 3 5 → ¬ W m 298 2 5 → False :=
  fun a0 a1 a2 => G0 298 2 5 7 lt57 lt79 a0 a1 a2

theorem c719 : E m 2 5 7 → W m 298 3 5 → ¬ W m 298 2 7 → False :=
  fun a0 a1 a2 => G1 298 2 5 7 lt57 lt79 a0 a1 a2

theorem c720 : E m 2 6 7 → W m 298 3 6 → ¬ W m 298 2 6 → False :=
  fun a0 a1 a2 => G0 298 2 6 7 lt67 lt79 a0 a1 a2

theorem c721 : E m 3 5 6 → ¬ W m 298 3 5 → False :=
  fun a0 a1 => G0 298 3 5 6 lt56 lt69 a0 (f61 h) a1

theorem c722 : E m 3 5 6 → ¬ W m 298 3 6 → False :=
  fun a0 a1 => G1 298 3 5 6 lt56 lt69 a0 (f61 h) a1

theorem c723 : E m 0 4 6 → W m 312 1 4 → False :=
  fun a0 a1 => G1 312 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c724 : E m 0 4 7 → W m 312 1 4 → False :=
  fun a0 a1 => G1 312 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c725 : E m 0 5 6 → W m 312 1 5 → False :=
  fun a0 a1 => G1 312 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c726 : E m 0 5 7 → W m 312 1 5 → False :=
  fun a0 a1 => G1 312 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c727 : E m 0 6 7 → W m 312 1 6 → False :=
  fun a0 a1 => G0 312 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c728 : E m 0 6 7 → W m 312 1 7 → False :=
  fun a0 a1 => G5 312 0 6 7 lt67 lt79 a0 a1 bitZero bitZero

theorem c729 : W m 312 1 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 => b29 (t := 0) (rises (r := 312) (i := 6) (b := 3) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c730 : W m 312 1 7 → ¬ E m 0 3 7 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 a3 a4 => b31 (t := 0) (rises (r := 312) (i := 7) (b := 3) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c731 : E m 1 4 5 → W m 312 2 5 → ¬ W m 312 1 4 → ¬ W m 312 1 5 → False :=
  fun a0 a1 a2 a3 => G5 312 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c732 : E m 1 4 7 → W m 312 2 4 → ¬ W m 312 1 7 → False :=
  fun a0 a1 a2 => G1 312 1 4 7 lt47 lt79 a0 a1 a2

theorem c733 : E m 1 5 7 → W m 312 2 5 → ¬ W m 312 1 7 → False :=
  fun a0 a1 a2 => G1 312 1 5 7 lt57 lt79 a0 a1 a2

theorem c734 : E m 1 6 7 → W m 312 2 7 → ¬ W m 312 1 6 → ¬ W m 312 1 7 → False :=
  fun a0 a1 a2 a3 => G5 312 1 6 7 lt67 lt79 a0 a1 a2 a3

theorem c735 : ¬ W m 312 1 4 → W m 312 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b25 (t := 1) (rises (r := 312) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c736 : ¬ W m 312 1 5 → W m 312 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 => b26 (t := 1) (rises (r := 312) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c737 : ¬ W m 312 1 6 → W m 312 2 6 → ¬ E m 1 3 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b29 (t := 1) (rises (r := 312) (i := 6) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c738 : ¬ W m 312 1 7 → W m 312 2 7 → ¬ E m 1 3 7 → ¬ E m 1 4 7 → ¬ E m 1 5 7 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b31 (t := 1) (rises (r := 312) (i := 7) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c739 : E m 2 4 5 → W m 312 3 5 → ¬ W m 312 2 4 → ¬ W m 312 2 5 → False :=
  fun a0 a1 a2 a3 => G5 312 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c740 : E m 2 4 6 → W m 312 3 6 → ¬ W m 312 2 4 → ¬ W m 312 2 6 → False :=
  fun a0 a1 a2 a3 => G5 312 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c741 : E m 2 5 7 → W m 312 3 5 → ¬ W m 312 2 7 → False :=
  fun a0 a1 a2 => G1 312 2 5 7 lt57 lt79 a0 a1 a2

theorem c742 : ¬ W m 312 2 5 → W m 312 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b26 (t := 2) (rises (r := 312) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c743 : E m 3 5 6 → ¬ W m 312 3 5 → False :=
  fun a0 a1 => G0 312 3 5 6 lt56 lt69 a0 (f62 h) a1

theorem c744 : E m 3 5 6 → ¬ W m 312 3 6 → False :=
  fun a0 a1 => G1 312 3 5 6 lt56 lt69 a0 (f62 h) a1

theorem c745 : ¬ W m 312 3 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 => b26 (t := 3) (rises (r := 312) (i := 5) (b := 3) (by decide) (by decide) a0 (f62 h)) a1 a2

theorem c746 : E m 0 3 5 → ¬ W m 40 1 3 → False :=
  fun a0 a1 => G2 40 0 3 5 lt35 lt59 a0 a1 rfl rfl

theorem c747 : E m 0 3 7 → ¬ W m 40 1 7 → False :=
  fun a0 a1 => G3 40 0 3 7 lt37 lt79 a0 a1 rfl

theorem c748 : ¬ W m 40 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → ¬ E m 0 5 8 → False :=
  fun a0 a1 a2 a3 => b19 (t := 0) (drops (r := 40) (i := 5) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c749 : E m 1 3 6 → ¬ W m 40 2 6 → W m 40 1 3 → False :=
  fun a0 a1 a2 => G3 40 1 3 6 lt36 lt69 a0 a1 a2

theorem c750 : E m 1 5 7 → ¬ W m 40 2 5 → W m 40 1 5 → W m 40 1 7 → False :=
  fun a0 a1 a2 a3 => G2 40 1 5 7 lt57 lt79 a0 a1 a2 a3

theorem c751 : E m 1 6 7 → ¬ W m 40 2 7 → W m 40 1 7 → False :=
  fun a0 a1 a2 => G4 40 1 6 7 lt67 lt79 a0 a1 a2

theorem c752 : W m 40 1 5 → ¬ W m 40 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → ¬ E m 1 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b19 (t := 1) (drops (r := 40) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c753 : E m 2 4 5 → ¬ W m 40 3 5 → W m 40 2 5 → False :=
  fun a0 a1 a2 => G4 40 2 4 5 lt45 lt59 a0 a1 a2

theorem c754 : E m 2 4 6 → ¬ W m 40 3 6 → W m 40 2 6 → False :=
  fun a0 a1 a2 => G4 40 2 4 6 lt46 lt69 a0 a1 a2

theorem c755 : E m 2 5 7 → ¬ W m 40 3 5 → W m 40 2 5 → W m 40 2 7 → False :=
  fun a0 a1 a2 a3 => G2 40 2 5 7 lt57 lt79 a0 a1 a2 a3

theorem c756 : E m 3 5 6 → W m 40 3 5 → False :=
  fun a0 a1 => G3 40 3 5 6 lt56 lt69 a0 (f63 h) a1

theorem c757 : E m 3 5 6 → W m 40 3 6 → False :=
  fun a0 a1 => G4 40 3 5 6 lt56 lt69 a0 (f63 h) a1

theorem c758 : E m 0 3 6 → ¬ W m 296 1 6 → False :=
  fun a0 a1 => G3 296 0 3 6 lt36 lt69 a0 a1 rfl

theorem c759 : ¬ W m 296 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → ¬ E m 0 3 7 → False :=
  fun a0 a1 a2 a3 a4 => b15 (t := 0) (drops (r := 296) (i := 3) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c760 : ¬ W m 296 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b1 (t := 0) (drops (r := 296) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c761 : E m 1 3 6 → ¬ W m 296 2 6 → W m 296 1 3 → False :=
  fun a0 a1 a2 => G3 296 1 3 6 lt36 lt69 a0 a1 a2

theorem c762 : E m 1 5 6 → ¬ W m 296 2 5 → W m 296 1 5 → W m 296 1 6 → False :=
  fun a0 a1 a2 a3 => G2 296 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c763 : W m 296 1 5 → ¬ W m 296 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → False :=
  fun a0 a1 a2 a3 => b1 (t := 1) (drops (r := 296) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c764 : E m 2 3 5 → ¬ W m 296 3 5 → W m 296 2 5 → False :=
  fun a0 a1 a2 => G4 296 2 3 5 lt35 lt59 a0 a1 a2

theorem c765 : E m 2 5 6 → ¬ W m 296 3 5 → W m 296 2 5 → W m 296 2 6 → False :=
  fun a0 a1 a2 a3 => G2 296 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c766 : W m 296 2 5 → ¬ W m 296 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → False :=
  fun a0 a1 a2 a3 => b1 (t := 2) (drops (r := 296) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c767 : E m 3 4 5 → W m 296 3 5 → False :=
  fun a0 a1 => G4 296 3 4 5 lt45 lt59 a0 (f64 h) a1

theorem c768 : E m 0 1 2 → W m 442 1 1 → False :=
  fun a0 a1 => G1 442 0 1 2 lt12 lt29 a0 a1 bitZero

theorem c769 : E m 0 5 6 → W m 442 1 5 → False :=
  fun a0 a1 => G1 442 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c770 : W m 442 1 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b23 (t := 0) (rises (r := 442) (i := 2) (b := 1) (by decide) (by decide) bitZero a0) a1

theorem c771 : W m 442 1 6 → ¬ E m 0 1 6 → ¬ E m 0 2 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b17 (t := 0) (rises (r := 442) (i := 6) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c772 : E m 1 4 6 → W m 442 2 4 → ¬ W m 442 1 6 → False :=
  fun a0 a1 a2 => G1 442 1 4 6 lt46 lt69 a0 a1 a2

theorem c773 : E m 1 5 6 → W m 442 2 5 → ¬ W m 442 1 6 → False :=
  fun a0 a1 a2 => G1 442 1 5 6 lt56 lt69 a0 a1 a2

theorem c774 : ¬ W m 442 1 1 → W m 442 2 1 → False :=
  fun a0 a1 => b42 (t := 1) (rises (r := 442) (i := 1) (b := 1) (by decide) (by decide) a0 a1)

theorem c775 : ¬ W m 442 1 2 → W m 442 2 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b23 (t := 1) (rises (r := 442) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c776 : ¬ W m 442 1 5 → W m 442 2 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b5 (t := 1) (rises (r := 442) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c777 : E m 2 2 4 → W m 442 3 4 → ¬ W m 442 2 2 → ¬ W m 442 2 4 → False :=
  fun a0 a1 a2 a3 => G5 442 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c778 : E m 2 3 5 → W m 442 3 3 → ¬ W m 442 2 5 → False :=
  fun a0 a1 a2 => G1 442 2 3 5 lt35 lt59 a0 a1 a2

theorem c779 : E m 2 4 5 → W m 442 3 4 → ¬ W m 442 2 5 → False :=
  fun a0 a1 a2 => G1 442 2 4 5 lt45 lt59 a0 a1 a2

theorem c780 : ¬ W m 442 2 1 → W m 442 3 1 → False :=
  fun a0 a1 => b42 (t := 2) (rises (r := 442) (i := 1) (b := 1) (by decide) (by decide) a0 a1)

theorem c781 : E m 3 1 3 → ¬ W m 442 3 1 → ¬ W m 442 3 3 → False :=
  fun a0 a1 a2 => G5 442 3 1 3 lt13 lt39 a0 (f65 h) a1 a2

theorem c782 : E m 3 3 4 → ¬ W m 442 3 4 → False :=
  fun a0 a1 => G1 442 3 3 4 lt34 lt49 a0 (f65 h) a1

theorem c783 : ¬ W m 442 3 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 => b16 (t := 3) (rises (r := 442) (i := 3) (b := 1) (by decide) (by decide) a0 (f65 h)) a1 a2

theorem c784 : E m 0 3 5 → W m 306 1 3 → False :=
  fun a0 a1 => G0 306 0 3 5 lt35 lt59 a0 a1 bitZero

theorem c785 : E m 0 3 7 → W m 306 1 7 → False :=
  fun a0 a1 => G5 306 0 3 7 lt37 lt79 a0 a1 bitZero bitZero

theorem c786 : E m 0 6 7 → W m 306 1 7 → False :=
  fun a0 a1 => G5 306 0 6 7 lt67 lt79 a0 a1 bitZero bitZero

theorem c787 : W m 306 1 6 → ¬ E m 0 1 6 → ¬ E m 0 2 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b17 (t := 0) (rises (r := 306) (i := 6) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c788 : E m 1 3 7 → W m 306 2 7 → ¬ W m 306 1 3 → ¬ W m 306 1 7 → False :=
  fun a0 a1 a2 a3 => G5 306 1 3 7 lt37 lt79 a0 a1 a2 a3

theorem c789 : E m 1 6 7 → W m 306 2 7 → ¬ W m 306 1 6 → ¬ W m 306 1 7 → False :=
  fun a0 a1 a2 a3 => G5 306 1 6 7 lt67 lt79 a0 a1 a2 a3

theorem c790 : E m 2 5 7 → W m 306 3 5 → ¬ W m 306 2 7 → False :=
  fun a0 a1 a2 => G1 306 2 5 7 lt57 lt79 a0 a1 a2

theorem c791 : E m 3 5 6 → ¬ W m 306 3 5 → False :=
  fun a0 a1 => G0 306 3 5 6 lt56 lt69 a0 (f66 h) a1

theorem c792 : E m 0 2 7 → W m 314 1 7 → False :=
  fun a0 a1 => G5 314 0 2 7 lt27 lt79 a0 a1 bitZero bitZero

theorem c793 : E m 0 5 6 → W m 314 1 5 → False :=
  fun a0 a1 => G1 314 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c794 : E m 0 6 7 → W m 314 1 7 → False :=
  fun a0 a1 => G5 314 0 6 7 lt67 lt79 a0 a1 bitZero bitZero

theorem c795 : E m 1 5 7 → W m 314 2 5 → ¬ W m 314 1 5 → False :=
  fun a0 a1 a2 => G0 314 1 5 7 lt57 lt79 a0 a1 a2

theorem c796 : E m 1 5 7 → W m 314 2 5 → ¬ W m 314 1 7 → False :=
  fun a0 a1 a2 => G1 314 1 5 7 lt57 lt79 a0 a1 a2

theorem c797 : E m 1 5 7 → W m 314 2 7 → ¬ W m 314 1 5 → ¬ W m 314 1 7 → False :=
  fun a0 a1 a2 a3 => G5 314 1 5 7 lt57 lt79 a0 a1 a2 a3

theorem c798 : E m 2 4 5 → W m 314 3 4 → ¬ W m 314 2 5 → False :=
  fun a0 a1 a2 => G1 314 2 4 5 lt45 lt59 a0 a1 a2

theorem c799 : E m 2 4 7 → W m 314 3 4 → ¬ W m 314 2 7 → False :=
  fun a0 a1 a2 => G1 314 2 4 7 lt47 lt79 a0 a1 a2

theorem c800 : E m 2 5 6 → W m 314 3 5 → ¬ W m 314 2 5 → False :=
  fun a0 a1 a2 => G0 314 2 5 6 lt56 lt69 a0 a1 a2

theorem c801 : E m 3 4 5 → ¬ W m 314 3 4 → False :=
  fun a0 a1 => G0 314 3 4 5 lt45 lt59 a0 (f67 h) a1

theorem c802 : E m 3 4 5 → ¬ W m 314 3 5 → False :=
  fun a0 a1 => G1 314 3 4 5 lt45 lt59 a0 (f67 h) a1

theorem c803 : E m 0 1 6 → ¬ W m 290 1 6 → False :=
  fun a0 a1 => G3 290 0 1 6 lt16 lt69 a0 a1 rfl

theorem c804 : ¬ W m 290 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b1 (t := 0) (drops (r := 290) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c805 : E m 1 5 6 → ¬ W m 290 2 5 → W m 290 1 5 → W m 290 1 6 → False :=
  fun a0 a1 a2 a3 => G2 290 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c806 : E m 2 3 5 → ¬ W m 290 3 5 → W m 290 2 5 → False :=
  fun a0 a1 a2 => G4 290 2 3 5 lt35 lt59 a0 a1 a2

theorem c807 : E m 3 4 5 → W m 290 3 5 → False :=
  fun a0 a1 => G4 290 3 4 5 lt45 lt59 a0 (f68 h) a1

theorem c808 : ¬ E m 1 2 4 → ¬ E m 2 2 3 → ¬ W m 482 3 2 → ¬ E m 1 2 3 → ¬ W m 450 3 4 → ¬ W m 354 3 4 → E m 0 1 2 → W m 382 2 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := yes (c622 h a6 ·)
    have u1 := yes (c451 h a6 ·)
    have u2 := yes (c431 h a6 ·)
    have u3 := yes (c432 h u2 · a3 a0)
    have u4 := yes (c434 h u3 a2 a1 ·)
    have u5 := (c456 h u4 a5 ·)
    have u6 := (c627 h u4 a4 ·)
    have u7 := yes (c624 h u0 u6 a3 a0 ·)
    have u8 := yes (c332 h u7 a7 ·)
    have u9 := (c454 h u7 u5 u1 ·)
    have u10 := (c330 h · u8)
    have u11 := (c452 h · u9)
    exact c453 h u9 u11 u10

theorem c809 : ¬ E m 2 2 3 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ W m 450 3 4 → ¬ W m 354 3 4 → E m 0 1 2 → W m 382 2 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c502 h a5 ·)
    have u1 := yes (c505 h u0 · a1)
    have u2 := yes (c506 h u1 · a0)
    have u3 := yes (c808 h a2 a0 · a1 a3 a4 a5 a6)
    have u4 := yes (c507 h u2 ·)
    exact c435 h u4 u3

theorem c810 : ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ W m 450 3 4 → ¬ W m 354 3 4 → E m 0 1 2 → W m 382 2 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c622 h a4 ·)
    have u1 := yes (c451 h a4 ·)
    have u2 := yes (c431 h a4 ·)
    have u3 := yes (c432 h u2 · a0 a1)
    have u4 := yes (c809 h · a0 a1 a2 a3 a4 a5)
    have u5 := yes (c433 h u4 · u3)
    have u6 := yes (c436 h u5 ·)
    have u7 := (c457 h u6 ·)
    have u8 := (c629 h u6 ·)
    have u9 := (c455 h u4 u7 ·)
    have u10 := (c626 h u4 u8 ·)
    have u11 := yes (c624 h u0 u10 a0 a1 ·)
    have u12 := yes (c332 h u11 a5 ·)
    have u13 := (c454 h u11 u9 u1 ·)
    have u14 := (c330 h · u12)
    have u15 := (c452 h · u13)
    exact c453 h u13 u15 u14

theorem c811 : E m 1 4 6 → ¬ W m 440 1 6 → ¬ W m 382 1 6 → ¬ W m 380 1 6 → W m 440 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c215 h a0 · a3)
    have u1 := (c334 h a0 · a2)
    have u2 := (c466 h a0 · a1)
    have u3 := yes (c476 h u2 a4 ·)
    have u4 := (c220 h u3 · u0)
    have u5 := (c340 h u3 · u1)
    have u6 := yes (c231 h u4 ·)
    exact c343 h u6 u5

theorem c812 : ¬ E m 2 4 6 → ¬ E m 2 5 6 → ¬ W m 432 2 6 → ¬ W m 112 2 6 → ¬ E m 3 4 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c520 h a3 · a0 a1)
    have u1 := (c675 h a2 · a0 a1)
    have u2 := yes (c523 h u0 a4 ·)
    exact c676 h u2 u1

theorem c813 : E m 0 6 7 → E m 1 5 7 → ¬ E m 0 5 6 → ¬ E m 1 5 6 → ¬ E m 3 4 6 → W m 440 3 4 → W m 368 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c636 h · a2)
    have u1 := yes (c637 h u0 · a3)
    have u2 := (c31 h · a0)
    have u3 := (c34 h · a0)
    have u4 := (c211 h a0 ·)
    have u5 := (c331 h a0 ·)
    have u6 := (c482 h a0 ·)
    have u7 := (c511 h a0 ·)
    have u8 := (c707 h a0 ·)
    have u9 := (c708 h a0 ·)
    have u10 := (c728 h a0 ·)
    have u11 := (c465 h · u2 u3 a2)
    have u12 := (c665 h · u3 a2)
    have u13 := (c714 h a1 · u9)
    have u14 := (c733 h a1 · u10)
    have u15 := (c811 h · u11 u5 u4 a5)
    have u16 := (c490 h u6 · u15 a3)
    have u17 := (c517 h u7 · u15 a3)
    have u18 := (c671 h u12 · u15 a3)
    have u19 := (c493 h · a6 u16)
    have u20 := yes (c638 h u1 · u19)
    have u21 := yes (c812 h · u19 u18 u17 a4)
    have u22 := yes (c639 h u20 ·)
    have u23 := (c97 h · u21)
    have u24 := yes (c474 h u21 a5 ·)
    have u25 := yes (c721 h u22 ·)
    have u26 := yes (c743 h u22 ·)
    have u27 := yes (c471 h u11 u24 · u15 a3)
    have u28 := yes (c742 h u14 u26 · u23)
    have u29 := (c709 h u27 · u8)
    exact c716 h u28 u25 u29 u13

theorem c814 : ¬ E m 1 4 6 → W m 432 2 6 → W m 424 2 6 → ¬ E m 0 6 7 → E m 1 5 7 → ¬ E m 0 5 7 → ¬ E m 0 5 6 → ¬ E m 1 5 6 → W m 440 3 4 → W m 368 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := yes (c671 h · a1 a0 a7)
    have u1 := yes (c665 h u0 · a6)
    have u2 := (c10 h u1 ·)
    have u3 := (c364 h u1 ·)
    have u4 := (c463 h u1 ·)
    have u5 := (c483 h · u2 a5 a3)
    have u6 := yes (c377 h u3 a2 · a0 a7)
    have u7 := (c487 h a4 · u5)
    have u8 := (c46 h · u6)
    have u9 := yes (c497 h u7 a9 ·)
    have u10 := (c469 h u4 · u8)
    exact c472 h u9 a8 u10

theorem c815 : E m 0 4 6 → E m 1 4 6 → W m 427 2 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c236 h a0 ·)
    have u1 := (c237 h a0 ·)
    exact c242 h a1 a2 u0 u1

theorem c816 : E m 2 3 4 → ¬ W m 382 2 4 → ¬ W m 380 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c220 h a0 · a2)
    have u1 := (c340 h a0 · a1)
    have u2 := yes (c231 h u0 ·)
    exact c343 h u2 u1

theorem c817 : E m 1 4 5 → ¬ W m 328 2 5 → E m 0 5 7 → ¬ E m 2 3 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c530 h a2 ·)
    have u1 := (c330 h a2 ·)
    have u2 := (c210 h a2 ·)
    have u3 := (c18 h · a2)
    have u4 := (c54 h · a0)
    have u5 := (c69 h · a0)
    have u6 := (c214 h a0 · u2)
    have u7 := (c333 h a0 · u1)
    have u8 := (c532 h a0 · u0)
    have u9 := (c269 h a0 a1 ·)
    have u10 := (c260 h · u9)
    have u11 := yes (c349 h · u10 u3)
    have u12 := yes (c354 h u11 · u4 u5)
    have u13 := (c816 h · u7 u6)
    have u14 := (c541 h u8 · u13)
    have u15 := yes (c357 h u12 · u13 a3)
    have u16 := yes (c545 h u14 ·)
    exact c360 h u16 u15

theorem c818 : ¬ E m 1 6 7 → ¬ E m 1 5 6 → E m 0 5 7 → ¬ E m 0 6 7 → E m 2 5 6 → ¬ E m 1 4 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c510 h a2 ·)
    have u1 := (c194 h a2 ·)
    have u2 := (c41 h a2 ·)
    have u3 := (c24 h a2 ·)
    have u4 := (c23 h · a2)
    have u5 := yes (c614 h · a3)
    have u6 := yes (c265 h · a3)
    have u7 := (c122 h a4 ·)
    have u8 := (c121 h a4 ·)
    have u9 := (c108 h · a4)
    have u10 := yes (c272 h u6 · a0)
    have u11 := yes (c615 h u5 · a0)
    have u12 := yes (c616 h u11 · u8)
    have u13 := yes (c617 h u12 ·)
    have u14 := (c139 h · u13)
    have u15 := (c140 h · u13)
    have u16 := yes (c209 h u13 ·)
    have u17 := (c259 h u13 ·)
    have u18 := yes (c522 h u13 ·)
    have u19 := (c276 h · u14 u15)
    have u20 := (c258 h · u17 u8 u7)
    have u21 := (c273 h a4 u19 · u10)
    have u22 := (c817 h · u21 a2 u9)
    have u23 := (c200 h u1 · u22)
    have u24 := (c516 h u0 · u22)
    have u25 := yes (c204 h a4 u16 u23 ·)
    have u26 := yes (c518 h a4 u18 u24 ·)
    have u27 := yes (c202 h · u25 a5 a1)
    have u28 := yes (c517 h · u26 a5 a1)
    have u29 := yes (c197 h u27 · u4)
    have u30 := (c512 h · u28)
    have u31 := (c11 h u29 ·)
    have u32 := yes (c256 h · a3 u30)
    have u33 := (c513 h · u31 u3 u30 u2)
    have u34 := yes (c257 h u32 u20 a0 ·)
    exact c515 h u34 u26 u33

theorem c819 : E m 3 4 5 → ¬ E m 1 3 6 → ¬ E m 1 2 6 → ¬ E m 1 1 6 → ¬ E m 1 0 6 → ¬ E m 1 5 6 → ¬ E m 0 5 6 → E m 2 5 6 → ¬ E m 1 4 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := yes (c253 h a0 ·)
    have u1 := yes (c286 h a0 ·)
    have u2 := yes (c479 h a0 ·)
    have u3 := yes (c248 h a7 u0 ·)
    have u4 := yes (c284 h a7 u1 ·)
    have u5 := yes (c475 h a7 u2 ·)
    have u6 := yes (c245 h · u3 a4 a3 a2 a1 a8 a5)
    have u7 := yes (c283 h · u4 a3 a2 a1 a8 a5)
    have u8 := yes (c471 h · u5 a1 a8 a5)
    have u9 := (c237 h · u6)
    have u10 := (c278 h · u7)
    exact c465 h u8 u10 u9 a6

theorem c820 : ¬ E m 1 5 6 → E m 0 5 7 → ¬ E m 0 6 7 → E m 2 5 6 → ¬ E m 1 4 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c481 h a1 ·)
    have u1 := (c262 h a1 ·)
    have u2 := (c23 h · a1)
    have u3 := (c108 h · a3)
    have u4 := yes (c818 h · a0 a1 a2 a3 a4)
    have u5 := (c77 h · u4)
    have u6 := (c78 h · u4)
    have u7 := (c79 h · u4)
    have u8 := (c80 h · u4)
    have u9 := (c819 h · u8 u7 u6 u5 a0 u2 a3 a4)
    have u10 := yes (c501 h · u9)
    have u11 := yes (c678 h · u9)
    have u12 := yes (c492 h a3 u10 ·)
    have u13 := yes (c672 h a3 u11 ·)
    have u14 := yes (c489 h u0 u12 ·)
    have u15 := yes (c671 h · u13 a4 a0)
    have u16 := yes (c817 h u14 · a1 u3)
    have u17 := yes (c665 h u15 · u2)
    have u18 := yes (c270 h u14 u16 · u1)
    exact c261 h u17 u18

theorem c821 : E m 0 5 7 → ¬ E m 0 6 7 → E m 2 5 6 → ¬ E m 1 4 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c111 h · a2)
    have u1 := (c108 h · a2)
    have u2 := (c104 h · a2)
    have u3 := (c101 h · a2)
    have u4 := (c173 h a0 ·)
    have u5 := (c481 h a0 ·)
    have u6 := yes (c820 h · a0 a1 a2 a3)
    have u7 := (c484 h u6 · u5)
    have u8 := (c177 h u6 · u4)
    have u9 := (c497 h u7 · u0)
    have u10 := (c184 h u8 · u3 u2 u1 u0)
    have u11 := yes (c501 h u9 ·)
    exact c186 h u11 u10

theorem c822 : ¬ E m 1 6 7 → ¬ E m 1 5 7 → ¬ W m 352 1 7 → W m 320 1 6 → E m 2 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c121 h a4 ·)
    have u1 := (c114 h a4 ·)
    have u2 := yes (c615 h a3 · a0)
    have u3 := (c156 h a2 · a1 a0)
    have u4 := yes (c616 h u2 · u0)
    have u5 := (c162 h u3 · u1 u0)
    have u6 := yes (c617 h u4 ·)
    exact c166 h u6 u5

theorem c823 : E m 3 4 5 → E m 1 6 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → E m 2 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c186 h a0 ·)
    have u1 := yes (c577 h a0 ·)
    have u2 := yes (c583 h a0 ·)
    have u3 := yes (c183 h a4 u0 ·)
    have u4 := yes (c572 h a4 u1 ·)
    have u5 := yes (c582 h a4 u2 ·)
    have u6 := yes (c180 h a1 u3 ·)
    have u7 := yes (c568 h a1 u4 ·)
    have u8 := yes (c580 h a1 u5 ·)
    have u9 := (c169 h · u6)
    have u10 := (c172 h · u6)
    have u11 := (c561 h · u7)
    exact c578 h u8 u9 u10 u11 a2 a3

theorem c824 : E m 1 6 7 → ¬ E m 0 5 7 → E m 2 5 6 → ¬ E m 0 6 7 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c823 h · a0 a1 a3 a2)
    have u1 := yes (c501 h · u0)
    have u2 := yes (c493 h a2 u1 ·)
    have u3 := yes (c488 h a0 u2 ·)
    have u4 := yes (c483 h u3 · a1 a3)
    have u5 := (c561 h u4 ·)
    have u6 := (c641 h u4 ·)
    have u7 := (c568 h a0 · u5)
    have u8 := (c650 h a0 · u6)
    have u9 := (c572 h a2 · u7)
    have u10 := (c655 h a2 · u8)
    have u11 := (c576 h · u9)
    exact c660 h u10 u11 u0

theorem c825 : ¬ E m 3 4 5 → ¬ E m 0 6 7 → E m 2 5 6 → ¬ E m 1 4 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c121 h a2 ·)
    have u1 := yes (c614 h · a1)
    have u2 := (c821 h · a1 a2 a3)
    have u3 := (c824 h · u2 a2 a1)
    have u4 := yes (c615 h u1 · u3)
    have u5 := yes (c616 h u4 · u0)
    have u6 := yes (c617 h u5 ·)
    have u7 := (c138 h · u6)
    have u8 := (c149 h · u2 a1)
    have u9 := yes (c822 h u3 · u8 u1 a2)
    have u10 := (c74 h · u9)
    have u11 := (c120 h · a2)
    have u12 := (c111 h · a2)
    have u13 := yes (c501 h · a0)
    have u14 := (c677 h · a0 u7)
    have u15 := yes (c492 h a2 u13 ·)
    have u16 := (c673 h · u14 u12 u11)
    have u17 := yes (c487 h u9 u15 ·)
    have u18 := (c669 h · u16 u10 a3)
    have u19 := yes (c483 h u17 · u2 a1)
    have u20 := (c661 h · u18)
    have u21 := yes (c663 h u18 u20 ·)
    exact c10 h u21 u19

theorem c826 : ¬ E m 0 6 7 → E m 2 5 6 → ¬ E m 1 4 6 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c614 h · a0)
    have u1 := (c821 h · a0 a1 a2)
    have u2 := (c149 h · u1 a0)
    have u3 := (c824 h · u1 a1 a0)
    have u4 := yes (c822 h u3 · u2 u0 a1)
    have u5 := yes (c825 h · a0 a1 a2)
    have u6 := yes (c186 h u5 ·)
    have u7 := yes (c577 h u5 ·)
    have u8 := yes (c583 h u5 ·)
    have u9 := yes (c182 h a1 u6 ·)
    have u10 := yes (c571 h a1 u7 ·)
    have u11 := yes (c581 h a1 u8 ·)
    have u12 := yes (c179 h u4 u9 ·)
    have u13 := yes (c567 h u4 u10 ·)
    have u14 := yes (c579 h u4 u11 ·)
    have u15 := (c169 h · u12)
    have u16 := (c172 h · u12)
    have u17 := (c561 h · u13)
    exact c578 h u14 u15 u16 u17 u1 a0

theorem c827 : E m 3 4 5 → E m 2 5 6 → ¬ E m 1 4 6 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c826 h · a1 a2)
    have u1 := (c40 h · u0)
    have u2 := (c36 h · u0)
    have u3 := yes (c760 h · u2 u1)
    have u4 := (c34 h · u0)
    have u5 := (c31 h · u0)
    have u6 := (c465 h · u5 u4 u2)
    have u7 := (c794 h u0 ·)
    have u8 := (c563 h u0 ·)
    have u9 := (c174 h u0 ·)
    have u10 := (c38 h · u0)
    have u11 := yes (c186 h a0 ·)
    have u12 := yes (c479 h a0 ·)
    have u13 := yes (c577 h a0 ·)
    have u14 := (c767 h a0 ·)
    have u15 := yes (c802 h a0 ·)
    have u16 := yes (c182 h a1 u11 ·)
    have u17 := yes (c183 h a1 u11 ·)
    have u18 := yes (c475 h a1 u12 ·)
    have u19 := yes (c572 h a1 u13 ·)
    have u20 := yes (c800 h a1 u15 ·)
    have u21 := (c178 h · u16 u9)
    have u22 := yes (c471 h u6 u18 · a2 u21)
    have u23 := yes (c565 h u22 u19 · u8)
    have u24 := (c796 h · u20 u7)
    have u25 := yes (c176 h u22 u17 · u9)
    have u26 := (c560 h · u23)
    have u27 := yes (c763 h u3 · u21 u24)
    have u28 := (c170 h · u25)
    have u29 := yes (c759 h · u26 u28 u5 u10)
    have u30 := (c765 h a1 u14 u27 ·)
    exact c761 h u22 u30 u29

theorem c828 : E m 2 5 6 → ¬ E m 1 4 6 → False :=
  by
    intro a0 a1
    have u0 := yes (c826 h · a0 a1)
    have u1 := (c482 h u0 ·)
    have u2 := (c827 h · a0 a1)
    have u3 := yes (c501 h · u2)
    have u4 := yes (c492 h a0 u3 ·)
    have u5 := yes (c493 h a0 u3 ·)
    have u6 := (c485 h · u4 u1)
    exact c490 h u1 u5 a1 u6

theorem c829 : ¬ E m 1 3 6 → ¬ E m 1 5 7 → E m 0 6 7 → ¬ E m 1 5 6 → ¬ E m 1 4 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c707 h a2 ·)
    have u1 := (c708 h a2 ·)
    have u2 := (c828 h · a4)
    have u3 := (c146 h a2 ·)
    have u4 := (c155 h u3 · a3)
    have u5 := (c161 h u4 · u2)
    have u6 := yes (c168 h u5 ·)
    have u7 := yes (c721 h u6 ·)
    have u8 := (c462 h u6 ·)
    have u9 := (c40 h · a2)
    have u10 := (c36 h · a2)
    have u11 := yes (c459 h · u10 u9)
    have u12 := yes (c460 h u11 · a3 a1)
    have u13 := yes (c461 h u12 u8 u2 ·)
    have u14 := yes (c719 h u13 u7 ·)
    have u15 := (c715 h · u14 u0 u1)
    have u16 := yes (c791 h u6 ·)
    have u17 := yes (c790 h u13 u16 ·)
    have u18 := yes (c743 h u6 ·)
    have u19 := yes (c741 h u13 u18 ·)
    have u20 := (c123 h · u13)
    have u21 := (c109 h · u13)
    have u22 := (c511 h a2 ·)
    have u23 := (c517 h u22 · a4 a3)
    have u24 := (c34 h · a2)
    have u25 := (c665 h · u24 u10)
    have u26 := (c671 h u25 · a4 a3)
    have u27 := (c137 h · u6)
    have u28 := yes (c812 h · u2 u26 u23 u27)
    have u29 := (c118 h · u28)
    have u30 := (c96 h · u28)
    have u31 := yes (c744 h u6 ·)
    have u32 := (c786 h a2 ·)
    have u33 := (c728 h a2 ·)
    have u34 := (c727 h a2 ·)
    have u35 := (c531 h a2 ·)
    have u36 := yes (c263 h a2 ·)
    have u37 := (c38 h · a2)
    have u38 := (c31 h · a2)
    have u39 := (c537 h u35 · a0 a4 a3)
    have u40 := (c737 h u34 · a0 a4 a3)
    have u41 := (c539 h u28 · u39)
    have u42 := yes (c740 h u28 u31 · u40)
    have u43 := yes (c545 h u41 ·)
    have u44 := (c732 h · u42 u33)
    have u45 := (c275 h u43 ·)
    have u46 := yes (c738 h u33 u19 · u44 a1 u15)
    have u47 := (c274 h · u45 u30 u21 u29 u20)
    have u48 := yes (c711 h u46 u14 · u1)
    have u49 := yes (c788 h u46 u17 · u32)
    have u50 := (c268 h u46 u47 · u36)
    have u51 := (c703 h · u48)
    have u52 := (c784 h · u49)
    exact c264 h u50 u51 u52 u38 u37

theorem c830 : ¬ E m 1 5 7 → W m 456 3 5 → E m 0 6 7 → ¬ E m 1 5 6 → ¬ E m 1 4 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c511 h a2 ·)
    have u1 := (c517 h u0 · a4 a3)
    have u2 := (c828 h · a4)
    have u3 := (c34 h · a2)
    have u4 := (c36 h · a2)
    have u5 := (c665 h · u3 u4)
    have u6 := (c671 h u5 · a4 a3)
    have u7 := (c146 h a2 ·)
    have u8 := (c155 h u7 · a3)
    have u9 := (c161 h u8 · u2)
    have u10 := yes (c168 h u9 ·)
    have u11 := (c137 h · u10)
    have u12 := yes (c812 h · u2 u6 u1 u11)
    have u13 := (c97 h · u12)
    have u14 := (c757 h u10 ·)
    have u15 := (c754 h u12 u14 ·)
    have u16 := yes (c743 h u10 ·)
    have u17 := yes (c721 h u10 ·)
    have u18 := (c462 h u10 ·)
    have u19 := (c40 h · a2)
    have u20 := yes (c459 h · u4 u19)
    have u21 := (c728 h a2 ·)
    have u22 := (c708 h a2 ·)
    have u23 := (c707 h a2 ·)
    have u24 := yes (c460 h u20 · a3 a0)
    have u25 := yes (c461 h u24 u18 u2 ·)
    have u26 := (c109 h · u25)
    have u27 := yes (c719 h u25 u17 ·)
    have u28 := yes (c741 h u25 u16 ·)
    have u29 := yes (c359 h · a1 u26 u13)
    have u30 := (c715 h · u27 u23 u22)
    have u31 := yes (c829 h · a0 a2 a3 a4)
    have u32 := (c48 h · u31)
    have u33 := (c49 h u31 ·)
    have u34 := (c749 h u31 u15 ·)
    have u35 := yes (c738 h u21 u28 u33 · a0 u30)
    have u36 := (c746 h · u34)
    have u37 := (c58 h · u35)
    have u38 := yes (c713 h u35 u27 · u22)
    have u39 := yes (c356 h · u29 u32 u37)
    have u40 := (c705 h · u38)
    exact c351 h u39 u36 u40

theorem c831 : E m 0 6 7 → ¬ E m 1 5 6 → ¬ E m 3 4 5 → ¬ E m 1 4 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c501 h · a2)
    have u1 := (c828 h · a3)
    have u2 := (c34 h · a0)
    have u3 := (c36 h · a0)
    have u4 := (c40 h · a0)
    have u5 := (c146 h a0 ·)
    have u6 := yes (c406 h a0 ·)
    have u7 := (c427 h a0 ·)
    have u8 := (c482 h a0 ·)
    have u9 := (c511 h a0 ·)
    have u10 := (c708 h a0 ·)
    have u11 := (c728 h a0 ·)
    have u12 := (c665 h · u2 u3)
    have u13 := (c155 h u5 · a1)
    have u14 := (c490 h u8 · a3 a1)
    have u15 := (c517 h u9 · a3 a1)
    have u16 := (c671 h u12 · a3 a1)
    have u17 := (c161 h u13 · u1)
    have u18 := (c165 h · u17)
    have u19 := yes (c168 h u17 ·)
    have u20 := (c133 h · u19)
    have u21 := (c136 h u19 ·)
    have u22 := (c137 h · u19)
    have u23 := (c420 h u19 ·)
    have u24 := yes (c499 h u19 ·)
    have u25 := yes (c721 h u19 ·)
    have u26 := yes (c743 h u19 ·)
    have u27 := yes (c362 h · u20 a2)
    have u28 := yes (c812 h · u1 u16 u15 u22)
    have u29 := (c495 h · u24 u14)
    have u30 := (c97 h · u28)
    have u31 := (c98 h u28 ·)
    have u32 := yes (c830 h · u27 a0 a1 a3)
    have u33 := (c813 h a0 u32 u3 a1 u22 · u0)
    have u34 := (c714 h u32 · u10)
    have u35 := (c733 h u32 · u11)
    have u36 := yes (c480 h u33 ·)
    have u37 := (c718 h · u25 u34)
    have u38 := yes (c742 h u35 u26 · u30)
    have u39 := (c128 h u36 ·)
    have u40 := (c130 h u36 ·)
    have u41 := (c94 h u38 ·)
    have u42 := (c110 h u38 ·)
    have u43 := yes (c430 h · u39 u40 u21 u18)
    have u44 := (c419 h · u23 u1 u37 u42)
    have u45 := yes (c429 h · u43 u41 u31 u37 u29)
    have u46 := (c411 h u32 u44 · u6)
    have u47 := yes (c428 h u32 u45 · u7)
    have u48 := yes (c407 h u46 u3 u4 ·)
    exact c426 h u48 u47

theorem c832 : E m 2 3 5 → E m 1 5 7 → ¬ E m 0 6 7 → ¬ E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c74 h · a1)
    have u1 := yes (c501 h · a3)
    have u2 := (c361 h · a3)
    have u3 := (c92 h · a0)
    have u4 := (c107 h a0 ·)
    have u5 := (c358 h · u2 u4)
    have u6 := yes (c497 h · u1 u4)
    have u7 := (c355 h · u5 u0)
    have u8 := yes (c486 h a1 u6 ·)
    have u9 := yes (c487 h a1 u6 ·)
    have u10 := (c347 h · u7)
    have u11 := (c481 h · u8)
    have u12 := yes (c483 h u9 · u11 a2)
    have u13 := (c644 h · u10)
    have u14 := (c529 h u12 ·)
    have u15 := (c561 h u12 ·)
    have u16 := (c641 h u12 ·)
    have u17 := (c567 h a1 · u15)
    have u18 := (c649 h a1 · u16)
    have u19 := (c569 h a0 · u17)
    have u20 := (c573 h · u19)
    have u21 := (c575 h · u19)
    have u22 := yes (c545 h · u20)
    have u23 := yes (c660 h · u21 a3)
    have u24 := yes (c541 h · u22 u3)
    have u25 := yes (c652 h a0 u23 · u18)
    have u26 := yes (c535 h u14 u24 ·)
    exact c645 h u26 u25 u13

theorem c833 : ¬ E m 2 4 5 → E m 1 5 7 → ¬ E m 0 6 7 → ¬ E m 1 5 6 → ¬ E m 3 4 5 → ¬ E m 2 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c832 h · a1 a2 a4)
    have u1 := (c74 h · a1)
    have u2 := yes (c678 h · a4)
    have u3 := yes (c501 h · a4)
    have u4 := yes (c497 h · u3 a0)
    have u5 := yes (c674 h · u2 a0)
    have u6 := yes (c486 h a1 u4 ·)
    have u7 := yes (c487 h a1 u4 ·)
    have u8 := yes (c670 h · u5 u1)
    have u9 := (c481 h · u6)
    have u10 := yes (c483 h u7 · u9 a2)
    have u11 := (c662 h · u8)
    have u12 := (c641 h u10 ·)
    have u13 := yes (c636 h · u11)
    have u14 := (c649 h a1 · u12)
    have u15 := yes (c637 h u13 · a3)
    have u16 := (c656 h u14 · u0 a0)
    have u17 := yes (c638 h u15 · a5)
    have u18 := (c658 h · u16)
    exact c639 h u17 u18

theorem c834 : ¬ E m 0 5 6 → ¬ E m 0 5 7 → E m 1 5 7 → ¬ E m 1 5 6 → ¬ E m 3 4 5 → ¬ E m 1 4 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c828 h · a5)
    have u1 := (c831 h · a3 a4 a5)
    have u2 := yes (c833 h · a2 u1 a3 a4 u0)
    have u3 := (c97 h u2 ·)
    have u4 := (c95 h · u2)
    have u5 := (c832 h · a2 u1 a4)
    have u6 := yes (c614 h · u1)
    have u7 := (c89 h a2 ·)
    have u8 := yes (c615 h u6 · u7)
    have u9 := (c74 h · a2)
    have u10 := yes (c265 h · u1)
    have u11 := yes (c501 h · a4)
    have u12 := yes (c367 h · a0)
    have u13 := yes (c636 h · a0)
    have u14 := yes (c376 h u12 · a3)
    have u15 := yes (c637 h u13 · a3)
    have u16 := yes (c638 h u15 · u0)
    have u17 := yes (c639 h u16 ·)
    have u18 := (c137 h · u17)
    have u19 := (c139 h u17 ·)
    have u20 := yes (c387 h u17 ·)
    have u21 := yes (c559 h u17 ·)
    have u22 := yes (c676 h u17 ·)
    have u23 := yes (c722 h u17 ·)
    have u24 := (c388 h · a4 u18)
    have u25 := (c617 h · u19)
    have u26 := yes (c675 h · u22 u3 u0)
    have u27 := (c379 h u2 u24 · u14)
    have u28 := yes (c616 h u8 u25 ·)
    have u29 := yes (c671 h · u26 a5 a3)
    have u30 := (c374 h · u27 u9 a5)
    have u31 := (c115 h · u28)
    have u32 := (c116 h · u28)
    have u33 := (c117 h · u28)
    have u34 := (c119 h · u28)
    have u35 := (c124 h · u28)
    have u36 := yes (c720 h u28 u23 ·)
    have u37 := yes (c665 h u29 · a0)
    have u38 := (c363 h · u30)
    have u39 := yes (c557 h · u21 u31 u32 u33 u34 u3 u0)
    have u40 := yes (c384 h · u20 u34 u3 u0)
    have u41 := (c30 h · u37)
    have u42 := (c364 h u37 ·)
    have u43 := (c552 h u37 ·)
    have u44 := (c706 h u37 ·)
    have u45 := (c814 h a5 u26 u40 u1 a2 a1 a0 a3 · u11)
    have u46 := yes (c377 h u42 u40 · a5 a3)
    have u47 := yes (c480 h u45 ·)
    have u48 := yes (c710 h u46 u36 · u44)
    have u49 := yes (c554 h u46 u39 · u43)
    have u50 := (c275 h u47 ·)
    have u51 := (c704 h · u48)
    have u52 := (c551 h · u49)
    have u53 := (c274 h · u50 u4 u5 u34 u35)
    have u54 := yes (c264 h · u38 u52 u41 u51)
    exact c267 h u46 u53 u54 u10

theorem c835 : E m 0 5 6 → E m 2 4 5 → ¬ E m 1 4 5 → ¬ E m 1 3 5 → ¬ E m 1 2 5 → ¬ E m 1 1 5 → ¬ E m 1 0 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c238 h a0 ·)
    have u1 := (c464 h a0 ·)
    have u2 := (c244 h u0 · a6 a5 a4 a3 a2)
    have u3 := (c470 h u1 · a3 a2)
    have u4 := (c247 h a1 · u2)
    have u5 := (c473 h a1 · u3)
    have u6 := (c252 h · u4)
    exact c480 h u5 u6

theorem c836 : E m 1 5 7 → ¬ E m 1 5 6 → ¬ E m 3 4 5 → ¬ E m 1 4 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c831 h · a1 a2 a3)
    have u1 := (c828 h · a3)
    have u2 := (c61 h · a0)
    have u3 := (c64 h · a0)
    have u4 := (c67 h · a0)
    have u5 := (c71 h · a0)
    have u6 := (c74 h · a0)
    have u7 := yes (c833 h · a0 u0 a1 a2 u1)
    have u8 := (c835 h · u7 u6 u5 u4 u3 u2)
    have u9 := yes (c834 h u8 · a0 a1 a2 a3)
    have u10 := (c210 h u9 ·)
    have u11 := (c330 h u9 ·)
    have u12 := (c219 h u10 · u4 u5 u6)
    have u13 := (c337 h u11 · u3 u4 u5 u6)
    have u14 := (c223 h u7 · u12)
    have u15 := (c342 h u7 · u13)
    have u16 := (c228 h · u14)
    have u17 := yes (c232 h u14 · u16)
    exact c344 h u17 u15

theorem c837 : E m 0 5 7 → E m 2 4 5 → ¬ E m 1 5 6 → ¬ E m 3 4 5 → ¬ E m 1 4 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c107 h · a1)
    have u1 := (c97 h a1 ·)
    have u2 := (c95 h · a1)
    have u3 := (c828 h · a4)
    have u4 := (c18 h · a0)
    have u5 := (c23 h · a0)
    have u6 := (c210 h a0 ·)
    have u7 := (c642 h a0 ·)
    have u8 := (c726 h a0 ·)
    have u9 := yes (c367 h · u5)
    have u10 := yes (c636 h · u5)
    have u11 := yes (c376 h u9 · a2)
    have u12 := yes (c637 h u10 · a2)
    have u13 := yes (c638 h u12 · u3)
    have u14 := yes (c639 h u13 ·)
    have u15 := (c137 h · u14)
    have u16 := yes (c658 h u14 ·)
    have u17 := yes (c676 h u14 ·)
    have u18 := yes (c743 h u14 ·)
    have u19 := (c388 h · a3 u15)
    have u20 := yes (c675 h · u17 u1 u3)
    have u21 := (c379 h a1 u19 · u11)
    have u22 := yes (c671 h · u20 a4 a2)
    have u23 := yes (c665 h u22 · u5)
    have u24 := (c8 h · u23)
    have u25 := (c30 h · u23)
    have u26 := (c640 h u23 ·)
    have u27 := (c723 h u23 ·)
    have u28 := yes (c632 h · u24)
    have u29 := yes (c365 h · u24 u4 u25)
    have u30 := (c369 h · u21 u29)
    have u31 := yes (c633 h u28 · u30)
    have u32 := (c651 h u26 · u30)
    have u33 := (c735 h u27 · u30)
    have u34 := yes (c634 h u31 · u2)
    have u35 := yes (c653 h a1 u16 u32 ·)
    have u36 := yes (c739 h a1 u18 u33 ·)
    have u37 := yes (c635 h u34 ·)
    have u38 := (c646 h · u35 u26 u7)
    have u39 := yes (c736 h u8 u36 · u38)
    have u40 := yes (c227 h u37 ·)
    have u41 := (c385 h u37 ·)
    have u42 := (c213 h u39 · u6)
    have u43 := yes (c370 h u39 · u29 u9)
    have u44 := (c222 h · u40 u42)
    exact c381 h u43 u41 u2 u0 u44

theorem c838 : ¬ E m 0 5 6 → ¬ E m 0 5 7 → ¬ E m 2 5 7 → ¬ E m 1 5 7 → ¬ E m 1 5 6 → ¬ E m 2 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c636 h · a0)
    have u1 := yes (c459 h · a0 a1)
    have u2 := yes (c637 h u0 · a4)
    have u3 := yes (c460 h u1 · a4 a3)
    have u4 := yes (c638 h u2 · a5)
    have u5 := yes (c461 h u3 · a5 a2)
    have u6 := yes (c639 h u4 ·)
    exact c462 h u6 u5

theorem c839 : E m 1 5 8 → ¬ E m 1 4 5 → E m 0 5 6 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c62 h · a0)
    have u1 := (c65 h · a0)
    have u2 := (c68 h · a0)
    have u3 := (c72 h · a0)
    exact c835 h a2 a3 a1 u3 u2 u1 u0

theorem c840 : ¬ E m 3 5 6 → W m 352 3 5 → ¬ W m 352 1 7 → W m 320 1 6 → ¬ E m 2 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c168 h · a0)
    have u1 := yes (c167 h a1 a0 ·)
    have u2 := yes (c161 h · u0 a4)
    have u3 := (c140 h u1 ·)
    have u4 := (c164 h u1 a1 ·)
    have u5 := (c153 h · u2 a2)
    have u6 := (c617 h · u3)
    have u7 := (c158 h · u4 u2)
    have u8 := yes (c615 h a3 · u5)
    exact c616 h u8 u6 u7

theorem c841 : E m 2 4 5 → ¬ E m 1 5 6 → ¬ E m 3 4 5 → ¬ E m 1 4 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c836 h · a1 a2 a3)
    have u1 := (c831 h · a1 a2 a3)
    have u2 := yes (c614 h · u1)
    have u3 := (c828 h · a3)
    have u4 := (c112 h a0 ·)
    have u5 := (c113 h a0 ·)
    have u6 := (c837 h · a0 a1 a2 a3)
    have u7 := (c149 h · u6 u1)
    have u8 := yes (c838 h · u6 u4 u0 a1 u3)
    have u9 := yes (c145 h u8 ·)
    have u10 := yes (c402 h u8 ·)
    have u11 := yes (c154 h u9 · a1 u0)
    have u12 := yes (c159 h u11 · u3 u4)
    have u13 := yes (c840 h · u12 u7 u2 u3)
    have u14 := (c420 h u13 ·)
    have u15 := (c419 h · u14 u3 u4 u5)
    have u16 := yes (c414 h u10 u15 a1 u0 ·)
    have u17 := (c75 h · u16)
    exact c839 h u16 u17 u8 a0

theorem c842 : ¬ E m 2 5 7 → ¬ W m 352 1 7 → ¬ E m 0 5 7 → W m 432 2 5 → ¬ E m 2 4 5 → ¬ E m 1 5 7 → W m 320 1 6 → ¬ E m 1 5 6 → ¬ E m 2 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := yes (c838 h · a2 a0 a5 a7 a8)
    have u1 := yes (c145 h u0 ·)
    have u2 := (c238 h u0 ·)
    have u3 := yes (c402 h u0 ·)
    have u4 := (c553 h u0 ·)
    have u5 := (c596 h u0 ·)
    have u6 := (c662 h u0 ·)
    have u7 := yes (c154 h u1 · a7 a5)
    have u8 := yes (c670 h u6 a3 ·)
    have u9 := yes (c159 h u7 · a8 a0)
    have u10 := (c75 h u8 ·)
    have u11 := yes (c840 h · u9 a1 a6 a8)
    have u12 := yes (c414 h u3 · a7 a5 u10)
    have u13 := yes (c254 h u11 ·)
    have u14 := (c420 h u11 ·)
    have u15 := (c440 h u11 ·)
    have u16 := yes (c558 h u11 ·)
    have u17 := yes (c612 h u11 ·)
    have u18 := yes (c419 h u12 u14 a8 a0 ·)
    have u19 := (c439 h · u15 a8 a0)
    have u20 := (c100 h · u18)
    have u21 := (c103 h · u18)
    have u22 := (c106 h · u18)
    have u23 := (c110 h · u18)
    have u24 := (c438 h u8 u19 ·)
    have u25 := yes (c249 h · u13 u20 u21 u22 u23 a4)
    have u26 := yes (c556 h · u16 u20 u21 u22 u23 a4)
    have u27 := yes (c610 h · u17 u21 u22 u23 a4)
    have u28 := (c437 h · u24)
    have u29 := yes (c241 h u8 u25 · u2)
    have u30 := yes (c555 h u8 u26 · u4)
    have u31 := yes (c603 h u8 u27 · u5)
    have u32 := (c233 h · u29)
    have u33 := (c550 h · u30)
    exact c599 h u31 u28 u32 u33

theorem c843 : E m 0 5 6 → E m 1 6 7 → ¬ W m 96 3 5 → E m 2 5 7 → W m 432 2 5 → ¬ E m 1 5 7 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c402 h a0 ·)
    have u1 := yes (c403 h a0 ·)
    have u2 := (c662 h a0 ·)
    have u3 := yes (c413 h a1 · u1)
    have u4 := yes (c670 h u2 a4 ·)
    have u5 := (c417 h a3 a2 · u3)
    have u6 := (c75 h u4 ·)
    exact c414 h u0 u5 a6 a5 u6

theorem c844 : E m 0 5 8 → E m 1 4 5 → W m 456 2 5 → W m 387 2 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c13 h · a0)
    have u1 := (c14 h · a0)
    have u2 := (c16 h · a0)
    have u3 := (c19 h · a0)
    have u4 := (c22 h · a0)
    have u5 := (c699 h · u0 u1 u2 u3 u4)
    have u6 := (c351 h · u3 u4)
    have u7 := yes (c700 h a1 a3 · u5)
    have u8 := yes (c353 h a1 a2 · u6)
    have u9 := (c698 h · u7)
    exact c350 h u8 u9

theorem c845 : E m 1 4 5 → ¬ E m 0 5 6 → E m 1 6 7 → W m 456 2 5 → W m 387 2 5 → W m 120 2 7 → ¬ W m 40 3 5 → ¬ W m 96 3 5 → ¬ W m 48 3 5 → E m 2 5 7 → ¬ E m 0 5 7 → ¬ E m 1 5 7 → ¬ E m 0 6 7 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
    have u0 := (c75 h a0 ·)
    have u1 := (c844 h · a0 a3 a4)
    have u2 := yes (c291 h · a1 a10 u1)
    have u3 := yes (c407 h · a1 a10 u1)
    have u4 := yes (c748 h · a1 a10 u1)
    have u5 := yes (c296 h u2 · a13 a11 u0)
    have u6 := yes (c414 h u3 · a13 a11 u0)
    have u7 := yes (c752 h u4 · a13 a11 u0)
    have u8 := (c299 h a9 a8 u5 ·)
    have u9 := (c417 h a9 a7 u6 ·)
    have u10 := (c755 h a9 a6 u7 ·)
    have u11 := (c295 h a2 u8 ·)
    have u12 := (c413 h a2 u9 ·)
    have u13 := (c751 h a2 u10 ·)
    have u14 := (c288 h · u11)
    have u15 := yes (c408 h u12 a12 ·)
    have u16 := (c747 h · u13)
    have u17 := (c391 h u15 ·)
    have u18 := (c392 h · u16 u14 a10 a12)
    exact c394 h a2 a5 u17 u18

theorem c846 : E m 0 6 8 → ¬ E m 0 5 6 → E m 1 6 7 → W m 306 2 7 → W m 312 2 7 → W m 108 2 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c27 h · a0)
    have u1 := (c29 h · a0)
    have u2 := (c32 h · a0)
    have u3 := (c35 h · a0)
    have u4 := (c586 h a0 ·)
    have u5 := (c787 h · u0 u1 u2 u3 a1)
    have u6 := (c729 h · u2 u3 a1)
    have u7 := yes (c588 h a2 a5 u4 ·)
    have u8 := yes (c789 h a2 a3 u5 ·)
    have u9 := yes (c734 h a2 a4 u6 ·)
    have u10 := (c584 h · u7)
    have u11 := (c785 h · u8)
    exact c730 h u9 u11 u10 a6 a7

theorem c847 : E m 1 5 8 → ¬ E m 1 4 5 → W m 456 2 5 → W m 450 2 5 → W m 330 2 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c65 h · a0)
    have u1 := (c68 h · a0)
    have u2 := (c72 h · a0)
    have u3 := yes (c605 h · a4 u0 u1 u2 a1)
    have u4 := yes (c625 h · a3 u0 u1 u2 a1)
    have u5 := yes (c356 h · a2 u2 a1)
    have u6 := (c595 h · u3)
    have u7 := (c623 h · u4)
    exact c351 h u5 u7 u6

theorem c848 : E m 3 5 6 → E m 2 5 7 → ¬ E m 0 5 7 → ¬ E m 2 4 5 → ¬ E m 1 5 7 → ¬ E m 0 6 7 → ¬ E m 1 5 6 → ¬ E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c125 h a1 ·)
    have u1 := (c109 h · a1)
    have u2 := (c105 h · a1)
    have u3 := (c102 h · a1)
    have u4 := (c99 h · a1)
    have u5 := yes (c678 h · a7)
    have u6 := yes (c674 h · u5 a3)
    have u7 := (c361 h · a7)
    have u8 := (c358 h · u7 a3)
    have u9 := yes (c614 h · a5)
    have u10 := (c131 h · a0)
    have u11 := (c132 h · a0)
    have u12 := (c133 h · a0)
    have u13 := (c139 h a0 ·)
    have u14 := (c301 h a0 ·)
    have u15 := (c328 h a0 ·)
    have u16 := yes (c400 h a0 ·)
    have u17 := (c420 h a0 ·)
    have u18 := yes (c591 h a0 ·)
    have u19 := yes (c612 h a0 ·)
    have u20 := yes (c702 h a0 ·)
    have u21 := yes (c743 h a0 ·)
    have u22 := (c756 h a0 ·)
    have u23 := yes (c791 h a0 ·)
    have u24 := yes (c631 h · u10 u11 u12 a7)
    have u25 := yes (c362 h · u12 a7)
    have u26 := (c617 h · u13)
    have u27 := yes (c399 h · u16 u1 a3)
    have u28 := yes (c397 h a1 u16 ·)
    have u29 := yes (c589 h a1 u18 ·)
    have u30 := yes (c608 h a1 u19 ·)
    have u31 := yes (c701 h · u20 u4 u3 u2 u1 a3)
    have u32 := yes (c741 h a1 u21 ·)
    have u33 := yes (c790 h a1 u23 ·)
    have u34 := yes (c628 h · u24 u3 u2 u1 a3)
    have u35 := yes (c359 h · u25 u1 a3)
    have u36 := (c616 h · u26 u0)
    have u37 := yes (c615 h u9 u36 ·)
    have u38 := (c843 h · u37 u17 a1 u6 a4 a6)
    have u39 := (c845 h · u38 u37 u35 u31 u28 u22 u17 u14 a1 a2 a4 a5 a6)
    have u40 := (c355 h · u8 u39)
    have u41 := (c347 h · u40)
    have u42 := (c846 h · u38 u37 u33 u32 u29 a2 a5)
    have u43 := yes (c316 h · a5 u42)
    have u44 := yes (c408 h · a5 u42)
    have u45 := yes (c322 h u37 · u43)
    have u46 := yes (c413 h u37 · u44)
    have u47 := (c326 h a1 u15 · u45)
    have u48 := (c417 h a1 u17 · u46)
    have u49 := (c847 h · u39 u35 u34 u30)
    have u50 := (c414 h · u48 a6 a4 u49)
    have u51 := (c323 h · u47 a6 a4 u49)
    have u52 := yes (c407 h u50 u38 a2 ·)
    have u53 := (c312 h · u51)
    have u54 := (c14 h · u52)
    have u55 := (c16 h · u52)
    have u56 := (c22 h · u52)
    have u57 := (c42 h · u52)
    have u58 := (c390 h u52 ·)
    have u59 := (c600 h · u54 u55 u53 u56)
    have u60 := yes (c395 h u58 u27 · u39)
    have u61 := (c318 h u60 u47 ·)
    have u62 := yes (c602 h u60 u30 · u59)
    have u63 := (c313 h · u61)
    have u64 := (c594 h · u62)
    exact c315 h u61 u41 u53 u63 u64 u57

theorem c849 : ¬ E m 0 5 7 → ¬ E m 2 4 5 → ¬ E m 1 5 7 → ¬ E m 0 6 7 → ¬ E m 1 5 6 → ¬ E m 3 4 5 → ¬ E m 2 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c678 h · a5)
    have u1 := yes (c674 h · u0 a1)
    have u2 := yes (c614 h · a3)
    have u3 := yes (c501 h · a5)
    have u4 := (c149 h · a0 a3)
    have u5 := yes (c842 h · u4 a0 u1 a1 a2 u2 a4 a6)
    have u6 := (c99 h · u5)
    have u7 := (c102 h · u5)
    have u8 := (c105 h · u5)
    have u9 := (c109 h · u5)
    have u10 := yes (c494 h u5 u3 ·)
    have u11 := (c848 h · u5 a0 a1 a2 a3 a4 a5)
    have u12 := yes (c168 h · u11)
    have u13 := (c311 h · u11)
    have u14 := (c639 h · u11)
    have u15 := yes (c161 h · u12 a6)
    have u16 := (c309 h · u13 a6)
    have u17 := (c638 h · u14 a6)
    have u18 := (c153 h · u15 u4)
    have u19 := (c308 h · u16 a4)
    have u20 := (c637 h · u17 a4)
    have u21 := (c305 h · u19)
    have u22 := yes (c636 h u20 ·)
    have u23 := (c12 h · u22)
    have u24 := (c15 h · u22)
    have u25 := (c17 h · u22)
    have u26 := (c20 h · u22)
    have u27 := (c662 h u22 ·)
    have u28 := (c725 h u22 ·)
    have u29 := (c691 h · u23 u21 u24 u25 u26)
    have u30 := yes (c670 h u27 u1 ·)
    have u31 := (c58 h u30 ·)
    have u32 := (c307 h u30 u16 ·)
    have u33 := yes (c491 h · u10 u31 a2 u18)
    have u34 := (c304 h · u32)
    have u35 := yes (c483 h u33 · a0 a3)
    have u36 := (c5 h · u35)
    have u37 := (c7 h · u35)
    have u38 := (c9 h · u35)
    have u39 := (c724 h u35 ·)
    have u40 := (c690 h · u36 u34 u37 u38)
    have u41 := (c731 h u30 · u39 u28)
    have u42 := (c692 h u30 · u40 u29)
    have u43 := (c742 h u41 · u9 a1)
    have u44 := (c695 h u42 · u6 u7 u8 u9 a1)
    have u45 := yes (c745 h u43 · a5)
    exact c697 h u45 u44

theorem c850 : ¬ E m 1 5 6 → ¬ E m 3 4 5 → ¬ E m 1 4 6 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c501 h · a1)
    have u1 := (c828 h · a2)
    have u2 := (c831 h · a0 a1 a2)
    have u3 := (c836 h · a0 a1 a2)
    have u4 := (c841 h · a0 a1 a2)
    have u5 := yes (c497 h · u0 u4)
    have u6 := yes (c849 h · u4 u3 u2 a0 a1 u1)
    have u7 := (c21 h · u6)
    have u8 := (c23 h · u6)
    have u9 := (c210 h u6 ·)
    have u10 := (c330 h u6 ·)
    have u11 := (c481 h u6 ·)
    have u12 := (c530 h u6 ·)
    have u13 := yes (c367 h · u8)
    have u14 := yes (c525 h · u8)
    have u15 := yes (c664 h · u8)
    have u16 := yes (c489 h u11 u5 ·)
    have u17 := (c50 h · u16)
    have u18 := (c51 h · u16)
    have u19 := (c52 h · u16)
    have u20 := (c54 h · u16)
    have u21 := (c214 h u16 · u9)
    have u22 := (c333 h u16 · u10)
    have u23 := (c532 h u16 · u12)
    have u24 := (c816 h · u22 u21)
    have u25 := (c541 h u23 · u24)
    have u26 := (c544 h · u25)
    have u27 := yes (c545 h u25 ·)
    have u28 := (c388 h · a1 u26)
    have u29 := (c528 h · a1 u26)
    have u30 := (c677 h · a1 u26)
    have u31 := yes (c228 h u27 ·)
    have u32 := (c224 h · u31 u21)
    have u33 := yes (c226 h u21 u31 · u24)
    have u34 := (c382 h · u28 u4 u32)
    have u35 := (c527 h · u29 u4 u32)
    have u36 := (c673 h · u30 u4 u32)
    have u37 := (c338 h u33 · u22)
    have u38 := (c371 h u16 u34 · u13)
    have u39 := (c526 h u16 u35 · u14)
    have u40 := (c666 h u16 u36 · u15)
    have u41 := yes (c346 h u37 ·)
    have u42 := (c363 h · u38)
    have u43 := (c524 h · u39)
    have u44 := yes (c663 h u40 u7 ·)
    have u45 := yes (c621 h u41 ·)
    have u46 := (c4 h · u44)
    have u47 := (c6 h · u44)
    have u48 := yes (c620 h u33 u45 ·)
    have u49 := (c618 h · u46 u43 u47 u42)
    exact c619 h u49 u48 u17 u18 u19 u20

theorem c851 : E m 0 5 7 → E m 1 5 6 → W m 368 3 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c481 h a0 ·)
    have u1 := (c530 h a0 ·)
    have u2 := (c562 h a0 ·)
    have u3 := (c484 h a1 · u0)
    have u4 := (c533 h a1 · u1)
    have u5 := (c566 h a1 · u2)
    have u6 := yes (c497 h u3 a2 ·)
    have u7 := (c538 h u6 · u4)
    have u8 := (c570 h u6 · u5)
    have u9 := yes (c545 h u7 ·)
    exact c574 h u9 u8

theorem c852 : E m 3 3 4 → E m 2 4 5 → ¬ E m 0 5 7 → E m 1 5 6 → ¬ E m 2 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c60 h · a3)
    have u1 := (c63 h · a3)
    have u2 := (c70 h · a3)
    have u3 := (c73 h · a3)
    have u4 := (c66 h · a3)
    have u5 := (c835 h · a1 u3 u2 u4 u1 u0)
    have u6 := yes (c147 h · u5 a2)
    have u7 := (c113 h a1 ·)
    have u8 := (c112 h a1 ·)
    have u9 := yes (c228 h a0 ·)
    have u10 := yes (c252 h a0 ·)
    have u11 := yes (c425 h a0 ·)
    have u12 := yes (c696 h a0 ·)
    have u13 := yes (c782 h a0 ·)
    have u14 := yes (c223 h a1 u9 ·)
    have u15 := yes (c247 h a1 u10 ·)
    have u16 := yes (c424 h a1 u11 ·)
    have u17 := yes (c694 h a1 u12 ·)
    have u18 := yes (c779 h a1 u13 ·)
    have u19 := yes (c217 h a3 u14 ·)
    have u20 := yes (c243 h a3 u15 ·)
    have u21 := yes (c423 h a3 u16 ·)
    have u22 := yes (c693 h · u17 u0 u1 u4 u2 u3)
    have u23 := yes (c773 h a3 u18 ·)
    have u24 := (c211 h · u19)
    have u25 := (c234 h · u20)
    have u26 := (c237 h · u20)
    have u27 := (c422 h · u21)
    have u28 := (c688 h · u22)
    have u29 := (c689 h · u22)
    have u30 := yes (c148 h · u24)
    have u31 := yes (c614 h · u24)
    have u32 := (c149 h · a2 u24)
    have u33 := yes (c771 h u23 · u25 u27 u26 u5)
    have u34 := yes (c150 h a3 · u6 u30)
    have u35 := (c0 h · u33)
    have u36 := (c27 h u33 ·)
    have u37 := yes (c159 h u34 · a4 u8)
    have u38 := yes (c316 h · u24 u36)
    have u39 := yes (c408 h · u24 u36)
    have u40 := yes (c840 h · u37 u32 u31 a4)
    have u41 := (c328 h u40 ·)
    have u42 := (c420 h u40 ·)
    have u43 := (c325 h a1 u41 ·)
    have u44 := (c419 h · u42 a4 u8 u7)
    have u45 := (c320 h a3 u43 · u38)
    have u46 := (c410 h a3 u44 · u39)
    have u47 := (c312 h · u45)
    have u48 := yes (c407 h u46 u5 a2 ·)
    have u49 := yes (c691 h u22 · u35 u28 u47 u29)
    exact c13 h u49 u48

theorem c853 : E m 0 3 6 → ¬ W m 72 2 4 → ¬ W m 488 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c1 h · a0)
    have u1 := yes (c313 h a0 ·)
    have u2 := yes (c632 h · u0)
    have u3 := (c317 h · a1 u1)
    exact c633 h u2 a2 u3

theorem c854 : E m 2 4 5 → ¬ E m 0 5 7 → E m 1 5 6 → ¬ E m 2 5 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c84 h a2 ·)
    have u1 := (c76 h a2 ·)
    have u2 := (c73 h · a2)
    have u3 := (c70 h · a2)
    have u4 := (c66 h · a2)
    have u5 := (c63 h · a2)
    have u6 := (c60 h · a2)
    have u7 := (c95 h · a0)
    have u8 := (c112 h a0 ·)
    have u9 := (c835 h · a0 u2 u3 u4 u5 u6)
    have u10 := yes (c147 h · u9 a1)
    have u11 := yes (c151 h a2 · u10)
    have u12 := (c852 h · a0 a1 a2 a3)
    have u13 := yes (c480 h · u12)
    have u14 := yes (c545 h · u12)
    have u15 := (c635 h · u12)
    have u16 := yes (c476 h · u13 u7)
    have u17 := yes (c473 h a0 u13 ·)
    have u18 := yes (c538 h a0 u14 ·)
    have u19 := (c634 h · u15 u7)
    have u20 := yes (c468 h a2 u17 ·)
    have u21 := yes (c534 h a2 u18 ·)
    have u22 := (c531 h · u21)
    have u23 := yes (c148 h · u22)
    have u24 := yes (c614 h · u22)
    have u25 := (c149 h · a1 u22)
    have u26 := yes (c150 h a2 · u10 u23)
    have u27 := yes (c159 h u26 · a3 u8)
    have u28 := yes (c840 h · u27 u25 u24 a3)
    have u29 := (c163 h u28 u27 ·)
    have u30 := (c328 h u28 ·)
    have u31 := yes (c499 h u28 ·)
    have u32 := yes (c160 h u11 u29 ·)
    have u33 := (c324 h a0 u30 ·)
    have u34 := yes (c496 h u32 u31 ·)
    have u35 := (c853 h · u33 u19)
    have u36 := yes (c465 h u20 u35 · u9)
    have u37 := (c10 h u36 ·)
    have u38 := (c463 h u36 ·)
    have u39 := (c483 h · u37 a1 u22)
    have u40 := yes (c469 h u38 u16 ·)
    have u41 := yes (c491 h u39 u34 · u1 u0)
    exact c56 h u40 u41

theorem c855 : E m 1 3 4 → ¬ E m 0 4 7 → W m 352 2 5 → W m 352 2 6 → ¬ E m 0 6 7 → ¬ E m 0 3 4 → ¬ W m 456 2 4 → ¬ E m 0 5 7 → ¬ E m 1 6 7 → ¬ E m 1 5 7 → W m 368 3 5 → ¬ E m 2 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    have u0 := (c483 h · a1 a7 a4)
    have u1 := (c149 h · a7 a4)
    have u2 := yes (c614 h · a4)
    have u3 := (c47 h a0 ·)
    have u4 := (c56 h a0 ·)
    have u5 := (c352 h a0 a6 ·)
    have u6 := (c491 h u0 · u4 a9 a8)
    have u7 := yes (c349 h u5 a5 ·)
    have u8 := (c494 h · a10 u6)
    have u9 := (c3 h u7 ·)
    have u10 := yes (c159 h a2 · a11 u8)
    have u11 := (c392 h · u9 a1 a7 a4)
    have u12 := yes (c840 h · u10 u1 u2 a11)
    have u13 := (c163 h u12 u10 ·)
    have u14 := (c396 h u11 · u3 u4 a9 a8)
    have u15 := yes (c401 h u12 ·)
    have u16 := yes (c160 h a3 u13 ·)
    exact c398 h u16 u15 u14

theorem c856 : E m 3 3 4 → ¬ W m 424 2 5 → ¬ W m 427 2 5 → ¬ E m 2 4 5 → ¬ E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c127 h a0 ·)
    have u1 := yes (c251 h a0 ·)
    have u2 := yes (c389 h · u0 a4)
    have u3 := (c246 h · u1 a2)
    exact c383 h a1 u2 u3 a3

theorem c857 : ¬ E m 3 4 5 → ¬ E m 1 4 6 → False :=
  by
    intro a0 a1
    have u0 := (c828 h · a1)
    have u1 := (c361 h · a0)
    have u2 := yes (c501 h · a0)
    have u3 := yes (c678 h · a0)
    have u4 := yes (c850 h · a0 a1)
    have u5 := (c73 h · u4)
    have u6 := (c76 h u4 ·)
    have u7 := (c84 h u4 ·)
    have u8 := (c851 h · u4 u2)
    have u9 := (c854 h · u8 u4 u0)
    have u10 := (c358 h · u1 u9)
    have u11 := yes (c497 h · u2 u9)
    have u12 := yes (c674 h · u3 u9)
    have u13 := (c355 h · u10 u5)
    have u14 := yes (c485 h u4 u11 ·)
    have u15 := yes (c668 h u4 u12 ·)
    have u16 := yes (c667 h u4 u12 ·)
    have u17 := (c347 h · u13)
    have u18 := (c482 h · u14)
    have u19 := (c662 h · u16)
    have u20 := (c366 h · u17)
    have u21 := yes (c148 h · u18)
    have u22 := yes (c147 h · u19 u8)
    have u23 := yes (c665 h u15 · u19)
    have u24 := yes (c152 h u4 · u21)
    have u25 := yes (c150 h u4 · u22 u21)
    have u26 := (c10 h u23 ·)
    have u27 := (c237 h u23 ·)
    have u28 := (c364 h u23 ·)
    have u29 := (c463 h u23 ·)
    have u30 := (c243 h u4 · u27)
    have u31 := (c373 h u4 · u28)
    have u32 := (c855 h · u26 u25 u24 u18 u17 u10 u8 u7 u6 u2 u0)
    have u33 := (c375 h u20 · u32)
    have u34 := (c469 h u29 · u32)
    have u35 := (c856 h · u31 u30 u9 a0)
    have u36 := yes (c480 h · u35)
    have u37 := yes (c476 h u34 u36 ·)
    have u38 := (c92 h u37 ·)
    have u39 := (c378 h u37 · u33)
    have u40 := (c383 h u31 · u38 u9)
    have u41 := yes (c389 h u40 · a0)
    exact c386 h u41 u39 u40

theorem c858 : ¬ E m 2 3 5 → W m 304 1 5 → ¬ E m 0 5 6 → ¬ E m 0 3 6 → ¬ W m 427 2 5 → E m 1 5 6 → ¬ E m 2 4 5 → ¬ E m 1 4 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := yes (c857 h · a7)
    have u1 := yes (c479 h u0 ·)
    have u2 := yes (c253 h u0 ·)
    have u3 := (c208 h u0 ·)
    have u4 := (c828 h · a7)
    have u5 := yes (c477 h · u1 a0 a6)
    have u6 := yes (c468 h a5 u5 ·)
    have u7 := yes (c465 h u6 a3 · a2)
    have u8 := yes (c192 h u7 ·)
    have u9 := yes (c198 h a5 · a1 u8)
    have u10 := yes (c206 h u9 u3 u4 ·)
    have u11 := (c99 h · u10)
    have u12 := (c102 h · u10)
    have u13 := (c105 h · u10)
    exact c249 h a4 u2 u11 u12 u13 a0 a6

theorem c859 : ¬ W m 427 1 6 → ¬ W m 427 2 5 → E m 1 5 6 → ¬ E m 0 5 7 → ¬ E m 2 4 5 → ¬ E m 1 4 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c857 h · a5)
    have u1 := (c134 h u0 ·)
    have u2 := (c135 h u0 ·)
    have u3 := (c167 h · u1 u2)
    have u4 := (c828 h · a5)
    have u5 := (c235 h · a0)
    have u6 := (c239 h · a0)
    have u7 := yes (c147 h · u6 a3)
    have u8 := yes (c196 h · u6 a3)
    have u9 := yes (c858 h · u8 u6 u5 a1 a2 a4 a5)
    have u10 := (c109 h u9 ·)
    have u11 := (c159 h · u3 u4 u10)
    have u12 := (c150 h a2 u11 u7 ·)
    have u13 := yes (c148 h u12 ·)
    have u14 := (c211 h u13 ·)
    have u15 := (c331 h u13 ·)
    have u16 := (c217 h a2 · u14)
    have u17 := (c336 h a2 · u15)
    have u18 := (c221 h u9 · u16)
    have u19 := (c341 h u9 · u17)
    have u20 := yes (c231 h u18 ·)
    exact c343 h u20 u19

theorem c860 : E m 0 5 6 → E m 1 5 6 → ¬ E m 2 4 5 → E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c687 h a3 ·)
    have u1 := yes (c479 h a3 ·)
    have u2 := (c464 h a0 ·)
    have u3 := yes (c680 h a0 ·)
    have u4 := yes (c681 h a0 ·)
    have u5 := (c467 h a1 · u2)
    have u6 := yes (c684 h a1 · u3 u4)
    have u7 := yes (c477 h u5 u1 · a2)
    exact c686 h u7 u0 u6

theorem c861 : ¬ W m 427 1 6 → E m 1 5 6 → ¬ E m 0 5 7 → ¬ E m 2 4 5 → ¬ E m 1 4 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c243 h a1 · a0)
    exact c859 h a0 u0 a1 a2 a3 a4

theorem c862 : ¬ E m 0 3 6 → W m 427 1 6 → W m 352 1 5 → W m 290 1 5 → E m 1 5 6 → ¬ E m 2 4 5 → ¬ E m 1 4 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c237 h · a1)
    have u1 := (c234 h · a1)
    have u2 := yes (c857 h · a6)
    have u3 := (c860 h · a4 a5 u2)
    have u4 := (c134 h u2 ·)
    have u5 := (c135 h u2 ·)
    have u6 := (c167 h · u4 u5)
    have u7 := (c807 h u2 ·)
    have u8 := yes (c479 h u2 ·)
    have u9 := (c828 h · a6)
    have u10 := (c465 h · a0 u0 u3)
    have u11 := (c468 h a4 · u10)
    have u12 := yes (c477 h u11 u8 · a5)
    have u13 := (c109 h u12 ·)
    have u14 := (c806 h u12 u7 ·)
    have u15 := (c159 h · u6 u9 u13)
    have u16 := (c805 h a4 u14 a3 ·)
    have u17 := (c150 h a4 u15 a2 ·)
    have u18 := (c803 h · u16)
    have u19 := yes (c148 h u17 ·)
    have u20 := yes (c240 h a1 · u18 u1 a0 u0 u3)
    exact c25 h u20 u19

theorem c863 : E m 1 5 6 → ¬ E m 0 5 7 → ¬ E m 2 4 5 → ¬ E m 1 4 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c857 h · a3)
    have u1 := (c767 h u0 ·)
    have u2 := yes (c286 h u0 ·)
    have u3 := (c828 h · a3)
    have u4 := (c860 h · a0 a2 u0)
    have u5 := yes (c804 h · u4 a1)
    have u6 := yes (c147 h · u4 a1)
    have u7 := yes (c760 h · u4 a1)
    have u8 := yes (c861 h · a0 a1 a2 a3)
    have u9 := yes (c862 h · u8 u6 u5 a0 a2 a3)
    have u10 := (c278 h u9 ·)
    have u11 := yes (c758 h u9 ·)
    have u12 := (c282 h a0 · u10)
    have u13 := yes (c762 h a0 · u7 u11)
    have u14 := yes (c766 h u13 u1 u3 ·)
    have u15 := (c764 h · u1 u13)
    have u16 := (c102 h · u14)
    have u17 := (c105 h · u14)
    exact c285 h u12 u2 u16 u17 u15 a2

theorem c864 : E m 1 3 5 → W m 434 2 5 → ¬ W m 434 1 5 → ¬ W m 386 2 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c281 h a0 a1 · a2)
    have u1 := (c306 h a0 a3 ·)
    have u2 := (c277 h · u0)
    have u3 := (c303 h · u1)
    exact c280 h u0 u3 u2

theorem c865 : E m 1 4 5 → W m 458 2 5 → W m 451 2 5 → W m 427 2 5 → ¬ W m 458 1 5 → ¬ W m 451 1 5 → ¬ W m 427 1 5 → ¬ W m 386 2 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c307 h a0 a7 ·)
    have u1 := yes (c241 h a0 a3 · a6)
    have u2 := yes (c189 h a0 a2 · a5)
    have u3 := yes (c446 h a0 a1 · a4)
    have u4 := (c304 h · u0)
    have u5 := (c233 h · u1)
    have u6 := (c187 h · u2)
    exact c443 h u3 u4 u5 u6

theorem c866 : E m 2 5 7 → ¬ E m 2 3 5 → ¬ E m 1 5 6 → ¬ E m 2 4 5 → ¬ E m 1 4 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c857 h · a4)
    have u1 := yes (c479 h u0 ·)
    have u2 := yes (c477 h · u1 a1 a3)
    have u3 := (c828 h · a4)
    have u4 := (c134 h u0 ·)
    have u5 := (c639 h · u4)
    have u6 := (c638 h · u5 u3)
    have u7 := (c637 h · u6 a2)
    have u8 := yes (c636 h u7 ·)
    have u9 := (c20 h · u8)
    have u10 := (c310 h u0 ·)
    have u11 := (c309 h · u10 u3)
    have u12 := (c308 h · u11 a2)
    have u13 := (c305 h · u12)
    have u14 := (c15 h · u8)
    have u15 := (c17 h · u8)
    have u16 := (c444 h · u13 u14 u15 u9)
    have u17 := (c12 h · u8)
    have u18 := (c188 h · u17 u13 u14 u15 u9)
    have u19 := (c464 h u8 ·)
    have u20 := (c279 h u8 ·)
    have u21 := (c238 h u8 ·)
    have u22 := yes (c450 h u0 ·)
    have u23 := yes (c286 h u0 ·)
    have u24 := yes (c253 h u0 ·)
    have u25 := yes (c191 h u0 ·)
    have u26 := (c99 h · a0)
    have u27 := (c102 h · a0)
    have u28 := (c105 h · a0)
    have u29 := yes (c249 h · u24 u26 u27 u28 a1 a3)
    have u30 := yes (c190 h · u25 u26 u27 u28 a1 a3)
    have u31 := yes (c449 h · u22 u27 u28 a1 a3)
    have u32 := yes (c285 h · u23 u27 u28 a1 a3)
    have u33 := (c864 h · u32 u20 u11)
    have u34 := (c865 h · u31 u30 u29 u16 u18 u21 u11)
    exact c470 h u19 u2 u33 u34

theorem c867 : ¬ E m 2 3 5 → ¬ E m 1 5 6 → ¬ E m 2 4 5 → ¬ E m 1 4 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c828 h · a3)
    have u1 := yes (c857 h · a3)
    have u2 := (c134 h u1 ·)
    have u3 := (c639 h · u2)
    have u4 := (c638 h · u3 u0)
    have u5 := (c637 h · u4 a1)
    have u6 := yes (c636 h u5 ·)
    have u7 := (c464 h u6 ·)
    have u8 := yes (c145 h u6 ·)
    have u9 := (c135 h u1 ·)
    have u10 := (c167 h · u2 u9)
    have u11 := yes (c479 h u1 ·)
    have u12 := yes (c477 h · u11 a0 a2)
    have u13 := (c866 h · a0 a1 a2 a3)
    have u14 := (c159 h · u10 u0 u13)
    have u15 := yes (c154 h u8 u14 a1 ·)
    have u16 := (c71 h · u15)
    have u17 := (c74 h · u15)
    exact c470 h u7 u12 u16 u17

theorem c868 : ¬ E m 0 5 7 → ¬ E m 2 4 5 → ¬ E m 1 4 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c828 h · a2)
    have u1 := yes (c857 h · a2)
    have u2 := (c134 h u1 ·)
    have u3 := (c639 h · u2)
    have u4 := (c638 h · u3 u0)
    have u5 := yes (c168 h · u2)
    have u6 := yes (c161 h · u5 u0)
    have u7 := (c135 h u1 ·)
    have u8 := (c167 h · u2 u7)
    have u9 := yes (c801 h u1 ·)
    have u10 := (c687 h u1 ·)
    have u11 := (c521 h u1 ·)
    have u12 := (c207 h u1 ·)
    have u13 := (c863 h · a0 a1 a2)
    have u14 := yes (c155 h · u6 u13)
    have u15 := (c637 h · u4 u13)
    have u16 := (c146 h · u14)
    have u17 := yes (c636 h u15 ·)
    have u18 := (c149 h · a0 u16)
    have u19 := (c20 h · u17)
    have u20 := (c33 h · u17)
    have u21 := yes (c145 h u17 ·)
    have u22 := yes (c193 h u17 ·)
    have u23 := yes (c509 h u17 ·)
    have u24 := (c546 h u17 ·)
    have u25 := yes (c680 h u17 ·)
    have u26 := (c793 h u17 ·)
    have u27 := (c153 h · u6 u18)
    have u28 := yes (c201 h u22 · u27)
    have u29 := yes (c867 h · u13 a1 a2)
    have u30 := (c109 h u29 ·)
    have u31 := (c110 h u29 ·)
    have u32 := (c686 h u29 u10 ·)
    have u33 := (c159 h · u8 u0 u30)
    have u34 := (c519 h · u11 u0 u30 u31)
    have u35 := (c682 h · u32 u25)
    have u36 := (c683 h · u32 u25)
    have u37 := yes (c154 h u21 u33 u13 ·)
    have u38 := (c514 h u37 u34 u23 ·)
    have u39 := (c61 h · u37)
    have u40 := (c64 h · u37)
    have u41 := (c67 h · u37)
    have u42 := (c88 h · u37)
    have u43 := (c685 h u37 u32 u25 ·)
    have u44 := (c508 h · u38)
    have u45 := (c547 h u24 · u39 u40 u41 u35 u36)
    have u46 := (c679 h · u43)
    have u47 := yes (c195 h · u19 u20 u44)
    have u48 := (c548 h u29 · u45)
    have u49 := yes (c199 h u47 · u36 a2 u42)
    have u50 := (c549 h · u48)
    have u51 := (c203 h · u12 u49 u28)
    have u52 := yes (c231 h · u50)
    have u53 := yes (c205 h u49 u12 a1 u51 ·)
    have u54 := yes (c221 h u29 u52 ·)
    have u55 := yes (c799 h u53 u9 ·)
    have u56 := yes (c218 h u37 u54 ·)
    have u57 := yes (c797 h u37 u55 u26 ·)
    have u58 := yes (c212 h u56 · u46 u44 a0 u16)
    exact c792 h u58 u57

theorem c869 : ¬ E m 2 4 5 → ¬ E m 1 4 6 → False :=
  by
    intro a0 a1
    have u0 := (c828 h · a1)
    have u1 := yes (c857 h · a1)
    have u2 := (c134 h u1 ·)
    have u3 := (c639 h · u2)
    have u4 := (c638 h · u3 u0)
    have u5 := yes (c543 h u1 ·)
    have u6 := yes (c868 h · a0 a1)
    have u7 := (c23 h · u6)
    have u8 := (c210 h u6 ·)
    have u9 := (c330 h u6 ·)
    have u10 := (c530 h u6 ·)
    have u11 := yes (c636 h · u7)
    have u12 := yes (c637 h u11 u4 ·)
    have u13 := (c216 h u12 · u8)
    have u14 := (c335 h u12 · u9)
    have u15 := (c533 h u12 · u10)
    have u16 := yes (c542 h u15 u5 · a0)
    have u17 := (c221 h u16 · u13)
    have u18 := (c341 h u16 · u14)
    have u19 := yes (c231 h u17 ·)
    exact c343 h u19 u18

theorem c870 : E m 1 5 6 → ¬ E m 1 4 6 → False :=
  by
    intro a0 a1
    have u0 := yes (c857 h · a1)
    have u1 := yes (c185 h u0 ·)
    have u2 := yes (c869 h · a1)
    have u3 := yes (c181 h u2 u1 ·)
    have u4 := (c828 h · a1)
    have u5 := yes (c177 h a0 u3 ·)
    have u6 := yes (c854 h u2 · a0 u4)
    exact c173 h u6 u5

theorem c871 : ¬ E m 1 4 6 → False :=
  by
    intro a0
    have u0 := (c828 h · a0)
    have u1 := yes (c857 h · a0)
    have u2 := (c134 h u1 ·)
    have u3 := (c135 h u1 ·)
    have u4 := yes (c801 h u1 ·)
    have u5 := (c639 h · u2)
    have u6 := (c167 h · u2 u3)
    have u7 := (c638 h · u5 u0)
    have u8 := yes (c869 h · a0)
    have u9 := (c112 h u8 ·)
    have u10 := yes (c798 h u8 u4 ·)
    have u11 := (c159 h · u6 u0 u9)
    have u12 := (c870 h · a0)
    have u13 := (c637 h · u7 u12)
    have u14 := yes (c636 h u13 ·)
    have u15 := yes (c145 h u14 ·)
    have u16 := (c793 h u14 ·)
    have u17 := yes (c154 h u15 u11 u12 ·)
    exact c795 h u17 u10 u16

theorem c872 : E m 1 2 4 → False :=
  by
    intro a0
    have u0 := yes (c871 h ·)
    exact c53 h a0 u0

theorem c873 : E m 1 3 4 → False :=
  by
    intro a0
    have u0 := yes (c871 h ·)
    exact c55 h a0 u0

theorem c874 : E m 1 4 5 → False :=
  by
    intro a0
    have u0 := yes (c871 h ·)
    exact c57 h a0 u0

theorem c875 : E m 1 4 7 → False :=
  by
    intro a0
    have u0 := yes (c871 h ·)
    exact c59 h u0 a0

theorem c876 : E m 1 5 6 → False :=
  by
    intro a0
    have u0 := yes (c871 h ·)
    exact c81 h u0 a0

theorem c877 : E m 1 6 7 → False :=
  by
    intro a0
    have u0 := yes (c871 h ·)
    exact c82 h u0 a0

theorem c878 : E m 1 6 8 → False :=
  by
    intro a0
    have u0 := yes (c871 h ·)
    exact c83 h u0 a0

theorem c879 : ¬ E m 1 5 7 → ¬ W m 352 1 7 → W m 320 1 6 → ¬ E m 1 5 8 → W m 96 1 5 → W m 352 1 5 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c876 h ·)
    have u1 := (c113 h a6 ·)
    have u2 := (c112 h a6 ·)
    have u3 := (c111 h a6 ·)
    have u4 := yes (c154 h a5 · u0 a0)
    have u5 := yes (c414 h a4 · u0 a0 a3)
    have u6 := yes (c159 h u4 · u3 u2)
    have u7 := yes (c419 h u5 · u3 u2 u1)
    have u8 := yes (c840 h · u6 a1 a2 u3)
    exact c420 h u8 u7

theorem c880 : E m 0 5 6 → ¬ E m 0 5 7 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c874 h ·)
    have u1 := (c36 h a0 ·)
    have u2 := yes (c145 h a0 ·)
    have u3 := yes (c402 h a0 ·)
    have u4 := (c839 h · u0 a0 a2)
    have u5 := yes (c614 h · u1)
    have u6 := (c149 h · a1 u1)
    have u7 := yes (c879 h · u6 u5 u4 u3 u2 a2)
    have u8 := (c61 h · u7)
    have u9 := (c64 h · u7)
    have u10 := (c67 h · u7)
    have u11 := (c71 h · u7)
    exact c835 h a0 a2 u0 u11 u10 u9 u8

theorem c881 : W m 96 1 5 → ¬ E m 0 4 6 → E m 2 6 7 → ¬ E m 0 6 7 → ¬ W m 48 2 5 → ¬ W m 96 3 6 → ¬ W m 48 3 6 → E m 1 5 7 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c878 h ·)
    have u1 := (c877 h ·)
    have u2 := yes (c871 h ·)
    have u3 := (c405 h · a0)
    have u4 := yes (c412 h a7 · a0)
    have u5 := yes (c291 h · a8 a9 u3)
    have u6 := (c418 h a2 a5 · u4)
    have u7 := (c293 h a7 a4 u5 ·)
    have u8 := yes (c294 h a7 · u5)
    have u9 := (c415 h · u6 u1 u0)
    have u10 := (c288 h · u7)
    have u11 := (c300 h a2 a6 · u8)
    have u12 := yes (c408 h u9 a3 ·)
    have u13 := (c292 h u2 u11 ·)
    have u14 := (c43 h · u12)
    have u15 := (c287 h · u13)
    exact c290 h u13 u15 a1 u10 u14

theorem c882 : ¬ E m 0 6 7 → ¬ E m 0 3 7 → ¬ E m 0 5 7 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c876 h ·)
    have u1 := (c877 h ·)
    have u2 := yes (c871 h ·)
    have u3 := (c111 h a3 ·)
    have u4 := (c880 h · a2 a3)
    have u5 := yes (c636 h · u4)
    have u6 := yes (c637 h u5 · u0)
    have u7 := yes (c638 h u6 · u3)
    have u8 := yes (c639 h u7 ·)
    have u9 := (c301 h u8 ·)
    have u10 := (c298 h a3 u9 ·)
    have u11 := (c139 h u8 ·)
    have u12 := (c617 h · u11)
    have u13 := yes (c592 h u8 ·)
    have u14 := (c421 h u8 ·)
    have u15 := yes (c401 h u8 ·)
    have u16 := (c302 h u8 ·)
    have u17 := yes (c255 h u8 ·)
    have u18 := (c112 h a3 ·)
    have u19 := yes (c838 h u4 a2 u18 · u0 u3)
    have u20 := (c97 h a3 ·)
    have u21 := yes (c614 h · a0)
    have u22 := yes (c615 h u21 · u1)
    have u23 := yes (c616 h u22 u12 ·)
    have u24 := (c115 h · u23)
    have u25 := (c116 h · u23)
    have u26 := (c117 h · u23)
    have u27 := (c119 h · u23)
    have u28 := yes (c398 h u23 u15 ·)
    have u29 := yes (c590 h u23 u13 ·)
    have u30 := yes (c250 h · u17 u24 u25 u26 u27 u20 u3)
    have u31 := (c815 h · u2 u30)
    have u32 := (c881 h · u31 u23 a0 u10 u14 u16 u19 u4 a2)
    have u33 := yes (c407 h u32 u4 a2 ·)
    have u34 := (c390 h u33 ·)
    have u35 := (c585 h u33 ·)
    have u36 := yes (c393 h u19 u28 u34 ·)
    have u37 := yes (c587 h u19 u29 u35 ·)
    have u38 := yes (c392 h u36 a1 · a2 a0)
    exact c584 h u38 u37

theorem c883 : E m 0 6 7 → ¬ E m 0 5 7 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c876 h ·)
    have u1 := yes (c871 h ·)
    have u2 := (c111 h a2 ·)
    have u3 := (c880 h · a1 a2)
    have u4 := yes (c636 h · u3)
    have u5 := yes (c637 h u4 · u0)
    have u6 := yes (c638 h u5 · u2)
    have u7 := yes (c639 h u6 ·)
    have u8 := yes (c721 h u7 ·)
    have u9 := (c112 h a2 ·)
    have u10 := yes (c838 h u3 a1 u9 · u0 u2)
    have u11 := (c707 h a0 ·)
    have u12 := (c708 h a0 ·)
    have u13 := (c712 h u1 · u11)
    have u14 := (c714 h u10 · u12)
    exact c717 h a2 u8 u13 u14

theorem c884 : ¬ E m 0 5 7 → E m 2 4 5 → False :=
  by
    intro a0 a1
    have u0 := (c876 h ·)
    have u1 := (c877 h ·)
    have u2 := yes (c871 h ·)
    have u3 := (c112 h a1 ·)
    have u4 := (c111 h a1 ·)
    have u5 := (c880 h · a0 a1)
    have u6 := yes (c636 h · u5)
    have u7 := yes (c838 h u5 a0 u3 · u0 u4)
    have u8 := yes (c637 h u6 · u0)
    have u9 := yes (c638 h u8 · u4)
    have u10 := yes (c639 h u9 ·)
    have u11 := (c139 h u10 ·)
    have u12 := (c329 h u10 ·)
    have u13 := (c756 h u10 ·)
    have u14 := (c617 h · u11)
    have u15 := (c753 h a1 u13 ·)
    have u16 := (c883 h · a0 a1)
    have u17 := yes (c614 h · u16)
    have u18 := yes (c882 h u16 · a0 a1)
    have u19 := yes (c615 h u17 · u1)
    have u20 := yes (c314 h u18 ·)
    have u21 := yes (c747 h u18 ·)
    have u22 := yes (c616 h u19 u14 ·)
    have u23 := yes (c321 h u7 · u20)
    have u24 := (c750 h u7 u15 · u21)
    have u25 := (c327 h u22 u12 · u23)
    have u26 := yes (c748 h u24 u5 a0 ·)
    have u27 := (c319 h u2 u25 ·)
    have u28 := (c44 h u26 ·)
    exact c316 h u27 u16 u28

theorem c885 : E m 1 7 8 → E m 2 4 5 → False :=
  by
    intro a0 a1
    have u0 := (c876 h ·)
    have u1 := (c877 h ·)
    have u2 := (c875 h ·)
    have u3 := yes (c884 h · a1)
    have u4 := (c597 h u3 ·)
    have u5 := (c598 h u3 ·)
    have u6 := (c111 h a1 ·)
    have u7 := (c23 h · u3)
    have u8 := yes (c636 h · u7)
    have u9 := yes (c637 h u8 · u0)
    have u10 := yes (c638 h u9 · u6)
    have u11 := yes (c639 h u10 ·)
    have u12 := yes (c613 h u11 ·)
    have u13 := (c40 h u3 ·)
    have u14 := yes (c614 h · u13)
    have u15 := yes (c615 h u14 · u1)
    have u16 := (c139 h u11 ·)
    have u17 := (c617 h · u16)
    have u18 := yes (c616 h u15 u17 ·)
    have u19 := yes (c609 h u18 u12 ·)
    have u20 := (c604 h · u19 u4 u5)
    have u21 := (c85 h · a0)
    have u22 := (c86 h · a0)
    have u23 := (c87 h · a0)
    exact c606 h u5 u19 u21 u22 u23 u2 u20 u1

theorem c886 : E m 2 4 5 → False :=
  by
    intro a0
    have u0 := (c876 h ·)
    have u1 := yes (c871 h ·)
    have u2 := (c878 h ·)
    have u3 := (c877 h ·)
    have u4 := (c97 h a0 ·)
    have u5 := (c111 h a0 ·)
    have u6 := yes (c884 h · a0)
    have u7 := (c21 h · u6)
    have u8 := (c23 h · u6)
    have u9 := (c39 h · u6)
    have u10 := (c40 h u6 ·)
    have u11 := yes (c289 h u6 ·)
    have u12 := yes (c404 h u6 ·)
    have u13 := yes (c636 h · u8)
    have u14 := yes (c614 h · u10)
    have u15 := yes (c637 h u13 · u0)
    have u16 := yes (c615 h u14 · u3)
    have u17 := yes (c638 h u15 · u5)
    have u18 := yes (c639 h u17 ·)
    have u19 := (c139 h u18 ·)
    have u20 := yes (c255 h u18 ·)
    have u21 := (c302 h u18 ·)
    have u22 := (c421 h u18 ·)
    have u23 := (c617 h · u19)
    have u24 := yes (c616 h u16 u23 ·)
    have u25 := (c115 h · u24)
    have u26 := (c116 h · u24)
    have u27 := (c117 h · u24)
    have u28 := (c119 h · u24)
    have u29 := yes (c250 h · u20 u25 u26 u27 u28 u4 u5)
    have u30 := (c815 h · u1 u29)
    have u31 := (c885 h · a0)
    have u32 := yes (c297 h u11 · u31)
    have u33 := yes (c416 h u12 · u31)
    have u34 := (c300 h u24 u21 · u32)
    have u35 := (c418 h u24 u22 · u33)
    have u36 := (c292 h u1 u34 ·)
    have u37 := (c415 h · u35 u3 u2)
    have u38 := yes (c290 h u36 u7 u30 u9 ·)
    have u39 := yes (c408 h u37 u10 ·)
    exact c43 h u38 u39

theorem c887 : ¬ E m 0 5 7 → ¬ E m 1 3 7 → W m 96 1 7 → ¬ E m 1 5 7 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c875 h ·)
    have u1 := (c877 h ·)
    have u2 := (c886 h ·)
    have u3 := (c874 h ·)
    have u4 := (c876 h ·)
    have u5 := yes (c871 h ·)
    have u6 := yes (c409 h a2 a0 ·)
    have u7 := (c31 h · u6)
    have u8 := (c34 h · u6)
    have u9 := (c36 h · u6)
    have u10 := (c211 h u6 ·)
    have u11 := (c331 h u6 ·)
    have u12 := (c728 h u6 ·)
    have u13 := (c465 h · u7 u8 u9)
    have u14 := (c368 h · u7 u8 u9)
    have u15 := (c738 h u12 · a1 u0 a3 u1)
    have u16 := (c811 h u5 u13 u11 u10 ·)
    have u17 := (c478 h · u16)
    have u18 := yes (c480 h u16 ·)
    have u19 := (c361 h · u17)
    have u20 := (c127 h u18 ·)
    have u21 := (c358 h · u19 u2)
    have u22 := yes (c389 h · u20 u17)
    have u23 := yes (c745 h · u20 u17)
    have u24 := (c355 h · u21 u3)
    have u25 := (c741 h · u23 u15)
    have u26 := (c347 h · u24)
    have u27 := yes (c838 h u9 a0 u25 a3 u4 ·)
    have u28 := (c366 h · u26)
    have u29 := yes (c380 h u27 u22 ·)
    exact c372 h u5 u29 u28 u14

theorem c888 : E m 0 5 7 → False :=
  by
    intro a0
    have u0 := (c876 h ·)
    have u1 := yes (c871 h ·)
    have u2 := (c886 h ·)
    have u3 := (c874 h ·)
    have u4 := (c18 h · a0)
    have u5 := (c23 h · a0)
    have u6 := (c37 h · a0)
    have u7 := (c40 h a0 ·)
    have u8 := (c173 h a0 ·)
    have u9 := (c481 h a0 ·)
    have u10 := (c530 h a0 ·)
    have u11 := (c562 h a0 ·)
    have u12 := yes (c636 h · u5)
    have u13 := yes (c265 h · u7)
    have u14 := (c489 h u9 · u3)
    have u15 := yes (c637 h u12 · u0)
    have u16 := yes (c271 h u1 · u13)
    have u17 := (c497 h u14 · u2)
    have u18 := (c498 h · u17)
    have u19 := (c500 h · u17)
    have u20 := yes (c501 h u17 ·)
    have u21 := (c639 h · u18)
    have u22 := (c276 h · u18 u19)
    have u23 := yes (c186 h u20 ·)
    have u24 := yes (c543 h u20 ·)
    have u25 := yes (c577 h u20 ·)
    have u26 := yes (c638 h u15 u21 ·)
    have u27 := (c273 h u26 u22 · u16)
    have u28 := yes (c182 h u26 u23 ·)
    have u29 := yes (c540 h u26 u24 ·)
    have u30 := yes (c571 h u26 u25 ·)
    have u31 := yes (c536 h u10 u29 · u3)
    have u32 := yes (c564 h u31 u30 · u11)
    have u33 := yes (c175 h u31 u28 · u8)
    have u34 := (c266 h u31 u27 ·)
    have u35 := (c560 h · u32)
    have u36 := (c171 h · u33)
    exact c264 h u34 u35 u4 u36 u6

theorem c889 : W m 96 1 7 → ¬ E m 1 5 7 → False :=
  by
    intro a0 a1
    have u0 := (c888 h ·)
    have u1 := yes (c871 h ·)
    have u2 := (c872 h ·)
    have u3 := yes (c409 h a0 u0 ·)
    have u4 := yes (c887 h u0 · a0 a1)
    have u5 := (c26 h · u3)
    have u6 := (c28 h · u3)
    have u7 := (c31 h · u3)
    have u8 := (c34 h · u3)
    have u9 := (c36 h · u3)
    have u10 := (c211 h u3 ·)
    have u11 := (c331 h u3 ·)
    have u12 := (c45 h · u4)
    have u13 := (c771 h · u5 u6 u7 u8 u9)
    have u14 := (c465 h · u7 u8 u9)
    have u15 := (c215 h u1 · u10)
    have u16 := (c334 h u1 · u11)
    have u17 := (c772 h u1 · u13)
    have u18 := (c811 h u1 u14 u11 u10 ·)
    have u19 := (c816 h · u16 u15)
    have u20 := (c478 h · u18)
    have u21 := yes (c480 h u18 ·)
    have u22 := (c630 h · u20)
    have u23 := (c126 h · u21)
    have u24 := yes (c228 h u21 ·)
    have u25 := yes (c345 h u21 ·)
    have u26 := (c458 h u21 ·)
    have u27 := (c611 h u21 ·)
    have u28 := yes (c782 h u21 ·)
    have u29 := (c507 h · u23)
    have u30 := yes (c226 h u15 u24 · u19)
    have u31 := (c90 h · u30)
    have u32 := yes (c339 h u30 u25 · u16)
    have u33 := (c607 h u30 u27 ·)
    have u34 := yes (c777 h u30 u28 · u17)
    have u35 := (c506 h · u29 u31)
    have u36 := (c810 h u12 u2 u22 u26 · u32)
    have u37 := (c770 h · u36)
    have u38 := yes (c775 h u37 u34 ·)
    have u39 := (c504 h u38 u35 ·)
    have u40 := (c601 h u38 u33 ·)
    have u41 := yes (c503 h u39 u36 ·)
    exact c593 h u41 u40

theorem c890 : ¬ E m 1 5 7 → False :=
  by
    intro a0
    have u0 := (c877 h ·)
    have u1 := (c888 h ·)
    have u2 := (c876 h ·)
    have u3 := (c886 h ·)
    have u4 := (c874 h ·)
    have u5 := (c889 h · a0)
    have u6 := (c406 h · u5)
    have u7 := yes (c614 h · u6)
    have u8 := (c149 h · u1 u6)
    have u9 := yes (c615 h u7 · u0)
    have u10 := (c822 h u0 a0 u8 u7 ·)
    have u11 := (c156 h u8 · a0 u0)
    have u12 := yes (c849 h u1 u3 a0 u6 u2 · u10)
    have u13 := (c134 h u12 ·)
    have u14 := yes (c286 h u12 ·)
    have u15 := (c310 h u12 ·)
    have u16 := yes (c479 h u12 ·)
    have u17 := yes (c168 h · u13)
    have u18 := (c639 h · u13)
    have u19 := (c309 h · u15 u10)
    have u20 := (c157 h · u17 u11)
    have u21 := (c638 h · u18 u10)
    have u22 := yes (c616 h u9 · u20)
    have u23 := (c637 h · u21 u2)
    have u24 := yes (c617 h u22 ·)
    have u25 := yes (c636 h u23 ·)
    have u26 := yes (c166 h u24 ·)
    have u27 := (c279 h u25 ·)
    have u28 := (c464 h u25 ·)
    have u29 := yes (c162 h u11 u26 · u20)
    have u30 := (c102 h · u29)
    have u31 := (c105 h · u29)
    have u32 := (c109 h · u29)
    have u33 := yes (c285 h · u14 u30 u31 u32 u3)
    have u34 := yes (c477 h · u16 u32 u3)
    have u35 := (c864 h · u33 u27 u19)
    exact c470 h u28 u34 u35 u4

theorem c891 : E m 1 0 5 → False :=
  by
    intro a0
    have u0 := yes (c890 h ·)
    exact c61 h a0 u0

theorem c892 : E m 1 1 5 → False :=
  by
    intro a0
    have u0 := yes (c890 h ·)
    exact c64 h a0 u0

theorem c893 : E m 1 2 5 → False :=
  by
    intro a0
    have u0 := yes (c890 h ·)
    exact c67 h a0 u0

theorem c894 : E m 1 3 5 → False :=
  by
    intro a0
    have u0 := yes (c890 h ·)
    exact c71 h a0 u0

theorem c895 : E m 3 3 5 → E m 2 5 6 → ¬ E m 3 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c886 h ·)
    have u1 := (c874 h ·)
    have u2 := (c873 h ·)
    have u3 := yes (c890 h ·)
    have u4 := yes (c871 h ·)
    have u5 := (c888 h ·)
    have u6 := (c361 h · a2)
    have u7 := (c358 h · u6 u0)
    have u8 := (c355 h · u7 u1)
    have u9 := (c347 h · u8)
    have u10 := yes (c632 h · u9)
    have u11 := yes (c633 h u10 · u2)
    have u12 := yes (c501 h · a2)
    have u13 := yes (c497 h · u12 u0)
    have u14 := yes (c487 h u3 u13 ·)
    have u15 := (c127 h · a0)
    have u16 := yes (c229 h a0 ·)
    have u17 := yes (c576 h a0 ·)
    have u18 := (c635 h · u15)
    have u19 := yes (c571 h a1 u17 ·)
    have u20 := yes (c634 h u11 u18 ·)
    have u21 := yes (c567 h u3 u19 ·)
    have u22 := yes (c220 h u20 u16 ·)
    have u23 := (c561 h · u21)
    have u24 := yes (c215 h u4 u22 ·)
    have u25 := yes (c483 h u14 u23 u5 ·)
    exact c211 h u25 u24

theorem c896 : E m 2 5 6 → ¬ E m 3 4 5 → False :=
  by
    intro a0 a1
    have u0 := (c886 h ·)
    have u1 := (c874 h ·)
    have u2 := (c894 h ·)
    have u3 := yes (c871 h ·)
    have u4 := (c361 h · a1)
    have u5 := (c358 h · u4 u0)
    have u6 := (c355 h · u5 u1)
    have u7 := (c347 h · u6)
    have u8 := (c366 h · u7)
    have u9 := yes (c678 h · a1)
    have u10 := yes (c674 h · u9 u0)
    have u11 := yes (c670 h · u10 u1)
    have u12 := (c662 h · u11)
    have u13 := (c108 h · a0)
    have u14 := (c895 h · a0 a1)
    have u15 := yes (c362 h · u14 a1)
    have u16 := yes (c389 h · u14 a1)
    have u17 := yes (c359 h · u15 u13 u0)
    have u18 := yes (c380 h a0 u16 ·)
    have u19 := yes (c356 h · u17 u2 u1)
    have u20 := yes (c372 h u3 u18 u8 ·)
    have u21 := (c348 h · u19)
    have u22 := yes (c351 h u19 · u21)
    have u23 := (c364 h · u20)
    have u24 := yes (c368 h u20 · u23 u12)
    exact c2 h u22 u24

theorem c897 : ¬ E m 3 4 5 → False :=
  by
    intro a0
    have u0 := (c874 h ·)
    have u1 := (c876 h ·)
    have u2 := yes (c871 h ·)
    have u3 := yes (c890 h ·)
    have u4 := (c886 h ·)
    have u5 := (c361 h · a0)
    have u6 := yes (c678 h · a0)
    have u7 := (c358 h · u5 u4)
    have u8 := yes (c674 h · u6 u4)
    have u9 := (c355 h · u7 u0)
    have u10 := yes (c670 h · u8 u0)
    have u11 := (c347 h · u9)
    have u12 := (c662 h · u10)
    have u13 := (c644 h · u11)
    have u14 := yes (c636 h · u12)
    have u15 := (c647 h u2 · u13)
    have u16 := yes (c637 h u14 · u1)
    have u17 := (c896 h · a0)
    have u18 := yes (c833 h u4 u3 · u1 a0 u17)
    have u19 := yes (c638 h u16 · u17)
    have u20 := (c643 h u18 ·)
    have u21 := (c728 h u18 ·)
    have u22 := yes (c639 h u19 ·)
    have u23 := (c648 h u2 · u13 u20)
    have u24 := (c733 h u3 · u21)
    have u25 := yes (c659 h u22 ·)
    have u26 := yes (c743 h u22 ·)
    have u27 := (c654 h · u25 u15 u23)
    have u28 := yes (c657 h u23 u25 · u27 u17)
    have u29 := yes (c742 h u24 u26 · u4)
    exact c93 h u29 u28

theorem c898 : E m 3 3 4 → False :=
  by
    intro a0
    have u0 := yes (c897 h ·)
    exact c129 h a0 u0

theorem c899 : E m 3 5 6 → False :=
  by
    intro a0
    have u0 := yes (c897 h ·)
    exact c134 h u0 a0

theorem c900 : ¬ W m 370 3 5 → False :=
  by
    intro a0
    have u0 := yes (c897 h ·)
    exact c186 h u0 a0

theorem c901 : ¬ W m 380 3 5 → False :=
  by
    intro a0
    have u0 := yes (c897 h ·)
    exact c230 h u0 a0

theorem c902 : W m 386 3 5 → False :=
  by
    intro a0
    have u0 := yes (c897 h ·)
    exact c310 h u0 a0

theorem c903 : ¬ W m 458 3 5 → False :=
  by
    intro a0
    have u0 := yes (c897 h ·)
    exact c450 h u0 a0

theorem c904 : ¬ W m 440 3 5 → False :=
  by
    intro a0
    have u0 := yes (c897 h ·)
    exact c479 h u0 a0

theorem c905 : ¬ W m 366 3 5 → False :=
  by
    intro a0
    have u0 := yes (c897 h ·)
    exact c577 h u0 a0

theorem c906 : ¬ W m 314 3 5 → False :=
  by
    intro a0
    have u0 := yes (c897 h ·)
    exact c802 h u0 a0

theorem c907 : W m 488 3 3 → False :=
  by
    intro a0
    have u0 := (c898 h ·)
    exact c635 h a0 u0

theorem c908 : W m 416 3 5 → False :=
  by
    intro a0
    have u0 := (c899 h ·)
    exact c639 h a0 u0

theorem c909 : ¬ E m 2 5 6 → False :=
  by
    intro a0
    have u0 := (c908 h ·)
    have u1 := (c902 h ·)
    have u2 := (c876 h ·)
    have u3 := (c891 h ·)
    have u4 := (c892 h ·)
    have u5 := (c893 h ·)
    have u6 := (c874 h ·)
    have u7 := (c894 h ·)
    have u8 := yes (c904 h ·)
    have u9 := (c886 h ·)
    have u10 := yes (c903 h ·)
    have u11 := (c907 h ·)
    have u12 := (c873 h ·)
    have u13 := (c638 h · u0 a0)
    have u14 := (c309 h · u1 a0)
    have u15 := (c637 h · u13 u2)
    have u16 := (c308 h · u14 u2)
    have u17 := yes (c636 h u15 ·)
    have u18 := (c305 h · u16)
    have u19 := (c15 h · u17)
    have u20 := (c17 h · u17)
    have u21 := (c20 h · u17)
    have u22 := (c464 h u17 ·)
    have u23 := (c546 h u17 ·)
    have u24 := (c769 h u17 ·)
    have u25 := (c444 h · u18 u19 u20 u21)
    have u26 := (c470 h u22 · u7 u6)
    have u27 := (c547 h u23 · u3 u4 u5 u7 u6)
    have u28 := (c776 h u24 · u4 u5 u7 u6)
    have u29 := (c447 h u25 · u4 u5 u7 u6)
    have u30 := yes (c477 h u26 u8 · u9)
    have u31 := (c548 h u30 · u27)
    have u32 := (c778 h u30 · u28)
    have u33 := (c91 h · u30)
    have u34 := (c92 h · u30)
    have u35 := yes (c448 h u30 u10 · u29)
    have u36 := (c549 h · u31)
    have u37 := yes (c783 h u32 · u36)
    have u38 := (c634 h · u11 u34)
    have u39 := yes (c144 h · u36)
    have u40 := yes (c781 h u37 · u32)
    have u41 := (c633 h · u38 u12)
    have u42 := yes (c143 h · u39 u33)
    have u43 := yes (c780 h · u40)
    have u44 := yes (c632 h u41 ·)
    have u45 := yes (c774 h · u43)
    have u46 := (c141 h u44 ·)
    have u47 := (c441 h u44 ·)
    have u48 := (c768 h · u45)
    have u49 := yes (c142 h u46 u42 ·)
    have u50 := yes (c445 h u49 u35 · u47)
    exact c442 h u50 u48

theorem c910 : ¬ W m 370 2 5 → False :=
  by
    intro a0
    have u0 := yes (c909 h ·)
    have u1 := yes (c900 h ·)
    exact c182 h u0 u1 a0

theorem c911 : ¬ W m 380 2 5 → False :=
  by
    intro a0
    have u0 := yes (c909 h ·)
    have u1 := yes (c901 h ·)
    exact c225 h u0 u1 a0

theorem c912 : ¬ W m 366 2 5 → False :=
  by
    intro a0
    have u0 := yes (c909 h ·)
    have u1 := yes (c905 h ·)
    exact c571 h u0 u1 a0

theorem c913 : ¬ W m 314 2 5 → False :=
  by
    intro a0
    have u0 := yes (c909 h ·)
    have u1 := yes (c906 h ·)
    exact c800 h u0 u1 a0

theorem c914 : ¬ W m 370 1 7 → False :=
  by
    intro a0
    have u0 := yes (c910 h ·)
    have u1 := yes (c890 h ·)
    exact c179 h u1 u0 a0

theorem c915 : ¬ W m 380 1 7 → False :=
  by
    intro a0
    have u0 := yes (c911 h ·)
    have u1 := yes (c890 h ·)
    exact c218 h u1 u0 a0

theorem c916 : ¬ W m 366 1 7 → False :=
  by
    intro a0
    have u0 := yes (c912 h ·)
    have u1 := yes (c890 h ·)
    exact c567 h u1 u0 a0

theorem c917 : ¬ W m 314 1 7 → False :=
  by
    intro a0
    have u0 := yes (c913 h ·)
    have u1 := yes (c890 h ·)
    exact c796 h u1 u0 a0

theorem c918 : E m 0 2 7 → False :=
  by
    intro a0
    have u0 := yes (c914 h ·)
    exact c169 h a0 u0

theorem c919 : E m 0 3 7 → False :=
  by
    intro a0
    have u0 := yes (c914 h ·)
    exact c172 h a0 u0

theorem c920 : E m 0 4 7 → False :=
  by
    intro a0
    have u0 := yes (c916 h ·)
    exact c561 h a0 u0

theorem c921 : E m 0 6 7 → False :=
  by
    intro a0
    have u0 := yes (c917 h ·)
    exact c794 h a0 u0

theorem c922 : False :=
  by
    have u0 := (c918 h ·)
    have u1 := (c920 h ·)
    have u2 := (c921 h ·)
    have u3 := (c919 h ·)
    have u4 := (c888 h ·)
    have u5 := yes (c915 h ·)
    exact c212 h u5 u0 u3 u1 u4 u2

end DepthNineCase17

theorem Bounds.d9_prefix_17 : Bounds.d9_prefix_17.Statement := fun _ => DepthNineCase17.c922
