import Bounds.DepthNineStatements
open NinePrefix
namespace DepthNineCase03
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

private theorem finalYes {m : Layers} (h : (CompletesAt 3) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 3 x = r) (hi : i < 9) (one : outputOne x i) : W m r 4 i := by
  subst r
  exact (h x hx i hi).mpr one

private theorem finalNo {m : Layers} (h : (CompletesAt 3) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 3 x = r) (hi : i < 9) (zero : ¬ outputOne x i) : ¬ W m r 4 i := by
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
private theorem f0 (h : (CompletesAt 3) m) : ¬ W m 108 4 4 :=
  finalNo h (x := 108) (by decide) (by decide) (by decide) (by decide)

private theorem f1 (h : (CompletesAt 3) m) : W m 108 4 5 :=
  finalYes h (x := 108) (by decide) (by decide) (by decide) (by decide)

private theorem f2 (h : (CompletesAt 3) m) : W m 108 4 6 :=
  finalYes h (x := 108) (by decide) (by decide) (by decide) (by decide)

private theorem f3 (h : (CompletesAt 3) m) : ¬ W m 453 4 3 :=
  finalNo h (x := 327) (by decide) (by decide) (by decide) (by decide)

private theorem f4 (h : (CompletesAt 3) m) : ¬ W m 385 4 5 :=
  finalNo h (x := 259) (by decide) (by decide) (by decide) (by decide)

private theorem f5 (h : (CompletesAt 3) m) : W m 385 4 6 :=
  finalYes h (x := 259) (by decide) (by decide) (by decide) (by decide)

private theorem f6 (h : (CompletesAt 3) m) : W m 495 4 1 :=
  finalYes h (x := 495) (by decide) (by decide) (by decide) (by decide)

private theorem f7 (h : (CompletesAt 3) m) : W m 495 4 2 :=
  finalYes h (x := 495) (by decide) (by decide) (by decide) (by decide)

private theorem f8 (h : (CompletesAt 3) m) : W m 487 4 2 :=
  finalYes h (x := 463) (by decide) (by decide) (by decide) (by decide)

private theorem f9 (h : (CompletesAt 3) m) : W m 487 4 3 :=
  finalYes h (x := 463) (by decide) (by decide) (by decide) (by decide)

private theorem f10 (h : (CompletesAt 3) m) : W m 485 4 3 :=
  finalYes h (x := 335) (by decide) (by decide) (by decide) (by decide)

private theorem f11 (h : (CompletesAt 3) m) : ¬ W m 360 4 4 :=
  finalNo h (x := 45) (by decide) (by decide) (by decide) (by decide)

private theorem f12 (h : (CompletesAt 3) m) : W m 360 4 5 :=
  finalYes h (x := 45) (by decide) (by decide) (by decide) (by decide)

private theorem f13 (h : (CompletesAt 3) m) : W m 505 4 2 :=
  finalYes h (x := 319) (by decide) (by decide) (by decide) (by decide)

private theorem f14 (h : (CompletesAt 3) m) : W m 489 4 3 :=
  finalYes h (x := 303) (by decide) (by decide) (by decide) (by decide)

private theorem f15 (h : (CompletesAt 3) m) : ¬ W m 369 4 3 :=
  finalNo h (x := 285) (by decide) (by decide) (by decide) (by decide)

private theorem f16 (h : (CompletesAt 3) m) : W m 369 4 4 :=
  finalYes h (x := 285) (by decide) (by decide) (by decide) (by decide)

private theorem f17 (h : (CompletesAt 3) m) : ¬ W m 304 4 5 :=
  finalNo h (x := 25) (by decide) (by decide) (by decide) (by decide)

private theorem f18 (h : (CompletesAt 3) m) : W m 304 4 6 :=
  finalYes h (x := 25) (by decide) (by decide) (by decide) (by decide)

private theorem f19 (h : (CompletesAt 3) m) : ¬ W m 326 4 4 :=
  finalNo h (x := 198) (by decide) (by decide) (by decide) (by decide)

private theorem f20 (h : (CompletesAt 3) m) : W m 436 4 4 :=
  finalYes h (x := 155) (by decide) (by decide) (by decide) (by decide)

private theorem f21 (h : (CompletesAt 3) m) : W m 493 4 2 :=
  finalYes h (x := 367) (by decide) (by decide) (by decide) (by decide)

private theorem f22 (h : (CompletesAt 3) m) : ¬ W m 492 4 2 :=
  finalNo h (x := 111) (by decide) (by decide) (by decide) (by decide)

private theorem f23 (h : (CompletesAt 3) m) : W m 492 4 3 :=
  finalYes h (x := 111) (by decide) (by decide) (by decide) (by decide)

private theorem f24 (h : (CompletesAt 3) m) : ¬ W m 305 4 4 :=
  finalNo h (x := 281) (by decide) (by decide) (by decide) (by decide)

private theorem f25 (h : (CompletesAt 3) m) : ¬ W m 48 4 6 :=
  finalNo h (x := 24) (by decide) (by decide) (by decide) (by decide)

private theorem f26 (h : (CompletesAt 3) m) : W m 361 4 4 :=
  finalYes h (x := 301) (by decide) (by decide) (by decide) (by decide)

private theorem f27 (h : (CompletesAt 3) m) : W m 455 4 3 :=
  finalYes h (x := 455) (by decide) (by decide) (by decide) (by decide)

private theorem f28 (h : (CompletesAt 3) m) : ¬ W m 104 4 5 :=
  finalNo h (x := 44) (by decide) (by decide) (by decide) (by decide)

private theorem f29 (h : (CompletesAt 3) m) : ¬ W m 454 4 3 :=
  finalNo h (x := 199) (by decide) (by decide) (by decide) (by decide)

private theorem f30 (h : (CompletesAt 3) m) : ¬ W m 388 4 4 :=
  finalNo h (x := 131) (by decide) (by decide) (by decide) (by decide)

private theorem f31 (h : (CompletesAt 3) m) : ¬ W m 388 4 5 :=
  finalNo h (x := 131) (by decide) (by decide) (by decide) (by decide)

private theorem f32 (h : (CompletesAt 3) m) : W m 380 4 3 :=
  finalYes h (x := 125) (by decide) (by decide) (by decide) (by decide)

private theorem f33 (h : (CompletesAt 3) m) : W m 380 4 4 :=
  finalYes h (x := 125) (by decide) (by decide) (by decide) (by decide)

private theorem f34 (h : (CompletesAt 3) m) : ¬ W m 452 4 4 :=
  finalNo h (x := 71) (by decide) (by decide) (by decide) (by decide)

private theorem f35 (h : (CompletesAt 3) m) : W m 502 4 2 :=
  finalYes h (x := 223) (by decide) (by decide) (by decide) (by decide)

private theorem f36 (h : (CompletesAt 3) m) : ¬ W m 488 4 3 :=
  finalNo h (x := 47) (by decide) (by decide) (by decide) (by decide)

private theorem f37 (h : (CompletesAt 3) m) : ¬ W m 449 4 4 :=
  finalNo h (x := 263) (by decide) (by decide) (by decide) (by decide)

private theorem f38 (h : (CompletesAt 3) m) : W m 437 4 3 :=
  finalYes h (x := 411) (by decide) (by decide) (by decide) (by decide)

private theorem f39 (h : (CompletesAt 3) m) : W m 382 4 2 :=
  finalYes h (x := 254) (by decide) (by decide) (by decide) (by decide)

private theorem f40 (h : (CompletesAt 3) m) : W m 486 4 3 :=
  finalYes h (x := 207) (by decide) (by decide) (by decide) (by decide)

private theorem f41 (h : (CompletesAt 3) m) : ¬ W m 481 4 3 :=
  finalNo h (x := 271) (by decide) (by decide) (by decide) (by decide)

private theorem f42 (h : (CompletesAt 3) m) : W m 481 4 4 :=
  finalYes h (x := 271) (by decide) (by decide) (by decide) (by decide)

private theorem f43 (h : (CompletesAt 3) m) : ¬ W m 120 4 4 :=
  finalNo h (x := 60) (by decide) (by decide) (by decide) (by decide)

private theorem f44 (h : (CompletesAt 3) m) : ¬ W m 120 4 3 :=
  finalNo h (x := 60) (by decide) (by decide) (by decide) (by decide)

private theorem f45 (h : (CompletesAt 3) m) : ¬ W m 420 4 4 :=
  finalNo h (x := 139) (by decide) (by decide) (by decide) (by decide)

private theorem f46 (h : (CompletesAt 3) m) : W m 420 4 5 :=
  finalYes h (x := 139) (by decide) (by decide) (by decide) (by decide)

private theorem f47 (h : (CompletesAt 3) m) : ¬ W m 292 4 5 :=
  finalNo h (x := 138) (by decide) (by decide) (by decide) (by decide)

private theorem f48 (h : (CompletesAt 3) m) : ¬ W m 260 4 6 :=
  finalNo h (x := 130) (by decide) (by decide) (by decide) (by decide)

private theorem f49 (h : (CompletesAt 3) m) : ¬ W m 124 4 3 :=
  finalNo h (x := 124) (by decide) (by decide) (by decide) (by decide)

private theorem f50 (h : (CompletesAt 3) m) : ¬ W m 364 4 3 :=
  finalNo h (x := 109) (by decide) (by decide) (by decide) (by decide)

private theorem f51 (h : (CompletesAt 3) m) : W m 364 4 4 :=
  finalYes h (x := 109) (by decide) (by decide) (by decide) (by decide)

private theorem f52 (h : (CompletesAt 3) m) : ¬ W m 324 4 5 :=
  finalNo h (x := 69) (by decide) (by decide) (by decide) (by decide)

private theorem f53 (h : (CompletesAt 3) m) : W m 432 4 5 :=
  finalYes h (x := 27) (by decide) (by decide) (by decide) (by decide)

private theorem f54 (h : (CompletesAt 3) m) : ¬ W m 432 4 4 :=
  finalNo h (x := 27) (by decide) (by decide) (by decide) (by decide)

private theorem f55 (h : (CompletesAt 3) m) : ¬ W m 484 4 3 :=
  finalNo h (x := 79) (by decide) (by decide) (by decide) (by decide)

private theorem f56 (h : (CompletesAt 3) m) : W m 484 4 4 :=
  finalYes h (x := 79) (by decide) (by decide) (by decide) (by decide)

private theorem f57 (h : (CompletesAt 3) m) : ¬ W m 353 4 4 :=
  finalNo h (x := 269) (by decide) (by decide) (by decide) (by decide)

private theorem f58 (h : (CompletesAt 3) m) : W m 494 4 2 :=
  finalYes h (x := 239) (by decide) (by decide) (by decide) (by decide)

private theorem f59 (h : (CompletesAt 3) m) : ¬ W m 500 4 2 :=
  finalNo h (x := 95) (by decide) (by decide) (by decide) (by decide)

private theorem f60 (h : (CompletesAt 3) m) : W m 365 4 3 :=
  finalYes h (x := 365) (by decide) (by decide) (by decide) (by decide)

private theorem f61 (h : (CompletesAt 3) m) : ¬ W m 257 4 6 :=
  finalNo h (x := 257) (by decide) (by decide) (by decide) (by decide)

private theorem b0 {t : Nat} (lim : 2 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b1 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 8) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) (a8 : ¬ E m t 4 8) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  have h8 : m.partner t 4 ≠ 8 := fun v => a8 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b2 {t : Nat} (lim : 2 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a2 : ¬ E m t 2 6) (a3 : ¬ E m t 3 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h2 : m.partner t 6 ≠ 2 := fun v => a2 ((show E m t 6 2 from (edge m (by decide : 6 < 9)).mpr v))
  have h3 : m.partner t 6 ≠ 3 := fun v => a3 ((show E m t 6 3 from (edge m (by decide : 6 < 9)).mpr v))
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b3 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 5) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b4 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 6) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b5 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 6) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b6 {t : Nat} (lim : 0 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a0 : ¬ E m t 0 6) (a1 : ¬ E m t 1 6) (a2 : ¬ E m t 2 6) (a3 : ¬ E m t 3 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h0 : m.partner t 6 ≠ 0 := fun v => a0 ((show E m t 6 0 from (edge m (by decide : 6 < 9)).mpr v))
  have h1 : m.partner t 6 ≠ 1 := fun v => a1 ((show E m t 6 1 from (edge m (by decide : 6 < 9)).mpr v))
  have h2 : m.partner t 6 ≠ 2 := fun v => a2 ((show E m t 6 2 from (edge m (by decide : 6 < 9)).mpr v))
  have h3 : m.partner t 6 ≠ 3 := fun v => a3 ((show E m t 6 3 from (edge m (by decide : 6 < 9)).mpr v))
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b7 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 6) (a6 : ¬ E m t 5 6) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b8 {t : Nat} (lim : 0 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a0 : ¬ E m t 0 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h0 : m.partner t 4 ≠ 0 := fun v => a0 ((show E m t 4 0 from (edge m (by decide : 4 < 9)).mpr v))
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b9 {t : Nat} (lim : 0 ≤ m.partner t 1 ∧ m.partner t 1 < 1) (a0 : ¬ E m t 0 1) : False := by
  have h0 : m.partner t 1 ≠ 0 := fun v => a0 ((show E m t 1 0 from (edge m (by decide : 1 < 9)).mpr v))
  omega

private theorem b10 {t : Nat} (lim : 0 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a0 : ¬ E m t 0 2) (a1 : ¬ E m t 1 2) : False := by
  have h0 : m.partner t 2 ≠ 0 := fun v => a0 ((show E m t 2 0 from (edge m (by decide : 2 < 9)).mpr v))
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b11 {t : Nat} (lim : 0 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a0 : ¬ E m t 0 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h0 : m.partner t 3 ≠ 0 := fun v => a0 ((show E m t 3 0 from (edge m (by decide : 3 < 9)).mpr v))
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b12 {t : Nat} (lim : 3 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a3 : ¬ E m t 3 4) : False := by
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b13 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 7) (a6 : ¬ E m t 5 6) (a7 : ¬ E m t 5 7) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  have h7 : m.partner t 5 ≠ 7 := fun v => a7 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b14 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 7) (a7 : ¬ E m t 6 7) : False := by
  have h7 : m.partner t 6 ≠ 7 := fun v => a7 ((edge m (by decide : 6 < 9)).mpr v)
  omega

private theorem b15 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 7) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b16 {t : Nat} (lim : 3 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b17 {t : Nat} (lim : 4 ≤ m.partner t 7 ∧ m.partner t 7 < 7) (a4 : ¬ E m t 4 7) (a5 : ¬ E m t 5 7) (a6 : ¬ E m t 6 7) : False := by
  have h4 : m.partner t 7 ≠ 4 := fun v => a4 ((show E m t 7 4 from (edge m (by decide : 7 < 9)).mpr v))
  have h5 : m.partner t 7 ≠ 5 := fun v => a5 ((show E m t 7 5 from (edge m (by decide : 7 < 9)).mpr v))
  have h6 : m.partner t 7 ≠ 6 := fun v => a6 ((show E m t 7 6 from (edge m (by decide : 7 < 9)).mpr v))
  omega

private theorem b18 {t : Nat} (lim : 2 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a2 : ¬ E m t 2 3) : False := by
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b19 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 4) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b20 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 4) (a4 : ¬ E m t 3 4) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b21 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 4) : False := by
  omega

private theorem b22 {t : Nat} (lim : 0 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a0 : ¬ E m t 0 5) (a1 : ¬ E m t 1 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h0 : m.partner t 5 ≠ 0 := fun v => a0 ((show E m t 5 0 from (edge m (by decide : 5 < 9)).mpr v))
  have h1 : m.partner t 5 ≠ 1 := fun v => a1 ((show E m t 5 1 from (edge m (by decide : 5 < 9)).mpr v))
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b23 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 8) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) (a7 : ¬ E m t 3 7) (a8 : ¬ E m t 3 8) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  have h7 : m.partner t 3 ≠ 7 := fun v => a7 ((edge m (by decide : 3 < 9)).mpr v)
  have h8 : m.partner t 3 ≠ 8 := fun v => a8 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b24 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 5) (a5 : ¬ E m t 4 5) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b25 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 6) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) (a6 : ¬ E m t 2 6) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  have h6 : m.partner t 2 ≠ 6 := fun v => a6 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b26 {t : Nat} (lim : 2 ≤ m.partner t 7 ∧ m.partner t 7 < 7) (a2 : ¬ E m t 2 7) (a3 : ¬ E m t 3 7) (a4 : ¬ E m t 4 7) (a5 : ¬ E m t 5 7) (a6 : ¬ E m t 6 7) : False := by
  have h2 : m.partner t 7 ≠ 2 := fun v => a2 ((show E m t 7 2 from (edge m (by decide : 7 < 9)).mpr v))
  have h3 : m.partner t 7 ≠ 3 := fun v => a3 ((show E m t 7 3 from (edge m (by decide : 7 < 9)).mpr v))
  have h4 : m.partner t 7 ≠ 4 := fun v => a4 ((show E m t 7 4 from (edge m (by decide : 7 < 9)).mpr v))
  have h5 : m.partner t 7 ≠ 5 := fun v => a5 ((show E m t 7 5 from (edge m (by decide : 7 < 9)).mpr v))
  have h6 : m.partner t 7 ≠ 6 := fun v => a6 ((show E m t 7 6 from (edge m (by decide : 7 < 9)).mpr v))
  omega

private theorem b27 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 5) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b28 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 5) : False := by
  omega

private theorem b29 {t : Nat} (lim : 1 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b30 {t : Nat} (lim : 1 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a1 : ¬ E m t 1 2) : False := by
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b31 {t : Nat} (lim : 1 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b32 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 6) : False := by
  omega

private theorem b33 {t : Nat} (lim : 2 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b34 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 7) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) (a6 : ¬ E m t 2 6) (a7 : ¬ E m t 2 7) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  have h6 : m.partner t 2 ≠ 6 := fun v => a6 ((edge m (by decide : 2 < 9)).mpr v)
  have h7 : m.partner t 2 ≠ 7 := fun v => a7 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b35 {t : Nat} (lim : 4 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b36 {t : Nat} (lim : 4 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a4 : ¬ E m t 4 5) : False := by
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b37 {t : Nat} (lim : 4 ≤ m.partner t 4 ∧ m.partner t 4 < 4) : False := by
  omega

private theorem b38 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 3) (a3 : ¬ E m t 2 3) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  omega

variable (h : (CompletesAt 3) m)
include h

theorem c0 : E m 0 1 3 → E m 0 1 4 → False :=
  fun a0 a1 => X 1 3 4 0 lt19 (by decide) a0 a1

theorem c1 : E m 0 2 3 → E m 0 2 4 → False :=
  fun a0 a1 => X 2 3 4 0 lt29 (by decide) a0 a1

theorem c2 : E m 0 2 3 → E m 0 2 7 → False :=
  fun a0 a1 => X 2 3 7 0 lt29 (by decide) a0 a1

theorem c3 : E m 0 2 4 → E m 0 2 5 → False :=
  fun a0 a1 => X 2 4 5 0 lt29 (by decide) a0 a1

theorem c4 : E m 0 2 4 → E m 0 2 6 → False :=
  fun a0 a1 => X 2 4 6 0 lt29 (by decide) a0 a1

theorem c5 : E m 0 1 3 → E m 0 3 4 → False :=
  fun a0 a1 => X 3 1 4 0 lt39 (by decide) a0 a1

theorem c6 : E m 0 1 3 → E m 0 3 7 → False :=
  fun a0 a1 => X 3 1 7 0 lt39 (by decide) a0 a1

theorem c7 : E m 0 1 3 → E m 0 3 8 → False :=
  fun a0 a1 => X 3 1 8 0 lt39 (by decide) a0 a1

theorem c8 : E m 0 2 3 → E m 0 3 4 → False :=
  fun a0 a1 => X 3 2 4 0 lt39 (by decide) a0 a1

theorem c9 : E m 0 2 3 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 2 5 0 lt39 (by decide) a0 a1

theorem c10 : E m 0 2 3 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 2 6 0 lt39 (by decide) a0 a1

theorem c11 : E m 0 2 3 → E m 0 3 7 → False :=
  fun a0 a1 => X 3 2 7 0 lt39 (by decide) a0 a1

theorem c12 : E m 0 2 3 → E m 0 3 8 → False :=
  fun a0 a1 => X 3 2 8 0 lt39 (by decide) a0 a1

theorem c13 : E m 0 0 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 0 6 0 lt49 (by decide) a0 a1

theorem c14 : E m 0 1 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 1 5 0 lt49 (by decide) a0 a1

theorem c15 : E m 0 1 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 1 6 0 lt49 (by decide) a0 a1

theorem c16 : E m 0 1 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 1 7 0 lt49 (by decide) a0 a1

theorem c17 : E m 0 1 4 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 1 8 0 lt49 (by decide) a0 a1

theorem c18 : E m 0 2 4 → E m 0 3 4 → False :=
  fun a0 a1 => X 4 2 3 0 lt49 (by decide) a0 a1

theorem c19 : E m 0 2 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 2 5 0 lt49 (by decide) a0 a1

theorem c20 : E m 0 2 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 2 6 0 lt49 (by decide) a0 a1

theorem c21 : E m 0 2 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 2 7 0 lt49 (by decide) a0 a1

theorem c22 : E m 0 2 4 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 2 8 0 lt49 (by decide) a0 a1

theorem c23 : E m 0 3 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 3 5 0 lt49 (by decide) a0 a1

theorem c24 : E m 0 3 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 3 6 0 lt49 (by decide) a0 a1

theorem c25 : E m 0 3 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 3 7 0 lt49 (by decide) a0 a1

theorem c26 : E m 0 3 4 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 3 8 0 lt49 (by decide) a0 a1

theorem c27 : E m 0 0 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 0 6 0 lt59 (by decide) a0 a1

theorem c28 : E m 0 1 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 1 6 0 lt59 (by decide) a0 a1

theorem c29 : E m 0 3 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 3 6 0 lt59 (by decide) a0 a1

theorem c30 : E m 0 4 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 4 6 0 lt59 (by decide) a0 a1

theorem c31 : E m 0 3 6 → E m 0 4 6 → False :=
  fun a0 a1 => X 6 3 4 0 lt69 (by decide) a0 a1

theorem c32 : E m 0 4 6 → E m 0 5 6 → False :=
  fun a0 a1 => X 6 4 5 0 lt69 (by decide) a0 a1

theorem c33 : E m 0 3 7 → E m 0 4 7 → False :=
  fun a0 a1 => X 7 3 4 0 lt79 (by decide) a0 a1

theorem c34 : E m 0 4 7 → E m 0 5 7 → False :=
  fun a0 a1 => X 7 4 5 0 lt79 (by decide) a0 a1

theorem c35 : E m 0 4 7 → E m 0 6 7 → False :=
  fun a0 a1 => X 7 4 6 0 lt79 (by decide) a0 a1

theorem c36 : E m 1 0 2 → E m 1 2 5 → False :=
  fun a0 a1 => X 2 0 5 1 lt29 (by decide) a0 a1

theorem c37 : E m 1 1 2 → E m 1 2 4 → False :=
  fun a0 a1 => X 2 1 4 1 lt29 (by decide) a0 a1

theorem c38 : E m 1 1 2 → E m 1 2 5 → False :=
  fun a0 a1 => X 2 1 5 1 lt29 (by decide) a0 a1

theorem c39 : E m 1 2 3 → E m 1 2 4 → False :=
  fun a0 a1 => X 2 3 4 1 lt29 (by decide) a0 a1

theorem c40 : E m 1 2 4 → E m 1 2 6 → False :=
  fun a0 a1 => X 2 4 6 1 lt29 (by decide) a0 a1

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

theorem c48 : E m 1 3 5 → E m 1 3 6 → False :=
  fun a0 a1 => X 3 5 6 1 lt39 (by decide) a0 a1

theorem c49 : E m 1 0 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 0 5 1 lt49 (by decide) a0 a1

theorem c50 : E m 1 0 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 0 6 1 lt49 (by decide) a0 a1

theorem c51 : E m 1 0 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 0 7 1 lt49 (by decide) a0 a1

theorem c52 : E m 1 0 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 0 8 1 lt49 (by decide) a0 a1

theorem c53 : E m 1 1 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 1 5 1 lt49 (by decide) a0 a1

theorem c54 : E m 1 1 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 1 6 1 lt49 (by decide) a0 a1

theorem c55 : E m 1 1 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 1 7 1 lt49 (by decide) a0 a1

theorem c56 : E m 1 1 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 1 8 1 lt49 (by decide) a0 a1

theorem c57 : E m 1 2 4 → E m 1 3 4 → False :=
  fun a0 a1 => X 4 2 3 1 lt49 (by decide) a0 a1

theorem c58 : E m 1 2 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 2 5 1 lt49 (by decide) a0 a1

theorem c59 : E m 1 2 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 2 6 1 lt49 (by decide) a0 a1

theorem c60 : E m 1 2 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 2 7 1 lt49 (by decide) a0 a1

theorem c61 : E m 1 2 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 2 8 1 lt49 (by decide) a0 a1

theorem c62 : E m 1 3 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 3 5 1 lt49 (by decide) a0 a1

theorem c63 : E m 1 3 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 3 6 1 lt49 (by decide) a0 a1

theorem c64 : E m 1 3 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 3 7 1 lt49 (by decide) a0 a1

theorem c65 : E m 1 3 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 3 8 1 lt49 (by decide) a0 a1

theorem c66 : E m 1 4 5 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 5 6 1 lt49 (by decide) a0 a1

theorem c67 : E m 1 3 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 3 6 1 lt59 (by decide) a0 a1

theorem c68 : E m 1 4 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 4 6 1 lt59 (by decide) a0 a1

theorem c69 : E m 1 0 6 → E m 1 6 7 → False :=
  fun a0 a1 => X 6 0 7 1 lt69 (by decide) a0 a1

theorem c70 : E m 1 1 6 → E m 1 6 7 → False :=
  fun a0 a1 => X 6 1 7 1 lt69 (by decide) a0 a1

theorem c71 : E m 1 3 6 → E m 1 4 6 → False :=
  fun a0 a1 => X 6 3 4 1 lt69 (by decide) a0 a1

theorem c72 : E m 1 4 6 → E m 1 5 6 → False :=
  fun a0 a1 => X 6 4 5 1 lt69 (by decide) a0 a1

theorem c73 : E m 2 1 2 → E m 2 1 3 → False :=
  fun a0 a1 => X 1 2 3 2 lt19 (by decide) a0 a1

theorem c74 : E m 2 0 2 → E m 2 2 4 → False :=
  fun a0 a1 => X 2 0 4 2 lt29 (by decide) a0 a1

theorem c75 : E m 2 0 2 → E m 2 2 5 → False :=
  fun a0 a1 => X 2 0 5 2 lt29 (by decide) a0 a1

theorem c76 : E m 2 0 2 → E m 2 2 6 → False :=
  fun a0 a1 => X 2 0 6 2 lt29 (by decide) a0 a1

theorem c77 : E m 2 0 2 → E m 2 2 7 → False :=
  fun a0 a1 => X 2 0 7 2 lt29 (by decide) a0 a1

theorem c78 : E m 2 1 2 → E m 2 2 4 → False :=
  fun a0 a1 => X 2 1 4 2 lt29 (by decide) a0 a1

theorem c79 : E m 2 2 3 → E m 2 2 4 → False :=
  fun a0 a1 => X 2 3 4 2 lt29 (by decide) a0 a1

theorem c80 : E m 2 2 4 → E m 2 2 6 → False :=
  fun a0 a1 => X 2 4 6 2 lt29 (by decide) a0 a1

theorem c81 : E m 2 1 3 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 1 5 2 lt39 (by decide) a0 a1

theorem c82 : E m 2 1 3 → E m 2 3 6 → False :=
  fun a0 a1 => X 3 1 6 2 lt39 (by decide) a0 a1

theorem c83 : E m 2 1 3 → E m 2 3 7 → False :=
  fun a0 a1 => X 3 1 7 2 lt39 (by decide) a0 a1

theorem c84 : E m 2 1 3 → E m 2 3 8 → False :=
  fun a0 a1 => X 3 1 8 2 lt39 (by decide) a0 a1

theorem c85 : E m 2 2 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 2 4 2 lt39 (by decide) a0 a1

theorem c86 : E m 2 2 3 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 2 5 2 lt39 (by decide) a0 a1

theorem c87 : E m 2 2 3 → E m 2 3 6 → False :=
  fun a0 a1 => X 3 2 6 2 lt39 (by decide) a0 a1

theorem c88 : E m 2 2 3 → E m 2 3 7 → False :=
  fun a0 a1 => X 3 2 7 2 lt39 (by decide) a0 a1

theorem c89 : E m 2 2 3 → E m 2 3 8 → False :=
  fun a0 a1 => X 3 2 8 2 lt39 (by decide) a0 a1

theorem c90 : E m 2 0 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 0 5 2 lt49 (by decide) a0 a1

theorem c91 : E m 2 0 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 0 6 2 lt49 (by decide) a0 a1

theorem c92 : E m 2 0 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 0 7 2 lt49 (by decide) a0 a1

theorem c93 : E m 2 0 4 → E m 2 4 8 → False :=
  fun a0 a1 => X 4 0 8 2 lt49 (by decide) a0 a1

theorem c94 : E m 2 1 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 1 5 2 lt49 (by decide) a0 a1

theorem c95 : E m 2 1 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 1 6 2 lt49 (by decide) a0 a1

theorem c96 : E m 2 1 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 1 7 2 lt49 (by decide) a0 a1

theorem c97 : E m 2 1 4 → E m 2 4 8 → False :=
  fun a0 a1 => X 4 1 8 2 lt49 (by decide) a0 a1

theorem c98 : E m 2 2 4 → E m 2 3 4 → False :=
  fun a0 a1 => X 4 2 3 2 lt49 (by decide) a0 a1

theorem c99 : E m 2 2 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 2 5 2 lt49 (by decide) a0 a1

theorem c100 : E m 2 2 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 2 6 2 lt49 (by decide) a0 a1

theorem c101 : E m 2 2 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 2 7 2 lt49 (by decide) a0 a1

theorem c102 : E m 2 2 4 → E m 2 4 8 → False :=
  fun a0 a1 => X 4 2 8 2 lt49 (by decide) a0 a1

theorem c103 : E m 2 3 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 3 5 2 lt49 (by decide) a0 a1

theorem c104 : E m 2 3 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 3 6 2 lt49 (by decide) a0 a1

theorem c105 : E m 2 3 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 3 7 2 lt49 (by decide) a0 a1

theorem c106 : E m 2 3 4 → E m 2 4 8 → False :=
  fun a0 a1 => X 4 3 8 2 lt49 (by decide) a0 a1

theorem c107 : E m 2 5 6 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 6 7 2 lt59 (by decide) a0 a1

theorem c108 : E m 2 5 6 → E m 2 6 7 → False :=
  fun a0 a1 => X 6 5 7 2 lt69 (by decide) a0 a1

theorem c109 : E m 3 0 1 → E m 3 0 2 → False :=
  fun a0 a1 => X 0 1 2 3 lt09 (by decide) a0 a1

theorem c110 : E m 3 1 2 → E m 3 1 3 → False :=
  fun a0 a1 => X 1 2 3 3 lt19 (by decide) a0 a1

theorem c111 : E m 3 0 2 → E m 3 2 3 → False :=
  fun a0 a1 => X 2 0 3 3 lt29 (by decide) a0 a1

theorem c112 : E m 3 1 2 → E m 3 2 3 → False :=
  fun a0 a1 => X 2 1 3 3 lt29 (by decide) a0 a1

theorem c113 : E m 3 2 3 → E m 3 2 4 → False :=
  fun a0 a1 => X 2 3 4 3 lt29 (by decide) a0 a1

theorem c114 : E m 3 2 3 → E m 3 2 5 → False :=
  fun a0 a1 => X 2 3 5 3 lt29 (by decide) a0 a1

theorem c115 : E m 3 0 3 → E m 3 3 7 → False :=
  fun a0 a1 => X 3 0 7 3 lt39 (by decide) a0 a1

theorem c116 : E m 3 0 3 → E m 3 3 8 → False :=
  fun a0 a1 => X 3 0 8 3 lt39 (by decide) a0 a1

theorem c117 : E m 3 1 3 → E m 3 3 7 → False :=
  fun a0 a1 => X 3 1 7 3 lt39 (by decide) a0 a1

theorem c118 : E m 3 1 3 → E m 3 3 8 → False :=
  fun a0 a1 => X 3 1 8 3 lt39 (by decide) a0 a1

theorem c119 : E m 3 2 3 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 2 5 3 lt39 (by decide) a0 a1

theorem c120 : E m 3 2 3 → E m 3 3 6 → False :=
  fun a0 a1 => X 3 2 6 3 lt39 (by decide) a0 a1

theorem c121 : E m 3 2 3 → E m 3 3 7 → False :=
  fun a0 a1 => X 3 2 7 3 lt39 (by decide) a0 a1

theorem c122 : E m 3 2 3 → E m 3 3 8 → False :=
  fun a0 a1 => X 3 2 8 3 lt39 (by decide) a0 a1

theorem c123 : E m 3 3 4 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 4 5 3 lt39 (by decide) a0 a1

theorem c124 : E m 3 3 4 → E m 3 3 6 → False :=
  fun a0 a1 => X 3 4 6 3 lt39 (by decide) a0 a1

theorem c125 : E m 3 0 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 0 5 3 lt49 (by decide) a0 a1

theorem c126 : E m 3 1 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 1 5 3 lt49 (by decide) a0 a1

theorem c127 : E m 3 2 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 2 5 3 lt49 (by decide) a0 a1

theorem c128 : E m 3 2 4 → E m 3 4 6 → False :=
  fun a0 a1 => X 4 2 6 3 lt49 (by decide) a0 a1

theorem c129 : E m 3 3 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 3 5 3 lt49 (by decide) a0 a1

theorem c130 : E m 3 3 4 → E m 3 4 6 → False :=
  fun a0 a1 => X 4 3 6 3 lt49 (by decide) a0 a1

theorem c131 : E m 3 4 5 → E m 3 4 6 → False :=
  fun a0 a1 => X 4 5 6 3 lt49 (by decide) a0 a1

theorem c132 : E m 3 3 5 → E m 3 4 5 → False :=
  fun a0 a1 => X 5 3 4 3 lt59 (by decide) a0 a1

theorem c133 : E m 3 4 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 4 6 3 lt59 (by decide) a0 a1

theorem c134 : E m 3 0 6 → E m 3 6 7 → False :=
  fun a0 a1 => X 6 0 7 3 lt69 (by decide) a0 a1

theorem c135 : E m 3 1 6 → E m 3 6 7 → False :=
  fun a0 a1 => X 6 1 7 3 lt69 (by decide) a0 a1

theorem c136 : E m 3 4 6 → E m 3 5 6 → False :=
  fun a0 a1 => X 6 4 5 3 lt69 (by decide) a0 a1

theorem c137 : E m 3 5 7 → E m 3 6 7 → False :=
  fun a0 a1 => X 7 5 6 3 lt79 (by decide) a0 a1

theorem c138 : E m 0 2 3 → ¬ W m 108 1 2 → False :=
  fun a0 a1 => G2 108 0 2 3 lt23 lt39 a0 a1 rfl rfl

theorem c139 : E m 0 2 3 → ¬ W m 108 1 3 → False :=
  fun a0 a1 => G3 108 0 2 3 lt23 lt39 a0 a1 rfl

theorem c140 : E m 0 2 4 → ¬ W m 108 1 4 → False :=
  fun a0 a1 => G3 108 0 2 4 lt24 lt49 a0 a1 rfl

theorem c141 : E m 0 2 5 → ¬ W m 108 1 2 → False :=
  fun a0 a1 => G2 108 0 2 5 lt25 lt59 a0 a1 rfl rfl

theorem c142 : E m 0 2 6 → ¬ W m 108 1 2 → False :=
  fun a0 a1 => G2 108 0 2 6 lt26 lt69 a0 a1 rfl rfl

theorem c143 : E m 0 5 6 → ¬ W m 108 1 5 → False :=
  fun a0 a1 => G2 108 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c144 : E m 0 6 7 → W m 108 1 6 → False :=
  fun a0 a1 => G1 108 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c145 : W m 108 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b0 (t := 0) (rises (r := 108) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c146 : E m 1 2 4 → ¬ W m 108 2 4 → W m 108 1 2 → False :=
  fun a0 a1 a2 => G3 108 1 2 4 lt24 lt49 a0 a1 a2

theorem c147 : E m 1 2 4 → ¬ W m 108 2 4 → W m 108 1 4 → False :=
  fun a0 a1 a2 => G4 108 1 2 4 lt24 lt49 a0 a1 a2

theorem c148 : E m 1 3 5 → ¬ W m 108 2 5 → W m 108 1 3 → False :=
  fun a0 a1 a2 => G3 108 1 3 5 lt35 lt59 a0 a1 a2

theorem c149 : E m 1 4 5 → ¬ W m 108 2 4 → W m 108 1 4 → W m 108 1 5 → False :=
  fun a0 a1 a2 a3 => G2 108 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c150 : E m 1 4 6 → W m 108 2 6 → ¬ W m 108 1 4 → ¬ W m 108 1 6 → False :=
  fun a0 a1 a2 a3 => G5 108 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c151 : E m 2 2 4 → ¬ W m 108 3 4 → W m 108 2 4 → False :=
  fun a0 a1 a2 => G4 108 2 2 4 lt24 lt49 a0 a1 a2

theorem c152 : E m 2 5 6 → ¬ W m 108 3 6 → W m 108 2 5 → False :=
  fun a0 a1 a2 => G3 108 2 5 6 lt56 lt69 a0 a1 a2

theorem c153 : W m 108 2 4 → ¬ W m 108 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → ¬ E m 2 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b1 (t := 2) (drops (r := 108) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c154 : ¬ W m 108 2 6 → W m 108 3 6 → ¬ E m 2 2 6 → ¬ E m 2 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b2 (t := 2) (rises (r := 108) (i := 6) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c155 : E m 3 2 4 → W m 108 3 4 → False :=
  fun a0 a1 => G4 108 3 2 4 lt24 lt49 a0 (f0 h) a1

theorem c156 : E m 3 3 4 → W m 108 3 4 → False :=
  fun a0 a1 => G4 108 3 3 4 lt34 lt49 a0 (f0 h) a1

theorem c157 : E m 3 4 6 → W m 108 3 4 → W m 108 3 6 → False :=
  fun a0 a1 a2 => G2 108 3 4 6 lt46 lt69 a0 (f0 h) a1 a2

theorem c158 : E m 3 5 6 → ¬ W m 108 3 6 → False :=
  fun a0 a1 => G1 108 3 5 6 lt56 lt69 a0 (f1 h) a1

theorem c159 : ¬ W m 108 3 6 → ¬ E m 3 2 6 → ¬ E m 3 3 6 → ¬ E m 3 4 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b2 (t := 3) (rises (r := 108) (i := 6) (b := 2) (by decide) (by decide) a0 (f2 h)) a1 a2 a3 a4

theorem c160 : E m 0 0 3 → ¬ W m 453 1 3 → False :=
  fun a0 a1 => G3 453 0 0 3 lt03 lt39 a0 a1 rfl

theorem c161 : E m 0 0 4 → ¬ W m 453 1 4 → False :=
  fun a0 a1 => G3 453 0 0 4 lt04 lt49 a0 a1 rfl

theorem c162 : E m 0 2 3 → ¬ W m 453 1 3 → False :=
  fun a0 a1 => G3 453 0 2 3 lt23 lt39 a0 a1 rfl

theorem c163 : E m 0 2 4 → ¬ W m 453 1 4 → False :=
  fun a0 a1 => G3 453 0 2 4 lt24 lt49 a0 a1 rfl

theorem c164 : E m 1 3 4 → ¬ W m 453 2 3 → W m 453 1 3 → W m 453 1 4 → False :=
  fun a0 a1 a2 a3 => G2 453 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c165 : E m 2 1 3 → ¬ W m 453 3 3 → W m 453 2 3 → False :=
  fun a0 a1 a2 => G4 453 2 1 3 lt13 lt39 a0 a1 a2

theorem c166 : E m 2 2 3 → ¬ W m 453 3 3 → W m 453 2 3 → False :=
  fun a0 a1 a2 => G4 453 2 2 3 lt23 lt39 a0 a1 a2

theorem c167 : W m 453 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b3 (t := 3) (drops (r := 453) (i := 3) (b := 5) (by decide) (by decide) a0 (f3 h)) a1 a2

theorem c168 : E m 0 0 1 → ¬ W m 385 1 1 → False :=
  fun a0 a1 => G3 385 0 0 1 lt01 lt19 a0 a1 rfl

theorem c169 : E m 0 0 2 → ¬ W m 385 1 2 → False :=
  fun a0 a1 => G3 385 0 0 2 lt02 lt29 a0 a1 rfl

theorem c170 : E m 0 0 3 → ¬ W m 385 1 3 → False :=
  fun a0 a1 => G3 385 0 0 3 lt03 lt39 a0 a1 rfl

theorem c171 : E m 0 0 4 → ¬ W m 385 1 4 → False :=
  fun a0 a1 => G3 385 0 0 4 lt04 lt49 a0 a1 rfl

theorem c172 : E m 0 2 3 → W m 385 1 3 → False :=
  fun a0 a1 => G5 385 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c173 : E m 0 2 4 → W m 385 1 4 → False :=
  fun a0 a1 => G5 385 0 2 4 lt24 lt49 a0 a1 bitZero bitZero

theorem c174 : E m 0 5 6 → W m 385 1 5 → False :=
  fun a0 a1 => G0 385 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c175 : E m 0 5 6 → W m 385 1 6 → False :=
  fun a0 a1 => G5 385 0 5 6 lt56 lt69 a0 a1 bitZero bitZero

theorem c176 : E m 1 1 4 → ¬ W m 385 2 4 → W m 385 1 1 → False :=
  fun a0 a1 a2 => G3 385 1 1 4 lt14 lt49 a0 a1 a2

theorem c177 : E m 1 2 4 → ¬ W m 385 2 4 → W m 385 1 2 → False :=
  fun a0 a1 a2 => G3 385 1 2 4 lt24 lt49 a0 a1 a2

theorem c178 : E m 1 2 5 → ¬ W m 385 2 5 → W m 385 1 2 → False :=
  fun a0 a1 a2 => G3 385 1 2 5 lt25 lt59 a0 a1 a2

theorem c179 : E m 1 3 4 → ¬ W m 385 2 4 → W m 385 1 3 → False :=
  fun a0 a1 a2 => G3 385 1 3 4 lt34 lt49 a0 a1 a2

theorem c180 : E m 1 3 4 → ¬ W m 385 2 4 → W m 385 1 4 → False :=
  fun a0 a1 a2 => G4 385 1 3 4 lt34 lt49 a0 a1 a2

theorem c181 : E m 1 3 5 → W m 385 2 5 → ¬ W m 385 1 3 → ¬ W m 385 1 5 → False :=
  fun a0 a1 a2 a3 => G5 385 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c182 : E m 1 4 5 → W m 385 2 5 → ¬ W m 385 1 4 → ¬ W m 385 1 5 → False :=
  fun a0 a1 a2 a3 => G5 385 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c183 : W m 385 1 3 → ¬ W m 385 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 1) (drops (r := 385) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c184 : W m 385 1 4 → ¬ W m 385 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b5 (t := 1) (drops (r := 385) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c185 : ¬ W m 385 1 6 → W m 385 2 6 → ¬ E m 1 0 6 → ¬ E m 1 1 6 → ¬ E m 1 2 6 → ¬ E m 1 3 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b6 (t := 1) (rises (r := 385) (i := 6) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c186 : E m 2 2 4 → ¬ W m 385 3 4 → W m 385 2 4 → False :=
  fun a0 a1 a2 => G4 385 2 2 4 lt24 lt49 a0 a1 a2

theorem c187 : E m 2 3 4 → ¬ W m 385 3 4 → W m 385 2 3 → False :=
  fun a0 a1 a2 => G3 385 2 3 4 lt34 lt49 a0 a1 a2

theorem c188 : E m 2 3 4 → ¬ W m 385 3 4 → W m 385 2 4 → False :=
  fun a0 a1 a2 => G4 385 2 3 4 lt34 lt49 a0 a1 a2

theorem c189 : E m 2 4 5 → ¬ W m 385 3 5 → W m 385 2 4 → False :=
  fun a0 a1 a2 => G3 385 2 4 5 lt45 lt59 a0 a1 a2

theorem c190 : E m 2 5 6 → W m 385 3 6 → ¬ W m 385 2 5 → ¬ W m 385 2 6 → False :=
  fun a0 a1 a2 a3 => G5 385 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c191 : W m 385 2 5 → ¬ W m 385 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b7 (t := 2) (drops (r := 385) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c192 : E m 3 4 5 → W m 385 3 4 → False :=
  fun a0 a1 => G3 385 3 4 5 lt45 lt59 a0 (f4 h) a1

theorem c193 : W m 385 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b7 (t := 3) (drops (r := 385) (i := 5) (b := 6) (by decide) (by decide) a0 (f4 h)) a1

theorem c194 : ¬ W m 385 3 6 → ¬ E m 3 0 6 → ¬ E m 3 1 6 → ¬ E m 3 2 6 → ¬ E m 3 3 6 → ¬ E m 3 4 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b6 (t := 3) (rises (r := 385) (i := 6) (b := 0) (by decide) (by decide) a0 (f5 h)) a1 a2 a3 a4 a5 a6

theorem c195 : E m 0 3 4 → W m 495 1 3 → False :=
  fun a0 a1 => G1 495 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c196 : W m 495 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b8 (t := 0) (rises (r := 495) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c197 : E m 1 1 3 → W m 495 2 1 → ¬ W m 495 1 3 → False :=
  fun a0 a1 a2 => G1 495 1 1 3 lt13 lt39 a0 a1 a2

theorem c198 : E m 1 2 3 → W m 495 2 2 → ¬ W m 495 1 3 → False :=
  fun a0 a1 a2 => G1 495 1 2 3 lt23 lt39 a0 a1 a2

theorem c199 : E m 1 3 4 → W m 495 2 3 → ¬ W m 495 1 4 → False :=
  fun a0 a1 a2 => G1 495 1 3 4 lt34 lt49 a0 a1 a2

theorem c200 : ¬ W m 495 1 4 → W m 495 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b8 (t := 1) (rises (r := 495) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c201 : E m 2 2 3 → W m 495 3 2 → ¬ W m 495 2 3 → False :=
  fun a0 a1 a2 => G1 495 2 2 3 lt23 lt39 a0 a1 a2

theorem c202 : E m 2 2 4 → W m 495 3 2 → ¬ W m 495 2 4 → False :=
  fun a0 a1 a2 => G1 495 2 2 4 lt24 lt49 a0 a1 a2

theorem c203 : E m 2 3 4 → W m 495 3 3 → ¬ W m 495 2 4 → False :=
  fun a0 a1 a2 => G1 495 2 3 4 lt34 lt49 a0 a1 a2

theorem c204 : ¬ W m 495 2 1 → W m 495 3 1 → ¬ E m 2 0 1 → False :=
  fun a0 a1 a2 => b9 (t := 2) (rises (r := 495) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c205 : ¬ W m 495 2 2 → W m 495 3 2 → ¬ E m 2 0 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 a3 => b10 (t := 2) (rises (r := 495) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c206 : E m 3 1 2 → ¬ W m 495 3 1 → False :=
  fun a0 a1 => G0 495 3 1 2 lt12 lt29 a0 (f6 h) a1

theorem c207 : E m 3 1 2 → ¬ W m 495 3 2 → False :=
  fun a0 a1 => G1 495 3 1 2 lt12 lt29 a0 (f6 h) a1

theorem c208 : E m 3 2 3 → ¬ W m 495 3 3 → False :=
  fun a0 a1 => G1 495 3 2 3 lt23 lt39 a0 (f7 h) a1

theorem c209 : ¬ W m 495 3 1 → ¬ E m 3 0 1 → False :=
  fun a0 a1 => b9 (t := 3) (rises (r := 495) (i := 1) (b := 0) (by decide) (by decide) a0 (f6 h)) a1

theorem c210 : E m 0 3 4 → W m 487 1 3 → False :=
  fun a0 a1 => G0 487 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c211 : E m 0 3 4 → W m 487 1 4 → False :=
  fun a0 a1 => G5 487 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c212 : W m 487 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b11 (t := 0) (rises (r := 487) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c213 : W m 487 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b8 (t := 0) (rises (r := 487) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c214 : E m 1 1 3 → W m 487 2 1 → ¬ W m 487 1 3 → False :=
  fun a0 a1 a2 => G1 487 1 1 3 lt13 lt39 a0 a1 a2

theorem c215 : E m 1 2 4 → W m 487 2 2 → ¬ W m 487 1 4 → False :=
  fun a0 a1 a2 => G1 487 1 2 4 lt24 lt49 a0 a1 a2

theorem c216 : E m 1 3 4 → W m 487 2 4 → ¬ W m 487 1 3 → ¬ W m 487 1 4 → False :=
  fun a0 a1 a2 a3 => G5 487 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c217 : ¬ W m 487 1 4 → W m 487 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b8 (t := 1) (rises (r := 487) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c218 : E m 2 0 1 → W m 487 3 0 → ¬ W m 487 2 1 → False :=
  fun a0 a1 a2 => G1 487 2 0 1 lt01 lt19 a0 a1 a2

theorem c219 : E m 2 1 2 → W m 487 3 2 → ¬ W m 487 2 1 → ¬ W m 487 2 2 → False :=
  fun a0 a1 a2 a3 => G5 487 2 1 2 lt12 lt29 a0 a1 a2 a3

theorem c220 : E m 2 2 3 → W m 487 3 2 → ¬ W m 487 2 2 → False :=
  fun a0 a1 a2 => G0 487 2 2 3 lt23 lt39 a0 a1 a2

theorem c221 : E m 2 2 4 → W m 487 3 2 → ¬ W m 487 2 2 → False :=
  fun a0 a1 a2 => G0 487 2 2 4 lt24 lt49 a0 a1 a2

theorem c222 : E m 2 2 4 → W m 487 3 2 → ¬ W m 487 2 4 → False :=
  fun a0 a1 a2 => G1 487 2 2 4 lt24 lt49 a0 a1 a2

theorem c223 : E m 2 3 4 → W m 487 3 3 → ¬ W m 487 2 4 → False :=
  fun a0 a1 a2 => G1 487 2 3 4 lt34 lt49 a0 a1 a2

theorem c224 : ¬ W m 487 2 2 → W m 487 3 2 → ¬ E m 2 0 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 a3 => b10 (t := 2) (rises (r := 487) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c225 : ¬ W m 487 2 4 → W m 487 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b8 (t := 2) (rises (r := 487) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c226 : E m 3 0 2 → ¬ W m 487 3 0 → ¬ W m 487 3 2 → False :=
  fun a0 a1 a2 => G5 487 3 0 2 lt02 lt29 a0 (f8 h) a1 a2

theorem c227 : E m 3 2 3 → ¬ W m 487 3 2 → False :=
  fun a0 a1 => G0 487 3 2 3 lt23 lt39 a0 (f8 h) a1

theorem c228 : E m 3 2 3 → ¬ W m 487 3 3 → False :=
  fun a0 a1 => G1 487 3 2 3 lt23 lt39 a0 (f8 h) a1

theorem c229 : E m 3 3 4 → ¬ W m 487 3 4 → False :=
  fun a0 a1 => G1 487 3 3 4 lt34 lt49 a0 (f9 h) a1

theorem c230 : ¬ W m 487 3 2 → ¬ E m 3 0 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 a2 => b10 (t := 3) (rises (r := 487) (i := 2) (b := 0) (by decide) (by decide) a0 (f8 h)) a1 a2

theorem c231 : E m 0 1 3 → W m 485 1 3 → False :=
  fun a0 a1 => G5 485 0 1 3 lt13 lt39 a0 a1 bitZero bitZero

theorem c232 : E m 0 1 4 → W m 485 1 4 → False :=
  fun a0 a1 => G5 485 0 1 4 lt14 lt49 a0 a1 bitZero bitZero

theorem c233 : E m 0 3 4 → W m 485 1 3 → False :=
  fun a0 a1 => G0 485 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c234 : E m 0 3 4 → W m 485 1 4 → False :=
  fun a0 a1 => G5 485 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c235 : W m 485 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b9 (t := 0) (rises (r := 485) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c236 : W m 485 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b11 (t := 0) (rises (r := 485) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c237 : W m 485 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b8 (t := 0) (rises (r := 485) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c238 : E m 1 1 3 → W m 485 2 1 → ¬ W m 485 1 3 → False :=
  fun a0 a1 a2 => G1 485 1 1 3 lt13 lt39 a0 a1 a2

theorem c239 : E m 1 1 3 → W m 485 2 3 → ¬ W m 485 1 1 → ¬ W m 485 1 3 → False :=
  fun a0 a1 a2 a3 => G5 485 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c240 : E m 1 1 4 → W m 485 2 4 → ¬ W m 485 1 1 → ¬ W m 485 1 4 → False :=
  fun a0 a1 a2 a3 => G5 485 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c241 : E m 1 2 4 → W m 485 2 2 → ¬ W m 485 1 4 → False :=
  fun a0 a1 a2 => G1 485 1 2 4 lt24 lt49 a0 a1 a2

theorem c242 : E m 1 3 4 → W m 485 2 4 → ¬ W m 485 1 3 → ¬ W m 485 1 4 → False :=
  fun a0 a1 a2 a3 => G5 485 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c243 : E m 2 0 1 → W m 485 3 0 → ¬ W m 485 2 1 → False :=
  fun a0 a1 a2 => G1 485 2 0 1 lt01 lt19 a0 a1 a2

theorem c244 : E m 2 2 3 → W m 485 3 3 → ¬ W m 485 2 2 → ¬ W m 485 2 3 → False :=
  fun a0 a1 a2 a3 => G5 485 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c245 : ¬ W m 485 2 4 → W m 485 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b8 (t := 2) (rises (r := 485) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c246 : E m 3 0 3 → ¬ W m 485 3 0 → ¬ W m 485 3 3 → False :=
  fun a0 a1 a2 => G5 485 3 0 3 lt03 lt39 a0 (f10 h) a1 a2

theorem c247 : E m 3 3 4 → ¬ W m 485 3 4 → False :=
  fun a0 a1 => G1 485 3 3 4 lt34 lt49 a0 (f10 h) a1

theorem c248 : ¬ W m 485 3 3 → ¬ E m 3 0 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 a3 => b11 (t := 3) (rises (r := 485) (i := 3) (b := 0) (by decide) (by decide) a0 (f10 h)) a1 a2 a3

theorem c249 : E m 0 3 4 → ¬ W m 360 1 4 → False :=
  fun a0 a1 => G3 360 0 3 4 lt34 lt49 a0 a1 rfl

theorem c250 : E m 0 5 6 → ¬ W m 360 1 5 → False :=
  fun a0 a1 => G2 360 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c251 : E m 0 6 7 → W m 360 1 6 → False :=
  fun a0 a1 => G1 360 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c252 : W m 360 1 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b12 (t := 0) (rises (r := 360) (i := 4) (b := 3) (by decide) (by decide) bitZero a0) a1

theorem c253 : ¬ W m 360 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b13 (t := 0) (drops (r := 360) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c254 : ¬ W m 360 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b14 (t := 0) (drops (r := 360) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c255 : E m 1 4 5 → ¬ W m 360 2 4 → W m 360 1 4 → W m 360 1 5 → False :=
  fun a0 a1 a2 a3 => G2 360 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c256 : E m 1 4 6 → ¬ W m 360 2 4 → W m 360 1 4 → W m 360 1 6 → False :=
  fun a0 a1 a2 a3 => G2 360 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c257 : E m 1 4 6 → W m 360 2 6 → ¬ W m 360 1 4 → ¬ W m 360 1 6 → False :=
  fun a0 a1 a2 a3 => G5 360 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c258 : E m 2 5 6 → W m 360 3 5 → ¬ W m 360 2 6 → False :=
  fun a0 a1 a2 => G1 360 2 5 6 lt56 lt69 a0 a1 a2

theorem c259 : W m 360 2 4 → ¬ W m 360 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b15 (t := 2) (drops (r := 360) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c260 : E m 3 3 4 → W m 360 3 4 → False :=
  fun a0 a1 => G4 360 3 3 4 lt34 lt49 a0 (f11 h) a1

theorem c261 : ¬ W m 360 3 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 => b16 (t := 3) (rises (r := 360) (i := 5) (b := 3) (by decide) (by decide) a0 (f12 h)) a1 a2

theorem c262 : E m 0 1 2 → W m 505 1 2 → False :=
  fun a0 a1 => G5 505 0 1 2 lt12 lt29 a0 a1 bitZero bitZero

theorem c263 : W m 505 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b10 (t := 0) (rises (r := 505) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c264 : ¬ W m 505 1 2 → W m 505 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b10 (t := 1) (rises (r := 505) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c265 : ¬ W m 505 2 2 → W m 505 3 2 → ¬ E m 2 0 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 a3 => b10 (t := 2) (rises (r := 505) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c266 : ¬ W m 505 3 2 → ¬ E m 3 0 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 a2 => b10 (t := 3) (rises (r := 505) (i := 2) (b := 0) (by decide) (by decide) a0 (f13 h)) a1 a2

theorem c267 : E m 0 1 2 → W m 489 1 2 → False :=
  fun a0 a1 => G5 489 0 1 2 lt12 lt29 a0 a1 bitZero bitZero

theorem c268 : E m 0 1 4 → W m 489 1 4 → False :=
  fun a0 a1 => G5 489 0 1 4 lt14 lt49 a0 a1 bitZero bitZero

theorem c269 : E m 0 2 4 → W m 489 1 4 → False :=
  fun a0 a1 => G5 489 0 2 4 lt24 lt49 a0 a1 bitZero bitZero

theorem c270 : W m 489 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b10 (t := 0) (rises (r := 489) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c271 : W m 489 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b8 (t := 0) (rises (r := 489) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c272 : E m 1 2 4 → W m 489 2 4 → ¬ W m 489 1 2 → ¬ W m 489 1 4 → False :=
  fun a0 a1 a2 a3 => G5 489 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c273 : ¬ W m 489 1 4 → W m 489 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b8 (t := 1) (rises (r := 489) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c274 : E m 2 3 4 → W m 489 3 3 → ¬ W m 489 2 4 → False :=
  fun a0 a1 a2 => G1 489 2 3 4 lt34 lt49 a0 a1 a2

theorem c275 : ¬ W m 489 2 4 → W m 489 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b8 (t := 2) (rises (r := 489) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c276 : E m 3 3 4 → ¬ W m 489 3 3 → False :=
  fun a0 a1 => G0 489 3 3 4 lt34 lt49 a0 (f14 h) a1

theorem c277 : E m 3 3 4 → ¬ W m 489 3 4 → False :=
  fun a0 a1 => G1 489 3 3 4 lt34 lt49 a0 (f14 h) a1

theorem c278 : E m 0 0 3 → ¬ W m 369 1 3 → False :=
  fun a0 a1 => G3 369 0 0 3 lt03 lt39 a0 a1 rfl

theorem c279 : E m 0 2 3 → W m 369 1 2 → False :=
  fun a0 a1 => G0 369 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c280 : E m 0 2 3 → W m 369 1 3 → False :=
  fun a0 a1 => G5 369 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c281 : E m 0 4 6 → ¬ W m 369 1 4 → False :=
  fun a0 a1 => G2 369 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c282 : E m 0 4 7 → W m 369 1 4 → False :=
  fun a0 a1 => G1 369 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c283 : E m 0 5 7 → W m 369 1 5 → False :=
  fun a0 a1 => G1 369 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c284 : E m 1 2 4 → W m 369 2 4 → ¬ W m 369 1 2 → ¬ W m 369 1 4 → False :=
  fun a0 a1 a2 a3 => G5 369 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c285 : E m 1 3 4 → ¬ W m 369 2 3 → W m 369 1 3 → W m 369 1 4 → False :=
  fun a0 a1 a2 a3 => G2 369 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c286 : E m 1 3 5 → W m 369 2 3 → ¬ W m 369 1 3 → False :=
  fun a0 a1 a2 => G0 369 1 3 5 lt35 lt59 a0 a1 a2

theorem c287 : E m 1 3 5 → W m 369 2 5 → ¬ W m 369 1 3 → ¬ W m 369 1 5 → False :=
  fun a0 a1 a2 a3 => G5 369 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c288 : E m 2 1 3 → ¬ W m 369 3 3 → W m 369 2 3 → False :=
  fun a0 a1 a2 => G4 369 2 1 3 lt13 lt39 a0 a1 a2

theorem c289 : E m 2 3 4 → W m 369 3 4 → ¬ W m 369 2 3 → ¬ W m 369 2 4 → False :=
  fun a0 a1 a2 a3 => G5 369 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c290 : E m 2 5 6 → W m 369 3 5 → ¬ W m 369 2 5 → False :=
  fun a0 a1 a2 => G0 369 2 5 6 lt56 lt69 a0 a1 a2

theorem c291 : E m 3 2 3 → W m 369 3 3 → False :=
  fun a0 a1 => G4 369 3 2 3 lt23 lt39 a0 (f15 h) a1

theorem c292 : E m 3 4 5 → ¬ W m 369 3 4 → False :=
  fun a0 a1 => G0 369 3 4 5 lt45 lt59 a0 (f16 h) a1

theorem c293 : E m 3 4 5 → ¬ W m 369 3 5 → False :=
  fun a0 a1 => G1 369 3 4 5 lt45 lt59 a0 (f16 h) a1

theorem c294 : E m 0 4 5 → ¬ W m 304 1 4 → False :=
  fun a0 a1 => G2 304 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c295 : E m 0 5 6 → ¬ W m 304 1 6 → False :=
  fun a0 a1 => G3 304 0 5 6 lt56 lt69 a0 a1 rfl

theorem c296 : ¬ W m 304 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b15 (t := 0) (drops (r := 304) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c297 : ¬ W m 304 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b13 (t := 0) (drops (r := 304) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c298 : W m 304 1 7 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 a3 => b17 (t := 0) (rises (r := 304) (i := 7) (b := 4) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c299 : E m 1 4 5 → ¬ W m 304 2 4 → W m 304 1 4 → W m 304 1 5 → False :=
  fun a0 a1 a2 a3 => G2 304 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c300 : E m 1 4 5 → ¬ W m 304 2 5 → W m 304 1 4 → False :=
  fun a0 a1 a2 => G3 304 1 4 5 lt45 lt59 a0 a1 a2

theorem c301 : E m 1 4 6 → ¬ W m 304 2 4 → W m 304 1 4 → W m 304 1 6 → False :=
  fun a0 a1 a2 a3 => G2 304 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c302 : W m 304 1 4 → ¬ W m 304 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b15 (t := 1) (drops (r := 304) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c303 : W m 304 1 6 → ¬ W m 304 2 6 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 => b14 (t := 1) (drops (r := 304) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c304 : ¬ W m 304 1 7 → W m 304 2 7 → ¬ E m 1 4 7 → ¬ E m 1 5 7 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 a3 a4 => b17 (t := 1) (rises (r := 304) (i := 7) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c305 : E m 2 5 6 → ¬ W m 304 3 5 → W m 304 2 5 → W m 304 2 6 → False :=
  fun a0 a1 a2 a3 => G2 304 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c306 : W m 304 2 4 → ¬ W m 304 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b15 (t := 2) (drops (r := 304) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c307 : ¬ W m 304 2 7 → W m 304 3 7 → ¬ E m 2 4 7 → ¬ E m 2 5 7 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 a3 a4 => b17 (t := 2) (rises (r := 304) (i := 7) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c308 : E m 3 4 5 → W m 304 3 4 → False :=
  fun a0 a1 => G3 304 3 4 5 lt45 lt59 a0 (f17 h) a1

theorem c309 : E m 3 4 5 → W m 304 3 5 → False :=
  fun a0 a1 => G4 304 3 4 5 lt45 lt59 a0 (f17 h) a1

theorem c310 : E m 3 6 7 → ¬ W m 304 3 7 → False :=
  fun a0 a1 => G1 304 3 6 7 lt67 lt79 a0 (f18 h) a1

theorem c311 : E m 0 1 4 → ¬ W m 326 1 4 → False :=
  fun a0 a1 => G3 326 0 1 4 lt14 lt49 a0 a1 rfl

theorem c312 : ¬ W m 326 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b14 (t := 0) (drops (r := 326) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c313 : E m 1 4 6 → ¬ W m 326 2 4 → W m 326 1 4 → W m 326 1 6 → False :=
  fun a0 a1 a2 a3 => G2 326 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c314 : E m 2 2 4 → ¬ W m 326 3 4 → W m 326 2 4 → False :=
  fun a0 a1 a2 => G4 326 2 2 4 lt24 lt49 a0 a1 a2

theorem c315 : E m 3 3 4 → W m 326 3 4 → False :=
  fun a0 a1 => G4 326 3 3 4 lt34 lt49 a0 (f19 h) a1

theorem c316 : E m 0 3 6 → W m 436 1 6 → False :=
  fun a0 a1 => G5 436 0 3 6 lt36 lt69 a0 a1 bitZero bitZero

theorem c317 : E m 0 5 6 → W m 436 1 5 → False :=
  fun a0 a1 => G1 436 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c318 : W m 436 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b18 (t := 0) (rises (r := 436) (i := 3) (b := 2) (by decide) (by decide) bitZero a0) a1

theorem c319 : W m 436 1 6 → ¬ E m 0 2 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b2 (t := 0) (rises (r := 436) (i := 6) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c320 : E m 1 3 5 → W m 436 2 3 → ¬ W m 436 1 3 → False :=
  fun a0 a1 a2 => G0 436 1 3 5 lt35 lt59 a0 a1 a2

theorem c321 : E m 1 4 5 → W m 436 2 4 → ¬ W m 436 1 5 → False :=
  fun a0 a1 a2 => G1 436 1 4 5 lt45 lt59 a0 a1 a2

theorem c322 : E m 1 4 6 → W m 436 2 4 → ¬ W m 436 1 6 → False :=
  fun a0 a1 a2 => G1 436 1 4 6 lt46 lt69 a0 a1 a2

theorem c323 : ¬ W m 436 1 3 → W m 436 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b18 (t := 1) (rises (r := 436) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c324 : E m 2 3 4 → W m 436 3 4 → ¬ W m 436 2 3 → ¬ W m 436 2 4 → False :=
  fun a0 a1 a2 a3 => G5 436 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c325 : E m 3 4 5 → ¬ W m 436 3 4 → False :=
  fun a0 a1 => G0 436 3 4 5 lt45 lt59 a0 (f20 h) a1

theorem c326 : ¬ W m 436 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b0 (t := 3) (rises (r := 436) (i := 4) (b := 2) (by decide) (by decide) a0 (f20 h)) a1 a2

theorem c327 : E m 0 1 4 → W m 493 1 4 → False :=
  fun a0 a1 => G5 493 0 1 4 lt14 lt49 a0 a1 bitZero bitZero

theorem c328 : ¬ W m 493 1 4 → W m 493 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b8 (t := 1) (rises (r := 493) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c329 : E m 2 3 4 → W m 493 3 3 → ¬ W m 493 2 4 → False :=
  fun a0 a1 a2 => G1 493 2 3 4 lt34 lt49 a0 a1 a2

theorem c330 : E m 3 2 3 → ¬ W m 493 3 3 → False :=
  fun a0 a1 => G1 493 3 2 3 lt23 lt39 a0 (f21 h) a1

theorem c331 : E m 0 2 3 → ¬ W m 492 1 2 → False :=
  fun a0 a1 => G2 492 0 2 3 lt23 lt39 a0 a1 rfl rfl

theorem c332 : E m 0 3 4 → W m 492 1 3 → False :=
  fun a0 a1 => G1 492 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c333 : E m 0 3 4 → ¬ W m 492 1 4 → False :=
  fun a0 a1 => G3 492 0 3 4 lt34 lt49 a0 a1 rfl

theorem c334 : ¬ W m 492 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b19 (t := 0) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c335 : ¬ W m 492 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b20 (t := 0) (drops (r := 492) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c336 : W m 492 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b0 (t := 0) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c337 : E m 1 2 4 → ¬ W m 492 2 2 → W m 492 1 2 → W m 492 1 4 → False :=
  fun a0 a1 a2 a3 => G2 492 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c338 : E m 1 3 4 → W m 492 2 3 → ¬ W m 492 1 4 → False :=
  fun a0 a1 a2 => G1 492 1 3 4 lt34 lt49 a0 a1 a2

theorem c339 : E m 1 3 4 → ¬ W m 492 2 4 → W m 492 1 3 → False :=
  fun a0 a1 a2 => G3 492 1 3 4 lt34 lt49 a0 a1 a2

theorem c340 : W m 492 1 2 → ¬ W m 492 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b19 (t := 1) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c341 : ¬ W m 492 1 3 → W m 492 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b18 (t := 1) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c342 : ¬ W m 492 1 4 → W m 492 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b0 (t := 1) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c343 : E m 2 2 3 → ¬ W m 492 3 3 → W m 492 2 2 → False :=
  fun a0 a1 a2 => G3 492 2 2 3 lt23 lt39 a0 a1 a2

theorem c344 : E m 2 3 4 → W m 492 3 3 → ¬ W m 492 2 4 → False :=
  fun a0 a1 a2 => G1 492 2 3 4 lt34 lt49 a0 a1 a2

theorem c345 : W m 492 2 2 → ¬ W m 492 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b19 (t := 2) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c346 : ¬ W m 492 2 3 → W m 492 3 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b18 (t := 2) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c347 : W m 492 2 4 → ¬ W m 492 3 4 → False :=
  fun a0 a1 => b21 (t := 2) (drops (r := 492) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c348 : ¬ W m 492 2 4 → W m 492 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b0 (t := 2) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c349 : E m 3 2 4 → W m 492 3 2 → W m 492 3 4 → False :=
  fun a0 a1 a2 => G2 492 3 2 4 lt24 lt49 a0 (f22 h) a1 a2

theorem c350 : E m 3 3 4 → ¬ W m 492 3 3 → False :=
  fun a0 a1 => G0 492 3 3 4 lt34 lt49 a0 (f23 h) a1

theorem c351 : E m 3 3 4 → ¬ W m 492 3 4 → False :=
  fun a0 a1 => G1 492 3 3 4 lt34 lt49 a0 (f23 h) a1

theorem c352 : W m 492 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → False :=
  fun a0 a1 a2 => b19 (t := 3) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 (f22 h)) a1 a2

theorem c353 : ¬ W m 492 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b18 (t := 3) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 (f23 h)) a1

theorem c354 : E m 0 2 4 → ¬ W m 305 1 4 → False :=
  fun a0 a1 => G4 305 0 2 4 lt24 lt49 a0 a1 rfl

theorem c355 : E m 0 4 5 → ¬ W m 305 1 4 → False :=
  fun a0 a1 => G2 305 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c356 : ¬ W m 305 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b13 (t := 0) (drops (r := 305) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c357 : E m 1 0 4 → ¬ W m 305 2 4 → W m 305 1 4 → False :=
  fun a0 a1 a2 => G4 305 1 0 4 lt04 lt49 a0 a1 a2

theorem c358 : E m 1 1 4 → ¬ W m 305 2 4 → W m 305 1 4 → False :=
  fun a0 a1 a2 => G4 305 1 1 4 lt14 lt49 a0 a1 a2

theorem c359 : E m 1 4 5 → ¬ W m 305 2 4 → W m 305 1 4 → W m 305 1 5 → False :=
  fun a0 a1 a2 a3 => G2 305 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c360 : E m 2 0 4 → ¬ W m 305 3 4 → W m 305 2 4 → False :=
  fun a0 a1 a2 => G4 305 2 0 4 lt04 lt49 a0 a1 a2

theorem c361 : E m 2 1 4 → ¬ W m 305 3 4 → W m 305 2 4 → False :=
  fun a0 a1 a2 => G4 305 2 1 4 lt14 lt49 a0 a1 a2

theorem c362 : E m 2 2 4 → ¬ W m 305 3 4 → W m 305 2 4 → False :=
  fun a0 a1 a2 => G4 305 2 2 4 lt24 lt49 a0 a1 a2

theorem c363 : E m 3 3 4 → W m 305 3 4 → False :=
  fun a0 a1 => G4 305 3 3 4 lt34 lt49 a0 (f24 h) a1

theorem c364 : E m 0 4 5 → ¬ W m 48 1 4 → False :=
  fun a0 a1 => G2 48 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c365 : ¬ W m 48 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → ¬ E m 0 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b1 (t := 0) (drops (r := 48) (i := 4) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c366 : W m 48 1 4 → ¬ W m 48 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b1 (t := 1) (drops (r := 48) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c367 : E m 2 4 5 → ¬ W m 48 3 5 → W m 48 2 4 → False :=
  fun a0 a1 a2 => G3 48 2 4 5 lt45 lt59 a0 a1 a2

theorem c368 : W m 48 2 4 → ¬ W m 48 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → ¬ E m 2 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b1 (t := 2) (drops (r := 48) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c369 : E m 3 4 6 → W m 48 3 4 → False :=
  fun a0 a1 => G3 48 3 4 6 lt46 lt69 a0 (f25 h) a1

theorem c370 : E m 3 5 6 → W m 48 3 5 → False :=
  fun a0 a1 => G3 48 3 5 6 lt56 lt69 a0 (f25 h) a1

theorem c371 : E m 0 2 4 → W m 361 1 4 → False :=
  fun a0 a1 => G5 361 0 2 4 lt24 lt49 a0 a1 bitZero bitZero

theorem c372 : E m 0 5 7 → W m 361 1 5 → False :=
  fun a0 a1 => G1 361 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c373 : E m 1 4 5 → W m 361 2 5 → ¬ W m 361 1 4 → ¬ W m 361 1 5 → False :=
  fun a0 a1 a2 a3 => G5 361 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c374 : E m 2 5 6 → W m 361 3 5 → ¬ W m 361 2 5 → False :=
  fun a0 a1 a2 => G0 361 2 5 6 lt56 lt69 a0 a1 a2

theorem c375 : E m 3 4 5 → ¬ W m 361 3 5 → False :=
  fun a0 a1 => G1 361 3 4 5 lt45 lt59 a0 (f26 h) a1

theorem c376 : E m 0 3 4 → W m 455 1 3 → False :=
  fun a0 a1 => G0 455 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c377 : E m 0 3 4 → W m 455 1 4 → False :=
  fun a0 a1 => G5 455 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c378 : W m 455 1 5 → ¬ E m 0 0 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b22 (t := 0) (rises (r := 455) (i := 5) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c379 : E m 1 3 4 → W m 455 2 4 → ¬ W m 455 1 3 → ¬ W m 455 1 4 → False :=
  fun a0 a1 a2 a3 => G5 455 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c380 : E m 1 4 5 → W m 455 2 4 → ¬ W m 455 1 4 → False :=
  fun a0 a1 a2 => G0 455 1 4 5 lt45 lt59 a0 a1 a2

theorem c381 : E m 1 4 5 → W m 455 2 4 → ¬ W m 455 1 5 → False :=
  fun a0 a1 a2 => G1 455 1 4 5 lt45 lt59 a0 a1 a2

theorem c382 : E m 2 3 4 → W m 455 3 3 → ¬ W m 455 2 4 → False :=
  fun a0 a1 a2 => G1 455 2 3 4 lt34 lt49 a0 a1 a2

theorem c383 : E m 2 4 5 → W m 455 3 4 → ¬ W m 455 2 4 → False :=
  fun a0 a1 a2 => G0 455 2 4 5 lt45 lt59 a0 a1 a2

theorem c384 : E m 3 3 4 → ¬ W m 455 3 4 → False :=
  fun a0 a1 => G1 455 3 3 4 lt34 lt49 a0 (f27 h) a1

theorem c385 : ¬ W m 455 3 3 → ¬ E m 3 0 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 a3 => b11 (t := 3) (rises (r := 455) (i := 3) (b := 0) (by decide) (by decide) a0 (f27 h)) a1 a2 a3

theorem c386 : E m 0 3 4 → ¬ W m 104 1 4 → False :=
  fun a0 a1 => G3 104 0 3 4 lt34 lt49 a0 a1 rfl

theorem c387 : E m 0 3 5 → ¬ W m 104 1 3 → False :=
  fun a0 a1 => G2 104 0 3 5 lt35 lt59 a0 a1 rfl rfl

theorem c388 : E m 0 3 6 → ¬ W m 104 1 3 → False :=
  fun a0 a1 => G2 104 0 3 6 lt36 lt69 a0 a1 rfl rfl

theorem c389 : E m 0 4 6 → ¬ W m 104 1 6 → False :=
  fun a0 a1 => G4 104 0 4 6 lt46 lt69 a0 a1 rfl

theorem c390 : E m 0 5 6 → ¬ W m 104 1 5 → False :=
  fun a0 a1 => G2 104 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c391 : ¬ W m 104 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → ¬ E m 0 3 7 → ¬ E m 0 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b23 (t := 0) (drops (r := 104) (i := 3) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c392 : E m 1 3 4 → ¬ W m 104 2 4 → W m 104 1 3 → False :=
  fun a0 a1 a2 => G3 104 1 3 4 lt34 lt49 a0 a1 a2

theorem c393 : E m 1 3 5 → ¬ W m 104 2 3 → W m 104 1 3 → W m 104 1 5 → False :=
  fun a0 a1 a2 a3 => G2 104 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c394 : E m 1 3 6 → ¬ W m 104 2 3 → W m 104 1 3 → W m 104 1 6 → False :=
  fun a0 a1 a2 a3 => G2 104 1 3 6 lt36 lt69 a0 a1 a2 a3

theorem c395 : W m 104 1 4 → ¬ W m 104 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b1 (t := 1) (drops (r := 104) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c396 : E m 2 3 4 → ¬ W m 104 3 4 → W m 104 2 3 → False :=
  fun a0 a1 a2 => G3 104 2 3 4 lt34 lt49 a0 a1 a2

theorem c397 : E m 2 3 4 → ¬ W m 104 3 4 → W m 104 2 4 → False :=
  fun a0 a1 a2 => G4 104 2 3 4 lt34 lt49 a0 a1 a2

theorem c398 : W m 104 2 4 → ¬ W m 104 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → ¬ E m 2 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b1 (t := 2) (drops (r := 104) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c399 : E m 3 4 5 → W m 104 3 4 → False :=
  fun a0 a1 => G3 104 3 4 5 lt45 lt59 a0 (f28 h) a1

theorem c400 : E m 0 1 3 → ¬ W m 454 1 3 → False :=
  fun a0 a1 => G3 454 0 1 3 lt13 lt39 a0 a1 rfl

theorem c401 : E m 0 2 4 → ¬ W m 454 1 4 → False :=
  fun a0 a1 => G3 454 0 2 4 lt24 lt49 a0 a1 rfl

theorem c402 : W m 454 1 3 → ¬ W m 454 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b3 (t := 1) (drops (r := 454) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c403 : W m 454 1 4 → ¬ W m 454 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b24 (t := 1) (drops (r := 454) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c404 : E m 2 3 4 → ¬ W m 454 3 3 → W m 454 2 3 → W m 454 2 4 → False :=
  fun a0 a1 a2 a3 => G2 454 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c405 : W m 454 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b3 (t := 3) (drops (r := 454) (i := 3) (b := 5) (by decide) (by decide) a0 (f29 h)) a1 a2

theorem c406 : E m 0 2 3 → ¬ W m 388 1 3 → False :=
  fun a0 a1 => G3 388 0 2 3 lt23 lt39 a0 a1 rfl

theorem c407 : E m 0 2 4 → ¬ W m 388 1 4 → False :=
  fun a0 a1 => G3 388 0 2 4 lt24 lt49 a0 a1 rfl

theorem c408 : E m 0 2 5 → ¬ W m 388 1 5 → False :=
  fun a0 a1 => G3 388 0 2 5 lt25 lt59 a0 a1 rfl

theorem c409 : ¬ W m 388 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → False :=
  fun a0 a1 a2 a3 a4 => b25 (t := 0) (drops (r := 388) (i := 2) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c410 : W m 388 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b18 (t := 0) (rises (r := 388) (i := 3) (b := 2) (by decide) (by decide) bitZero a0) a1

theorem c411 : W m 388 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b0 (t := 0) (rises (r := 388) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c412 : E m 1 2 3 → ¬ W m 388 2 3 → W m 388 1 2 → False :=
  fun a0 a1 a2 => G3 388 1 2 3 lt23 lt39 a0 a1 a2

theorem c413 : E m 1 2 4 → ¬ W m 388 2 4 → W m 388 1 2 → False :=
  fun a0 a1 a2 => G3 388 1 2 4 lt24 lt49 a0 a1 a2

theorem c414 : E m 1 3 4 → ¬ W m 388 2 4 → W m 388 1 3 → False :=
  fun a0 a1 a2 => G3 388 1 3 4 lt34 lt49 a0 a1 a2

theorem c415 : E m 1 3 4 → ¬ W m 388 2 4 → W m 388 1 4 → False :=
  fun a0 a1 a2 => G4 388 1 3 4 lt34 lt49 a0 a1 a2

theorem c416 : E m 1 3 4 → W m 388 2 4 → ¬ W m 388 1 3 → ¬ W m 388 1 4 → False :=
  fun a0 a1 a2 a3 => G5 388 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c417 : E m 1 3 5 → ¬ W m 388 2 5 → W m 388 1 3 → False :=
  fun a0 a1 a2 => G3 388 1 3 5 lt35 lt59 a0 a1 a2

theorem c418 : E m 1 4 5 → ¬ W m 388 2 5 → W m 388 1 4 → False :=
  fun a0 a1 a2 => G3 388 1 4 5 lt45 lt59 a0 a1 a2

theorem c419 : W m 388 1 3 → ¬ W m 388 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 1) (drops (r := 388) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c420 : W m 388 1 4 → ¬ W m 388 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b5 (t := 1) (drops (r := 388) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c421 : W m 388 1 5 → ¬ W m 388 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b7 (t := 1) (drops (r := 388) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c422 : E m 2 2 4 → ¬ W m 388 3 4 → W m 388 2 4 → False :=
  fun a0 a1 a2 => G4 388 2 2 4 lt24 lt49 a0 a1 a2

theorem c423 : E m 2 3 4 → ¬ W m 388 3 4 → W m 388 2 3 → False :=
  fun a0 a1 a2 => G3 388 2 3 4 lt34 lt49 a0 a1 a2

theorem c424 : E m 2 3 4 → ¬ W m 388 3 4 → W m 388 2 4 → False :=
  fun a0 a1 a2 => G4 388 2 3 4 lt34 lt49 a0 a1 a2

theorem c425 : E m 2 4 5 → ¬ W m 388 3 5 → W m 388 2 4 → False :=
  fun a0 a1 a2 => G3 388 2 4 5 lt45 lt59 a0 a1 a2

theorem c426 : W m 388 2 4 → ¬ W m 388 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b5 (t := 2) (drops (r := 388) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c427 : W m 388 2 5 → ¬ W m 388 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b7 (t := 2) (drops (r := 388) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c428 : E m 3 3 4 → W m 388 3 4 → False :=
  fun a0 a1 => G4 388 3 3 4 lt34 lt49 a0 (f30 h) a1

theorem c429 : E m 3 4 5 → W m 388 3 4 → False :=
  fun a0 a1 => G3 388 3 4 5 lt45 lt59 a0 (f31 h) a1

theorem c430 : E m 3 4 5 → W m 388 3 5 → False :=
  fun a0 a1 => G4 388 3 4 5 lt45 lt59 a0 (f31 h) a1

theorem c431 : W m 388 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b7 (t := 3) (drops (r := 388) (i := 5) (b := 6) (by decide) (by decide) a0 (f31 h)) a1

theorem c432 : E m 0 2 3 → ¬ W m 380 1 2 → False :=
  fun a0 a1 => G2 380 0 2 3 lt23 lt39 a0 a1 rfl rfl

theorem c433 : E m 0 2 3 → ¬ W m 380 1 3 → False :=
  fun a0 a1 => G3 380 0 2 3 lt23 lt39 a0 a1 rfl

theorem c434 : E m 0 4 7 → W m 380 1 4 → False :=
  fun a0 a1 => G1 380 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c435 : E m 0 4 7 → ¬ W m 380 1 7 → False :=
  fun a0 a1 => G3 380 0 4 7 lt47 lt79 a0 a1 rfl

theorem c436 : E m 0 5 7 → W m 380 1 5 → False :=
  fun a0 a1 => G1 380 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c437 : E m 0 5 7 → ¬ W m 380 1 7 → False :=
  fun a0 a1 => G3 380 0 5 7 lt57 lt79 a0 a1 rfl

theorem c438 : E m 0 6 7 → W m 380 1 6 → False :=
  fun a0 a1 => G1 380 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c439 : E m 0 6 7 → ¬ W m 380 1 7 → False :=
  fun a0 a1 => G3 380 0 6 7 lt67 lt79 a0 a1 rfl

theorem c440 : W m 380 1 7 → ¬ E m 0 2 7 → ¬ E m 0 3 7 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b26 (t := 0) (rises (r := 380) (i := 7) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c441 : E m 1 2 4 → ¬ W m 380 2 4 → W m 380 1 2 → False :=
  fun a0 a1 a2 => G3 380 1 2 4 lt24 lt49 a0 a1 a2

theorem c442 : E m 1 3 4 → W m 380 2 3 → ¬ W m 380 1 4 → False :=
  fun a0 a1 a2 => G1 380 1 3 4 lt34 lt49 a0 a1 a2

theorem c443 : E m 1 3 5 → ¬ W m 380 2 5 → W m 380 1 3 → False :=
  fun a0 a1 a2 => G3 380 1 3 5 lt35 lt59 a0 a1 a2

theorem c444 : E m 1 4 5 → W m 380 2 4 → ¬ W m 380 1 5 → False :=
  fun a0 a1 a2 => G1 380 1 4 5 lt45 lt59 a0 a1 a2

theorem c445 : E m 1 4 6 → W m 380 2 4 → ¬ W m 380 1 6 → False :=
  fun a0 a1 a2 => G1 380 1 4 6 lt46 lt69 a0 a1 a2

theorem c446 : E m 1 4 7 → W m 380 2 4 → ¬ W m 380 1 7 → False :=
  fun a0 a1 a2 => G1 380 1 4 7 lt47 lt79 a0 a1 a2

theorem c447 : E m 1 5 7 → W m 380 2 5 → ¬ W m 380 1 7 → False :=
  fun a0 a1 a2 => G1 380 1 5 7 lt57 lt79 a0 a1 a2

theorem c448 : E m 1 6 7 → W m 380 2 6 → ¬ W m 380 1 7 → False :=
  fun a0 a1 a2 => G1 380 1 6 7 lt67 lt79 a0 a1 a2

theorem c449 : ¬ W m 380 1 6 → W m 380 2 6 → ¬ E m 1 2 6 → ¬ E m 1 3 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b2 (t := 1) (rises (r := 380) (i := 6) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c450 : E m 2 3 4 → W m 380 3 3 → ¬ W m 380 2 4 → False :=
  fun a0 a1 a2 => G1 380 2 3 4 lt34 lt49 a0 a1 a2

theorem c451 : E m 2 5 6 → W m 380 3 5 → ¬ W m 380 2 6 → False :=
  fun a0 a1 a2 => G1 380 2 5 6 lt56 lt69 a0 a1 a2

theorem c452 : ¬ W m 380 2 3 → W m 380 3 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b18 (t := 2) (rises (r := 380) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c453 : ¬ W m 380 2 4 → W m 380 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b0 (t := 2) (rises (r := 380) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c454 : E m 3 3 4 → ¬ W m 380 3 4 → False :=
  fun a0 a1 => G1 380 3 3 4 lt34 lt49 a0 (f32 h) a1

theorem c455 : E m 3 4 5 → ¬ W m 380 3 5 → False :=
  fun a0 a1 => G1 380 3 4 5 lt45 lt59 a0 (f33 h) a1

theorem c456 : ¬ W m 380 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b18 (t := 3) (rises (r := 380) (i := 3) (b := 2) (by decide) (by decide) a0 (f32 h)) a1

theorem c457 : E m 0 2 3 → ¬ W m 452 1 3 → False :=
  fun a0 a1 => G3 452 0 2 3 lt23 lt39 a0 a1 rfl

theorem c458 : E m 0 2 4 → ¬ W m 452 1 4 → False :=
  fun a0 a1 => G3 452 0 2 4 lt24 lt49 a0 a1 rfl

theorem c459 : E m 0 2 5 → W m 452 1 2 → False :=
  fun a0 a1 => G1 452 0 2 5 lt25 lt59 a0 a1 bitZero

theorem c460 : ¬ W m 452 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → False :=
  fun a0 a1 a2 a3 => b27 (t := 0) (drops (r := 452) (i := 2) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c461 : E m 1 2 3 → ¬ W m 452 2 3 → W m 452 1 2 → False :=
  fun a0 a1 a2 => G3 452 1 2 3 lt23 lt39 a0 a1 a2

theorem c462 : E m 1 2 4 → ¬ W m 452 2 4 → W m 452 1 2 → False :=
  fun a0 a1 a2 => G3 452 1 2 4 lt24 lt49 a0 a1 a2

theorem c463 : E m 1 3 4 → ¬ W m 452 2 4 → W m 452 1 3 → False :=
  fun a0 a1 a2 => G3 452 1 3 4 lt34 lt49 a0 a1 a2

theorem c464 : E m 1 3 4 → ¬ W m 452 2 4 → W m 452 1 4 → False :=
  fun a0 a1 a2 => G4 452 1 3 4 lt34 lt49 a0 a1 a2

theorem c465 : E m 1 3 5 → ¬ W m 452 2 5 → W m 452 1 3 → False :=
  fun a0 a1 a2 => G3 452 1 3 5 lt35 lt59 a0 a1 a2

theorem c466 : W m 452 1 2 → ¬ W m 452 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b27 (t := 1) (drops (r := 452) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c467 : W m 452 1 3 → ¬ W m 452 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b3 (t := 1) (drops (r := 452) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c468 : W m 452 1 4 → ¬ W m 452 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b24 (t := 1) (drops (r := 452) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c469 : E m 2 2 4 → ¬ W m 452 3 4 → W m 452 2 2 → False :=
  fun a0 a1 a2 => G3 452 2 2 4 lt24 lt49 a0 a1 a2

theorem c470 : E m 2 3 4 → ¬ W m 452 3 4 → W m 452 2 3 → False :=
  fun a0 a1 a2 => G3 452 2 3 4 lt34 lt49 a0 a1 a2

theorem c471 : E m 2 3 4 → ¬ W m 452 3 4 → W m 452 2 4 → False :=
  fun a0 a1 a2 => G4 452 2 3 4 lt34 lt49 a0 a1 a2

theorem c472 : W m 452 2 4 → ¬ W m 452 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b24 (t := 2) (drops (r := 452) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c473 : W m 452 2 5 → ¬ W m 452 3 5 → False :=
  fun a0 a1 => b28 (t := 2) (drops (r := 452) (i := 5) (b := 5) (by decide) (by decide) a0 a1)

theorem c474 : E m 3 2 4 → W m 452 3 4 → False :=
  fun a0 a1 => G4 452 3 2 4 lt24 lt49 a0 (f34 h) a1

theorem c475 : E m 3 3 4 → W m 452 3 4 → False :=
  fun a0 a1 => G4 452 3 3 4 lt34 lt49 a0 (f34 h) a1

theorem c476 : E m 3 4 5 → W m 452 3 4 → W m 452 3 5 → False :=
  fun a0 a1 a2 => G2 452 3 4 5 lt45 lt59 a0 (f34 h) a1 a2

theorem c477 : W m 452 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b24 (t := 3) (drops (r := 452) (i := 4) (b := 5) (by decide) (by decide) a0 (f34 h)) a1

theorem c478 : W m 502 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b29 (t := 0) (rises (r := 502) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c479 : E m 1 2 3 → W m 502 2 2 → ¬ W m 502 1 3 → False :=
  fun a0 a1 a2 => G1 502 1 2 3 lt23 lt39 a0 a1 a2

theorem c480 : ¬ W m 502 1 3 → W m 502 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b29 (t := 1) (rises (r := 502) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c481 : ¬ W m 502 2 2 → W m 502 3 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b30 (t := 2) (rises (r := 502) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c482 : ¬ W m 502 2 3 → W m 502 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b29 (t := 2) (rises (r := 502) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c483 : E m 3 2 3 → ¬ W m 502 3 3 → False :=
  fun a0 a1 => G1 502 3 2 3 lt23 lt39 a0 (f35 h) a1

theorem c484 : ¬ W m 502 3 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b30 (t := 3) (rises (r := 502) (i := 2) (b := 1) (by decide) (by decide) a0 (f35 h)) a1

theorem c485 : ¬ W m 488 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b20 (t := 0) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c486 : W m 488 1 3 → ¬ W m 488 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b20 (t := 1) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c487 : W m 488 2 3 → ¬ W m 488 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b20 (t := 2) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c488 : W m 488 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b20 (t := 3) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 (f36 h)) a1

theorem c489 : E m 0 0 1 → ¬ W m 449 1 1 → False :=
  fun a0 a1 => G3 449 0 0 1 lt01 lt19 a0 a1 rfl

theorem c490 : E m 0 0 2 → ¬ W m 449 1 2 → False :=
  fun a0 a1 => G3 449 0 0 2 lt02 lt29 a0 a1 rfl

theorem c491 : E m 0 0 3 → ¬ W m 449 1 3 → False :=
  fun a0 a1 => G3 449 0 0 3 lt03 lt39 a0 a1 rfl

theorem c492 : E m 0 0 4 → ¬ W m 449 1 4 → False :=
  fun a0 a1 => G3 449 0 0 4 lt04 lt49 a0 a1 rfl

theorem c493 : E m 1 1 4 → ¬ W m 449 2 4 → W m 449 1 1 → False :=
  fun a0 a1 a2 => G3 449 1 1 4 lt14 lt49 a0 a1 a2

theorem c494 : E m 1 2 4 → ¬ W m 449 2 4 → W m 449 1 2 → False :=
  fun a0 a1 a2 => G3 449 1 2 4 lt24 lt49 a0 a1 a2

theorem c495 : E m 1 3 4 → ¬ W m 449 2 4 → W m 449 1 3 → False :=
  fun a0 a1 a2 => G3 449 1 3 4 lt34 lt49 a0 a1 a2

theorem c496 : E m 1 3 4 → ¬ W m 449 2 4 → W m 449 1 4 → False :=
  fun a0 a1 a2 => G4 449 1 3 4 lt34 lt49 a0 a1 a2

theorem c497 : W m 449 1 4 → ¬ W m 449 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b24 (t := 1) (drops (r := 449) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c498 : E m 2 2 4 → ¬ W m 449 3 4 → W m 449 2 4 → False :=
  fun a0 a1 a2 => G4 449 2 2 4 lt24 lt49 a0 a1 a2

theorem c499 : W m 449 2 4 → ¬ W m 449 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b24 (t := 2) (drops (r := 449) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c500 : E m 3 3 4 → W m 449 3 4 → False :=
  fun a0 a1 => G4 449 3 3 4 lt34 lt49 a0 (f37 h) a1

theorem c501 : W m 449 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b24 (t := 3) (drops (r := 449) (i := 4) (b := 5) (by decide) (by decide) a0 (f37 h)) a1

theorem c502 : E m 0 5 6 → W m 437 1 5 → False :=
  fun a0 a1 => G1 437 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c503 : E m 1 4 5 → W m 437 2 4 → ¬ W m 437 1 5 → False :=
  fun a0 a1 a2 => G1 437 1 4 5 lt45 lt59 a0 a1 a2

theorem c504 : E m 2 3 4 → W m 437 3 3 → ¬ W m 437 2 4 → False :=
  fun a0 a1 a2 => G1 437 2 3 4 lt34 lt49 a0 a1 a2

theorem c505 : E m 3 3 5 → ¬ W m 437 3 3 → False :=
  fun a0 a1 => G0 437 3 3 5 lt35 lt59 a0 (f38 h) a1

theorem c506 : E m 3 3 6 → ¬ W m 437 3 3 → False :=
  fun a0 a1 => G0 437 3 3 6 lt36 lt69 a0 (f38 h) a1

theorem c507 : E m 0 2 7 → W m 382 1 2 → False :=
  fun a0 a1 => G1 382 0 2 7 lt27 lt79 a0 a1 bitZero

theorem c508 : E m 0 6 7 → W m 382 1 6 → False :=
  fun a0 a1 => G1 382 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c509 : E m 1 4 6 → W m 382 2 4 → ¬ W m 382 1 6 → False :=
  fun a0 a1 a2 => G1 382 1 4 6 lt46 lt69 a0 a1 a2

theorem c510 : ¬ W m 382 1 2 → W m 382 2 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b30 (t := 1) (rises (r := 382) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c511 : E m 2 2 4 → W m 382 3 2 → ¬ W m 382 2 4 → False :=
  fun a0 a1 a2 => G1 382 2 2 4 lt24 lt49 a0 a1 a2

theorem c512 : ¬ W m 382 2 2 → W m 382 3 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b30 (t := 2) (rises (r := 382) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c513 : E m 3 2 3 → ¬ W m 382 3 2 → False :=
  fun a0 a1 => G0 382 3 2 3 lt23 lt39 a0 (f39 h) a1

theorem c514 : E m 3 2 6 → ¬ W m 382 3 2 → False :=
  fun a0 a1 => G0 382 3 2 6 lt26 lt69 a0 (f39 h) a1

theorem c515 : E m 0 2 3 → W m 486 1 2 → False :=
  fun a0 a1 => G1 486 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c516 : E m 0 3 4 → W m 486 1 3 → False :=
  fun a0 a1 => G0 486 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c517 : E m 0 3 4 → W m 486 1 4 → False :=
  fun a0 a1 => G5 486 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c518 : W m 486 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b31 (t := 0) (rises (r := 486) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c519 : E m 1 2 4 → W m 486 2 2 → ¬ W m 486 1 4 → False :=
  fun a0 a1 a2 => G1 486 1 2 4 lt24 lt49 a0 a1 a2

theorem c520 : E m 1 2 4 → W m 486 2 4 → ¬ W m 486 1 2 → ¬ W m 486 1 4 → False :=
  fun a0 a1 a2 a3 => G5 486 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c521 : ¬ W m 486 1 3 → W m 486 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b29 (t := 1) (rises (r := 486) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c522 : ¬ W m 486 1 4 → W m 486 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b31 (t := 1) (rises (r := 486) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c523 : E m 2 2 3 → W m 486 3 3 → ¬ W m 486 2 2 → ¬ W m 486 2 3 → False :=
  fun a0 a1 a2 a3 => G5 486 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c524 : ¬ W m 486 2 4 → W m 486 3 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b31 (t := 2) (rises (r := 486) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c525 : E m 3 3 4 → ¬ W m 486 3 4 → False :=
  fun a0 a1 => G1 486 3 3 4 lt34 lt49 a0 (f40 h) a1

theorem c526 : ¬ W m 486 3 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 => b29 (t := 3) (rises (r := 486) (i := 3) (b := 1) (by decide) (by decide) a0 (f40 h)) a1 a2

theorem c527 : E m 0 0 1 → ¬ W m 481 1 1 → False :=
  fun a0 a1 => G3 481 0 0 1 lt01 lt19 a0 a1 rfl

theorem c528 : E m 0 1 3 → W m 481 1 3 → False :=
  fun a0 a1 => G5 481 0 1 3 lt13 lt39 a0 a1 bitZero bitZero

theorem c529 : E m 0 1 4 → W m 481 1 4 → False :=
  fun a0 a1 => G5 481 0 1 4 lt14 lt49 a0 a1 bitZero bitZero

theorem c530 : E m 0 2 3 → W m 481 1 3 → False :=
  fun a0 a1 => G5 481 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c531 : E m 0 2 4 → W m 481 1 2 → False :=
  fun a0 a1 => G0 481 0 2 4 lt24 lt49 a0 a1 bitZero

theorem c532 : E m 0 2 4 → W m 481 1 4 → False :=
  fun a0 a1 => G5 481 0 2 4 lt24 lt49 a0 a1 bitZero bitZero

theorem c533 : W m 481 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b11 (t := 0) (rises (r := 481) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c534 : W m 481 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b8 (t := 0) (rises (r := 481) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c535 : E m 1 1 3 → ¬ W m 481 2 3 → W m 481 1 1 → False :=
  fun a0 a1 a2 => G3 481 1 1 3 lt13 lt39 a0 a1 a2

theorem c536 : E m 1 2 3 → W m 481 2 3 → ¬ W m 481 1 2 → ¬ W m 481 1 3 → False :=
  fun a0 a1 a2 a3 => G5 481 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c537 : E m 1 3 4 → W m 481 2 4 → ¬ W m 481 1 3 → ¬ W m 481 1 4 → False :=
  fun a0 a1 a2 a3 => G5 481 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c538 : ¬ W m 481 1 4 → W m 481 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b8 (t := 1) (rises (r := 481) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c539 : E m 2 3 4 → W m 481 3 4 → ¬ W m 481 2 3 → ¬ W m 481 2 4 → False :=
  fun a0 a1 a2 a3 => G5 481 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c540 : W m 481 2 3 → ¬ W m 481 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b20 (t := 2) (drops (r := 481) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c541 : ¬ W m 481 2 4 → W m 481 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b8 (t := 2) (rises (r := 481) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c542 : W m 481 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b20 (t := 3) (drops (r := 481) (i := 3) (b := 4) (by decide) (by decide) a0 (f41 h)) a1

theorem c543 : ¬ W m 481 3 4 → ¬ E m 3 0 4 → ¬ E m 3 1 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b8 (t := 3) (rises (r := 481) (i := 4) (b := 0) (by decide) (by decide) a0 (f42 h)) a1 a2 a3 a4

theorem c544 : E m 0 3 4 → ¬ W m 120 1 3 → False :=
  fun a0 a1 => G2 120 0 3 4 lt34 lt49 a0 a1 rfl rfl

theorem c545 : E m 0 3 5 → ¬ W m 120 1 3 → False :=
  fun a0 a1 => G2 120 0 3 5 lt35 lt59 a0 a1 rfl rfl

theorem c546 : E m 0 3 7 → W m 120 1 3 → False :=
  fun a0 a1 => G1 120 0 3 7 lt37 lt79 a0 a1 bitZero

theorem c547 : E m 0 3 8 → W m 120 1 3 → False :=
  fun a0 a1 => G1 120 0 3 8 lt38 lt89 a0 a1 bitZero

theorem c548 : E m 0 4 6 → ¬ W m 120 1 4 → False :=
  fun a0 a1 => G2 120 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c549 : E m 0 4 7 → W m 120 1 4 → False :=
  fun a0 a1 => G1 120 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c550 : E m 0 4 8 → W m 120 1 4 → False :=
  fun a0 a1 => G1 120 0 4 8 lt48 lt89 a0 a1 bitZero

theorem c551 : E m 0 5 6 → ¬ W m 120 1 5 → False :=
  fun a0 a1 => G2 120 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c552 : ¬ W m 120 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → ¬ E m 0 3 7 → ¬ E m 0 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b23 (t := 0) (drops (r := 120) (i := 3) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c553 : ¬ W m 120 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → ¬ E m 0 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b1 (t := 0) (drops (r := 120) (i := 4) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c554 : E m 1 3 4 → ¬ W m 120 2 3 → W m 120 1 3 → W m 120 1 4 → False :=
  fun a0 a1 a2 a3 => G2 120 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c555 : E m 1 4 5 → ¬ W m 120 2 4 → W m 120 1 4 → W m 120 1 5 → False :=
  fun a0 a1 a2 a3 => G2 120 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c556 : W m 120 1 3 → ¬ W m 120 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → ¬ E m 1 3 7 → ¬ E m 1 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b23 (t := 1) (drops (r := 120) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c557 : W m 120 1 4 → ¬ W m 120 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b1 (t := 1) (drops (r := 120) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c558 : W m 120 2 3 → ¬ W m 120 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → ¬ E m 2 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b23 (t := 2) (drops (r := 120) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c559 : W m 120 2 4 → ¬ W m 120 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → ¬ E m 2 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b1 (t := 2) (drops (r := 120) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c560 : E m 3 3 4 → W m 120 3 3 → False :=
  fun a0 a1 => G3 120 3 3 4 lt34 lt49 a0 (f43 h) a1

theorem c561 : E m 3 3 4 → W m 120 3 4 → False :=
  fun a0 a1 => G4 120 3 3 4 lt34 lt49 a0 (f43 h) a1

theorem c562 : W m 120 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → ¬ E m 3 3 6 → ¬ E m 3 3 7 → ¬ E m 3 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b23 (t := 3) (drops (r := 120) (i := 3) (b := 8) (by decide) (by decide) a0 (f44 h)) a1 a2 a3 a4 a5

theorem c563 : E m 0 2 3 → ¬ W m 420 1 3 → False :=
  fun a0 a1 => G3 420 0 2 3 lt23 lt39 a0 a1 rfl

theorem c564 : E m 0 2 4 → ¬ W m 420 1 4 → False :=
  fun a0 a1 => G3 420 0 2 4 lt24 lt49 a0 a1 rfl

theorem c565 : E m 0 2 5 → ¬ W m 420 1 2 → False :=
  fun a0 a1 => G2 420 0 2 5 lt25 lt59 a0 a1 rfl rfl

theorem c566 : E m 0 2 5 → ¬ W m 420 1 5 → False :=
  fun a0 a1 => G3 420 0 2 5 lt25 lt59 a0 a1 rfl

theorem c567 : ¬ W m 420 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b7 (t := 0) (drops (r := 420) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c568 : E m 1 2 3 → ¬ W m 420 2 3 → W m 420 1 2 → False :=
  fun a0 a1 a2 => G3 420 1 2 3 lt23 lt39 a0 a1 a2

theorem c569 : E m 1 2 4 → ¬ W m 420 2 4 → W m 420 1 2 → False :=
  fun a0 a1 a2 => G3 420 1 2 4 lt24 lt49 a0 a1 a2

theorem c570 : E m 1 3 5 → ¬ W m 420 2 3 → W m 420 1 3 → W m 420 1 5 → False :=
  fun a0 a1 a2 a3 => G2 420 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c571 : E m 1 3 5 → ¬ W m 420 2 5 → W m 420 1 5 → False :=
  fun a0 a1 a2 => G4 420 1 3 5 lt35 lt59 a0 a1 a2

theorem c572 : E m 1 4 5 → ¬ W m 420 2 4 → W m 420 1 4 → W m 420 1 5 → False :=
  fun a0 a1 a2 a3 => G2 420 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c573 : E m 1 5 6 → ¬ W m 420 2 6 → W m 420 1 5 → False :=
  fun a0 a1 a2 => G3 420 1 5 6 lt56 lt69 a0 a1 a2

theorem c574 : W m 420 1 5 → ¬ W m 420 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b7 (t := 1) (drops (r := 420) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c575 : E m 2 3 4 → ¬ W m 420 3 4 → W m 420 2 3 → False :=
  fun a0 a1 a2 => G3 420 2 3 4 lt34 lt49 a0 a1 a2

theorem c576 : E m 2 3 4 → ¬ W m 420 3 4 → W m 420 2 4 → False :=
  fun a0 a1 a2 => G4 420 2 3 4 lt34 lt49 a0 a1 a2

theorem c577 : E m 2 5 6 → W m 420 3 5 → ¬ W m 420 2 6 → False :=
  fun a0 a1 a2 => G1 420 2 5 6 lt56 lt69 a0 a1 a2

theorem c578 : E m 2 5 6 → ¬ W m 420 3 6 → W m 420 2 5 → False :=
  fun a0 a1 a2 => G3 420 2 5 6 lt56 lt69 a0 a1 a2

theorem c579 : W m 420 2 4 → ¬ W m 420 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b5 (t := 2) (drops (r := 420) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c580 : W m 420 2 6 → ¬ W m 420 3 6 → False :=
  fun a0 a1 => b32 (t := 2) (drops (r := 420) (i := 6) (b := 6) (by decide) (by decide) a0 a1)

theorem c581 : E m 3 3 4 → W m 420 3 4 → False :=
  fun a0 a1 => G4 420 3 3 4 lt34 lt49 a0 (f45 h) a1

theorem c582 : E m 3 4 6 → W m 420 3 4 → W m 420 3 6 → False :=
  fun a0 a1 a2 => G2 420 3 4 6 lt46 lt69 a0 (f45 h) a1 a2

theorem c583 : W m 420 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b5 (t := 3) (drops (r := 420) (i := 4) (b := 6) (by decide) (by decide) a0 (f45 h)) a1 a2

theorem c584 : ¬ W m 420 3 5 → ¬ E m 3 2 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 a3 => b33 (t := 3) (rises (r := 420) (i := 5) (b := 2) (by decide) (by decide) a0 (f46 h)) a1 a2 a3

theorem c585 : E m 0 2 3 → ¬ W m 292 1 3 → False :=
  fun a0 a1 => G3 292 0 2 3 lt23 lt39 a0 a1 rfl

theorem c586 : E m 0 2 4 → ¬ W m 292 1 4 → False :=
  fun a0 a1 => G3 292 0 2 4 lt24 lt49 a0 a1 rfl

theorem c587 : E m 0 2 5 → ¬ W m 292 1 2 → False :=
  fun a0 a1 => G2 292 0 2 5 lt25 lt59 a0 a1 rfl rfl

theorem c588 : E m 0 5 6 → ¬ W m 292 1 6 → False :=
  fun a0 a1 => G3 292 0 5 6 lt56 lt69 a0 a1 rfl

theorem c589 : ¬ W m 292 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b13 (t := 0) (drops (r := 292) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c590 : E m 1 2 3 → ¬ W m 292 2 3 → W m 292 1 2 → False :=
  fun a0 a1 a2 => G3 292 1 2 3 lt23 lt39 a0 a1 a2

theorem c591 : E m 1 2 4 → ¬ W m 292 2 4 → W m 292 1 2 → False :=
  fun a0 a1 a2 => G3 292 1 2 4 lt24 lt49 a0 a1 a2

theorem c592 : E m 1 2 6 → ¬ W m 292 2 6 → W m 292 1 6 → False :=
  fun a0 a1 a2 => G4 292 1 2 6 lt26 lt69 a0 a1 a2

theorem c593 : E m 1 3 5 → ¬ W m 292 2 3 → W m 292 1 3 → W m 292 1 5 → False :=
  fun a0 a1 a2 a3 => G2 292 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c594 : E m 1 3 5 → ¬ W m 292 2 5 → W m 292 1 3 → False :=
  fun a0 a1 a2 => G3 292 1 3 5 lt35 lt59 a0 a1 a2

theorem c595 : E m 1 3 6 → ¬ W m 292 2 6 → W m 292 1 6 → False :=
  fun a0 a1 a2 => G4 292 1 3 6 lt36 lt69 a0 a1 a2

theorem c596 : E m 1 4 5 → ¬ W m 292 2 5 → W m 292 1 4 → False :=
  fun a0 a1 a2 => G3 292 1 4 5 lt45 lt59 a0 a1 a2

theorem c597 : W m 292 1 6 → ¬ W m 292 2 6 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 => b14 (t := 1) (drops (r := 292) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c598 : E m 2 3 4 → ¬ W m 292 3 4 → W m 292 2 3 → False :=
  fun a0 a1 a2 => G3 292 2 3 4 lt34 lt49 a0 a1 a2

theorem c599 : E m 2 5 6 → ¬ W m 292 3 5 → W m 292 2 5 → W m 292 2 6 → False :=
  fun a0 a1 a2 a3 => G2 292 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c600 : W m 292 2 4 → ¬ W m 292 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b15 (t := 2) (drops (r := 292) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c601 : E m 3 4 5 → W m 292 3 4 → False :=
  fun a0 a1 => G3 292 3 4 5 lt45 lt59 a0 (f47 h) a1

theorem c602 : E m 3 4 5 → W m 292 3 5 → False :=
  fun a0 a1 => G4 292 3 4 5 lt45 lt59 a0 (f47 h) a1

theorem c603 : W m 292 3 5 → ¬ E m 3 5 6 → ¬ E m 3 5 7 → False :=
  fun a0 a1 a2 => b13 (t := 3) (drops (r := 292) (i := 5) (b := 7) (by decide) (by decide) a0 (f47 h)) a1 a2

theorem c604 : E m 0 2 3 → ¬ W m 260 1 3 → False :=
  fun a0 a1 => G3 260 0 2 3 lt23 lt39 a0 a1 rfl

theorem c605 : E m 0 2 4 → ¬ W m 260 1 4 → False :=
  fun a0 a1 => G3 260 0 2 4 lt24 lt49 a0 a1 rfl

theorem c606 : E m 1 3 4 → ¬ W m 260 2 4 → W m 260 1 3 → False :=
  fun a0 a1 a2 => G3 260 1 3 4 lt34 lt49 a0 a1 a2

theorem c607 : E m 1 3 5 → ¬ W m 260 2 5 → W m 260 1 3 → False :=
  fun a0 a1 a2 => G3 260 1 3 5 lt35 lt59 a0 a1 a2

theorem c608 : E m 1 4 5 → ¬ W m 260 2 5 → W m 260 1 4 → False :=
  fun a0 a1 a2 => G3 260 1 4 5 lt45 lt59 a0 a1 a2

theorem c609 : W m 260 1 4 → ¬ W m 260 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b15 (t := 1) (drops (r := 260) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c610 : E m 2 4 5 → ¬ W m 260 3 5 → W m 260 2 4 → False :=
  fun a0 a1 a2 => G3 260 2 4 5 lt45 lt59 a0 a1 a2

theorem c611 : E m 2 5 6 → ¬ W m 260 3 6 → W m 260 2 5 → False :=
  fun a0 a1 a2 => G3 260 2 5 6 lt56 lt69 a0 a1 a2

theorem c612 : E m 3 2 6 → W m 260 3 6 → False :=
  fun a0 a1 => G4 260 3 2 6 lt26 lt69 a0 (f48 h) a1

theorem c613 : E m 3 3 6 → W m 260 3 6 → False :=
  fun a0 a1 => G4 260 3 3 6 lt36 lt69 a0 (f48 h) a1

theorem c614 : E m 3 5 6 → W m 260 3 5 → False :=
  fun a0 a1 => G3 260 3 5 6 lt56 lt69 a0 (f48 h) a1

theorem c615 : W m 260 3 6 → ¬ E m 3 6 7 → False :=
  fun a0 a1 => b14 (t := 3) (drops (r := 260) (i := 6) (b := 7) (by decide) (by decide) a0 (f48 h)) a1

theorem c616 : E m 0 2 3 → ¬ W m 124 1 3 → False :=
  fun a0 a1 => G3 124 0 2 3 lt23 lt39 a0 a1 rfl

theorem c617 : E m 0 2 4 → ¬ W m 124 1 2 → False :=
  fun a0 a1 => G2 124 0 2 4 lt24 lt49 a0 a1 rfl rfl

theorem c618 : E m 0 2 4 → ¬ W m 124 1 4 → False :=
  fun a0 a1 => G3 124 0 2 4 lt24 lt49 a0 a1 rfl

theorem c619 : E m 0 4 6 → ¬ W m 124 1 4 → False :=
  fun a0 a1 => G2 124 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c620 : E m 0 5 6 → ¬ W m 124 1 5 → False :=
  fun a0 a1 => G2 124 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c621 : E m 1 2 3 → ¬ W m 124 2 3 → W m 124 1 2 → False :=
  fun a0 a1 a2 => G3 124 1 2 3 lt23 lt39 a0 a1 a2

theorem c622 : E m 1 3 4 → ¬ W m 124 2 3 → W m 124 1 3 → W m 124 1 4 → False :=
  fun a0 a1 a2 a3 => G2 124 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c623 : E m 1 4 5 → ¬ W m 124 2 4 → W m 124 1 4 → W m 124 1 5 → False :=
  fun a0 a1 a2 a3 => G2 124 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c624 : E m 2 3 4 → ¬ W m 124 3 3 → W m 124 2 3 → W m 124 2 4 → False :=
  fun a0 a1 a2 a3 => G2 124 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c625 : W m 124 2 3 → ¬ W m 124 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → ¬ E m 2 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b23 (t := 2) (drops (r := 124) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c626 : E m 3 2 3 → W m 124 3 3 → False :=
  fun a0 a1 => G4 124 3 2 3 lt23 lt39 a0 (f49 h) a1

theorem c627 : W m 124 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → ¬ E m 3 3 6 → ¬ E m 3 3 7 → ¬ E m 3 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b23 (t := 3) (drops (r := 124) (i := 3) (b := 8) (by decide) (by decide) a0 (f49 h)) a1 a2 a3 a4 a5

theorem c628 : E m 0 2 5 → ¬ W m 364 1 2 → False :=
  fun a0 a1 => G2 364 0 2 5 lt25 lt59 a0 a1 rfl rfl

theorem c629 : E m 0 2 6 → ¬ W m 364 1 2 → False :=
  fun a0 a1 => G2 364 0 2 6 lt26 lt69 a0 a1 rfl rfl

theorem c630 : E m 0 3 4 → ¬ W m 364 1 4 → False :=
  fun a0 a1 => G3 364 0 3 4 lt34 lt49 a0 a1 rfl

theorem c631 : E m 0 5 7 → W m 364 1 5 → False :=
  fun a0 a1 => G1 364 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c632 : ¬ W m 364 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → ¬ E m 0 2 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b34 (t := 0) (drops (r := 364) (i := 2) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c633 : W m 364 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b0 (t := 0) (rises (r := 364) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c634 : E m 1 2 4 → ¬ W m 364 2 2 → W m 364 1 2 → W m 364 1 4 → False :=
  fun a0 a1 a2 a3 => G2 364 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c635 : E m 1 3 5 → W m 364 2 3 → ¬ W m 364 1 5 → False :=
  fun a0 a1 a2 => G1 364 1 3 5 lt35 lt59 a0 a1 a2

theorem c636 : E m 1 4 5 → W m 364 2 4 → ¬ W m 364 1 5 → False :=
  fun a0 a1 a2 => G1 364 1 4 5 lt45 lt59 a0 a1 a2

theorem c637 : ¬ W m 364 1 4 → W m 364 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b0 (t := 1) (rises (r := 364) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c638 : E m 2 3 4 → W m 364 3 4 → ¬ W m 364 2 3 → ¬ W m 364 2 4 → False :=
  fun a0 a1 a2 a3 => G5 364 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c639 : W m 364 2 2 → ¬ W m 364 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → ¬ E m 2 2 7 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b34 (t := 2) (drops (r := 364) (i := 2) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c640 : ¬ W m 364 2 4 → W m 364 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b0 (t := 2) (rises (r := 364) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c641 : E m 3 2 3 → W m 364 3 2 → False :=
  fun a0 a1 => G3 364 3 2 3 lt23 lt39 a0 (f50 h) a1

theorem c642 : E m 3 4 5 → ¬ W m 364 3 4 → False :=
  fun a0 a1 => G0 364 3 4 5 lt45 lt59 a0 (f51 h) a1

theorem c643 : E m 3 4 6 → ¬ W m 364 3 4 → False :=
  fun a0 a1 => G0 364 3 4 6 lt46 lt69 a0 (f51 h) a1

theorem c644 : E m 0 2 3 → ¬ W m 324 1 3 → False :=
  fun a0 a1 => G3 324 0 2 3 lt23 lt39 a0 a1 rfl

theorem c645 : E m 0 2 4 → ¬ W m 324 1 4 → False :=
  fun a0 a1 => G3 324 0 2 4 lt24 lt49 a0 a1 rfl

theorem c646 : E m 0 2 6 → ¬ W m 324 1 2 → False :=
  fun a0 a1 => G2 324 0 2 6 lt26 lt69 a0 a1 rfl rfl

theorem c647 : E m 0 3 6 → ¬ W m 324 1 6 → False :=
  fun a0 a1 => G4 324 0 3 6 lt36 lt69 a0 a1 rfl

theorem c648 : ¬ W m 324 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b14 (t := 0) (drops (r := 324) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c649 : E m 1 2 3 → ¬ W m 324 2 3 → W m 324 1 2 → False :=
  fun a0 a1 a2 => G3 324 1 2 3 lt23 lt39 a0 a1 a2

theorem c650 : E m 1 2 4 → ¬ W m 324 2 4 → W m 324 1 2 → False :=
  fun a0 a1 a2 => G3 324 1 2 4 lt24 lt49 a0 a1 a2

theorem c651 : E m 1 3 6 → ¬ W m 324 2 3 → W m 324 1 3 → W m 324 1 6 → False :=
  fun a0 a1 a2 a3 => G2 324 1 3 6 lt36 lt69 a0 a1 a2 a3

theorem c652 : E m 1 4 6 → ¬ W m 324 2 4 → W m 324 1 4 → W m 324 1 6 → False :=
  fun a0 a1 a2 a3 => G2 324 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c653 : E m 2 3 4 → ¬ W m 324 3 4 → W m 324 2 3 → False :=
  fun a0 a1 a2 => G3 324 2 3 4 lt34 lt49 a0 a1 a2

theorem c654 : E m 2 3 4 → ¬ W m 324 3 4 → W m 324 2 4 → False :=
  fun a0 a1 a2 => G4 324 2 3 4 lt34 lt49 a0 a1 a2

theorem c655 : E m 3 4 5 → W m 324 3 4 → False :=
  fun a0 a1 => G3 324 3 4 5 lt45 lt59 a0 (f52 h) a1

theorem c656 : E m 0 4 5 → ¬ W m 432 1 4 → False :=
  fun a0 a1 => G2 432 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c657 : E m 0 4 6 → W m 432 1 4 → False :=
  fun a0 a1 => G1 432 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c658 : E m 0 5 6 → W m 432 1 5 → False :=
  fun a0 a1 => G1 432 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c659 : ¬ W m 432 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b5 (t := 0) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c660 : ¬ W m 432 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b7 (t := 0) (drops (r := 432) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c661 : W m 432 1 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 => b35 (t := 0) (rises (r := 432) (i := 6) (b := 4) (by decide) (by decide) bitZero a0) a1 a2

theorem c662 : E m 1 4 5 → ¬ W m 432 2 4 → W m 432 1 4 → W m 432 1 5 → False :=
  fun a0 a1 a2 a3 => G2 432 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c663 : E m 1 4 6 → W m 432 2 4 → ¬ W m 432 1 4 → False :=
  fun a0 a1 a2 => G0 432 1 4 6 lt46 lt69 a0 a1 a2

theorem c664 : E m 1 4 6 → W m 432 2 4 → ¬ W m 432 1 6 → False :=
  fun a0 a1 a2 => G1 432 1 4 6 lt46 lt69 a0 a1 a2

theorem c665 : E m 1 5 6 → ¬ W m 432 2 6 → W m 432 1 5 → False :=
  fun a0 a1 a2 => G3 432 1 5 6 lt56 lt69 a0 a1 a2

theorem c666 : W m 432 1 4 → ¬ W m 432 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b5 (t := 1) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c667 : ¬ W m 432 1 5 → W m 432 2 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b36 (t := 1) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c668 : ¬ W m 432 1 6 → W m 432 2 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 => b35 (t := 1) (rises (r := 432) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c669 : E m 2 5 6 → W m 432 3 5 → ¬ W m 432 2 6 → False :=
  fun a0 a1 a2 => G1 432 2 5 6 lt56 lt69 a0 a1 a2

theorem c670 : E m 2 5 6 → ¬ W m 432 3 6 → W m 432 2 5 → False :=
  fun a0 a1 a2 => G3 432 2 5 6 lt56 lt69 a0 a1 a2

theorem c671 : W m 432 2 4 → ¬ W m 432 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b5 (t := 2) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c672 : ¬ W m 432 2 4 → W m 432 3 4 → False :=
  fun a0 a1 => b37 (t := 2) (rises (r := 432) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c673 : ¬ W m 432 2 5 → W m 432 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b36 (t := 2) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c674 : W m 432 2 6 → ¬ W m 432 3 6 → False :=
  fun a0 a1 => b32 (t := 2) (drops (r := 432) (i := 6) (b := 6) (by decide) (by decide) a0 a1)

theorem c675 : E m 3 4 5 → ¬ W m 432 3 4 → ¬ W m 432 3 5 → False :=
  fun a0 a1 a2 => G5 432 3 4 5 lt45 lt59 a0 (f53 h) a1 a2

theorem c676 : E m 3 4 6 → W m 432 3 4 → W m 432 3 6 → False :=
  fun a0 a1 a2 => G2 432 3 4 6 lt46 lt69 a0 (f54 h) a1 a2

theorem c677 : E m 3 5 6 → ¬ W m 432 3 5 → False :=
  fun a0 a1 => G0 432 3 5 6 lt56 lt69 a0 (f53 h) a1

theorem c678 : W m 432 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b5 (t := 3) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 (f54 h)) a1 a2

theorem c679 : ¬ W m 432 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b36 (t := 3) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 (f53 h)) a1

theorem c680 : E m 0 2 3 → ¬ W m 484 1 3 → False :=
  fun a0 a1 => G3 484 0 2 3 lt23 lt39 a0 a1 rfl

theorem c681 : E m 0 2 4 → ¬ W m 484 1 4 → False :=
  fun a0 a1 => G3 484 0 2 4 lt24 lt49 a0 a1 rfl

theorem c682 : E m 0 3 4 → W m 484 1 3 → False :=
  fun a0 a1 => G0 484 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c683 : E m 0 3 4 → W m 484 1 4 → False :=
  fun a0 a1 => G5 484 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c684 : ¬ W m 484 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b19 (t := 0) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c685 : W m 484 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b18 (t := 0) (rises (r := 484) (i := 3) (b := 2) (by decide) (by decide) bitZero a0) a1

theorem c686 : W m 484 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b0 (t := 0) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c687 : E m 1 2 3 → ¬ W m 484 2 3 → W m 484 1 2 → False :=
  fun a0 a1 a2 => G3 484 1 2 3 lt23 lt39 a0 a1 a2

theorem c688 : E m 1 3 4 → ¬ W m 484 2 4 → W m 484 1 3 → False :=
  fun a0 a1 a2 => G3 484 1 3 4 lt34 lt49 a0 a1 a2

theorem c689 : E m 1 3 4 → ¬ W m 484 2 4 → W m 484 1 4 → False :=
  fun a0 a1 a2 => G4 484 1 3 4 lt34 lt49 a0 a1 a2

theorem c690 : E m 1 3 4 → W m 484 2 4 → ¬ W m 484 1 3 → ¬ W m 484 1 4 → False :=
  fun a0 a1 a2 a3 => G5 484 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c691 : W m 484 1 2 → ¬ W m 484 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b19 (t := 1) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c692 : ¬ W m 484 1 3 → W m 484 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b18 (t := 1) (rises (r := 484) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c693 : ¬ W m 484 1 4 → W m 484 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b0 (t := 1) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c694 : E m 2 2 3 → W m 484 3 2 → ¬ W m 484 2 3 → False :=
  fun a0 a1 a2 => G1 484 2 2 3 lt23 lt39 a0 a1 a2

theorem c695 : E m 2 2 3 → ¬ W m 484 3 3 → W m 484 2 2 → False :=
  fun a0 a1 a2 => G3 484 2 2 3 lt23 lt39 a0 a1 a2

theorem c696 : E m 2 3 4 → W m 484 3 4 → ¬ W m 484 2 3 → ¬ W m 484 2 4 → False :=
  fun a0 a1 a2 a3 => G5 484 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c697 : W m 484 2 2 → ¬ W m 484 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b19 (t := 2) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c698 : W m 484 2 3 → ¬ W m 484 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b20 (t := 2) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c699 : W m 484 2 4 → ¬ W m 484 3 4 → False :=
  fun a0 a1 => b21 (t := 2) (drops (r := 484) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c700 : ¬ W m 484 2 4 → W m 484 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b0 (t := 2) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c701 : E m 3 2 3 → W m 484 3 2 → False :=
  fun a0 a1 => G3 484 3 2 3 lt23 lt39 a0 (f55 h) a1

theorem c702 : E m 3 2 4 → ¬ W m 484 3 2 → ¬ W m 484 3 4 → False :=
  fun a0 a1 a2 => G5 484 3 2 4 lt24 lt49 a0 (f56 h) a1 a2

theorem c703 : W m 484 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b20 (t := 3) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 (f55 h)) a1

theorem c704 : ¬ W m 484 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b0 (t := 3) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 (f56 h)) a1 a2

theorem c705 : E m 0 0 4 → ¬ W m 353 1 4 → False :=
  fun a0 a1 => G3 353 0 0 4 lt04 lt49 a0 a1 rfl

theorem c706 : E m 0 5 6 → ¬ W m 353 1 5 → False :=
  fun a0 a1 => G2 353 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c707 : E m 1 4 5 → ¬ W m 353 2 4 → W m 353 1 4 → W m 353 1 5 → False :=
  fun a0 a1 a2 a3 => G2 353 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c708 : E m 2 2 4 → ¬ W m 353 3 4 → W m 353 2 4 → False :=
  fun a0 a1 a2 => G4 353 2 2 4 lt24 lt49 a0 a1 a2

theorem c709 : E m 3 3 4 → W m 353 3 4 → False :=
  fun a0 a1 => G4 353 3 3 4 lt34 lt49 a0 (f57 h) a1

theorem c710 : E m 0 3 4 → W m 494 1 3 → False :=
  fun a0 a1 => G1 494 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c711 : W m 494 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b31 (t := 0) (rises (r := 494) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c712 : E m 1 3 4 → W m 494 2 3 → ¬ W m 494 1 4 → False :=
  fun a0 a1 a2 => G1 494 1 3 4 lt34 lt49 a0 a1 a2

theorem c713 : ¬ W m 494 1 3 → W m 494 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b29 (t := 1) (rises (r := 494) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c714 : ¬ W m 494 1 4 → W m 494 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b31 (t := 1) (rises (r := 494) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c715 : E m 2 2 3 → W m 494 3 2 → ¬ W m 494 2 3 → False :=
  fun a0 a1 a2 => G1 494 2 2 3 lt23 lt39 a0 a1 a2

theorem c716 : E m 2 2 4 → W m 494 3 2 → ¬ W m 494 2 4 → False :=
  fun a0 a1 a2 => G1 494 2 2 4 lt24 lt49 a0 a1 a2

theorem c717 : E m 2 3 4 → W m 494 3 3 → ¬ W m 494 2 4 → False :=
  fun a0 a1 a2 => G1 494 2 3 4 lt34 lt49 a0 a1 a2

theorem c718 : ¬ W m 494 2 3 → W m 494 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b29 (t := 2) (rises (r := 494) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c719 : E m 3 2 3 → ¬ W m 494 3 3 → False :=
  fun a0 a1 => G1 494 3 2 3 lt23 lt39 a0 (f58 h) a1

theorem c720 : ¬ W m 494 3 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b30 (t := 3) (rises (r := 494) (i := 2) (b := 1) (by decide) (by decide) a0 (f58 h)) a1

theorem c721 : ¬ W m 500 1 2 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b38 (t := 0) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) rfl a0) a1

theorem c722 : W m 500 1 2 → ¬ W m 500 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b38 (t := 1) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c723 : W m 500 2 2 → ¬ W m 500 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b38 (t := 2) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c724 : W m 500 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b38 (t := 3) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 (f59 h)) a1

theorem c725 : E m 0 1 4 → W m 365 1 4 → False :=
  fun a0 a1 => G5 365 0 1 4 lt14 lt49 a0 a1 bitZero bitZero

theorem c726 : E m 0 6 7 → W m 365 1 6 → False :=
  fun a0 a1 => G1 365 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c727 : E m 1 4 6 → W m 365 2 6 → ¬ W m 365 1 4 → ¬ W m 365 1 6 → False :=
  fun a0 a1 a2 a3 => G5 365 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c728 : E m 2 3 6 → W m 365 3 3 → ¬ W m 365 2 6 → False :=
  fun a0 a1 a2 => G1 365 2 3 6 lt36 lt69 a0 a1 a2

theorem c729 : E m 3 3 4 → ¬ W m 365 3 3 → False :=
  fun a0 a1 => G0 365 3 3 4 lt34 lt49 a0 (f60 h) a1

theorem c730 : E m 0 0 2 → ¬ W m 257 1 2 → False :=
  fun a0 a1 => G3 257 0 0 2 lt02 lt29 a0 a1 rfl

theorem c731 : E m 0 0 3 → ¬ W m 257 1 3 → False :=
  fun a0 a1 => G3 257 0 0 3 lt03 lt39 a0 a1 rfl

theorem c732 : E m 0 0 4 → ¬ W m 257 1 4 → False :=
  fun a0 a1 => G3 257 0 0 4 lt04 lt49 a0 a1 rfl

theorem c733 : E m 1 2 4 → ¬ W m 257 2 4 → W m 257 1 2 → False :=
  fun a0 a1 a2 => G3 257 1 2 4 lt24 lt49 a0 a1 a2

theorem c734 : E m 1 3 4 → ¬ W m 257 2 4 → W m 257 1 3 → False :=
  fun a0 a1 a2 => G3 257 1 3 4 lt34 lt49 a0 a1 a2

theorem c735 : E m 1 3 4 → ¬ W m 257 2 4 → W m 257 1 4 → False :=
  fun a0 a1 a2 => G4 257 1 3 4 lt34 lt49 a0 a1 a2

theorem c736 : W m 257 1 4 → ¬ W m 257 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b15 (t := 1) (drops (r := 257) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c737 : E m 2 4 5 → ¬ W m 257 3 5 → W m 257 2 4 → False :=
  fun a0 a1 a2 => G3 257 2 4 5 lt45 lt59 a0 a1 a2

theorem c738 : E m 3 5 6 → W m 257 3 5 → False :=
  fun a0 a1 => G3 257 3 5 6 lt56 lt69 a0 (f61 h) a1

theorem c739 : ¬ W m 380 1 7 → W m 380 2 5 → W m 380 2 4 → W m 380 2 6 → W m 304 2 7 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c435 h · a0)
    have u1 := (c437 h · a0)
    have u2 := (c439 h · a0)
    have u3 := (c448 h · a3 a0)
    have u4 := (c446 h · a2 a0)
    have u5 := (c447 h · a1 a0)
    have u6 := (c298 h · u0 u1 u2)
    exact c304 h u6 a4 u4 u5 u3

theorem c740 : E m 1 2 5 → W m 505 2 2 → ¬ W m 385 2 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c36 h · a0)
    have u1 := (c38 h · a0)
    have u2 := (c178 h a0 a2 ·)
    have u3 := yes (c264 h · a1 u0 u1)
    have u4 := (c169 h · u2)
    have u5 := (c262 h · u3)
    exact c263 h u3 u4 u5

theorem c741 : ¬ W m 364 3 4 → W m 432 3 4 → False :=
  by
    intro a0 a1
    have u0 := (c642 h · a0)
    have u1 := (c643 h · a0)
    exact c678 h a1 u0 u1

theorem c742 : ¬ W m 360 1 5 → ¬ E m 2 2 4 → ¬ W m 487 2 4 → E m 1 4 5 → ¬ E m 2 4 6 → W m 432 1 4 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c250 h · a0)
    have u1 := yes (c253 h a0 u0 ·)
    have u2 := yes (c660 h · u0)
    have u3 := (c436 h u1 ·)
    have u4 := (c631 h u1 ·)
    have u5 := yes (c662 h a3 · a5 u2)
    have u6 := (c444 h a3 · u3)
    have u7 := (c636 h a3 · u4)
    have u8 := yes (c671 h u5 · a6 a4)
    have u9 := yes (c741 h · u8)
    have u10 := yes (c640 h u7 u9 a1 ·)
    have u11 := (c223 h u10 · a2)
    have u12 := (c450 h u10 · u6)
    have u13 := (c228 h · u11)
    exact c456 h u12 u13

theorem c743 : W m 484 2 4 → ¬ E m 1 2 4 → E m 0 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c683 h a2 ·)
    have u1 := (c682 h a2 ·)
    have u2 := (c690 h · a0 u1 u0)
    exact c693 h u0 a0 a1 u2

theorem c744 : E m 3 4 5 → ¬ W m 484 3 4 → False :=
  by
    intro a0 a1
    have u0 := (c127 h · a0)
    have u1 := (c129 h · a0)
    exact c704 h a1 u0 u1

theorem c745 : ¬ E m 3 3 4 → ¬ W m 484 3 4 → E m 0 3 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c18 h · a2)
    have u1 := (c8 h · a2)
    have u2 := yes (c684 h · u1 u0)
    have u3 := yes (c721 h · u1)
    have u4 := (c703 h · a0)
    have u5 := yes (c704 h a1 · a0)
    have u6 := (c698 h · u4 a3)
    have u7 := (c113 h · u5)
    have u8 := yes (c702 h u5 · a1)
    have u9 := (c687 h · u6 u2)
    have u10 := (c724 h · u7)
    have u11 := (c694 h · u8 u6)
    have u12 := yes (c722 h u3 · u9)
    exact c723 h u12 u10 u11

theorem c746 : E m 1 4 6 → ¬ E m 1 3 4 → ¬ E m 2 2 4 → ¬ E m 2 4 6 → ¬ E m 1 2 4 → ¬ E m 2 4 5 → E m 0 3 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c743 h · a4 a6)
    have u1 := (c700 h u0 · a2 a7)
    have u2 := yes (c745 h · u1 a6 a7)
    have u3 := yes (c454 h u2 ·)
    have u4 := yes (c453 h · u3 a2 a7)
    have u5 := yes (c525 h u2 ·)
    have u6 := (c260 h u2 ·)
    have u7 := (c517 h a6 ·)
    have u8 := yes (c249 h a6 ·)
    have u9 := (c54 h · a0)
    have u10 := yes (c445 h a0 u4 ·)
    have u11 := (c522 h u7 · u9 a4 a1)
    have u12 := (c438 h · u10)
    have u13 := yes (c524 h u11 u5 · a2 a7)
    have u14 := yes (c254 h · u12)
    have u15 := (c96 h u13 ·)
    have u16 := yes (c256 h a0 · u8 u14)
    exact c259 h u16 u6 a5 a3 u15

theorem c747 : ¬ E m 1 3 4 → ¬ E m 2 2 4 → ¬ E m 2 4 6 → ¬ E m 1 2 4 → ¬ E m 2 4 5 → E m 0 3 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c743 h · a3 a5)
    have u1 := (c700 h u0 · a1 a6)
    have u2 := (c744 h · u1)
    have u3 := yes (c745 h · u1 a5 a6)
    have u4 := (c130 h u3 ·)
    have u5 := (c678 h · u2 u4)
    have u6 := (c671 h · u5 a4 a2)
    have u7 := yes (c525 h u3 ·)
    have u8 := (c260 h u3 ·)
    have u9 := (c23 h a5 ·)
    have u10 := (c24 h a5 ·)
    have u11 := yes (c659 h · u9 u10)
    have u12 := (c517 h a5 ·)
    have u13 := yes (c249 h a5 ·)
    have u14 := (c211 h a5 ·)
    have u15 := (c746 h · a0 a1 a2 a3 a4 a5 a6)
    have u16 := yes (c666 h u11 u6 · u15)
    have u17 := (c49 h · u16)
    have u18 := (c53 h · u16)
    have u19 := (c217 h u14 · u17 u18 a3 a0)
    have u20 := (c522 h u12 · u18 a3 a0)
    have u21 := yes (c742 h · a1 u19 u16 a2 u11 a4)
    have u22 := yes (c524 h u20 u7 · a1 a6)
    have u23 := yes (c255 h u16 · u13 u21)
    have u24 := (c96 h u22 ·)
    exact c259 h u23 u8 a4 a2 u24

theorem c748 : ¬ E m 2 2 4 → ¬ E m 2 4 6 → ¬ E m 1 2 4 → ¬ E m 2 4 5 → E m 0 3 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c743 h · a2 a4)
    have u1 := (c23 h a4 ·)
    have u2 := (c24 h a4 ·)
    have u3 := yes (c659 h · u1 u2)
    have u4 := (c700 h u0 · a0 a5)
    have u5 := (c744 h · u4)
    have u6 := yes (c745 h · u4 a4 a5)
    have u7 := (c130 h u6 ·)
    have u8 := (c678 h · u5 u7)
    have u9 := (c671 h · u8 a3 a1)
    have u10 := yes (c747 h · a0 a1 a2 a3 a4 a5)
    have u11 := (c62 h u10 ·)
    have u12 := (c63 h u10 ·)
    exact c666 h u3 u9 u11 u12

theorem c749 : E m 2 2 4 → W m 492 3 3 → E m 0 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c5 h · a2)
    have u1 := (c8 h · a2)
    have u2 := (c478 h · u0 u1)
    have u3 := (c332 h a2 ·)
    have u4 := (c195 h a2 ·)
    have u5 := (c74 h · a0)
    have u6 := (c78 h · a0)
    have u7 := (c79 h · a0)
    have u8 := yes (c346 h · a1 u7)
    have u9 := yes (c341 h u3 u8 ·)
    have u10 := (c198 h u9 · u4)
    have u11 := (c479 h u9 · u2)
    have u12 := (c205 h u10 · u5 u6)
    have u13 := (c481 h u11 · u6)
    have u14 := (c207 h · u12)
    exact c484 h u13 u14

theorem c750 : E m 2 4 5 → ¬ E m 1 2 4 → ¬ E m 2 2 4 → E m 0 3 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c743 h · a1 a3)
    have u1 := (c700 h u0 · a2 a4)
    have u2 := yes (c745 h · u1 a3 a4)
    have u3 := yes (c525 h u2 ·)
    have u4 := yes (c384 h u2 ·)
    have u5 := yes (c247 h u2 ·)
    have u6 := (c25 h a3 ·)
    have u7 := (c24 h a3 ·)
    have u8 := (c23 h a3 ·)
    have u9 := (c26 h a3 ·)
    have u10 := yes (c365 h · u8 u7 u6 u9)
    have u11 := (c517 h a3 ·)
    have u12 := (c377 h a3 ·)
    have u13 := (c376 h a3 ·)
    have u14 := (c234 h a3 ·)
    have u15 := (c90 h · a0)
    have u16 := (c94 h · a0)
    have u17 := yes (c383 h a0 u4 ·)
    have u18 := yes (c245 h · u5 u15 u16 a2 a4)
    have u19 := yes (c524 h · u3 u16 a2 a4)
    have u20 := (c379 h · u17 u13 u12)
    have u21 := (c380 h · u17 u12)
    have u22 := yes (c522 h u11 u19 · a1 u20)
    have u23 := (c54 h u22 ·)
    have u24 := (c55 h u22 ·)
    have u25 := (c56 h u22 ·)
    have u26 := yes (c240 h u22 u18 · u14)
    have u27 := yes (c366 h u10 · u21 u23 u24 u25)
    have u28 := yes (c235 h u26 ·)
    have u29 := yes (c367 h a0 · u27)
    have u30 := yes (c168 h u28 ·)
    have u31 := (c370 h · u29)
    have u32 := yes (c176 h u22 · u30)
    have u33 := (c193 h · u31)
    exact c189 h a0 u33 u32

theorem c751 : ¬ E m 1 2 4 → ¬ E m 2 2 4 → E m 0 3 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c517 h a2 ·)
    have u1 := (c234 h a2 ·)
    have u2 := (c211 h a2 ·)
    have u3 := (c210 h a2 ·)
    have u4 := (c743 h · a0 a2)
    have u5 := (c700 h u4 · a1 a3)
    have u6 := (c744 h · u5)
    have u7 := yes (c745 h · u5 a2 a3)
    have u8 := (c501 h · u6)
    have u9 := yes (c229 h u7 ·)
    have u10 := yes (c247 h u7 ·)
    have u11 := yes (c525 h u7 ·)
    have u12 := (c750 h · a0 a1 a2 a3)
    have u13 := yes (c748 h a1 · a0 u12 a2 a3)
    have u14 := (c499 h · u8 u12)
    have u15 := (c91 h · u13)
    have u16 := (c95 h · u13)
    have u17 := yes (c225 h · u9 u15 u16 a1 a3)
    have u18 := yes (c245 h · u10 u15 u16 a1 a3)
    have u19 := yes (c524 h · u11 u16 a1 a3)
    have u20 := (c216 h · u17 u3 u2)
    have u21 := yes (c522 h u0 u19 · a0 u20)
    have u22 := yes (c240 h u21 u18 · u1)
    have u23 := (c493 h u21 u14 ·)
    have u24 := yes (c235 h u22 ·)
    exact c489 h u24 u23

theorem c752 : ¬ E m 2 1 2 → ¬ W m 492 3 3 → E m 1 2 4 → ¬ E m 2 2 4 → E m 0 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c353 h a1 ·)
    have u1 := (c641 h u0 ·)
    have u2 := yes (c513 h u0 ·)
    have u3 := yes (c227 h u0 ·)
    have u4 := yes (c333 h a4 ·)
    have u5 := (c18 h · a4)
    have u6 := (c8 h · a4)
    have u7 := yes (c334 h · u6 u5)
    have u8 := yes (c337 h a2 · u7 u4)
    have u9 := (c343 h · a1 u8)
    have u10 := (c211 h a4 ·)
    have u11 := (c215 h a2 · u10)
    have u12 := (c37 h · a2)
    have u13 := yes (c630 h a4 ·)
    have u14 := yes (c224 h u11 u3 · a0)
    have u15 := yes (c512 h · u2 a0)
    have u16 := (c75 h u14 ·)
    have u17 := (c76 h u14 ·)
    have u18 := (c77 h u14 ·)
    have u19 := yes (c510 h · u15 u12)
    have u20 := (c639 h · u1 u9 a3 u16 u17 u18)
    have u21 := (c507 h · u19)
    have u22 := (c634 h a2 u20 · u13)
    have u23 := (c628 h · u22)
    have u24 := (c629 h · u22)
    exact c632 h u22 u6 u5 u23 u24 u21

theorem c753 : ¬ W m 492 3 3 → E m 1 2 4 → ¬ E m 2 2 4 → E m 0 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c211 h a3 ·)
    have u1 := (c215 h a1 · u0)
    have u2 := yes (c333 h a3 ·)
    have u3 := (c18 h · a3)
    have u4 := (c8 h · a3)
    have u5 := yes (c334 h · u4 u3)
    have u6 := yes (c337 h a1 · u5 u2)
    have u7 := (c39 h · a1)
    have u8 := (c710 h a3 ·)
    have u9 := (c210 h a3 ·)
    have u10 := (c343 h · a0 u6)
    have u11 := yes (c353 h a0 ·)
    have u12 := yes (c227 h u11 ·)
    have u13 := yes (c719 h u11 ·)
    have u14 := yes (c752 h · a0 a1 a2 a3)
    have u15 := (c73 h u14 ·)
    have u16 := yes (c219 h u14 u12 · u1)
    have u17 := yes (c718 h · u13 u15 u10)
    have u18 := (c214 h · u16 u9)
    exact c713 h u8 u17 u18 u7

theorem c754 : ¬ E m 1 1 3 → ¬ E m 3 2 3 → E m 2 2 3 → ¬ W m 486 2 2 → ¬ E m 1 2 3 → E m 0 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c710 h a5 ·)
    have u1 := (c516 h a5 ·)
    have u2 := (c713 h u0 · a0 a4)
    have u3 := (c521 h u1 · a0 a4)
    have u4 := (c715 h a2 · u2)
    have u5 := (c523 h a2 · a3 u3)
    have u6 := yes (c720 h u4 ·)
    have u7 := yes (c526 h u5 · a1)
    exact c110 h u6 u7

theorem c755 : E m 3 1 2 → ¬ W m 485 3 3 → ¬ W m 485 2 1 → ¬ W m 495 2 1 → ¬ E m 3 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c110 h a0 ·)
    have u1 := yes (c206 h a0 ·)
    have u2 := yes (c248 h a1 · u0 a4)
    have u3 := yes (c204 h a3 u1 ·)
    have u4 := yes (c246 h u2 · a1)
    exact c243 h u3 u4 a2

theorem c756 : E m 3 0 2 → ¬ W m 487 2 1 → ¬ W m 495 2 1 → ¬ W m 487 3 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c109 h · a0)
    have u1 := yes (c226 h a0 · a3)
    have u2 := yes (c209 h · u0)
    have u3 := (c218 h · u1 a1)
    exact c204 h a2 u2 u3

theorem c757 : ¬ E m 2 2 4 → E m 0 3 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c544 h a1 ·)
    have u1 := (c517 h a1 ·)
    have u2 := (c332 h a1 ·)
    have u3 := (c234 h a1 ·)
    have u4 := (c233 h a1 ·)
    have u5 := (c211 h a1 ·)
    have u6 := (c210 h a1 ·)
    have u7 := (c195 h a1 ·)
    have u8 := yes (c751 h · a0 a1 a2)
    have u9 := (c39 h · u8)
    have u10 := (c57 h u8 ·)
    have u11 := (c241 h u8 · u3)
    have u12 := (c519 h u8 · u1)
    have u13 := (c215 h u8 · u5)
    have u14 := (c341 h u2 · u9)
    have u15 := yes (c753 h · u8 a0 a1)
    have u16 := yes (c346 h u14 u15 ·)
    have u17 := (c86 h u16 ·)
    have u18 := (c87 h u16 ·)
    have u19 := (c88 h u16 ·)
    have u20 := (c89 h u16 ·)
    have u21 := (c220 h u16 · u13)
    have u22 := (c227 h · u21)
    have u23 := yes (c754 h · u22 u16 u12 u9 a1)
    have u24 := (c42 h u23 ·)
    have u25 := (c43 h u23 ·)
    have u26 := (c44 h u23 ·)
    have u27 := (c45 h u23 ·)
    have u28 := (c197 h u23 · u7)
    have u29 := (c214 h u23 · u6)
    have u30 := yes (c556 h u0 · u10 u24 u25 u26 u27)
    have u31 := yes (c558 h u30 · a2 u17 u18 u19 u20)
    have u32 := (c756 h · u29 u28 u21)
    have u33 := (c238 h u23 · u4)
    have u34 := (c560 h · u31)
    have u35 := yes (c230 h u21 u32 ·)
    have u36 := (c542 h · u34)
    have u37 := yes (c755 h u35 · u33 u28 u22)
    have u38 := (c540 h · u36 a2)
    have u39 := yes (c244 h u16 u37 u11 ·)
    have u40 := (c535 h u23 u38 ·)
    have u41 := yes (c239 h u23 u39 · u4)
    have u42 := (c527 h · u40)
    exact c235 h u41 u42

theorem c758 : E m 1 0 4 → ¬ E m 2 4 8 → ¬ E m 2 4 7 → ¬ E m 2 4 6 → ¬ E m 2 4 5 → W m 48 1 4 → W m 432 1 4 → W m 104 1 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c49 h a0 ·)
    have u1 := (c50 h a0 ·)
    have u2 := (c51 h a0 ·)
    have u3 := (c52 h a0 ·)
    have u4 := yes (c666 h a6 · u0 u1)
    have u5 := yes (c395 h a7 · u0 u1 u2 u3)
    have u6 := yes (c366 h a5 · u0 u1 u2 u3)
    have u7 := yes (c671 h u4 · a4 a3)
    have u8 := yes (c398 h u5 · a4 a3 a2 a1)
    have u9 := yes (c368 h u6 · a4 a3 a2 a1)
    have u10 := (c399 h · u8)
    have u11 := (c369 h · u9)
    exact c678 h u7 u10 u11

theorem c759 : E m 0 3 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1
    have u0 := (c23 h a0 ·)
    have u1 := (c24 h a0 ·)
    have u2 := (c25 h a0 ·)
    have u3 := (c26 h a0 ·)
    have u4 := (c210 h a0 ·)
    have u5 := (c211 h a0 ·)
    have u6 := yes (c386 h a0 ·)
    have u7 := yes (c659 h · u0 u1)
    have u8 := yes (c365 h · u0 u1 u2 u3)
    have u9 := yes (c757 h · a0 a1)
    have u10 := (c99 h u9 ·)
    have u11 := (c100 h u9 ·)
    have u12 := (c101 h u9 ·)
    have u13 := (c102 h u9 ·)
    have u14 := (c749 h u9 · a0)
    have u15 := yes (c353 h u14 ·)
    have u16 := yes (c227 h u15 ·)
    have u17 := yes (c221 h u9 u16 ·)
    have u18 := yes (c222 h u9 u16 ·)
    have u19 := (c215 h · u17 u5)
    have u20 := (c216 h · u18 u4 u5)
    have u21 := (c758 h · u13 u12 u11 u10 u8 u7 u6)
    have u22 := yes (c217 h u5 u18 u21 · u19 u20)
    have u23 := (c53 h u22 ·)
    have u24 := (c54 h u22 ·)
    have u25 := (c55 h u22 ·)
    have u26 := (c56 h u22 ·)
    have u27 := yes (c666 h u7 · u23 u24)
    have u28 := yes (c395 h u6 · u23 u24 u25 u26)
    have u29 := yes (c366 h u8 · u23 u24 u25 u26)
    have u30 := yes (c671 h u27 · u10 u11)
    have u31 := yes (c398 h u28 · u10 u11 u12 u13)
    have u32 := yes (c368 h u29 · u10 u11 u12 u13)
    have u33 := (c399 h · u31)
    have u34 := (c369 h · u32)
    exact c678 h u30 u33 u34

theorem c760 : E m 1 1 4 → ¬ W m 432 2 4 → ¬ W m 120 2 4 → ¬ W m 305 2 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c53 h a0 ·)
    have u1 := (c54 h a0 ·)
    have u2 := (c55 h a0 ·)
    have u3 := (c56 h a0 ·)
    have u4 := (c358 h a0 a3 ·)
    have u5 := (c666 h · a1 u0 u1)
    have u6 := (c557 h · a2 u0 u1 u2 u3)
    have u7 := (c355 h · u4)
    have u8 := yes (c659 h u5 u7 ·)
    exact c548 h u8 u6

theorem c761 : E m 1 0 4 → ¬ W m 432 2 4 → ¬ W m 120 2 4 → ¬ W m 305 2 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c49 h a0 ·)
    have u1 := (c50 h a0 ·)
    have u2 := (c51 h a0 ·)
    have u3 := (c52 h a0 ·)
    have u4 := (c357 h a0 a3 ·)
    have u5 := (c666 h · a1 u0 u1)
    have u6 := (c557 h · a2 u0 u1 u2 u3)
    have u7 := (c355 h · u4)
    have u8 := yes (c659 h u5 u7 ·)
    exact c548 h u8 u6

theorem c762 : ¬ E m 0 1 4 → ¬ E m 0 0 4 → ¬ E m 0 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 3 4 → E m 2 2 4 → ¬ E m 1 2 4 → ¬ E m 0 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c196 h · a1 a0 a2 a8)
    have u1 := (c711 h · a0 a2 a8)
    have u2 := (c200 h u0 · a3 a4 a7 a5)
    have u3 := (c714 h u1 · a4 a7 a5)
    have u4 := (c202 h a6 · u2)
    have u5 := (c716 h a6 · u3)
    have u6 := (c207 h · u4)
    exact c720 h u5 u6

theorem c763 : ¬ E m 1 4 5 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ W m 432 2 4 → ¬ W m 449 2 4 → ¬ W m 452 2 4 → ¬ W m 326 2 4 → W m 360 3 5 → W m 365 3 3 → ¬ E m 3 4 6 → ¬ E m 3 3 6 → ¬ E m 1 3 4 → E m 2 2 4 → ¬ E m 1 2 4 → ¬ E m 0 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
    have u0 := (c100 h a12 ·)
    have u1 := (c80 h a12 ·)
    have u2 := (c252 h · a14)
    have u3 := (c468 h · a5 a0)
    have u4 := (c497 h · a4 a0)
    have u5 := (c458 h · u3)
    have u6 := (c492 h · u4)
    have u7 := (c145 h · u5 a14)
    have u8 := yes (c762 h · u6 u5 a1 a2 a11 a12 a13 a14)
    have u9 := (c14 h u8 ·)
    have u10 := (c15 h u8 ·)
    have u11 := yes (c311 h u8 ·)
    have u12 := (c725 h u8 ·)
    have u13 := yes (c659 h · u9 u10)
    have u14 := yes (c666 h u13 a3 a0 ·)
    have u15 := (c313 h u14 a6 u11 ·)
    have u16 := yes (c312 h u15 ·)
    have u17 := (c144 h u16 ·)
    have u18 := (c251 h u16 ·)
    have u19 := (c508 h u16 ·)
    have u20 := (c726 h u16 ·)
    have u21 := (c150 h u14 · u7 u17)
    have u22 := (c257 h u14 · u2 u18)
    have u23 := (c509 h u14 · u19)
    have u24 := (c727 h u14 · u12 u20)
    have u25 := (c258 h · a7 u22)
    have u26 := (c511 h a12 · u23)
    have u27 := (c728 h · a8 u24)
    have u28 := (c154 h u21 · u1 u27 u0 u25)
    have u29 := (c514 h · u26)
    have u30 := (c158 h · u28)
    exact c159 h u28 u29 a10 a9 u30

theorem c764 : E m 0 1 4 → ¬ E m 0 4 6 → E m 1 4 5 → ¬ W m 432 2 4 → ¬ W m 120 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c14 h a0 ·)
    have u1 := (c16 h a0 ·)
    have u2 := (c17 h a0 ·)
    have u3 := yes (c659 h · u0 a1)
    have u4 := yes (c553 h · u0 a1 u1 u2)
    have u5 := (c662 h a2 a3 u3 ·)
    have u6 := (c555 h a2 a4 u4 ·)
    have u7 := yes (c660 h u5 ·)
    exact c551 h u7 u6

theorem c765 : E m 0 5 6 → ¬ E m 0 1 4 → E m 1 4 5 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ W m 353 2 4 → ¬ W m 108 2 4 → ¬ E m 1 3 4 → E m 2 2 4 → ¬ E m 1 2 4 → ¬ E m 0 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have u0 := yes (c143 h a0 ·)
    have u1 := yes (c706 h a0 ·)
    have u2 := (c149 h a2 a6 · u0)
    have u3 := (c707 h a2 a5 · u1)
    have u4 := (c140 h · u2)
    have u5 := (c705 h · u3)
    exact c762 h a1 u5 u4 a3 a4 a7 a8 a9 a10

theorem c766 : ¬ E m 0 4 6 → E m 1 4 5 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ W m 432 2 4 → ¬ W m 353 2 4 → ¬ W m 120 2 4 → ¬ W m 108 2 4 → ¬ E m 1 3 4 → E m 2 2 4 → ¬ E m 1 2 4 → ¬ E m 0 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    have u0 := (c764 h · a0 a1 a4 a6)
    have u1 := (c765 h · u0 a1 a2 a3 a5 a7 a8 a9 a10 a11)
    have u2 := yes (c660 h · u1)
    have u3 := (c662 h a1 a4 · u2)
    have u4 := (c656 h · u3)
    exact c659 h u3 u4 a0

theorem c767 : E m 1 4 5 → ¬ E m 1 0 4 → ¬ E m 0 3 4 → ¬ E m 1 1 4 → ¬ W m 432 2 4 → ¬ W m 353 2 4 → ¬ W m 120 2 4 → ¬ W m 108 2 4 → ¬ E m 1 3 4 → E m 2 2 4 → ¬ E m 1 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have u0 := yes (c766 h · a0 a1 a3 a4 a5 a6 a7 a8 a9 a10 a2)
    have u1 := (c13 h · u0)
    have u2 := (c15 h · u0)
    have u3 := (c20 h · u0)
    exact c762 h u2 u1 u3 a1 a3 a8 a9 a10 a2

theorem c768 : ¬ E m 1 3 4 → E m 2 2 4 → ¬ E m 1 2 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c102 h a1 ·)
    have u1 := (c101 h a1 ·)
    have u2 := (c100 h a1 ·)
    have u3 := (c99 h a1 ·)
    have u4 := (c759 h · a3)
    have u5 := yes (c485 h · u4)
    have u6 := yes (c486 h u5 · a0)
    have u7 := yes (c487 h u6 · a3)
    have u8 := yes (c488 h u7 ·)
    have u9 := (c123 h u8 ·)
    have u10 := (c124 h u8 ·)
    have u11 := (c129 h u8 ·)
    have u12 := (c130 h u8 ·)
    have u13 := (c156 h u8 ·)
    have u14 := (c315 h u8 ·)
    have u15 := (c363 h u8 ·)
    have u16 := (c475 h u8 ·)
    have u17 := (c500 h u8 ·)
    have u18 := (c561 h u8 ·)
    have u19 := (c709 h u8 ·)
    have u20 := yes (c729 h u8 ·)
    have u21 := yes (c261 h · u9 u11)
    have u22 := (c678 h · u11 u12)
    have u23 := (c151 h a1 u13 ·)
    have u24 := (c314 h a1 u14 ·)
    have u25 := (c362 h a1 u15 ·)
    have u26 := (c472 h · u16 u3)
    have u27 := (c498 h a1 u17 ·)
    have u28 := (c559 h · u18 u3 u2 u1 u0)
    have u29 := (c708 h a1 u19 ·)
    have u30 := (c671 h · u22 u3 u2)
    have u31 := (c760 h · u30 u28 u25)
    have u32 := (c761 h · u30 u28 u25)
    have u33 := yes (c763 h · u32 u31 u30 u27 u26 u24 u21 u20 u12 u10 a0 a1 a2 u4)
    exact c767 h u33 u32 u4 u31 u30 u29 u28 u23 a0 a1 a2

theorem c769 : E m 0 4 6 → E m 1 3 4 → E m 2 2 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c65 h a1 ·)
    have u1 := (c64 h a1 ·)
    have u2 := (c63 h a1 ·)
    have u3 := (c62 h a1 ·)
    have u4 := (c102 h a2 ·)
    have u5 := (c101 h a2 ·)
    have u6 := (c100 h a2 ·)
    have u7 := (c99 h a2 ·)
    have u8 := (c79 h · a2)
    have u9 := (c759 h · a3)
    have u10 := (c13 h · a0)
    have u11 := (c15 h · a0)
    have u12 := (c20 h · a0)
    have u13 := (c31 h · a0)
    have u14 := yes (c281 h a0 ·)
    have u15 := yes (c548 h a0 ·)
    have u16 := yes (c619 h a0 ·)
    have u17 := (c213 h · u10 u11 u12 u9)
    have u18 := (c336 h · u12 u9)
    have u19 := (c711 h · u11 u12 u9)
    have u20 := yes (c557 h u15 · u3 u2 u1 u0)
    have u21 := (c338 h a1 · u18)
    have u22 := (c712 h a1 · u19)
    have u23 := yes (c559 h u20 · u7 u6 u5 u4)
    have u24 := (c346 h u21 · u8)
    have u25 := (c561 h · u23)
    have u26 := yes (c353 h u24 ·)
    have u27 := (c119 h u26 ·)
    have u28 := (c120 h u26 ·)
    have u29 := (c121 h u26 ·)
    have u30 := (c122 h u26 ·)
    have u31 := yes (c227 h u26 ·)
    have u32 := (c291 h u26 ·)
    have u33 := (c626 h u26 ·)
    have u34 := yes (c719 h u26 ·)
    have u35 := (c562 h · u25 u27 u28 u29 u30)
    have u36 := yes (c222 h a2 u31 ·)
    have u37 := yes (c718 h u22 u34 · u8)
    have u38 := yes (c216 h a1 u36 · u17)
    have u39 := (c81 h u37 ·)
    have u40 := (c82 h u37 ·)
    have u41 := (c83 h u37 ·)
    have u42 := (c84 h u37 ·)
    have u43 := (c288 h u37 u32 ·)
    have u44 := (c558 h · u35 a3 u39 u40 u41 u42)
    have u45 := (c625 h · u33 a3 u39 u40 u41 u42)
    have u46 := (c285 h a1 u43 · u14)
    have u47 := (c554 h a1 u44 · u15)
    have u48 := (c622 h a1 u45 · u16)
    have u49 := (c278 h · u46)
    have u50 := (c545 h · u47)
    have u51 := (c616 h · u48)
    have u52 := yes (c212 h u38 u49 · u51)
    have u53 := (c6 h u52 ·)
    have u54 := (c7 h u52 ·)
    exact c552 h u47 u9 u50 u13 u53 u54

theorem c770 : ¬ W m 432 1 4 → ¬ E m 0 4 6 → False :=
  by
    intro a0 a1
    have u0 := (c656 h · a0)
    exact c659 h a0 u0 a1

theorem c771 : W m 120 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 1 4 8 → ¬ E m 1 4 7 → ¬ E m 1 4 6 → ¬ E m 1 4 5 → ¬ E m 2 4 8 → ¬ E m 2 4 7 → ¬ E m 2 4 6 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have u0 := yes (c770 h · a2)
    have u1 := yes (c666 h u0 · a6 a5)
    have u2 := yes (c671 h u1 · a10 a9)
    have u3 := (c549 h · a0)
    have u4 := (c550 h · a0)
    have u5 := yes (c296 h · a1 a2 u3)
    have u6 := yes (c365 h · a1 a2 u3 u4)
    have u7 := yes (c302 h u5 · a6 a5 a4)
    have u8 := yes (c366 h u6 · a6 a5 a4 a3)
    have u9 := yes (c306 h u7 · a10 a9 a8)
    have u10 := yes (c368 h u8 · a10 a9 a8 a7)
    have u11 := (c308 h · u9)
    have u12 := (c369 h · u10)
    exact c678 h u2 u11 u12

theorem c772 : ¬ W m 104 1 3 → W m 120 1 3 → ¬ E m 0 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c547 h · a1)
    have u1 := (c546 h · a1)
    have u2 := (c387 h · a0)
    have u3 := (c388 h · a0)
    exact c391 h a0 a2 u2 u3 u1 u0

theorem c773 : E m 0 4 5 → W m 432 3 4 → ¬ E m 1 4 8 → ¬ E m 1 4 7 → ¬ E m 1 4 6 → ¬ E m 1 4 5 → ¬ E m 2 4 8 → ¬ E m 2 4 7 → ¬ E m 2 4 6 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := yes (c294 h a0 ·)
    have u1 := yes (c364 h a0 ·)
    have u2 := yes (c302 h u0 · a5 a4 a3)
    have u3 := yes (c366 h u1 · a5 a4 a3 a2)
    have u4 := yes (c306 h u2 · a9 a8 a7)
    have u5 := yes (c368 h u3 · a9 a8 a7 a6)
    have u6 := (c308 h · u4)
    have u7 := (c369 h · u5)
    exact c678 h a1 u6 u7

theorem c774 : ¬ E m 3 4 5 → W m 432 3 4 → E m 1 3 4 → E m 2 2 4 → ¬ E m 1 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c62 h a2 ·)
    have u1 := (c46 h · a2)
    have u2 := (c99 h a3 ·)
    have u3 := (c79 h · a3)
    have u4 := (c78 h · a3)
    have u5 := (c74 h · a3)
    have u6 := (c477 h · a0)
    have u7 := yes (c679 h · a0)
    have u8 := yes (c678 h a1 a0 ·)
    have u9 := (c472 h · u6 u2)
    have u10 := (c469 h a3 u6 ·)
    have u11 := yes (c673 h · u7 u2)
    have u12 := (c136 h u8 ·)
    have u13 := (c676 h u8 a1 ·)
    have u14 := (c463 h a2 u9 ·)
    have u15 := (c464 h a2 u9 ·)
    have u16 := yes (c667 h · u11 u0)
    have u17 := (c193 h · u12)
    have u18 := (c431 h · u12)
    have u19 := (c670 h · u13 u11)
    have u20 := (c674 h · u13)
    have u21 := (c457 h · u14)
    have u22 := (c458 h · u15)
    have u23 := (c191 h · u17 u19)
    have u24 := (c427 h · u18 u19)
    have u25 := (c665 h · u20 u16)
    have u26 := yes (c721 h · u21)
    have u27 := (c421 h · u24 u25)
    have u28 := yes (c722 h u26 · u1)
    have u29 := (c408 h · u27)
    have u30 := yes (c723 h u28 · u3)
    have u31 := yes (c460 h · u21 u22 u29)
    have u32 := yes (c724 h u30 ·)
    have u33 := yes (c466 h u31 u10 u1 a4 ·)
    have u34 := (c111 h · u32)
    have u35 := (c112 h · u32)
    have u36 := (c740 h u33 · u23)
    have u37 := yes (c266 h · u34 u35)
    exact c265 h u36 u37 u5 u4

theorem c775 : E m 2 2 4 → ¬ E m 1 2 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c759 h · a2)
    have u1 := (c79 h · a0)
    have u2 := (c99 h a0 ·)
    have u3 := (c100 h a0 ·)
    have u4 := (c101 h a0 ·)
    have u5 := (c102 h a0 ·)
    have u6 := yes (c768 h · a0 a1 a2)
    have u7 := (c62 h u6 ·)
    have u8 := (c63 h u6 ·)
    have u9 := (c64 h u6 ·)
    have u10 := (c65 h u6 ·)
    have u11 := (c769 h · u6 a0 a2)
    have u12 := yes (c770 h · u11)
    have u13 := yes (c666 h u12 · u7 u8)
    have u14 := yes (c671 h u13 · u2 u3)
    have u15 := (c773 h · u14 u10 u9 u8 u7 u5 u4 u3 u2)
    have u16 := yes (c774 h · u14 u6 a0 a1)
    have u17 := (c192 h u16 ·)
    have u18 := (c308 h u16 ·)
    have u19 := (c399 h u16 ·)
    have u20 := (c429 h u16 ·)
    have u21 := (c186 h a0 u17 ·)
    have u22 := (c306 h · u18 u2 u3 u4)
    have u23 := (c398 h · u19 u2 u3 u4 u5)
    have u24 := (c422 h a0 u20 ·)
    have u25 := (c179 h u6 u21 ·)
    have u26 := (c180 h u6 u21 ·)
    have u27 := (c302 h · u22 u7 u8 u9)
    have u28 := (c392 h u6 u23 ·)
    have u29 := (c414 h u6 u24 ·)
    have u30 := (c415 h u6 u24 ·)
    have u31 := (c170 h · u25)
    have u32 := (c171 h · u26)
    have u33 := yes (c296 h u27 u15 u11 ·)
    have u34 := (c387 h · u28)
    have u35 := (c388 h · u28)
    have u36 := (c772 h u28 · u0)
    have u37 := (c406 h · u29)
    have u38 := (c407 h · u30)
    have u39 := (c16 h · u33)
    have u40 := (c33 h · u33)
    have u41 := (c434 h u33 ·)
    have u42 := (c213 h · u32 u39 u38 u0)
    have u43 := yes (c552 h u36 u0 u34 u35 u40 ·)
    have u44 := (c442 h u6 · u41)
    have u45 := (c7 h · u43)
    have u46 := (c452 h u44 · u1)
    have u47 := (c212 h · u31 u45 u37)
    have u48 := yes (c456 h u46 ·)
    have u49 := (c216 h u6 · u47 u42)
    have u50 := yes (c227 h u48 ·)
    exact c222 h a0 u50 u49

theorem c776 : E m 3 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 5 → E m 1 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c759 h · a5)
    have u1 := (c429 h a0 ·)
    have u2 := yes (c744 h a0 ·)
    have u3 := (c426 h · u1 a2 a1)
    have u4 := yes (c700 h · u2 a4 a5)
    have u5 := (c414 h a3 u3 ·)
    have u6 := (c415 h a3 u3 ·)
    have u7 := (c406 h · u5)
    have u8 := (c407 h · u6)
    have u9 := (c685 h · u7)
    have u10 := (c686 h · u8 u0)
    exact c690 h a3 u4 u9 u10

theorem c777 : E m 3 4 6 → ¬ W m 484 3 4 → False :=
  by
    intro a0 a1
    have u0 := (c128 h · a0)
    have u1 := (c130 h · a0)
    exact c704 h a1 u0 u1

theorem c778 : ¬ E m 3 3 4 → ¬ W m 484 3 4 → W m 484 2 2 → W m 492 2 2 → W m 492 3 4 → ¬ E m 2 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c703 h · a0)
    have u1 := yes (c704 h a1 · a0)
    have u2 := (c695 h · u0 a2)
    have u3 := (c349 h u1 · a4)
    exact c345 h a3 u3 u2 a5

theorem c779 : ¬ E m 2 4 6 → ¬ E m 2 4 5 → E m 1 3 4 → ¬ E m 1 2 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c759 h · a4)
    have u1 := yes (c335 h · u0)
    have u2 := yes (c339 h a2 · u1)
    have u3 := yes (c347 h u2 ·)
    have u4 := (c63 h a2 ·)
    have u5 := (c62 h a2 ·)
    have u6 := (c46 h · a2)
    have u7 := (c775 h · a3 a4)
    have u8 := (c776 h · a0 a1 a2 u7 a4)
    have u9 := (c477 h · u8)
    have u10 := (c501 h · u8)
    have u11 := (c472 h · u9 a1)
    have u12 := (c499 h · u10 a1)
    have u13 := (c463 h a2 u11 ·)
    have u14 := (c464 h a2 u11 ·)
    have u15 := (c496 h a2 u12 ·)
    have u16 := (c457 h · u13)
    have u17 := (c458 h · u14)
    have u18 := (c492 h · u15)
    have u19 := (c685 h · u16)
    have u20 := yes (c334 h · u16 u17)
    have u21 := yes (c684 h · u16 u17)
    have u22 := (c336 h · u17 u0)
    have u23 := (c686 h · u17 u0)
    have u24 := (c690 h a2 · u19 u23)
    have u25 := yes (c340 h u20 · u6 a3)
    have u26 := yes (c691 h u21 · u6 a3)
    have u27 := (c338 h a2 · u22)
    have u28 := (c700 h u24 · u7 a4)
    have u29 := (c777 h · u28)
    have u30 := (c678 h · u8 u29)
    have u31 := (c671 h · u30 a1 a0)
    have u32 := (c666 h · u31 u5 u4)
    have u33 := yes (c770 h u32 ·)
    have u34 := (c15 h · u33)
    have u35 := (c711 h · u34 u17 u0)
    have u36 := (c196 h · u18 u34 u17 u0)
    have u37 := (c712 h a2 · u35)
    have u38 := (c199 h a2 · u36)
    have u39 := yes (c778 h · u28 u26 u25 u3 u7)
    have u40 := yes (c350 h u39 ·)
    have u41 := yes (c346 h u27 u40 ·)
    have u42 := (c715 h u41 · u37)
    have u43 := (c201 h u41 · u38)
    have u44 := yes (c720 h u42 ·)
    exact c207 h u44 u43

theorem c780 : ¬ E m 0 1 3 → W m 485 2 4 → W m 487 2 4 → ¬ E m 0 0 4 → ¬ E m 0 0 3 → ¬ E m 0 2 4 → ¬ E m 0 2 3 → E m 1 3 4 → ¬ E m 0 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c212 h · a4 a0 a6)
    have u1 := (c236 h · a4 a0 a6)
    have u2 := yes (c216 h a7 a2 u0 ·)
    have u3 := yes (c242 h a7 a1 u1 ·)
    have u4 := yes (c213 h u2 a3 · a5 a8)
    exact c232 h u4 u3

theorem c781 : W m 485 2 4 → W m 487 2 4 → ¬ E m 0 3 4 → ¬ E m 0 0 4 → ¬ E m 0 0 3 → ¬ E m 0 2 4 → ¬ E m 0 2 3 → E m 1 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := yes (c780 h · a0 a1 a3 a4 a5 a6 a7 a2)
    have u1 := (c0 h u0 ·)
    have u2 := (c231 h u0 ·)
    have u3 := (c237 h · a3 u1 a5 a2)
    exact c242 h a7 a0 u2 u3

theorem c782 : ¬ W m 484 3 4 → ¬ E m 2 4 5 → E m 1 3 4 → ¬ E m 1 2 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c779 h · a1 a2 a3 a4)
    have u1 := (c95 h · u0)
    have u2 := (c91 h · u0)
    have u3 := (c759 h · a4)
    have u4 := yes (c335 h · u3)
    have u5 := yes (c339 h a2 · u4)
    have u6 := yes (c347 h u5 ·)
    have u7 := (c46 h · a2)
    have u8 := (c775 h · a3 a4)
    have u9 := (c699 h · a0)
    have u10 := (c744 h · a0)
    have u11 := (c688 h a2 u9 ·)
    have u12 := (c689 h a2 u9 ·)
    have u13 := (c501 h · u10)
    have u14 := (c680 h · u11)
    have u15 := (c681 h · u12)
    have u16 := (c499 h · u13 a1)
    have u17 := yes (c334 h · u14 u15)
    have u18 := yes (c684 h · u14 u15)
    have u19 := (c495 h a2 u16 ·)
    have u20 := (c496 h a2 u16 ·)
    have u21 := yes (c340 h u17 · u7 a3)
    have u22 := yes (c691 h u18 · u7 a3)
    have u23 := (c491 h · u19)
    have u24 := (c492 h · u20)
    have u25 := yes (c778 h · a0 u22 u21 u6 u8)
    have u26 := yes (c229 h u25 ·)
    have u27 := yes (c247 h u25 ·)
    have u28 := yes (c225 h · u26 u2 u1 u8 a4)
    have u29 := yes (c245 h · u27 u2 u1 u8 a4)
    exact c781 h u29 u28 u3 u24 u23 u15 u14 a2

theorem c783 : ¬ E m 0 2 3 → W m 484 2 4 → ¬ E m 2 1 4 → ¬ E m 2 0 4 → ¬ E m 2 4 5 → E m 1 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c62 h a5 ·)
    have u1 := (c46 h · a5)
    have u2 := (c41 h · a5)
    have u3 := (c759 h · a7)
    have u4 := (c685 h · a0)
    have u5 := yes (c721 h · a0)
    have u6 := yes (c690 h a5 a1 u4 ·)
    have u7 := yes (c722 h u5 · u1)
    have u8 := yes (c686 h u6 · u3)
    have u9 := yes (c163 h u8 ·)
    have u10 := yes (c458 h u8 ·)
    have u11 := (c532 h u8 ·)
    have u12 := yes (c468 h u10 · u0)
    have u13 := yes (c472 h u12 · a4)
    have u14 := (c474 h · u13)
    have u15 := (c475 h · u13)
    have u16 := yes (c477 h u13 ·)
    have u17 := (c125 h · u16)
    have u18 := (c126 h · u16)
    have u19 := (c132 h · u16)
    have u20 := yes (c543 h · u17 u18 u14 u15)
    have u21 := (c167 h · u15 u19)
    have u22 := yes (c541 h · u20 a3 a2 a6 a7)
    have u23 := yes (c537 h a5 u22 · u11)
    have u24 := (c528 h · u23)
    have u25 := yes (c533 h u23 · u24 a0)
    have u26 := (c478 h · u24 a0)
    have u27 := yes (c160 h u25 ·)
    have u28 := (c480 h u26 · u2 u1)
    have u29 := yes (c164 h a5 · u27 u9)
    have u30 := (c166 h · u21 u29)
    have u31 := (c165 h · u21 u29)
    have u32 := yes (c723 h u7 · u30)
    have u33 := (c482 h u28 · u31 u30)
    have u34 := yes (c724 h u32 ·)
    exact c483 h u34 u33

theorem c784 : ¬ E m 2 4 5 → E m 1 3 4 → ¬ E m 1 2 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c46 h · a1)
    have u1 := (c775 h · a2 a3)
    have u2 := (c759 h · a3)
    have u3 := yes (c779 h · a0 a1 a2 a3)
    have u4 := (c91 h · u3)
    have u5 := (c95 h · u3)
    have u6 := yes (c782 h · a0 a1 a2 a3)
    have u7 := yes (c700 h · u6 u1 a3)
    have u8 := yes (c783 h · u7 u5 u4 a0 a1 u1 a3)
    have u9 := (c1 h u8 ·)
    have u10 := yes (c162 h u8 ·)
    have u11 := yes (c331 h u8 ·)
    have u12 := yes (c457 h u8 ·)
    have u13 := (c530 h u8 ·)
    have u14 := yes (c340 h u11 · u0 a2)
    have u15 := yes (c463 h a1 · u12)
    have u16 := yes (c472 h u15 · a0)
    have u17 := (c474 h · u16)
    have u18 := (c475 h · u16)
    have u19 := yes (c477 h u16 ·)
    have u20 := (c125 h · u19)
    have u21 := (c126 h · u19)
    have u22 := (c132 h · u19)
    have u23 := yes (c543 h · u20 u21 u17 u18)
    have u24 := (c167 h · u18 u22)
    have u25 := yes (c541 h · u23 u4 u5 u1 a3)
    have u26 := yes (c537 h a1 u25 u13 ·)
    have u27 := (c529 h · u26)
    have u28 := (c711 h · u27 u9 u2)
    have u29 := yes (c534 h u26 · u27 u9 u2)
    have u30 := (c712 h a1 · u28)
    have u31 := yes (c161 h u29 ·)
    have u32 := yes (c164 h a1 · u10 u31)
    have u33 := (c166 h · u24 u32)
    have u34 := (c165 h · u24 u32)
    have u35 := yes (c345 h u14 · u33 u1)
    have u36 := (c718 h u30 · u34 u33)
    have u37 := yes (c352 h u35 · u17)
    exact c719 h u37 u36

theorem c785 : E m 0 2 3 → E m 2 4 5 → E m 1 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c406 h a0 ·)
    have u1 := yes (c604 h a0 ·)
    have u2 := yes (c414 h a2 · u0)
    have u3 := yes (c606 h a2 · u1)
    have u4 := yes (c425 h a1 · u2)
    have u5 := yes (c610 h a1 · u3)
    have u6 := yes (c431 h u4 ·)
    exact c614 h u6 u5

theorem c786 : W m 388 2 4 → E m 2 4 5 → E m 1 3 4 → ¬ E m 0 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c785 h · a1 a2)
    have u1 := (c410 h · u0)
    have u2 := (c64 h a2 ·)
    have u3 := (c63 h a2 ·)
    have u4 := (c62 h a2 ·)
    have u5 := yes (c416 h a2 a0 u1 ·)
    have u6 := yes (c425 h a1 · a0)
    have u7 := yes (c411 h u5 · a3)
    have u8 := yes (c431 h u6 ·)
    have u9 := yes (c605 h u7 ·)
    have u10 := (c614 h u8 ·)
    have u11 := yes (c609 h u9 · u4 u3 u2)
    exact c610 h a1 u10 u11

theorem c787 : ¬ W m 257 2 4 → W m 485 2 4 → W m 487 2 4 → ¬ E m 0 2 4 → ¬ E m 0 2 3 → E m 1 3 4 → ¬ E m 0 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c734 h a5 a0 ·)
    have u1 := (c735 h a5 a0 ·)
    have u2 := (c731 h · u0)
    have u3 := (c732 h · u1)
    exact c781 h a1 a2 a6 u3 u2 a3 a4 a5

theorem c788 : E m 1 3 4 → ¬ E m 1 2 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c775 h · a1 a2)
    have u1 := (c759 h · a2)
    have u2 := yes (c335 h · u1)
    have u3 := (c46 h · a0)
    have u4 := yes (c339 h a0 · u2)
    have u5 := yes (c347 h u4 ·)
    have u6 := yes (c784 h · a0 a1 a2)
    have u7 := (c90 h · u6)
    have u8 := (c94 h · u6)
    have u9 := (c785 h · u6 a0)
    have u10 := (c685 h · u9)
    have u11 := (c786 h · u6 a0 u1)
    have u12 := (c415 h a0 u11 ·)
    have u13 := (c407 h · u12)
    have u14 := (c686 h · u13 u1)
    have u15 := yes (c334 h · u9 u13)
    have u16 := yes (c684 h · u9 u13)
    have u17 := (c690 h a0 · u10 u14)
    have u18 := yes (c340 h u15 · u3 a1)
    have u19 := yes (c691 h u16 · u3 a1)
    have u20 := (c700 h u17 · u0 a2)
    have u21 := yes (c778 h · u20 u19 u18 u5 u0)
    have u22 := yes (c229 h u21 ·)
    have u23 := yes (c247 h u21 ·)
    have u24 := yes (c225 h · u22 u7 u8 u0 a2)
    have u25 := yes (c245 h · u23 u7 u8 u0 a2)
    have u26 := yes (c787 h · u25 u24 u13 u9 a0 u1)
    have u27 := yes (c737 h u6 · u26)
    have u28 := (c738 h · u27)
    have u29 := (c193 h · u28)
    have u30 := (c189 h u6 u29 ·)
    have u31 := (c179 h a0 u30 ·)
    have u32 := (c180 h a0 u30 ·)
    have u33 := (c170 h · u31)
    have u34 := (c171 h · u32)
    exact c781 h u25 u24 u1 u34 u33 u13 u9 a0

theorem c789 : E m 1 4 6 → W m 489 2 4 → ¬ W m 489 1 4 → ¬ E m 1 3 4 → ¬ E m 1 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c50 h · a0)
    have u1 := (c54 h · a0)
    exact c273 h a2 a1 u0 u1 a4 a3

theorem c790 : E m 1 4 5 → W m 489 2 4 → ¬ W m 489 1 4 → ¬ E m 1 3 4 → ¬ E m 1 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c49 h · a0)
    have u1 := (c53 h · a0)
    exact c273 h a2 a1 u0 u1 a4 a3

theorem c791 : E m 2 4 5 → ¬ E m 1 2 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c759 h · a2)
    have u1 := (c788 h · a1 a2)
    have u2 := (c775 h · a1 a2)
    have u3 := yes (c485 h · u0)
    have u4 := yes (c486 h u3 · u1)
    have u5 := yes (c487 h u4 · a2)
    have u6 := yes (c488 h u5 ·)
    have u7 := yes (c351 h u6 ·)
    have u8 := yes (c348 h · u7 u2 a2)
    have u9 := yes (c342 h · u8 a1 u1)
    have u10 := yes (c336 h u9 · u0)
    have u11 := yes (c605 h u10 ·)
    have u12 := yes (c407 h u10 ·)
    have u13 := (c269 h u10 ·)
    have u14 := yes (c277 h u6 ·)
    have u15 := (c90 h · a0)
    have u16 := (c94 h · a0)
    have u17 := yes (c275 h · u14 u15 u16 u2 a2)
    have u18 := (c789 h · u17 u13 u1 a1)
    have u19 := (c790 h · u17 u13 u1 a1)
    have u20 := yes (c420 h u12 · u19 u18)
    have u21 := yes (c425 h a0 · u20)
    have u22 := yes (c431 h u21 ·)
    have u23 := (c614 h u22 ·)
    have u24 := (c610 h a0 u23 ·)
    have u25 := yes (c609 h u11 u24 u19 u18 ·)
    have u26 := (c51 h · u25)
    have u27 := (c55 h · u25)
    exact c273 h u13 u17 u26 u27 a1 u1

theorem c792 : E m 2 0 4 → ¬ E m 0 5 7 → E m 1 4 5 → ¬ E m 2 4 5 → W m 305 1 4 → W m 108 1 4 → ¬ W m 305 3 4 → ¬ W m 108 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c91 h a0 ·)
    have u1 := (c92 h a0 ·)
    have u2 := (c93 h a0 ·)
    have u3 := (c360 h a0 a6 ·)
    have u4 := (c153 h · a7 a3 u0 u1 u2)
    have u5 := (c359 h a2 u3 a4 ·)
    have u6 := (c149 h a2 u4 a5 ·)
    have u7 := yes (c356 h u5 · a1)
    exact c143 h u7 u6

theorem c793 : ¬ E m 1 2 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1
    have u0 := (c759 h · a1)
    have u1 := yes (c485 h · u0)
    have u2 := (c775 h · a0 a1)
    have u3 := (c788 h · a0 a1)
    have u4 := yes (c486 h u1 · u3)
    have u5 := yes (c487 h u4 · a1)
    have u6 := yes (c488 h u5 ·)
    have u7 := (c156 h u6 ·)
    have u8 := yes (c277 h u6 ·)
    have u9 := yes (c351 h u6 ·)
    have u10 := (c363 h u6 ·)
    have u11 := yes (c454 h u6 ·)
    have u12 := (c475 h u6 ·)
    have u13 := yes (c348 h · u9 u2 a1)
    have u14 := yes (c453 h · u11 u2 a1)
    have u15 := yes (c342 h · u13 a0 u3)
    have u16 := yes (c336 h u15 · u0)
    have u17 := yes (c140 h u16 ·)
    have u18 := (c269 h u16 ·)
    have u19 := yes (c354 h u16 ·)
    have u20 := yes (c458 h u16 ·)
    have u21 := (c791 h · a0 a1)
    have u22 := (c472 h · u12 u21)
    have u23 := yes (c468 h u20 u22 ·)
    have u24 := yes (c444 h u23 u14 ·)
    have u25 := (c790 h u23 · u18 u3 a0)
    have u26 := (c436 h · u24)
    have u27 := (c792 h · u26 u23 u21 u19 u17 u10 u7)
    have u28 := yes (c275 h u25 u8 u27 · u2 a1)
    have u29 := (c95 h u28 ·)
    have u30 := (c96 h u28 ·)
    have u31 := (c97 h u28 ·)
    have u32 := (c361 h u28 u10 ·)
    have u33 := (c153 h · u7 u21 u29 u30 u31)
    have u34 := (c359 h u23 u32 u19 ·)
    have u35 := (c149 h u23 u33 u17 ·)
    have u36 := yes (c356 h u34 · u26)
    exact c143 h u36 u35

theorem c794 : E m 2 1 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1
    have u0 := (c759 h · a1)
    have u1 := yes (c485 h · u0)
    have u2 := yes (c793 h · a1)
    have u3 := (c57 h u2 ·)
    have u4 := yes (c486 h u1 · u3)
    have u5 := yes (c487 h u4 · a1)
    have u6 := yes (c488 h u5 ·)
    have u7 := (c129 h u6 ·)
    have u8 := (c130 h u6 ·)
    have u9 := (c678 h · u7 u8)
    have u10 := (c561 h u6 ·)
    have u11 := (c61 h u2 ·)
    have u12 := (c60 h u2 ·)
    have u13 := (c59 h u2 ·)
    have u14 := (c58 h u2 ·)
    have u15 := (c94 h a0 ·)
    have u16 := (c95 h a0 ·)
    have u17 := (c96 h a0 ·)
    have u18 := (c97 h a0 ·)
    have u19 := (c671 h · u9 u15 u16)
    have u20 := (c559 h · u10 u15 u16 u17 u18)
    have u21 := (c666 h · u19 u14 u13)
    have u22 := (c557 h · u20 u14 u13 u12 u11)
    have u23 := yes (c770 h u21 ·)
    exact c548 h u23 u22

theorem c795 : ¬ E m 2 4 6 → ¬ E m 2 4 5 → W m 486 2 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c793 h · a3)
    have u1 := (c58 h u0 ·)
    have u2 := (c759 h · a3)
    have u3 := yes (c485 h · u2)
    have u4 := (c57 h u0 ·)
    have u5 := yes (c486 h u3 · u4)
    have u6 := yes (c487 h u5 · a3)
    have u7 := yes (c488 h u6 ·)
    have u8 := (c475 h u7 ·)
    have u9 := (c472 h · u8 a1)
    have u10 := (c468 h · u9 u1)
    have u11 := (c458 h · u10)
    have u12 := (c462 h u0 u9 ·)
    have u13 := (c129 h u7 ·)
    have u14 := (c130 h u7 ·)
    have u15 := (c678 h · u13 u14)
    have u16 := (c581 h u7 ·)
    have u17 := (c59 h u0 ·)
    have u18 := (c579 h · u16 a1 a0)
    have u19 := (c671 h · u15 a1 a0)
    have u20 := (c569 h u0 u18 ·)
    have u21 := (c666 h · u19 u1 u17)
    have u22 := (c565 h · u20)
    have u23 := yes (c770 h u21 ·)
    have u24 := yes (c460 h u12 · u11 u22)
    have u25 := (c15 h · u23)
    have u26 := (c515 h u24 ·)
    have u27 := (c518 h · u25 u11 u2)
    exact c520 h u0 a2 u26 u27

theorem c796 : W m 489 1 2 → ¬ E m 0 0 2 → False :=
  by
    intro a0 a1
    have u0 := (c267 h · a0)
    exact c270 h a0 a1 u0

theorem c797 : ¬ E m 2 4 5 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c759 h · a2)
    have u1 := yes (c485 h · u0)
    have u2 := yes (c793 h · a2)
    have u3 := (c57 h u2 ·)
    have u4 := yes (c486 h u1 · u3)
    have u5 := yes (c487 h u4 · a2)
    have u6 := yes (c488 h u5 ·)
    have u7 := yes (c525 h u6 ·)
    have u8 := (c794 h · a2)
    have u9 := yes (c524 h · u7 u8 a1 a2)
    have u10 := (c500 h u6 ·)
    have u11 := (c475 h u6 ·)
    have u12 := yes (c277 h u6 ·)
    have u13 := (c58 h u2 ·)
    have u14 := (c472 h · u11 a0)
    have u15 := (c499 h · u10 a0)
    have u16 := (c468 h · u14 u13)
    have u17 := (c494 h u2 u15 ·)
    have u18 := (c497 h · u15 u13)
    have u19 := (c458 h · u16)
    have u20 := (c490 h · u17)
    have u21 := (c492 h · u18)
    have u22 := yes (c795 h · a0 u9 a2)
    have u23 := (c91 h · u22)
    have u24 := yes (c275 h · u12 u23 u8 a1 a2)
    have u25 := (c796 h · u20)
    have u26 := yes (c272 h u2 u24 u25 ·)
    have u27 := (c268 h · u26)
    exact c271 h u26 u21 u27 u19 u0

theorem c798 : E m 0 0 4 → E m 2 4 5 → E m 1 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c60 h a2 ·)
    have u1 := (c59 h a2 ·)
    have u2 := (c58 h a2 ·)
    have u3 := yes (c171 h a0 ·)
    have u4 := yes (c732 h a0 ·)
    have u5 := yes (c184 h u3 · u2 u1)
    have u6 := yes (c736 h u4 · u2 u1 u0)
    have u7 := yes (c189 h a1 · u5)
    have u8 := yes (c737 h a1 · u6)
    have u9 := yes (c193 h u7 ·)
    exact c738 h u9 u8

theorem c799 : W m 489 1 4 → ¬ E m 0 0 4 → ¬ E m 0 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c268 h · a0)
    have u1 := (c269 h · a0)
    exact c271 h a0 a1 u0 u1 a2

theorem c800 : ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1
    have u0 := (c794 h · a1)
    have u1 := (c759 h · a1)
    have u2 := yes (c485 h · u1)
    have u3 := yes (c793 h · a1)
    have u4 := (c57 h u3 ·)
    have u5 := yes (c486 h u2 · u4)
    have u6 := yes (c487 h u5 · a1)
    have u7 := yes (c488 h u6 ·)
    have u8 := yes (c277 h u7 ·)
    have u9 := yes (c797 h · a0 a1)
    have u10 := (c90 h · u9)
    have u11 := yes (c275 h · u8 u10 u0 a0 a1)
    have u12 := (c798 h · u9 u3)
    have u13 := (c799 h · u12 u1)
    have u14 := yes (c272 h u3 u11 · u13)
    have u15 := yes (c796 h u14 ·)
    have u16 := yes (c169 h u15 ·)
    have u17 := yes (c730 h u15 ·)
    have u18 := yes (c177 h u3 · u16)
    have u19 := yes (c733 h u3 · u17)
    have u20 := yes (c189 h u9 · u18)
    have u21 := yes (c737 h u9 · u19)
    have u22 := yes (c193 h u20 ·)
    exact c738 h u22 u21

theorem c801 : ¬ E m 2 3 4 → False :=
  by
    intro a0
    have u0 := (c759 h · a0)
    have u1 := yes (c485 h · u0)
    have u2 := yes (c793 h · a0)
    have u3 := (c57 h u2 ·)
    have u4 := yes (c486 h u1 · u3)
    have u5 := yes (c487 h u4 · a0)
    have u6 := yes (c488 h u5 ·)
    have u7 := (c156 h u6 ·)
    have u8 := (c428 h u6 ·)
    have u9 := yes (c800 h · a0)
    have u10 := (c151 h u9 u7 ·)
    have u11 := (c422 h u9 u8 ·)
    have u12 := (c146 h u2 u10 ·)
    have u13 := (c147 h u2 u10 ·)
    have u14 := (c413 h u2 u11 ·)
    have u15 := (c138 h · u12)
    have u16 := (c141 h · u12)
    have u17 := (c142 h · u12)
    have u18 := (c140 h · u13)
    exact c409 h u14 u15 u18 u16 u17

theorem c802 : E m 2 2 3 → False :=
  by
    intro a0
    have u0 := yes (c801 h ·)
    exact c85 h a0 u0

theorem c803 : E m 2 2 4 → False :=
  by
    intro a0
    have u0 := yes (c801 h ·)
    exact c98 h a0 u0

theorem c804 : E m 2 4 5 → False :=
  by
    intro a0
    have u0 := yes (c801 h ·)
    exact c103 h u0 a0

theorem c805 : E m 2 4 6 → False :=
  by
    intro a0
    have u0 := yes (c801 h ·)
    exact c104 h u0 a0

theorem c806 : E m 2 4 7 → False :=
  by
    intro a0
    have u0 := yes (c801 h ·)
    exact c105 h u0 a0

theorem c807 : E m 2 4 8 → False :=
  by
    intro a0
    have u0 := yes (c801 h ·)
    exact c106 h u0 a0

theorem c808 : E m 3 5 6 → E m 1 2 4 → False :=
  by
    intro a0 a1
    have u0 := (c804 h ·)
    have u1 := yes (c801 h ·)
    have u2 := (c58 h a1 ·)
    have u3 := (c57 h a1 ·)
    have u4 := (c133 h · a0)
    have u5 := (c136 h · a0)
    have u6 := yes (c677 h a0 ·)
    have u7 := (c477 h · u4)
    have u8 := (c583 h · u4 u5)
    have u9 := yes (c673 h · u6 u0)
    have u10 := (c470 h u1 u7 ·)
    have u11 := (c471 h u1 u7 ·)
    have u12 := (c575 h u1 u8 ·)
    have u13 := (c576 h u1 u8 ·)
    have u14 := yes (c667 h · u9 u2)
    have u15 := (c462 h a1 u11 ·)
    have u16 := (c468 h · u11 u2)
    have u17 := (c569 h a1 u13 ·)
    have u18 := (c658 h · u14)
    have u19 := (c458 h · u16)
    have u20 := (c565 h · u17)
    have u21 := yes (c567 h · u18)
    have u22 := yes (c460 h u15 · u19 u20)
    have u23 := yes (c457 h u22 ·)
    have u24 := yes (c563 h u22 ·)
    have u25 := yes (c467 h u23 u10 u3 ·)
    exact c570 h u25 u12 u24 u21

theorem c809 : E m 0 5 6 → ¬ W m 292 2 6 → W m 385 3 6 → E m 2 5 6 → E m 1 3 5 → ¬ W m 385 1 3 → E m 1 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c67 h a4 ·)
    have u1 := (c48 h a4 ·)
    have u2 := (c59 h a6 ·)
    have u3 := (c40 h a6 ·)
    have u4 := (c174 h a0 ·)
    have u5 := (c175 h a0 ·)
    have u6 := yes (c588 h a0 ·)
    have u7 := (c181 h a4 · a5 u4)
    have u8 := yes (c597 h u6 a1 ·)
    have u9 := yes (c190 h a3 a2 u7 ·)
    have u10 := (c69 h · u8)
    have u11 := (c70 h · u8)
    exact c185 h u5 u9 u10 u11 u3 u1 u2 u0

theorem c810 : E m 0 2 3 → ¬ W m 452 2 3 → E m 1 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c807 h ·)
    have u1 := (c804 h ·)
    have u2 := (c805 h ·)
    have u3 := (c806 h ·)
    have u4 := yes (c801 h ·)
    have u5 := (c808 h · a2)
    have u6 := (c431 h · u5)
    have u7 := (c59 h a2 ·)
    have u8 := (c57 h a2 ·)
    have u9 := (c40 h a2 ·)
    have u10 := (c2 h a0 ·)
    have u11 := (c11 h a0 ·)
    have u12 := yes (c138 h a0 ·)
    have u13 := yes (c139 h a0 ·)
    have u14 := (c172 h a0 ·)
    have u15 := (c279 h a0 ·)
    have u16 := (c280 h a0 ·)
    have u17 := yes (c406 h a0 ·)
    have u18 := yes (c432 h a0 ·)
    have u19 := yes (c433 h a0 ·)
    have u20 := yes (c457 h a0 ·)
    have u21 := yes (c563 h a0 ·)
    have u22 := yes (c585 h a0 ·)
    have u23 := yes (c604 h a0 ·)
    have u24 := yes (c146 h a2 · u12)
    have u25 := yes (c441 h a2 · u18)
    have u26 := yes (c467 h u20 a1 u8 ·)
    have u27 := yes (c153 h u24 · u1 u2 u3 u0)
    have u28 := (c48 h u26 ·)
    have u29 := (c67 h u26 ·)
    have u30 := yes (c417 h u26 · u17)
    have u31 := yes (c594 h u26 · u22)
    have u32 := yes (c607 h u26 · u23)
    have u33 := (c286 h u26 · u16)
    have u34 := yes (c443 h u26 · u19)
    have u35 := yes (c148 h u26 · u13)
    have u36 := yes (c427 h u30 u6 ·)
    have u37 := (c107 h u36 ·)
    have u38 := (c108 h u36 ·)
    have u39 := yes (c152 h u36 · u35)
    have u40 := yes (c611 h u36 · u32)
    have u41 := (c157 h · u27 u39)
    have u42 := (c612 h · u40)
    have u43 := (c613 h · u40)
    have u44 := yes (c615 h u40 ·)
    have u45 := (c134 h · u44)
    have u46 := (c135 h · u44)
    have u47 := (c137 h · u44)
    have u48 := yes (c310 h u44 ·)
    have u49 := yes (c194 h · u45 u46 u42 u43 u41 u5)
    have u50 := (c603 h · u5 u47)
    have u51 := yes (c307 h · u48 u3 u37 u38)
    have u52 := (c599 h u36 u50 u31 ·)
    have u53 := (c809 h · u52 u49 u36 u26 u14 a2)
    have u54 := yes (c567 h · u53)
    have u55 := yes (c570 h u26 · u21 u54)
    have u56 := yes (c575 h u4 · u55)
    have u57 := yes (c583 h u56 · u41)
    have u58 := yes (c292 h u57 ·)
    have u59 := yes (c293 h u57 ·)
    have u60 := yes (c455 h u57 ·)
    have u61 := yes (c289 h u4 u58 u33 ·)
    have u62 := yes (c290 h u36 u59 ·)
    have u63 := yes (c451 h u36 u60 ·)
    have u64 := yes (c284 h a2 u61 u15 ·)
    have u65 := yes (c287 h u26 u62 u16 ·)
    have u66 := yes (c449 h · u63 u9 u28 u7 u29)
    have u67 := yes (c739 h · u34 u25 u63 u51)
    have u68 := (c282 h · u64)
    have u69 := (c283 h · u65)
    have u70 := (c438 h · u66)
    exact c440 h u67 u10 u11 u68 u69 u70

theorem c811 : ¬ E m 0 2 3 → ¬ W m 452 1 2 → ¬ E m 0 2 4 → E m 1 2 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c802 h ·)
    have u1 := (c805 h ·)
    have u2 := (c804 h ·)
    have u3 := (c806 h ·)
    have u4 := (c808 h · a3)
    have u5 := (c431 h · u4)
    have u6 := (c39 h · a3)
    have u7 := yes (c721 h · a0)
    have u8 := yes (c460 h a1 a0 a2 ·)
    have u9 := yes (c722 h u7 · u6)
    have u10 := yes (c408 h u8 ·)
    have u11 := yes (c565 h u8 ·)
    have u12 := yes (c566 h u8 ·)
    have u13 := yes (c587 h u8 ·)
    have u14 := yes (c723 h u9 · u0)
    have u15 := yes (c569 h a3 · u11)
    have u16 := yes (c591 h a3 · u13)
    have u17 := yes (c724 h u14 ·)
    have u18 := yes (c579 h u15 · u2 u1)
    have u19 := yes (c600 h u16 · u2 u1 u3)
    have u20 := (c114 h u17 ·)
    have u21 := (c119 h u17 ·)
    have u22 := (c601 h · u19)
    have u23 := yes (c584 h · u20 u21 u22)
    have u24 := yes (c583 h u18 u22 ·)
    have u25 := (c582 h u24 u18 ·)
    have u26 := (c580 h · u25)
    have u27 := (c573 h · u26 u12)
    have u28 := (c577 h · u23 u26)
    have u29 := yes (c421 h u10 · u27)
    exact c427 h u29 u5 u28

theorem c812 : E m 0 2 3 → ¬ E m 0 3 4 → E m 1 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c804 h ·)
    have u1 := (c806 h ·)
    have u2 := (c805 h ·)
    have u3 := yes (c801 h ·)
    have u4 := (c60 h a2 ·)
    have u5 := (c59 h a2 ·)
    have u6 := (c58 h a2 ·)
    have u7 := (c57 h a2 ·)
    have u8 := (c9 h a0 ·)
    have u9 := (c10 h a0 ·)
    have u10 := (c11 h a0 ·)
    have u11 := (c12 h a0 ·)
    have u12 := yes (c406 h a0 ·)
    have u13 := yes (c457 h a0 ·)
    have u14 := yes (c644 h a0 ·)
    have u15 := yes (c810 h a0 · a2)
    have u16 := yes (c391 h · a1 u8 u9 u10 u11)
    have u17 := yes (c470 h u3 · u15)
    have u18 := yes (c477 h u17 ·)
    have u19 := (c308 h u18 ·)
    have u20 := (c399 h u18 ·)
    have u21 := (c429 h u18 ·)
    have u22 := (c655 h u18 ·)
    have u23 := (c476 h u18 u17 ·)
    have u24 := (c306 h · u19 u0 u2 u1)
    have u25 := (c396 h u3 u20 ·)
    have u26 := (c423 h u3 u21 ·)
    have u27 := (c653 h u3 u22 ·)
    have u28 := (c473 h · u23)
    have u29 := (c302 h · u24 u6 u5 u4)
    have u30 := (c465 h · u28 u13)
    have u31 := (c294 h · u29)
    have u32 := yes (c419 h u12 u26 u7 u30 ·)
    have u33 := (c394 h u32 u25 u16 ·)
    have u34 := (c651 h u32 u27 u14 ·)
    have u35 := (c389 h · u33)
    have u36 := yes (c648 h u34 ·)
    have u37 := yes (c296 h u29 u31 u35 ·)
    exact c35 h u37 u36

theorem c813 : ¬ E m 0 2 3 → ¬ E m 0 2 4 → E m 1 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c801 h ·)
    have u1 := (c804 h ·)
    have u2 := yes (c811 h a0 · a1 a2)
    have u3 := (c459 h · u2)
    have u4 := yes (c462 h a2 · u2)
    have u5 := yes (c472 h u4 · u1)
    have u6 := yes (c477 h u5 ·)
    have u7 := (c429 h u6 ·)
    have u8 := (c655 h u6 ·)
    have u9 := (c424 h u0 u7 ·)
    have u10 := (c654 h u0 u8 ·)
    have u11 := (c413 h a2 u9 ·)
    have u12 := (c650 h a2 u10 ·)
    have u13 := yes (c409 h u11 a0 a1 u3 ·)
    exact c646 h u13 u12

theorem c814 : E m 0 2 4 → E m 1 2 4 → False :=
  by
    intro a0 a1
    have u0 := (c806 h ·)
    have u1 := (c805 h ·)
    have u2 := (c804 h ·)
    have u3 := (c807 h ·)
    have u4 := (c61 h a1 ·)
    have u5 := (c60 h a1 ·)
    have u6 := (c59 h a1 ·)
    have u7 := (c58 h a1 ·)
    have u8 := (c19 h a0 ·)
    have u9 := (c20 h a0 ·)
    have u10 := (c21 h a0 ·)
    have u11 := (c22 h a0 ·)
    have u12 := (c771 h · u8 u9 u4 u5 u6 u7 u3 u0 u1 u2)
    exact c553 h u12 u8 u9 u10 u11

theorem c815 : ¬ E m 0 2 4 → E m 1 2 4 → False :=
  by
    intro a0 a1
    have u0 := yes (c813 h · a0 a1)
    have u1 := (c8 h u0 ·)
    exact c812 h u0 u1 a1

theorem c816 : E m 1 2 4 → False :=
  by
    intro a0
    have u0 := (c814 h · a0)
    exact c815 h u0 a0

theorem c817 : ¬ E m 3 4 5 → W m 432 3 4 → E m 0 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c801 h ·)
    have u1 := (c804 h ·)
    have u2 := yes (c457 h a2 ·)
    have u3 := yes (c406 h a2 ·)
    have u4 := (c477 h · a0)
    have u5 := yes (c679 h · a0)
    have u6 := yes (c678 h a1 a0 ·)
    have u7 := (c470 h u0 u4 ·)
    have u8 := (c471 h u0 u4 ·)
    have u9 := yes (c673 h · u5 u1)
    have u10 := (c136 h u6 ·)
    have u11 := (c676 h u6 a1 ·)
    have u12 := (c463 h · u8 u2)
    have u13 := (c431 h · u10)
    have u14 := (c670 h · u11 u9)
    have u15 := yes (c467 h u2 u7 u12 ·)
    have u16 := (c427 h · u13 u14)
    exact c417 h u15 u16 u3

theorem c818 : ¬ E m 0 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 5 → ¬ E m 0 4 7 → ¬ E m 1 4 6 → E m 0 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c804 h ·)
    have u1 := (c806 h ·)
    have u2 := (c805 h ·)
    have u3 := yes (c770 h · a0)
    have u4 := yes (c666 h u3 · a2 a4)
    have u5 := yes (c671 h u4 · u0 u2)
    have u6 := yes (c817 h · u5 a5)
    have u7 := (c308 h u6 ·)
    have u8 := (c306 h · u7 u0 u2 u1)
    have u9 := (c302 h · u8 a2 a4 a1)
    have u10 := (c294 h · u9)
    exact c296 h u9 u10 a0 a3

theorem c819 : E m 3 4 5 → E m 0 4 6 → E m 0 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c816 h ·)
    have u1 := yes (c801 h ·)
    have u2 := yes (c389 h a1 ·)
    have u3 := (c32 h a1 ·)
    have u4 := (c11 h a2 ·)
    have u5 := (c10 h a2 ·)
    have u6 := (c9 h a2 ·)
    have u7 := (c8 h a2 ·)
    have u8 := (c12 h a2 ·)
    have u9 := yes (c391 h · u7 u6 u5 u4 u8)
    have u10 := (c1 h a2 ·)
    have u11 := (c633 h · u10 u7)
    have u12 := yes (c585 h a2 ·)
    have u13 := yes (c406 h a2 ·)
    have u14 := (c399 h a0 ·)
    have u15 := (c429 h a0 ·)
    have u16 := (c601 h a0 ·)
    have u17 := yes (c642 h a0 ·)
    have u18 := (c396 h u1 u14 ·)
    have u19 := (c397 h u1 u14 ·)
    have u20 := (c423 h u1 u15 ·)
    have u21 := (c598 h u1 u16 ·)
    have u22 := (c394 h · u18 u9 u2)
    have u23 := (c392 h · u19 u9)
    have u24 := yes (c419 h u13 u20 u23 · u22)
    have u25 := (c637 h u11 · u0 u23)
    have u26 := (c593 h u24 u21 u12 ·)
    have u27 := yes (c638 h u1 u17 · u25)
    have u28 := yes (c589 h u26 u3 ·)
    have u29 := yes (c635 h u24 u27 ·)
    exact c631 h u28 u29

theorem c820 : E m 0 4 6 → E m 0 2 3 → False :=
  by
    intro a0 a1
    have u0 := yes (c801 h ·)
    have u1 := yes (c563 h a1 ·)
    have u2 := yes (c457 h a1 ·)
    have u3 := yes (c406 h a1 ·)
    have u4 := (c32 h a0 ·)
    have u5 := yes (c567 h · u4)
    have u6 := (c819 h · a0 a1)
    have u7 := (c477 h · u6)
    have u8 := (c470 h u0 u7 ·)
    have u9 := (c471 h u0 u7 ·)
    have u10 := (c463 h · u9 u2)
    have u11 := yes (c467 h u2 u8 u10 ·)
    have u12 := yes (c417 h u11 · u3)
    have u13 := yes (c571 h u11 · u5)
    have u14 := yes (c570 h u11 · u1 u5)
    have u15 := yes (c575 h u0 · u14)
    have u16 := yes (c583 h u15 u6 ·)
    have u17 := (c582 h u16 u15 ·)
    have u18 := (c136 h u16 ·)
    have u19 := (c578 h · u17 u13)
    have u20 := (c431 h · u18)
    exact c427 h u12 u20 u19

theorem c821 : ¬ E m 1 4 5 → ¬ E m 0 4 7 → ¬ E m 1 4 6 → E m 0 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c805 h ·)
    have u1 := (c804 h ·)
    have u2 := yes (c801 h ·)
    have u3 := (c816 h ·)
    have u4 := (c820 h · a3)
    have u5 := yes (c770 h · u4)
    have u6 := (c1 h a3 ·)
    have u7 := (c8 h a3 ·)
    have u8 := (c336 h · u6 u7)
    have u9 := yes (c818 h u4 · a0 a1 a2 a3)
    have u10 := yes (c666 h u5 · a0 a2)
    have u11 := (c51 h · u9)
    have u12 := (c55 h · u9)
    have u13 := (c64 h · u9)
    have u14 := yes (c671 h u10 · u1 u0)
    have u15 := (c342 h u8 · u3 u13)
    have u16 := yes (c817 h · u14 a3)
    have u17 := (c344 h u2 · u15)
    have u18 := (c192 h u16 ·)
    have u19 := yes (c353 h u17 ·)
    have u20 := (c188 h u2 u18 ·)
    have u21 := yes (c208 h u19 ·)
    have u22 := yes (c330 h u19 ·)
    have u23 := (c184 h · u20 a0 a2)
    have u24 := yes (c203 h u2 u21 ·)
    have u25 := yes (c329 h u2 u22 ·)
    have u26 := (c171 h · u23)
    have u27 := yes (c200 h · u24 u11 u12 u3 u13)
    have u28 := yes (c328 h · u25 u11 u12 u3 u13)
    have u29 := yes (c196 h u27 u26 · u6 u7)
    exact c327 h u29 u28

theorem c822 : E m 1 4 5 → E m 0 2 3 → False :=
  by
    intro a0 a1
    have u0 := yes (c801 h ·)
    have u1 := (c816 h ·)
    have u2 := (c1 h a1 ·)
    have u3 := (c8 h a1 ·)
    have u4 := (c336 h · u2 u3)
    have u5 := (c49 h · a0)
    have u6 := (c53 h · a0)
    have u7 := (c62 h · a0)
    have u8 := (c342 h u4 · u1 u7)
    have u9 := (c344 h u0 · u8)
    have u10 := yes (c353 h u9 ·)
    have u11 := yes (c330 h u10 ·)
    have u12 := yes (c719 h u10 ·)
    have u13 := yes (c329 h u0 u11 ·)
    have u14 := yes (c717 h u0 u12 ·)
    have u15 := yes (c328 h · u13 u5 u6 u1 u7)
    have u16 := yes (c714 h · u14 u6 u1 u7)
    have u17 := (c327 h · u15)
    exact c711 h u16 u17 u2 u3

theorem c823 : ¬ E m 1 4 6 → E m 0 2 3 → False :=
  by
    intro a0 a1
    have u0 := (c805 h ·)
    have u1 := (c804 h ·)
    have u2 := yes (c801 h ·)
    have u3 := (c822 h · a1)
    have u4 := (c820 h · a1)
    have u5 := yes (c770 h · u4)
    have u6 := (c11 h a1 ·)
    have u7 := (c10 h a1 ·)
    have u8 := (c9 h a1 ·)
    have u9 := (c8 h a1 ·)
    have u10 := (c12 h a1 ·)
    have u11 := yes (c391 h · u9 u8 u7 u6 u10)
    have u12 := yes (c644 h a1 ·)
    have u13 := yes (c585 h a1 ·)
    have u14 := yes (c406 h a1 ·)
    have u15 := yes (c666 h u5 · u3 a0)
    have u16 := yes (c821 h u3 · a0 a1)
    have u17 := yes (c671 h u15 · u1 u0)
    have u18 := (c34 h u16 ·)
    have u19 := (c35 h u16 ·)
    have u20 := yes (c817 h · u17 a1)
    have u21 := yes (c648 h · u19)
    have u22 := (c399 h u20 ·)
    have u23 := (c429 h u20 ·)
    have u24 := (c601 h u20 ·)
    have u25 := (c655 h u20 ·)
    have u26 := (c396 h u2 u22 ·)
    have u27 := (c397 h u2 u22 ·)
    have u28 := (c423 h u2 u23 ·)
    have u29 := (c598 h u2 u24 ·)
    have u30 := (c653 h u2 u25 ·)
    have u31 := (c392 h · u27 u11)
    have u32 := (c651 h · u30 u12 u21)
    have u33 := yes (c419 h u14 u28 u31 · u32)
    have u34 := (c393 h u33 u26 u11 ·)
    have u35 := (c593 h u33 u29 u13 ·)
    have u36 := (c390 h · u34)
    exact c589 h u35 u36 u18

theorem c824 : E m 0 2 3 → False :=
  by
    intro a0
    have u0 := yes (c801 h ·)
    have u1 := (c816 h ·)
    have u2 := (c1 h a0 ·)
    have u3 := (c8 h a0 ·)
    have u4 := (c336 h · u2 u3)
    have u5 := yes (c823 h · a0)
    have u6 := (c50 h · u5)
    have u7 := (c54 h · u5)
    have u8 := (c63 h · u5)
    have u9 := (c342 h u4 · u1 u8)
    have u10 := (c344 h u0 · u9)
    have u11 := yes (c353 h u10 ·)
    have u12 := yes (c330 h u11 ·)
    have u13 := yes (c719 h u11 ·)
    have u14 := yes (c329 h u0 u12 ·)
    have u15 := yes (c717 h u0 u13 ·)
    have u16 := yes (c328 h · u14 u6 u7 u1 u8)
    have u17 := yes (c714 h · u15 u7 u1 u8)
    have u18 := (c327 h · u16)
    exact c711 h u17 u18 u2 u3

theorem c825 : W m 436 1 3 → False :=
  by
    intro a0
    have u0 := (c824 h ·)
    exact c318 h a0 u0

theorem c826 : W m 484 1 3 → False :=
  by
    intro a0
    have u0 := (c824 h ·)
    exact c685 h a0 u0

theorem c827 : ¬ W m 500 1 2 → False :=
  by
    intro a0
    have u0 := (c824 h ·)
    exact c721 h a0 u0

theorem c828 : W m 432 2 4 → ¬ W m 304 2 4 → ¬ E m 0 4 7 → E m 1 4 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c663 h a3 a0 ·)
    have u1 := yes (c664 h a3 a0 ·)
    have u2 := (c657 h · u0)
    have u3 := yes (c661 h u1 u2 ·)
    have u4 := (c30 h · u3)
    have u5 := yes (c295 h u3 ·)
    have u6 := yes (c296 h · u4 u2 a2)
    exact c301 h a3 a1 u6 u5

theorem c829 : E m 1 3 5 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → W m 484 3 4 → W m 436 3 4 → E m 1 4 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c825 h ·)
    have u1 := (c826 h ·)
    have u2 := yes (c801 h ·)
    have u3 := (c816 h ·)
    have u4 := (c63 h · a5)
    have u5 := (c47 h · a0)
    have u6 := (c320 h a0 · u0)
    have u7 := (c692 h u1 · u5)
    have u8 := yes (c324 h u2 a4 u6 ·)
    have u9 := yes (c696 h u2 a3 u7 ·)
    have u10 := yes (c322 h a5 u8 ·)
    have u11 := yes (c693 h · u9 u3 u4)
    have u12 := (c743 h u9 u3 ·)
    have u13 := (c316 h · u10)
    have u14 := yes (c686 h u11 · u12)
    have u15 := yes (c319 h u10 · u13 a1 a2)
    exact c4 h u14 u15

theorem c830 : E m 0 2 4 → ¬ E m 0 0 3 → ¬ E m 1 3 5 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → ¬ W m 324 2 4 → ¬ W m 454 3 3 → W m 481 3 4 → W m 436 3 4 → E m 1 4 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c816 h ·)
    have u1 := (c824 h ·)
    have u2 := yes (c801 h ·)
    have u3 := (c825 h ·)
    have u4 := (c66 h · a9)
    have u5 := (c63 h · a9)
    have u6 := (c54 h · a9)
    have u7 := (c50 h · a9)
    have u8 := (c4 h a0 ·)
    have u9 := yes (c401 h a0 ·)
    have u10 := (c531 h a0 ·)
    have u11 := (c532 h a0 ·)
    have u12 := yes (c645 h a0 ·)
    have u13 := yes (c403 h u9 · u4)
    have u14 := (c538 h u11 · u7 u6 u0 u5)
    have u15 := (c652 h a9 a5 u12 ·)
    have u16 := (c404 h u2 a6 · u13)
    have u17 := yes (c539 h u2 a7 · u14)
    have u18 := (c647 h · u15)
    have u19 := (c402 h · u16 u5 a2)
    have u20 := (c319 h · u8 u18 a3 a4)
    have u21 := (c400 h · u19)
    have u22 := (c322 h a9 · u20)
    have u23 := (c533 h · a1 u21 u1)
    have u24 := yes (c324 h u2 a8 · u22)
    have u25 := (c536 h · u17 u10 u23)
    exact c323 h u3 u24 u25

theorem c831 : E m 1 2 3 → ¬ E m 0 2 6 → ¬ E m 0 2 4 → E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c801 h ·)
    have u1 := (c824 h ·)
    have u2 := (c601 h a3 ·)
    have u3 := (c598 h u0 u2 ·)
    have u4 := (c429 h a3 ·)
    have u5 := (c423 h u0 u4 ·)
    have u6 := (c590 h a0 u3 ·)
    have u7 := (c412 h a0 u5 ·)
    have u8 := (c587 h · u6)
    exact c409 h u7 u1 a2 u8 a1

theorem c832 : ¬ E m 1 2 3 → W m 484 1 2 → False :=
  by
    intro a0 a1
    have u0 := yes (c827 h ·)
    have u1 := (c816 h ·)
    have u2 := (c803 h ·)
    have u3 := (c802 h ·)
    have u4 := yes (c722 h u0 · a0)
    have u5 := yes (c691 h a1 · a0 u1)
    have u6 := yes (c723 h u4 · u3)
    have u7 := yes (c697 h u5 · u3 u2)
    have u8 := yes (c724 h u6 ·)
    exact c701 h u8 u7

theorem c833 : ¬ E m 0 2 4 → E m 3 4 5 → False :=
  by
    intro a0 a1
    have u0 := yes (c801 h ·)
    have u1 := (c824 h ·)
    have u2 := (c655 h a1 ·)
    have u3 := (c653 h u0 u2 ·)
    have u4 := yes (c684 h · u1 a0)
    have u5 := yes (c832 h · u4)
    have u6 := (c649 h u5 u3 ·)
    have u7 := yes (c831 h u5 · a0 a1)
    exact c646 h u7 u6

theorem c834 : E m 3 4 5 → ¬ E m 0 4 7 → E m 1 4 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c806 h ·)
    have u1 := (c805 h ·)
    have u2 := yes (c801 h ·)
    have u3 := (c804 h ·)
    have u4 := (c71 h · a2)
    have u5 := (c66 h · a2)
    have u6 := (c63 h · a2)
    have u7 := (c125 h · a0)
    have u8 := (c126 h · a0)
    have u9 := (c127 h · a0)
    have u10 := (c129 h · a0)
    have u11 := (c132 h · a0)
    have u12 := (c192 h a0 ·)
    have u13 := (c308 h a0 ·)
    have u14 := yes (c325 h a0 ·)
    have u15 := (c655 h a0 ·)
    have u16 := yes (c744 h a0 ·)
    have u17 := yes (c543 h · u7 u8 u9 u10)
    have u18 := (c405 h · u10 u11)
    have u19 := (c187 h u2 u12 ·)
    have u20 := (c306 h · u13 u3 u1 u0)
    have u21 := (c654 h u2 u15 ·)
    have u22 := (c828 h · u20 a1 a2)
    have u23 := (c672 h u22 ·)
    have u24 := yes (c675 h a0 u23 ·)
    have u25 := yes (c673 h · u24 u3)
    have u26 := yes (c667 h · u25 u5)
    have u27 := (c658 h · u26)
    have u28 := yes (c833 h · a0)
    have u29 := (c20 h u28 ·)
    have u30 := (c829 h · u29 u27 u16 u14 a2)
    have u31 := (c183 h · u19 u6 u30 u4)
    have u32 := yes (c830 h u28 · u30 u29 u27 u21 u18 u17 u14 a2)
    exact c170 h u32 u31

theorem c835 : ¬ E m 3 4 5 → E m 1 4 6 → False :=
  by
    intro a0 a1
    have u0 := (c804 h ·)
    have u1 := (c824 h ·)
    have u2 := yes (c801 h ·)
    have u3 := (c72 h a1 ·)
    have u4 := (c66 h · a1)
    have u5 := (c477 h · a0)
    have u6 := yes (c679 h · a0)
    have u7 := (c470 h u2 u5 ·)
    have u8 := (c471 h u2 u5 ·)
    have u9 := yes (c673 h · u6 u0)
    have u10 := (c468 h · u8 u4)
    have u11 := yes (c667 h · u9 u4)
    have u12 := (c458 h · u10)
    have u13 := (c658 h · u11)
    have u14 := yes (c684 h · u1 u12)
    have u15 := yes (c567 h · u13)
    have u16 := yes (c832 h · u14)
    have u17 := yes (c574 h u15 · u3)
    have u18 := (c461 h u16 u7 ·)
    have u19 := yes (c460 h u18 u1 u12 ·)
    have u20 := yes (c408 h u19 ·)
    have u21 := yes (c565 h u19 ·)
    have u22 := yes (c421 h u20 · u3)
    have u23 := yes (c568 h u16 · u21)
    have u24 := yes (c575 h u2 · u23)
    have u25 := yes (c583 h u24 a0 ·)
    have u26 := (c582 h u25 u24 ·)
    have u27 := (c136 h u25 ·)
    have u28 := (c578 h · u26 u17)
    have u29 := (c431 h · u27)
    exact c427 h u22 u29 u28

theorem c836 : E m 1 4 6 → False :=
  by
    intro a0
    have u0 := yes (c835 h · a0)
    have u1 := yes (c833 h · u0)
    have u2 := yes (c834 h u0 · a0)
    exact c21 h u1 u2

theorem c837 : E m 3 4 5 → False :=
  by
    intro a0
    have u0 := (c804 h ·)
    have u1 := (c806 h ·)
    have u2 := (c805 h ·)
    have u3 := yes (c801 h ·)
    have u4 := (c836 h ·)
    have u5 := (c131 h a0 ·)
    have u6 := (c133 h a0 ·)
    have u7 := (c308 h a0 ·)
    have u8 := (c309 h a0 ·)
    have u9 := yes (c375 h a0 ·)
    have u10 := (c429 h a0 ·)
    have u11 := (c430 h a0 ·)
    have u12 := (c602 h a0 ·)
    have u13 := yes (c833 h · a0)
    have u14 := (c306 h · u7 u0 u2 u1)
    have u15 := (c424 h u3 u10 ·)
    have u16 := (c19 h u13 ·)
    have u17 := (c20 h u13 ·)
    have u18 := (c21 h u13 ·)
    have u19 := (c173 h u13 ·)
    have u20 := (c371 h u13 ·)
    have u21 := yes (c407 h u13 ·)
    have u22 := yes (c586 h u13 ·)
    have u23 := yes (c605 h u13 ·)
    have u24 := yes (c296 h · u16 u17 u18)
    have u25 := yes (c420 h u21 u15 · u4)
    have u26 := yes (c300 h u25 · u24)
    have u27 := (c299 h u25 u14 u24 ·)
    have u28 := (c68 h u25 ·)
    have u29 := yes (c418 h u25 · u21)
    have u30 := yes (c596 h u25 · u22)
    have u31 := yes (c608 h u25 · u23)
    have u32 := yes (c427 h u29 u11 ·)
    have u33 := yes (c374 h u32 u9 ·)
    have u34 := yes (c611 h u32 · u31)
    have u35 := (c599 h u32 u12 u30 ·)
    have u36 := (c305 h u32 u8 u26 ·)
    have u37 := yes (c373 h u25 u33 u20 ·)
    have u38 := (c612 h · u34)
    have u39 := (c613 h · u34)
    have u40 := yes (c615 h u34 ·)
    have u41 := (c372 h · u37)
    have u42 := (c134 h · u40)
    have u43 := (c135 h · u40)
    have u44 := yes (c297 h u27 · u41)
    have u45 := yes (c194 h · u42 u43 u38 u39 u5 u6)
    have u46 := (c174 h u44 ·)
    have u47 := (c175 h u44 ·)
    have u48 := yes (c295 h u44 ·)
    have u49 := yes (c588 h u44 ·)
    have u50 := (c182 h u25 · u19 u46)
    have u51 := yes (c303 h u48 u36 ·)
    have u52 := (c592 h · u35 u49)
    have u53 := (c595 h · u35 u49)
    have u54 := yes (c190 h u32 u45 u50 ·)
    have u55 := (c69 h · u51)
    have u56 := (c70 h · u51)
    exact c185 h u47 u54 u55 u56 u52 u53 u4 u28

theorem c838 : W m 452 3 4 → False :=
  by
    intro a0
    have u0 := (c837 h ·)
    exact c477 h a0 u0

theorem c839 : ¬ W m 432 3 5 → False :=
  by
    intro a0
    have u0 := (c837 h ·)
    exact c679 h a0 u0

theorem c840 : W m 452 2 3 → False :=
  by
    intro a0
    have u0 := (c838 h ·)
    have u1 := yes (c801 h ·)
    exact c470 h u1 u0 a0

theorem c841 : W m 452 2 4 → False :=
  by
    intro a0
    have u0 := (c838 h ·)
    have u1 := yes (c801 h ·)
    exact c471 h u1 u0 a0

theorem c842 : E m 3 3 8 → ¬ E m 3 2 3 → ¬ W m 455 3 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c116 h · a0)
    have u1 := (c118 h · a0)
    exact c385 h a2 u0 u1 a1

theorem c843 : E m 0 5 6 → E m 0 2 4 → False :=
  by
    intro a0 a1
    have u0 := (c841 h ·)
    have u1 := (c816 h ·)
    have u2 := (c807 h ·)
    have u3 := (c804 h ·)
    have u4 := (c806 h ·)
    have u5 := (c805 h ·)
    have u6 := (c825 h ·)
    have u7 := yes (c801 h ·)
    have u8 := yes (c458 h a1 ·)
    have u9 := (c464 h · u0 u8)
    have u10 := (c269 h a1 ·)
    have u11 := yes (c468 h u8 u0 ·)
    have u12 := (c790 h u11 · u10 u9 u1)
    have u13 := (c274 h u7 · u12)
    have u14 := (c276 h · u13)
    have u15 := yes (c618 h a1 ·)
    have u16 := yes (c617 h a1 ·)
    have u17 := yes (c140 h a1 ·)
    have u18 := (c19 h a1 ·)
    have u19 := (c3 h a1 ·)
    have u20 := (c27 h · a0)
    have u21 := (c28 h · a0)
    have u22 := (c29 h · a0)
    have u23 := yes (c143 h a0 ·)
    have u24 := (c317 h a0 ·)
    have u25 := (c502 h a0 ·)
    have u26 := yes (c620 h a0 ·)
    have u27 := (c378 h · u20 u21 u19 u22 u18)
    have u28 := yes (c149 h u11 · u17 u23)
    have u29 := (c321 h u11 · u24)
    have u30 := (c503 h u11 · u25)
    have u31 := yes (c623 h u11 · u15 u26)
    have u32 := (c381 h u11 · u27)
    have u33 := yes (c153 h u28 · u3 u5 u4 u2)
    have u34 := (c504 h u7 · u30)
    have u35 := (c382 h u7 · u32)
    have u36 := (c155 h · u33)
    have u37 := (c505 h · u34)
    have u38 := (c506 h · u34)
    have u39 := yes (c326 h · u36 u14)
    have u40 := yes (c324 h u7 u39 · u29)
    have u41 := yes (c323 h u6 u40 ·)
    have u42 := yes (c621 h u41 · u16)
    have u43 := yes (c624 h u7 · u42 u31)
    have u44 := (c626 h · u43)
    have u45 := (c842 h · u44 u35)
    have u46 := yes (c627 h u43 u14 u37 u38 · u45)
    have u47 := (c115 h · u46)
    have u48 := (c117 h · u46)
    exact c385 h u35 u47 u48 u44

theorem c844 : E m 0 2 4 → False :=
  by
    intro a0
    have u0 := (c841 h ·)
    have u1 := (c836 h ·)
    have u2 := (c804 h ·)
    have u3 := (c805 h ·)
    have u4 := yes (c839 h ·)
    have u5 := (c837 h ·)
    have u6 := (c20 h a0 ·)
    have u7 := yes (c407 h a0 ·)
    have u8 := yes (c458 h a0 ·)
    have u9 := yes (c564 h a0 ·)
    have u10 := yes (c468 h u8 u0 ·)
    have u11 := (c68 h u10 ·)
    have u12 := yes (c418 h u10 · u7)
    have u13 := (c843 h · a0)
    have u14 := yes (c567 h · u13)
    have u15 := (c661 h · u6 u13)
    have u16 := yes (c572 h u10 · u9 u14)
    have u17 := (c668 h u15 · u1 u11)
    have u18 := yes (c579 h u16 · u2 u3)
    have u19 := (c669 h · u4 u17)
    have u20 := yes (c583 h u18 u5 ·)
    have u21 := yes (c427 h u12 · u19)
    have u22 := (c136 h u20 ·)
    exact c431 h u21 u22

theorem c845 : ¬ W m 484 1 2 → False :=
  by
    intro a0
    have u0 := (c844 h ·)
    have u1 := (c824 h ·)
    exact c684 h a0 u1 u0

theorem c846 : ¬ E m 1 2 3 → False :=
  by
    intro a0
    have u0 := yes (c845 h ·)
    exact c832 h a0 u0

theorem c847 : W m 452 1 2 → False :=
  by
    intro a0
    have u0 := yes (c846 h ·)
    have u1 := (c840 h ·)
    exact c461 h u0 u1 a0

theorem c848 : ¬ E m 0 2 5 → False :=
  by
    intro a0
    have u0 := (c847 h ·)
    have u1 := (c824 h ·)
    have u2 := (c844 h ·)
    exact c460 h u0 u1 u2 a0

theorem c849 : ¬ W m 388 1 5 → False :=
  by
    intro a0
    have u0 := yes (c848 h ·)
    exact c408 h u0 a0

theorem c850 : ¬ W m 420 1 2 → False :=
  by
    intro a0
    have u0 := yes (c848 h ·)
    exact c565 h u0 a0

theorem c851 : ¬ W m 420 1 5 → False :=
  by
    intro a0
    have u0 := yes (c848 h ·)
    exact c566 h u0 a0

theorem c852 : ¬ W m 420 2 3 → False :=
  by
    intro a0
    have u0 := yes (c850 h ·)
    have u1 := yes (c846 h ·)
    exact c568 h u1 a0 u0

theorem c853 : ¬ W m 420 3 4 → False :=
  by
    intro a0
    have u0 := yes (c852 h ·)
    have u1 := yes (c801 h ·)
    exact c575 h u1 a0 u0

theorem c854 : ¬ E m 3 4 6 → False :=
  by
    intro a0
    have u0 := yes (c853 h ·)
    have u1 := (c837 h ·)
    exact c583 h u0 u1 a0

theorem c855 : E m 3 5 6 → False :=
  by
    intro a0
    have u0 := yes (c854 h ·)
    exact c136 h u0 a0

theorem c856 : W m 420 3 6 → False :=
  by
    intro a0
    have u0 := yes (c854 h ·)
    have u1 := yes (c853 h ·)
    exact c582 h u0 u1 a0

theorem c857 : W m 388 3 5 → False :=
  by
    intro a0
    have u0 := (c855 h ·)
    exact c431 h a0 u0

theorem c858 : W m 420 2 6 → False :=
  by
    intro a0
    have u0 := (c856 h ·)
    exact c580 h a0 u0

theorem c859 : E m 1 5 6 → False :=
  by
    intro a0
    have u0 := (c858 h ·)
    have u1 := yes (c851 h ·)
    exact c573 h a0 u0 u1

theorem c860 : ¬ W m 388 2 5 → False :=
  by
    intro a0
    have u0 := (c859 h ·)
    have u1 := yes (c849 h ·)
    exact c421 h u1 a0 u0

theorem c861 : ¬ W m 420 2 5 → False :=
  by
    intro a0
    have u0 := (c859 h ·)
    have u1 := yes (c851 h ·)
    exact c574 h u1 a0 u0

theorem c862 : ¬ E m 2 5 6 → False :=
  by
    intro a0
    have u0 := yes (c860 h ·)
    have u1 := (c857 h ·)
    exact c427 h u0 u1 a0

theorem c863 : False :=
  by
    have u0 := yes (c862 h ·)
    have u1 := yes (c861 h ·)
    have u2 := (c856 h ·)
    exact c578 h u0 u2 u1

end DepthNineCase03

theorem Bounds.d9_prefix_03 : Bounds.d9_prefix_03.Statement := fun _ => DepthNineCase03.c863
