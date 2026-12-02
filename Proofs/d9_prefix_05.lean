import Bounds.DepthNineStatements
open NinePrefix
namespace DepthNineCase05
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

private theorem finalYes {m : Layers} (h : (CompletesAt 5) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 5 x = r) (hi : i < 9) (one : outputOne x i) : W m r 4 i := by
  subst r
  exact (h x hx i hi).mpr one

private theorem finalNo {m : Layers} (h : (CompletesAt 5) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 5 x = r) (hi : i < 9) (zero : ¬ outputOne x i) : ¬ W m r 4 i := by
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
private theorem f0 (h : (CompletesAt 5) m) : ¬ W m 321 4 5 :=
  finalNo h (x := 261) (by decide) (by decide) (by decide) (by decide)

private theorem f1 (h : (CompletesAt 5) m) : W m 453 4 4 :=
  finalYes h (x := 327) (by decide) (by decide) (by decide) (by decide)

private theorem f2 (h : (CompletesAt 5) m) : W m 485 4 3 :=
  finalYes h (x := 335) (by decide) (by decide) (by decide) (by decide)

private theorem f3 (h : (CompletesAt 5) m) : ¬ W m 436 4 3 :=
  finalNo h (x := 155) (by decide) (by decide) (by decide) (by decide)

private theorem f4 (h : (CompletesAt 5) m) : W m 436 4 4 :=
  finalYes h (x := 155) (by decide) (by decide) (by decide) (by decide)

private theorem f5 (h : (CompletesAt 5) m) : ¬ W m 224 4 5 :=
  finalNo h (x := 14) (by decide) (by decide) (by decide) (by decide)

private theorem f6 (h : (CompletesAt 5) m) : W m 469 4 3 :=
  finalYes h (x := 343) (by decide) (by decide) (by decide) (by decide)

private theorem f7 (h : (CompletesAt 5) m) : W m 455 4 3 :=
  finalYes h (x := 455) (by decide) (by decide) (by decide) (by decide)

private theorem f8 (h : (CompletesAt 5) m) : ¬ W m 341 4 3 :=
  finalNo h (x := 341) (by decide) (by decide) (by decide) (by decide)

private theorem f9 (h : (CompletesAt 5) m) : W m 341 4 4 :=
  finalYes h (x := 341) (by decide) (by decide) (by decide) (by decide)

private theorem f10 (h : (CompletesAt 5) m) : ¬ W m 232 4 4 :=
  finalNo h (x := 46) (by decide) (by decide) (by decide) (by decide)

private theorem f11 (h : (CompletesAt 5) m) : ¬ W m 464 4 4 :=
  finalNo h (x := 23) (by decide) (by decide) (by decide) (by decide)

private theorem f12 (h : (CompletesAt 5) m) : W m 461 4 3 :=
  finalYes h (x := 365) (by decide) (by decide) (by decide) (by decide)

private theorem f13 (h : (CompletesAt 5) m) : W m 457 4 4 :=
  finalYes h (x := 301) (by decide) (by decide) (by decide) (by decide)

private theorem f14 (h : (CompletesAt 5) m) : ¬ W m 68 4 5 :=
  finalNo h (x := 68) (by decide) (by decide) (by decide) (by decide)

private theorem f15 (h : (CompletesAt 5) m) : ¬ W m 68 4 6 :=
  finalNo h (x := 68) (by decide) (by decide) (by decide) (by decide)

private theorem f16 (h : (CompletesAt 5) m) : ¬ W m 200 4 5 :=
  finalNo h (x := 44) (by decide) (by decide) (by decide) (by decide)

private theorem f17 (h : (CompletesAt 5) m) : W m 198 4 5 :=
  finalYes h (x := 198) (by decide) (by decide) (by decide) (by decide)

private theorem f18 (h : (CompletesAt 5) m) : W m 477 4 2 :=
  finalYes h (x := 381) (by decide) (by decide) (by decide) (by decide)

private theorem f19 (h : (CompletesAt 5) m) : W m 476 4 3 :=
  finalYes h (x := 125) (by decide) (by decide) (by decide) (by decide)

private theorem f20 (h : (CompletesAt 5) m) : W m 493 4 2 :=
  finalYes h (x := 367) (by decide) (by decide) (by decide) (by decide)

private theorem f21 (h : (CompletesAt 5) m) : ¬ W m 468 4 3 :=
  finalNo h (x := 87) (by decide) (by decide) (by decide) (by decide)

private theorem f22 (h : (CompletesAt 5) m) : W m 468 4 4 :=
  finalYes h (x := 87) (by decide) (by decide) (by decide) (by decide)

private theorem f23 (h : (CompletesAt 5) m) : ¬ W m 196 4 5 :=
  finalNo h (x := 70) (by decide) (by decide) (by decide) (by decide)

private theorem f24 (h : (CompletesAt 5) m) : ¬ W m 337 4 4 :=
  finalNo h (x := 277) (by decide) (by decide) (by decide) (by decide)

private theorem f25 (h : (CompletesAt 5) m) : ¬ W m 484 4 3 :=
  finalNo h (x := 79) (by decide) (by decide) (by decide) (by decide)

private theorem f26 (h : (CompletesAt 5) m) : W m 484 4 4 :=
  finalYes h (x := 79) (by decide) (by decide) (by decide) (by decide)

private theorem f27 (h : (CompletesAt 5) m) : ¬ W m 433 4 3 :=
  finalNo h (x := 283) (by decide) (by decide) (by decide) (by decide)

private theorem f28 (h : (CompletesAt 5) m) : ¬ W m 228 4 4 :=
  finalNo h (x := 78) (by decide) (by decide) (by decide) (by decide)

private theorem f29 (h : (CompletesAt 5) m) : W m 495 4 1 :=
  finalYes h (x := 495) (by decide) (by decide) (by decide) (by decide)

private theorem f30 (h : (CompletesAt 5) m) : W m 204 4 5 :=
  finalYes h (x := 108) (by decide) (by decide) (by decide) (by decide)

private theorem f31 (h : (CompletesAt 5) m) : ¬ W m 416 4 5 :=
  finalNo h (x := 11) (by decide) (by decide) (by decide) (by decide)

private theorem f32 (h : (CompletesAt 5) m) : W m 416 4 6 :=
  finalYes h (x := 11) (by decide) (by decide) (by decide) (by decide)

private theorem f33 (h : (CompletesAt 5) m) : ¬ W m 449 4 4 :=
  finalNo h (x := 263) (by decide) (by decide) (by decide) (by decide)

private theorem f34 (h : (CompletesAt 5) m) : W m 486 4 3 :=
  finalYes h (x := 207) (by decide) (by decide) (by decide) (by decide)

private theorem f35 (h : (CompletesAt 5) m) : W m 473 4 3 :=
  finalYes h (x := 317) (by decide) (by decide) (by decide) (by decide)

private theorem f36 (h : (CompletesAt 5) m) : ¬ W m 400 4 5 :=
  finalNo h (x := 19) (by decide) (by decide) (by decide) (by decide)

private theorem f37 (h : (CompletesAt 5) m) : W m 481 4 4 :=
  finalYes h (x := 271) (by decide) (by decide) (by decide) (by decide)

private theorem f38 (h : (CompletesAt 5) m) : ¬ W m 460 4 3 :=
  finalNo h (x := 109) (by decide) (by decide) (by decide) (by decide)

private theorem f39 (h : (CompletesAt 5) m) : W m 460 4 4 :=
  finalYes h (x := 109) (by decide) (by decide) (by decide) (by decide)

private theorem f40 (h : (CompletesAt 5) m) : ¬ W m 452 4 4 :=
  finalNo h (x := 71) (by decide) (by decide) (by decide) (by decide)

private theorem f41 (h : (CompletesAt 5) m) : W m 487 4 2 :=
  finalYes h (x := 463) (by decide) (by decide) (by decide) (by decide)

private theorem f42 (h : (CompletesAt 5) m) : W m 489 4 3 :=
  finalYes h (x := 303) (by decide) (by decide) (by decide) (by decide)

private theorem f43 (h : (CompletesAt 5) m) : ¬ W m 388 4 5 :=
  finalNo h (x := 131) (by decide) (by decide) (by decide) (by decide)

private theorem f44 (h : (CompletesAt 5) m) : W m 230 4 4 :=
  finalYes h (x := 206) (by decide) (by decide) (by decide) (by decide)

private theorem f45 (h : (CompletesAt 5) m) : ¬ W m 272 4 5 :=
  finalNo h (x := 17) (by decide) (by decide) (by decide) (by decide)

private theorem f46 (h : (CompletesAt 5) m) : ¬ W m 272 4 6 :=
  finalNo h (x := 17) (by decide) (by decide) (by decide) (by decide)

private theorem f47 (h : (CompletesAt 5) m) : ¬ W m 324 4 5 :=
  finalNo h (x := 69) (by decide) (by decide) (by decide) (by decide)

private theorem f48 (h : (CompletesAt 5) m) : W m 238 4 3 :=
  finalYes h (x := 238) (by decide) (by decide) (by decide) (by decide)

private theorem f49 (h : (CompletesAt 5) m) : ¬ W m 164 4 5 :=
  finalNo h (x := 138) (by decide) (by decide) (by decide) (by decide)

private theorem f50 (h : (CompletesAt 5) m) : W m 492 4 3 :=
  finalYes h (x := 111) (by decide) (by decide) (by decide) (by decide)

private theorem f51 (h : (CompletesAt 5) m) : ¬ W m 492 4 2 :=
  finalNo h (x := 111) (by decide) (by decide) (by decide) (by decide)

private theorem f52 (h : (CompletesAt 5) m) : W m 421 4 4 :=
  finalYes h (x := 395) (by decide) (by decide) (by decide) (by decide)

private theorem f53 (h : (CompletesAt 5) m) : ¬ W m 273 4 5 :=
  finalNo h (x := 273) (by decide) (by decide) (by decide) (by decide)

private theorem f54 (h : (CompletesAt 5) m) : ¬ W m 456 4 4 :=
  finalNo h (x := 45) (by decide) (by decide) (by decide) (by decide)

private theorem f55 (h : (CompletesAt 5) m) : W m 456 4 5 :=
  finalYes h (x := 45) (by decide) (by decide) (by decide) (by decide)

private theorem f56 (h : (CompletesAt 5) m) : W m 454 4 4 :=
  finalYes h (x := 199) (by decide) (by decide) (by decide) (by decide)

private theorem f57 (h : (CompletesAt 5) m) : W m 420 4 5 :=
  finalYes h (x := 139) (by decide) (by decide) (by decide) (by decide)

private theorem f58 (h : (CompletesAt 5) m) : ¬ W m 401 4 4 :=
  finalNo h (x := 275) (by decide) (by decide) (by decide) (by decide)

private theorem f59 (h : (CompletesAt 5) m) : ¬ W m 257 4 5 :=
  finalNo h (x := 257) (by decide) (by decide) (by decide) (by decide)

private theorem f60 (h : (CompletesAt 5) m) : ¬ W m 257 4 6 :=
  finalNo h (x := 257) (by decide) (by decide) (by decide) (by decide)

private theorem f61 (h : (CompletesAt 5) m) : ¬ W m 500 4 2 :=
  finalNo h (x := 95) (by decide) (by decide) (by decide) (by decide)

private theorem f62 (h : (CompletesAt 5) m) : ¬ W m 336 4 5 :=
  finalNo h (x := 21) (by decide) (by decide) (by decide) (by decide)

private theorem f63 (h : (CompletesAt 5) m) : W m 494 4 2 :=
  finalYes h (x := 239) (by decide) (by decide) (by decide) (by decide)

private theorem f64 (h : (CompletesAt 5) m) : ¬ W m 404 4 4 :=
  finalNo h (x := 147) (by decide) (by decide) (by decide) (by decide)

private theorem f65 (h : (CompletesAt 5) m) : W m 471 4 2 :=
  finalYes h (x := 471) (by decide) (by decide) (by decide) (by decide)

private theorem f66 (h : (CompletesAt 5) m) : ¬ W m 488 4 3 :=
  finalNo h (x := 47) (by decide) (by decide) (by decide) (by decide)

private theorem f67 (h : (CompletesAt 5) m) : W m 472 4 4 :=
  finalYes h (x := 61) (by decide) (by decide) (by decide) (by decide)

private theorem f68 (h : (CompletesAt 5) m) : ¬ W m 472 4 3 :=
  finalNo h (x := 61) (by decide) (by decide) (by decide) (by decide)

private theorem f69 (h : (CompletesAt 5) m) : ¬ W m 432 4 4 :=
  finalNo h (x := 27) (by decide) (by decide) (by decide) (by decide)

private theorem f70 (h : (CompletesAt 5) m) : W m 432 4 5 :=
  finalYes h (x := 27) (by decide) (by decide) (by decide) (by decide)

private theorem b0 {t : Nat} (lim : 0 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a0 : ¬ E m t 0 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h0 : m.partner t 4 ≠ 0 := fun v => a0 ((show E m t 4 0 from (edge m (by decide : 4 < 9)).mpr v))
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b1 {t : Nat} (lim : 0 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a0 : ¬ E m t 0 5) (a1 : ¬ E m t 1 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h0 : m.partner t 5 ≠ 0 := fun v => a0 ((show E m t 5 0 from (edge m (by decide : 5 < 9)).mpr v))
  have h1 : m.partner t 5 ≠ 1 := fun v => a1 ((show E m t 5 1 from (edge m (by decide : 5 < 9)).mpr v))
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b2 {t : Nat} (lim : 2 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a2 : ¬ E m t 2 3) : False := by
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b3 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 6) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b4 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 8) (a6 : ¬ E m t 5 6) (a7 : ¬ E m t 5 7) (a8 : ¬ E m t 5 8) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  have h7 : m.partner t 5 ≠ 7 := fun v => a7 ((edge m (by decide : 5 < 9)).mpr v)
  have h8 : m.partner t 5 ≠ 8 := fun v => a8 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b5 {t : Nat} (lim : 0 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a0 : ¬ E m t 0 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h0 : m.partner t 3 ≠ 0 := fun v => a0 ((show E m t 3 0 from (edge m (by decide : 3 < 9)).mpr v))
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b6 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 8) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) (a8 : ¬ E m t 4 8) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  have h8 : m.partner t 4 ≠ 8 := fun v => a8 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b7 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 5) (a5 : ¬ E m t 4 5) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b8 {t : Nat} (lim : 4 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a4 : ¬ E m t 4 5) : False := by
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b9 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 8) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) (a7 : ¬ E m t 3 7) (a8 : ¬ E m t 3 8) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  have h7 : m.partner t 3 ≠ 7 := fun v => a7 ((edge m (by decide : 3 < 9)).mpr v)
  have h8 : m.partner t 3 ≠ 8 := fun v => a8 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b10 {t : Nat} (lim : 2 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b11 {t : Nat} (lim : 2 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b12 {t : Nat} (lim : 0 ≤ m.partner t 1 ∧ m.partner t 1 < 1) (a0 : ¬ E m t 0 1) : False := by
  have h0 : m.partner t 1 ≠ 0 := fun v => a0 ((show E m t 1 0 from (edge m (by decide : 1 < 9)).mpr v))
  omega

private theorem b13 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 5) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b14 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 4) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b15 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 4) (a4 : ¬ E m t 3 4) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b16 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 6) (a6 : ¬ E m t 5 6) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b17 {t : Nat} (lim : 5 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a5 : ¬ E m t 5 6) : False := by
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b18 {t : Nat} (lim : 1 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b19 {t : Nat} (lim : 1 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b20 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 6) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b21 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 5) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b22 {t : Nat} (lim : 0 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a0 : ¬ E m t 0 2) (a1 : ¬ E m t 1 2) : False := by
  have h0 : m.partner t 2 ≠ 0 := fun v => a0 ((show E m t 2 0 from (edge m (by decide : 2 < 9)).mpr v))
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b23 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 6) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) (a6 : ¬ E m t 2 6) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  have h6 : m.partner t 2 ≠ 6 := fun v => a6 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b24 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 7) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b25 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 7) (a7 : ¬ E m t 6 7) : False := by
  have h7 : m.partner t 6 ≠ 7 := fun v => a7 ((edge m (by decide : 6 < 9)).mpr v)
  omega

private theorem b26 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 4) : False := by
  omega

private theorem b27 {t : Nat} (lim : 3 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a3 : ¬ E m t 3 4) : False := by
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b28 {t : Nat} (lim : 3 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b29 {t : Nat} (lim : 1 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a1 : ¬ E m t 1 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h1 : m.partner t 5 ≠ 1 := fun v => a1 ((show E m t 5 1 from (edge m (by decide : 5 < 9)).mpr v))
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b30 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 3) (a3 : ¬ E m t 2 3) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b31 {t : Nat} (lim : 1 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a1 : ¬ E m t 1 2) : False := by
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b32 {t : Nat} (lim : 4 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b33 {t : Nat} (lim : 4 ≤ m.partner t 4 ∧ m.partner t 4 < 4) : False := by
  omega

private theorem b34 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 6) : False := by
  omega

variable (h : (CompletesAt 5) m)
include h

theorem c0 : E m 0 2 3 → E m 0 2 4 → False :=
  fun a0 a1 => X 2 3 4 0 lt29 (by decide) a0 a1

theorem c1 : E m 0 2 4 → E m 0 2 5 → False :=
  fun a0 a1 => X 2 4 5 0 lt29 (by decide) a0 a1

theorem c2 : E m 0 1 3 → E m 0 3 8 → False :=
  fun a0 a1 => X 3 1 8 0 lt39 (by decide) a0 a1

theorem c3 : E m 0 2 3 → E m 0 3 4 → False :=
  fun a0 a1 => X 3 2 4 0 lt39 (by decide) a0 a1

theorem c4 : E m 0 3 4 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 4 5 0 lt39 (by decide) a0 a1

theorem c5 : E m 0 0 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 0 5 0 lt49 (by decide) a0 a1

theorem c6 : E m 0 0 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 0 6 0 lt49 (by decide) a0 a1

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

theorem c13 : E m 0 3 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 3 5 0 lt49 (by decide) a0 a1

theorem c14 : E m 0 3 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 3 6 0 lt49 (by decide) a0 a1

theorem c15 : E m 0 3 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 3 7 0 lt49 (by decide) a0 a1

theorem c16 : E m 0 4 5 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 5 6 0 lt49 (by decide) a0 a1

theorem c17 : E m 0 0 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 0 6 0 lt59 (by decide) a0 a1

theorem c18 : E m 0 1 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 1 6 0 lt59 (by decide) a0 a1

theorem c19 : E m 0 2 5 → E m 0 4 5 → False :=
  fun a0 a1 => X 5 2 4 0 lt59 (by decide) a0 a1

theorem c20 : E m 0 2 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 2 6 0 lt59 (by decide) a0 a1

theorem c21 : E m 0 3 5 → E m 0 4 5 → False :=
  fun a0 a1 => X 5 3 4 0 lt59 (by decide) a0 a1

theorem c22 : E m 0 3 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 3 6 0 lt59 (by decide) a0 a1

theorem c23 : E m 0 4 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 4 6 0 lt59 (by decide) a0 a1

theorem c24 : E m 0 2 6 → E m 0 5 6 → False :=
  fun a0 a1 => X 6 2 5 0 lt69 (by decide) a0 a1

theorem c25 : E m 1 2 3 → E m 1 2 4 → False :=
  fun a0 a1 => X 2 3 4 1 lt29 (by decide) a0 a1

theorem c26 : E m 1 2 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 2 4 1 lt39 (by decide) a0 a1

theorem c27 : E m 1 3 4 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 4 5 1 lt39 (by decide) a0 a1

theorem c28 : E m 1 0 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 0 5 1 lt49 (by decide) a0 a1

theorem c29 : E m 1 0 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 0 6 1 lt49 (by decide) a0 a1

theorem c30 : E m 1 0 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 0 7 1 lt49 (by decide) a0 a1

theorem c31 : E m 1 1 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 1 5 1 lt49 (by decide) a0 a1

theorem c32 : E m 1 1 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 1 6 1 lt49 (by decide) a0 a1

theorem c33 : E m 1 1 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 1 7 1 lt49 (by decide) a0 a1

theorem c34 : E m 1 2 4 → E m 1 3 4 → False :=
  fun a0 a1 => X 4 2 3 1 lt49 (by decide) a0 a1

theorem c35 : E m 1 2 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 2 5 1 lt49 (by decide) a0 a1

theorem c36 : E m 1 2 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 2 6 1 lt49 (by decide) a0 a1

theorem c37 : E m 1 2 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 2 7 1 lt49 (by decide) a0 a1

theorem c38 : E m 1 3 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 3 5 1 lt49 (by decide) a0 a1

theorem c39 : E m 1 3 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 3 6 1 lt49 (by decide) a0 a1

theorem c40 : E m 1 3 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 3 7 1 lt49 (by decide) a0 a1

theorem c41 : E m 1 4 5 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 5 6 1 lt49 (by decide) a0 a1

theorem c42 : E m 1 0 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 0 6 1 lt59 (by decide) a0 a1

theorem c43 : E m 1 1 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 1 6 1 lt59 (by decide) a0 a1

theorem c44 : E m 1 2 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 2 6 1 lt59 (by decide) a0 a1

theorem c45 : E m 1 3 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 3 6 1 lt59 (by decide) a0 a1

theorem c46 : E m 1 3 5 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 3 7 1 lt59 (by decide) a0 a1

theorem c47 : E m 1 3 5 → E m 1 5 8 → False :=
  fun a0 a1 => X 5 3 8 1 lt59 (by decide) a0 a1

theorem c48 : E m 1 4 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 4 6 1 lt59 (by decide) a0 a1

theorem c49 : E m 2 2 4 → E m 2 2 5 → False :=
  fun a0 a1 => X 2 4 5 2 lt29 (by decide) a0 a1

theorem c50 : E m 2 1 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 1 4 2 lt39 (by decide) a0 a1

theorem c51 : E m 2 1 3 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 1 5 2 lt39 (by decide) a0 a1

theorem c52 : E m 2 1 3 → E m 2 3 6 → False :=
  fun a0 a1 => X 3 1 6 2 lt39 (by decide) a0 a1

theorem c53 : E m 2 2 3 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 2 5 2 lt39 (by decide) a0 a1

theorem c54 : E m 2 3 4 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 4 5 2 lt39 (by decide) a0 a1

theorem c55 : E m 2 0 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 0 5 2 lt49 (by decide) a0 a1

theorem c56 : E m 2 0 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 0 6 2 lt49 (by decide) a0 a1

theorem c57 : E m 2 1 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 1 5 2 lt49 (by decide) a0 a1

theorem c58 : E m 2 1 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 1 6 2 lt49 (by decide) a0 a1

theorem c59 : E m 2 2 4 → E m 2 3 4 → False :=
  fun a0 a1 => X 4 2 3 2 lt49 (by decide) a0 a1

theorem c60 : E m 2 2 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 2 5 2 lt49 (by decide) a0 a1

theorem c61 : E m 2 2 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 2 6 2 lt49 (by decide) a0 a1

theorem c62 : E m 2 2 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 2 7 2 lt49 (by decide) a0 a1

theorem c63 : E m 2 2 4 → E m 2 4 8 → False :=
  fun a0 a1 => X 4 2 8 2 lt49 (by decide) a0 a1

theorem c64 : E m 2 3 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 3 5 2 lt49 (by decide) a0 a1

theorem c65 : E m 2 3 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 3 6 2 lt49 (by decide) a0 a1

theorem c66 : E m 2 3 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 3 7 2 lt49 (by decide) a0 a1

theorem c67 : E m 2 4 5 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 5 6 2 lt49 (by decide) a0 a1

theorem c68 : E m 2 0 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 0 6 2 lt59 (by decide) a0 a1

theorem c69 : E m 2 0 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 0 7 2 lt59 (by decide) a0 a1

theorem c70 : E m 2 0 5 → E m 2 5 8 → False :=
  fun a0 a1 => X 5 0 8 2 lt59 (by decide) a0 a1

theorem c71 : E m 2 1 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 1 6 2 lt59 (by decide) a0 a1

theorem c72 : E m 2 1 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 1 7 2 lt59 (by decide) a0 a1

theorem c73 : E m 2 1 5 → E m 2 5 8 → False :=
  fun a0 a1 => X 5 1 8 2 lt59 (by decide) a0 a1

theorem c74 : E m 2 2 5 → E m 2 3 5 → False :=
  fun a0 a1 => X 5 2 3 2 lt59 (by decide) a0 a1

theorem c75 : E m 2 2 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 2 6 2 lt59 (by decide) a0 a1

theorem c76 : E m 2 2 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 2 7 2 lt59 (by decide) a0 a1

theorem c77 : E m 2 2 5 → E m 2 5 8 → False :=
  fun a0 a1 => X 5 2 8 2 lt59 (by decide) a0 a1

theorem c78 : E m 2 3 5 → E m 2 4 5 → False :=
  fun a0 a1 => X 5 3 4 2 lt59 (by decide) a0 a1

theorem c79 : E m 2 3 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 3 6 2 lt59 (by decide) a0 a1

theorem c80 : E m 2 4 6 → E m 2 5 6 → False :=
  fun a0 a1 => X 6 4 5 2 lt69 (by decide) a0 a1

theorem c81 : E m 3 2 3 → E m 3 2 4 → False :=
  fun a0 a1 => X 2 3 4 3 lt29 (by decide) a0 a1

theorem c82 : E m 3 2 3 → E m 3 3 4 → False :=
  fun a0 a1 => X 3 2 4 3 lt39 (by decide) a0 a1

theorem c83 : E m 3 3 4 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 4 5 3 lt39 (by decide) a0 a1

theorem c84 : E m 3 0 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 0 5 3 lt49 (by decide) a0 a1

theorem c85 : E m 3 1 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 1 5 3 lt49 (by decide) a0 a1

theorem c86 : E m 3 2 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 2 5 3 lt49 (by decide) a0 a1

theorem c87 : E m 3 3 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 3 5 3 lt49 (by decide) a0 a1

theorem c88 : E m 3 3 4 → E m 3 4 6 → False :=
  fun a0 a1 => X 4 3 6 3 lt49 (by decide) a0 a1

theorem c89 : E m 3 3 5 → E m 3 4 5 → False :=
  fun a0 a1 => X 5 3 4 3 lt59 (by decide) a0 a1

theorem c90 : E m 3 3 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 3 6 3 lt59 (by decide) a0 a1

theorem c91 : E m 3 4 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 4 6 3 lt59 (by decide) a0 a1

theorem c92 : E m 3 4 5 → E m 3 5 7 → False :=
  fun a0 a1 => X 5 4 7 3 lt59 (by decide) a0 a1

theorem c93 : E m 3 4 5 → E m 3 5 8 → False :=
  fun a0 a1 => X 5 4 8 3 lt59 (by decide) a0 a1

theorem c94 : E m 3 4 6 → E m 3 5 6 → False :=
  fun a0 a1 => X 6 4 5 3 lt69 (by decide) a0 a1

theorem c95 : E m 0 0 1 → ¬ W m 321 1 1 → False :=
  fun a0 a1 => G3 321 0 0 1 lt01 lt19 a0 a1 rfl

theorem c96 : E m 1 1 4 → ¬ W m 321 2 4 → W m 321 1 1 → False :=
  fun a0 a1 a2 => G3 321 1 1 4 lt14 lt49 a0 a1 a2

theorem c97 : E m 2 3 4 → ¬ W m 321 3 4 → W m 321 2 4 → False :=
  fun a0 a1 a2 => G4 321 2 3 4 lt34 lt49 a0 a1 a2

theorem c98 : E m 3 4 5 → W m 321 3 4 → False :=
  fun a0 a1 => G3 321 3 4 5 lt45 lt59 a0 (f0 h) a1

theorem c99 : E m 0 0 4 → ¬ W m 453 1 4 → False :=
  fun a0 a1 => G3 453 0 0 4 lt04 lt49 a0 a1 rfl

theorem c100 : E m 0 1 4 → W m 453 1 4 → False :=
  fun a0 a1 => G5 453 0 1 4 lt14 lt49 a0 a1 bitZero bitZero

theorem c101 : E m 0 1 5 → W m 453 1 5 → False :=
  fun a0 a1 => G5 453 0 1 5 lt15 lt59 a0 a1 bitZero bitZero

theorem c102 : E m 0 2 4 → ¬ W m 453 1 4 → False :=
  fun a0 a1 => G3 453 0 2 4 lt24 lt49 a0 a1 rfl

theorem c103 : E m 0 2 5 → W m 453 1 2 → False :=
  fun a0 a1 => G1 453 0 2 5 lt25 lt59 a0 a1 bitZero

theorem c104 : E m 0 3 4 → W m 453 1 3 → False :=
  fun a0 a1 => G0 453 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c105 : E m 0 3 4 → W m 453 1 4 → False :=
  fun a0 a1 => G5 453 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c106 : E m 0 3 5 → W m 453 1 5 → False :=
  fun a0 a1 => G5 453 0 3 5 lt35 lt59 a0 a1 bitZero bitZero

theorem c107 : E m 0 4 5 → W m 453 1 4 → False :=
  fun a0 a1 => G0 453 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c108 : E m 0 4 5 → W m 453 1 5 → False :=
  fun a0 a1 => G5 453 0 4 5 lt45 lt59 a0 a1 bitZero bitZero

theorem c109 : E m 1 2 3 → W m 453 2 3 → ¬ W m 453 1 2 → ¬ W m 453 1 3 → False :=
  fun a0 a1 a2 a3 => G5 453 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c110 : E m 1 2 4 → W m 453 2 4 → ¬ W m 453 1 2 → ¬ W m 453 1 4 → False :=
  fun a0 a1 a2 a3 => G5 453 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c111 : E m 1 3 4 → W m 453 2 3 → ¬ W m 453 1 4 → False :=
  fun a0 a1 a2 => G1 453 1 3 4 lt34 lt49 a0 a1 a2

theorem c112 : E m 1 3 4 → W m 453 2 4 → ¬ W m 453 1 3 → ¬ W m 453 1 4 → False :=
  fun a0 a1 a2 a3 => G5 453 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c113 : E m 1 3 5 → W m 453 2 3 → ¬ W m 453 1 3 → False :=
  fun a0 a1 a2 => G0 453 1 3 5 lt35 lt59 a0 a1 a2

theorem c114 : E m 1 4 5 → W m 453 2 5 → ¬ W m 453 1 4 → ¬ W m 453 1 5 → False :=
  fun a0 a1 a2 a3 => G5 453 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c115 : ¬ W m 453 1 4 → W m 453 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b0 (t := 1) (rises (r := 453) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c116 : ¬ W m 453 1 5 → W m 453 2 5 → ¬ E m 1 0 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b1 (t := 1) (rises (r := 453) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c117 : E m 2 2 3 → W m 453 3 2 → ¬ W m 453 2 3 → False :=
  fun a0 a1 a2 => G1 453 2 2 3 lt23 lt39 a0 a1 a2

theorem c118 : E m 2 3 4 → W m 453 3 4 → ¬ W m 453 2 3 → ¬ W m 453 2 4 → False :=
  fun a0 a1 a2 a3 => G5 453 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c119 : E m 2 4 5 → W m 453 3 4 → ¬ W m 453 2 5 → False :=
  fun a0 a1 a2 => G1 453 2 4 5 lt45 lt59 a0 a1 a2

theorem c120 : ¬ W m 453 2 4 → W m 453 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b0 (t := 2) (rises (r := 453) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c121 : ¬ W m 453 2 5 → W m 453 3 5 → ¬ E m 2 0 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b1 (t := 2) (rises (r := 453) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c122 : E m 3 2 4 → ¬ W m 453 3 2 → ¬ W m 453 3 4 → False :=
  fun a0 a1 a2 => G5 453 3 2 4 lt24 lt49 a0 (f1 h) a1 a2

theorem c123 : E m 3 4 5 → ¬ W m 453 3 4 → False :=
  fun a0 a1 => G0 453 3 4 5 lt45 lt59 a0 (f1 h) a1

theorem c124 : E m 3 4 5 → ¬ W m 453 3 5 → False :=
  fun a0 a1 => G1 453 3 4 5 lt45 lt59 a0 (f1 h) a1

theorem c125 : E m 0 1 4 → W m 485 1 4 → False :=
  fun a0 a1 => G5 485 0 1 4 lt14 lt49 a0 a1 bitZero bitZero

theorem c126 : E m 0 2 3 → W m 485 1 2 → False :=
  fun a0 a1 => G1 485 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c127 : E m 0 3 4 → W m 485 1 4 → False :=
  fun a0 a1 => G5 485 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c128 : W m 485 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b0 (t := 0) (rises (r := 485) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c129 : E m 1 2 4 → W m 485 2 4 → ¬ W m 485 1 2 → ¬ W m 485 1 4 → False :=
  fun a0 a1 a2 a3 => G5 485 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c130 : ¬ W m 485 1 4 → W m 485 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b0 (t := 1) (rises (r := 485) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c131 : ¬ W m 485 2 4 → W m 485 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b0 (t := 2) (rises (r := 485) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c132 : E m 3 3 4 → ¬ W m 485 3 4 → False :=
  fun a0 a1 => G1 485 3 3 4 lt34 lt49 a0 (f2 h) a1

theorem c133 : E m 0 2 3 → ¬ W m 436 1 3 → False :=
  fun a0 a1 => G3 436 0 2 3 lt23 lt39 a0 a1 rfl

theorem c134 : E m 0 4 5 → ¬ W m 436 1 4 → False :=
  fun a0 a1 => G2 436 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c135 : E m 0 4 6 → W m 436 1 4 → False :=
  fun a0 a1 => G1 436 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c136 : W m 436 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b2 (t := 0) (rises (r := 436) (i := 3) (b := 2) (by decide) (by decide) bitZero a0) a1

theorem c137 : E m 1 3 4 → ¬ W m 436 2 3 → W m 436 1 3 → W m 436 1 4 → False :=
  fun a0 a1 a2 a3 => G2 436 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c138 : E m 1 3 4 → W m 436 2 4 → ¬ W m 436 1 3 → ¬ W m 436 1 4 → False :=
  fun a0 a1 a2 a3 => G5 436 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c139 : E m 2 4 6 → W m 436 3 4 → ¬ W m 436 2 4 → False :=
  fun a0 a1 a2 => G0 436 2 4 6 lt46 lt69 a0 a1 a2

theorem c140 : W m 436 2 3 → ¬ W m 436 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b3 (t := 2) (drops (r := 436) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c141 : E m 3 2 3 → W m 436 3 3 → False :=
  fun a0 a1 => G4 436 3 2 3 lt23 lt39 a0 (f3 h) a1

theorem c142 : E m 3 4 5 → ¬ W m 436 3 4 → False :=
  fun a0 a1 => G0 436 3 4 5 lt45 lt59 a0 (f4 h) a1

theorem c143 : E m 0 5 6 → ¬ W m 224 1 5 → False :=
  fun a0 a1 => G2 224 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c144 : W m 224 1 5 → ¬ W m 224 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → ¬ E m 1 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 1) (drops (r := 224) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c145 : W m 224 2 5 → ¬ W m 224 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → ¬ E m 2 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 2) (drops (r := 224) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c146 : W m 224 3 5 → ¬ E m 3 5 6 → ¬ E m 3 5 7 → ¬ E m 3 5 8 → False :=
  fun a0 a1 a2 a3 => b4 (t := 3) (drops (r := 224) (i := 5) (b := 8) (by decide) (by decide) a0 (f5 h)) a1 a2 a3

theorem c147 : E m 0 1 3 → W m 469 1 3 → False :=
  fun a0 a1 => G5 469 0 1 3 lt13 lt39 a0 a1 bitZero bitZero

theorem c148 : E m 0 3 5 → W m 469 1 5 → False :=
  fun a0 a1 => G5 469 0 3 5 lt35 lt59 a0 a1 bitZero bitZero

theorem c149 : W m 469 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b5 (t := 0) (rises (r := 469) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c150 : W m 469 1 5 → ¬ E m 0 0 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b1 (t := 0) (rises (r := 469) (i := 5) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c151 : E m 1 3 5 → W m 469 2 5 → ¬ W m 469 1 3 → ¬ W m 469 1 5 → False :=
  fun a0 a1 a2 a3 => G5 469 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c152 : E m 1 4 5 → W m 469 2 4 → ¬ W m 469 1 5 → False :=
  fun a0 a1 a2 => G1 469 1 4 5 lt45 lt59 a0 a1 a2

theorem c153 : ¬ W m 469 1 5 → W m 469 2 5 → ¬ E m 1 0 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b1 (t := 1) (rises (r := 469) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c154 : E m 2 4 5 → W m 469 3 4 → ¬ W m 469 2 5 → False :=
  fun a0 a1 a2 => G1 469 2 4 5 lt45 lt59 a0 a1 a2

theorem c155 : ¬ W m 469 2 4 → W m 469 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b0 (t := 2) (rises (r := 469) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c156 : E m 3 3 4 → ¬ W m 469 3 4 → False :=
  fun a0 a1 => G1 469 3 3 4 lt34 lt49 a0 (f6 h) a1

theorem c157 : E m 0 3 4 → W m 455 1 4 → False :=
  fun a0 a1 => G5 455 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c158 : E m 0 4 5 → W m 455 1 5 → False :=
  fun a0 a1 => G5 455 0 4 5 lt45 lt59 a0 a1 bitZero bitZero

theorem c159 : W m 455 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b0 (t := 0) (rises (r := 455) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c160 : W m 455 1 5 → ¬ E m 0 0 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b1 (t := 0) (rises (r := 455) (i := 5) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c161 : E m 1 4 5 → W m 455 2 5 → ¬ W m 455 1 4 → ¬ W m 455 1 5 → False :=
  fun a0 a1 a2 a3 => G5 455 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c162 : ¬ W m 455 1 4 → W m 455 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b0 (t := 1) (rises (r := 455) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c163 : ¬ W m 455 1 5 → W m 455 2 5 → ¬ E m 1 0 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b1 (t := 1) (rises (r := 455) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c164 : E m 2 3 5 → W m 455 3 3 → ¬ W m 455 2 5 → False :=
  fun a0 a1 a2 => G1 455 2 3 5 lt35 lt59 a0 a1 a2

theorem c165 : E m 2 4 5 → W m 455 3 4 → ¬ W m 455 2 4 → False :=
  fun a0 a1 a2 => G0 455 2 4 5 lt45 lt59 a0 a1 a2

theorem c166 : E m 2 4 5 → W m 455 3 4 → ¬ W m 455 2 5 → False :=
  fun a0 a1 a2 => G1 455 2 4 5 lt45 lt59 a0 a1 a2

theorem c167 : E m 3 3 4 → ¬ W m 455 3 3 → False :=
  fun a0 a1 => G0 455 3 3 4 lt34 lt49 a0 (f7 h) a1

theorem c168 : E m 3 3 4 → ¬ W m 455 3 4 → False :=
  fun a0 a1 => G1 455 3 3 4 lt34 lt49 a0 (f7 h) a1

theorem c169 : E m 0 2 3 → ¬ W m 341 1 3 → False :=
  fun a0 a1 => G3 341 0 2 3 lt23 lt39 a0 a1 rfl

theorem c170 : E m 0 3 5 → W m 341 1 5 → False :=
  fun a0 a1 => G5 341 0 3 5 lt35 lt59 a0 a1 bitZero bitZero

theorem c171 : E m 0 4 6 → ¬ W m 341 1 4 → False :=
  fun a0 a1 => G2 341 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c172 : E m 1 3 4 → ¬ W m 341 2 3 → W m 341 1 3 → W m 341 1 4 → False :=
  fun a0 a1 a2 a3 => G2 341 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c173 : E m 1 5 6 → W m 341 2 5 → ¬ W m 341 1 5 → False :=
  fun a0 a1 a2 => G0 341 1 5 6 lt56 lt69 a0 a1 a2

theorem c174 : E m 2 1 3 → ¬ W m 341 3 3 → W m 341 2 3 → False :=
  fun a0 a1 a2 => G4 341 2 1 3 lt13 lt39 a0 a1 a2

theorem c175 : ¬ W m 341 2 5 → W m 341 3 5 → ¬ E m 2 0 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b1 (t := 2) (rises (r := 341) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c176 : E m 3 2 3 → W m 341 3 3 → False :=
  fun a0 a1 => G4 341 3 2 3 lt23 lt39 a0 (f8 h) a1

theorem c177 : E m 3 4 5 → ¬ W m 341 3 5 → False :=
  fun a0 a1 => G1 341 3 4 5 lt45 lt59 a0 (f9 h) a1

theorem c178 : E m 0 3 4 → ¬ W m 232 1 4 → False :=
  fun a0 a1 => G3 232 0 3 4 lt34 lt49 a0 a1 rfl

theorem c179 : E m 0 5 6 → ¬ W m 232 1 5 → False :=
  fun a0 a1 => G2 232 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c180 : E m 1 4 5 → ¬ W m 232 2 4 → W m 232 1 4 → W m 232 1 5 → False :=
  fun a0 a1 a2 a3 => G2 232 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c181 : W m 232 2 4 → ¬ W m 232 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → ¬ E m 2 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b6 (t := 2) (drops (r := 232) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c182 : E m 3 3 4 → W m 232 3 4 → False :=
  fun a0 a1 => G4 232 3 3 4 lt34 lt49 a0 (f10 h) a1

theorem c183 : ¬ W m 464 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b7 (t := 0) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c184 : W m 464 1 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b8 (t := 0) (rises (r := 464) (i := 5) (b := 4) (by decide) (by decide) bitZero a0) a1

theorem c185 : E m 1 4 5 → W m 464 2 4 → ¬ W m 464 1 5 → False :=
  fun a0 a1 a2 => G1 464 1 4 5 lt45 lt59 a0 a1 a2

theorem c186 : W m 464 1 4 → ¬ W m 464 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b7 (t := 1) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c187 : W m 464 2 4 → ¬ W m 464 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b7 (t := 2) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c188 : W m 464 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b7 (t := 3) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 (f11 h)) a1

theorem c189 : E m 0 1 4 → W m 461 1 4 → False :=
  fun a0 a1 => G5 461 0 1 4 lt14 lt49 a0 a1 bitZero bitZero

theorem c190 : W m 461 1 5 → ¬ E m 0 0 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b1 (t := 0) (rises (r := 461) (i := 5) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c191 : E m 1 4 5 → W m 461 2 5 → ¬ W m 461 1 4 → ¬ W m 461 1 5 → False :=
  fun a0 a1 a2 a3 => G5 461 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c192 : E m 2 3 5 → W m 461 3 3 → ¬ W m 461 2 5 → False :=
  fun a0 a1 a2 => G1 461 2 3 5 lt35 lt59 a0 a1 a2

theorem c193 : E m 3 3 4 → ¬ W m 461 3 3 → False :=
  fun a0 a1 => G0 461 3 3 4 lt34 lt49 a0 (f12 h) a1

theorem c194 : E m 0 1 5 → W m 457 1 5 → False :=
  fun a0 a1 => G5 457 0 1 5 lt15 lt59 a0 a1 bitZero bitZero

theorem c195 : E m 0 2 4 → W m 457 1 4 → False :=
  fun a0 a1 => G5 457 0 2 4 lt24 lt49 a0 a1 bitZero bitZero

theorem c196 : E m 0 2 5 → W m 457 1 5 → False :=
  fun a0 a1 => G5 457 0 2 5 lt25 lt59 a0 a1 bitZero bitZero

theorem c197 : E m 0 3 4 → W m 457 1 3 → False :=
  fun a0 a1 => G1 457 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c198 : E m 0 3 5 → W m 457 1 3 → False :=
  fun a0 a1 => G1 457 0 3 5 lt35 lt59 a0 a1 bitZero

theorem c199 : W m 457 1 5 → ¬ E m 0 0 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b1 (t := 0) (rises (r := 457) (i := 5) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c200 : E m 1 3 4 → W m 457 2 4 → ¬ W m 457 1 3 → ¬ W m 457 1 4 → False :=
  fun a0 a1 a2 a3 => G5 457 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c201 : E m 1 3 5 → W m 457 2 5 → ¬ W m 457 1 3 → ¬ W m 457 1 5 → False :=
  fun a0 a1 a2 a3 => G5 457 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c202 : E m 1 4 5 → W m 457 2 5 → ¬ W m 457 1 4 → ¬ W m 457 1 5 → False :=
  fun a0 a1 a2 a3 => G5 457 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c203 : ¬ W m 457 2 4 → W m 457 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b0 (t := 2) (rises (r := 457) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c204 : ¬ W m 457 2 5 → W m 457 3 5 → ¬ E m 2 0 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b1 (t := 2) (rises (r := 457) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c205 : E m 3 4 5 → ¬ W m 457 3 4 → False :=
  fun a0 a1 => G0 457 3 4 5 lt45 lt59 a0 (f13 h) a1

theorem c206 : E m 3 4 5 → ¬ W m 457 3 5 → False :=
  fun a0 a1 => G1 457 3 4 5 lt45 lt59 a0 (f13 h) a1

theorem c207 : E m 0 2 3 → ¬ W m 68 1 3 → False :=
  fun a0 a1 => G3 68 0 2 3 lt23 lt39 a0 a1 rfl

theorem c208 : E m 0 2 4 → ¬ W m 68 1 4 → False :=
  fun a0 a1 => G3 68 0 2 4 lt24 lt49 a0 a1 rfl

theorem c209 : E m 0 2 6 → ¬ W m 68 1 2 → False :=
  fun a0 a1 => G2 68 0 2 6 lt26 lt69 a0 a1 rfl rfl

theorem c210 : E m 1 2 4 → ¬ W m 68 2 4 → W m 68 1 2 → False :=
  fun a0 a1 a2 => G3 68 1 2 4 lt24 lt49 a0 a1 a2

theorem c211 : E m 1 3 4 → ¬ W m 68 2 4 → W m 68 1 3 → False :=
  fun a0 a1 a2 => G3 68 1 3 4 lt34 lt49 a0 a1 a2

theorem c212 : E m 1 3 4 → ¬ W m 68 2 4 → W m 68 1 4 → False :=
  fun a0 a1 a2 => G4 68 1 3 4 lt34 lt49 a0 a1 a2

theorem c213 : E m 1 3 5 → ¬ W m 68 2 5 → W m 68 1 3 → False :=
  fun a0 a1 a2 => G3 68 1 3 5 lt35 lt59 a0 a1 a2

theorem c214 : E m 2 3 4 → ¬ W m 68 3 4 → W m 68 2 4 → False :=
  fun a0 a1 a2 => G4 68 2 3 4 lt34 lt49 a0 a1 a2

theorem c215 : E m 2 4 5 → ¬ W m 68 3 5 → W m 68 2 4 → False :=
  fun a0 a1 a2 => G3 68 2 4 5 lt45 lt59 a0 a1 a2

theorem c216 : E m 2 4 5 → ¬ W m 68 3 5 → W m 68 2 5 → False :=
  fun a0 a1 a2 => G4 68 2 4 5 lt45 lt59 a0 a1 a2

theorem c217 : E m 3 4 5 → W m 68 3 4 → False :=
  fun a0 a1 => G3 68 3 4 5 lt45 lt59 a0 (f14 h) a1

theorem c218 : E m 3 5 6 → W m 68 3 5 → False :=
  fun a0 a1 => G3 68 3 5 6 lt56 lt69 a0 (f15 h) a1

theorem c219 : E m 0 3 6 → ¬ W m 200 1 3 → False :=
  fun a0 a1 => G2 200 0 3 6 lt36 lt69 a0 a1 rfl rfl

theorem c220 : E m 0 3 7 → ¬ W m 200 1 3 → False :=
  fun a0 a1 => G2 200 0 3 7 lt37 lt79 a0 a1 rfl rfl

theorem c221 : ¬ W m 200 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → ¬ E m 0 3 7 → ¬ E m 0 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b9 (t := 0) (drops (r := 200) (i := 3) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c222 : E m 1 3 4 → ¬ W m 200 2 4 → W m 200 1 3 → False :=
  fun a0 a1 a2 => G3 200 1 3 4 lt34 lt49 a0 a1 a2

theorem c223 : W m 200 2 4 → ¬ W m 200 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → ¬ E m 2 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b6 (t := 2) (drops (r := 200) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c224 : E m 3 4 5 → W m 200 3 4 → False :=
  fun a0 a1 => G3 200 3 4 5 lt45 lt59 a0 (f16 h) a1

theorem c225 : E m 0 3 4 → W m 198 1 3 → False :=
  fun a0 a1 => G0 198 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c226 : E m 0 3 4 → W m 198 1 4 → False :=
  fun a0 a1 => G5 198 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c227 : E m 0 5 6 → W m 198 1 5 → False :=
  fun a0 a1 => G0 198 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c228 : E m 1 3 5 → W m 198 2 5 → ¬ W m 198 1 3 → ¬ W m 198 1 5 → False :=
  fun a0 a1 a2 a3 => G5 198 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c229 : E m 1 4 7 → W m 198 2 4 → ¬ W m 198 1 4 → False :=
  fun a0 a1 a2 => G0 198 1 4 7 lt47 lt79 a0 a1 a2

theorem c230 : E m 2 4 5 → W m 198 3 5 → ¬ W m 198 2 4 → ¬ W m 198 2 5 → False :=
  fun a0 a1 a2 a3 => G5 198 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c231 : E m 3 5 6 → ¬ W m 198 3 5 → False :=
  fun a0 a1 => G0 198 3 5 6 lt56 lt69 a0 (f17 h) a1

theorem c232 : E m 0 4 5 → W m 477 1 4 → False :=
  fun a0 a1 => G1 477 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c233 : W m 477 1 5 → ¬ E m 0 0 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b1 (t := 0) (rises (r := 477) (i := 5) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c234 : E m 1 3 4 → W m 477 2 3 → ¬ W m 477 1 4 → False :=
  fun a0 a1 a2 => G1 477 1 3 4 lt34 lt49 a0 a1 a2

theorem c235 : E m 1 4 5 → W m 477 2 4 → ¬ W m 477 1 5 → False :=
  fun a0 a1 a2 => G1 477 1 4 5 lt45 lt59 a0 a1 a2

theorem c236 : E m 2 2 4 → W m 477 3 2 → ¬ W m 477 2 4 → False :=
  fun a0 a1 a2 => G1 477 2 2 4 lt24 lt49 a0 a1 a2

theorem c237 : E m 2 3 4 → W m 477 3 3 → ¬ W m 477 2 4 → False :=
  fun a0 a1 a2 => G1 477 2 3 4 lt34 lt49 a0 a1 a2

theorem c238 : E m 2 3 5 → W m 477 3 3 → ¬ W m 477 2 3 → False :=
  fun a0 a1 a2 => G0 477 2 3 5 lt35 lt59 a0 a1 a2

theorem c239 : E m 3 2 3 → ¬ W m 477 3 3 → False :=
  fun a0 a1 => G1 477 3 2 3 lt23 lt39 a0 (f18 h) a1

theorem c240 : E m 3 2 5 → ¬ W m 477 3 2 → False :=
  fun a0 a1 => G0 477 3 2 5 lt25 lt59 a0 (f18 h) a1

theorem c241 : E m 0 4 5 → W m 476 1 4 → False :=
  fun a0 a1 => G1 476 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c242 : W m 476 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 => b10 (t := 0) (rises (r := 476) (i := 5) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c243 : E m 1 3 4 → W m 476 2 3 → ¬ W m 476 1 4 → False :=
  fun a0 a1 a2 => G1 476 1 3 4 lt34 lt49 a0 a1 a2

theorem c244 : E m 1 4 5 → W m 476 2 4 → ¬ W m 476 1 5 → False :=
  fun a0 a1 a2 => G1 476 1 4 5 lt45 lt59 a0 a1 a2

theorem c245 : ¬ W m 476 1 4 → W m 476 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b11 (t := 1) (rises (r := 476) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c246 : E m 2 3 4 → W m 476 3 3 → ¬ W m 476 2 4 → False :=
  fun a0 a1 a2 => G1 476 2 3 4 lt34 lt49 a0 a1 a2

theorem c247 : ¬ W m 476 2 3 → W m 476 3 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b2 (t := 2) (rises (r := 476) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c248 : ¬ W m 476 2 4 → W m 476 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b11 (t := 2) (rises (r := 476) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c249 : E m 3 3 4 → ¬ W m 476 3 4 → False :=
  fun a0 a1 => G1 476 3 3 4 lt34 lt49 a0 (f19 h) a1

theorem c250 : ¬ W m 476 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b2 (t := 3) (rises (r := 476) (i := 3) (b := 2) (by decide) (by decide) a0 (f19 h)) a1

theorem c251 : E m 0 1 4 → W m 493 1 4 → False :=
  fun a0 a1 => G5 493 0 1 4 lt14 lt49 a0 a1 bitZero bitZero

theorem c252 : W m 493 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b12 (t := 0) (rises (r := 493) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c253 : W m 493 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b0 (t := 0) (rises (r := 493) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c254 : E m 1 1 4 → W m 493 2 4 → ¬ W m 493 1 1 → ¬ W m 493 1 4 → False :=
  fun a0 a1 a2 a3 => G5 493 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c255 : ¬ W m 493 1 4 → W m 493 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b0 (t := 1) (rises (r := 493) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c256 : E m 2 3 4 → W m 493 3 3 → ¬ W m 493 2 4 → False :=
  fun a0 a1 a2 => G1 493 2 3 4 lt34 lt49 a0 a1 a2

theorem c257 : E m 3 2 3 → ¬ W m 493 3 3 → False :=
  fun a0 a1 => G1 493 3 2 3 lt23 lt39 a0 (f20 h) a1

theorem c258 : E m 0 2 3 → ¬ W m 468 1 3 → False :=
  fun a0 a1 => G3 468 0 2 3 lt23 lt39 a0 a1 rfl

theorem c259 : E m 0 3 5 → W m 468 1 5 → False :=
  fun a0 a1 => G5 468 0 3 5 lt35 lt59 a0 a1 bitZero bitZero

theorem c260 : E m 0 4 5 → W m 468 1 4 → False :=
  fun a0 a1 => G1 468 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c261 : W m 468 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b2 (t := 0) (rises (r := 468) (i := 3) (b := 2) (by decide) (by decide) bitZero a0) a1

theorem c262 : ¬ W m 468 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b7 (t := 0) (drops (r := 468) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c263 : E m 1 3 4 → ¬ W m 468 2 3 → W m 468 1 3 → W m 468 1 4 → False :=
  fun a0 a1 a2 a3 => G2 468 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c264 : E m 1 3 4 → W m 468 2 4 → ¬ W m 468 1 3 → ¬ W m 468 1 4 → False :=
  fun a0 a1 a2 a3 => G5 468 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c265 : ¬ W m 468 1 5 → W m 468 2 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 1) (rises (r := 468) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c266 : E m 2 4 5 → W m 468 3 4 → ¬ W m 468 2 4 → False :=
  fun a0 a1 a2 => G0 468 2 4 5 lt45 lt59 a0 a1 a2

theorem c267 : W m 468 2 3 → ¬ W m 468 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b13 (t := 2) (drops (r := 468) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c268 : ¬ W m 468 2 4 → W m 468 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b11 (t := 2) (rises (r := 468) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c269 : ¬ W m 468 2 5 → W m 468 3 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 2) (rises (r := 468) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c270 : E m 3 2 3 → W m 468 3 3 → False :=
  fun a0 a1 => G4 468 3 2 3 lt23 lt39 a0 (f21 h) a1

theorem c271 : E m 3 4 5 → ¬ W m 468 3 4 → False :=
  fun a0 a1 => G0 468 3 4 5 lt45 lt59 a0 (f22 h) a1

theorem c272 : E m 3 4 5 → ¬ W m 468 3 5 → False :=
  fun a0 a1 => G1 468 3 4 5 lt45 lt59 a0 (f22 h) a1

theorem c273 : E m 0 2 4 → ¬ W m 196 1 4 → False :=
  fun a0 a1 => G3 196 0 2 4 lt24 lt49 a0 a1 rfl

theorem c274 : E m 0 6 7 → ¬ W m 196 1 6 → False :=
  fun a0 a1 => G2 196 0 6 7 lt67 lt79 a0 a1 rfl rfl

theorem c275 : E m 1 4 6 → ¬ W m 196 2 4 → W m 196 1 4 → W m 196 1 6 → False :=
  fun a0 a1 a2 a3 => G2 196 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c276 : E m 2 3 4 → ¬ W m 196 3 4 → W m 196 2 4 → False :=
  fun a0 a1 a2 => G4 196 2 3 4 lt34 lt49 a0 a1 a2

theorem c277 : E m 3 4 5 → W m 196 3 4 → False :=
  fun a0 a1 => G3 196 3 4 5 lt45 lt59 a0 (f23 h) a1

theorem c278 : E m 0 0 2 → ¬ W m 337 1 2 → False :=
  fun a0 a1 => G3 337 0 0 2 lt02 lt29 a0 a1 rfl

theorem c279 : E m 0 4 6 → ¬ W m 337 1 4 → False :=
  fun a0 a1 => G2 337 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c280 : E m 1 2 4 → ¬ W m 337 2 2 → W m 337 1 2 → W m 337 1 4 → False :=
  fun a0 a1 a2 a3 => G2 337 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c281 : E m 2 2 3 → ¬ W m 337 3 3 → W m 337 2 2 → False :=
  fun a0 a1 a2 => G3 337 2 2 3 lt23 lt39 a0 a1 a2

theorem c282 : E m 3 3 4 → W m 337 3 3 → False :=
  fun a0 a1 => G3 337 3 3 4 lt34 lt49 a0 (f24 h) a1

theorem c283 : E m 0 2 3 → ¬ W m 484 1 3 → False :=
  fun a0 a1 => G3 484 0 2 3 lt23 lt39 a0 a1 rfl

theorem c284 : E m 0 3 4 → W m 484 1 3 → False :=
  fun a0 a1 => G0 484 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c285 : E m 0 3 4 → W m 484 1 4 → False :=
  fun a0 a1 => G5 484 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c286 : ¬ W m 484 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b14 (t := 0) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c287 : W m 484 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b2 (t := 0) (rises (r := 484) (i := 3) (b := 2) (by decide) (by decide) bitZero a0) a1

theorem c288 : W m 484 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b11 (t := 0) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c289 : E m 1 2 3 → ¬ W m 484 2 3 → W m 484 1 2 → False :=
  fun a0 a1 a2 => G3 484 1 2 3 lt23 lt39 a0 a1 a2

theorem c290 : E m 1 3 4 → W m 484 2 4 → ¬ W m 484 1 3 → ¬ W m 484 1 4 → False :=
  fun a0 a1 a2 a3 => G5 484 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c291 : W m 484 1 2 → ¬ W m 484 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b14 (t := 1) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c292 : W m 484 1 3 → ¬ W m 484 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b15 (t := 1) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c293 : ¬ W m 484 1 3 → W m 484 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b2 (t := 1) (rises (r := 484) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c294 : ¬ W m 484 1 4 → W m 484 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b11 (t := 1) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c295 : E m 2 3 4 → W m 484 3 4 → ¬ W m 484 2 3 → ¬ W m 484 2 4 → False :=
  fun a0 a1 a2 a3 => G5 484 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c296 : W m 484 2 2 → ¬ W m 484 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b14 (t := 2) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c297 : W m 484 2 3 → ¬ W m 484 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b15 (t := 2) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c298 : ¬ W m 484 2 4 → W m 484 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b11 (t := 2) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c299 : E m 3 2 3 → W m 484 3 2 → False :=
  fun a0 a1 => G3 484 3 2 3 lt23 lt39 a0 (f25 h) a1

theorem c300 : W m 484 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b15 (t := 3) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 (f25 h)) a1

theorem c301 : ¬ W m 484 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b11 (t := 3) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 (f26 h)) a1 a2

theorem c302 : E m 0 0 3 → ¬ W m 433 1 3 → False :=
  fun a0 a1 => G3 433 0 0 3 lt03 lt39 a0 a1 rfl

theorem c303 : E m 0 4 5 → ¬ W m 433 1 4 → False :=
  fun a0 a1 => G2 433 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c304 : E m 1 3 4 → ¬ W m 433 2 3 → W m 433 1 3 → W m 433 1 4 → False :=
  fun a0 a1 a2 a3 => G2 433 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c305 : W m 433 2 3 → ¬ W m 433 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b3 (t := 2) (drops (r := 433) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c306 : E m 3 2 3 → W m 433 3 3 → False :=
  fun a0 a1 => G4 433 3 2 3 lt23 lt39 a0 (f27 h) a1

theorem c307 : E m 0 2 4 → ¬ W m 228 1 4 → False :=
  fun a0 a1 => G3 228 0 2 4 lt24 lt49 a0 a1 rfl

theorem c308 : E m 0 5 6 → ¬ W m 228 1 5 → False :=
  fun a0 a1 => G2 228 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c309 : E m 1 4 5 → ¬ W m 228 2 4 → W m 228 1 4 → W m 228 1 5 → False :=
  fun a0 a1 a2 a3 => G2 228 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c310 : E m 2 2 4 → ¬ W m 228 3 4 → W m 228 2 4 → False :=
  fun a0 a1 a2 => G4 228 2 2 4 lt24 lt49 a0 a1 a2

theorem c311 : E m 3 3 4 → W m 228 3 4 → False :=
  fun a0 a1 => G4 228 3 3 4 lt34 lt49 a0 (f28 h) a1

theorem c312 : E m 0 0 4 → ¬ W m 495 1 4 → False :=
  fun a0 a1 => G3 495 0 0 4 lt04 lt49 a0 a1 rfl

theorem c313 : E m 0 1 4 → ¬ W m 495 1 4 → False :=
  fun a0 a1 => G3 495 0 1 4 lt14 lt49 a0 a1 rfl

theorem c314 : E m 0 2 4 → ¬ W m 495 1 4 → False :=
  fun a0 a1 => G3 495 0 2 4 lt24 lt49 a0 a1 rfl

theorem c315 : E m 0 3 4 → ¬ W m 495 1 4 → False :=
  fun a0 a1 => G3 495 0 3 4 lt34 lt49 a0 a1 rfl

theorem c316 : W m 495 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b0 (t := 0) (rises (r := 495) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c317 : E m 1 3 4 → W m 495 2 3 → ¬ W m 495 1 4 → False :=
  fun a0 a1 a2 => G1 495 1 3 4 lt34 lt49 a0 a1 a2

theorem c318 : ¬ W m 495 1 4 → W m 495 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b0 (t := 1) (rises (r := 495) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c319 : E m 2 2 3 → W m 495 3 2 → ¬ W m 495 2 3 → False :=
  fun a0 a1 a2 => G1 495 2 2 3 lt23 lt39 a0 a1 a2

theorem c320 : E m 2 2 4 → W m 495 3 2 → ¬ W m 495 2 4 → False :=
  fun a0 a1 a2 => G1 495 2 2 4 lt24 lt49 a0 a1 a2

theorem c321 : E m 2 3 4 → W m 495 3 3 → ¬ W m 495 2 4 → False :=
  fun a0 a1 a2 => G1 495 2 3 4 lt34 lt49 a0 a1 a2

theorem c322 : E m 3 1 2 → ¬ W m 495 3 2 → False :=
  fun a0 a1 => G1 495 3 1 2 lt12 lt29 a0 (f29 h) a1

theorem c323 : E m 3 1 3 → ¬ W m 495 3 3 → False :=
  fun a0 a1 => G1 495 3 1 3 lt13 lt39 a0 (f29 h) a1

theorem c324 : E m 0 5 6 → W m 204 1 5 → False :=
  fun a0 a1 => G0 204 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c325 : W m 204 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b11 (t := 0) (rises (r := 204) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c326 : E m 1 4 5 → W m 204 2 5 → ¬ W m 204 1 4 → ¬ W m 204 1 5 → False :=
  fun a0 a1 a2 a3 => G5 204 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c327 : E m 2 5 6 → W m 204 3 5 → ¬ W m 204 2 5 → False :=
  fun a0 a1 a2 => G0 204 2 5 6 lt56 lt69 a0 a1 a2

theorem c328 : ¬ W m 204 3 5 → ¬ E m 3 2 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 a3 => b10 (t := 3) (rises (r := 204) (i := 5) (b := 2) (by decide) (by decide) a0 (f30 h)) a1 a2 a3

theorem c329 : ¬ W m 416 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b16 (t := 0) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c330 : W m 416 1 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b17 (t := 0) (rises (r := 416) (i := 6) (b := 5) (by decide) (by decide) bitZero a0) a1

theorem c331 : W m 416 1 5 → ¬ W m 416 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b16 (t := 1) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c332 : ¬ W m 416 1 6 → W m 416 2 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b17 (t := 1) (rises (r := 416) (i := 6) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c333 : W m 416 2 5 → ¬ W m 416 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b16 (t := 2) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c334 : ¬ W m 416 2 6 → W m 416 3 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b17 (t := 2) (rises (r := 416) (i := 6) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c335 : W m 416 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b16 (t := 3) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 (f31 h)) a1

theorem c336 : ¬ W m 416 3 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b17 (t := 3) (rises (r := 416) (i := 6) (b := 5) (by decide) (by decide) a0 (f32 h)) a1

theorem c337 : E m 0 0 4 → ¬ W m 449 1 4 → False :=
  fun a0 a1 => G3 449 0 0 4 lt04 lt49 a0 a1 rfl

theorem c338 : W m 449 1 4 → ¬ W m 449 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b7 (t := 1) (drops (r := 449) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c339 : W m 449 2 4 → ¬ W m 449 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b7 (t := 2) (drops (r := 449) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c340 : W m 449 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b7 (t := 3) (drops (r := 449) (i := 4) (b := 5) (by decide) (by decide) a0 (f33 h)) a1

theorem c341 : W m 486 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b18 (t := 0) (rises (r := 486) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c342 : ¬ W m 486 1 4 → W m 486 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b18 (t := 1) (rises (r := 486) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c343 : E m 2 3 4 → W m 486 3 3 → ¬ W m 486 2 4 → False :=
  fun a0 a1 a2 => G1 486 2 3 4 lt34 lt49 a0 a1 a2

theorem c344 : ¬ W m 486 3 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 => b19 (t := 3) (rises (r := 486) (i := 3) (b := 1) (by decide) (by decide) a0 (f34 h)) a1 a2

theorem c345 : E m 0 2 5 → W m 473 1 5 → False :=
  fun a0 a1 => G5 473 0 2 5 lt25 lt59 a0 a1 bitZero bitZero

theorem c346 : E m 1 4 5 → W m 473 2 4 → ¬ W m 473 1 5 → False :=
  fun a0 a1 a2 => G1 473 1 4 5 lt45 lt59 a0 a1 a2

theorem c347 : ¬ W m 473 2 4 → W m 473 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b0 (t := 2) (rises (r := 473) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c348 : E m 3 3 4 → ¬ W m 473 3 4 → False :=
  fun a0 a1 => G1 473 3 3 4 lt34 lt49 a0 (f35 h) a1

theorem c349 : E m 0 4 5 → W m 400 1 4 → False :=
  fun a0 a1 => G1 400 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c350 : E m 0 4 5 → ¬ W m 400 1 5 → False :=
  fun a0 a1 => G3 400 0 4 5 lt45 lt59 a0 a1 rfl

theorem c351 : E m 0 4 6 → W m 400 1 4 → False :=
  fun a0 a1 => G1 400 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c352 : ¬ W m 400 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b20 (t := 0) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c353 : E m 1 4 5 → ¬ W m 400 2 5 → W m 400 1 4 → False :=
  fun a0 a1 a2 => G3 400 1 4 5 lt45 lt59 a0 a1 a2

theorem c354 : W m 400 1 4 → ¬ W m 400 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b20 (t := 1) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c355 : W m 400 1 5 → ¬ W m 400 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b16 (t := 1) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c356 : E m 2 4 5 → ¬ W m 400 3 5 → W m 400 2 4 → False :=
  fun a0 a1 a2 => G3 400 2 4 5 lt45 lt59 a0 a1 a2

theorem c357 : W m 400 2 4 → ¬ W m 400 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b20 (t := 2) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c358 : W m 400 2 5 → ¬ W m 400 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b16 (t := 2) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c359 : E m 3 4 5 → W m 400 3 4 → False :=
  fun a0 a1 => G3 400 3 4 5 lt45 lt59 a0 (f36 h) a1

theorem c360 : E m 3 4 5 → W m 400 3 5 → False :=
  fun a0 a1 => G4 400 3 4 5 lt45 lt59 a0 (f36 h) a1

theorem c361 : W m 400 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b16 (t := 3) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 (f36 h)) a1

theorem c362 : E m 0 1 3 → W m 481 1 3 → False :=
  fun a0 a1 => G5 481 0 1 3 lt13 lt39 a0 a1 bitZero bitZero

theorem c363 : E m 0 1 4 → W m 481 1 4 → False :=
  fun a0 a1 => G5 481 0 1 4 lt14 lt49 a0 a1 bitZero bitZero

theorem c364 : E m 0 2 3 → W m 481 1 3 → False :=
  fun a0 a1 => G5 481 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c365 : E m 0 2 4 → W m 481 1 4 → False :=
  fun a0 a1 => G5 481 0 2 4 lt24 lt49 a0 a1 bitZero bitZero

theorem c366 : W m 481 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b5 (t := 0) (rises (r := 481) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c367 : W m 481 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b0 (t := 0) (rises (r := 481) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c368 : E m 1 3 4 → W m 481 2 4 → ¬ W m 481 1 3 → ¬ W m 481 1 4 → False :=
  fun a0 a1 a2 a3 => G5 481 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c369 : ¬ W m 481 2 4 → W m 481 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b0 (t := 2) (rises (r := 481) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c370 : ¬ W m 481 3 4 → ¬ E m 3 0 4 → ¬ E m 3 1 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b0 (t := 3) (rises (r := 481) (i := 4) (b := 0) (by decide) (by decide) a0 (f37 h)) a1 a2 a3 a4

theorem c371 : E m 0 2 3 → ¬ W m 460 1 2 → False :=
  fun a0 a1 => G2 460 0 2 3 lt23 lt39 a0 a1 rfl rfl

theorem c372 : E m 0 3 4 → W m 460 1 3 → False :=
  fun a0 a1 => G1 460 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c373 : E m 0 3 4 → ¬ W m 460 1 4 → False :=
  fun a0 a1 => G3 460 0 3 4 lt34 lt49 a0 a1 rfl

theorem c374 : E m 0 3 5 → W m 460 1 3 → False :=
  fun a0 a1 => G1 460 0 3 5 lt35 lt59 a0 a1 bitZero

theorem c375 : E m 0 4 5 → W m 460 1 5 → False :=
  fun a0 a1 => G5 460 0 4 5 lt45 lt59 a0 a1 bitZero bitZero

theorem c376 : ¬ W m 460 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → False :=
  fun a0 a1 a2 a3 => b21 (t := 0) (drops (r := 460) (i := 2) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c377 : ¬ W m 460 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → False :=
  fun a0 a1 a2 => b13 (t := 0) (drops (r := 460) (i := 3) (b := 5) (by decide) (by decide) rfl a0) a1 a2

theorem c378 : W m 460 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b11 (t := 0) (rises (r := 460) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c379 : W m 460 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 => b10 (t := 0) (rises (r := 460) (i := 5) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c380 : E m 1 2 4 → ¬ W m 460 2 2 → W m 460 1 2 → W m 460 1 4 → False :=
  fun a0 a1 a2 a3 => G2 460 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c381 : E m 1 2 4 → ¬ W m 460 2 4 → W m 460 1 2 → False :=
  fun a0 a1 a2 => G3 460 1 2 4 lt24 lt49 a0 a1 a2

theorem c382 : E m 1 3 4 → W m 460 2 4 → ¬ W m 460 1 3 → ¬ W m 460 1 4 → False :=
  fun a0 a1 a2 a3 => G5 460 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c383 : E m 1 3 5 → W m 460 2 5 → ¬ W m 460 1 3 → ¬ W m 460 1 5 → False :=
  fun a0 a1 a2 a3 => G5 460 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c384 : E m 1 4 5 → W m 460 2 5 → ¬ W m 460 1 4 → ¬ W m 460 1 5 → False :=
  fun a0 a1 a2 a3 => G5 460 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c385 : W m 460 1 3 → ¬ W m 460 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b13 (t := 1) (drops (r := 460) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c386 : ¬ W m 460 1 5 → W m 460 2 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 1) (rises (r := 460) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c387 : E m 2 3 4 → ¬ W m 460 3 3 → W m 460 2 3 → W m 460 2 4 → False :=
  fun a0 a1 a2 a3 => G2 460 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c388 : E m 2 4 5 → W m 460 3 4 → ¬ W m 460 2 5 → False :=
  fun a0 a1 a2 => G1 460 2 4 5 lt45 lt59 a0 a1 a2

theorem c389 : W m 460 2 2 → ¬ W m 460 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b21 (t := 2) (drops (r := 460) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c390 : ¬ W m 460 2 4 → W m 460 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b11 (t := 2) (rises (r := 460) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c391 : ¬ W m 460 2 5 → W m 460 3 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 2) (rises (r := 460) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c392 : E m 3 2 3 → W m 460 3 2 → False :=
  fun a0 a1 => G3 460 3 2 3 lt23 lt39 a0 (f38 h) a1

theorem c393 : E m 3 4 5 → ¬ W m 460 3 4 → False :=
  fun a0 a1 => G0 460 3 4 5 lt45 lt59 a0 (f39 h) a1

theorem c394 : E m 3 4 5 → ¬ W m 460 3 5 → False :=
  fun a0 a1 => G1 460 3 4 5 lt45 lt59 a0 (f39 h) a1

theorem c395 : W m 460 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b13 (t := 3) (drops (r := 460) (i := 3) (b := 5) (by decide) (by decide) a0 (f38 h)) a1 a2

theorem c396 : ¬ W m 460 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b11 (t := 3) (rises (r := 460) (i := 4) (b := 2) (by decide) (by decide) a0 (f39 h)) a1 a2

theorem c397 : E m 0 2 4 → ¬ W m 452 1 4 → False :=
  fun a0 a1 => G3 452 0 2 4 lt24 lt49 a0 a1 rfl

theorem c398 : ¬ W m 452 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → False :=
  fun a0 a1 a2 a3 => b21 (t := 0) (drops (r := 452) (i := 2) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c399 : E m 1 2 4 → ¬ W m 452 2 4 → W m 452 1 2 → False :=
  fun a0 a1 a2 => G3 452 1 2 4 lt24 lt49 a0 a1 a2

theorem c400 : W m 452 1 4 → ¬ W m 452 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b7 (t := 1) (drops (r := 452) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c401 : W m 452 2 4 → ¬ W m 452 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b7 (t := 2) (drops (r := 452) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c402 : W m 452 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b7 (t := 3) (drops (r := 452) (i := 4) (b := 5) (by decide) (by decide) a0 (f40 h)) a1

theorem c403 : E m 0 3 4 → W m 487 1 4 → False :=
  fun a0 a1 => G5 487 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c404 : ¬ W m 487 1 4 → W m 487 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b0 (t := 1) (rises (r := 487) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c405 : E m 2 2 4 → W m 487 3 2 → ¬ W m 487 2 4 → False :=
  fun a0 a1 a2 => G1 487 2 2 4 lt24 lt49 a0 a1 a2

theorem c406 : ¬ W m 487 2 4 → W m 487 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b0 (t := 2) (rises (r := 487) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c407 : E m 3 2 3 → ¬ W m 487 3 2 → False :=
  fun a0 a1 => G0 487 3 2 3 lt23 lt39 a0 (f41 h) a1

theorem c408 : E m 3 2 4 → ¬ W m 487 3 4 → False :=
  fun a0 a1 => G1 487 3 2 4 lt24 lt49 a0 (f41 h) a1

theorem c409 : E m 0 1 2 → W m 489 1 2 → False :=
  fun a0 a1 => G5 489 0 1 2 lt12 lt29 a0 a1 bitZero bitZero

theorem c410 : E m 0 2 4 → W m 489 1 4 → False :=
  fun a0 a1 => G5 489 0 2 4 lt24 lt49 a0 a1 bitZero bitZero

theorem c411 : W m 489 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b22 (t := 0) (rises (r := 489) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c412 : W m 489 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b0 (t := 0) (rises (r := 489) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c413 : E m 1 2 4 → W m 489 2 4 → ¬ W m 489 1 2 → ¬ W m 489 1 4 → False :=
  fun a0 a1 a2 a3 => G5 489 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c414 : ¬ W m 489 1 4 → W m 489 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b0 (t := 1) (rises (r := 489) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c415 : ¬ W m 489 2 4 → W m 489 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b0 (t := 2) (rises (r := 489) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c416 : E m 3 3 4 → ¬ W m 489 3 4 → False :=
  fun a0 a1 => G1 489 3 3 4 lt34 lt49 a0 (f42 h) a1

theorem c417 : E m 0 2 5 → ¬ W m 388 1 5 → False :=
  fun a0 a1 => G3 388 0 2 5 lt25 lt59 a0 a1 rfl

theorem c418 : ¬ W m 388 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → False :=
  fun a0 a1 a2 a3 a4 => b23 (t := 0) (drops (r := 388) (i := 2) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c419 : E m 1 2 4 → ¬ W m 388 2 4 → W m 388 1 2 → False :=
  fun a0 a1 a2 => G3 388 1 2 4 lt24 lt49 a0 a1 a2

theorem c420 : E m 1 3 5 → ¬ W m 388 2 5 → W m 388 1 5 → False :=
  fun a0 a1 a2 => G4 388 1 3 5 lt35 lt59 a0 a1 a2

theorem c421 : E m 2 3 4 → ¬ W m 388 3 4 → W m 388 2 4 → False :=
  fun a0 a1 a2 => G4 388 2 3 4 lt34 lt49 a0 a1 a2

theorem c422 : W m 388 2 5 → ¬ W m 388 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b16 (t := 2) (drops (r := 388) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c423 : E m 3 4 5 → W m 388 3 4 → False :=
  fun a0 a1 => G3 388 3 4 5 lt45 lt59 a0 (f43 h) a1

theorem c424 : W m 388 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b16 (t := 3) (drops (r := 388) (i := 5) (b := 6) (by decide) (by decide) a0 (f43 h)) a1

theorem c425 : E m 0 3 4 → W m 230 1 4 → False :=
  fun a0 a1 => G5 230 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c426 : E m 0 3 5 → W m 230 1 3 → False :=
  fun a0 a1 => G0 230 0 3 5 lt35 lt59 a0 a1 bitZero

theorem c427 : E m 0 4 6 → W m 230 1 4 → False :=
  fun a0 a1 => G0 230 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c428 : E m 1 3 4 → W m 230 2 4 → ¬ W m 230 1 3 → ¬ W m 230 1 4 → False :=
  fun a0 a1 a2 a3 => G5 230 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c429 : E m 1 4 6 → W m 230 2 4 → ¬ W m 230 1 4 → False :=
  fun a0 a1 a2 => G0 230 1 4 6 lt46 lt69 a0 a1 a2

theorem c430 : E m 2 4 6 → W m 230 3 4 → ¬ W m 230 2 4 → False :=
  fun a0 a1 a2 => G0 230 2 4 6 lt46 lt69 a0 a1 a2

theorem c431 : E m 2 4 7 → W m 230 3 4 → ¬ W m 230 2 4 → False :=
  fun a0 a1 a2 => G0 230 2 4 7 lt47 lt79 a0 a1 a2

theorem c432 : E m 3 4 5 → ¬ W m 230 3 4 → False :=
  fun a0 a1 => G0 230 3 4 5 lt45 lt59 a0 (f44 h) a1

theorem c433 : ¬ W m 272 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b24 (t := 0) (drops (r := 272) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c434 : W m 272 1 4 → ¬ W m 272 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b24 (t := 1) (drops (r := 272) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c435 : E m 2 4 5 → ¬ W m 272 3 5 → W m 272 2 4 → False :=
  fun a0 a1 a2 => G3 272 2 4 5 lt45 lt59 a0 a1 a2

theorem c436 : W m 272 2 4 → ¬ W m 272 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b24 (t := 2) (drops (r := 272) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c437 : E m 3 4 5 → W m 272 3 4 → False :=
  fun a0 a1 => G3 272 3 4 5 lt45 lt59 a0 (f45 h) a1

theorem c438 : E m 3 5 6 → W m 272 3 5 → False :=
  fun a0 a1 => G3 272 3 5 6 lt56 lt69 a0 (f46 h) a1

theorem c439 : E m 0 2 4 → ¬ W m 324 1 4 → False :=
  fun a0 a1 => G3 324 0 2 4 lt24 lt49 a0 a1 rfl

theorem c440 : ¬ W m 324 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b25 (t := 0) (drops (r := 324) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c441 : E m 1 4 6 → ¬ W m 324 2 4 → W m 324 1 4 → W m 324 1 6 → False :=
  fun a0 a1 a2 a3 => G2 324 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c442 : E m 2 3 4 → ¬ W m 324 3 4 → W m 324 2 4 → False :=
  fun a0 a1 a2 => G4 324 2 3 4 lt34 lt49 a0 a1 a2

theorem c443 : E m 3 4 5 → W m 324 3 4 → False :=
  fun a0 a1 => G3 324 3 4 5 lt45 lt59 a0 (f47 h) a1

theorem c444 : E m 0 4 5 → W m 238 1 4 → False :=
  fun a0 a1 => G0 238 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c445 : W m 238 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b18 (t := 0) (rises (r := 238) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c446 : E m 1 4 6 → W m 238 2 4 → ¬ W m 238 1 4 → False :=
  fun a0 a1 a2 => G0 238 1 4 6 lt46 lt69 a0 a1 a2

theorem c447 : E m 2 4 5 → W m 238 3 4 → ¬ W m 238 2 4 → False :=
  fun a0 a1 a2 => G0 238 2 4 5 lt45 lt59 a0 a1 a2

theorem c448 : E m 3 3 4 → ¬ W m 238 3 4 → False :=
  fun a0 a1 => G1 238 3 3 4 lt34 lt49 a0 (f48 h) a1

theorem c449 : E m 0 2 3 → ¬ W m 164 1 3 → False :=
  fun a0 a1 => G3 164 0 2 3 lt23 lt39 a0 a1 rfl

theorem c450 : E m 0 2 4 → ¬ W m 164 1 4 → False :=
  fun a0 a1 => G3 164 0 2 4 lt24 lt49 a0 a1 rfl

theorem c451 : E m 0 3 5 → ¬ W m 164 1 5 → False :=
  fun a0 a1 => G4 164 0 3 5 lt35 lt59 a0 a1 rfl

theorem c452 : E m 0 4 5 → ¬ W m 164 1 5 → False :=
  fun a0 a1 => G4 164 0 4 5 lt45 lt59 a0 a1 rfl

theorem c453 : E m 1 2 5 → ¬ W m 164 2 5 → W m 164 1 5 → False :=
  fun a0 a1 a2 => G4 164 1 2 5 lt25 lt59 a0 a1 a2

theorem c454 : E m 1 3 5 → ¬ W m 164 2 3 → W m 164 1 3 → W m 164 1 5 → False :=
  fun a0 a1 a2 a3 => G2 164 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c455 : E m 1 4 5 → ¬ W m 164 2 4 → W m 164 1 4 → W m 164 1 5 → False :=
  fun a0 a1 a2 a3 => G2 164 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c456 : E m 2 3 4 → ¬ W m 164 3 4 → W m 164 2 3 → False :=
  fun a0 a1 a2 => G3 164 2 3 4 lt34 lt49 a0 a1 a2

theorem c457 : E m 2 3 4 → ¬ W m 164 3 4 → W m 164 2 4 → False :=
  fun a0 a1 a2 => G4 164 2 3 4 lt34 lt49 a0 a1 a2

theorem c458 : W m 164 2 5 → ¬ W m 164 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → ¬ E m 2 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 2) (drops (r := 164) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c459 : E m 3 4 5 → W m 164 3 4 → False :=
  fun a0 a1 => G3 164 3 4 5 lt45 lt59 a0 (f49 h) a1

theorem c460 : E m 3 4 5 → W m 164 3 5 → False :=
  fun a0 a1 => G4 164 3 4 5 lt45 lt59 a0 (f49 h) a1

theorem c461 : E m 0 3 4 → W m 492 1 3 → False :=
  fun a0 a1 => G1 492 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c462 : E m 0 3 4 → ¬ W m 492 1 4 → False :=
  fun a0 a1 => G3 492 0 3 4 lt34 lt49 a0 a1 rfl

theorem c463 : ¬ W m 492 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b14 (t := 0) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c464 : W m 492 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b11 (t := 0) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c465 : E m 1 3 4 → W m 492 2 3 → ¬ W m 492 1 4 → False :=
  fun a0 a1 a2 => G1 492 1 3 4 lt34 lt49 a0 a1 a2

theorem c466 : W m 492 1 2 → ¬ W m 492 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b14 (t := 1) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c467 : ¬ W m 492 1 3 → W m 492 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b2 (t := 1) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c468 : W m 492 1 4 → ¬ W m 492 2 4 → False :=
  fun a0 a1 => b26 (t := 1) (drops (r := 492) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c469 : ¬ W m 492 1 4 → W m 492 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b11 (t := 1) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c470 : E m 2 2 4 → ¬ W m 492 3 2 → W m 492 2 2 → W m 492 2 4 → False :=
  fun a0 a1 a2 a3 => G2 492 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c471 : E m 2 3 4 → W m 492 3 3 → ¬ W m 492 2 4 → False :=
  fun a0 a1 a2 => G1 492 2 3 4 lt34 lt49 a0 a1 a2

theorem c472 : ¬ W m 492 2 3 → W m 492 3 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b2 (t := 2) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c473 : ¬ W m 492 2 4 → W m 492 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b11 (t := 2) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c474 : E m 3 3 4 → ¬ W m 492 3 4 → False :=
  fun a0 a1 => G1 492 3 3 4 lt34 lt49 a0 (f50 h) a1

theorem c475 : W m 492 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → False :=
  fun a0 a1 a2 => b14 (t := 3) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 (f51 h)) a1 a2

theorem c476 : ¬ W m 492 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b2 (t := 3) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 (f50 h)) a1

theorem c477 : E m 0 3 4 → W m 421 1 4 → False :=
  fun a0 a1 => G5 421 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c478 : E m 0 5 6 → W m 421 1 5 → False :=
  fun a0 a1 => G1 421 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c479 : E m 1 4 5 → W m 421 2 5 → ¬ W m 421 1 4 → ¬ W m 421 1 5 → False :=
  fun a0 a1 a2 a3 => G5 421 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c480 : E m 2 5 6 → W m 421 3 5 → ¬ W m 421 2 5 → False :=
  fun a0 a1 a2 => G0 421 2 5 6 lt56 lt69 a0 a1 a2

theorem c481 : E m 3 4 5 → ¬ W m 421 3 5 → False :=
  fun a0 a1 => G1 421 3 4 5 lt45 lt59 a0 (f52 h) a1

theorem c482 : E m 0 0 3 → ¬ W m 273 1 3 → False :=
  fun a0 a1 => G3 273 0 0 3 lt03 lt39 a0 a1 rfl

theorem c483 : E m 0 0 5 → ¬ W m 273 1 5 → False :=
  fun a0 a1 => G3 273 0 0 5 lt05 lt59 a0 a1 rfl

theorem c484 : E m 0 2 4 → ¬ W m 273 1 4 → False :=
  fun a0 a1 => G4 273 0 2 4 lt24 lt49 a0 a1 rfl

theorem c485 : E m 1 3 4 → ¬ W m 273 2 3 → W m 273 1 3 → W m 273 1 4 → False :=
  fun a0 a1 a2 a3 => G2 273 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c486 : E m 1 4 5 → ¬ W m 273 2 4 → W m 273 1 4 → W m 273 1 5 → False :=
  fun a0 a1 a2 a3 => G2 273 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c487 : E m 2 3 4 → ¬ W m 273 3 4 → W m 273 2 4 → False :=
  fun a0 a1 a2 => G4 273 2 3 4 lt34 lt49 a0 a1 a2

theorem c488 : E m 2 3 5 → ¬ W m 273 3 5 → W m 273 2 3 → False :=
  fun a0 a1 a2 => G3 273 2 3 5 lt35 lt59 a0 a1 a2

theorem c489 : E m 3 4 5 → W m 273 3 4 → False :=
  fun a0 a1 => G3 273 3 4 5 lt45 lt59 a0 (f53 h) a1

theorem c490 : E m 3 4 5 → W m 273 3 5 → False :=
  fun a0 a1 => G4 273 3 4 5 lt45 lt59 a0 (f53 h) a1

theorem c491 : E m 0 3 4 → ¬ W m 456 1 4 → False :=
  fun a0 a1 => G3 456 0 3 4 lt34 lt49 a0 a1 rfl

theorem c492 : ¬ W m 456 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → False :=
  fun a0 a1 a2 => b13 (t := 0) (drops (r := 456) (i := 3) (b := 5) (by decide) (by decide) rfl a0) a1 a2

theorem c493 : W m 456 1 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b27 (t := 0) (rises (r := 456) (i := 4) (b := 3) (by decide) (by decide) bitZero a0) a1

theorem c494 : W m 456 1 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 => b28 (t := 0) (rises (r := 456) (i := 5) (b := 3) (by decide) (by decide) bitZero a0) a1 a2

theorem c495 : E m 1 3 4 → ¬ W m 456 2 4 → W m 456 1 3 → False :=
  fun a0 a1 a2 => G3 456 1 3 4 lt34 lt49 a0 a1 a2

theorem c496 : E m 1 4 5 → W m 456 2 5 → ¬ W m 456 1 4 → ¬ W m 456 1 5 → False :=
  fun a0 a1 a2 a3 => G5 456 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c497 : W m 456 1 4 → ¬ W m 456 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b7 (t := 1) (drops (r := 456) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c498 : ¬ W m 456 1 4 → W m 456 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b27 (t := 1) (rises (r := 456) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c499 : ¬ W m 456 1 5 → W m 456 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 => b28 (t := 1) (rises (r := 456) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c500 : E m 2 4 5 → W m 456 3 5 → ¬ W m 456 2 4 → ¬ W m 456 2 5 → False :=
  fun a0 a1 a2 a3 => G5 456 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c501 : W m 456 2 4 → ¬ W m 456 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b7 (t := 2) (drops (r := 456) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c502 : ¬ W m 456 2 5 → W m 456 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b28 (t := 2) (rises (r := 456) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c503 : W m 456 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b7 (t := 3) (drops (r := 456) (i := 4) (b := 5) (by decide) (by decide) a0 (f54 h)) a1

theorem c504 : ¬ W m 456 3 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 => b28 (t := 3) (rises (r := 456) (i := 5) (b := 3) (by decide) (by decide) a0 (f55 h)) a1 a2

theorem c505 : E m 0 3 4 → W m 454 1 4 → False :=
  fun a0 a1 => G5 454 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c506 : W m 454 1 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b29 (t := 0) (rises (r := 454) (i := 5) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c507 : E m 1 4 5 → W m 454 2 5 → ¬ W m 454 1 4 → ¬ W m 454 1 5 → False :=
  fun a0 a1 a2 a3 => G5 454 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c508 : ¬ W m 454 2 5 → W m 454 3 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b29 (t := 2) (rises (r := 454) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c509 : E m 3 4 5 → ¬ W m 454 3 5 → False :=
  fun a0 a1 => G1 454 3 4 5 lt45 lt59 a0 (f56 h) a1

theorem c510 : E m 0 3 4 → W m 420 1 4 → False :=
  fun a0 a1 => G5 420 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c511 : E m 0 5 6 → W m 420 1 5 → False :=
  fun a0 a1 => G1 420 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c512 : ¬ W m 420 1 4 → W m 420 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b11 (t := 1) (rises (r := 420) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c513 : ¬ W m 420 1 5 → W m 420 2 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 1) (rises (r := 420) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c514 : E m 2 4 5 → W m 420 3 5 → ¬ W m 420 2 4 → ¬ W m 420 2 5 → False :=
  fun a0 a1 a2 a3 => G5 420 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c515 : E m 3 5 6 → ¬ W m 420 3 5 → False :=
  fun a0 a1 => G0 420 3 5 6 lt56 lt69 a0 (f57 h) a1

theorem c516 : E m 0 0 3 → ¬ W m 401 1 3 → False :=
  fun a0 a1 => G3 401 0 0 3 lt03 lt39 a0 a1 rfl

theorem c517 : E m 0 0 5 → ¬ W m 401 1 5 → False :=
  fun a0 a1 => G3 401 0 0 5 lt05 lt59 a0 a1 rfl

theorem c518 : ¬ W m 401 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b20 (t := 0) (drops (r := 401) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c519 : E m 1 3 5 → ¬ W m 401 2 5 → W m 401 1 3 → False :=
  fun a0 a1 a2 => G3 401 1 3 5 lt35 lt59 a0 a1 a2

theorem c520 : W m 401 1 4 → ¬ W m 401 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b20 (t := 1) (drops (r := 401) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c521 : W m 401 1 5 → ¬ W m 401 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b16 (t := 1) (drops (r := 401) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c522 : E m 2 4 5 → ¬ W m 401 3 4 → W m 401 2 4 → W m 401 2 5 → False :=
  fun a0 a1 a2 a3 => G2 401 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c523 : W m 401 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b20 (t := 3) (drops (r := 401) (i := 4) (b := 6) (by decide) (by decide) a0 (f58 h)) a1 a2

theorem c524 : E m 0 0 4 → ¬ W m 257 1 4 → False :=
  fun a0 a1 => G3 257 0 0 4 lt04 lt49 a0 a1 rfl

theorem c525 : E m 1 3 4 → ¬ W m 257 2 4 → W m 257 1 4 → False :=
  fun a0 a1 a2 => G4 257 1 3 4 lt34 lt49 a0 a1 a2

theorem c526 : E m 1 4 5 → ¬ W m 257 2 5 → W m 257 1 4 → False :=
  fun a0 a1 a2 => G3 257 1 4 5 lt45 lt59 a0 a1 a2

theorem c527 : E m 2 3 4 → ¬ W m 257 3 4 → W m 257 2 4 → False :=
  fun a0 a1 a2 => G4 257 2 3 4 lt34 lt49 a0 a1 a2

theorem c528 : E m 2 3 5 → ¬ W m 257 3 5 → W m 257 2 5 → False :=
  fun a0 a1 a2 => G4 257 2 3 5 lt35 lt59 a0 a1 a2

theorem c529 : E m 2 4 5 → ¬ W m 257 3 5 → W m 257 2 4 → False :=
  fun a0 a1 a2 => G3 257 2 4 5 lt45 lt59 a0 a1 a2

theorem c530 : E m 3 4 5 → W m 257 3 4 → False :=
  fun a0 a1 => G3 257 3 4 5 lt45 lt59 a0 (f59 h) a1

theorem c531 : E m 3 5 6 → W m 257 3 5 → False :=
  fun a0 a1 => G3 257 3 5 6 lt56 lt69 a0 (f60 h) a1

theorem c532 : ¬ W m 500 1 2 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b30 (t := 0) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) rfl a0) a1

theorem c533 : W m 500 1 2 → ¬ W m 500 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b30 (t := 1) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c534 : W m 500 2 2 → ¬ W m 500 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b30 (t := 2) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c535 : W m 500 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b30 (t := 3) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 (f61 h)) a1

theorem c536 : E m 0 4 6 → ¬ W m 336 1 4 → False :=
  fun a0 a1 => G2 336 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c537 : W m 336 1 4 → ¬ W m 336 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b24 (t := 1) (drops (r := 336) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c538 : E m 2 4 5 → ¬ W m 336 3 5 → W m 336 2 4 → False :=
  fun a0 a1 a2 => G3 336 2 4 5 lt45 lt59 a0 a1 a2

theorem c539 : W m 336 2 4 → ¬ W m 336 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b24 (t := 2) (drops (r := 336) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c540 : E m 3 4 5 → W m 336 3 4 → False :=
  fun a0 a1 => G3 336 3 4 5 lt45 lt59 a0 (f62 h) a1

theorem c541 : E m 3 4 5 → W m 336 3 5 → False :=
  fun a0 a1 => G4 336 3 4 5 lt45 lt59 a0 (f62 h) a1

theorem c542 : W m 494 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b18 (t := 0) (rises (r := 494) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c543 : E m 1 3 4 → W m 494 2 3 → ¬ W m 494 1 4 → False :=
  fun a0 a1 a2 => G1 494 1 3 4 lt34 lt49 a0 a1 a2

theorem c544 : ¬ W m 494 1 4 → W m 494 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b18 (t := 1) (rises (r := 494) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c545 : E m 2 2 3 → W m 494 3 2 → ¬ W m 494 2 3 → False :=
  fun a0 a1 a2 => G1 494 2 2 3 lt23 lt39 a0 a1 a2

theorem c546 : E m 2 2 4 → W m 494 3 2 → ¬ W m 494 2 4 → False :=
  fun a0 a1 a2 => G1 494 2 2 4 lt24 lt49 a0 a1 a2

theorem c547 : E m 2 3 4 → W m 494 3 3 → ¬ W m 494 2 4 → False :=
  fun a0 a1 a2 => G1 494 2 3 4 lt34 lt49 a0 a1 a2

theorem c548 : ¬ W m 494 2 3 → W m 494 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b19 (t := 2) (rises (r := 494) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c549 : E m 3 2 3 → ¬ W m 494 3 3 → False :=
  fun a0 a1 => G1 494 3 2 3 lt23 lt39 a0 (f63 h) a1

theorem c550 : ¬ W m 494 3 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b31 (t := 3) (rises (r := 494) (i := 2) (b := 1) (by decide) (by decide) a0 (f63 h)) a1

theorem c551 : E m 0 2 5 → ¬ W m 404 1 5 → False :=
  fun a0 a1 => G3 404 0 2 5 lt25 lt59 a0 a1 rfl

theorem c552 : ¬ W m 404 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → False :=
  fun a0 a1 a2 a3 a4 => b23 (t := 0) (drops (r := 404) (i := 2) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c553 : ¬ W m 404 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b20 (t := 0) (drops (r := 404) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c554 : E m 1 2 5 → ¬ W m 404 2 5 → W m 404 1 2 → False :=
  fun a0 a1 a2 => G3 404 1 2 5 lt25 lt59 a0 a1 a2

theorem c555 : W m 404 1 4 → ¬ W m 404 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b20 (t := 1) (drops (r := 404) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c556 : W m 404 1 5 → ¬ W m 404 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b16 (t := 1) (drops (r := 404) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c557 : E m 2 4 5 → ¬ W m 404 3 4 → W m 404 2 4 → W m 404 2 5 → False :=
  fun a0 a1 a2 a3 => G2 404 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c558 : W m 404 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b20 (t := 3) (drops (r := 404) (i := 4) (b := 6) (by decide) (by decide) a0 (f64 h)) a1 a2

theorem c559 : E m 0 4 5 → W m 471 1 4 → False :=
  fun a0 a1 => G1 471 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c560 : W m 471 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b5 (t := 0) (rises (r := 471) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c561 : E m 1 3 4 → W m 471 2 4 → ¬ W m 471 1 3 → ¬ W m 471 1 4 → False :=
  fun a0 a1 a2 a3 => G5 471 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c562 : E m 2 2 4 → W m 471 3 2 → ¬ W m 471 2 4 → False :=
  fun a0 a1 a2 => G1 471 2 2 4 lt24 lt49 a0 a1 a2

theorem c563 : E m 3 2 3 → ¬ W m 471 3 2 → False :=
  fun a0 a1 => G0 471 3 2 3 lt23 lt39 a0 (f65 h) a1

theorem c564 : ¬ W m 488 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b15 (t := 0) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c565 : W m 488 1 3 → ¬ W m 488 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b15 (t := 1) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c566 : W m 488 2 3 → ¬ W m 488 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b15 (t := 2) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c567 : W m 488 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b15 (t := 3) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 (f66 h)) a1

theorem c568 : E m 0 3 4 → ¬ W m 472 1 3 → False :=
  fun a0 a1 => G2 472 0 3 4 lt34 lt49 a0 a1 rfl rfl

theorem c569 : E m 0 4 5 → W m 472 1 4 → False :=
  fun a0 a1 => G1 472 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c570 : ¬ W m 472 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b7 (t := 0) (drops (r := 472) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c571 : W m 472 1 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 => b28 (t := 0) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) bitZero a0) a1 a2

theorem c572 : E m 1 4 5 → W m 472 2 4 → ¬ W m 472 1 4 → False :=
  fun a0 a1 a2 => G0 472 1 4 5 lt45 lt59 a0 a1 a2

theorem c573 : E m 1 4 5 → W m 472 2 4 → ¬ W m 472 1 5 → False :=
  fun a0 a1 a2 => G1 472 1 4 5 lt45 lt59 a0 a1 a2

theorem c574 : W m 472 1 3 → ¬ W m 472 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b13 (t := 1) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c575 : W m 472 1 4 → ¬ W m 472 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b7 (t := 1) (drops (r := 472) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c576 : ¬ W m 472 1 4 → W m 472 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b27 (t := 1) (rises (r := 472) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c577 : ¬ W m 472 1 5 → W m 472 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 => b28 (t := 1) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c578 : E m 2 3 4 → ¬ W m 472 3 3 → W m 472 2 3 → W m 472 2 4 → False :=
  fun a0 a1 a2 a3 => G2 472 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c579 : E m 2 4 5 → W m 472 3 4 → ¬ W m 472 2 4 → False :=
  fun a0 a1 a2 => G0 472 2 4 5 lt45 lt59 a0 a1 a2

theorem c580 : W m 472 2 3 → ¬ W m 472 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b13 (t := 2) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c581 : ¬ W m 472 2 4 → W m 472 3 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b27 (t := 2) (rises (r := 472) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c582 : ¬ W m 472 2 5 → W m 472 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b28 (t := 2) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c583 : E m 3 4 5 → ¬ W m 472 3 4 → False :=
  fun a0 a1 => G0 472 3 4 5 lt45 lt59 a0 (f67 h) a1

theorem c584 : E m 3 4 5 → ¬ W m 472 3 5 → False :=
  fun a0 a1 => G1 472 3 4 5 lt45 lt59 a0 (f67 h) a1

theorem c585 : W m 472 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b13 (t := 3) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) a0 (f68 h)) a1 a2

theorem c586 : ¬ W m 472 3 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b27 (t := 3) (rises (r := 472) (i := 4) (b := 3) (by decide) (by decide) a0 (f67 h)) a1

theorem c587 : E m 0 4 5 → ¬ W m 432 1 4 → False :=
  fun a0 a1 => G2 432 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c588 : E m 0 4 5 → ¬ W m 432 1 5 → False :=
  fun a0 a1 => G3 432 0 4 5 lt45 lt59 a0 a1 rfl

theorem c589 : E m 0 4 6 → W m 432 1 4 → False :=
  fun a0 a1 => G1 432 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c590 : E m 0 5 6 → W m 432 1 5 → False :=
  fun a0 a1 => G1 432 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c591 : E m 0 5 6 → ¬ W m 432 1 6 → False :=
  fun a0 a1 => G3 432 0 5 6 lt56 lt69 a0 a1 rfl

theorem c592 : ¬ W m 432 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b20 (t := 0) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c593 : ¬ W m 432 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b16 (t := 0) (drops (r := 432) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c594 : W m 432 1 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 => b32 (t := 0) (rises (r := 432) (i := 6) (b := 4) (by decide) (by decide) bitZero a0) a1 a2

theorem c595 : E m 1 4 5 → ¬ W m 432 2 4 → W m 432 1 4 → W m 432 1 5 → False :=
  fun a0 a1 a2 a3 => G2 432 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c596 : E m 1 4 5 → ¬ W m 432 2 5 → W m 432 1 4 → False :=
  fun a0 a1 a2 => G3 432 1 4 5 lt45 lt59 a0 a1 a2

theorem c597 : E m 1 4 6 → ¬ W m 432 2 6 → W m 432 1 4 → False :=
  fun a0 a1 a2 => G3 432 1 4 6 lt46 lt69 a0 a1 a2

theorem c598 : E m 1 5 6 → W m 432 2 5 → ¬ W m 432 1 6 → False :=
  fun a0 a1 a2 => G1 432 1 5 6 lt56 lt69 a0 a1 a2

theorem c599 : E m 1 5 6 → ¬ W m 432 2 6 → W m 432 1 5 → False :=
  fun a0 a1 a2 => G3 432 1 5 6 lt56 lt69 a0 a1 a2

theorem c600 : W m 432 1 4 → ¬ W m 432 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b20 (t := 1) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c601 : ¬ W m 432 1 4 → W m 432 2 4 → False :=
  fun a0 a1 => b33 (t := 1) (rises (r := 432) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c602 : W m 432 1 5 → ¬ W m 432 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b16 (t := 1) (drops (r := 432) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c603 : ¬ W m 432 1 5 → W m 432 2 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b8 (t := 1) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c604 : W m 432 1 6 → ¬ W m 432 2 6 → False :=
  fun a0 a1 => b34 (t := 1) (drops (r := 432) (i := 6) (b := 6) (by decide) (by decide) a0 a1)

theorem c605 : ¬ W m 432 1 6 → W m 432 2 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 => b32 (t := 1) (rises (r := 432) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c606 : E m 2 4 5 → ¬ W m 432 3 4 → W m 432 2 4 → W m 432 2 5 → False :=
  fun a0 a1 a2 a3 => G2 432 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c607 : E m 2 4 5 → ¬ W m 432 3 5 → W m 432 2 4 → False :=
  fun a0 a1 a2 => G3 432 2 4 5 lt45 lt59 a0 a1 a2

theorem c608 : E m 2 4 5 → W m 432 3 5 → ¬ W m 432 2 4 → ¬ W m 432 2 5 → False :=
  fun a0 a1 a2 a3 => G5 432 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c609 : E m 2 4 6 → W m 432 3 4 → ¬ W m 432 2 6 → False :=
  fun a0 a1 a2 => G1 432 2 4 6 lt46 lt69 a0 a1 a2

theorem c610 : E m 2 4 6 → ¬ W m 432 3 4 → W m 432 2 4 → W m 432 2 6 → False :=
  fun a0 a1 a2 a3 => G2 432 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c611 : E m 2 5 6 → W m 432 3 5 → ¬ W m 432 2 6 → False :=
  fun a0 a1 a2 => G1 432 2 5 6 lt56 lt69 a0 a1 a2

theorem c612 : W m 432 2 4 → ¬ W m 432 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b20 (t := 2) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c613 : ¬ W m 432 2 4 → W m 432 3 4 → False :=
  fun a0 a1 => b33 (t := 2) (rises (r := 432) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c614 : W m 432 2 5 → ¬ W m 432 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b16 (t := 2) (drops (r := 432) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c615 : ¬ W m 432 2 5 → W m 432 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b8 (t := 2) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c616 : W m 432 2 6 → ¬ W m 432 3 6 → False :=
  fun a0 a1 => b34 (t := 2) (drops (r := 432) (i := 6) (b := 6) (by decide) (by decide) a0 a1)

theorem c617 : ¬ W m 432 2 6 → W m 432 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 => b32 (t := 2) (rises (r := 432) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c618 : E m 3 4 5 → W m 432 3 4 → W m 432 3 5 → False :=
  fun a0 a1 a2 => G2 432 3 4 5 lt45 lt59 a0 (f69 h) a1 a2

theorem c619 : E m 3 4 5 → ¬ W m 432 3 4 → ¬ W m 432 3 5 → False :=
  fun a0 a1 a2 => G5 432 3 4 5 lt45 lt59 a0 (f70 h) a1 a2

theorem c620 : E m 3 4 6 → W m 432 3 4 → W m 432 3 6 → False :=
  fun a0 a1 a2 => G2 432 3 4 6 lt46 lt69 a0 (f69 h) a1 a2

theorem c621 : E m 3 5 6 → ¬ W m 432 3 5 → False :=
  fun a0 a1 => G0 432 3 5 6 lt56 lt69 a0 (f70 h) a1

theorem c622 : E m 3 5 6 → ¬ W m 432 3 6 → False :=
  fun a0 a1 => G1 432 3 5 6 lt56 lt69 a0 (f70 h) a1

theorem c623 : W m 432 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b20 (t := 3) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 (f69 h)) a1 a2

theorem c624 : ¬ W m 432 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b8 (t := 3) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 (f70 h)) a1

theorem c625 : W m 432 3 4 → W m 432 3 5 → W m 432 3 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c618 h · a0 a1)
    have u1 := (c620 h · a0 a2)
    exact c623 h a0 u0 u1

theorem c626 : W m 432 2 4 → W m 432 2 5 → W m 432 2 6 → ¬ W m 432 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c606 h · a3 a0 a1)
    have u1 := (c610 h · a3 a0 a2)
    exact c612 h a0 a3 u0 u1

theorem c627 : E m 2 3 4 → ¬ W m 486 2 4 → ¬ W m 495 2 4 → ¬ W m 493 2 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c256 h a0 · a3)
    have u1 := (c321 h a0 · a2)
    have u2 := (c343 h a0 · a1)
    have u3 := (c257 h · u0)
    have u4 := (c323 h · u1)
    exact c344 h u2 u4 u3

theorem c628 : E m 0 4 6 → ¬ W m 464 2 4 → False :=
  by
    intro a0 a1
    have u0 := (c6 h · a0)
    have u1 := (c8 h · a0)
    have u2 := (c12 h · a0)
    have u3 := (c14 h · a0)
    have u4 := (c16 h · a0)
    have u5 := yes (c564 h · u3)
    have u6 := (c464 h · u2 u3)
    have u7 := (c253 h · u0 u1 u2 u3)
    have u8 := (c316 h · u0 u1 u2 u3)
    have u9 := (c341 h · u1 u2 u3)
    have u10 := (c542 h · u1 u2 u3)
    have u11 := yes (c183 h · u4)
    have u12 := yes (c186 h u11 a1 ·)
    have u13 := (c28 h · u12)
    have u14 := (c31 h · u12)
    have u15 := (c35 h · u12)
    have u16 := (c38 h · u12)
    have u17 := yes (c565 h u5 · u16)
    have u18 := (c469 h u6 · u15 u16)
    have u19 := (c255 h u7 · u13 u14 u15 u16)
    have u20 := (c318 h u8 · u13 u14 u15 u16)
    have u21 := (c342 h u9 · u14 u15 u16)
    have u22 := (c544 h u10 · u14 u15 u16)
    have u23 := (c627 h · u21 u20 u19)
    have u24 := yes (c566 h u17 · u23)
    have u25 := yes (c567 h u24 ·)
    have u26 := yes (c474 h u25 ·)
    have u27 := yes (c473 h u18 u26 · u23)
    have u28 := (c320 h u27 · u20)
    have u29 := (c546 h u27 · u22)
    have u30 := (c322 h · u28)
    exact c550 h u29 u30

theorem c629 : E m 2 2 4 → W m 400 2 5 → ¬ W m 472 2 4 → ¬ W m 477 2 4 → E m 1 4 5 → ¬ W m 456 1 5 → ¬ W m 461 1 5 → ¬ W m 455 1 5 → ¬ W m 204 1 5 → W m 228 1 5 → W m 232 1 5 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
    have u0 := (c59 h a0 ·)
    have u1 := (c62 h a0 ·)
    have u2 := (c63 h a0 ·)
    have u3 := (c236 h a0 · a3)
    have u4 := (c581 h a2 · u0)
    have u5 := (c240 h · u3)
    have u6 := yes (c586 h u4 ·)
    have u7 := (c83 h u6 ·)
    have u8 := yes (c167 h u6 ·)
    have u9 := (c182 h u6 ·)
    have u10 := yes (c193 h u6 ·)
    have u11 := (c311 h u6 ·)
    have u12 := yes (c504 h · u7 a13)
    have u13 := yes (c328 h · u5 u7 a13)
    have u14 := (c181 h · u9 a11 a12 u1 u2)
    have u15 := (c310 h a0 u11 ·)
    have u16 := (c180 h a4 u14 · a10)
    have u17 := (c309 h a4 u15 · a9)
    have u18 := (c178 h · u16)
    have u19 := (c307 h · u17)
    have u20 := (c493 h · u18)
    have u21 := (c325 h · u19 u18)
    have u22 := (c496 h a4 · u20 a5)
    have u23 := (c326 h a4 · u21 a8)
    have u24 := yes (c502 h u22 u12 · a11)
    have u25 := (c327 h · u13 u23)
    have u26 := yes (c164 h u24 u8 ·)
    have u27 := yes (c192 h u24 u10 ·)
    have u28 := yes (c358 h a1 · u25)
    have u29 := yes (c161 h a4 u26 · a7)
    have u30 := yes (c191 h a4 u27 · a6)
    have u31 := yes (c361 h u28 ·)
    have u32 := (c189 h · u30)
    have u33 := (c531 h u31 ·)
    have u34 := yes (c159 h u29 · u32 u19 u18)
    have u35 := (c528 h u24 u33 ·)
    have u36 := yes (c524 h u34 ·)
    exact c526 h a4 u35 u36

theorem c630 : ¬ E m 2 3 4 → ¬ E m 2 2 4 → ¬ W m 472 2 4 → ¬ W m 476 2 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c581 h a2 · a0)
    have u1 := (c248 h a3 · a1 a0)
    have u2 := yes (c586 h u0 ·)
    exact c249 h u2 u1

theorem c631 : E m 0 5 6 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → W m 432 2 5 → ¬ E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c188 h · a4)
    have u1 := (c187 h · u0 a1)
    have u2 := (c628 h · u1)
    have u3 := (c17 h · a0)
    have u4 := (c18 h · a0)
    have u5 := (c20 h · a0)
    have u6 := (c22 h · a0)
    have u7 := (c23 h · a0)
    have u8 := yes (c179 h a0 ·)
    have u9 := yes (c308 h a0 ·)
    have u10 := (c324 h a0 ·)
    have u11 := (c590 h a0 ·)
    have u12 := (c242 h · u5 u6 u7)
    have u13 := (c160 h · u3 u4 u5 u6 u7)
    have u14 := (c190 h · u3 u4 u5 u6 u7)
    have u15 := (c233 h · u3 u4 u5 u6 u7)
    have u16 := (c494 h · u6 u7)
    have u17 := (c571 h · u6 u7)
    have u18 := yes (c352 h · u7 u2)
    have u19 := yes (c603 h u11 a3 ·)
    have u20 := (c244 h u19 · u12)
    have u21 := (c235 h u19 · u15)
    have u22 := (c573 h u19 · u17)
    have u23 := yes (c353 h u19 · u18)
    have u24 := (c629 h · u23 u22 u21 u19 u16 u14 u13 u10 u9 u8 a1 a2 a4)
    have u25 := yes (c630 h · u24 u22 u20)
    have u26 := (c246 h u25 · u20)
    have u27 := (c237 h u25 · u21)
    have u28 := yes (c250 h u26 ·)
    exact c239 h u28 u27

theorem c632 : ¬ E m 2 4 5 → ¬ E m 2 4 6 → W m 432 2 5 → W m 432 2 6 → ¬ E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c503 h · a4)
    have u1 := (c402 h · a4)
    have u2 := (c340 h · a4)
    have u3 := (c188 h · a4)
    have u4 := (c187 h · u3 a0)
    have u5 := (c339 h · u2 a0)
    have u6 := (c401 h · u1 a0)
    have u7 := (c501 h · u0 a0)
    have u8 := (c628 h · u4)
    have u9 := (c631 h · a0 a1 a2 a4)
    have u10 := (c594 h · u8 u9)
    have u11 := (c598 h · a2 u10)
    have u12 := yes (c605 h u10 a3 · u11)
    have u13 := (c29 h · u12)
    have u14 := (c32 h · u12)
    have u15 := (c36 h · u12)
    have u16 := (c39 h · u12)
    have u17 := (c41 h · u12)
    have u18 := (c186 h · u4 u17)
    have u19 := (c338 h · u5 u17)
    have u20 := (c400 h · u6 u17)
    have u21 := (c497 h · u7 u17)
    have u22 := yes (c183 h u18 ·)
    have u23 := (c337 h · u19)
    have u24 := (c397 h · u20)
    have u25 := (c491 h · u21)
    have u26 := (c7 h · u22)
    have u27 := (c241 h u22 ·)
    have u28 := (c569 h u22 ·)
    have u29 := (c253 h · u23 u26 u24 u25)
    have u30 := (c316 h · u23 u26 u24 u25)
    have u31 := (c341 h · u26 u24 u25)
    have u32 := (c542 h · u26 u24 u25)
    have u33 := (c245 h u27 · u15 u16)
    have u34 := (c576 h u28 · u16)
    have u35 := (c255 h u29 · u13 u14 u15 u16)
    have u36 := (c318 h u30 · u13 u14 u15 u16)
    have u37 := (c342 h u31 · u14 u15 u16)
    have u38 := (c544 h u32 · u14 u15 u16)
    have u39 := (c627 h · u37 u36 u35)
    have u40 := yes (c630 h u39 · u34 u33)
    have u41 := (c320 h u40 · u36)
    have u42 := (c546 h u40 · u38)
    have u43 := (c322 h · u41)
    exact c550 h u42 u43

theorem c633 : ¬ W m 472 2 4 → ¬ E m 1 4 5 → E m 2 4 5 → ¬ W m 432 2 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c575 h · a0 a1)
    have u1 := (c579 h a2 · a0)
    have u2 := yes (c570 h u0 ·)
    have u3 := yes (c586 h u1 ·)
    have u4 := (c444 h u2 ·)
    have u5 := yes (c587 h u2 ·)
    have u6 := yes (c448 h u3 ·)
    have u7 := yes (c600 h u5 a3 a1 ·)
    have u8 := yes (c447 h a2 u6 ·)
    exact c446 h u7 u8 u4

theorem c634 : E m 0 4 5 → W m 472 2 4 → ¬ E m 1 4 5 → ¬ W m 432 2 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c569 h a0 ·)
    have u1 := yes (c587 h a0 ·)
    have u2 := yes (c576 h u0 a1 ·)
    have u3 := yes (c600 h u1 a3 a2 ·)
    exact c39 h u2 u3

theorem c635 : E m 3 3 4 → E m 1 4 6 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c39 h · a1)
    have u1 := (c36 h · a1)
    have u2 := (c32 h · a1)
    have u3 := (c29 h · a1)
    have u4 := (c64 h · a2)
    have u5 := (c60 h · a2)
    have u6 := (c57 h · a2)
    have u7 := (c55 h · a2)
    have u8 := yes (c132 h a0 ·)
    have u9 := yes (c416 h a0 ·)
    have u10 := yes (c448 h a0 ·)
    have u11 := yes (c131 h · u8 u7 u6 u5 u4)
    have u12 := yes (c415 h · u9 u7 u6 u5 u4)
    have u13 := yes (c447 h a2 u10 ·)
    have u14 := yes (c130 h · u11 u3 u2 u1 u0)
    have u15 := yes (c414 h · u12 u3 u2 u1 u0)
    have u16 := yes (c446 h a1 u13 ·)
    have u17 := (c125 h · u14)
    have u18 := (c127 h · u14)
    have u19 := (c410 h · u15)
    exact c445 h u16 u17 u19 u18

theorem c636 : E m 1 4 6 → E m 2 4 5 → False :=
  by
    intro a0 a1
    have u0 := (c64 h · a1)
    have u1 := (c60 h · a1)
    have u2 := (c57 h · a1)
    have u3 := (c55 h · a1)
    have u4 := (c29 h · a0)
    have u5 := (c32 h · a0)
    have u6 := (c36 h · a0)
    have u7 := (c39 h · a0)
    have u8 := (c635 h · a0 a1)
    have u9 := (c567 h · u8)
    have u10 := (c566 h · u9 u0)
    have u11 := (c565 h · u10 u7)
    have u12 := yes (c564 h u11 ·)
    have u13 := (c285 h u12 ·)
    have u14 := (c403 h u12 ·)
    have u15 := (c294 h u13 · u6 u7)
    have u16 := (c404 h u14 · u4 u5 u6 u7)
    have u17 := (c298 h u15 · u1 u0)
    have u18 := (c406 h u16 · u3 u2 u1 u0)
    have u19 := yes (c301 h u17 · u8)
    exact c408 h u19 u18

theorem c637 : ¬ E m 1 3 4 → E m 0 4 6 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c14 h · a1)
    have u1 := yes (c564 h · u0)
    have u2 := (c6 h · a1)
    have u3 := (c8 h · a1)
    have u4 := (c12 h · a1)
    have u5 := (c128 h · u2 u3 u4 u0)
    have u6 := (c464 h · u4 u0)
    have u7 := (c412 h · u2 u3 u4 u0)
    have u8 := yes (c279 h a1 ·)
    have u9 := (c64 h · a2)
    have u10 := (c60 h · a2)
    have u11 := (c57 h · a2)
    have u12 := (c55 h · a2)
    have u13 := yes (c565 h u1 · a0)
    have u14 := yes (c566 h u13 · u9)
    have u15 := yes (c567 h u14 ·)
    have u16 := (c82 h · u15)
    have u17 := yes (c132 h u15 ·)
    have u18 := (c282 h u15 ·)
    have u19 := yes (c416 h u15 ·)
    have u20 := yes (c474 h u15 ·)
    have u21 := (c535 h · u16)
    have u22 := yes (c131 h · u17 u12 u11 u10 u9)
    have u23 := yes (c415 h · u19 u12 u11 u10 u9)
    have u24 := yes (c473 h · u20 u10 u9)
    have u25 := yes (c469 h u6 u24 · a0)
    have u26 := (c25 h · u25)
    have u27 := yes (c129 h u25 u22 · u5)
    have u28 := yes (c413 h u25 u23 · u7)
    have u29 := (c126 h · u27)
    have u30 := (c409 h · u28)
    have u31 := yes (c532 h · u29)
    have u32 := yes (c411 h u28 · u30)
    have u33 := yes (c533 h u31 · u26)
    have u34 := yes (c278 h u32 ·)
    have u35 := yes (c534 h u33 u21 ·)
    have u36 := yes (c280 h u25 · u34 u8)
    exact c281 h u35 u18 u36

theorem c638 : E m 2 2 3 → ¬ W m 494 2 3 → ¬ W m 495 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c319 h a0 · a2)
    have u1 := (c545 h a0 · a1)
    have u2 := (c322 h · u0)
    exact c550 h u1 u2

theorem c639 : ¬ E m 1 4 5 → E m 2 4 5 → ¬ W m 432 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c636 h · a1)
    have u1 := (c78 h · a1)
    have u2 := (c64 h · a1)
    have u3 := (c60 h · a1)
    have u4 := yes (c633 h · a0 a1 a2)
    have u5 := (c634 h · u4 a0 a2)
    have u6 := yes (c262 h · u5)
    have u7 := (c600 h · a2 a0 u0)
    have u8 := yes (c592 h u7 u5 ·)
    have u9 := (c6 h · u8)
    have u10 := (c8 h · u8)
    have u11 := (c12 h · u8)
    have u12 := (c14 h · u8)
    have u13 := (c316 h · u9 u10 u11 u12)
    have u14 := (c542 h · u10 u11 u12)
    have u15 := (c464 h · u11 u12)
    have u16 := yes (c637 h · u8 a1)
    have u17 := (c26 h · u16)
    have u18 := (c34 h · u16)
    have u19 := (c317 h u16 · u13)
    have u20 := (c465 h u16 · u15)
    have u21 := (c543 h u16 · u14)
    have u22 := (c638 h · u21 u19)
    have u23 := (c472 h u20 · u22)
    have u24 := yes (c476 h u23 ·)
    have u25 := (c270 h u24 ·)
    have u26 := (c299 h u24 ·)
    have u27 := (c267 h · u25 u2 u1)
    have u28 := (c296 h · u26 u22 u3)
    have u29 := (c263 h u16 u27 · u6)
    have u30 := (c291 h · u28 u17 u18)
    have u31 := (c258 h · u29)
    exact c286 h u30 u31 u11

theorem c640 : E m 2 4 5 → ¬ W m 432 2 4 → W m 432 2 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c60 h · a0)
    have u1 := (c64 h · a0)
    have u2 := (c636 h · a0)
    have u3 := yes (c639 h · a0 a1)
    have u4 := (c38 h · u3)
    have u5 := (c48 h u3 ·)
    have u6 := (c637 h u4 · a0)
    have u7 := yes (c605 h · a2 u2 u5)
    have u8 := yes (c594 h u7 u6 ·)
    have u9 := (c20 h · u8)
    have u10 := (c22 h · u8)
    have u11 := (c23 h · u8)
    have u12 := (c571 h · u10 u11)
    have u13 := (c242 h · u9 u10 u11)
    have u14 := (c573 h u3 · u12)
    have u15 := (c244 h u3 · u13)
    exact c630 h u1 u0 u14 u15

theorem c641 : ¬ E m 0 4 5 → ¬ E m 2 3 4 → ¬ E m 2 2 4 → ¬ W m 464 2 4 → ¬ W m 432 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c628 h · a3)
    have u1 := yes (c183 h · a0)
    have u2 := yes (c592 h · a0 u0)
    have u3 := yes (c186 h u1 a3 ·)
    have u4 := (c595 h u3 a4 u2 ·)
    have u5 := yes (c593 h u4 ·)
    have u6 := (c20 h · u5)
    have u7 := (c22 h · u5)
    have u8 := (c571 h · u7 a0)
    have u9 := (c242 h · u6 u7 a0)
    have u10 := (c573 h u3 · u8)
    have u11 := (c244 h u3 · u9)
    exact c630 h a1 a2 u10 u11

theorem c642 : W m 432 2 5 → W m 432 2 6 → ¬ E m 3 4 5 → ¬ W m 432 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c503 h · a2)
    have u1 := (c188 h · a2)
    have u2 := (c626 h · a0 a1 a3)
    have u3 := (c640 h · u2 a1)
    have u4 := (c187 h · u1 u3)
    have u5 := (c501 h · u0 u3)
    have u6 := yes (c632 h u3 · a0 a1 a2)
    have u7 := (c61 h · u6)
    have u8 := (c65 h · u6)
    have u9 := yes (c641 h · u8 u7 u4 u2)
    have u10 := (c13 h · u9)
    have u11 := (c21 h · u9)
    have u12 := (c241 h u9 ·)
    have u13 := yes (c587 h u9 ·)
    have u14 := yes (c588 h u9 ·)
    have u15 := yes (c492 h · u10 u11)
    have u16 := (c595 h · u2 u13 u14)
    have u17 := yes (c600 h u13 u2 u16 ·)
    have u18 := (c36 h · u17)
    have u19 := (c495 h · u5 u15)
    have u20 := (c634 h u9 · u16 u2)
    have u21 := (c245 h u12 · u18 u19)
    exact c630 h u8 u7 u20 u21

theorem c643 : E m 0 4 5 → ¬ E m 1 4 5 → E m 2 4 5 → ¬ W m 432 2 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c64 h · a2)
    have u1 := (c13 h · a0)
    have u2 := (c107 h a0 ·)
    have u3 := (c108 h a0 ·)
    have u4 := (c158 h a0 ·)
    have u5 := (c241 h a0 ·)
    have u6 := (c375 h a0 ·)
    have u7 := yes (c588 h a0 ·)
    have u8 := yes (c564 h · u1)
    have u9 := yes (c602 h u7 a3 ·)
    have u10 := (c42 h · u9)
    have u11 := (c43 h · u9)
    have u12 := (c44 h · u9)
    have u13 := (c45 h · u9)
    have u14 := (c163 h u4 · u10 u11 u12 u13 a1)
    have u15 := (c116 h u3 · u10 u11 u12 u13 a1)
    have u16 := (c386 h u6 · u12 u13 a1)
    have u17 := (c166 h a2 · u14)
    have u18 := (c119 h a2 · u15)
    have u19 := (c388 h a2 · u16)
    have u20 := (c168 h · u17)
    have u21 := yes (c396 h u19 · u20)
    have u22 := (c567 h · u20)
    have u23 := (c81 h · u21)
    have u24 := yes (c122 h u21 · u18)
    have u25 := (c566 h · u22 u0)
    have u26 := yes (c250 h · u23)
    have u27 := yes (c565 h u8 u25 ·)
    have u28 := (c111 h u27 · u2)
    have u29 := (c243 h u27 · u5)
    have u30 := (c117 h · u24 u28)
    exact c247 h u29 u26 u30

theorem c644 : E m 1 3 4 → ¬ W m 257 2 4 → ¬ W m 272 2 4 → ¬ W m 68 2 4 → ¬ E m 0 4 5 → ¬ E m 1 4 5 → ¬ E m 0 4 6 → ¬ E m 1 4 6 → ¬ E m 2 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c26 h · a0)
    have u1 := (c34 h · a0)
    have u2 := (c40 h a0 ·)
    have u3 := (c212 h a0 a3 ·)
    have u4 := (c525 h a0 a1 ·)
    have u5 := (c211 h a0 a3 ·)
    have u6 := (c434 h · a2 a5 a7 u2)
    have u7 := (c208 h · u3)
    have u8 := (c524 h · u4)
    have u9 := (c207 h · u5)
    have u10 := yes (c433 h u6 a4 a6 ·)
    have u11 := yes (c286 h · u9 u7)
    have u12 := (c9 h · u10)
    have u13 := (c15 h · u10)
    have u14 := yes (c291 h u11 · u0 u1)
    have u15 := (c316 h · u8 u12 u7 u13)
    have u16 := (c542 h · u12 u7 u13)
    have u17 := (c464 h · u7 u13)
    have u18 := (c317 h a0 · u15)
    have u19 := (c543 h a0 · u16)
    have u20 := (c465 h a0 · u17)
    have u21 := (c638 h · u19 u18)
    have u22 := (c472 h u20 · u21)
    have u23 := yes (c296 h u14 · u21 a8)
    have u24 := yes (c476 h u22 ·)
    exact c299 h u24 u23

theorem c645 : ¬ E m 0 3 4 → E m 1 5 6 → ¬ E m 1 3 4 → W m 456 3 5 → ¬ E m 0 4 5 → ¬ E m 1 4 5 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c45 h · a1)
    have u1 := (c44 h · a1)
    have u2 := (c43 h · a1)
    have u3 := (c42 h · a1)
    have u4 := (c64 h · a6)
    have u5 := (c493 h · a0)
    have u6 := yes (c564 h · a0)
    have u7 := (c498 h u5 · a2)
    have u8 := yes (c565 h u6 · a2)
    have u9 := yes (c500 h a6 a3 u7 ·)
    have u10 := yes (c566 h u8 · u4)
    have u11 := yes (c499 h · u9 u0 a5)
    have u12 := yes (c567 h u10 ·)
    have u13 := yes (c494 h u11 · a4)
    have u14 := yes (c156 h u12 ·)
    have u15 := (c148 h u13 ·)
    have u16 := yes (c154 h a6 u14 ·)
    exact c153 h u15 u16 u3 u2 u1 u0 a5

theorem c646 : E m 1 5 6 → W m 456 3 5 → ¬ E m 0 4 5 → ¬ E m 1 4 5 → ¬ E m 0 4 6 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c60 h · a5)
    have u1 := (c636 h · a5)
    have u2 := yes (c352 h · a2 a4)
    have u3 := yes (c354 h u2 · a3 u1)
    have u4 := yes (c356 h a5 · u3)
    have u5 := yes (c361 h u4 ·)
    have u6 := (c218 h u5 ·)
    have u7 := (c215 h a5 u6 ·)
    have u8 := (c438 h u5 ·)
    have u9 := (c435 h a5 u8 ·)
    have u10 := (c531 h u5 ·)
    have u11 := (c529 h a5 u10 ·)
    have u12 := (c644 h · u11 u9 u7 a2 a3 a4 u1 u0)
    have u13 := (c90 h · u5)
    have u14 := (c78 h · a5)
    have u15 := (c64 h · a5)
    have u16 := (c45 h · a0)
    have u17 := yes (c645 h · a0 u12 a1 a2 a3 a5)
    have u18 := (c15 h u17 ·)
    have u19 := (c157 h u17 ·)
    have u20 := yes (c568 h u17 ·)
    have u21 := yes (c433 h · a2 a4 u18)
    have u22 := yes (c574 h u20 · u12 u16)
    have u23 := yes (c434 h u21 u9 a3 u1 ·)
    have u24 := yes (c580 h u22 · u15 u14)
    have u25 := (c30 h · u23)
    have u26 := (c33 h · u23)
    have u27 := (c37 h · u23)
    have u28 := yes (c585 h u24 · u13)
    have u29 := (c162 h u19 · u25 u26 u27 u12)
    have u30 := yes (c168 h u28 ·)
    exact c165 h a5 u30 u29

theorem c647 : E m 0 3 4 → ¬ W m 420 1 5 → ¬ W m 198 1 5 → ¬ E m 0 2 6 → ¬ E m 0 2 5 → ¬ W m 404 2 5 → ¬ E m 0 4 5 → ¬ E m 1 4 5 → ¬ E m 0 4 6 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c60 h · a9)
    have u1 := (c636 h · a9)
    have u2 := yes (c352 h · a6 a8)
    have u3 := yes (c354 h u2 · a7 u1)
    have u4 := yes (c356 h a9 · u3)
    have u5 := yes (c361 h u4 ·)
    have u6 := (c218 h u5 ·)
    have u7 := (c215 h a9 u6 ·)
    have u8 := (c438 h u5 ·)
    have u9 := (c435 h a9 u8 ·)
    have u10 := (c531 h u5 ·)
    have u11 := (c529 h a9 u10 ·)
    have u12 := (c644 h · u11 u9 u7 a6 a7 a8 u1 u0)
    have u13 := yes (c515 h u5 ·)
    have u14 := yes (c231 h u5 ·)
    have u15 := (c3 h · a0)
    have u16 := (c10 h · a0)
    have u17 := (c15 h a0 ·)
    have u18 := (c225 h a0 ·)
    have u19 := (c226 h a0 ·)
    have u20 := (c510 h a0 ·)
    have u21 := yes (c552 h · u15 u16 a4 a3)
    have u22 := yes (c433 h · a6 a8 u17)
    have u23 := (c554 h · a5 u21)
    have u24 := yes (c434 h u22 u9 a7 u1 ·)
    have u25 := (c37 h · u24)
    have u26 := (c229 h u24 · u19)
    have u27 := (c512 h u20 · u25 u12)
    have u28 := yes (c230 h a9 u14 u26 ·)
    have u29 := yes (c514 h a9 u13 u27 ·)
    have u30 := (c228 h · u28 u18 a2)
    exact c513 h a1 u29 u23 u30 a7

theorem c648 : ¬ W m 432 2 5 → ¬ W m 404 3 4 → ¬ W m 401 3 4 → ¬ E m 3 4 5 → W m 432 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c615 h a0 a4 ·)
    have u1 := (c60 h · u0)
    have u2 := (c64 h · u0)
    have u3 := yes (c608 h u0 a4 · a0)
    have u4 := (c636 h · u0)
    have u5 := yes (c601 h · u3)
    have u6 := (c589 h · u5)
    have u7 := (c596 h · a0 u5)
    have u8 := (c643 h · u7 u0 a0)
    have u9 := yes (c352 h · u8 u6)
    have u10 := yes (c518 h · u8 u6)
    have u11 := yes (c553 h · u8 u6)
    have u12 := yes (c354 h u9 · u7 u4)
    have u13 := yes (c520 h u10 · u7 u4)
    have u14 := yes (c555 h u11 · u7 u4)
    have u15 := yes (c356 h u0 · u12)
    have u16 := (c522 h u0 a2 u13 ·)
    have u17 := (c557 h u0 a1 u14 ·)
    have u18 := yes (c361 h u15 ·)
    have u19 := (c90 h · u18)
    have u20 := (c218 h u18 ·)
    have u21 := (c438 h u18 ·)
    have u22 := (c531 h u18 ·)
    have u23 := yes (c504 h · u19 a3)
    have u24 := (c215 h u0 u20 ·)
    have u25 := (c216 h u0 u20 ·)
    have u26 := (c435 h u0 u21 ·)
    have u27 := (c529 h u0 u22 ·)
    have u28 := (c644 h · u27 u26 u24 u8 u7 u6 u4 u1)
    have u29 := (c646 h · u23 u8 u7 u6 u0)
    have u30 := (c602 h · a0 u29)
    have u31 := (c521 h · u16 u29)
    have u32 := (c556 h · u17 u29)
    have u33 := yes (c593 h u30 ·)
    have u34 := (c517 h · u31)
    have u35 := (c551 h · u32)
    have u36 := (c18 h · u33)
    have u37 := (c22 h · u33)
    have u38 := (c24 h · u33)
    have u39 := (c227 h u33 ·)
    have u40 := (c511 h u33 ·)
    have u41 := (c150 h · u34 u36 u35 u37 u8)
    have u42 := (c494 h · u37 u8)
    have u43 := (c647 h · u40 u39 u38 u35 u17 u8 u7 u6 u0)
    have u44 := (c493 h · u43)
    have u45 := yes (c564 h · u43)
    have u46 := (c498 h u44 · u28)
    have u47 := yes (c565 h u45 · u28)
    have u48 := yes (c500 h u0 u23 u46 ·)
    have u49 := yes (c566 h u47 · u2)
    have u50 := yes (c499 h u42 u48 · u7)
    have u51 := yes (c567 h u49 ·)
    have u52 := (c213 h u50 u25 ·)
    have u53 := (c519 h u50 u16 ·)
    have u54 := yes (c156 h u51 ·)
    have u55 := (c207 h · u52)
    have u56 := (c516 h · u53)
    have u57 := yes (c154 h u0 u54 ·)
    have u58 := yes (c151 h u50 u57 · u41)
    have u59 := (c147 h · u58)
    exact c149 h u58 u56 u59 u55

theorem c649 : E m 3 3 4 → E m 1 4 5 → ¬ E m 0 4 5 → E m 2 4 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c65 h · a3)
    have u1 := (c61 h · a3)
    have u2 := (c58 h · a3)
    have u3 := (c56 h · a3)
    have u4 := yes (c156 h a0 ·)
    have u5 := yes (c249 h a0 ·)
    have u6 := yes (c348 h a0 ·)
    have u7 := yes (c155 h · u4 u3 u2 u1 u0)
    have u8 := yes (c248 h · u5 u1 u0)
    have u9 := yes (c347 h · u6 u3 u2 u1 u0)
    have u10 := yes (c152 h a1 u7 ·)
    have u11 := yes (c244 h a1 u8 ·)
    have u12 := yes (c346 h a1 u9 ·)
    have u13 := (c148 h · u10)
    have u14 := yes (c242 h u11 · u13 a2)
    exact c345 h u14 u12

theorem c650 : ¬ E m 0 4 5 → ¬ W m 464 2 4 → E m 2 4 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c65 h · a2)
    have u1 := yes (c183 h · a0)
    have u2 := yes (c186 h u1 a1 ·)
    have u3 := (c38 h · u2)
    have u4 := (c649 h · u2 a0 a2)
    have u5 := (c567 h · u4)
    have u6 := yes (c586 h · u4)
    have u7 := (c566 h · u5 u0)
    have u8 := yes (c581 h · u6 u0)
    have u9 := (c565 h · u7 u3)
    have u10 := yes (c573 h u2 u8 ·)
    have u11 := yes (c564 h u9 ·)
    have u12 := yes (c571 h u10 · a0)
    exact c4 h u11 u12

theorem c651 : ¬ E m 3 4 5 → ¬ E m 3 4 6 → W m 432 3 5 → W m 432 3 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c625 h · a2 a3)
    have u1 := (c188 h · a0)
    have u2 := (c402 h · a0)
    have u3 := (c503 h · a0)
    have u4 := (c523 h · a0 a1)
    have u5 := (c558 h · a0 a1)
    have u6 := yes (c648 h · u5 u4 a0 a2)
    have u7 := (c642 h u6 · a0 u0)
    have u8 := (c611 h · a2 u7)
    have u9 := yes (c617 h u7 a3 · u8)
    have u10 := (c56 h · u9)
    have u11 := (c58 h · u9)
    have u12 := (c61 h · u9)
    have u13 := (c65 h · u9)
    have u14 := (c67 h · u9)
    have u15 := (c187 h · u1 u14)
    have u16 := (c401 h · u2 u14)
    have u17 := (c501 h · u3 u14)
    have u18 := yes (c650 h · u15 u9)
    have u19 := (c5 h · u18)
    have u20 := (c7 h · u18)
    have u21 := (c11 h · u18)
    have u22 := (c13 h · u18)
    have u23 := (c19 h · u18)
    have u24 := (c21 h · u18)
    have u25 := (c241 h u18 ·)
    have u26 := (c569 h u18 ·)
    have u27 := (c128 h · u19 u20 u21 u22)
    have u28 := yes (c492 h · u22 u24)
    have u29 := (c495 h · u17 u28)
    have u30 := (c576 h u26 · u29)
    have u31 := yes (c630 h u13 u12 u30 ·)
    have u32 := (c581 h u30 · u13)
    have u33 := yes (c245 h u25 u31 · u29)
    have u34 := yes (c586 h u32 ·)
    have u35 := (c399 h u33 u16 ·)
    have u36 := yes (c132 h u34 ·)
    have u37 := yes (c398 h u35 · u21 u23)
    have u38 := yes (c131 h · u36 u10 u11 u12 u13)
    have u39 := (c126 h u37 ·)
    exact c129 h u33 u38 u39 u27

theorem c652 : ¬ E m 2 3 4 → E m 0 4 5 → E m 3 4 5 → ¬ W m 432 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c13 h · a1)
    have u1 := (c11 h · a1)
    have u2 := (c464 h · u1 u0)
    have u3 := (c7 h · a1)
    have u4 := (c542 h · u3 u1 u0)
    have u5 := (c5 h · a1)
    have u6 := (c316 h · u5 u3 u1 u0)
    have u7 := (c569 h a1 ·)
    have u8 := (c260 h a1 ·)
    have u9 := (c232 h a1 ·)
    have u10 := yes (c134 h a1 ·)
    have u11 := yes (c583 h a2 ·)
    have u12 := yes (c271 h a2 ·)
    have u13 := yes (c581 h · u11 a0)
    have u14 := (c572 h · u13 u7)
    have u15 := yes (c634 h a1 u13 u14 ·)
    have u16 := yes (c576 h u7 u13 ·)
    have u17 := (c234 h u16 · u9)
    have u18 := (c317 h u16 · u6)
    have u19 := (c543 h u16 · u4)
    have u20 := (c465 h u16 · u2)
    have u21 := (c638 h · u19 u18)
    have u22 := (c472 h u20 · u21)
    have u23 := yes (c476 h u22 ·)
    have u24 := (c141 h u23 ·)
    have u25 := yes (c239 h u23 ·)
    have u26 := yes (c549 h u23 ·)
    have u27 := (c238 h · u25 u17)
    have u28 := yes (c548 h u19 u26 · u21)
    have u29 := (c52 h u28 ·)
    have u30 := (c140 h · u24 a0 u27 u29)
    have u31 := (c137 h u16 u30 · u10)
    have u32 := (c133 h · u31)
    have u33 := (c261 h · u32)
    have u34 := (c264 h u16 · u33 u8)
    have u35 := (c266 h · u12 u34)
    have u36 := yes (c268 h u34 u12 · a0)
    have u37 := yes (c612 h u15 a3 u35 ·)
    exact c61 h u36 u37

theorem c653 : E m 0 4 5 → E m 3 4 5 → ¬ W m 432 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c5 h · a0)
    have u1 := (c7 h · a0)
    have u2 := (c11 h · a0)
    have u3 := (c13 h · a0)
    have u4 := yes (c587 h a0 ·)
    have u5 := yes (c588 h a0 ·)
    have u6 := (c253 h · u0 u1 u2 u3)
    have u7 := (c316 h · u0 u1 u2 u3)
    have u8 := (c341 h · u1 u2 u3)
    have u9 := yes (c652 h · a0 a1 a2)
    have u10 := (c64 h u9 ·)
    have u11 := (c65 h u9 ·)
    have u12 := (c612 h · a2 u10 u11)
    have u13 := (c595 h · u12 u4 u5)
    have u14 := yes (c600 h u4 u12 u13 ·)
    have u15 := (c29 h · u14)
    have u16 := (c32 h · u14)
    have u17 := (c36 h · u14)
    have u18 := (c39 h · u14)
    have u19 := (c255 h u6 · u15 u16 u17 u18)
    have u20 := (c318 h u7 · u15 u16 u17 u18)
    have u21 := (c342 h u8 · u16 u17 u18)
    exact c627 h u9 u21 u20 u19

theorem c654 : ¬ E m 1 2 4 → ¬ W m 495 1 4 → ¬ E m 1 3 4 → ¬ W m 321 2 4 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c315 h · a1)
    have u1 := (c314 h · a1)
    have u2 := (c464 h · u1 u0)
    have u3 := (c313 h · a1)
    have u4 := (c542 h · u3 u1 u0)
    have u5 := (c312 h · a1)
    have u6 := (c253 h · u5 u3 u1 u0)
    have u7 := (c469 h u2 · a0 a2)
    have u8 := (c471 h a4 · u7)
    have u9 := yes (c476 h u8 ·)
    have u10 := yes (c257 h u9 ·)
    have u11 := yes (c549 h u9 ·)
    have u12 := yes (c256 h a4 u10 ·)
    have u13 := yes (c547 h a4 u11 ·)
    have u14 := yes (c544 h u4 u13 · a0 a2)
    have u15 := (c96 h u14 a3 ·)
    have u16 := yes (c254 h u14 u12 · u6)
    have u17 := (c95 h · u15)
    exact c252 h u16 u17

theorem c655 : E m 1 2 4 → ¬ E m 1 4 5 → ¬ W m 432 2 4 → ¬ W m 336 2 4 → ¬ E m 0 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c36 h a0 ·)
    have u1 := (c37 h a0 ·)
    have u2 := (c600 h · a2 a1 u0)
    have u3 := (c537 h · a3 a1 u0 u1)
    have u4 := yes (c592 h u2 a4 ·)
    exact c536 h u4 u3

theorem c656 : E m 0 4 6 → W m 495 1 4 → False :=
  by
    intro a0 a1
    have u0 := (c6 h · a0)
    have u1 := (c8 h · a0)
    have u2 := (c12 h · a0)
    have u3 := (c14 h · a0)
    exact c316 h a1 u0 u1 u2 u3

theorem c657 : ¬ E m 0 2 4 → ¬ E m 0 3 4 → ¬ E m 1 1 4 → ¬ E m 1 0 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c464 h · a0 a1)
    have u1 := (c469 h u0 · a4 a5)
    have u2 := (c471 h a6 · u1)
    have u3 := yes (c476 h u2 ·)
    have u4 := yes (c257 h u3 ·)
    have u5 := yes (c549 h u3 ·)
    have u6 := yes (c256 h a6 u4 ·)
    have u7 := yes (c547 h a6 u5 ·)
    have u8 := yes (c255 h · u6 a3 a2 a4 a5)
    have u9 := yes (c544 h · u7 a2 a4 a5)
    have u10 := (c251 h · u8)
    exact c542 h u9 u10 a0 a1

theorem c658 : E m 0 2 4 → E m 1 4 6 → ¬ W m 324 2 4 → ¬ W m 196 2 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c273 h a0 ·)
    have u1 := yes (c439 h a0 ·)
    have u2 := (c275 h a1 a3 u0 ·)
    have u3 := (c441 h a1 a2 u1 ·)
    have u4 := (c274 h · u2)
    exact c440 h u3 u4

theorem c659 : ¬ E m 1 4 5 → ¬ E m 1 3 4 → ¬ W m 432 2 4 → ¬ W m 400 2 4 → ¬ W m 336 2 4 → ¬ W m 324 2 4 → ¬ W m 196 2 4 → ¬ W m 321 2 4 → E m 2 3 4 → ¬ E m 0 4 5 → ¬ W m 472 3 3 → W m 453 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    have u0 := yes (c570 h · a9)
    have u1 := yes (c575 h u0 · a0)
    have u2 := (c578 h a8 a10 · u1)
    have u3 := (c655 h · a0 a2 a4 a9)
    have u4 := yes (c654 h u3 · a1 a7 a8)
    have u5 := (c656 h · u4)
    have u6 := yes (c352 h · a9 u5)
    have u7 := yes (c354 h u6 a3 a0 ·)
    have u8 := (c29 h · u7)
    have u9 := (c32 h · u7)
    have u10 := (c658 h · u7 a5 a6)
    have u11 := yes (c657 h u10 · u9 u8 u3 a1 a8)
    have u12 := (c104 h u11 ·)
    have u13 := (c105 h u11 ·)
    have u14 := yes (c568 h u11 ·)
    have u15 := (c115 h u13 · u8 u9 u3 a1)
    have u16 := yes (c574 h u14 u2 a1 ·)
    have u17 := yes (c118 h a8 a11 · u15)
    exact c113 h u16 u17 u12

theorem c660 : E m 1 4 5 → ¬ W m 432 2 4 → ¬ E m 2 4 5 → ¬ E m 2 3 5 → ¬ E m 0 4 5 → W m 421 3 5 → W m 460 3 5 → ¬ W m 400 3 5 → W m 457 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c184 h · a4)
    have u1 := (c185 h a0 · u0)
    have u2 := (c628 h · u1)
    have u3 := yes (c352 h · a4 u2)
    have u4 := yes (c592 h · a4 u2)
    have u5 := yes (c353 h a0 · u3)
    have u6 := (c595 h a0 a1 u4 ·)
    have u7 := yes (c358 h u5 a7 ·)
    have u8 := yes (c593 h u6 ·)
    have u9 := (c68 h · u7)
    have u10 := (c71 h · u7)
    have u11 := (c75 h · u7)
    have u12 := yes (c480 h u7 a5 ·)
    have u13 := (c17 h · u8)
    have u14 := (c18 h · u8)
    have u15 := (c20 h · u8)
    have u16 := (c22 h · u8)
    have u17 := (c478 h u8 ·)
    have u18 := yes (c204 h · a8 u9 u10 u11 a3 a2)
    have u19 := yes (c391 h · a6 u11 a3 a2)
    have u20 := (c379 h · u15 u16 a4)
    have u21 := (c199 h · u13 u14 u15 u16 a4)
    have u22 := yes (c479 h a0 u12 · u17)
    have u23 := yes (c202 h a0 u18 · u21)
    have u24 := yes (c384 h a0 u19 · u20)
    have u25 := (c477 h · u22)
    have u26 := (c195 h · u23)
    exact c378 h u24 u26 u25

theorem c661 : E m 2 3 4 → E m 3 4 5 → ¬ W m 432 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c653 h · a1 a2)
    have u1 := (c89 h · a1)
    have u2 := (c87 h · a1)
    have u3 := (c585 h · u2 u1)
    have u4 := (c540 h a1 ·)
    have u5 := (c530 h a1 ·)
    have u6 := yes (c481 h a1 ·)
    have u7 := (c443 h a1 ·)
    have u8 := (c437 h a1 ·)
    have u9 := yes (c394 h a1 ·)
    have u10 := (c360 h a1 ·)
    have u11 := (c359 h a1 ·)
    have u12 := (c277 h a1 ·)
    have u13 := (c217 h a1 ·)
    have u14 := yes (c206 h a1 ·)
    have u15 := yes (c123 h a1 ·)
    have u16 := (c98 h a1 ·)
    have u17 := (c54 h a0 ·)
    have u18 := (c59 h · a0)
    have u19 := (c64 h a0 ·)
    have u20 := (c65 h a0 ·)
    have u21 := (c66 h a0 ·)
    have u22 := (c97 h a0 u16 ·)
    have u23 := (c214 h a0 u13 ·)
    have u24 := (c276 h a0 u12 ·)
    have u25 := (c442 h a0 u7 ·)
    have u26 := (c527 h a0 u5 ·)
    have u27 := (c539 h · u4 u19 u20 u21)
    have u28 := (c357 h · u11 u19 u20)
    have u29 := (c436 h · u8 u19 u20 u21)
    have u30 := (c612 h · a2 u19 u20)
    have u31 := (c660 h · u30 u19 u17 u0 u6 u9 u10 u14)
    have u32 := yes (c659 h u31 · u30 u28 u27 u25 u24 u22 a0 u0 u3 u15)
    have u33 := (c39 h u32 ·)
    have u34 := (c40 h u32 ·)
    have u35 := yes (c644 h u32 u26 u29 u23 u0 u31 · u33 u18)
    have u36 := (c537 h · u27 u31 u33 u34)
    exact c536 h u35 u36

theorem c662 : E m 0 4 6 → E m 1 3 4 → ¬ E m 0 4 5 → W m 472 3 5 → ¬ W m 336 3 5 → ¬ W m 336 3 4 → W m 230 3 4 → W m 436 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c40 h a1 ·)
    have u1 := (c39 h a1 ·)
    have u2 := (c38 h a1 ·)
    have u3 := (c27 h a1 ·)
    have u4 := (c8 h · a0)
    have u5 := (c12 h · a0)
    have u6 := (c14 h · a0)
    have u7 := (c135 h a0 ·)
    have u8 := yes (c171 h a0 ·)
    have u9 := (c427 h a0 ·)
    have u10 := yes (c536 h a0 ·)
    have u11 := (c656 h a0 ·)
    have u12 := (c542 h · u4 u5 u6)
    have u13 := (c464 h · u5 u6)
    have u14 := yes (c537 h u10 · u2 u1 u0)
    have u15 := (c317 h a1 · u11)
    have u16 := (c543 h a1 · u12)
    have u17 := (c465 h a1 · u13)
    have u18 := (c538 h · a4 u14)
    have u19 := (c638 h · u16 u15)
    have u20 := (c472 h u17 · u19)
    have u21 := yes (c476 h u20 ·)
    have u22 := (c176 h u21 ·)
    have u23 := yes (c549 h u21 ·)
    have u24 := yes (c548 h u16 u23 · u19)
    have u25 := (c51 h u24 ·)
    have u26 := (c174 h u24 u22 ·)
    have u27 := yes (c582 h · a3 u25 u18)
    have u28 := (c172 h a1 u26 · u8)
    have u29 := yes (c577 h · u27 u3 u2)
    have u30 := (c169 h · u28)
    have u31 := yes (c571 h u29 · a2)
    have u32 := (c136 h · u30)
    have u33 := (c426 h u31 ·)
    have u34 := (c138 h a1 · u32 u7)
    have u35 := (c428 h a1 · u33 u9)
    have u36 := (c139 h · a7 u34)
    have u37 := (c431 h · a6 u35)
    exact c539 h u14 a5 u18 u36 u37

theorem c663 : E m 1 3 4 → E m 3 4 5 → ¬ W m 432 3 4 → W m 432 3 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c653 h · a1 a2)
    have u1 := (c91 h a1 ·)
    have u2 := yes (c336 h · u1)
    have u3 := yes (c584 h a1 ·)
    have u4 := (c541 h a1 ·)
    have u5 := (c540 h a1 ·)
    have u6 := yes (c432 h a1 ·)
    have u7 := (c360 h a1 ·)
    have u8 := yes (c142 h a1 ·)
    have u9 := (c38 h a0 ·)
    have u10 := (c39 h a0 ·)
    have u11 := (c662 h · a0 u0 u3 u4 u5 u6 u8)
    have u12 := yes (c352 h · u0 u11)
    have u13 := yes (c592 h · u0 u11)
    have u14 := yes (c354 h u12 · u9 u10)
    have u15 := yes (c600 h u13 · u9 u10)
    have u16 := (c356 h · u7 u14)
    have u17 := yes (c612 h u15 a2 u16 ·)
    have u18 := yes (c615 h · a3 u16)
    have u19 := (c80 h u17 ·)
    have u20 := (c610 h u17 a2 u15 ·)
    have u21 := yes (c603 h · u18 u9)
    have u22 := yes (c334 h · u2 u19)
    have u23 := (c599 h · u20 u21)
    have u24 := (c590 h · u21)
    have u25 := yes (c332 h · u22 u23)
    exact c330 h u25 u24

theorem c664 : E m 2 4 6 → E m 3 4 5 → ¬ W m 432 3 4 → W m 432 3 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c583 h a1 ·)
    have u1 := (c661 h · a1 a2)
    have u2 := yes (c581 h · u0 u1)
    have u3 := (c653 h · a1 a2)
    have u4 := (c87 h · a1)
    have u5 := (c567 h · u4)
    have u6 := (c566 h · u5 u1)
    have u7 := (c663 h · a1 a2 a3)
    have u8 := (c565 h · u6 u7)
    have u9 := yes (c564 h u8 ·)
    have u10 := (c4 h u9 ·)
    have u11 := (c571 h · u10 u3)
    have u12 := (c573 h · u2 u11)
    have u13 := (c14 h u9 ·)
    have u14 := yes (c592 h · u3 u13)
    have u15 := (c425 h u9 ·)
    have u16 := (c91 h a1 ·)
    have u17 := (c335 h · u16)
    have u18 := yes (c432 h a1 ·)
    have u19 := (c67 h · a0)
    have u20 := (c80 h a0 ·)
    have u21 := yes (c430 h a0 u18 ·)
    have u22 := yes (c615 h · a3 u19)
    have u23 := (c333 h · u17 u20)
    have u24 := (c429 h · u21 u15)
    have u25 := yes (c603 h · u22 u12)
    have u26 := yes (c600 h u14 · u12 u24)
    have u27 := (c590 h · u25)
    have u28 := (c610 h a0 a2 u26 ·)
    have u29 := yes (c329 h · u27)
    have u30 := (c599 h · u28 u25)
    exact c331 h u29 u23 u30

theorem c665 : E m 1 4 6 → ¬ E m 1 2 3 → W m 492 2 4 → W m 492 1 2 → ¬ W m 487 1 4 → ¬ W m 484 1 4 → ¬ E m 1 3 4 → ¬ E m 2 3 4 → W m 484 3 4 → ¬ E m 3 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c29 h · a0)
    have u1 := (c32 h · a0)
    have u2 := (c36 h · a0)
    have u3 := (c404 h a4 · u0 u1 u2 a6)
    have u4 := (c294 h a5 · u2 a6)
    have u5 := yes (c466 h a3 · a1 u2)
    have u6 := yes (c298 h u4 a8 · a7)
    have u7 := (c405 h u6 · u3)
    have u8 := yes (c470 h u6 · u5 a2)
    have u9 := (c407 h · u7)
    exact c475 h u8 u9 a9

theorem c666 : E m 3 4 5 → ¬ W m 432 3 4 → W m 432 3 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c86 h · a0)
    have u1 := (c87 h · a0)
    have u2 := (c359 h a0 ·)
    have u3 := (c360 h a0 ·)
    have u4 := yes (c583 h a0 ·)
    have u5 := yes (c301 h · u0 u1)
    have u6 := (c300 h · u1)
    have u7 := (c567 h · u1)
    have u8 := (c653 h · a0 a1)
    have u9 := (c661 h · a0 a1)
    have u10 := yes (c581 h · u4 u9)
    have u11 := (c297 h · u6 u9)
    have u12 := (c566 h · u7 u9)
    have u13 := (c663 h · a0 a1 a2)
    have u14 := (c292 h · u11 u13)
    have u15 := (c565 h · u12 u13)
    have u16 := (c283 h · u14)
    have u17 := yes (c564 h u15 ·)
    have u18 := (c4 h u17 ·)
    have u19 := (c10 h · u17)
    have u20 := (c14 h u17 ·)
    have u21 := (c285 h u17 ·)
    have u22 := (c403 h u17 ·)
    have u23 := yes (c462 h u17 ·)
    have u24 := (c571 h · u18 u8)
    have u25 := yes (c286 h · u16 u19)
    have u26 := yes (c463 h · u16 u19)
    have u27 := yes (c352 h · u8 u20)
    have u28 := yes (c468 h u23 ·)
    have u29 := (c573 h · u10 u24)
    have u30 := (c289 h · u11 u25)
    have u31 := (c664 h · a0 a1 a2)
    have u32 := (c665 h · u30 u28 u26 u22 u21 u13 u9 u5 u0)
    have u33 := yes (c354 h u27 · u29 u32)
    have u34 := (c356 h · u3 u33)
    exact c357 h u33 u2 u34 u31

theorem c667 : W m 400 1 4 → ¬ E m 1 4 6 → ¬ E m 1 4 5 → ¬ W m 400 3 5 → ¬ W m 464 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c349 h · a0)
    have u1 := yes (c354 h a0 · a2 a1)
    have u2 := yes (c183 h · u0)
    have u3 := (c356 h · a3 u1)
    have u4 := yes (c186 h u2 · a2)
    exact c187 h u4 a4 u3

theorem c668 : ¬ E m 2 4 5 → ¬ W m 400 1 4 → ¬ E m 1 4 5 → ¬ W m 400 3 5 → ¬ W m 432 3 4 → W m 432 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c666 h · a4 a5)
    have u1 := (c188 h · u0)
    have u2 := yes (c615 h · a5 a0)
    have u3 := (c187 h · u1 a0)
    have u4 := (c642 h u2 · u0 a4)
    have u5 := yes (c603 h · u2 a2)
    have u6 := (c628 h · u3)
    have u7 := (c611 h · a5 u4)
    have u8 := (c599 h · u4 u5)
    have u9 := yes (c352 h a1 · u6)
    have u10 := (c358 h · a3 u7)
    have u11 := yes (c350 h u9 ·)
    exact c355 h u11 u10 u8

theorem c669 : ¬ W m 400 1 4 → ¬ E m 1 4 5 → W m 432 3 5 → ¬ W m 400 3 5 → ¬ W m 432 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c668 h · a0 a1 a3 a4 a2)
    have u1 := yes (c639 h a1 u0 ·)
    have u2 := yes (c601 h · u1)
    have u3 := (c606 h u0 a4 u1 ·)
    have u4 := (c643 h · a1 u0 u3)
    have u5 := (c589 h · u2)
    exact c352 h a0 u4 u5

theorem c670 : ¬ E m 1 4 5 → ¬ W m 400 3 5 → ¬ W m 432 3 4 → W m 432 3 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c666 h · a2 a3)
    have u1 := (c188 h · u0)
    have u2 := yes (c669 h · a0 a3 a1 a2)
    have u3 := (c349 h · u2)
    have u4 := (c351 h · u2)
    have u5 := yes (c667 h u2 · a0 a1 u1)
    have u6 := yes (c592 h · u3 u4)
    have u7 := yes (c597 h u5 · u6)
    have u8 := (c636 h u5 ·)
    have u9 := (c642 h · u7 u0 a2)
    exact c615 h u9 a3 u8

theorem c671 : W m 400 1 4 → ¬ W m 400 3 5 → ¬ W m 432 3 4 → W m 432 3 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c670 h · a1 a2 a3)
    have u1 := (c666 h · a2 a3)
    have u2 := (c349 h · a0)
    have u3 := (c351 h · a0)
    have u4 := yes (c353 h u0 · a0)
    have u5 := yes (c592 h · u2 u3)
    have u6 := yes (c358 h u4 a1 ·)
    have u7 := yes (c596 h u0 · u5)
    have u8 := yes (c611 h u6 a3 ·)
    exact c642 h u7 u8 u1 a2

theorem c672 : ¬ E m 0 4 5 → ¬ W m 400 1 4 → E m 1 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c184 h · a0)
    have u1 := yes (c352 h a1 a0 ·)
    have u2 := (c185 h a2 · u0)
    exact c628 h u1 u2

theorem c673 : W m 432 3 5 → W m 432 3 6 → False :=
  by
    intro a0 a1
    have u0 := (c625 h · a0 a1)
    have u1 := (c666 h · u0 a0)
    have u2 := yes (c651 h u1 · a0 a1)
    have u3 := (c88 h · u2)
    have u4 := (c94 h u2 ·)
    have u5 := yes (c586 h · u3)
    have u6 := (c361 h · u4)
    have u7 := yes (c670 h · u6 u0 a0)
    have u8 := (c28 h · u7)
    have u9 := (c31 h · u7)
    have u10 := (c35 h · u7)
    have u11 := (c38 h · u7)
    have u12 := (c671 h · u6 u0 a0)
    have u13 := yes (c672 h · u12 u7)
    have u14 := (c11 h · u13)
    have u15 := (c13 h · u13)
    have u16 := (c569 h u13 ·)
    have u17 := (c657 h u14 u15 u9 u8 u10 u11 ·)
    have u18 := (c576 h u16 · u11)
    exact c581 h u18 u5 u17

theorem c674 : E m 0 4 5 → W m 453 2 5 → E m 1 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c107 h a0 ·)
    have u1 := (c108 h a0 ·)
    exact c114 h a2 a1 u0 u1

theorem c675 : ¬ W m 453 1 4 → W m 454 2 5 → W m 453 2 5 → E m 1 4 5 → E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c674 h · a2 a3)
    have u1 := (c38 h · a3)
    have u2 := (c35 h · a3)
    have u3 := (c31 h · a3)
    have u4 := (c28 h · a3)
    have u5 := (c87 h · a4)
    have u6 := (c86 h · a4)
    have u7 := yes (c301 h · u6 u5)
    have u8 := yes (c583 h a4 ·)
    have u9 := yes (c123 h a4 ·)
    have u10 := (c102 h · a0)
    have u11 := (c115 h a0 · u4 u3 u2 u1)
    have u12 := yes (c114 h a3 a2 a0 ·)
    have u13 := (c101 h · u12)
    have u14 := (c106 h · u12)
    have u15 := (c571 h · u14 u0)
    have u16 := (c573 h a3 · u15)
    have u17 := yes (c581 h u16 u8 ·)
    have u18 := yes (c657 h u10 · u3 u4 u2 u1 u17)
    have u19 := yes (c118 h u17 u9 · u11)
    have u20 := (c104 h u18 ·)
    have u21 := (c284 h u18 ·)
    have u22 := (c285 h u18 ·)
    have u23 := (c505 h u18 ·)
    have u24 := (c294 h u22 · u2 u1)
    have u25 := yes (c507 h a3 a1 u23 ·)
    have u26 := yes (c295 h u17 u7 · u24)
    have u27 := yes (c506 h u25 u13 · u14 u0)
    have u28 := yes (c293 h u21 u26 ·)
    have u29 := (c103 h u27 ·)
    exact c109 h u28 u19 u29 u20

theorem c676 : E m 1 4 5 → ¬ W m 432 3 5 → False :=
  by
    intro a0 a1
    have u0 := yes (c624 h a1 ·)
    have u1 := yes (c619 h u0 · a1)
    have u2 := yes (c613 h · u1)
    have u3 := (c607 h · a1 u2)
    have u4 := yes (c601 h · u2)
    have u5 := (c87 h · u0)
    have u6 := (c567 h · u5)
    have u7 := yes (c509 h u0 ·)
    have u8 := (c489 h u0 ·)
    have u9 := (c459 h u0 ·)
    have u10 := yes (c206 h u0 ·)
    have u11 := yes (c124 h u0 ·)
    have u12 := (c28 h · a0)
    have u13 := (c31 h · a0)
    have u14 := (c35 h · a0)
    have u15 := (c38 h · a0)
    have u16 := yes (c596 h a0 · u4)
    have u17 := yes (c614 h u16 a1 ·)
    have u18 := (c68 h · u17)
    have u19 := (c71 h · u17)
    have u20 := (c75 h · u17)
    have u21 := (c79 h · u17)
    have u22 := yes (c121 h · u11 u18 u19 u20 u21 u3)
    have u23 := yes (c204 h · u10 u18 u19 u20 u21 u3)
    have u24 := yes (c508 h · u7 u19 u20 u21 u3)
    have u25 := (c674 h · u22 a0)
    have u26 := yes (c675 h · u24 u22 a0 u0)
    have u27 := (c105 h · u26)
    have u28 := yes (c564 h · u27)
    have u29 := yes (c565 h u28 · u15)
    have u30 := yes (c566 h u29 u6 ·)
    have u31 := (c457 h u30 u9 ·)
    have u32 := (c487 h u30 u8 ·)
    have u33 := yes (c657 h · u27 u13 u12 u14 u15 u30)
    have u34 := (c1 h u33 ·)
    have u35 := (c195 h u33 ·)
    have u36 := yes (c450 h u33 ·)
    have u37 := yes (c484 h u33 ·)
    have u38 := yes (c202 h a0 u23 u35 ·)
    have u39 := (c455 h a0 u31 u36 ·)
    have u40 := (c486 h a0 u32 u37 ·)
    have u41 := (c194 h · u38)
    have u42 := (c451 h · u39)
    have u43 := (c483 h · u40)
    exact c199 h u38 u43 u41 u34 u42 u25

theorem c677 : ¬ E m 1 3 4 → ¬ E m 0 3 4 → W m 400 1 4 → ¬ W m 432 3 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c564 h · a1)
    have u1 := (c676 h · a3)
    have u2 := yes (c624 h a3 ·)
    have u3 := yes (c619 h u2 · a3)
    have u4 := yes (c613 h · u3)
    have u5 := (c607 h · a3 u4)
    have u6 := (c87 h · u2)
    have u7 := (c567 h · u6)
    have u8 := (c443 h u2 ·)
    have u9 := (c359 h u2 ·)
    have u10 := (c277 h u2 ·)
    have u11 := yes (c565 h u0 · a0)
    have u12 := yes (c566 h u11 u7 ·)
    have u13 := (c65 h u12 ·)
    have u14 := (c276 h u12 u10 ·)
    have u15 := (c442 h u12 u8 ·)
    have u16 := (c357 h · u9 u5 u13)
    have u17 := yes (c354 h a2 u16 u1 ·)
    have u18 := (c29 h · u17)
    have u19 := (c32 h · u17)
    have u20 := (c36 h · u17)
    have u21 := (c658 h · u17 u15 u14)
    exact c657 h u21 a1 u19 u18 u20 a0 u12

theorem c678 : E m 1 3 4 → W m 341 2 5 → W m 472 2 5 → ¬ E m 0 4 5 → ¬ W m 432 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c624 h a4 ·)
    have u1 := yes (c619 h u0 · a4)
    have u2 := yes (c613 h · u1)
    have u3 := yes (c601 h · u2)
    have u4 := (c589 h · u3)
    have u5 := yes (c352 h · a3 u4)
    have u6 := (c676 h · a4)
    have u7 := (c607 h · a4 u2)
    have u8 := (c359 h u0 ·)
    have u9 := (c27 h a0 ·)
    have u10 := (c39 h a0 ·)
    have u11 := yes (c577 h · a2 u9 u6)
    have u12 := yes (c354 h u5 · u6 u10)
    have u13 := yes (c571 h u11 · a3)
    have u14 := yes (c357 h u12 u8 u7 ·)
    have u15 := (c22 h u13 ·)
    have u16 := (c170 h u13 ·)
    have u17 := yes (c609 h u14 u1 ·)
    have u18 := (c594 h · u4 u15)
    have u19 := (c173 h · a1 u16)
    exact c605 h u18 u17 u10 u19

theorem c679 : ¬ E m 2 0 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 0 4 5 → ¬ W m 432 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c624 h a5 ·)
    have u1 := yes (c619 h u0 · a5)
    have u2 := yes (c613 h · u1)
    have u3 := (c607 h · a5 u2)
    have u4 := yes (c394 h u0 ·)
    have u5 := yes (c391 h · u4 a2 a3 u3)
    have u6 := yes (c584 h u0 ·)
    have u7 := yes (c582 h · u6 a3 u3)
    have u8 := yes (c601 h · u2)
    have u9 := (c589 h · u8)
    have u10 := yes (c352 h · a4 u9)
    have u11 := (c676 h · a5)
    have u12 := yes (c206 h u0 ·)
    have u13 := yes (c177 h u0 ·)
    have u14 := yes (c204 h · u12 a0 a1 a2 a3 u3)
    have u15 := yes (c175 h · u13 a0 a1 a2 a3 u3)
    have u16 := (c678 h · u15 u7 a4 a5)
    have u17 := yes (c677 h u16 · u10 a5)
    have u18 := (c4 h u17 ·)
    have u19 := (c197 h u17 ·)
    have u20 := (c372 h u17 ·)
    have u21 := (c571 h · u18 a4)
    have u22 := yes (c577 h u21 u7 · u11)
    have u23 := yes (c201 h u22 u14 u19 ·)
    have u24 := yes (c383 h u22 u5 u20 ·)
    have u25 := (c196 h · u23)
    exact c379 h u24 u25 u18 a4

theorem c680 : E m 0 3 4 → ¬ W m 388 2 5 → W m 460 2 5 → W m 472 2 5 → ¬ E m 0 4 5 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c4 h a0 ·)
    have u1 := (c372 h a0 ·)
    have u2 := (c571 h · u0 a4)
    have u3 := yes (c577 h u2 a3 · a5)
    have u4 := yes (c383 h u3 a2 u1 ·)
    have u5 := (c420 h u3 a1 ·)
    have u6 := yes (c379 h u4 · u0 a4)
    exact c417 h u6 u5

theorem c681 : E m 2 0 5 → W m 460 2 5 → W m 468 2 5 → W m 472 2 5 → ¬ E m 0 4 5 → ¬ W m 432 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c624 h a5 ·)
    have u1 := yes (c619 h u0 · a5)
    have u2 := yes (c613 h · u1)
    have u3 := yes (c601 h · u2)
    have u4 := (c589 h · u3)
    have u5 := yes (c352 h · a4 u4)
    have u6 := (c676 h · a5)
    have u7 := (c460 h u0 ·)
    have u8 := (c621 h · a5)
    have u9 := (c424 h · u8)
    have u10 := (c68 h a0 ·)
    have u11 := (c69 h a0 ·)
    have u12 := (c70 h a0 ·)
    have u13 := (c422 h · u9 u10)
    have u14 := (c458 h · u7 u10 u11 u12)
    have u15 := (c680 h · u13 a1 a3 a4 u6)
    have u16 := yes (c677 h · u15 u5 a5)
    have u17 := (c27 h u16 ·)
    have u18 := yes (c577 h · a3 u17 u6)
    have u19 := yes (c571 h u18 · a4)
    have u20 := (c259 h u19 ·)
    have u21 := yes (c451 h u19 ·)
    have u22 := yes (c265 h u20 a2 · u17 u6)
    exact c453 h u22 u14 u21

theorem c682 : ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 0 4 5 → ¬ W m 432 3 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c624 h a3 ·)
    have u1 := yes (c619 h u0 · a3)
    have u2 := yes (c613 h · u1)
    have u3 := (c607 h · a3 u2)
    have u4 := yes (c584 h u0 ·)
    have u5 := yes (c582 h · u4 a1 u3)
    have u6 := yes (c601 h · u2)
    have u7 := (c589 h · u6)
    have u8 := yes (c352 h · a2 u7)
    have u9 := (c676 h · a3)
    have u10 := (c460 h u0 ·)
    have u11 := yes (c394 h u0 ·)
    have u12 := yes (c272 h u0 ·)
    have u13 := (c621 h · a3)
    have u14 := (c424 h · u13)
    have u15 := yes (c269 h · u12 a0 a1 u3)
    have u16 := yes (c391 h · u11 a0 a1 u3)
    have u17 := (c681 h · u16 u15 u5 a2 a3)
    have u18 := yes (c679 h u17 · a0 a1 a2 a3)
    have u19 := (c71 h u18 ·)
    have u20 := (c72 h u18 ·)
    have u21 := (c73 h u18 ·)
    have u22 := (c422 h · u14 u19)
    have u23 := (c458 h · u10 u19 u20 u21)
    have u24 := (c680 h · u22 u16 u5 a2 u9)
    have u25 := yes (c677 h · u24 u8 a3)
    have u26 := (c27 h u25 ·)
    have u27 := yes (c577 h · u5 u26 u9)
    have u28 := yes (c571 h u27 · a2)
    have u29 := (c259 h u28 ·)
    have u30 := yes (c451 h u28 ·)
    have u31 := yes (c265 h u29 u15 · u26 u9)
    exact c453 h u31 u23 u30

theorem c683 : E m 1 3 4 → ¬ E m 2 3 5 → ¬ E m 0 4 5 → ¬ W m 432 3 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c682 h · a1 a2 a3)
    have u1 := (c49 h · u0)
    have u2 := yes (c624 h a3 ·)
    have u3 := yes (c619 h u2 · a3)
    have u4 := yes (c613 h · u3)
    have u5 := (c607 h · a3 u4)
    have u6 := yes (c584 h u2 ·)
    have u7 := yes (c582 h · u6 a1 u5)
    have u8 := yes (c601 h · u4)
    have u9 := (c589 h · u8)
    have u10 := yes (c352 h · a2 u9)
    have u11 := (c676 h · a3)
    have u12 := yes (c393 h u2 ·)
    have u13 := (c359 h u2 ·)
    have u14 := yes (c205 h u2 ·)
    have u15 := (c27 h a0 ·)
    have u16 := (c39 h a0 ·)
    have u17 := yes (c577 h · u7 u15 u11)
    have u18 := yes (c354 h u10 · u11 u16)
    have u19 := yes (c571 h u17 · a2)
    have u20 := yes (c357 h u18 u13 u5 ·)
    have u21 := (c4 h · u19)
    have u22 := (c198 h u19 ·)
    have u23 := (c374 h u19 ·)
    have u24 := (c56 h · u20)
    have u25 := (c58 h · u20)
    have u26 := (c65 h · u20)
    have u27 := yes (c203 h · u14 u24 u25 u1 u26)
    have u28 := yes (c390 h · u12 u1 u26)
    have u29 := yes (c200 h a0 u27 u22 ·)
    have u30 := yes (c382 h a0 u28 u23 ·)
    have u31 := (c195 h · u29)
    exact c378 h u30 u31 u21

theorem c684 : ¬ E m 2 3 5 → ¬ E m 0 4 5 → ¬ W m 432 3 5 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c624 h a2 ·)
    have u1 := yes (c619 h u0 · a2)
    have u2 := yes (c613 h · u1)
    have u3 := yes (c601 h · u2)
    have u4 := (c589 h · u3)
    have u5 := yes (c352 h · a1 u4)
    have u6 := (c676 h · a2)
    have u7 := (c607 h · a2 u2)
    have u8 := (c93 h u0 ·)
    have u9 := (c621 h · a2)
    have u10 := (c92 h u0 ·)
    have u11 := (c146 h · u9 u10 u8)
    have u12 := yes (c584 h u0 ·)
    have u13 := yes (c582 h · u12 a0 u7)
    have u14 := yes (c682 h · a0 a1 a2)
    have u15 := (c75 h u14 ·)
    have u16 := (c76 h u14 ·)
    have u17 := (c77 h u14 ·)
    have u18 := (c614 h · a2 u15)
    have u19 := (c145 h · u11 u15 u16 u17)
    have u20 := (c683 h · a0 a1 a2)
    have u21 := yes (c677 h u20 · u5 a2)
    have u22 := (c4 h u21 ·)
    have u23 := (c571 h · u22 a1)
    have u24 := yes (c577 h u23 u13 · u6)
    have u25 := (c45 h u24 ·)
    have u26 := (c46 h u24 ·)
    have u27 := (c47 h u24 ·)
    have u28 := (c602 h · u18 u25)
    have u29 := (c144 h · u19 u25 u26 u27)
    have u30 := yes (c593 h u28 ·)
    exact c143 h u30 u29

theorem c685 : ¬ E m 1 3 4 → ¬ E m 0 4 5 → ¬ W m 432 3 5 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c624 h a2 ·)
    have u1 := (c87 h · u0)
    have u2 := (c300 h · u1)
    have u3 := yes (c684 h · a1 a2)
    have u4 := (c54 h · u3)
    have u5 := (c297 h · u2 u4)
    have u6 := (c74 h · u3)
    have u7 := (c53 h · u3)
    have u8 := yes (c619 h u0 · a2)
    have u9 := yes (c613 h · u8)
    have u10 := yes (c601 h · u9)
    have u11 := (c589 h · u10)
    have u12 := yes (c352 h · a1 u11)
    have u13 := (c676 h · a2)
    have u14 := (c607 h · a2 u9)
    have u15 := (c86 h · u0)
    have u16 := yes (c301 h · u15 u1)
    have u17 := (c359 h u0 ·)
    have u18 := yes (c123 h u0 ·)
    have u19 := yes (c677 h a0 · u12 a2)
    have u20 := (c3 h · u19)
    have u21 := (c10 h · u19)
    have u22 := (c105 h u19 ·)
    have u23 := (c285 h u19 ·)
    have u24 := yes (c373 h u19 ·)
    have u25 := (c403 h u19 ·)
    have u26 := (c461 h u19 ·)
    have u27 := yes (c462 h u19 ·)
    have u28 := yes (c286 h · u20 u21)
    have u29 := yes (c463 h · u20 u21)
    have u30 := yes (c468 h u27 ·)
    have u31 := (c289 h · u5 u28)
    have u32 := (c467 h u26 · u31)
    have u33 := (c665 h · u31 u30 u29 u25 u23 a0 u4 u16 u15)
    have u34 := (c472 h u32 · u7)
    have u35 := yes (c354 h u12 · u13 u33)
    have u36 := yes (c476 h u34 ·)
    have u37 := yes (c357 h u35 u17 u14 ·)
    have u38 := (c299 h u36 ·)
    have u39 := (c392 h u36 ·)
    have u40 := (c56 h · u37)
    have u41 := (c58 h · u37)
    have u42 := (c61 h · u37)
    have u43 := (c296 h · u38 u7 u42)
    have u44 := (c389 h · u39 u7 u42 u6)
    have u45 := yes (c120 h · u18 u40 u41 u42 u4)
    have u46 := yes (c291 h u28 u43 u31 ·)
    have u47 := (c380 h u46 u44 · u24)
    have u48 := yes (c110 h u46 u45 · u22)
    have u49 := yes (c376 h u47 u20 u21 ·)
    exact c103 h u49 u48

theorem c686 : E m 0 3 4 → W m 453 2 4 → E m 1 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c104 h a0 ·)
    have u1 := (c105 h a0 ·)
    exact c112 h a2 a1 u0 u1

theorem c687 : ¬ W m 453 1 4 → ¬ E m 0 3 4 → W m 484 2 4 → W m 481 2 4 → E m 1 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c99 h · a0)
    have u1 := (c102 h · a0)
    have u2 := (c288 h · u1 a1)
    have u3 := yes (c290 h a4 a2 · u2)
    have u4 := yes (c287 h u3 ·)
    have u5 := (c364 h u4 ·)
    have u6 := yes (c368 h a4 a3 u5 ·)
    have u7 := (c363 h · u6)
    exact c367 h u6 u0 u7 u1 a1

theorem c688 : ¬ E m 0 2 4 → ¬ E m 0 1 4 → ¬ E m 0 3 4 → E m 1 3 4 → ¬ E m 2 2 3 → ¬ E m 2 1 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c464 h · a0 a2)
    have u1 := (c542 h · a1 a0 a2)
    have u2 := (c465 h a3 · u0)
    have u3 := (c543 h a3 · u1)
    have u4 := (c472 h u2 · a4)
    have u5 := (c548 h u3 · a5 a4)
    have u6 := yes (c476 h u4 ·)
    exact c549 h u6 u5

theorem c689 : ¬ E m 0 4 5 → ¬ W m 432 3 5 → False :=
  by
    intro a0 a1
    have u0 := (c676 h · a1)
    have u1 := yes (c624 h a1 ·)
    have u2 := yes (c619 h u1 · a1)
    have u3 := yes (c613 h · u2)
    have u4 := yes (c601 h · u3)
    have u5 := (c589 h · u4)
    have u6 := (c607 h · a1 u3)
    have u7 := (c87 h · u1)
    have u8 := (c86 h · u1)
    have u9 := yes (c301 h · u8 u7)
    have u10 := (c84 h · u1)
    have u11 := (c85 h · u1)
    have u12 := yes (c370 h · u10 u11 u8 u7)
    have u13 := (c490 h u1 ·)
    have u14 := (c359 h u1 ·)
    have u15 := yes (c123 h u1 ·)
    have u16 := yes (c352 h · a0 u5)
    have u17 := yes (c684 h · a0 a1)
    have u18 := (c51 h · u17)
    have u19 := (c53 h · u17)
    have u20 := (c54 h · u17)
    have u21 := (c488 h u17 u13 ·)
    have u22 := yes (c685 h · a0 a1)
    have u23 := (c39 h u22 ·)
    have u24 := yes (c354 h u16 · u0 u23)
    have u25 := yes (c357 h u24 u14 u6 ·)
    have u26 := (c56 h · u25)
    have u27 := (c58 h · u25)
    have u28 := (c61 h · u25)
    have u29 := yes (c120 h · u15 u26 u27 u28 u20)
    have u30 := yes (c369 h · u12 u26 u27 u28 u20)
    have u31 := yes (c298 h · u9 u28 u20)
    have u32 := (c686 h · u29 u22)
    have u33 := yes (c687 h · u32 u31 u30 u22)
    have u34 := (c100 h · u33)
    have u35 := yes (c688 h · u34 u32 u22 u19 u18)
    have u36 := (c0 h · u35)
    have u37 := (c365 h u35 ·)
    have u38 := yes (c484 h u35 ·)
    have u39 := yes (c368 h u22 u30 · u37)
    have u40 := (c485 h u22 u21 · u38)
    have u41 := (c362 h · u39)
    have u42 := (c482 h · u40)
    exact c366 h u39 u42 u41 u36

theorem c690 : E m 1 3 4 → ¬ W m 432 3 5 → False :=
  by
    intro a0 a1
    have u0 := yes (c689 h · a1)
    have u1 := (c7 h · u0)
    have u2 := (c13 h · u0)
    have u3 := (c11 h · u0)
    have u4 := (c542 h · u1 u3 u2)
    have u5 := (c5 h · u0)
    have u6 := (c316 h · u5 u1 u3 u2)
    have u7 := (c559 h u0 ·)
    have u8 := yes (c303 h u0 ·)
    have u9 := (c260 h u0 ·)
    have u10 := (c241 h u0 ·)
    have u11 := yes (c134 h u0 ·)
    have u12 := (c21 h · u0)
    have u13 := yes (c624 h a1 ·)
    have u14 := yes (c619 h u13 · a1)
    have u15 := yes (c613 h · u14)
    have u16 := (c607 h · a1 u15)
    have u17 := yes (c271 h u13 ·)
    have u18 := (c224 h u13 ·)
    have u19 := (c243 h a0 · u10)
    have u20 := (c317 h a0 · u6)
    have u21 := (c543 h a0 · u4)
    have u22 := (c638 h · u21 u20)
    have u23 := yes (c688 h u3 u1 u2 a0 u22 ·)
    have u24 := (c247 h u19 · u22)
    have u25 := (c50 h u23 ·)
    have u26 := (c51 h u23 ·)
    have u27 := (c52 h u23 ·)
    have u28 := yes (c250 h u24 ·)
    have u29 := (c141 h u28 ·)
    have u30 := (c306 h u28 ·)
    have u31 := yes (c563 h u28 ·)
    have u32 := (c140 h · u29 u25 u26 u27)
    have u33 := (c305 h · u30 u25 u26 u27)
    have u34 := (c137 h a0 u32 · u11)
    have u35 := (c304 h a0 u33 · u8)
    have u36 := (c133 h · u34)
    have u37 := (c302 h · u35)
    have u38 := (c261 h · u36)
    have u39 := (c264 h a0 · u38 u9)
    have u40 := yes (c268 h u39 u17 · u25)
    have u41 := (c61 h u40 ·)
    have u42 := (c62 h u40 ·)
    have u43 := (c63 h u40 ·)
    have u44 := yes (c562 h u40 u31 ·)
    have u45 := (c223 h · u18 u16 u41 u42 u43)
    have u46 := yes (c561 h a0 u44 · u7)
    have u47 := (c222 h a0 u45 ·)
    have u48 := yes (c560 h u46 u37 · u36)
    have u49 := (c219 h · u47)
    have u50 := (c220 h · u47)
    have u51 := yes (c221 h u47 u2 u12 u49 u50 ·)
    exact c2 h u48 u51

theorem c691 : ¬ W m 432 3 5 → False :=
  by
    intro a0
    have u0 := yes (c624 h a0 ·)
    have u1 := (c87 h · u0)
    have u2 := (c89 h · u0)
    have u3 := (c98 h u0 ·)
    have u4 := (c217 h u0 ·)
    have u5 := (c423 h u0 ·)
    have u6 := (c459 h u0 ·)
    have u7 := (c567 h · u1)
    have u8 := (c395 h · u1 u2)
    have u9 := yes (c689 h · a0)
    have u10 := (c5 h · u9)
    have u11 := (c7 h · u9)
    have u12 := (c11 h · u9)
    have u13 := (c13 h · u9)
    have u14 := (c19 h · u9)
    have u15 := (c21 h · u9)
    have u16 := yes (c452 h u9 ·)
    have u17 := (c316 h · u10 u11 u12 u13)
    have u18 := yes (c564 h · u13)
    have u19 := yes (c377 h · u13 u15)
    have u20 := (c690 h · a0)
    have u21 := yes (c565 h u18 · u20)
    have u22 := yes (c566 h u21 u7 ·)
    have u23 := (c97 h u22 u3 ·)
    have u24 := (c214 h u22 u4 ·)
    have u25 := (c421 h u22 u5 ·)
    have u26 := (c456 h u22 u6 ·)
    have u27 := yes (c654 h · u17 u20 u23 u22)
    have u28 := (c210 h u27 u24 ·)
    have u29 := (c419 h u27 u25 ·)
    have u30 := (c209 h · u28)
    have u31 := yes (c418 h u29 · u12 u14 u30)
    have u32 := yes (c371 h u31 ·)
    have u33 := yes (c449 h u31 ·)
    have u34 := yes (c381 h u27 · u32)
    have u35 := (c454 h · u26 u33 u16)
    have u36 := (c387 h u22 u8 · u34)
    exact c385 h u19 u36 u20 u35

theorem c692 : W m 432 3 6 → False :=
  by
    intro a0
    have u0 := yes (c691 h ·)
    exact c673 h u0 a0

theorem c693 : W m 432 2 6 → False :=
  by
    intro a0
    have u0 := (c692 h ·)
    exact c616 h a0 u0

theorem c694 : E m 3 5 6 → False :=
  by
    intro a0
    have u0 := (c692 h ·)
    exact c622 h a0 u0

theorem c695 : W m 432 1 6 → False :=
  by
    intro a0
    have u0 := (c693 h ·)
    exact c604 h a0 u0

theorem c696 : E m 2 5 6 → False :=
  by
    intro a0
    have u0 := (c693 h ·)
    have u1 := yes (c691 h ·)
    exact c611 h a0 u1 u0

theorem c697 : W m 416 3 5 → False :=
  by
    intro a0
    have u0 := (c694 h ·)
    exact c335 h a0 u0

theorem c698 : E m 0 5 6 → False :=
  by
    intro a0
    have u0 := (c695 h ·)
    exact c591 h a0 u0

theorem c699 : W m 416 2 5 → False :=
  by
    intro a0
    have u0 := (c696 h ·)
    have u1 := (c697 h ·)
    exact c333 h a0 u1 u0

theorem c700 : ¬ W m 416 1 5 → False :=
  by
    intro a0
    have u0 := (c698 h ·)
    exact c329 h a0 u0

theorem c701 : ¬ W m 432 1 5 → False :=
  by
    intro a0
    have u0 := (c698 h ·)
    exact c593 h a0 u0

theorem c702 : ¬ E m 1 5 6 → False :=
  by
    intro a0
    have u0 := (c699 h ·)
    have u1 := yes (c700 h ·)
    exact c331 h u1 u0 a0

theorem c703 : False :=
  by
    have u0 := yes (c702 h ·)
    have u1 := yes (c701 h ·)
    have u2 := (c693 h ·)
    exact c599 h u0 u2 u1

end DepthNineCase05

theorem Bounds.d9_prefix_05 : Bounds.d9_prefix_05.Statement := fun _ => DepthNineCase05.c703
