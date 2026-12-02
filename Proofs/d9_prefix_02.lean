import Bounds.DepthNineStatements
open NinePrefix
namespace DepthNineCase02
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

private theorem finalYes {m : Layers} (h : (CompletesAt 2) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 2 x = r) (hi : i < 9) (one : outputOne x i) : W m r 4 i := by
  subst r
  exact (h x hx i hi).mpr one

private theorem finalNo {m : Layers} (h : (CompletesAt 2) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 2 x = r) (hi : i < 9) (zero : ¬ outputOne x i) : ¬ W m r 4 i := by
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
private theorem f0 (h : (CompletesAt 2) m) : W m 470 4 3 :=
  finalYes h (x := 215) (by decide) (by decide) (by decide) (by decide)

private theorem f1 (h : (CompletesAt 2) m) : ¬ W m 433 4 3 :=
  finalNo h (x := 283) (by decide) (by decide) (by decide) (by decide)

private theorem f2 (h : (CompletesAt 2) m) : W m 433 4 4 :=
  finalYes h (x := 283) (by decide) (by decide) (by decide) (by decide)

private theorem f3 (h : (CompletesAt 2) m) : W m 408 4 5 :=
  finalYes h (x := 58) (by decide) (by decide) (by decide) (by decide)

private theorem f4 (h : (CompletesAt 2) m) : W m 444 4 3 :=
  finalYes h (x := 125) (by decide) (by decide) (by decide) (by decide)

private theorem f5 (h : (CompletesAt 2) m) : W m 468 4 4 :=
  finalYes h (x := 87) (by decide) (by decide) (by decide) (by decide)

private theorem f6 (h : (CompletesAt 2) m) : ¬ W m 468 4 3 :=
  finalNo h (x := 87) (by decide) (by decide) (by decide) (by decide)

private theorem f7 (h : (CompletesAt 2) m) : W m 486 4 3 :=
  finalYes h (x := 207) (by decide) (by decide) (by decide) (by decide)

private theorem f8 (h : (CompletesAt 2) m) : ¬ W m 484 4 3 :=
  finalNo h (x := 79) (by decide) (by decide) (by decide) (by decide)

private theorem f9 (h : (CompletesAt 2) m) : W m 484 4 4 :=
  finalYes h (x := 79) (by decide) (by decide) (by decide) (by decide)

private theorem f10 (h : (CompletesAt 2) m) : W m 405 4 4 :=
  finalYes h (x := 341) (by decide) (by decide) (by decide) (by decide)

private theorem f11 (h : (CompletesAt 2) m) : ¬ W m 452 4 4 :=
  finalNo h (x := 71) (by decide) (by decide) (by decide) (by decide)

private theorem f12 (h : (CompletesAt 2) m) : W m 452 4 5 :=
  finalYes h (x := 71) (by decide) (by decide) (by decide) (by decide)

private theorem f13 (h : (CompletesAt 2) m) : W m 440 4 4 :=
  finalYes h (x := 59) (by decide) (by decide) (by decide) (by decide)

private theorem f14 (h : (CompletesAt 2) m) : ¬ W m 388 4 5 :=
  finalNo h (x := 69) (by decide) (by decide) (by decide) (by decide)

private theorem f15 (h : (CompletesAt 2) m) : ¬ W m 148 4 5 :=
  finalNo h (x := 84) (by decide) (by decide) (by decide) (by decide)

private theorem f16 (h : (CompletesAt 2) m) : W m 472 4 4 :=
  finalYes h (x := 62) (by decide) (by decide) (by decide) (by decide)

private theorem f17 (h : (CompletesAt 2) m) : ¬ W m 472 4 3 :=
  finalNo h (x := 62) (by decide) (by decide) (by decide) (by decide)

private theorem f18 (h : (CompletesAt 2) m) : W m 454 4 4 :=
  finalYes h (x := 199) (by decide) (by decide) (by decide) (by decide)

private theorem f19 (h : (CompletesAt 2) m) : ¬ W m 412 4 3 :=
  finalNo h (x := 124) (by decide) (by decide) (by decide) (by decide)

private theorem f20 (h : (CompletesAt 2) m) : W m 412 4 4 :=
  finalYes h (x := 124) (by decide) (by decide) (by decide) (by decide)

private theorem f21 (h : (CompletesAt 2) m) : W m 469 4 3 :=
  finalYes h (x := 343) (by decide) (by decide) (by decide) (by decide)

private theorem f22 (h : (CompletesAt 2) m) : W m 441 4 3 :=
  finalYes h (x := 315) (by decide) (by decide) (by decide) (by decide)

private theorem f23 (h : (CompletesAt 2) m) : W m 487 4 2 :=
  finalYes h (x := 463) (by decide) (by decide) (by decide) (by decide)

private theorem f24 (h : (CompletesAt 2) m) : W m 471 4 2 :=
  finalYes h (x := 471) (by decide) (by decide) (by decide) (by decide)

private theorem f25 (h : (CompletesAt 2) m) : W m 476 4 3 :=
  finalYes h (x := 126) (by decide) (by decide) (by decide) (by decide)

private theorem f26 (h : (CompletesAt 2) m) : ¬ W m 196 4 5 :=
  finalNo h (x := 70) (by decide) (by decide) (by decide) (by decide)

private theorem f27 (h : (CompletesAt 2) m) : ¬ W m 208 4 5 :=
  finalNo h (x := 22) (by decide) (by decide) (by decide) (by decide)

private theorem f28 (h : (CompletesAt 2) m) : W m 445 4 2 :=
  finalYes h (x := 381) (by decide) (by decide) (by decide) (by decide)

private theorem f29 (h : (CompletesAt 2) m) : ¬ W m 481 4 3 :=
  finalNo h (x := 271) (by decide) (by decide) (by decide) (by decide)

private theorem f30 (h : (CompletesAt 2) m) : W m 481 4 4 :=
  finalYes h (x := 271) (by decide) (by decide) (by decide) (by decide)

private theorem f31 (h : (CompletesAt 2) m) : ¬ W m 257 4 4 :=
  finalNo h (x := 257) (by decide) (by decide) (by decide) (by decide)

private theorem f32 (h : (CompletesAt 2) m) : ¬ W m 257 4 6 :=
  finalNo h (x := 257) (by decide) (by decide) (by decide) (by decide)

private theorem f33 (h : (CompletesAt 2) m) : ¬ W m 500 4 2 :=
  finalNo h (x := 95) (by decide) (by decide) (by decide) (by decide)

private theorem f34 (h : (CompletesAt 2) m) : ¬ W m 304 4 5 :=
  finalNo h (x := 25) (by decide) (by decide) (by decide) (by decide)

private theorem f35 (h : (CompletesAt 2) m) : ¬ W m 400 4 5 :=
  finalNo h (x := 19) (by decide) (by decide) (by decide) (by decide)

private theorem f36 (h : (CompletesAt 2) m) : ¬ W m 272 4 6 :=
  finalNo h (x := 17) (by decide) (by decide) (by decide) (by decide)

private theorem f37 (h : (CompletesAt 2) m) : ¬ W m 404 4 4 :=
  finalNo h (x := 85) (by decide) (by decide) (by decide) (by decide)

private theorem f38 (h : (CompletesAt 2) m) : W m 436 4 4 :=
  finalYes h (x := 93) (by decide) (by decide) (by decide) (by decide)

private theorem f39 (h : (CompletesAt 2) m) : ¬ W m 436 4 3 :=
  finalNo h (x := 93) (by decide) (by decide) (by decide) (by decide)

private theorem f40 (h : (CompletesAt 2) m) : ¬ W m 464 4 4 :=
  finalNo h (x := 23) (by decide) (by decide) (by decide) (by decide)

private theorem f41 (h : (CompletesAt 2) m) : ¬ W m 16 4 7 :=
  finalNo h (x := 16) (by decide) (by decide) (by decide) (by decide)

private theorem f42 (h : (CompletesAt 2) m) : W m 485 4 3 :=
  finalYes h (x := 335) (by decide) (by decide) (by decide) (by decide)

private theorem f43 (h : (CompletesAt 2) m) : W m 455 4 3 :=
  finalYes h (x := 455) (by decide) (by decide) (by decide) (by decide)

private theorem f44 (h : (CompletesAt 2) m) : W m 453 4 4 :=
  finalYes h (x := 327) (by decide) (by decide) (by decide) (by decide)

private theorem f45 (h : (CompletesAt 2) m) : W m 437 4 3 :=
  finalYes h (x := 349) (by decide) (by decide) (by decide) (by decide)

private theorem f46 (h : (CompletesAt 2) m) : ¬ W m 416 4 5 :=
  finalNo h (x := 11) (by decide) (by decide) (by decide) (by decide)

private theorem f47 (h : (CompletesAt 2) m) : ¬ W m 280 4 5 :=
  finalNo h (x := 56) (by decide) (by decide) (by decide) (by decide)

private theorem f48 (h : (CompletesAt 2) m) : ¬ W m 432 4 4 :=
  finalNo h (x := 27) (by decide) (by decide) (by decide) (by decide)

private theorem f49 (h : (CompletesAt 2) m) : W m 432 4 5 :=
  finalYes h (x := 27) (by decide) (by decide) (by decide) (by decide)

private theorem b0 {t : Nat} (lim : 1 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b1 {t : Nat} (lim : 1 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a1 : ¬ E m t 1 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h1 : m.partner t 5 ≠ 1 := fun v => a1 ((show E m t 5 1 from (edge m (by decide : 5 < 9)).mpr v))
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b2 {t : Nat} (lim : 1 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a1 : ¬ E m t 1 2) : False := by
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b3 {t : Nat} (lim : 1 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b4 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 6) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b5 {t : Nat} (lim : 3 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a3 : ¬ E m t 3 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h3 : m.partner t 6 ≠ 3 := fun v => a3 ((show E m t 6 3 from (edge m (by decide : 6 < 9)).mpr v))
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b6 {t : Nat} (lim : 3 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b7 {t : Nat} (lim : 2 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a2 : ¬ E m t 2 6) (a3 : ¬ E m t 3 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h2 : m.partner t 6 ≠ 2 := fun v => a2 ((show E m t 6 2 from (edge m (by decide : 6 < 9)).mpr v))
  have h3 : m.partner t 6 ≠ 3 := fun v => a3 ((show E m t 6 3 from (edge m (by decide : 6 < 9)).mpr v))
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b8 {t : Nat} (lim : 2 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a2 : ¬ E m t 2 3) : False := by
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b9 {t : Nat} (lim : 2 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b10 {t : Nat} (lim : 2 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b11 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 5) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b12 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 5) (a5 : ¬ E m t 4 5) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b13 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 5) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b14 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 4) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b15 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 4) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b16 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 4) (a4 : ¬ E m t 3 4) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b17 {t : Nat} (lim : 3 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a3 : ¬ E m t 3 4) : False := by
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b18 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 6) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) (a6 : ¬ E m t 2 6) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  have h6 : m.partner t 2 ≠ 6 := fun v => a6 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b19 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 6) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b20 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 6) (a6 : ¬ E m t 5 6) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b21 {t : Nat} (lim : 0 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a0 : ¬ E m t 0 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h0 : m.partner t 3 ≠ 0 := fun v => a0 ((show E m t 3 0 from (edge m (by decide : 3 < 9)).mpr v))
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b22 {t : Nat} (lim : 0 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a0 : ¬ E m t 0 5) (a1 : ¬ E m t 1 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h0 : m.partner t 5 ≠ 0 := fun v => a0 ((show E m t 5 0 from (edge m (by decide : 5 < 9)).mpr v))
  have h1 : m.partner t 5 ≠ 1 := fun v => a1 ((show E m t 5 1 from (edge m (by decide : 5 < 9)).mpr v))
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b23 {t : Nat} (lim : 0 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a0 : ¬ E m t 0 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h0 : m.partner t 4 ≠ 0 := fun v => a0 ((show E m t 4 0 from (edge m (by decide : 4 < 9)).mpr v))
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b24 {t : Nat} (lim : 0 ≤ m.partner t 1 ∧ m.partner t 1 < 1) (a0 : ¬ E m t 0 1) : False := by
  have h0 : m.partner t 1 ≠ 0 := fun v => a0 ((show E m t 1 0 from (edge m (by decide : 1 < 9)).mpr v))
  omega

private theorem b25 {t : Nat} (lim : 0 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a0 : ¬ E m t 0 2) (a1 : ¬ E m t 1 2) : False := by
  have h0 : m.partner t 2 ≠ 0 := fun v => a0 ((show E m t 2 0 from (edge m (by decide : 2 < 9)).mpr v))
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b26 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 8) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) (a8 : ¬ E m t 4 8) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  have h8 : m.partner t 4 ≠ 8 := fun v => a8 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b27 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 3) (a3 : ¬ E m t 2 3) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b28 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 7) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b29 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 7) (a6 : ¬ E m t 5 6) (a7 : ¬ E m t 5 7) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  have h7 : m.partner t 5 ≠ 7 := fun v => a7 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b30 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 7) (a7 : ¬ E m t 6 7) : False := by
  have h7 : m.partner t 6 ≠ 7 := fun v => a7 ((edge m (by decide : 6 < 9)).mpr v)
  omega

private theorem b31 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 6) : False := by
  omega

private theorem b32 {t : Nat} (lim : 2 ≤ m.partner t 2 ∧ m.partner t 2 < 2) : False := by
  omega

private theorem b33 {t : Nat} (lim : 4 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a4 : ¬ E m t 4 5) : False := by
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b34 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 7) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) (a7 : ¬ E m t 3 7) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  have h7 : m.partner t 3 ≠ 7 := fun v => a7 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b35 {t : Nat} (lim : 4 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b36 {t : Nat} (lim : 4 ≤ m.partner t 4 ∧ m.partner t 4 < 4) : False := by
  omega

variable (h : (CompletesAt 2) m)
include h

theorem c0 : E m 0 0 2 → E m 0 2 5 → False :=
  fun a0 a1 => X 2 0 5 0 lt29 (by decide) a0 a1

theorem c1 : E m 0 1 2 → E m 0 2 3 → False :=
  fun a0 a1 => X 2 1 3 0 lt29 (by decide) a0 a1

theorem c2 : E m 0 2 3 → E m 0 2 4 → False :=
  fun a0 a1 => X 2 3 4 0 lt29 (by decide) a0 a1

theorem c3 : E m 0 2 3 → E m 0 2 5 → False :=
  fun a0 a1 => X 2 3 5 0 lt29 (by decide) a0 a1

theorem c4 : E m 0 2 3 → E m 0 2 6 → False :=
  fun a0 a1 => X 2 3 6 0 lt29 (by decide) a0 a1

theorem c5 : E m 0 2 4 → E m 0 2 5 → False :=
  fun a0 a1 => X 2 4 5 0 lt29 (by decide) a0 a1

theorem c6 : E m 0 0 3 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 0 5 0 lt39 (by decide) a0 a1

theorem c7 : E m 0 0 3 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 0 6 0 lt39 (by decide) a0 a1

theorem c8 : E m 0 1 3 → E m 0 2 3 → False :=
  fun a0 a1 => X 3 1 2 0 lt39 (by decide) a0 a1

theorem c9 : E m 0 1 3 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 1 5 0 lt39 (by decide) a0 a1

theorem c10 : E m 0 1 3 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 1 6 0 lt39 (by decide) a0 a1

theorem c11 : E m 0 2 3 → E m 0 3 4 → False :=
  fun a0 a1 => X 3 2 4 0 lt39 (by decide) a0 a1

theorem c12 : E m 0 2 3 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 2 5 0 lt39 (by decide) a0 a1

theorem c13 : E m 0 2 3 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 2 6 0 lt39 (by decide) a0 a1

theorem c14 : E m 0 2 3 → E m 0 3 7 → False :=
  fun a0 a1 => X 3 2 7 0 lt39 (by decide) a0 a1

theorem c15 : E m 0 3 4 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 4 6 0 lt39 (by decide) a0 a1

theorem c16 : E m 0 3 5 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 5 6 0 lt39 (by decide) a0 a1

theorem c17 : E m 0 0 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 0 5 0 lt49 (by decide) a0 a1

theorem c18 : E m 0 0 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 0 6 0 lt49 (by decide) a0 a1

theorem c19 : E m 0 0 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 0 7 0 lt49 (by decide) a0 a1

theorem c20 : E m 0 0 4 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 0 8 0 lt49 (by decide) a0 a1

theorem c21 : E m 0 1 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 1 5 0 lt49 (by decide) a0 a1

theorem c22 : E m 0 1 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 1 6 0 lt49 (by decide) a0 a1

theorem c23 : E m 0 1 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 1 7 0 lt49 (by decide) a0 a1

theorem c24 : E m 0 1 4 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 1 8 0 lt49 (by decide) a0 a1

theorem c25 : E m 0 2 4 → E m 0 3 4 → False :=
  fun a0 a1 => X 4 2 3 0 lt49 (by decide) a0 a1

theorem c26 : E m 0 2 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 2 5 0 lt49 (by decide) a0 a1

theorem c27 : E m 0 2 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 2 6 0 lt49 (by decide) a0 a1

theorem c28 : E m 0 2 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 2 7 0 lt49 (by decide) a0 a1

theorem c29 : E m 0 2 4 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 2 8 0 lt49 (by decide) a0 a1

theorem c30 : E m 0 3 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 3 5 0 lt49 (by decide) a0 a1

theorem c31 : E m 0 3 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 3 6 0 lt49 (by decide) a0 a1

theorem c32 : E m 0 3 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 3 7 0 lt49 (by decide) a0 a1

theorem c33 : E m 0 3 4 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 3 8 0 lt49 (by decide) a0 a1

theorem c34 : E m 0 4 5 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 5 6 0 lt49 (by decide) a0 a1

theorem c35 : E m 0 0 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 0 6 0 lt59 (by decide) a0 a1

theorem c36 : E m 0 0 5 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 0 7 0 lt59 (by decide) a0 a1

theorem c37 : E m 0 1 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 1 6 0 lt59 (by decide) a0 a1

theorem c38 : E m 0 1 5 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 1 7 0 lt59 (by decide) a0 a1

theorem c39 : E m 0 2 5 → E m 0 3 5 → False :=
  fun a0 a1 => X 5 2 3 0 lt59 (by decide) a0 a1

theorem c40 : E m 0 2 5 → E m 0 4 5 → False :=
  fun a0 a1 => X 5 2 4 0 lt59 (by decide) a0 a1

theorem c41 : E m 0 2 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 2 6 0 lt59 (by decide) a0 a1

theorem c42 : E m 0 2 5 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 2 7 0 lt59 (by decide) a0 a1

theorem c43 : E m 0 3 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 3 6 0 lt59 (by decide) a0 a1

theorem c44 : E m 0 4 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 4 6 0 lt59 (by decide) a0 a1

theorem c45 : E m 0 2 6 → E m 0 4 6 → False :=
  fun a0 a1 => X 6 2 4 0 lt69 (by decide) a0 a1

theorem c46 : E m 0 2 6 → E m 0 5 6 → False :=
  fun a0 a1 => X 6 2 5 0 lt69 (by decide) a0 a1

theorem c47 : E m 0 3 6 → E m 0 5 6 → False :=
  fun a0 a1 => X 6 3 5 0 lt69 (by decide) a0 a1

theorem c48 : E m 1 0 2 → E m 1 2 6 → False :=
  fun a0 a1 => X 2 0 6 1 lt29 (by decide) a0 a1

theorem c49 : E m 1 1 2 → E m 1 2 6 → False :=
  fun a0 a1 => X 2 1 6 1 lt29 (by decide) a0 a1

theorem c50 : E m 1 2 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 2 4 1 lt39 (by decide) a0 a1

theorem c51 : E m 1 2 3 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 2 5 1 lt39 (by decide) a0 a1

theorem c52 : E m 1 3 4 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 4 5 1 lt39 (by decide) a0 a1

theorem c53 : E m 1 3 4 → E m 1 3 6 → False :=
  fun a0 a1 => X 3 4 6 1 lt39 (by decide) a0 a1

theorem c54 : E m 1 0 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 0 5 1 lt49 (by decide) a0 a1

theorem c55 : E m 1 0 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 0 6 1 lt49 (by decide) a0 a1

theorem c56 : E m 1 0 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 0 7 1 lt49 (by decide) a0 a1

theorem c57 : E m 1 0 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 0 8 1 lt49 (by decide) a0 a1

theorem c58 : E m 1 1 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 1 5 1 lt49 (by decide) a0 a1

theorem c59 : E m 1 1 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 1 6 1 lt49 (by decide) a0 a1

theorem c60 : E m 1 1 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 1 7 1 lt49 (by decide) a0 a1

theorem c61 : E m 1 1 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 1 8 1 lt49 (by decide) a0 a1

theorem c62 : E m 1 2 4 → E m 1 3 4 → False :=
  fun a0 a1 => X 4 2 3 1 lt49 (by decide) a0 a1

theorem c63 : E m 1 2 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 2 5 1 lt49 (by decide) a0 a1

theorem c64 : E m 1 2 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 2 6 1 lt49 (by decide) a0 a1

theorem c65 : E m 1 2 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 2 7 1 lt49 (by decide) a0 a1

theorem c66 : E m 1 2 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 2 8 1 lt49 (by decide) a0 a1

theorem c67 : E m 1 3 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 3 5 1 lt49 (by decide) a0 a1

theorem c68 : E m 1 3 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 3 6 1 lt49 (by decide) a0 a1

theorem c69 : E m 1 3 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 3 7 1 lt49 (by decide) a0 a1

theorem c70 : E m 1 3 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 3 8 1 lt49 (by decide) a0 a1

theorem c71 : E m 1 4 5 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 5 6 1 lt49 (by decide) a0 a1

theorem c72 : E m 1 0 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 0 6 1 lt59 (by decide) a0 a1

theorem c73 : E m 1 1 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 1 6 1 lt59 (by decide) a0 a1

theorem c74 : E m 1 2 5 → E m 1 3 5 → False :=
  fun a0 a1 => X 5 2 3 1 lt59 (by decide) a0 a1

theorem c75 : E m 1 2 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 2 6 1 lt59 (by decide) a0 a1

theorem c76 : E m 1 3 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 3 6 1 lt59 (by decide) a0 a1

theorem c77 : E m 1 4 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 4 6 1 lt59 (by decide) a0 a1

theorem c78 : E m 1 2 6 → E m 1 4 6 → False :=
  fun a0 a1 => X 6 2 4 1 lt69 (by decide) a0 a1

theorem c79 : E m 1 3 6 → E m 1 4 6 → False :=
  fun a0 a1 => X 6 3 4 1 lt69 (by decide) a0 a1

theorem c80 : E m 1 4 6 → E m 1 5 6 → False :=
  fun a0 a1 => X 6 4 5 1 lt69 (by decide) a0 a1

theorem c81 : E m 2 0 2 → E m 2 2 5 → False :=
  fun a0 a1 => X 2 0 5 2 lt29 (by decide) a0 a1

theorem c82 : E m 2 1 2 → E m 2 2 5 → False :=
  fun a0 a1 => X 2 1 5 2 lt29 (by decide) a0 a1

theorem c83 : E m 2 2 3 → E m 2 2 4 → False :=
  fun a0 a1 => X 2 3 4 2 lt29 (by decide) a0 a1

theorem c84 : E m 2 2 4 → E m 2 2 5 → False :=
  fun a0 a1 => X 2 4 5 2 lt29 (by decide) a0 a1

theorem c85 : E m 2 0 3 → E m 2 3 6 → False :=
  fun a0 a1 => X 3 0 6 2 lt39 (by decide) a0 a1

theorem c86 : E m 2 1 3 → E m 2 3 6 → False :=
  fun a0 a1 => X 3 1 6 2 lt39 (by decide) a0 a1

theorem c87 : E m 2 2 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 2 4 2 lt39 (by decide) a0 a1

theorem c88 : E m 2 3 4 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 4 5 2 lt39 (by decide) a0 a1

theorem c89 : E m 2 3 5 → E m 2 3 6 → False :=
  fun a0 a1 => X 3 5 6 2 lt39 (by decide) a0 a1

theorem c90 : E m 2 0 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 0 5 2 lt49 (by decide) a0 a1

theorem c91 : E m 2 0 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 0 6 2 lt49 (by decide) a0 a1

theorem c92 : E m 2 1 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 1 5 2 lt49 (by decide) a0 a1

theorem c93 : E m 2 1 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 1 6 2 lt49 (by decide) a0 a1

theorem c94 : E m 2 2 4 → E m 2 3 4 → False :=
  fun a0 a1 => X 4 2 3 2 lt49 (by decide) a0 a1

theorem c95 : E m 2 2 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 2 5 2 lt49 (by decide) a0 a1

theorem c96 : E m 2 2 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 2 6 2 lt49 (by decide) a0 a1

theorem c97 : E m 2 2 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 2 7 2 lt49 (by decide) a0 a1

theorem c98 : E m 2 2 4 → E m 2 4 8 → False :=
  fun a0 a1 => X 4 2 8 2 lt49 (by decide) a0 a1

theorem c99 : E m 2 3 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 3 5 2 lt49 (by decide) a0 a1

theorem c100 : E m 2 3 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 3 6 2 lt49 (by decide) a0 a1

theorem c101 : E m 2 3 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 3 7 2 lt49 (by decide) a0 a1

theorem c102 : E m 2 3 4 → E m 2 4 8 → False :=
  fun a0 a1 => X 4 3 8 2 lt49 (by decide) a0 a1

theorem c103 : E m 2 4 5 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 5 6 2 lt49 (by decide) a0 a1

theorem c104 : E m 2 0 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 0 6 2 lt59 (by decide) a0 a1

theorem c105 : E m 2 1 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 1 6 2 lt59 (by decide) a0 a1

theorem c106 : E m 2 2 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 2 6 2 lt59 (by decide) a0 a1

theorem c107 : E m 2 3 5 → E m 2 4 5 → False :=
  fun a0 a1 => X 5 3 4 2 lt59 (by decide) a0 a1

theorem c108 : E m 2 3 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 3 6 2 lt59 (by decide) a0 a1

theorem c109 : E m 2 4 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 4 6 2 lt59 (by decide) a0 a1

theorem c110 : E m 2 4 6 → E m 2 5 6 → False :=
  fun a0 a1 => X 6 4 5 2 lt69 (by decide) a0 a1

theorem c111 : E m 3 2 3 → E m 3 2 4 → False :=
  fun a0 a1 => X 2 3 4 3 lt29 (by decide) a0 a1

theorem c112 : E m 3 2 3 → E m 3 3 4 → False :=
  fun a0 a1 => X 3 2 4 3 lt39 (by decide) a0 a1

theorem c113 : E m 3 3 4 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 4 5 3 lt39 (by decide) a0 a1

theorem c114 : E m 3 0 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 0 5 3 lt49 (by decide) a0 a1

theorem c115 : E m 3 1 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 1 5 3 lt49 (by decide) a0 a1

theorem c116 : E m 3 2 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 2 5 3 lt49 (by decide) a0 a1

theorem c117 : E m 3 3 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 3 5 3 lt49 (by decide) a0 a1

theorem c118 : E m 3 3 4 → E m 3 4 6 → False :=
  fun a0 a1 => X 4 3 6 3 lt49 (by decide) a0 a1

theorem c119 : E m 3 3 5 → E m 3 4 5 → False :=
  fun a0 a1 => X 5 3 4 3 lt59 (by decide) a0 a1

theorem c120 : E m 3 3 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 3 6 3 lt59 (by decide) a0 a1

theorem c121 : E m 3 4 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 4 6 3 lt59 (by decide) a0 a1

theorem c122 : E m 3 3 6 → E m 3 5 6 → False :=
  fun a0 a1 => X 6 3 5 3 lt69 (by decide) a0 a1

theorem c123 : E m 3 4 6 → E m 3 5 6 → False :=
  fun a0 a1 => X 6 4 5 3 lt69 (by decide) a0 a1

theorem c124 : E m 0 2 3 → W m 470 1 2 → False :=
  fun a0 a1 => G1 470 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c125 : E m 0 3 5 → W m 470 1 5 → False :=
  fun a0 a1 => G5 470 0 3 5 lt35 lt59 a0 a1 bitZero bitZero

theorem c126 : E m 0 4 5 → W m 470 1 4 → False :=
  fun a0 a1 => G1 470 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c127 : W m 470 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b0 (t := 0) (rises (r := 470) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c128 : W m 470 1 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b1 (t := 0) (rises (r := 470) (i := 5) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c129 : E m 1 2 3 → W m 470 2 2 → ¬ W m 470 1 3 → False :=
  fun a0 a1 a2 => G1 470 1 2 3 lt23 lt39 a0 a1 a2

theorem c130 : E m 1 2 4 → W m 470 2 4 → ¬ W m 470 1 2 → ¬ W m 470 1 4 → False :=
  fun a0 a1 a2 a3 => G5 470 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c131 : E m 1 2 5 → W m 470 2 5 → ¬ W m 470 1 2 → ¬ W m 470 1 5 → False :=
  fun a0 a1 a2 a3 => G5 470 1 2 5 lt25 lt59 a0 a1 a2 a3

theorem c132 : E m 1 3 4 → W m 470 2 4 → ¬ W m 470 1 3 → ¬ W m 470 1 4 → False :=
  fun a0 a1 a2 a3 => G5 470 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c133 : E m 1 3 5 → W m 470 2 3 → ¬ W m 470 1 5 → False :=
  fun a0 a1 a2 => G1 470 1 3 5 lt35 lt59 a0 a1 a2

theorem c134 : E m 1 3 5 → W m 470 2 5 → ¬ W m 470 1 3 → ¬ W m 470 1 5 → False :=
  fun a0 a1 a2 a3 => G5 470 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c135 : E m 1 4 5 → W m 470 2 4 → ¬ W m 470 1 5 → False :=
  fun a0 a1 a2 => G1 470 1 4 5 lt45 lt59 a0 a1 a2

theorem c136 : ¬ W m 470 1 2 → W m 470 2 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b2 (t := 1) (rises (r := 470) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c137 : E m 2 2 3 → W m 470 3 3 → ¬ W m 470 2 2 → ¬ W m 470 2 3 → False :=
  fun a0 a1 a2 a3 => G5 470 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c138 : E m 2 2 4 → W m 470 3 4 → ¬ W m 470 2 2 → ¬ W m 470 2 4 → False :=
  fun a0 a1 a2 a3 => G5 470 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c139 : E m 2 4 5 → W m 470 3 4 → ¬ W m 470 2 5 → False :=
  fun a0 a1 a2 => G1 470 2 4 5 lt45 lt59 a0 a1 a2

theorem c140 : ¬ W m 470 2 4 → W m 470 3 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b3 (t := 2) (rises (r := 470) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c141 : E m 3 3 4 → ¬ W m 470 3 3 → False :=
  fun a0 a1 => G0 470 3 3 4 lt34 lt49 a0 (f0 h) a1

theorem c142 : E m 3 3 4 → ¬ W m 470 3 4 → False :=
  fun a0 a1 => G1 470 3 3 4 lt34 lt49 a0 (f0 h) a1

theorem c143 : E m 0 0 2 → ¬ W m 433 1 2 → False :=
  fun a0 a1 => G3 433 0 0 2 lt02 lt29 a0 a1 rfl

theorem c144 : E m 0 2 3 → W m 433 1 3 → False :=
  fun a0 a1 => G5 433 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c145 : E m 0 2 6 → W m 433 1 6 → False :=
  fun a0 a1 => G5 433 0 2 6 lt26 lt69 a0 a1 bitZero bitZero

theorem c146 : E m 0 3 5 → W m 433 1 3 → False :=
  fun a0 a1 => G0 433 0 3 5 lt35 lt59 a0 a1 bitZero

theorem c147 : E m 0 4 6 → W m 433 1 4 → False :=
  fun a0 a1 => G1 433 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c148 : E m 0 5 6 → W m 433 1 5 → False :=
  fun a0 a1 => G1 433 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c149 : ¬ W m 433 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b4 (t := 0) (drops (r := 433) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c150 : E m 1 2 4 → ¬ W m 433 2 2 → W m 433 1 2 → W m 433 1 4 → False :=
  fun a0 a1 a2 a3 => G2 433 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c151 : E m 1 3 4 → W m 433 2 4 → ¬ W m 433 1 3 → ¬ W m 433 1 4 → False :=
  fun a0 a1 a2 a3 => G5 433 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c152 : E m 1 3 5 → W m 433 2 5 → ¬ W m 433 1 3 → ¬ W m 433 1 5 → False :=
  fun a0 a1 a2 a3 => G5 433 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c153 : E m 1 3 6 → W m 433 2 6 → ¬ W m 433 1 3 → ¬ W m 433 1 6 → False :=
  fun a0 a1 a2 a3 => G5 433 1 3 6 lt36 lt69 a0 a1 a2 a3

theorem c154 : E m 2 0 2 → ¬ W m 433 3 2 → W m 433 2 2 → False :=
  fun a0 a1 a2 => G4 433 2 0 2 lt02 lt29 a0 a1 a2

theorem c155 : E m 2 1 2 → ¬ W m 433 3 2 → W m 433 2 2 → False :=
  fun a0 a1 a2 => G4 433 2 1 2 lt12 lt29 a0 a1 a2

theorem c156 : E m 2 4 6 → W m 433 3 4 → ¬ W m 433 2 4 → False :=
  fun a0 a1 a2 => G0 433 2 4 6 lt46 lt69 a0 a1 a2

theorem c157 : E m 2 5 6 → W m 433 3 5 → ¬ W m 433 2 5 → False :=
  fun a0 a1 a2 => G0 433 2 5 6 lt56 lt69 a0 a1 a2

theorem c158 : E m 2 5 6 → W m 433 3 5 → ¬ W m 433 2 6 → False :=
  fun a0 a1 a2 => G1 433 2 5 6 lt56 lt69 a0 a1 a2

theorem c159 : E m 3 2 3 → W m 433 3 2 → False :=
  fun a0 a1 => G3 433 3 2 3 lt23 lt39 a0 (f1 h) a1

theorem c160 : E m 3 4 5 → ¬ W m 433 3 4 → False :=
  fun a0 a1 => G0 433 3 4 5 lt45 lt59 a0 (f2 h) a1

theorem c161 : E m 3 4 5 → ¬ W m 433 3 5 → False :=
  fun a0 a1 => G1 433 3 4 5 lt45 lt59 a0 (f2 h) a1

theorem c162 : E m 0 4 5 → W m 408 1 4 → False :=
  fun a0 a1 => G1 408 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c163 : E m 0 5 6 → W m 408 1 5 → False :=
  fun a0 a1 => G0 408 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c164 : E m 0 5 6 → W m 408 1 6 → False :=
  fun a0 a1 => G5 408 0 5 6 lt56 lt69 a0 a1 bitZero bitZero

theorem c165 : W m 408 1 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 => b5 (t := 0) (rises (r := 408) (i := 6) (b := 3) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c166 : E m 1 4 6 → W m 408 2 4 → ¬ W m 408 1 6 → False :=
  fun a0 a1 a2 => G1 408 1 4 6 lt46 lt69 a0 a1 a2

theorem c167 : E m 1 4 6 → W m 408 2 6 → ¬ W m 408 1 4 → ¬ W m 408 1 6 → False :=
  fun a0 a1 a2 a3 => G5 408 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c168 : ¬ W m 408 1 5 → W m 408 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 => b6 (t := 1) (rises (r := 408) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c169 : E m 2 4 5 → W m 408 3 5 → ¬ W m 408 2 4 → ¬ W m 408 2 5 → False :=
  fun a0 a1 a2 a3 => G5 408 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c170 : E m 2 5 6 → W m 408 3 5 → ¬ W m 408 2 6 → False :=
  fun a0 a1 a2 => G1 408 2 5 6 lt56 lt69 a0 a1 a2

theorem c171 : ¬ W m 408 2 6 → W m 408 3 6 → ¬ E m 2 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b5 (t := 2) (rises (r := 408) (i := 6) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c172 : E m 3 5 6 → ¬ W m 408 3 6 → False :=
  fun a0 a1 => G1 408 3 5 6 lt56 lt69 a0 (f3 h) a1

theorem c173 : ¬ W m 408 3 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 => b6 (t := 3) (rises (r := 408) (i := 5) (b := 3) (by decide) (by decide) a0 (f3 h)) a1 a2

theorem c174 : E m 0 3 6 → W m 444 1 3 → False :=
  fun a0 a1 => G1 444 0 3 6 lt36 lt69 a0 a1 bitZero

theorem c175 : E m 0 4 6 → W m 444 1 4 → False :=
  fun a0 a1 => G1 444 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c176 : E m 0 5 6 → W m 444 1 5 → False :=
  fun a0 a1 => G1 444 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c177 : W m 444 1 6 → ¬ E m 0 2 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b7 (t := 0) (rises (r := 444) (i := 6) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c178 : E m 1 3 4 → W m 444 2 3 → ¬ W m 444 1 4 → False :=
  fun a0 a1 a2 => G1 444 1 3 4 lt34 lt49 a0 a1 a2

theorem c179 : E m 1 3 5 → W m 444 2 3 → ¬ W m 444 1 3 → False :=
  fun a0 a1 a2 => G0 444 1 3 5 lt35 lt59 a0 a1 a2

theorem c180 : E m 1 3 5 → W m 444 2 3 → ¬ W m 444 1 5 → False :=
  fun a0 a1 a2 => G1 444 1 3 5 lt35 lt59 a0 a1 a2

theorem c181 : E m 1 4 5 → W m 444 2 4 → ¬ W m 444 1 4 → False :=
  fun a0 a1 a2 => G0 444 1 4 5 lt45 lt59 a0 a1 a2

theorem c182 : E m 1 4 5 → W m 444 2 4 → ¬ W m 444 1 5 → False :=
  fun a0 a1 a2 => G1 444 1 4 5 lt45 lt59 a0 a1 a2

theorem c183 : E m 1 4 6 → W m 444 2 4 → ¬ W m 444 1 6 → False :=
  fun a0 a1 a2 => G1 444 1 4 6 lt46 lt69 a0 a1 a2

theorem c184 : E m 1 5 6 → W m 444 2 5 → ¬ W m 444 1 5 → False :=
  fun a0 a1 a2 => G0 444 1 5 6 lt56 lt69 a0 a1 a2

theorem c185 : E m 1 5 6 → W m 444 2 5 → ¬ W m 444 1 6 → False :=
  fun a0 a1 a2 => G1 444 1 5 6 lt56 lt69 a0 a1 a2

theorem c186 : ¬ W m 444 1 3 → W m 444 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b8 (t := 1) (rises (r := 444) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c187 : ¬ W m 444 1 4 → W m 444 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b9 (t := 1) (rises (r := 444) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c188 : ¬ W m 444 1 5 → W m 444 2 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 1) (rises (r := 444) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c189 : E m 2 3 4 → W m 444 3 3 → ¬ W m 444 2 4 → False :=
  fun a0 a1 a2 => G1 444 2 3 4 lt34 lt49 a0 a1 a2

theorem c190 : E m 2 3 5 → W m 444 3 3 → ¬ W m 444 2 3 → False :=
  fun a0 a1 a2 => G0 444 2 3 5 lt35 lt59 a0 a1 a2

theorem c191 : E m 2 4 5 → W m 444 3 4 → ¬ W m 444 2 5 → False :=
  fun a0 a1 a2 => G1 444 2 4 5 lt45 lt59 a0 a1 a2

theorem c192 : ¬ W m 444 2 3 → W m 444 3 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b8 (t := 2) (rises (r := 444) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c193 : ¬ W m 444 2 4 → W m 444 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b9 (t := 2) (rises (r := 444) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c194 : E m 3 3 4 → ¬ W m 444 3 3 → False :=
  fun a0 a1 => G0 444 3 3 4 lt34 lt49 a0 (f4 h) a1

theorem c195 : E m 3 3 4 → ¬ W m 444 3 4 → False :=
  fun a0 a1 => G1 444 3 3 4 lt34 lt49 a0 (f4 h) a1

theorem c196 : ¬ W m 444 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b8 (t := 3) (rises (r := 444) (i := 3) (b := 2) (by decide) (by decide) a0 (f4 h)) a1

theorem c197 : E m 0 2 3 → ¬ W m 468 1 3 → False :=
  fun a0 a1 => G3 468 0 2 3 lt23 lt39 a0 a1 rfl

theorem c198 : E m 0 2 4 → ¬ W m 468 1 2 → False :=
  fun a0 a1 => G2 468 0 2 4 lt24 lt49 a0 a1 rfl rfl

theorem c199 : E m 0 3 5 → W m 468 1 5 → False :=
  fun a0 a1 => G5 468 0 3 5 lt35 lt59 a0 a1 bitZero bitZero

theorem c200 : E m 0 4 5 → W m 468 1 4 → False :=
  fun a0 a1 => G1 468 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c201 : ¬ W m 468 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → False :=
  fun a0 a1 a2 a3 => b11 (t := 0) (drops (r := 468) (i := 2) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c202 : W m 468 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b8 (t := 0) (rises (r := 468) (i := 3) (b := 2) (by decide) (by decide) bitZero a0) a1

theorem c203 : ¬ W m 468 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b12 (t := 0) (drops (r := 468) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c204 : W m 468 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 => b10 (t := 0) (rises (r := 468) (i := 5) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c205 : E m 1 2 3 → ¬ W m 468 2 3 → W m 468 1 2 → False :=
  fun a0 a1 a2 => G3 468 1 2 3 lt23 lt39 a0 a1 a2

theorem c206 : E m 1 2 4 → ¬ W m 468 2 2 → W m 468 1 2 → W m 468 1 4 → False :=
  fun a0 a1 a2 a3 => G2 468 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c207 : E m 1 3 4 → W m 468 2 4 → ¬ W m 468 1 3 → ¬ W m 468 1 4 → False :=
  fun a0 a1 a2 a3 => G5 468 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c208 : E m 1 3 5 → W m 468 2 3 → ¬ W m 468 1 5 → False :=
  fun a0 a1 a2 => G1 468 1 3 5 lt35 lt59 a0 a1 a2

theorem c209 : E m 1 3 5 → W m 468 2 5 → ¬ W m 468 1 3 → ¬ W m 468 1 5 → False :=
  fun a0 a1 a2 a3 => G5 468 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c210 : E m 1 4 5 → W m 468 2 4 → ¬ W m 468 1 5 → False :=
  fun a0 a1 a2 => G1 468 1 4 5 lt45 lt59 a0 a1 a2

theorem c211 : W m 468 1 2 → ¬ W m 468 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b11 (t := 1) (drops (r := 468) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c212 : W m 468 1 3 → ¬ W m 468 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b13 (t := 1) (drops (r := 468) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c213 : ¬ W m 468 1 3 → W m 468 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b8 (t := 1) (rises (r := 468) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c214 : W m 468 1 4 → ¬ W m 468 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b12 (t := 1) (drops (r := 468) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c215 : ¬ W m 468 1 5 → W m 468 2 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 1) (rises (r := 468) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c216 : E m 2 2 3 → W m 468 3 2 → ¬ W m 468 2 3 → False :=
  fun a0 a1 a2 => G1 468 2 2 3 lt23 lt39 a0 a1 a2

theorem c217 : E m 2 2 3 → ¬ W m 468 3 3 → W m 468 2 2 → False :=
  fun a0 a1 a2 => G3 468 2 2 3 lt23 lt39 a0 a1 a2

theorem c218 : E m 2 3 4 → ¬ W m 468 3 3 → W m 468 2 3 → W m 468 2 4 → False :=
  fun a0 a1 a2 a3 => G2 468 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c219 : E m 2 3 5 → W m 468 3 5 → ¬ W m 468 2 3 → ¬ W m 468 2 5 → False :=
  fun a0 a1 a2 a3 => G5 468 2 3 5 lt35 lt59 a0 a1 a2 a3

theorem c220 : E m 2 4 5 → W m 468 3 4 → ¬ W m 468 2 5 → False :=
  fun a0 a1 a2 => G1 468 2 4 5 lt45 lt59 a0 a1 a2

theorem c221 : W m 468 2 3 → ¬ W m 468 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b13 (t := 2) (drops (r := 468) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c222 : ¬ W m 468 2 4 → W m 468 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b9 (t := 2) (rises (r := 468) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c223 : ¬ W m 468 2 5 → W m 468 3 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 2) (rises (r := 468) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c224 : E m 3 2 4 → ¬ W m 468 3 2 → ¬ W m 468 3 4 → False :=
  fun a0 a1 a2 => G5 468 3 2 4 lt24 lt49 a0 (f5 h) a1 a2

theorem c225 : E m 3 4 5 → ¬ W m 468 3 4 → False :=
  fun a0 a1 => G0 468 3 4 5 lt45 lt59 a0 (f5 h) a1

theorem c226 : E m 3 4 5 → ¬ W m 468 3 5 → False :=
  fun a0 a1 => G1 468 3 4 5 lt45 lt59 a0 (f5 h) a1

theorem c227 : W m 468 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b13 (t := 3) (drops (r := 468) (i := 3) (b := 5) (by decide) (by decide) a0 (f6 h)) a1 a2

theorem c228 : ¬ W m 468 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b9 (t := 3) (rises (r := 468) (i := 4) (b := 2) (by decide) (by decide) a0 (f5 h)) a1 a2

theorem c229 : E m 0 2 3 → W m 486 1 2 → False :=
  fun a0 a1 => G1 486 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c230 : ¬ W m 486 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → False :=
  fun a0 a1 a2 a3 => b14 (t := 0) (drops (r := 486) (i := 1) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c231 : W m 486 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b0 (t := 0) (rises (r := 486) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c232 : W m 486 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b3 (t := 0) (rises (r := 486) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c233 : E m 1 1 2 → ¬ W m 486 2 2 → W m 486 1 1 → False :=
  fun a0 a1 a2 => G3 486 1 1 2 lt12 lt29 a0 a1 a2

theorem c234 : E m 1 2 3 → W m 486 2 2 → ¬ W m 486 1 3 → False :=
  fun a0 a1 a2 => G1 486 1 2 3 lt23 lt39 a0 a1 a2

theorem c235 : E m 1 2 4 → W m 486 2 4 → ¬ W m 486 1 2 → ¬ W m 486 1 4 → False :=
  fun a0 a1 a2 a3 => G5 486 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c236 : E m 1 3 4 → W m 486 2 3 → ¬ W m 486 1 4 → False :=
  fun a0 a1 a2 => G1 486 1 3 4 lt34 lt49 a0 a1 a2

theorem c237 : E m 1 3 4 → W m 486 2 4 → ¬ W m 486 1 3 → ¬ W m 486 1 4 → False :=
  fun a0 a1 a2 a3 => G5 486 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c238 : ¬ W m 486 1 2 → W m 486 2 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b2 (t := 1) (rises (r := 486) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c239 : ¬ W m 486 1 4 → W m 486 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b3 (t := 1) (rises (r := 486) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c240 : E m 2 2 3 → W m 486 3 3 → ¬ W m 486 2 2 → ¬ W m 486 2 3 → False :=
  fun a0 a1 a2 a3 => G5 486 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c241 : E m 2 2 4 → W m 486 3 4 → ¬ W m 486 2 2 → ¬ W m 486 2 4 → False :=
  fun a0 a1 a2 a3 => G5 486 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c242 : ¬ W m 486 2 4 → W m 486 3 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b3 (t := 2) (rises (r := 486) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c243 : E m 3 3 4 → ¬ W m 486 3 3 → False :=
  fun a0 a1 => G0 486 3 3 4 lt34 lt49 a0 (f7 h) a1

theorem c244 : E m 3 3 4 → ¬ W m 486 3 4 → False :=
  fun a0 a1 => G1 486 3 3 4 lt34 lt49 a0 (f7 h) a1

theorem c245 : E m 0 2 3 → ¬ W m 484 1 3 → False :=
  fun a0 a1 => G3 484 0 2 3 lt23 lt39 a0 a1 rfl

theorem c246 : ¬ W m 484 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b15 (t := 0) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c247 : W m 484 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b8 (t := 0) (rises (r := 484) (i := 3) (b := 2) (by decide) (by decide) bitZero a0) a1

theorem c248 : W m 484 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b9 (t := 0) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c249 : E m 1 2 3 → ¬ W m 484 2 3 → W m 484 1 2 → False :=
  fun a0 a1 a2 => G3 484 1 2 3 lt23 lt39 a0 a1 a2

theorem c250 : E m 1 3 4 → W m 484 2 4 → ¬ W m 484 1 3 → ¬ W m 484 1 4 → False :=
  fun a0 a1 a2 a3 => G5 484 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c251 : W m 484 1 2 → ¬ W m 484 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b15 (t := 1) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c252 : W m 484 1 3 → ¬ W m 484 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b16 (t := 1) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c253 : ¬ W m 484 1 4 → W m 484 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b9 (t := 1) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c254 : E m 2 2 3 → ¬ W m 484 3 3 → W m 484 2 2 → False :=
  fun a0 a1 a2 => G3 484 2 2 3 lt23 lt39 a0 a1 a2

theorem c255 : E m 2 2 3 → ¬ W m 484 3 3 → W m 484 2 3 → False :=
  fun a0 a1 a2 => G4 484 2 2 3 lt23 lt39 a0 a1 a2

theorem c256 : W m 484 2 2 → ¬ W m 484 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b15 (t := 2) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c257 : W m 484 2 3 → ¬ W m 484 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b16 (t := 2) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c258 : ¬ W m 484 2 4 → W m 484 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b9 (t := 2) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c259 : E m 3 2 3 → W m 484 3 2 → False :=
  fun a0 a1 => G3 484 3 2 3 lt23 lt39 a0 (f8 h) a1

theorem c260 : W m 484 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b16 (t := 3) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 (f8 h)) a1

theorem c261 : ¬ W m 484 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b9 (t := 3) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 (f9 h)) a1 a2

theorem c262 : E m 0 4 5 → W m 405 1 4 → False :=
  fun a0 a1 => G1 405 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c263 : E m 0 5 6 → W m 405 1 5 → False :=
  fun a0 a1 => G0 405 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c264 : E m 0 5 6 → W m 405 1 6 → False :=
  fun a0 a1 => G5 405 0 5 6 lt56 lt69 a0 a1 bitZero bitZero

theorem c265 : E m 1 2 5 → W m 405 2 2 → ¬ W m 405 1 5 → False :=
  fun a0 a1 a2 => G1 405 1 2 5 lt25 lt59 a0 a1 a2

theorem c266 : E m 1 3 5 → W m 405 2 3 → ¬ W m 405 1 5 → False :=
  fun a0 a1 a2 => G1 405 1 3 5 lt35 lt59 a0 a1 a2

theorem c267 : E m 1 4 6 → W m 405 2 4 → ¬ W m 405 1 4 → False :=
  fun a0 a1 a2 => G0 405 1 4 6 lt46 lt69 a0 a1 a2

theorem c268 : E m 1 4 6 → W m 405 2 4 → ¬ W m 405 1 6 → False :=
  fun a0 a1 a2 => G1 405 1 4 6 lt46 lt69 a0 a1 a2

theorem c269 : E m 2 2 4 → W m 405 3 4 → ¬ W m 405 2 2 → ¬ W m 405 2 4 → False :=
  fun a0 a1 a2 a3 => G5 405 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c270 : E m 2 3 4 → W m 405 3 4 → ¬ W m 405 2 3 → ¬ W m 405 2 4 → False :=
  fun a0 a1 a2 a3 => G5 405 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c271 : E m 2 4 5 → W m 405 3 4 → ¬ W m 405 2 4 → False :=
  fun a0 a1 a2 => G0 405 2 4 5 lt45 lt59 a0 a1 a2

theorem c272 : E m 3 4 5 → ¬ W m 405 3 4 → False :=
  fun a0 a1 => G0 405 3 4 5 lt45 lt59 a0 (f10 h) a1

theorem c273 : E m 3 4 6 → ¬ W m 405 3 4 → False :=
  fun a0 a1 => G0 405 3 4 6 lt46 lt69 a0 (f10 h) a1

theorem c274 : E m 0 2 3 → ¬ W m 452 1 3 → False :=
  fun a0 a1 => G3 452 0 2 3 lt23 lt39 a0 a1 rfl

theorem c275 : E m 0 4 5 → W m 452 1 5 → False :=
  fun a0 a1 => G5 452 0 4 5 lt45 lt59 a0 a1 bitZero bitZero

theorem c276 : ¬ W m 452 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → False :=
  fun a0 a1 a2 a3 => b11 (t := 0) (drops (r := 452) (i := 2) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c277 : E m 1 2 4 → ¬ W m 452 2 4 → W m 452 1 2 → False :=
  fun a0 a1 a2 => G3 452 1 2 4 lt24 lt49 a0 a1 a2

theorem c278 : E m 1 3 4 → ¬ W m 452 2 4 → W m 452 1 3 → False :=
  fun a0 a1 a2 => G3 452 1 3 4 lt34 lt49 a0 a1 a2

theorem c279 : W m 452 1 3 → ¬ W m 452 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b13 (t := 1) (drops (r := 452) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c280 : ¬ W m 452 1 5 → W m 452 2 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 1) (rises (r := 452) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c281 : W m 452 2 3 → ¬ W m 452 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b13 (t := 2) (drops (r := 452) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c282 : W m 452 2 4 → ¬ W m 452 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b12 (t := 2) (drops (r := 452) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c283 : ¬ W m 452 2 5 → W m 452 3 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 2) (rises (r := 452) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c284 : E m 3 3 4 → W m 452 3 3 → False :=
  fun a0 a1 => G3 452 3 3 4 lt34 lt49 a0 (f11 h) a1

theorem c285 : W m 452 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b12 (t := 3) (drops (r := 452) (i := 4) (b := 5) (by decide) (by decide) a0 (f11 h)) a1

theorem c286 : ¬ W m 452 3 5 → ¬ E m 3 2 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 a3 => b10 (t := 3) (rises (r := 452) (i := 5) (b := 2) (by decide) (by decide) a0 (f12 h)) a1 a2 a3

theorem c287 : E m 0 4 6 → W m 440 1 4 → False :=
  fun a0 a1 => G1 440 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c288 : E m 0 5 6 → W m 440 1 5 → False :=
  fun a0 a1 => G1 440 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c289 : W m 440 1 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 => b5 (t := 0) (rises (r := 440) (i := 6) (b := 3) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c290 : E m 1 4 5 → W m 440 2 4 → ¬ W m 440 1 4 → False :=
  fun a0 a1 a2 => G0 440 1 4 5 lt45 lt59 a0 a1 a2

theorem c291 : E m 1 4 5 → W m 440 2 4 → ¬ W m 440 1 5 → False :=
  fun a0 a1 a2 => G1 440 1 4 5 lt45 lt59 a0 a1 a2

theorem c292 : E m 1 4 6 → W m 440 2 4 → ¬ W m 440 1 4 → False :=
  fun a0 a1 a2 => G0 440 1 4 6 lt46 lt69 a0 a1 a2

theorem c293 : E m 1 4 6 → W m 440 2 4 → ¬ W m 440 1 6 → False :=
  fun a0 a1 a2 => G1 440 1 4 6 lt46 lt69 a0 a1 a2

theorem c294 : E m 1 5 6 → W m 440 2 5 → ¬ W m 440 1 5 → False :=
  fun a0 a1 a2 => G0 440 1 5 6 lt56 lt69 a0 a1 a2

theorem c295 : E m 1 5 6 → W m 440 2 5 → ¬ W m 440 1 6 → False :=
  fun a0 a1 a2 => G1 440 1 5 6 lt56 lt69 a0 a1 a2

theorem c296 : ¬ W m 440 1 4 → W m 440 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b17 (t := 1) (rises (r := 440) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c297 : ¬ W m 440 1 5 → W m 440 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 => b6 (t := 1) (rises (r := 440) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c298 : ¬ W m 440 1 6 → W m 440 2 6 → ¬ E m 1 3 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b5 (t := 1) (rises (r := 440) (i := 6) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c299 : E m 2 4 5 → W m 440 3 4 → ¬ W m 440 2 4 → False :=
  fun a0 a1 a2 => G0 440 2 4 5 lt45 lt59 a0 a1 a2

theorem c300 : E m 2 4 5 → W m 440 3 4 → ¬ W m 440 2 5 → False :=
  fun a0 a1 a2 => G1 440 2 4 5 lt45 lt59 a0 a1 a2

theorem c301 : E m 2 4 6 → W m 440 3 4 → ¬ W m 440 2 6 → False :=
  fun a0 a1 a2 => G1 440 2 4 6 lt46 lt69 a0 a1 a2

theorem c302 : E m 2 5 6 → W m 440 3 5 → ¬ W m 440 2 5 → False :=
  fun a0 a1 a2 => G0 440 2 5 6 lt56 lt69 a0 a1 a2

theorem c303 : E m 2 5 6 → W m 440 3 5 → ¬ W m 440 2 6 → False :=
  fun a0 a1 a2 => G1 440 2 5 6 lt56 lt69 a0 a1 a2

theorem c304 : ¬ W m 440 2 4 → W m 440 3 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b17 (t := 2) (rises (r := 440) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c305 : ¬ W m 440 2 5 → W m 440 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b6 (t := 2) (rises (r := 440) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c306 : E m 3 4 5 → ¬ W m 440 3 4 → False :=
  fun a0 a1 => G0 440 3 4 5 lt45 lt59 a0 (f13 h) a1

theorem c307 : E m 3 4 5 → ¬ W m 440 3 5 → False :=
  fun a0 a1 => G1 440 3 4 5 lt45 lt59 a0 (f13 h) a1

theorem c308 : ¬ W m 440 3 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b17 (t := 3) (rises (r := 440) (i := 4) (b := 3) (by decide) (by decide) a0 (f13 h)) a1

theorem c309 : E m 0 2 3 → ¬ W m 388 1 3 → False :=
  fun a0 a1 => G3 388 0 2 3 lt23 lt39 a0 a1 rfl

theorem c310 : E m 0 2 5 → ¬ W m 388 1 5 → False :=
  fun a0 a1 => G3 388 0 2 5 lt25 lt59 a0 a1 rfl

theorem c311 : ¬ W m 388 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → False :=
  fun a0 a1 a2 a3 a4 => b18 (t := 0) (drops (r := 388) (i := 2) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c312 : E m 1 2 4 → ¬ W m 388 2 4 → W m 388 1 2 → False :=
  fun a0 a1 a2 => G3 388 1 2 4 lt24 lt49 a0 a1 a2

theorem c313 : E m 1 3 4 → ¬ W m 388 2 4 → W m 388 1 3 → False :=
  fun a0 a1 a2 => G3 388 1 3 4 lt34 lt49 a0 a1 a2

theorem c314 : E m 1 3 5 → ¬ W m 388 2 5 → W m 388 1 3 → False :=
  fun a0 a1 a2 => G3 388 1 3 5 lt35 lt59 a0 a1 a2

theorem c315 : W m 388 1 2 → ¬ W m 388 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b18 (t := 1) (drops (r := 388) (i := 2) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c316 : W m 388 1 3 → ¬ W m 388 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b19 (t := 1) (drops (r := 388) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c317 : W m 388 1 5 → ¬ W m 388 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b20 (t := 1) (drops (r := 388) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c318 : E m 2 2 4 → ¬ W m 388 3 4 → W m 388 2 2 → False :=
  fun a0 a1 a2 => G3 388 2 2 4 lt24 lt49 a0 a1 a2

theorem c319 : E m 2 3 5 → ¬ W m 388 3 5 → W m 388 2 3 → False :=
  fun a0 a1 a2 => G3 388 2 3 5 lt35 lt59 a0 a1 a2

theorem c320 : E m 2 4 5 → ¬ W m 388 3 5 → W m 388 2 4 → False :=
  fun a0 a1 a2 => G3 388 2 4 5 lt45 lt59 a0 a1 a2

theorem c321 : W m 388 2 4 → ¬ W m 388 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b4 (t := 2) (drops (r := 388) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c322 : W m 388 2 5 → ¬ W m 388 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b20 (t := 2) (drops (r := 388) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c323 : E m 3 4 5 → W m 388 3 4 → False :=
  fun a0 a1 => G3 388 3 4 5 lt45 lt59 a0 (f14 h) a1

theorem c324 : W m 388 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b20 (t := 3) (drops (r := 388) (i := 5) (b := 6) (by decide) (by decide) a0 (f14 h)) a1

theorem c325 : E m 0 2 4 → ¬ W m 148 1 2 → False :=
  fun a0 a1 => G2 148 0 2 4 lt24 lt49 a0 a1 rfl rfl

theorem c326 : E m 0 2 5 → ¬ W m 148 1 5 → False :=
  fun a0 a1 => G3 148 0 2 5 lt25 lt59 a0 a1 rfl

theorem c327 : E m 0 4 7 → ¬ W m 148 1 4 → False :=
  fun a0 a1 => G2 148 0 4 7 lt47 lt79 a0 a1 rfl rfl

theorem c328 : E m 1 2 3 → ¬ W m 148 2 3 → W m 148 1 2 → False :=
  fun a0 a1 a2 => G3 148 1 2 3 lt23 lt39 a0 a1 a2

theorem c329 : E m 1 2 5 → ¬ W m 148 2 5 → W m 148 1 2 → False :=
  fun a0 a1 a2 => G3 148 1 2 5 lt25 lt59 a0 a1 a2

theorem c330 : E m 1 4 5 → ¬ W m 148 2 4 → W m 148 1 4 → W m 148 1 5 → False :=
  fun a0 a1 a2 a3 => G2 148 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c331 : E m 2 3 4 → ¬ W m 148 3 4 → W m 148 2 4 → False :=
  fun a0 a1 a2 => G4 148 2 3 4 lt34 lt49 a0 a1 a2

theorem c332 : E m 2 3 5 → ¬ W m 148 3 5 → W m 148 2 3 → False :=
  fun a0 a1 a2 => G3 148 2 3 5 lt35 lt59 a0 a1 a2

theorem c333 : E m 2 3 5 → ¬ W m 148 3 5 → W m 148 2 5 → False :=
  fun a0 a1 a2 => G4 148 2 3 5 lt35 lt59 a0 a1 a2

theorem c334 : E m 3 4 5 → W m 148 3 4 → False :=
  fun a0 a1 => G3 148 3 4 5 lt45 lt59 a0 (f15 h) a1

theorem c335 : E m 3 4 5 → W m 148 3 5 → False :=
  fun a0 a1 => G4 148 3 4 5 lt45 lt59 a0 (f15 h) a1

theorem c336 : E m 0 3 4 → ¬ W m 472 1 3 → False :=
  fun a0 a1 => G2 472 0 3 4 lt34 lt49 a0 a1 rfl rfl

theorem c337 : E m 0 4 5 → W m 472 1 4 → False :=
  fun a0 a1 => G1 472 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c338 : ¬ W m 472 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → False :=
  fun a0 a1 a2 => b13 (t := 0) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) rfl a0) a1 a2

theorem c339 : ¬ W m 472 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b12 (t := 0) (drops (r := 472) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c340 : W m 472 1 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 => b6 (t := 0) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) bitZero a0) a1 a2

theorem c341 : E m 1 4 5 → W m 472 2 4 → ¬ W m 472 1 5 → False :=
  fun a0 a1 a2 => G1 472 1 4 5 lt45 lt59 a0 a1 a2

theorem c342 : W m 472 1 3 → ¬ W m 472 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b13 (t := 1) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c343 : W m 472 1 4 → ¬ W m 472 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b12 (t := 1) (drops (r := 472) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c344 : ¬ W m 472 1 4 → W m 472 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b17 (t := 1) (rises (r := 472) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c345 : ¬ W m 472 1 5 → W m 472 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 => b6 (t := 1) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c346 : E m 2 3 4 → ¬ W m 472 3 3 → W m 472 2 3 → W m 472 2 4 → False :=
  fun a0 a1 a2 a3 => G2 472 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c347 : E m 2 4 5 → W m 472 3 4 → ¬ W m 472 2 4 → False :=
  fun a0 a1 a2 => G0 472 2 4 5 lt45 lt59 a0 a1 a2

theorem c348 : E m 2 4 5 → W m 472 3 4 → ¬ W m 472 2 5 → False :=
  fun a0 a1 a2 => G1 472 2 4 5 lt45 lt59 a0 a1 a2

theorem c349 : W m 472 2 3 → ¬ W m 472 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b13 (t := 2) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c350 : ¬ W m 472 2 4 → W m 472 3 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b17 (t := 2) (rises (r := 472) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c351 : ¬ W m 472 2 5 → W m 472 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b6 (t := 2) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c352 : E m 3 4 5 → ¬ W m 472 3 4 → False :=
  fun a0 a1 => G0 472 3 4 5 lt45 lt59 a0 (f16 h) a1

theorem c353 : E m 3 4 5 → ¬ W m 472 3 5 → False :=
  fun a0 a1 => G1 472 3 4 5 lt45 lt59 a0 (f16 h) a1

theorem c354 : W m 472 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b13 (t := 3) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) a0 (f17 h)) a1 a2

theorem c355 : ¬ W m 472 3 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b17 (t := 3) (rises (r := 472) (i := 4) (b := 3) (by decide) (by decide) a0 (f16 h)) a1

theorem c356 : W m 454 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b3 (t := 0) (rises (r := 454) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c357 : W m 454 1 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b1 (t := 0) (rises (r := 454) (i := 5) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c358 : E m 1 4 5 → W m 454 2 5 → ¬ W m 454 1 4 → ¬ W m 454 1 5 → False :=
  fun a0 a1 a2 a3 => G5 454 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c359 : ¬ W m 454 2 5 → W m 454 3 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b1 (t := 2) (rises (r := 454) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c360 : E m 3 4 5 → ¬ W m 454 3 5 → False :=
  fun a0 a1 => G1 454 3 4 5 lt45 lt59 a0 (f18 h) a1

theorem c361 : E m 0 2 4 → ¬ W m 412 1 2 → False :=
  fun a0 a1 => G2 412 0 2 4 lt24 lt49 a0 a1 rfl rfl

theorem c362 : E m 0 3 5 → W m 412 1 3 → False :=
  fun a0 a1 => G1 412 0 3 5 lt35 lt59 a0 a1 bitZero

theorem c363 : E m 0 3 6 → W m 412 1 3 → False :=
  fun a0 a1 => G1 412 0 3 6 lt36 lt69 a0 a1 bitZero

theorem c364 : E m 0 4 5 → W m 412 1 4 → False :=
  fun a0 a1 => G1 412 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c365 : E m 0 4 6 → W m 412 1 4 → False :=
  fun a0 a1 => G1 412 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c366 : ¬ W m 412 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → False :=
  fun a0 a1 a2 a3 => b19 (t := 0) (drops (r := 412) (i := 3) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c367 : W m 412 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 => b10 (t := 0) (rises (r := 412) (i := 5) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c368 : W m 412 1 6 → ¬ E m 0 2 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b7 (t := 0) (rises (r := 412) (i := 6) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c369 : E m 1 3 4 → W m 412 2 4 → ¬ W m 412 1 3 → ¬ W m 412 1 4 → False :=
  fun a0 a1 a2 a3 => G5 412 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c370 : E m 1 3 5 → W m 412 2 3 → ¬ W m 412 1 5 → False :=
  fun a0 a1 a2 => G1 412 1 3 5 lt35 lt59 a0 a1 a2

theorem c371 : E m 1 3 5 → ¬ W m 412 2 5 → W m 412 1 3 → False :=
  fun a0 a1 a2 => G3 412 1 3 5 lt35 lt59 a0 a1 a2

theorem c372 : E m 1 3 6 → W m 412 2 6 → ¬ W m 412 1 3 → ¬ W m 412 1 6 → False :=
  fun a0 a1 a2 a3 => G5 412 1 3 6 lt36 lt69 a0 a1 a2 a3

theorem c373 : E m 1 4 6 → W m 412 2 4 → ¬ W m 412 1 6 → False :=
  fun a0 a1 a2 => G1 412 1 4 6 lt46 lt69 a0 a1 a2

theorem c374 : W m 412 1 2 → ¬ W m 412 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b18 (t := 1) (drops (r := 412) (i := 2) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c375 : E m 2 2 5 → ¬ W m 412 3 2 → W m 412 2 2 → W m 412 2 5 → False :=
  fun a0 a1 a2 a3 => G2 412 2 2 5 lt25 lt59 a0 a1 a2 a3

theorem c376 : E m 2 3 4 → W m 412 3 4 → ¬ W m 412 2 3 → ¬ W m 412 2 4 → False :=
  fun a0 a1 a2 a3 => G5 412 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c377 : E m 2 4 5 → W m 412 3 4 → ¬ W m 412 2 4 → False :=
  fun a0 a1 a2 => G0 412 2 4 5 lt45 lt59 a0 a1 a2

theorem c378 : E m 2 5 6 → W m 412 3 5 → ¬ W m 412 2 6 → False :=
  fun a0 a1 a2 => G1 412 2 5 6 lt56 lt69 a0 a1 a2

theorem c379 : ¬ W m 412 2 4 → W m 412 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b9 (t := 2) (rises (r := 412) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c380 : E m 3 2 3 → W m 412 3 2 → False :=
  fun a0 a1 => G3 412 3 2 3 lt23 lt39 a0 (f19 h) a1

theorem c381 : E m 3 4 5 → ¬ W m 412 3 4 → False :=
  fun a0 a1 => G0 412 3 4 5 lt45 lt59 a0 (f20 h) a1

theorem c382 : E m 3 4 5 → ¬ W m 412 3 5 → False :=
  fun a0 a1 => G1 412 3 4 5 lt45 lt59 a0 (f20 h) a1

theorem c383 : ¬ W m 412 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b9 (t := 3) (rises (r := 412) (i := 4) (b := 2) (by decide) (by decide) a0 (f20 h)) a1 a2

theorem c384 : E m 0 1 3 → W m 469 1 3 → False :=
  fun a0 a1 => G5 469 0 1 3 lt13 lt39 a0 a1 bitZero bitZero

theorem c385 : E m 0 4 5 → W m 469 1 4 → False :=
  fun a0 a1 => G1 469 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c386 : W m 469 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b21 (t := 0) (rises (r := 469) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c387 : W m 469 1 5 → ¬ E m 0 0 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b22 (t := 0) (rises (r := 469) (i := 5) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c388 : E m 1 2 3 → W m 469 2 2 → ¬ W m 469 1 3 → False :=
  fun a0 a1 a2 => G1 469 1 2 3 lt23 lt39 a0 a1 a2

theorem c389 : E m 1 3 4 → W m 469 2 4 → ¬ W m 469 1 3 → ¬ W m 469 1 4 → False :=
  fun a0 a1 a2 a3 => G5 469 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c390 : E m 1 3 5 → W m 469 2 5 → ¬ W m 469 1 3 → ¬ W m 469 1 5 → False :=
  fun a0 a1 a2 a3 => G5 469 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c391 : ¬ W m 469 1 4 → W m 469 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b23 (t := 1) (rises (r := 469) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c392 : E m 2 2 4 → W m 469 3 4 → ¬ W m 469 2 2 → ¬ W m 469 2 4 → False :=
  fun a0 a1 a2 a3 => G5 469 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c393 : E m 2 4 5 → W m 469 3 4 → ¬ W m 469 2 5 → False :=
  fun a0 a1 a2 => G1 469 2 4 5 lt45 lt59 a0 a1 a2

theorem c394 : ¬ W m 469 2 4 → W m 469 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b23 (t := 2) (rises (r := 469) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c395 : E m 3 3 4 → ¬ W m 469 3 4 → False :=
  fun a0 a1 => G1 469 3 3 4 lt34 lt49 a0 (f21 h) a1

theorem c396 : E m 0 1 2 → W m 441 1 2 → False :=
  fun a0 a1 => G5 441 0 1 2 lt12 lt29 a0 a1 bitZero bitZero

theorem c397 : E m 0 1 4 → W m 441 1 1 → False :=
  fun a0 a1 => G0 441 0 1 4 lt14 lt49 a0 a1 bitZero

theorem c398 : E m 0 2 3 → W m 441 1 2 → False :=
  fun a0 a1 => G0 441 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c399 : E m 0 2 4 → W m 441 1 2 → False :=
  fun a0 a1 => G0 441 0 2 4 lt24 lt49 a0 a1 bitZero

theorem c400 : E m 0 2 5 → W m 441 1 2 → False :=
  fun a0 a1 => G0 441 0 2 5 lt25 lt59 a0 a1 bitZero

theorem c401 : E m 0 2 6 → W m 441 1 6 → False :=
  fun a0 a1 => G5 441 0 2 6 lt26 lt69 a0 a1 bitZero bitZero

theorem c402 : E m 0 4 6 → W m 441 1 4 → False :=
  fun a0 a1 => G1 441 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c403 : E m 0 5 6 → W m 441 1 5 → False :=
  fun a0 a1 => G1 441 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c404 : W m 441 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b24 (t := 0) (rises (r := 441) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c405 : W m 441 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b25 (t := 0) (rises (r := 441) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c406 : E m 1 1 2 → W m 441 2 2 → ¬ W m 441 1 1 → ¬ W m 441 1 2 → False :=
  fun a0 a1 a2 a3 => G5 441 1 1 2 lt12 lt29 a0 a1 a2 a3

theorem c407 : E m 1 2 4 → W m 441 2 4 → ¬ W m 441 1 2 → ¬ W m 441 1 4 → False :=
  fun a0 a1 a2 a3 => G5 441 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c408 : E m 1 2 5 → W m 441 2 5 → ¬ W m 441 1 2 → ¬ W m 441 1 5 → False :=
  fun a0 a1 a2 a3 => G5 441 1 2 5 lt25 lt59 a0 a1 a2 a3

theorem c409 : E m 1 3 4 → W m 441 2 3 → ¬ W m 441 1 4 → False :=
  fun a0 a1 a2 => G1 441 1 3 4 lt34 lt49 a0 a1 a2

theorem c410 : E m 1 3 5 → W m 441 2 3 → ¬ W m 441 1 5 → False :=
  fun a0 a1 a2 => G1 441 1 3 5 lt35 lt59 a0 a1 a2

theorem c411 : E m 1 4 5 → W m 441 2 4 → ¬ W m 441 1 4 → False :=
  fun a0 a1 a2 => G0 441 1 4 5 lt45 lt59 a0 a1 a2

theorem c412 : E m 1 4 5 → W m 441 2 4 → ¬ W m 441 1 5 → False :=
  fun a0 a1 a2 => G1 441 1 4 5 lt45 lt59 a0 a1 a2

theorem c413 : E m 1 4 6 → W m 441 2 4 → ¬ W m 441 1 6 → False :=
  fun a0 a1 a2 => G1 441 1 4 6 lt46 lt69 a0 a1 a2

theorem c414 : E m 1 5 6 → W m 441 2 5 → ¬ W m 441 1 6 → False :=
  fun a0 a1 a2 => G1 441 1 5 6 lt56 lt69 a0 a1 a2

theorem c415 : E m 2 2 3 → W m 441 3 3 → ¬ W m 441 2 2 → ¬ W m 441 2 3 → False :=
  fun a0 a1 a2 a3 => G5 441 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c416 : E m 2 2 4 → W m 441 3 4 → ¬ W m 441 2 2 → ¬ W m 441 2 4 → False :=
  fun a0 a1 a2 a3 => G5 441 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c417 : E m 2 4 5 → W m 441 3 4 → ¬ W m 441 2 4 → False :=
  fun a0 a1 a2 => G0 441 2 4 5 lt45 lt59 a0 a1 a2

theorem c418 : E m 2 4 5 → W m 441 3 4 → ¬ W m 441 2 5 → False :=
  fun a0 a1 a2 => G1 441 2 4 5 lt45 lt59 a0 a1 a2

theorem c419 : E m 3 3 4 → ¬ W m 441 3 3 → False :=
  fun a0 a1 => G0 441 3 3 4 lt34 lt49 a0 (f22 h) a1

theorem c420 : E m 3 3 4 → ¬ W m 441 3 4 → False :=
  fun a0 a1 => G1 441 3 3 4 lt34 lt49 a0 (f22 h) a1

theorem c421 : E m 0 2 4 → W m 487 1 2 → False :=
  fun a0 a1 => G1 487 0 2 4 lt24 lt49 a0 a1 bitZero

theorem c422 : W m 487 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b21 (t := 0) (rises (r := 487) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c423 : W m 487 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b23 (t := 0) (rises (r := 487) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c424 : E m 1 2 4 → W m 487 2 2 → ¬ W m 487 1 4 → False :=
  fun a0 a1 a2 => G1 487 1 2 4 lt24 lt49 a0 a1 a2

theorem c425 : E m 1 3 4 → W m 487 2 4 → ¬ W m 487 1 3 → ¬ W m 487 1 4 → False :=
  fun a0 a1 a2 a3 => G5 487 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c426 : ¬ W m 487 1 2 → W m 487 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b25 (t := 1) (rises (r := 487) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c427 : ¬ W m 487 1 4 → W m 487 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b23 (t := 1) (rises (r := 487) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c428 : E m 2 3 4 → W m 487 3 3 → ¬ W m 487 2 4 → False :=
  fun a0 a1 a2 => G1 487 2 3 4 lt34 lt49 a0 a1 a2

theorem c429 : ¬ W m 487 2 2 → W m 487 3 2 → ¬ E m 2 0 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 a3 => b25 (t := 2) (rises (r := 487) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c430 : ¬ W m 487 2 4 → W m 487 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b23 (t := 2) (rises (r := 487) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c431 : E m 3 2 3 → ¬ W m 487 3 2 → False :=
  fun a0 a1 => G0 487 3 2 3 lt23 lt39 a0 (f23 h) a1

theorem c432 : E m 3 2 3 → ¬ W m 487 3 3 → False :=
  fun a0 a1 => G1 487 3 2 3 lt23 lt39 a0 (f23 h) a1

theorem c433 : E m 3 2 4 → ¬ W m 487 3 4 → False :=
  fun a0 a1 => G1 487 3 2 4 lt24 lt49 a0 (f23 h) a1

theorem c434 : E m 0 3 5 → W m 471 1 5 → False :=
  fun a0 a1 => G5 471 0 3 5 lt35 lt59 a0 a1 bitZero bitZero

theorem c435 : E m 0 4 5 → W m 471 1 4 → False :=
  fun a0 a1 => G1 471 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c436 : W m 471 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b21 (t := 0) (rises (r := 471) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c437 : W m 471 1 5 → ¬ E m 0 0 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b22 (t := 0) (rises (r := 471) (i := 5) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c438 : E m 1 3 4 → W m 471 2 4 → ¬ W m 471 1 3 → ¬ W m 471 1 4 → False :=
  fun a0 a1 a2 a3 => G5 471 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c439 : E m 1 4 5 → W m 471 2 4 → ¬ W m 471 1 5 → False :=
  fun a0 a1 a2 => G1 471 1 4 5 lt45 lt59 a0 a1 a2

theorem c440 : ¬ W m 471 1 4 → W m 471 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b23 (t := 1) (rises (r := 471) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c441 : E m 2 2 4 → W m 471 3 2 → ¬ W m 471 2 4 → False :=
  fun a0 a1 a2 => G1 471 2 2 4 lt24 lt49 a0 a1 a2

theorem c442 : E m 2 3 4 → W m 471 3 3 → ¬ W m 471 2 4 → False :=
  fun a0 a1 a2 => G1 471 2 3 4 lt34 lt49 a0 a1 a2

theorem c443 : ¬ W m 471 2 4 → W m 471 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b23 (t := 2) (rises (r := 471) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c444 : E m 3 2 3 → ¬ W m 471 3 3 → False :=
  fun a0 a1 => G1 471 3 2 3 lt23 lt39 a0 (f24 h) a1

theorem c445 : E m 3 2 4 → ¬ W m 471 3 4 → False :=
  fun a0 a1 => G1 471 3 2 4 lt24 lt49 a0 (f24 h) a1

theorem c446 : E m 3 2 5 → ¬ W m 471 3 2 → False :=
  fun a0 a1 => G0 471 3 2 5 lt25 lt59 a0 (f24 h) a1

theorem c447 : E m 0 4 5 → W m 476 1 4 → False :=
  fun a0 a1 => G1 476 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c448 : W m 476 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 => b10 (t := 0) (rises (r := 476) (i := 5) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c449 : E m 1 4 5 → W m 476 2 4 → ¬ W m 476 1 5 → False :=
  fun a0 a1 a2 => G1 476 1 4 5 lt45 lt59 a0 a1 a2

theorem c450 : ¬ W m 476 1 4 → W m 476 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b9 (t := 1) (rises (r := 476) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c451 : ¬ W m 476 1 5 → W m 476 2 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 1) (rises (r := 476) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c452 : E m 2 3 4 → W m 476 3 3 → ¬ W m 476 2 4 → False :=
  fun a0 a1 a2 => G1 476 2 3 4 lt34 lt49 a0 a1 a2

theorem c453 : E m 2 4 5 → W m 476 3 4 → ¬ W m 476 2 5 → False :=
  fun a0 a1 a2 => G1 476 2 4 5 lt45 lt59 a0 a1 a2

theorem c454 : ¬ W m 476 2 4 → W m 476 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b9 (t := 2) (rises (r := 476) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c455 : E m 3 3 4 → ¬ W m 476 3 4 → False :=
  fun a0 a1 => G1 476 3 3 4 lt34 lt49 a0 (f25 h) a1

theorem c456 : ¬ W m 476 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b8 (t := 3) (rises (r := 476) (i := 3) (b := 2) (by decide) (by decide) a0 (f25 h)) a1

theorem c457 : E m 0 2 5 → ¬ W m 196 1 5 → False :=
  fun a0 a1 => G3 196 0 2 5 lt25 lt59 a0 a1 rfl

theorem c458 : E m 0 3 6 → ¬ W m 196 1 6 → False :=
  fun a0 a1 => G4 196 0 3 6 lt36 lt69 a0 a1 rfl

theorem c459 : E m 1 3 5 → ¬ W m 196 2 5 → W m 196 1 5 → False :=
  fun a0 a1 a2 => G4 196 1 3 5 lt35 lt59 a0 a1 a2

theorem c460 : E m 1 4 6 → ¬ W m 196 2 6 → W m 196 1 6 → False :=
  fun a0 a1 a2 => G4 196 1 4 6 lt46 lt69 a0 a1 a2

theorem c461 : E m 2 5 6 → ¬ W m 196 3 5 → W m 196 2 5 → W m 196 2 6 → False :=
  fun a0 a1 a2 a3 => G2 196 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c462 : E m 3 4 5 → W m 196 3 5 → False :=
  fun a0 a1 => G4 196 3 4 5 lt45 lt59 a0 (f26 h) a1

theorem c463 : E m 0 4 6 → ¬ W m 208 1 4 → False :=
  fun a0 a1 => G2 208 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c464 : E m 0 4 6 → ¬ W m 208 1 6 → False :=
  fun a0 a1 => G3 208 0 4 6 lt46 lt69 a0 a1 rfl

theorem c465 : E m 1 4 6 → ¬ W m 208 2 4 → W m 208 1 4 → W m 208 1 6 → False :=
  fun a0 a1 a2 a3 => G2 208 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c466 : W m 208 1 4 → ¬ W m 208 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b26 (t := 1) (drops (r := 208) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c467 : W m 208 2 4 → ¬ W m 208 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → ¬ E m 2 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b26 (t := 2) (drops (r := 208) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c468 : E m 3 4 5 → W m 208 3 4 → False :=
  fun a0 a1 => G3 208 3 4 5 lt45 lt59 a0 (f27 h) a1

theorem c469 : E m 0 4 6 → W m 445 1 4 → False :=
  fun a0 a1 => G1 445 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c470 : E m 0 5 6 → W m 445 1 5 → False :=
  fun a0 a1 => G1 445 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c471 : E m 1 3 4 → W m 445 2 3 → ¬ W m 445 1 4 → False :=
  fun a0 a1 a2 => G1 445 1 3 4 lt34 lt49 a0 a1 a2

theorem c472 : E m 1 4 5 → W m 445 2 4 → ¬ W m 445 1 5 → False :=
  fun a0 a1 a2 => G1 445 1 4 5 lt45 lt59 a0 a1 a2

theorem c473 : ¬ W m 445 1 4 → W m 445 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b23 (t := 1) (rises (r := 445) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c474 : E m 2 2 4 → W m 445 3 2 → ¬ W m 445 2 4 → False :=
  fun a0 a1 a2 => G1 445 2 2 4 lt24 lt49 a0 a1 a2

theorem c475 : E m 2 3 4 → W m 445 3 3 → ¬ W m 445 2 4 → False :=
  fun a0 a1 a2 => G1 445 2 3 4 lt34 lt49 a0 a1 a2

theorem c476 : E m 2 3 5 → W m 445 3 3 → ¬ W m 445 2 3 → False :=
  fun a0 a1 a2 => G0 445 2 3 5 lt35 lt59 a0 a1 a2

theorem c477 : E m 3 2 3 → ¬ W m 445 3 2 → False :=
  fun a0 a1 => G0 445 3 2 3 lt23 lt39 a0 (f28 h) a1

theorem c478 : E m 3 2 3 → ¬ W m 445 3 3 → False :=
  fun a0 a1 => G1 445 3 2 3 lt23 lt39 a0 (f28 h) a1

theorem c479 : E m 0 1 2 → W m 481 1 2 → False :=
  fun a0 a1 => G5 481 0 1 2 lt12 lt29 a0 a1 bitZero bitZero

theorem c480 : E m 0 1 4 → W m 481 1 4 → False :=
  fun a0 a1 => G5 481 0 1 4 lt14 lt49 a0 a1 bitZero bitZero

theorem c481 : E m 0 2 3 → W m 481 1 3 → False :=
  fun a0 a1 => G5 481 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c482 : W m 481 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b25 (t := 0) (rises (r := 481) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c483 : W m 481 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b23 (t := 0) (rises (r := 481) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c484 : E m 1 2 3 → W m 481 2 2 → ¬ W m 481 1 3 → False :=
  fun a0 a1 a2 => G1 481 1 2 3 lt23 lt39 a0 a1 a2

theorem c485 : E m 1 2 4 → W m 481 2 4 → ¬ W m 481 1 2 → ¬ W m 481 1 4 → False :=
  fun a0 a1 a2 a3 => G5 481 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c486 : E m 1 3 4 → W m 481 2 4 → ¬ W m 481 1 3 → ¬ W m 481 1 4 → False :=
  fun a0 a1 a2 a3 => G5 481 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c487 : W m 481 1 3 → ¬ W m 481 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b16 (t := 1) (drops (r := 481) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c488 : ¬ W m 481 1 4 → W m 481 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b23 (t := 1) (rises (r := 481) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c489 : E m 2 2 4 → W m 481 3 4 → ¬ W m 481 2 2 → ¬ W m 481 2 4 → False :=
  fun a0 a1 a2 a3 => G5 481 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c490 : W m 481 2 3 → ¬ W m 481 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b16 (t := 2) (drops (r := 481) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c491 : ¬ W m 481 2 4 → W m 481 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b23 (t := 2) (rises (r := 481) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c492 : W m 481 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b16 (t := 3) (drops (r := 481) (i := 3) (b := 4) (by decide) (by decide) a0 (f29 h)) a1

theorem c493 : ¬ W m 481 3 4 → ¬ E m 3 0 4 → ¬ E m 3 1 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b23 (t := 3) (rises (r := 481) (i := 4) (b := 0) (by decide) (by decide) a0 (f30 h)) a1 a2 a3 a4

theorem c494 : E m 0 0 1 → ¬ W m 257 1 1 → False :=
  fun a0 a1 => G3 257 0 0 1 lt01 lt19 a0 a1 rfl

theorem c495 : E m 0 0 2 → ¬ W m 257 1 2 → False :=
  fun a0 a1 => G3 257 0 0 2 lt02 lt29 a0 a1 rfl

theorem c496 : E m 0 0 3 → ¬ W m 257 1 3 → False :=
  fun a0 a1 => G3 257 0 0 3 lt03 lt39 a0 a1 rfl

theorem c497 : E m 1 1 2 → ¬ W m 257 2 2 → W m 257 1 1 → False :=
  fun a0 a1 a2 => G3 257 1 1 2 lt12 lt29 a0 a1 a2

theorem c498 : E m 1 2 4 → ¬ W m 257 2 4 → W m 257 1 2 → False :=
  fun a0 a1 a2 => G3 257 1 2 4 lt24 lt49 a0 a1 a2

theorem c499 : E m 1 3 4 → ¬ W m 257 2 4 → W m 257 1 3 → False :=
  fun a0 a1 a2 => G3 257 1 3 4 lt34 lt49 a0 a1 a2

theorem c500 : E m 2 2 3 → ¬ W m 257 3 3 → W m 257 2 2 → False :=
  fun a0 a1 a2 => G3 257 2 2 3 lt23 lt39 a0 a1 a2

theorem c501 : E m 2 2 4 → ¬ W m 257 3 4 → W m 257 2 2 → False :=
  fun a0 a1 a2 => G3 257 2 2 4 lt24 lt49 a0 a1 a2

theorem c502 : E m 2 4 5 → ¬ W m 257 3 5 → W m 257 2 4 → False :=
  fun a0 a1 a2 => G3 257 2 4 5 lt45 lt59 a0 a1 a2

theorem c503 : E m 2 4 6 → ¬ W m 257 3 6 → W m 257 2 4 → False :=
  fun a0 a1 a2 => G3 257 2 4 6 lt46 lt69 a0 a1 a2

theorem c504 : E m 3 3 4 → W m 257 3 3 → False :=
  fun a0 a1 => G3 257 3 3 4 lt34 lt49 a0 (f31 h) a1

theorem c505 : E m 3 3 4 → W m 257 3 4 → False :=
  fun a0 a1 => G4 257 3 3 4 lt34 lt49 a0 (f31 h) a1

theorem c506 : E m 3 5 6 → W m 257 3 5 → False :=
  fun a0 a1 => G3 257 3 5 6 lt56 lt69 a0 (f32 h) a1

theorem c507 : E m 3 5 6 → W m 257 3 6 → False :=
  fun a0 a1 => G4 257 3 5 6 lt56 lt69 a0 (f32 h) a1

theorem c508 : ¬ W m 500 1 2 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b27 (t := 0) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) rfl a0) a1

theorem c509 : W m 500 1 2 → ¬ W m 500 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b27 (t := 1) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c510 : W m 500 2 2 → ¬ W m 500 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b27 (t := 2) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c511 : W m 500 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b27 (t := 3) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 (f33 h)) a1

theorem c512 : E m 0 4 5 → ¬ W m 304 1 4 → False :=
  fun a0 a1 => G2 304 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c513 : E m 0 4 5 → ¬ W m 304 1 5 → False :=
  fun a0 a1 => G3 304 0 4 5 lt45 lt59 a0 a1 rfl

theorem c514 : E m 0 5 6 → ¬ W m 304 1 6 → False :=
  fun a0 a1 => G3 304 0 5 6 lt56 lt69 a0 a1 rfl

theorem c515 : ¬ W m 304 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b28 (t := 0) (drops (r := 304) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c516 : ¬ W m 304 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b29 (t := 0) (drops (r := 304) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c517 : E m 1 4 5 → ¬ W m 304 2 4 → W m 304 1 4 → W m 304 1 5 → False :=
  fun a0 a1 a2 a3 => G2 304 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c518 : E m 1 4 6 → ¬ W m 304 2 4 → W m 304 1 4 → W m 304 1 6 → False :=
  fun a0 a1 a2 a3 => G2 304 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c519 : E m 1 5 6 → ¬ W m 304 2 6 → W m 304 1 5 → False :=
  fun a0 a1 a2 => G3 304 1 5 6 lt56 lt69 a0 a1 a2

theorem c520 : W m 304 1 4 → ¬ W m 304 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b28 (t := 1) (drops (r := 304) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c521 : E m 2 4 5 → ¬ W m 304 3 5 → W m 304 2 4 → False :=
  fun a0 a1 a2 => G3 304 2 4 5 lt45 lt59 a0 a1 a2

theorem c522 : E m 2 4 6 → ¬ W m 304 3 4 → W m 304 2 4 → W m 304 2 6 → False :=
  fun a0 a1 a2 a3 => G2 304 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c523 : W m 304 2 4 → ¬ W m 304 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b28 (t := 2) (drops (r := 304) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c524 : E m 3 4 5 → W m 304 3 4 → False :=
  fun a0 a1 => G3 304 3 4 5 lt45 lt59 a0 (f34 h) a1

theorem c525 : E m 3 4 5 → W m 304 3 5 → False :=
  fun a0 a1 => G4 304 3 4 5 lt45 lt59 a0 (f34 h) a1

theorem c526 : E m 0 4 5 → W m 400 1 4 → False :=
  fun a0 a1 => G1 400 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c527 : E m 0 4 5 → ¬ W m 400 1 5 → False :=
  fun a0 a1 => G3 400 0 4 5 lt45 lt59 a0 a1 rfl

theorem c528 : ¬ W m 400 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b4 (t := 0) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c529 : E m 1 4 5 → ¬ W m 400 2 5 → W m 400 1 4 → False :=
  fun a0 a1 a2 => G3 400 1 4 5 lt45 lt59 a0 a1 a2

theorem c530 : W m 400 1 4 → ¬ W m 400 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b4 (t := 1) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c531 : W m 400 1 5 → ¬ W m 400 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b20 (t := 1) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c532 : E m 2 4 5 → ¬ W m 400 3 5 → W m 400 2 4 → False :=
  fun a0 a1 a2 => G3 400 2 4 5 lt45 lt59 a0 a1 a2

theorem c533 : E m 2 4 5 → ¬ W m 400 3 5 → W m 400 2 5 → False :=
  fun a0 a1 a2 => G4 400 2 4 5 lt45 lt59 a0 a1 a2

theorem c534 : W m 400 2 4 → ¬ W m 400 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b4 (t := 2) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c535 : W m 400 2 5 → ¬ W m 400 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b20 (t := 2) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c536 : E m 3 4 5 → W m 400 3 4 → False :=
  fun a0 a1 => G3 400 3 4 5 lt45 lt59 a0 (f35 h) a1

theorem c537 : E m 3 4 5 → W m 400 3 5 → False :=
  fun a0 a1 => G4 400 3 4 5 lt45 lt59 a0 (f35 h) a1

theorem c538 : W m 400 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b20 (t := 3) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 (f35 h)) a1

theorem c539 : ¬ W m 272 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b28 (t := 0) (drops (r := 272) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c540 : E m 1 4 6 → ¬ W m 272 2 6 → W m 272 1 4 → False :=
  fun a0 a1 a2 => G3 272 1 4 6 lt46 lt69 a0 a1 a2

theorem c541 : W m 272 1 4 → ¬ W m 272 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b28 (t := 1) (drops (r := 272) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c542 : E m 2 4 6 → ¬ W m 272 3 6 → W m 272 2 4 → False :=
  fun a0 a1 a2 => G3 272 2 4 6 lt46 lt69 a0 a1 a2

theorem c543 : E m 2 5 6 → ¬ W m 272 3 6 → W m 272 2 6 → False :=
  fun a0 a1 a2 => G4 272 2 5 6 lt56 lt69 a0 a1 a2

theorem c544 : W m 272 3 6 → ¬ E m 3 6 7 → False :=
  fun a0 a1 => b30 (t := 3) (drops (r := 272) (i := 6) (b := 7) (by decide) (by decide) a0 (f36 h)) a1

theorem c545 : E m 0 4 5 → ¬ W m 404 1 5 → False :=
  fun a0 a1 => G3 404 0 4 5 lt45 lt59 a0 a1 rfl

theorem c546 : ¬ W m 404 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → False :=
  fun a0 a1 a2 a3 a4 => b18 (t := 0) (drops (r := 404) (i := 2) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c547 : ¬ W m 404 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b4 (t := 0) (drops (r := 404) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c548 : E m 1 2 5 → ¬ W m 404 2 5 → W m 404 1 2 → False :=
  fun a0 a1 a2 => G3 404 1 2 5 lt25 lt59 a0 a1 a2

theorem c549 : E m 1 3 4 → ¬ W m 404 2 4 → W m 404 1 4 → False :=
  fun a0 a1 a2 => G4 404 1 3 4 lt34 lt49 a0 a1 a2

theorem c550 : E m 1 5 6 → ¬ W m 404 2 6 → W m 404 1 5 → False :=
  fun a0 a1 a2 => G3 404 1 5 6 lt56 lt69 a0 a1 a2

theorem c551 : W m 404 1 4 → ¬ W m 404 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b4 (t := 1) (drops (r := 404) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c552 : E m 2 4 5 → ¬ W m 404 3 4 → W m 404 2 4 → W m 404 2 5 → False :=
  fun a0 a1 a2 a3 => G2 404 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c553 : W m 404 2 6 → ¬ W m 404 3 6 → False :=
  fun a0 a1 => b31 (t := 2) (drops (r := 404) (i := 6) (b := 6) (by decide) (by decide) a0 a1)

theorem c554 : E m 3 4 6 → W m 404 3 4 → W m 404 3 6 → False :=
  fun a0 a1 a2 => G2 404 3 4 6 lt46 lt69 a0 (f37 h) a1 a2

theorem c555 : W m 404 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b4 (t := 3) (drops (r := 404) (i := 4) (b := 6) (by decide) (by decide) a0 (f37 h)) a1 a2

theorem c556 : E m 0 3 6 → W m 436 1 6 → False :=
  fun a0 a1 => G5 436 0 3 6 lt36 lt69 a0 a1 bitZero bitZero

theorem c557 : E m 0 5 6 → W m 436 1 5 → False :=
  fun a0 a1 => G1 436 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c558 : W m 436 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b8 (t := 0) (rises (r := 436) (i := 3) (b := 2) (by decide) (by decide) bitZero a0) a1

theorem c559 : E m 1 3 5 → W m 436 2 5 → ¬ W m 436 1 3 → ¬ W m 436 1 5 → False :=
  fun a0 a1 a2 a3 => G5 436 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c560 : E m 1 4 6 → W m 436 2 4 → ¬ W m 436 1 6 → False :=
  fun a0 a1 a2 => G1 436 1 4 6 lt46 lt69 a0 a1 a2

theorem c561 : E m 2 2 3 → ¬ W m 436 3 3 → W m 436 2 2 → False :=
  fun a0 a1 a2 => G3 436 2 2 3 lt23 lt39 a0 a1 a2

theorem c562 : E m 2 4 5 → W m 436 3 4 → ¬ W m 436 2 4 → False :=
  fun a0 a1 a2 => G0 436 2 4 5 lt45 lt59 a0 a1 a2

theorem c563 : E m 2 5 6 → W m 436 3 5 → ¬ W m 436 2 5 → False :=
  fun a0 a1 a2 => G0 436 2 5 6 lt56 lt69 a0 a1 a2

theorem c564 : ¬ W m 436 2 2 → W m 436 3 2 → False :=
  fun a0 a1 => b32 (t := 2) (rises (r := 436) (i := 2) (b := 2) (by decide) (by decide) a0 a1)

theorem c565 : E m 3 2 4 → ¬ W m 436 3 2 → ¬ W m 436 3 4 → False :=
  fun a0 a1 a2 => G5 436 3 2 4 lt24 lt49 a0 (f38 h) a1 a2

theorem c566 : E m 3 4 5 → ¬ W m 436 3 5 → False :=
  fun a0 a1 => G1 436 3 4 5 lt45 lt59 a0 (f38 h) a1

theorem c567 : W m 436 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → ¬ E m 3 3 6 → False :=
  fun a0 a1 a2 a3 => b19 (t := 3) (drops (r := 436) (i := 3) (b := 6) (by decide) (by decide) a0 (f39 h)) a1 a2 a3

theorem c568 : ¬ W m 436 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b9 (t := 3) (rises (r := 436) (i := 4) (b := 2) (by decide) (by decide) a0 (f38 h)) a1 a2

theorem c569 : ¬ W m 464 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b12 (t := 0) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c570 : W m 464 1 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b33 (t := 0) (rises (r := 464) (i := 5) (b := 4) (by decide) (by decide) bitZero a0) a1

theorem c571 : E m 1 4 5 → W m 464 2 4 → ¬ W m 464 1 5 → False :=
  fun a0 a1 a2 => G1 464 1 4 5 lt45 lt59 a0 a1 a2

theorem c572 : W m 464 1 4 → ¬ W m 464 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b12 (t := 1) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c573 : W m 464 2 4 → ¬ W m 464 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b12 (t := 2) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c574 : W m 464 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b12 (t := 3) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 (f40 h)) a1

theorem c575 : ¬ W m 16 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → ¬ E m 0 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b26 (t := 0) (drops (r := 16) (i := 4) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c576 : E m 1 4 6 → ¬ W m 16 2 6 → W m 16 1 4 → False :=
  fun a0 a1 a2 => G3 16 1 4 6 lt46 lt69 a0 a1 a2

theorem c577 : W m 16 1 4 → ¬ W m 16 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b26 (t := 1) (drops (r := 16) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c578 : E m 2 4 6 → ¬ W m 16 3 6 → W m 16 2 4 → False :=
  fun a0 a1 a2 => G3 16 2 4 6 lt46 lt69 a0 a1 a2

theorem c579 : E m 2 5 6 → ¬ W m 16 3 6 → W m 16 2 6 → False :=
  fun a0 a1 a2 => G4 16 2 5 6 lt56 lt69 a0 a1 a2

theorem c580 : E m 3 6 7 → W m 16 3 6 → False :=
  fun a0 a1 => G3 16 3 6 7 lt67 lt79 a0 (f41 h) a1

theorem c581 : E m 0 1 3 → W m 485 1 3 → False :=
  fun a0 a1 => G5 485 0 1 3 lt13 lt39 a0 a1 bitZero bitZero

theorem c582 : E m 0 1 4 → W m 485 1 4 → False :=
  fun a0 a1 => G5 485 0 1 4 lt14 lt49 a0 a1 bitZero bitZero

theorem c583 : W m 485 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b23 (t := 0) (rises (r := 485) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c584 : E m 1 2 3 → W m 485 2 2 → ¬ W m 485 1 3 → False :=
  fun a0 a1 a2 => G1 485 1 2 3 lt23 lt39 a0 a1 a2

theorem c585 : E m 1 3 4 → W m 485 2 4 → ¬ W m 485 1 3 → ¬ W m 485 1 4 → False :=
  fun a0 a1 a2 a3 => G5 485 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c586 : ¬ W m 485 1 4 → W m 485 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b23 (t := 1) (rises (r := 485) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c587 : E m 2 2 4 → W m 485 3 4 → ¬ W m 485 2 2 → ¬ W m 485 2 4 → False :=
  fun a0 a1 a2 a3 => G5 485 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c588 : ¬ W m 485 2 4 → W m 485 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b23 (t := 2) (rises (r := 485) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c589 : E m 3 3 4 → ¬ W m 485 3 4 → False :=
  fun a0 a1 => G1 485 3 3 4 lt34 lt49 a0 (f42 h) a1

theorem c590 : E m 0 3 4 → W m 455 1 4 → False :=
  fun a0 a1 => G5 455 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c591 : E m 0 4 5 → W m 455 1 4 → False :=
  fun a0 a1 => G0 455 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c592 : E m 0 4 5 → W m 455 1 5 → False :=
  fun a0 a1 => G5 455 0 4 5 lt45 lt59 a0 a1 bitZero bitZero

theorem c593 : E m 1 2 5 → W m 455 2 2 → ¬ W m 455 1 5 → False :=
  fun a0 a1 a2 => G1 455 1 2 5 lt25 lt59 a0 a1 a2

theorem c594 : E m 1 3 5 → W m 455 2 3 → ¬ W m 455 1 5 → False :=
  fun a0 a1 a2 => G1 455 1 3 5 lt35 lt59 a0 a1 a2

theorem c595 : E m 1 4 5 → W m 455 2 4 → ¬ W m 455 1 4 → False :=
  fun a0 a1 a2 => G0 455 1 4 5 lt45 lt59 a0 a1 a2

theorem c596 : ¬ W m 455 1 4 → W m 455 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b23 (t := 1) (rises (r := 455) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c597 : ¬ W m 455 1 5 → W m 455 2 5 → ¬ E m 1 0 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b22 (t := 1) (rises (r := 455) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c598 : E m 2 2 4 → W m 455 3 4 → ¬ W m 455 2 2 → ¬ W m 455 2 4 → False :=
  fun a0 a1 a2 a3 => G5 455 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c599 : E m 2 4 5 → W m 455 3 4 → ¬ W m 455 2 5 → False :=
  fun a0 a1 a2 => G1 455 2 4 5 lt45 lt59 a0 a1 a2

theorem c600 : ¬ W m 455 2 3 → W m 455 3 3 → ¬ E m 2 0 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b21 (t := 2) (rises (r := 455) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c601 : ¬ W m 455 2 4 → W m 455 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b23 (t := 2) (rises (r := 455) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c602 : E m 3 3 4 → ¬ W m 455 3 3 → False :=
  fun a0 a1 => G0 455 3 3 4 lt34 lt49 a0 (f43 h) a1

theorem c603 : E m 3 3 4 → ¬ W m 455 3 4 → False :=
  fun a0 a1 => G1 455 3 3 4 lt34 lt49 a0 (f43 h) a1

theorem c604 : E m 0 1 5 → W m 453 1 5 → False :=
  fun a0 a1 => G5 453 0 1 5 lt15 lt59 a0 a1 bitZero bitZero

theorem c605 : W m 453 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b23 (t := 0) (rises (r := 453) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c606 : E m 1 4 5 → W m 453 2 5 → ¬ W m 453 1 4 → ¬ W m 453 1 5 → False :=
  fun a0 a1 a2 a3 => G5 453 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c607 : ¬ W m 453 2 5 → W m 453 3 5 → ¬ E m 2 0 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b22 (t := 2) (rises (r := 453) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c608 : E m 3 4 5 → ¬ W m 453 3 5 → False :=
  fun a0 a1 => G1 453 3 4 5 lt45 lt59 a0 (f44 h) a1

theorem c609 : E m 0 1 3 → W m 437 1 3 → False :=
  fun a0 a1 => G5 437 0 1 3 lt13 lt39 a0 a1 bitZero bitZero

theorem c610 : E m 0 3 6 → W m 437 1 6 → False :=
  fun a0 a1 => G5 437 0 3 6 lt36 lt69 a0 a1 bitZero bitZero

theorem c611 : E m 0 5 6 → W m 437 1 5 → False :=
  fun a0 a1 => G1 437 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c612 : E m 1 2 3 → W m 437 2 2 → ¬ W m 437 1 3 → False :=
  fun a0 a1 a2 => G1 437 1 2 3 lt23 lt39 a0 a1 a2

theorem c613 : E m 1 4 5 → W m 437 2 4 → ¬ W m 437 1 5 → False :=
  fun a0 a1 a2 => G1 437 1 4 5 lt45 lt59 a0 a1 a2

theorem c614 : E m 1 4 6 → W m 437 2 4 → ¬ W m 437 1 6 → False :=
  fun a0 a1 a2 => G1 437 1 4 6 lt46 lt69 a0 a1 a2

theorem c615 : E m 1 5 6 → W m 437 2 5 → ¬ W m 437 1 6 → False :=
  fun a0 a1 a2 => G1 437 1 5 6 lt56 lt69 a0 a1 a2

theorem c616 : E m 2 2 4 → W m 437 3 4 → ¬ W m 437 2 2 → ¬ W m 437 2 4 → False :=
  fun a0 a1 a2 a3 => G5 437 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c617 : E m 2 4 5 → W m 437 3 4 → ¬ W m 437 2 4 → False :=
  fun a0 a1 a2 => G0 437 2 4 5 lt45 lt59 a0 a1 a2

theorem c618 : E m 2 4 5 → W m 437 3 4 → ¬ W m 437 2 5 → False :=
  fun a0 a1 a2 => G1 437 2 4 5 lt45 lt59 a0 a1 a2

theorem c619 : E m 3 3 4 → ¬ W m 437 3 4 → False :=
  fun a0 a1 => G1 437 3 3 4 lt34 lt49 a0 (f45 h) a1

theorem c620 : ¬ W m 416 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b20 (t := 0) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c621 : W m 416 1 5 → ¬ W m 416 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b20 (t := 1) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c622 : W m 416 2 5 → ¬ W m 416 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b20 (t := 2) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c623 : W m 416 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b20 (t := 3) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 (f46 h)) a1

theorem c624 : ¬ W m 280 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → ¬ E m 0 3 7 → False :=
  fun a0 a1 a2 a3 a4 => b34 (t := 0) (drops (r := 280) (i := 3) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c625 : ¬ W m 280 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b28 (t := 0) (drops (r := 280) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c626 : E m 1 3 4 → ¬ W m 280 2 3 → W m 280 1 3 → W m 280 1 4 → False :=
  fun a0 a1 a2 a3 => G2 280 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c627 : E m 2 3 5 → ¬ W m 280 3 5 → W m 280 2 3 → False :=
  fun a0 a1 a2 => G3 280 2 3 5 lt35 lt59 a0 a1 a2

theorem c628 : E m 3 4 5 → W m 280 3 5 → False :=
  fun a0 a1 => G4 280 3 4 5 lt45 lt59 a0 (f47 h) a1

theorem c629 : E m 0 4 5 → ¬ W m 432 1 5 → False :=
  fun a0 a1 => G3 432 0 4 5 lt45 lt59 a0 a1 rfl

theorem c630 : E m 0 4 6 → W m 432 1 4 → False :=
  fun a0 a1 => G1 432 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c631 : E m 0 4 6 → ¬ W m 432 1 6 → False :=
  fun a0 a1 => G3 432 0 4 6 lt46 lt69 a0 a1 rfl

theorem c632 : E m 0 5 6 → W m 432 1 5 → False :=
  fun a0 a1 => G1 432 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c633 : E m 0 5 6 → ¬ W m 432 1 6 → False :=
  fun a0 a1 => G3 432 0 5 6 lt56 lt69 a0 a1 rfl

theorem c634 : ¬ W m 432 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b4 (t := 0) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c635 : ¬ W m 432 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b20 (t := 0) (drops (r := 432) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c636 : W m 432 1 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 => b35 (t := 0) (rises (r := 432) (i := 6) (b := 4) (by decide) (by decide) bitZero a0) a1 a2

theorem c637 : E m 1 4 5 → W m 432 2 4 → ¬ W m 432 1 5 → False :=
  fun a0 a1 a2 => G1 432 1 4 5 lt45 lt59 a0 a1 a2

theorem c638 : E m 1 4 5 → ¬ W m 432 2 4 → W m 432 1 4 → W m 432 1 5 → False :=
  fun a0 a1 a2 a3 => G2 432 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c639 : E m 1 4 5 → ¬ W m 432 2 5 → W m 432 1 4 → False :=
  fun a0 a1 a2 => G3 432 1 4 5 lt45 lt59 a0 a1 a2

theorem c640 : E m 1 4 6 → W m 432 2 4 → ¬ W m 432 1 6 → False :=
  fun a0 a1 a2 => G1 432 1 4 6 lt46 lt69 a0 a1 a2

theorem c641 : E m 1 5 6 → W m 432 2 5 → ¬ W m 432 1 6 → False :=
  fun a0 a1 a2 => G1 432 1 5 6 lt56 lt69 a0 a1 a2

theorem c642 : E m 1 5 6 → ¬ W m 432 2 6 → W m 432 1 5 → False :=
  fun a0 a1 a2 => G3 432 1 5 6 lt56 lt69 a0 a1 a2

theorem c643 : W m 432 1 4 → ¬ W m 432 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b4 (t := 1) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c644 : ¬ W m 432 1 4 → W m 432 2 4 → False :=
  fun a0 a1 => b36 (t := 1) (rises (r := 432) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c645 : W m 432 1 5 → ¬ W m 432 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b20 (t := 1) (drops (r := 432) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c646 : ¬ W m 432 1 5 → W m 432 2 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b33 (t := 1) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c647 : W m 432 1 6 → ¬ W m 432 2 6 → False :=
  fun a0 a1 => b31 (t := 1) (drops (r := 432) (i := 6) (b := 6) (by decide) (by decide) a0 a1)

theorem c648 : ¬ W m 432 1 6 → W m 432 2 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 => b35 (t := 1) (rises (r := 432) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c649 : E m 2 4 5 → ¬ W m 432 3 5 → W m 432 2 4 → False :=
  fun a0 a1 a2 => G3 432 2 4 5 lt45 lt59 a0 a1 a2

theorem c650 : E m 2 4 5 → W m 432 3 5 → ¬ W m 432 2 4 → ¬ W m 432 2 5 → False :=
  fun a0 a1 a2 a3 => G5 432 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c651 : E m 2 4 6 → W m 432 3 4 → ¬ W m 432 2 6 → False :=
  fun a0 a1 a2 => G1 432 2 4 6 lt46 lt69 a0 a1 a2

theorem c652 : E m 2 4 6 → W m 432 3 6 → ¬ W m 432 2 4 → ¬ W m 432 2 6 → False :=
  fun a0 a1 a2 a3 => G5 432 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c653 : E m 2 5 6 → W m 432 3 5 → ¬ W m 432 2 6 → False :=
  fun a0 a1 a2 => G1 432 2 5 6 lt56 lt69 a0 a1 a2

theorem c654 : W m 432 2 4 → ¬ W m 432 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b4 (t := 2) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c655 : ¬ W m 432 2 4 → W m 432 3 4 → False :=
  fun a0 a1 => b36 (t := 2) (rises (r := 432) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c656 : W m 432 2 5 → ¬ W m 432 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b20 (t := 2) (drops (r := 432) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c657 : ¬ W m 432 2 5 → W m 432 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b33 (t := 2) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c658 : W m 432 2 6 → ¬ W m 432 3 6 → False :=
  fun a0 a1 => b31 (t := 2) (drops (r := 432) (i := 6) (b := 6) (by decide) (by decide) a0 a1)

theorem c659 : ¬ W m 432 2 6 → W m 432 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 => b35 (t := 2) (rises (r := 432) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c660 : E m 3 4 5 → W m 432 3 4 → W m 432 3 5 → False :=
  fun a0 a1 a2 => G2 432 3 4 5 lt45 lt59 a0 (f48 h) a1 a2

theorem c661 : E m 3 4 5 → ¬ W m 432 3 4 → ¬ W m 432 3 5 → False :=
  fun a0 a1 a2 => G5 432 3 4 5 lt45 lt59 a0 (f49 h) a1 a2

theorem c662 : E m 3 4 6 → W m 432 3 4 → W m 432 3 6 → False :=
  fun a0 a1 a2 => G2 432 3 4 6 lt46 lt69 a0 (f48 h) a1 a2

theorem c663 : E m 3 5 6 → ¬ W m 432 3 5 → False :=
  fun a0 a1 => G0 432 3 5 6 lt56 lt69 a0 (f49 h) a1

theorem c664 : E m 3 5 6 → ¬ W m 432 3 6 → False :=
  fun a0 a1 => G1 432 3 5 6 lt56 lt69 a0 (f49 h) a1

theorem c665 : W m 432 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b4 (t := 3) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 (f48 h)) a1 a2

theorem c666 : ¬ W m 432 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b33 (t := 3) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 (f49 h)) a1

theorem c667 : W m 432 3 4 → W m 432 3 5 → W m 432 3 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c660 h · a0 a1)
    have u1 := (c662 h · a0 a2)
    exact c665 h a0 u0 u1

theorem c668 : E m 2 3 4 → ¬ W m 487 2 4 → ¬ W m 444 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c189 h a0 · a2)
    have u1 := (c428 h a0 · a1)
    have u2 := yes (c196 h u0 ·)
    exact c432 h u2 u1

theorem c669 : E m 0 2 3 → ¬ W m 257 2 2 → W m 441 2 2 → W m 486 2 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c229 h a0 ·)
    have u1 := (c398 h a0 ·)
    have u2 := yes (c238 h u0 a3 ·)
    have u3 := yes (c406 h u2 a2 · u1)
    have u4 := (c497 h u2 a1 ·)
    have u5 := yes (c404 h u3 ·)
    exact c494 h u5 u4

theorem c670 : E m 0 4 6 → ¬ W m 464 2 4 → False :=
  by
    intro a0 a1
    have u0 := (c18 h · a0)
    have u1 := (c22 h · a0)
    have u2 := (c27 h · a0)
    have u3 := (c31 h · a0)
    have u4 := (c34 h · a0)
    have u5 := (c175 h a0 ·)
    have u6 := (c287 h a0 ·)
    have u7 := (c402 h a0 ·)
    have u8 := (c423 h · u0 u1 u2 u3)
    have u9 := (c583 h · u0 u1 u2 u3)
    have u10 := (c232 h · u1 u2 u3)
    have u11 := yes (c569 h · u4)
    have u12 := yes (c572 h u11 a1 ·)
    have u13 := (c54 h · u12)
    have u14 := (c58 h · u12)
    have u15 := (c63 h · u12)
    have u16 := (c67 h · u12)
    have u17 := (c181 h u12 · u5)
    have u18 := (c290 h u12 · u6)
    have u19 := (c411 h u12 · u7)
    have u20 := (c427 h u8 · u13 u14 u15 u16)
    have u21 := (c586 h u9 · u13 u14 u15 u16)
    have u22 := (c239 h u10 · u14 u15 u16)
    have u23 := (c668 h · u20 u17)
    have u24 := (c304 h u18 · u23)
    have u25 := yes (c308 h u24 ·)
    have u26 := (c112 h · u25)
    have u27 := yes (c195 h u25 ·)
    have u28 := yes (c244 h u25 ·)
    have u29 := yes (c420 h u25 ·)
    have u30 := (c505 h u25 ·)
    have u31 := yes (c589 h u25 ·)
    have u32 := (c511 h · u26)
    have u33 := yes (c193 h u17 u27 · u23)
    have u34 := (c83 h · u33)
    have u35 := yes (c241 h u33 u28 · u22)
    have u36 := yes (c416 h u33 u29 · u19)
    have u37 := (c501 h u33 u30 ·)
    have u38 := yes (c587 h u33 u31 · u21)
    have u39 := (c510 h · u32 u34)
    have u40 := (c669 h · u37 u36 u35)
    have u41 := yes (c508 h · u40)
    have u42 := yes (c509 h u41 u39 ·)
    have u43 := yes (c234 h u42 u35 ·)
    have u44 := yes (c584 h u42 u38 ·)
    have u45 := yes (c231 h u43 · u40)
    exact c581 h u45 u44

theorem c671 : ¬ E m 0 2 3 → W m 437 2 2 → W m 470 2 2 → ¬ W m 500 2 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c508 h · a0)
    have u1 := yes (c509 h u0 a3 ·)
    have u2 := yes (c612 h u1 a1 ·)
    have u3 := yes (c129 h u1 a2 ·)
    have u4 := (c609 h · u2)
    exact c127 h u3 u4 a0

theorem c672 : E m 2 2 4 → ¬ W m 437 2 4 → ¬ W m 445 2 4 → ¬ W m 441 2 4 → ¬ W m 440 2 4 → ¬ W m 470 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c83 h · a0)
    have u1 := (c94 h a0 ·)
    have u2 := (c474 h a0 · a2)
    have u3 := (c304 h a4 · u1)
    have u4 := (c477 h · u2)
    have u5 := yes (c308 h u3 ·)
    have u6 := (c511 h · u4)
    have u7 := yes (c142 h u5 ·)
    have u8 := yes (c420 h u5 ·)
    have u9 := (c505 h u5 ·)
    have u10 := yes (c619 h u5 ·)
    have u11 := (c510 h · u6 u0)
    have u12 := yes (c138 h a0 u7 · a5)
    have u13 := yes (c416 h a0 u8 · a3)
    have u14 := (c501 h a0 u9 ·)
    have u15 := yes (c616 h a0 u10 · a1)
    have u16 := yes (c671 h · u15 u12 u11)
    have u17 := (c1 h · u16)
    have u18 := (c8 h · u16)
    have u19 := (c124 h u16 ·)
    have u20 := (c398 h u16 ·)
    have u21 := (c669 h u16 u14 u13 ·)
    have u22 := yes (c136 h u19 u12 ·)
    have u23 := (c233 h u22 u21 ·)
    have u24 := yes (c406 h u22 u13 · u20)
    have u25 := yes (c230 h u23 u17 u18 ·)
    exact c397 h u25 u24

theorem c673 : ¬ E m 2 3 4 → ¬ E m 2 2 4 → ¬ W m 440 2 4 → ¬ W m 444 2 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c304 h a2 · a0)
    have u1 := (c193 h a3 · a1 a0)
    have u2 := yes (c308 h u0 ·)
    exact c195 h u2 u1

theorem c674 : E m 0 5 6 → W m 432 2 5 → False :=
  by
    intro a0 a1
    have u0 := (c37 h · a0)
    have u1 := (c41 h · a0)
    have u2 := (c43 h · a0)
    have u3 := (c44 h · a0)
    have u4 := (c176 h a0 ·)
    have u5 := (c288 h a0 ·)
    have u6 := (c403 h a0 ·)
    have u7 := (c470 h a0 ·)
    have u8 := (c611 h a0 ·)
    have u9 := (c632 h a0 ·)
    have u10 := (c128 h · u0 u1 u2 u3)
    have u11 := yes (c646 h u9 a1 ·)
    have u12 := (c135 h u11 · u10)
    have u13 := (c182 h u11 · u4)
    have u14 := (c291 h u11 · u5)
    have u15 := (c412 h u11 · u6)
    have u16 := (c472 h u11 · u7)
    have u17 := (c613 h u11 · u8)
    have u18 := (c672 h · u17 u16 u15 u14 u12)
    have u19 := yes (c673 h · u18 u14 u13)
    have u20 := (c189 h u19 · u13)
    have u21 := (c475 h u19 · u16)
    have u22 := yes (c196 h u20 ·)
    exact c478 h u22 u21

theorem c675 : ¬ E m 2 3 4 → ¬ E m 2 2 4 → ¬ W m 476 2 4 → ¬ W m 472 2 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c350 h a3 · a0)
    have u1 := (c454 h a2 · a1 a0)
    have u2 := yes (c355 h u0 ·)
    exact c455 h u2 u1

theorem c676 : E m 2 3 4 → ¬ W m 476 2 4 → ¬ W m 471 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c442 h a0 · a2)
    have u1 := (c452 h a0 · a1)
    have u2 := (c444 h · u0)
    exact c456 h u1 u2

theorem c677 : E m 0 3 6 → W m 469 2 2 → W m 444 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c7 h · a0)
    have u1 := (c10 h · a0)
    have u2 := (c13 h · a0)
    have u3 := (c174 h a0 ·)
    have u4 := (c386 h · u0 u1 u2)
    have u5 := yes (c186 h u3 a2 ·)
    exact c388 h u5 a1 u4

theorem c678 : ¬ E m 2 4 5 → ¬ E m 2 4 6 → W m 432 2 5 → W m 432 2 6 → ¬ E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c674 h · a2)
    have u1 := (c574 h · a4)
    have u2 := (c573 h · u1 a0)
    have u3 := (c670 h · u2)
    have u4 := (c636 h · u3 u0)
    have u5 := (c641 h · a2 u4)
    have u6 := yes (c648 h u4 a3 · u5)
    have u7 := (c55 h · u6)
    have u8 := (c59 h · u6)
    have u9 := (c64 h · u6)
    have u10 := (c68 h · u6)
    have u11 := (c71 h · u6)
    have u12 := (c572 h · u2 u11)
    have u13 := yes (c569 h u12 ·)
    have u14 := (c162 h u13 ·)
    have u15 := (c275 h u13 ·)
    have u16 := (c337 h u13 ·)
    have u17 := (c385 h u13 ·)
    have u18 := (c435 h u13 ·)
    have u19 := (c447 h u13 ·)
    have u20 := yes (c527 h u13 ·)
    have u21 := (c591 h u13 ·)
    have u22 := (c592 h u13 ·)
    have u23 := (c344 h u16 · u10)
    have u24 := (c391 h u17 · u7 u8 u9 u10)
    have u25 := (c440 h u18 · u7 u8 u9 u10)
    have u26 := (c450 h u19 · u9 u10)
    have u27 := yes (c531 h u20 · u5)
    have u28 := (c596 h u21 · u7 u8 u9 u10)
    have u29 := (c676 h · u26 u25)
    have u30 := (c350 h u23 · u29)
    have u31 := yes (c675 h u29 · u26 u23)
    have u32 := yes (c355 h u30 ·)
    have u33 := (c83 h · u31)
    have u34 := (c84 h u31 ·)
    have u35 := (c441 h u31 · u25)
    have u36 := (c113 h u32 ·)
    have u37 := yes (c194 h u32 ·)
    have u38 := yes (c395 h u32 ·)
    have u39 := yes (c602 h u32 ·)
    have u40 := yes (c603 h u32 ·)
    have u41 := (c446 h · u35)
    have u42 := yes (c173 h · u36 a4)
    have u43 := yes (c192 h · u37 u33)
    have u44 := yes (c392 h u31 u38 · u24)
    have u45 := yes (c598 h u31 u40 · u28)
    have u46 := yes (c286 h · u41 u36 a4)
    have u47 := (c593 h · u45 u22)
    have u48 := (c677 h · u44 u43)
    have u49 := (c165 h · u48 u3 u0)
    have u50 := (c167 h u6 · u14 u49)
    have u51 := (c170 h · u42 u50)
    have u52 := yes (c535 h u27 · u51)
    have u53 := yes (c538 h u52 ·)
    have u54 := yes (c172 h u53 ·)
    have u55 := yes (c171 h u50 u54 · a1 u51)
    have u56 := (c85 h · u55)
    have u57 := (c86 h · u55)
    have u58 := (c89 h · u55)
    have u59 := yes (c600 h · u39 u56 u57 u33)
    have u60 := yes (c283 h · u46 u34 u58 a0)
    have u61 := (c594 h · u59 u22)
    exact c280 h u15 u60 u47 u61 u11

theorem c679 : ¬ E m 0 3 6 → E m 1 4 6 → ¬ E m 0 4 6 → E m 2 4 5 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c99 h · a3)
    have u1 := (c95 h · a3)
    have u2 := (c289 h · a0 a2 a4)
    have u3 := (c293 h a1 · u2)
    have u4 := (c299 h a3 · u3)
    have u5 := yes (c673 h u0 u1 u3 ·)
    have u6 := yes (c308 h u4 ·)
    have u7 := yes (c183 h a1 u5 ·)
    have u8 := yes (c420 h u6 ·)
    have u9 := yes (c177 h u7 · a0 a2 a4)
    have u10 := yes (c417 h a3 u8 ·)
    have u11 := (c401 h u9 ·)
    exact c413 h a1 u10 u11

theorem c680 : ¬ E m 0 4 6 → E m 2 4 5 → W m 432 2 5 → W m 432 2 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c109 h a1 ·)
    have u1 := (c107 h · a1)
    have u2 := (c99 h · a1)
    have u3 := (c674 h · a2)
    have u4 := yes (c620 h · u3)
    have u5 := (c636 h · a0 u3)
    have u6 := (c641 h · a2 u5)
    have u7 := yes (c621 h u4 · u6)
    have u8 := yes (c648 h u5 a3 · u6)
    have u9 := yes (c622 h u7 · u0)
    have u10 := (c68 h · u8)
    have u11 := yes (c623 h u9 ·)
    have u12 := (c120 h · u11)
    have u13 := (c122 h · u11)
    have u14 := yes (c679 h · u8 a0 a1 u3)
    have u15 := (c15 h · u14)
    have u16 := (c16 h · u14)
    have u17 := (c174 h u14 ·)
    have u18 := (c556 h u14 ·)
    have u19 := (c610 h u14 ·)
    have u20 := yes (c338 h · u15 u16)
    have u21 := (c560 h u8 · u18)
    have u22 := (c614 h u8 · u19)
    have u23 := (c562 h a1 · u21)
    have u24 := (c617 h a1 · u22)
    have u25 := (c619 h · u24)
    have u26 := (c354 h · u25 u12)
    have u27 := (c567 h · u25 u12 u13)
    have u28 := yes (c568 h u23 · u25)
    have u29 := (c349 h · u26 u2 u1)
    have u30 := (c111 h · u28)
    have u31 := yes (c565 h u28 · u23)
    have u32 := yes (c342 h u20 u29 u10 ·)
    have u33 := yes (c196 h · u30)
    have u34 := yes (c564 h · u31)
    have u35 := (c179 h u32 · u17)
    have u36 := (c561 h · u27 u34)
    exact c192 h u35 u33 u36

theorem c681 : ¬ E m 3 3 4 → ¬ E m 1 4 5 → ¬ W m 487 1 4 → ¬ W m 412 1 4 → ¬ W m 440 1 4 → ¬ E m 0 4 5 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c99 h · a6)
    have u1 := (c95 h · a6)
    have u2 := (c92 h · a6)
    have u3 := (c90 h · a6)
    have u4 := yes (c308 h · a0)
    have u5 := yes (c355 h · a0)
    have u6 := yes (c304 h · u4 u0)
    have u7 := yes (c348 h a6 u5 ·)
    have u8 := yes (c296 h a4 u6 ·)
    have u9 := (c52 h u8 ·)
    have u10 := yes (c345 h · u7 u9 a1)
    have u11 := yes (c340 h u10 · a5)
    have u12 := (c6 h · u11)
    have u13 := (c9 h · u11)
    have u14 := (c12 h · u11)
    have u15 := (c362 h u11 ·)
    have u16 := (c422 h · u12 u13 u14)
    have u17 := (c369 h u8 · u15 a3)
    have u18 := (c425 h u8 · u16 a2)
    have u19 := (c377 h a6 · u17)
    have u20 := (c430 h u18 · u3 u2 u1 u0)
    have u21 := yes (c383 h u19 · a0)
    exact c433 h u21 u20

theorem c682 : E m 1 3 4 → W m 485 2 4 → W m 486 2 4 → ¬ W m 257 3 3 → W m 441 3 3 → W m 486 3 3 → W m 444 3 3 → ¬ W m 486 1 4 → ¬ W m 485 1 4 → ¬ W m 441 1 4 → ¬ W m 444 1 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have u0 := (c178 h a0 · a10)
    have u1 := (c236 h a0 · a7)
    have u2 := (c409 h a0 · a9)
    have u3 := yes (c237 h a0 a2 · a7)
    have u4 := yes (c585 h a0 a1 · a8)
    have u5 := yes (c192 h u0 a6 ·)
    have u6 := (c581 h · u4)
    have u7 := yes (c240 h u5 a5 · u1)
    have u8 := yes (c415 h u5 a4 · u2)
    have u9 := (c500 h u5 a3 ·)
    have u10 := yes (c231 h u3 u6 ·)
    exact c669 h u10 u9 u8 u7

theorem c683 : E m 2 4 5 → W m 432 2 5 → W m 432 2 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c90 h · a0)
    have u1 := (c92 h · a0)
    have u2 := (c95 h · a0)
    have u3 := (c99 h · a0)
    have u4 := yes (c680 h · a0 a1 a2)
    have u5 := (c18 h · u4)
    have u6 := (c22 h · u4)
    have u7 := (c27 h · u4)
    have u8 := (c31 h · u4)
    have u9 := (c34 h · u4)
    have u10 := (c45 h · u4)
    have u11 := (c175 h u4 ·)
    have u12 := (c287 h u4 ·)
    have u13 := (c365 h u4 ·)
    have u14 := (c402 h u4 ·)
    have u15 := yes (c670 h u4 ·)
    have u16 := (c423 h · u5 u6 u7 u8)
    have u17 := (c583 h · u5 u6 u7 u8)
    have u18 := (c232 h · u6 u7 u8)
    have u19 := (c570 h · u9)
    have u20 := (c571 h · u15 u19)
    have u21 := yes (c681 h · u20 u16 u13 u12 u9 a0)
    have u22 := yes (c194 h u21 ·)
    have u23 := yes (c195 h u21 ·)
    have u24 := yes (c243 h u21 ·)
    have u25 := yes (c244 h u21 ·)
    have u26 := yes (c419 h u21 ·)
    have u27 := yes (c420 h u21 ·)
    have u28 := (c504 h u21 ·)
    have u29 := yes (c589 h u21 ·)
    have u30 := yes (c193 h · u23 u2 u3)
    have u31 := yes (c242 h · u25 u1 u2 u3)
    have u32 := yes (c417 h a0 u27 ·)
    have u33 := yes (c588 h · u29 u0 u1 u2 u3)
    have u34 := (c682 h · u33 u31 u28 u26 u24 u22 u18 u17 u14 u11)
    have u35 := yes (c187 h u11 u30 · u34)
    have u36 := yes (c235 h u35 u31 · u18)
    have u37 := yes (c407 h u35 u32 · u14)
    have u38 := (c229 h · u36)
    have u39 := (c396 h · u37)
    have u40 := (c400 h · u37)
    have u41 := yes (c405 h u37 · u39)
    have u42 := yes (c311 h · u38 u7 u40 u10)
    have u43 := yes (c495 h u41 ·)
    have u44 := yes (c312 h u35 · u42)
    have u45 := yes (c498 h u35 · u43)
    have u46 := yes (c320 h a0 · u44)
    have u47 := yes (c502 h a0 · u45)
    have u48 := yes (c324 h u46 ·)
    exact c506 h u48 u47

theorem c684 : W m 432 2 5 → W m 432 2 6 → ¬ E m 3 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c574 h · a2)
    have u1 := (c674 h · a0)
    have u2 := (c683 h · a0 a1)
    have u3 := (c573 h · u0 u2)
    have u4 := yes (c678 h u2 · a0 a1 a2)
    have u5 := (c670 h · u3)
    have u6 := (c96 h · u4)
    have u7 := (c100 h · u4)
    have u8 := (c636 h · u5 u1)
    have u9 := (c641 h · a0 u8)
    have u10 := yes (c648 h u8 a1 · u9)
    have u11 := (c64 h · u10)
    have u12 := (c68 h · u10)
    have u13 := (c71 h · u10)
    have u14 := (c572 h · u3 u13)
    have u15 := yes (c569 h u14 ·)
    have u16 := (c337 h u15 ·)
    have u17 := (c447 h u15 ·)
    have u18 := (c344 h u16 · u12)
    have u19 := (c450 h u17 · u11 u12)
    exact c675 h u7 u6 u19 u18

theorem c685 : E m 0 4 5 → ¬ E m 1 3 4 → ¬ E m 1 4 5 → E m 2 4 5 → ¬ W m 432 2 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c337 h a0 ·)
    have u1 := (c592 h a0 ·)
    have u2 := yes (c629 h a0 ·)
    have u3 := (c344 h u0 · a1)
    have u4 := yes (c645 h u2 a4 ·)
    have u5 := (c347 h a3 · u3)
    have u6 := (c72 h · u4)
    have u7 := (c73 h · u4)
    have u8 := (c75 h · u4)
    have u9 := (c76 h · u4)
    have u10 := yes (c355 h u5 ·)
    have u11 := (c597 h u1 · u6 u7 u8 u9 a2)
    have u12 := yes (c603 h u10 ·)
    exact c599 h a3 u12 u11

theorem c686 : E m 3 3 4 → E m 1 5 6 → ¬ E m 0 4 6 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c195 h a0 ·)
    have u1 := yes (c420 h a0 ·)
    have u2 := yes (c619 h a0 ·)
    have u3 := yes (c191 h a3 u0 ·)
    have u4 := yes (c418 h a3 u1 ·)
    have u5 := yes (c618 h a3 u2 ·)
    have u6 := yes (c184 h a1 u3 ·)
    have u7 := yes (c185 h a1 u3 ·)
    have u8 := yes (c414 h a1 u4 ·)
    have u9 := yes (c615 h a1 u5 ·)
    have u10 := (c176 h · u6)
    have u11 := (c401 h · u8)
    have u12 := (c610 h · u9)
    exact c177 h u7 u11 u12 a2 u10

theorem c687 : E m 1 5 6 → ¬ E m 0 4 5 → ¬ E m 1 4 5 → ¬ E m 0 4 6 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c76 h · a0)
    have u1 := (c686 h · a0 a3 a4)
    have u2 := yes (c308 h · u1)
    have u3 := yes (c355 h · u1)
    have u4 := yes (c300 h a4 u2 ·)
    have u5 := yes (c348 h a4 u3 ·)
    have u6 := yes (c294 h a0 u4 ·)
    have u7 := yes (c295 h a0 u4 ·)
    have u8 := yes (c345 h · u5 u0 a2)
    have u9 := (c288 h · u6)
    have u10 := yes (c289 h u7 · a3 u9)
    have u11 := yes (c340 h u8 · a1)
    exact c16 h u11 u10

theorem c688 : ¬ E m 3 3 4 → ¬ W m 468 1 5 → ¬ W m 440 1 5 → ¬ W m 444 1 5 → ¬ E m 1 3 4 → ¬ E m 1 4 5 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c99 h · a6)
    have u1 := (c260 h · a0)
    have u2 := yes (c308 h · a0)
    have u3 := (c257 h · u1 u0)
    have u4 := yes (c300 h a6 u2 ·)
    have u5 := (c252 h · u3 a4)
    have u6 := yes (c297 h a2 u4 · a5)
    have u7 := (c245 h · u5)
    have u8 := (c180 h u6 · a3)
    have u9 := (c208 h u6 · a1)
    have u10 := (c202 h · u7)
    have u11 := (c209 h u6 · u10 a1)
    have u12 := (c220 h a6 · u11)
    have u13 := yes (c228 h u12 · a0)
    have u14 := yes (c224 h u13 · u12)
    have u15 := (c111 h · u13)
    have u16 := (c216 h · u14 u9)
    have u17 := yes (c196 h · u15)
    exact c192 h u8 u17 u16

theorem c689 : E m 1 3 5 → W m 469 2 5 → W m 470 2 5 → ¬ W m 257 3 3 → W m 441 3 3 → W m 444 3 3 → W m 470 3 3 → ¬ W m 469 1 5 → ¬ W m 470 1 5 → ¬ W m 441 1 5 → ¬ W m 444 1 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have u0 := (c133 h a0 · a8)
    have u1 := (c180 h a0 · a10)
    have u2 := (c410 h a0 · a9)
    have u3 := yes (c134 h a0 a2 · a8)
    have u4 := yes (c390 h a0 a1 · a7)
    have u5 := yes (c192 h u1 a5 ·)
    have u6 := (c384 h · u4)
    have u7 := yes (c415 h u5 a4 · u2)
    have u8 := (c500 h u5 a3 ·)
    have u9 := yes (c137 h u5 a6 · u0)
    have u10 := yes (c127 h u3 u6 ·)
    have u11 := (c1 h · u10)
    have u12 := (c124 h u10 ·)
    have u13 := (c398 h u10 ·)
    have u14 := (c669 h u10 u8 u7 ·)
    have u15 := yes (c136 h u12 u9 ·)
    have u16 := (c233 h u15 u14 ·)
    have u17 := yes (c406 h u15 u7 · u13)
    have u18 := yes (c230 h u16 u11 u6 ·)
    exact c397 h u18 u17

theorem c690 : ¬ E m 1 3 4 → ¬ E m 1 4 5 → ¬ E m 0 4 6 → E m 2 4 5 → ¬ W m 432 2 5 → ¬ W m 404 3 4 → ¬ E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c107 h · a3)
    have u1 := (c99 h · a3)
    have u2 := (c685 h · a0 a1 a3 a4)
    have u3 := yes (c547 h · u2 a2)
    have u4 := (c687 h · u2 a1 a2 a3)
    have u5 := (c645 h · a4 u4)
    have u6 := yes (c635 h u5 ·)
    have u7 := (c35 h · u6)
    have u8 := (c37 h · u6)
    have u9 := (c41 h · u6)
    have u10 := (c43 h · u6)
    have u11 := (c46 h · u6)
    have u12 := (c163 h u6 ·)
    have u13 := (c164 h u6 ·)
    have u14 := (c176 h u6 ·)
    have u15 := (c288 h u6 ·)
    have u16 := (c403 h u6 ·)
    have u17 := (c128 h · u8 u9 u10 u2)
    have u18 := (c387 h · u7 u8 u9 u10 u2)
    have u19 := (c204 h · u9 u10 u2)
    have u20 := (c448 h · u9 u10 u2)
    have u21 := yes (c688 h · u19 u15 u14 a0 a1 a3)
    have u22 := (c113 h u21 ·)
    have u23 := yes (c141 h u21 ·)
    have u24 := yes (c142 h u21 ·)
    have u25 := yes (c194 h u21 ·)
    have u26 := (c284 h u21 ·)
    have u27 := yes (c395 h u21 ·)
    have u28 := yes (c419 h u21 ·)
    have u29 := yes (c420 h u21 ·)
    have u30 := yes (c455 h u21 ·)
    have u31 := (c504 h u21 ·)
    have u32 := yes (c173 h · u22 a6)
    have u33 := yes (c139 h a3 u24 ·)
    have u34 := (c281 h · u26 u1 u0)
    have u35 := yes (c393 h a3 u27 ·)
    have u36 := yes (c418 h a3 u29 ·)
    have u37 := yes (c453 h a3 u30 ·)
    have u38 := (c689 h · u35 u33 u31 u28 u25 u23 u18 u17 u16 u14)
    have u39 := (c168 h u12 · u38 a1)
    have u40 := yes (c451 h u20 u37 · u38 a1)
    have u41 := (c279 h · u34 a0 u38)
    have u42 := yes (c169 h a3 u32 · u39)
    have u43 := yes (c408 h u40 u36 · u16)
    have u44 := (c274 h · u41)
    have u45 := (c166 h · u42 u13)
    have u46 := (c399 h · u43)
    have u47 := yes (c551 h u3 · a1 u45)
    have u48 := yes (c546 h · u44 u46 u9 u11)
    have u49 := (c552 h a3 a5 u47 ·)
    exact c548 h u40 u49 u48

theorem c691 : E m 3 3 4 → E m 1 3 4 → ¬ E m 1 4 5 → ¬ E m 0 4 6 → E m 2 4 5 → ¬ W m 432 2 5 → ¬ W m 404 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c52 h a1 ·)
    have u1 := yes (c142 h a0 ·)
    have u2 := yes (c195 h a0 ·)
    have u3 := yes (c420 h a0 ·)
    have u4 := (c686 h a0 · a3 a4)
    have u5 := yes (c139 h a4 u1 ·)
    have u6 := yes (c191 h a4 u2 ·)
    have u7 := yes (c418 h a4 u3 ·)
    have u8 := (c645 h · a5 u4)
    have u9 := (c629 h · u8)
    have u10 := yes (c635 h u8 ·)
    have u11 := yes (c547 h · u9 a3)
    have u12 := (c37 h · u10)
    have u13 := (c41 h · u10)
    have u14 := (c43 h · u10)
    have u15 := (c46 h · u10)
    have u16 := (c176 h u10 ·)
    have u17 := (c403 h u10 ·)
    have u18 := yes (c549 h a1 · u11)
    have u19 := (c128 h · u12 u13 u14 u9)
    have u20 := yes (c188 h u16 u6 · u0 a2)
    have u21 := (c552 h a4 a6 u18 ·)
    have u22 := yes (c131 h u20 u5 · u19)
    have u23 := yes (c408 h u20 u7 · u17)
    have u24 := (c548 h u20 u21 ·)
    have u25 := (c124 h · u22)
    have u26 := (c399 h · u23)
    exact c546 h u24 u25 u26 u13 u15

theorem c692 : ¬ W m 432 2 5 → ¬ W m 404 3 4 → ¬ E m 3 4 5 → W m 432 3 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c657 h a0 a3 ·)
    have u1 := (c90 h · u0)
    have u2 := (c92 h · u0)
    have u3 := (c95 h · u0)
    have u4 := (c99 h · u0)
    have u5 := yes (c650 h u0 a3 · a0)
    have u6 := yes (c644 h · u5)
    have u7 := (c630 h · u6)
    have u8 := (c639 h · a0 u6)
    have u9 := yes (c690 h · u8 u7 u0 a0 a1 a2)
    have u10 := (c52 h u9 ·)
    have u11 := (c691 h · u9 u8 u7 u0 a0 a1)
    have u12 := yes (c308 h · u11)
    have u13 := yes (c300 h u0 u12 ·)
    have u14 := yes (c297 h · u13 u10 u8)
    have u15 := (c288 h · u14)
    have u16 := yes (c635 h · u15)
    have u17 := yes (c645 h u16 a0 ·)
    have u18 := yes (c687 h u17 · u8 u7 u0)
    have u19 := yes (c295 h u17 u13 ·)
    have u20 := (c17 h · u18)
    have u21 := (c21 h · u18)
    have u22 := (c26 h · u18)
    have u23 := (c30 h · u18)
    have u24 := (c364 h u18 ·)
    have u25 := yes (c289 h u19 · u7 u15)
    have u26 := (c423 h · u20 u21 u22 u23)
    have u27 := (c7 h · u25)
    have u28 := (c10 h · u25)
    have u29 := (c13 h · u25)
    have u30 := (c363 h u25 ·)
    have u31 := (c422 h · u27 u28 u29)
    have u32 := (c369 h u9 · u30 u24)
    have u33 := (c425 h u9 · u31 u26)
    have u34 := (c377 h u0 · u32)
    have u35 := (c430 h u33 · u1 u2 u3 u4)
    have u36 := yes (c383 h u34 · u11)
    exact c433 h u36 u35

theorem c693 : E m 0 4 5 → W m 440 2 6 → ¬ E m 3 3 4 → ¬ W m 257 2 4 → ¬ E m 1 4 6 → ¬ W m 452 2 4 → ¬ E m 2 3 4 → ¬ E m 2 2 4 → ¬ E m 2 1 4 → ¬ E m 2 0 4 → ¬ E m 0 4 6 → ¬ E m 1 5 6 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    have u0 := yes (c355 h · a2)
    have u1 := yes (c350 h · u0 a6)
    have u2 := (c200 h a0 ·)
    have u3 := (c337 h a0 ·)
    have u4 := (c435 h a0 ·)
    have u5 := yes (c344 h u3 u1 ·)
    have u6 := (c53 h u5 ·)
    have u7 := (c278 h u5 a5 ·)
    have u8 := (c499 h u5 a3 ·)
    have u9 := yes (c298 h · a1 u6 a4 a11)
    have u10 := (c274 h · u7)
    have u11 := (c496 h · u8)
    have u12 := yes (c289 h u9 · a10 a12)
    have u13 := (c202 h · u10)
    have u14 := (c10 h · u12)
    have u15 := (c207 h u5 · u13 u2)
    have u16 := (c436 h · u11 u14 u10)
    have u17 := (c222 h u15 · a7 a6)
    have u18 := (c438 h u5 · u16 u4)
    have u19 := yes (c228 h u17 · a2)
    have u20 := (c443 h u18 · a9 a8 a7 a6)
    exact c445 h u19 u20

theorem c694 : ¬ E m 3 3 4 → ¬ W m 257 2 4 → ¬ E m 1 4 6 → ¬ W m 452 2 4 → ¬ W m 464 2 4 → E m 2 4 6 → ¬ E m 0 4 6 → ¬ E m 1 5 6 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c100 h · a5)
    have u1 := (c96 h · a5)
    have u2 := (c93 h · a5)
    have u3 := (c91 h · a5)
    have u4 := yes (c308 h · a0)
    have u5 := yes (c355 h · a0)
    have u6 := yes (c301 h a5 u4 ·)
    have u7 := yes (c350 h · u5 u0)
    have u8 := (c693 h · u6 a0 a1 a2 a3 u0 u1 u2 u3 a6 a7 a8)
    have u9 := yes (c569 h · u8)
    have u10 := yes (c572 h u9 a4 ·)
    have u11 := yes (c341 h u10 u7 ·)
    have u12 := yes (c340 h u11 · u8)
    have u13 := (c199 h u12 ·)
    have u14 := (c434 h u12 ·)
    have u15 := (c210 h u10 · u13)
    have u16 := (c439 h u10 · u14)
    have u17 := (c222 h u15 · u1 u0)
    have u18 := (c443 h u16 · u3 u2 u1 u0)
    have u19 := yes (c228 h u17 · a0)
    exact c445 h u19 u18

theorem c695 : ¬ E m 0 4 5 → W m 455 2 4 → W m 485 2 4 → W m 476 2 4 → W m 486 2 4 → W m 470 2 4 → ¬ W m 464 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c569 h · a0)
    have u1 := yes (c572 h u0 a6 ·)
    have u2 := (c54 h · u1)
    have u3 := (c58 h · u1)
    have u4 := (c63 h · u1)
    have u5 := (c67 h · u1)
    have u6 := yes (c135 h u1 a5 ·)
    have u7 := yes (c449 h u1 a3 ·)
    have u8 := yes (c595 h u1 a1 ·)
    have u9 := yes (c239 h · a4 u3 u4 u5)
    have u10 := yes (c586 h · a2 u2 u3 u4 u5)
    have u11 := (c125 h · u6)
    have u12 := (c590 h · u8)
    have u13 := (c582 h · u10)
    have u14 := yes (c448 h u7 · u11 a0)
    have u15 := yes (c232 h u9 u13 · u12)
    exact c5 h u15 u14

theorem c696 : E m 1 2 4 → ¬ W m 470 1 4 → ¬ E m 0 2 5 → ¬ E m 0 2 4 → W m 470 2 4 → ¬ W m 452 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c130 h a0 a4 · a1)
    have u1 := (c277 h a0 a5 ·)
    have u2 := (c124 h · u0)
    exact c276 h u1 u2 a3 a2

theorem c697 : ¬ E m 3 4 5 → ¬ E m 3 4 6 → W m 432 3 5 → W m 432 3 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c285 h · a0)
    have u1 := (c555 h · a0 a1)
    have u2 := (c574 h · a0)
    have u3 := yes (c692 h · u1 a0 a2)
    have u4 := (c674 h · u3)
    have u5 := (c684 h u3 · a0)
    have u6 := yes (c620 h · u4)
    have u7 := yes (c635 h · u4)
    have u8 := (c647 h · u5)
    have u9 := (c642 h · u5 u7)
    have u10 := (c653 h · a2 u5)
    have u11 := (c631 h · u8)
    have u12 := yes (c621 h u6 · u9)
    have u13 := yes (c659 h u5 a3 · u10)
    have u14 := yes (c622 h u12 · u10)
    have u15 := (c91 h · u13)
    have u16 := (c93 h · u13)
    have u17 := (c96 h · u13)
    have u18 := (c100 h · u13)
    have u19 := (c103 h · u13)
    have u20 := yes (c652 h u13 a3 · u5)
    have u21 := yes (c623 h u14 ·)
    have u22 := (c573 h · u2 u19)
    have u23 := (c282 h · u0 u19)
    have u24 := (c640 h · u20 u8)
    have u25 := (c507 h u21 ·)
    have u26 := (c503 h u13 u25 ·)
    have u27 := yes (c694 h · u26 u24 u23 u22 u13 u11 u9 u4)
    have u28 := yes (c142 h u27 ·)
    have u29 := yes (c244 h u27 ·)
    have u30 := yes (c395 h u27 ·)
    have u31 := yes (c455 h u27 ·)
    have u32 := yes (c589 h u27 ·)
    have u33 := yes (c603 h u27 ·)
    have u34 := yes (c140 h · u28 u16 u17 u18)
    have u35 := yes (c242 h · u29 u16 u17 u18)
    have u36 := yes (c394 h · u30 u15 u16 u17 u18)
    have u37 := yes (c454 h · u31 u17 u18)
    have u38 := yes (c588 h · u32 u15 u16 u17 u18)
    have u39 := yes (c601 h · u33 u15 u16 u17 u18)
    have u40 := yes (c695 h · u39 u38 u37 u35 u34 u22)
    have u41 := (c26 h · u40)
    have u42 := (c40 h · u40)
    have u43 := (c126 h u40 ·)
    have u44 := (c385 h u40 ·)
    have u45 := (c447 h u40 ·)
    have u46 := (c696 h · u43 u42 u41 u34 u23)
    have u47 := yes (c450 h u45 u37 u46 ·)
    have u48 := (c278 h u47 u23 ·)
    have u49 := yes (c132 h u47 u34 · u43)
    have u50 := yes (c389 h u47 u36 · u44)
    have u51 := (c274 h · u48)
    have u52 := yes (c127 h u49 · u51)
    exact c384 h u52 u50

theorem c698 : E m 0 4 5 → W m 432 2 5 → E m 3 4 5 → W m 432 3 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c674 h · a1)
    have u1 := yes (c620 h · u0)
    have u2 := (c121 h a2 ·)
    have u3 := (c623 h · u2)
    have u4 := yes (c352 h a2 ·)
    have u5 := (c34 h a0 ·)
    have u6 := (c337 h a0 ·)
    have u7 := (c435 h a0 ·)
    have u8 := (c447 h a0 ·)
    have u9 := (c636 h · u5 u0)
    have u10 := (c641 h · a1 u9)
    have u11 := yes (c621 h u1 · u10)
    have u12 := yes (c622 h u11 u3 ·)
    have u13 := yes (c653 h u12 a3 ·)
    have u14 := yes (c648 h u9 u13 · u10)
    have u15 := (c55 h · u14)
    have u16 := (c59 h · u14)
    have u17 := (c64 h · u14)
    have u18 := (c68 h · u14)
    have u19 := (c440 h u7 · u15 u16 u17 u18)
    have u20 := (c344 h u6 · u18)
    have u21 := (c450 h u8 · u17 u18)
    have u22 := yes (c350 h u20 u4 ·)
    exact c676 h u22 u21 u19

theorem c699 : E m 1 4 5 → ¬ W m 432 2 4 → ¬ E m 0 4 5 → W m 432 1 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c570 h · a2)
    have u1 := (c571 h a0 · u0)
    have u2 := (c638 h a0 a1 · a3)
    have u3 := (c670 h · u1)
    exact c634 h u2 a2 u3

theorem c700 : ¬ E m 0 2 3 → ¬ E m 0 2 5 → ¬ E m 0 2 4 → ¬ E m 1 2 4 → ¬ W m 468 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c508 h · a0)
    have u1 := yes (c246 h · a0 a2)
    have u2 := yes (c201 h · a0 a2 a1)
    have u3 := (c205 h · a4 u2)
    have u4 := yes (c509 h u0 · u3)
    have u5 := yes (c251 h u1 · u3 a3)
    have u6 := yes (c510 h u4 · a6)
    have u7 := yes (c256 h u5 · a6 a5)
    have u8 := yes (c511 h u6 ·)
    exact c259 h u8 u7

theorem c701 : ¬ E m 0 2 5 → ¬ E m 0 2 4 → E m 1 4 6 → ¬ E m 0 4 6 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → ¬ W m 468 2 3 → E m 2 3 4 → ¬ E m 0 4 5 → ¬ E m 0 5 6 → W m 412 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have u0 := (c94 h · a7)
    have u1 := (c87 h · a7)
    have u2 := yes (c700 h · a0 a1 a4 a6 u0 u1)
    have u3 := (c4 h u2 ·)
    have u4 := (c12 h u2 ·)
    have u5 := (c13 h u2 ·)
    have u6 := yes (c197 h u2 ·)
    have u7 := (c367 h · a0 u4 a8)
    have u8 := (c368 h · u3 u5 a3 a9)
    have u9 := yes (c212 h u6 a6 a5 ·)
    have u10 := (c373 h a2 · u8)
    have u11 := (c370 h u9 · u7)
    exact c376 h a7 a10 u11 u10

theorem c702 : ¬ E m 0 2 4 → E m 1 4 6 → ¬ E m 0 4 6 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → ¬ W m 468 2 3 → ¬ E m 1 4 5 → W m 472 2 5 → E m 2 3 4 → ¬ E m 0 4 5 → ¬ E m 0 5 6 → W m 412 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    have u0 := (c94 h · a8)
    have u1 := (c87 h · a8)
    have u2 := yes (c701 h · a0 a1 a2 a3 a4 a5 a8 a9 a10 a11)
    have u3 := (c3 h · u2)
    have u4 := (c39 h u2 ·)
    have u5 := yes (c508 h · u3)
    have u6 := yes (c246 h · u3 a0)
    have u7 := (c340 h · u4 a9)
    have u8 := yes (c345 h u7 a7 · a6)
    have u9 := (c51 h · u8)
    have u10 := yes (c509 h u5 · u9)
    have u11 := yes (c251 h u6 · u9 a3)
    have u12 := yes (c510 h u10 · u1)
    have u13 := yes (c256 h u11 · u1 u0)
    have u14 := yes (c511 h u12 ·)
    exact c259 h u14 u13

theorem c703 : ¬ E m 0 4 6 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → ¬ E m 1 4 5 → ¬ W m 400 2 4 → W m 472 2 5 → E m 2 3 4 → ¬ E m 0 4 5 → W m 432 2 5 → E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c119 h · a9)
    have u1 := (c117 h · a9)
    have u2 := (c227 h · u1 u0)
    have u3 := yes (c203 h · a7)
    have u4 := yes (c214 h u3 · a3)
    have u5 := (c218 h a6 u2 · u4)
    have u6 := (c674 h · a8)
    have u7 := yes (c620 h · u6)
    have u8 := (c121 h a9 ·)
    have u9 := (c623 h · u8)
    have u10 := yes (c381 h a9 ·)
    have u11 := (c636 h · a0 u6)
    have u12 := yes (c528 h · a7 a0)
    have u13 := (c641 h · a8 u11)
    have u14 := yes (c530 h u12 a4 a3 ·)
    have u15 := yes (c621 h u7 · u13)
    have u16 := yes (c622 h u15 u9 ·)
    have u17 := yes (c702 h · u14 a0 a1 a2 u5 a3 a5 a6 a7 u6 u10)
    have u18 := (c28 h u17 ·)
    have u19 := (c29 h u17 ·)
    have u20 := yes (c539 h · a7 a0 u18)
    have u21 := yes (c575 h · a7 a0 u18 u19)
    have u22 := yes (c540 h u14 · u20)
    have u23 := yes (c576 h u14 · u21)
    have u24 := yes (c543 h u16 · u22)
    have u25 := yes (c579 h u16 · u23)
    have u26 := yes (c544 h u24 ·)
    exact c580 h u26 u25

theorem c704 : E m 1 4 7 → W m 445 2 4 → ¬ W m 445 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c56 h · a0)
    have u1 := (c60 h · a0)
    exact c473 h a2 a1 u0 u1 a3 a4

theorem c705 : ¬ E m 1 2 4 → ¬ E m 1 3 4 → ¬ E m 1 4 5 → ¬ W m 208 2 4 → ¬ W m 400 2 4 → W m 472 2 5 → E m 2 3 4 → ¬ E m 0 4 5 → W m 432 2 5 → E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := yes (c703 h · a0 a1 a2 a4 a5 a6 a7 a8 a9)
    have u1 := (c175 h u0 ·)
    have u2 := yes (c463 h u0 ·)
    have u3 := yes (c464 h u0 ·)
    have u4 := (c469 h u0 ·)
    have u5 := (c187 h u1 · a0 a1)
    have u6 := (c465 h · a3 u2 u3)
    have u7 := (c189 h a6 · u5)
    have u8 := yes (c196 h u7 ·)
    have u9 := yes (c478 h u8 ·)
    have u10 := yes (c475 h a6 u9 ·)
    have u11 := (c704 h · u10 u4 a0 a1)
    have u12 := yes (c466 h u2 a3 a2 u6 u11 ·)
    have u13 := (c57 h · u12)
    have u14 := (c61 h · u12)
    exact c473 h u4 u10 u13 u14 a0 a1

theorem c706 : E m 1 2 4 → ¬ E m 1 4 5 → ¬ W m 432 2 4 → ¬ W m 208 2 4 → ¬ E m 0 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c64 h a0 ·)
    have u1 := (c65 h a0 ·)
    have u2 := (c66 h a0 ·)
    have u3 := (c643 h · a2 a1 u0)
    have u4 := (c466 h · a3 a1 u0 u1 u2)
    have u5 := yes (c634 h u3 a4 ·)
    exact c463 h u5 u4

theorem c707 : E m 2 3 4 → ¬ E m 0 4 5 → W m 432 2 5 → ¬ E m 2 4 5 → E m 3 4 5 → ¬ W m 432 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c674 h · a2)
    have u1 := yes (c635 h · u0)
    have u2 := (c536 h a4 ·)
    have u3 := (c468 h a4 ·)
    have u4 := yes (c353 h a4 ·)
    have u5 := (c88 h a0 ·)
    have u6 := (c100 h a0 ·)
    have u7 := (c101 h a0 ·)
    have u8 := (c102 h a0 ·)
    have u9 := yes (c351 h · u4 u5 a3)
    have u10 := (c534 h · u2 a3 u6)
    have u11 := (c467 h · u3 a3 u6 u7 u8)
    have u12 := (c654 h · a5 a3 u6)
    have u13 := (c699 h · u12 a1 u1)
    have u14 := (c706 h · u13 u12 u11 a1)
    have u15 := yes (c705 h u14 · u13 u11 u10 u9 a0 a1 a2 a4)
    have u16 := (c68 h u15 ·)
    have u17 := (c69 h u15 ·)
    have u18 := (c70 h u15 ·)
    have u19 := (c643 h · u12 u13 u16)
    have u20 := (c466 h · u11 u13 u16 u17 u18)
    have u21 := yes (c634 h u19 a1 ·)
    exact c463 h u21 u20

theorem c708 : E m 0 3 5 → E m 0 4 6 → ¬ E m 2 3 4 → ¬ E m 2 4 5 → E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c463 h a1 ·)
    have u1 := yes (c306 h a4 ·)
    have u2 := yes (c304 h · u1 a2)
    have u3 := (c287 h a1 ·)
    have u4 := (c290 h · u2 u3)
    have u5 := yes (c296 h u3 u2 ·)
    have u6 := (c69 h u5 ·)
    have u7 := (c292 h · u2 u3)
    have u8 := (c70 h u5 ·)
    have u9 := yes (c466 h u0 · u4 u7 u6 u8)
    have u10 := (c365 h a1 ·)
    have u11 := (c147 h a1 ·)
    have u12 := (c468 h a4 ·)
    have u13 := yes (c381 h a4 ·)
    have u14 := yes (c160 h a4 ·)
    have u15 := (c146 h a0 ·)
    have u16 := (c362 h a0 ·)
    have u17 := (c151 h u5 · u15 u11)
    have u18 := (c369 h u5 · u16 u10)
    have u19 := (c156 h · u14 u17)
    have u20 := yes (c379 h u18 u13 · a2)
    have u21 := (c97 h u20 ·)
    have u22 := (c98 h u20 ·)
    exact c467 h u9 u12 a3 u19 u21 u22

theorem c709 : E m 0 4 6 → ¬ E m 2 3 4 → ¬ E m 0 4 5 → ¬ E m 2 4 5 → E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c306 h a4 ·)
    have u1 := yes (c304 h · u0 a1)
    have u2 := yes (c353 h a4 ·)
    have u3 := (c175 h a0 ·)
    have u4 := (c287 h a0 ·)
    have u5 := (c469 h a0 ·)
    have u6 := yes (c296 h u4 u1 ·)
    have u7 := (c290 h · u1 u4)
    have u8 := (c471 h u6 · u5)
    have u9 := (c52 h u6 ·)
    have u10 := (c178 h u6 · u3)
    have u11 := (c708 h · a0 a1 a3 a4)
    have u12 := (c340 h · u11 a2)
    have u13 := (c345 h u12 · u9 u7)
    have u14 := yes (c351 h u13 u2 · a3)
    have u15 := (c190 h u14 · u10)
    have u16 := (c476 h u14 · u8)
    have u17 := yes (c196 h u15 ·)
    exact c478 h u17 u16

theorem c710 : ¬ E m 2 4 5 → E m 3 4 5 → ¬ W m 432 3 4 → W m 432 3 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c121 h a1 ·)
    have u1 := (c623 h · u0)
    have u2 := (c117 h · a1)
    have u3 := (c260 h · u2)
    have u4 := (c462 h a1 ·)
    have u5 := yes (c353 h a1 ·)
    have u6 := yes (c306 h a1 ·)
    have u7 := yes (c226 h a1 ·)
    have u8 := yes (c657 h · a3 a0)
    have u9 := (c674 h · u8)
    have u10 := yes (c620 h · u9)
    have u11 := yes (c635 h · u9)
    have u12 := (c698 h · u8 a1 a3)
    have u13 := (c707 h · u12 u8 a0 a1 a2)
    have u14 := yes (c304 h · u6 u13)
    have u15 := (c257 h · u3 u13)
    have u16 := (c709 h · u13 u12 a0 a1)
    have u17 := (c636 h · u16 u9)
    have u18 := (c641 h · u8 u17)
    have u19 := yes (c621 h u10 · u18)
    have u20 := yes (c622 h u19 u1 ·)
    have u21 := (c106 h · u20)
    have u22 := (c108 h · u20)
    have u23 := (c110 h · u20)
    have u24 := yes (c653 h u20 a3 ·)
    have u25 := yes (c351 h · u5 u22 a0)
    have u26 := yes (c223 h · u7 u21 u22 a0)
    have u27 := (c654 h · a2 a0 u23)
    have u28 := yes (c648 h u17 u24 · u18)
    have u29 := (c699 h · u27 u12 u11)
    have u30 := (c68 h · u28)
    have u31 := yes (c293 h u28 u14 ·)
    have u32 := (c252 h · u15 u30)
    have u33 := yes (c289 h u31 · u16 u9)
    have u34 := (c245 h · u32)
    have u35 := (c16 h · u33)
    have u36 := yes (c458 h u33 ·)
    have u37 := (c202 h · u34)
    have u38 := (c340 h · u35 u12)
    have u39 := yes (c460 h u28 · u36)
    have u40 := yes (c345 h u38 u25 · u29)
    have u41 := (c461 h u20 u4 · u39)
    have u42 := yes (c209 h u40 u26 u37 ·)
    have u43 := (c459 h u40 u41 ·)
    have u44 := yes (c204 h u42 · u35 u12)
    exact c457 h u44 u43

theorem c711 : ¬ E m 0 4 5 → ¬ E m 1 4 5 → ¬ E m 0 4 6 → ¬ W m 432 2 5 → ¬ W m 400 2 4 → W m 405 2 4 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c528 h · a0 a2)
    have u1 := (c687 h · a0 a1 a2 a6)
    have u2 := yes (c530 h u0 a4 a1 ·)
    have u3 := (c645 h · a3 u1)
    have u4 := yes (c268 h u2 a5 ·)
    have u5 := yes (c635 h u3 ·)
    exact c264 h u5 u4

theorem c712 : E m 3 4 5 → W m 432 3 5 → W m 432 3 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c667 h · a1 a2)
    have u1 := yes (c272 h a0 ·)
    have u2 := (c525 h a0 ·)
    have u3 := (c537 h a0 ·)
    have u4 := yes (c710 h · a0 u0 a1)
    have u5 := (c103 h u4 ·)
    have u6 := (c109 h u4 ·)
    have u7 := yes (c271 h u4 u1 ·)
    have u8 := (c521 h u4 u2 ·)
    have u9 := (c532 h u4 u3 ·)
    have u10 := yes (c659 h · a2 u5 u6)
    have u11 := (c683 h u4 · u10)
    have u12 := yes (c650 h u4 a1 · u11)
    have u13 := yes (c644 h · u12)
    have u14 := (c630 h · u13)
    have u15 := (c639 h · u11 u13)
    have u16 := yes (c711 h · u15 u14 u11 u9 u7 u4)
    have u17 := (c262 h u16 ·)
    have u18 := yes (c512 h u16 ·)
    have u19 := yes (c685 h u16 · u15 u4 u11)
    have u20 := (c267 h · u7 u17)
    have u21 := yes (c520 h u18 u8 u15 u20 ·)
    exact c69 h u19 u21

theorem c713 : ¬ W m 432 2 5 → E m 0 4 5 → E m 3 4 6 → ¬ E m 3 4 5 → W m 432 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c629 h a1 ·)
    have u1 := yes (c545 h a1 ·)
    have u2 := yes (c692 h a0 · a3 a4)
    have u3 := yes (c645 h u0 a0 ·)
    have u4 := (c554 h a2 u2 ·)
    have u5 := yes (c550 h u3 · u1)
    exact c553 h u5 u4

theorem c714 : E m 0 4 5 → ¬ E m 0 4 6 → E m 3 4 6 → ¬ E m 3 4 5 → W m 432 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c123 h a2 ·)
    have u1 := (c538 h · u0)
    have u2 := (c44 h a0 ·)
    have u3 := yes (c527 h a0 ·)
    have u4 := (c636 h · a1 u2)
    have u5 := yes (c713 h · a0 a2 a3 a4)
    have u6 := (c684 h u5 · a3)
    have u7 := (c641 h · u5 u4)
    have u8 := (c653 h · a4 u6)
    have u9 := yes (c531 h u3 · u7)
    exact c535 h u9 u1 u8

theorem c715 : E m 2 4 5 → ¬ E m 0 4 6 → W m 432 3 5 → W m 432 3 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c712 h · a2 a3)
    have u1 := yes (c697 h u0 · a2 a3)
    have u2 := (c714 h · a1 u1 u0 a2)
    have u3 := yes (c528 h · u2 a1)
    have u4 := (c123 h u1 ·)
    have u5 := (c538 h · u4)
    have u6 := yes (c273 h u1 ·)
    have u7 := (c103 h a0 ·)
    have u8 := (c109 h a0 ·)
    have u9 := yes (c271 h a0 u6 ·)
    have u10 := (c532 h a0 u5 ·)
    have u11 := (c533 h a0 u5 ·)
    have u12 := yes (c659 h · a3 u7 u8)
    have u13 := (c529 h · u11 u3)
    have u14 := (c684 h · u12 u0)
    exact c711 h u2 u13 a1 u14 u10 u9 a0

theorem c716 : ¬ E m 0 4 6 → W m 432 3 5 → W m 432 3 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c712 h · a1 a2)
    have u1 := yes (c697 h u0 · a1 a2)
    have u2 := (c123 h u1 ·)
    have u3 := (c538 h · u2)
    have u4 := (c574 h · u0)
    have u5 := (c714 h · a0 u1 u0 a1)
    have u6 := yes (c569 h · u5)
    have u7 := yes (c528 h · u5 a0)
    have u8 := (c715 h · a0 a1 a2)
    have u9 := yes (c657 h · a1 u8)
    have u10 := (c573 h · u4 u8)
    have u11 := (c684 h u9 · u0)
    have u12 := yes (c572 h u6 u10 ·)
    have u13 := (c653 h · a1 u11)
    have u14 := yes (c529 h u12 · u7)
    exact c535 h u14 u3 u13

theorem c717 : W m 432 3 5 → W m 432 3 6 → False :=
  by
    intro a0 a1
    have u0 := (c712 h · a0 a1)
    have u1 := (c574 h · u0)
    have u2 := yes (c697 h u0 · a0 a1)
    have u3 := (c118 h · u2)
    have u4 := yes (c716 h · a0 a1)
    have u5 := (c18 h · u4)
    have u6 := (c22 h · u4)
    have u7 := (c27 h · u4)
    have u8 := (c31 h · u4)
    have u9 := (c34 h · u4)
    have u10 := (c287 h u4 ·)
    have u11 := (c365 h u4 ·)
    have u12 := yes (c670 h u4 ·)
    have u13 := (c423 h · u5 u6 u7 u8)
    have u14 := (c570 h · u9)
    have u15 := (c571 h · u12 u14)
    have u16 := yes (c573 h u12 u1 ·)
    exact c681 h u3 u15 u13 u11 u10 u9 u16

theorem c718 : E m 2 5 6 → ¬ E m 1 4 5 → W m 400 1 4 → ¬ W m 432 3 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c666 h a3 ·)
    have u1 := yes (c661 h u0 · a3)
    have u2 := yes (c655 h · u1)
    have u3 := yes (c644 h · u2)
    have u4 := (c630 h · u3)
    have u5 := (c649 h · a3 u2)
    have u6 := yes (c566 h u0 ·)
    have u7 := (c536 h u0 ·)
    have u8 := yes (c307 h u0 ·)
    have u9 := yes (c161 h u0 ·)
    have u10 := (c110 h · a0)
    have u11 := yes (c157 h a0 u9 ·)
    have u12 := yes (c302 h a0 u8 ·)
    have u13 := yes (c563 h a0 u6 ·)
    have u14 := (c534 h · u7 u5 u10)
    have u15 := yes (c530 h a2 u14 a1 ·)
    have u16 := yes (c640 h u15 u2 ·)
    have u17 := yes (c636 h u16 u4 ·)
    have u18 := (c148 h u17 ·)
    have u19 := (c288 h u17 ·)
    have u20 := (c557 h u17 ·)
    have u21 := yes (c297 h u19 u12 · a1)
    have u22 := yes (c152 h u21 u11 · u18)
    have u23 := yes (c559 h u21 u13 · u20)
    have u24 := (c144 h · u22)
    exact c558 h u23 u24

theorem c719 : E m 1 3 5 → ¬ W m 405 2 4 → ¬ W m 405 1 5 → ¬ E m 0 2 6 → ¬ E m 0 2 5 → ¬ W m 484 2 4 → ¬ E m 1 2 6 → ¬ E m 1 2 4 → ¬ E m 0 2 4 → ¬ W m 388 2 5 → E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have u0 := (c117 h · a10)
    have u1 := (c116 h · a10)
    have u2 := yes (c261 h · u1 u0)
    have u3 := (c323 h a10 ·)
    have u4 := yes (c272 h a10 ·)
    have u5 := (c51 h · a0)
    have u6 := (c74 h · a0)
    have u7 := (c266 h a0 · a2)
    have u8 := (c314 h a0 a9 ·)
    have u9 := (c270 h · u4 u7 a1)
    have u10 := (c309 h · u8)
    have u11 := yes (c258 h a5 u2 · u9)
    have u12 := yes (c311 h · u10 a8 a4 a3)
    have u13 := (c318 h u11 u3 ·)
    exact c315 h u12 u13 u5 a7 u6 a6

theorem c720 : E m 1 4 6 → ¬ W m 481 1 4 → ¬ E m 0 3 4 → ¬ E m 0 2 4 → ¬ W m 388 2 5 → W m 472 2 4 → ¬ E m 1 4 5 → ¬ W m 432 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c248 h · a3 a2)
    have u1 := yes (c666 h a7 ·)
    have u2 := yes (c661 h u1 · a7)
    have u3 := yes (c655 h · u2)
    have u4 := yes (c644 h · u3)
    have u5 := (c630 h · u4)
    have u6 := (c649 h · a7 u3)
    have u7 := (c117 h · u1)
    have u8 := (c119 h · u1)
    have u9 := (c354 h · u7 u8)
    have u10 := (c492 h · u7)
    have u11 := (c116 h · u1)
    have u12 := yes (c261 h · u11 u7)
    have u13 := (c115 h · u1)
    have u14 := (c114 h · u1)
    have u15 := yes (c493 h · u14 u13 u11 u7)
    have u16 := (c323 h u1 ·)
    have u17 := yes (c307 h u1 ·)
    have u18 := yes (c272 h u1 ·)
    have u19 := (c663 h · a7)
    have u20 := (c324 h · u19)
    have u21 := (c55 h · a0)
    have u22 := (c59 h · a0)
    have u23 := (c64 h · a0)
    have u24 := (c68 h · a0)
    have u25 := (c78 h · a0)
    have u26 := (c79 h · a0)
    have u27 := (c80 h a0 ·)
    have u28 := yes (c640 h a0 u3 ·)
    have u29 := (c488 h a1 · u21 u22 u23 u24)
    have u30 := (c253 h u0 · u23 u24)
    have u31 := (c317 h · a4 u27)
    have u32 := yes (c636 h u28 u5 ·)
    have u33 := (c310 h · u31)
    have u34 := (c43 h · u32)
    have u35 := (c46 h · u32)
    have u36 := (c263 h u32 ·)
    have u37 := (c264 h u32 ·)
    have u38 := (c288 h u32 ·)
    have u39 := yes (c338 h · a2 u34)
    have u40 := (c268 h a0 · u37)
    have u41 := (c719 h · u40 u36 u35 u33 u30 u25 u23 a3 a4 u1)
    have u42 := (c297 h u38 · u41 a6)
    have u43 := yes (c342 h u39 · u24 u41)
    have u44 := yes (c305 h u42 u17 · u6)
    have u45 := (c346 h · u9 u43 a5)
    have u46 := (c319 h u44 u20 ·)
    have u47 := (c490 h · u10 u45)
    have u48 := yes (c258 h u30 u12 · u45)
    have u49 := (c316 h · u46 u24 u41 u26)
    have u50 := (c487 h · u47 u24)
    have u51 := (c318 h u48 u16 ·)
    have u52 := yes (c269 h u48 u18 · u40)
    have u53 := yes (c489 h u48 u15 · u29)
    have u54 := (c309 h · u49)
    have u55 := (c265 h · u52 u36)
    have u56 := (c484 h · u53 u50)
    have u57 := yes (c311 h · u54 a3 u33 u35)
    exact c315 h u57 u51 u56 u23 u55 u25

theorem c721 : E m 0 2 3 → ¬ W m 484 2 3 → W m 481 2 4 → ¬ W m 481 1 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c245 h a0 ·)
    have u1 := (c481 h a0 ·)
    have u2 := yes (c252 h u0 a1 ·)
    exact c486 h u2 a2 u1 a3

theorem c722 : ¬ E m 0 0 4 → ¬ E m 0 3 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 1 4 5 → ¬ E m 0 4 5 → ¬ W m 432 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c248 h · a3 a1)
    have u1 := (c663 h · a6)
    have u2 := (c324 h · u1)
    have u3 := yes (c666 h a6 ·)
    have u4 := yes (c661 h u3 · a6)
    have u5 := yes (c655 h · u4)
    have u6 := yes (c644 h · u5)
    have u7 := (c630 h · u6)
    have u8 := yes (c528 h · a5 u7)
    have u9 := (c718 h · a4 u8 a6)
    have u10 := (c322 h · u2 u9)
    have u11 := yes (c339 h · a5)
    have u12 := yes (c343 h u11 · a4)
    have u13 := yes (c149 h · a5 u7)
    have u14 := yes (c203 h · a5)
    have u15 := (c649 h · a6 u5)
    have u16 := (c117 h · u3)
    have u17 := (c119 h · u3)
    have u18 := (c227 h · u16 u17)
    have u19 := (c260 h · u16)
    have u20 := (c116 h · u3)
    have u21 := yes (c261 h · u20 u16)
    have u22 := (c115 h · u3)
    have u23 := (c114 h · u3)
    have u24 := yes (c493 h · u23 u22 u20 u16)
    have u25 := (c536 h u3 ·)
    have u26 := (c483 h · a0 a2 a3 a1)
    have u27 := (c423 h · a0 a2 a3 a1)
    have u28 := (c720 h · u26 a1 a3 u10 u12 a4 a6)
    have u29 := yes (c530 h u8 · a4 u28)
    have u30 := yes (c534 h u29 u25 u15 ·)
    have u31 := (c91 h · u30)
    have u32 := (c93 h · u30)
    have u33 := (c96 h · u30)
    have u34 := (c100 h · u30)
    have u35 := yes (c491 h · u24 u31 u32 u33 u34)
    have u36 := (c257 h · u19 u34)
    have u37 := yes (c258 h · u21 u33 u34)
    have u38 := (c721 h · u36 u35 u26)
    have u39 := (c247 h · u38)
    have u40 := yes (c508 h · u38)
    have u41 := yes (c246 h · u38 a3)
    have u42 := (c250 h · u37 u39 u0)
    have u43 := (c249 h · u36 u41)
    have u44 := yes (c253 h u0 u37 · u42)
    have u45 := yes (c509 h u40 · u43)
    have u46 := yes (c485 h u44 u35 · u26)
    have u47 := (c424 h u44 · u27)
    have u48 := (c479 h · u46)
    have u49 := yes (c482 h u46 · u48)
    have u50 := yes (c143 h u49 ·)
    have u51 := (c0 h u49 ·)
    have u52 := yes (c150 h u44 · u50 u13)
    have u53 := yes (c201 h · u38 a3 u51)
    have u54 := yes (c206 h u44 · u53 u14)
    have u55 := (c217 h · u18 u54)
    have u56 := yes (c510 h u45 · u55)
    have u57 := yes (c511 h u56 ·)
    have u58 := (c159 h u57 ·)
    have u59 := yes (c431 h u57 ·)
    have u60 := (c154 h · u58 u52)
    have u61 := (c155 h · u58 u52)
    exact c429 h u47 u59 u60 u61

theorem c723 : E m 1 2 4 → W m 16 1 4 → W m 272 1 4 → ¬ E m 1 4 5 → W m 400 1 4 → ¬ W m 432 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c666 h a5 ·)
    have u1 := yes (c661 h u0 · a5)
    have u2 := yes (c655 h · u1)
    have u3 := (c649 h · a5 u2)
    have u4 := (c536 h u0 ·)
    have u5 := (c64 h a0 ·)
    have u6 := (c65 h a0 ·)
    have u7 := (c66 h a0 ·)
    have u8 := yes (c530 h a4 · a3 u5)
    have u9 := yes (c541 h a2 · a3 u5 u6)
    have u10 := yes (c577 h a1 · a3 u5 u6 u7)
    have u11 := yes (c534 h u8 u4 u3 ·)
    have u12 := yes (c542 h u11 · u9)
    have u13 := yes (c578 h u11 · u10)
    have u14 := yes (c544 h u12 ·)
    exact c580 h u14 u13

theorem c724 : E m 2 2 4 → W m 304 1 4 → ¬ E m 1 4 5 → W m 400 1 4 → ¬ W m 432 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c666 h a4 ·)
    have u1 := yes (c661 h u0 · a4)
    have u2 := yes (c655 h · u1)
    have u3 := yes (c644 h · u2)
    have u4 := (c630 h · u3)
    have u5 := (c649 h · a4 u2)
    have u6 := (c536 h u0 ·)
    have u7 := (c524 h u0 ·)
    have u8 := (c96 h a0 ·)
    have u9 := (c97 h a0 ·)
    have u10 := (c534 h · u6 u5 u8)
    have u11 := (c523 h · u7 u5 u8 u9)
    have u12 := yes (c530 h a3 u10 a2 ·)
    have u13 := (c518 h u12 u11 a1 ·)
    have u14 := yes (c640 h u12 u2 ·)
    have u15 := (c514 h · u13)
    exact c636 h u14 u4 u15

theorem c725 : ¬ E m 1 2 3 → W m 484 1 2 → W m 500 1 2 → ¬ E m 2 2 4 → ¬ E m 1 2 4 → ¬ W m 484 3 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c509 h a2 · a0)
    have u1 := yes (c251 h a1 · a0 a4)
    have u2 := (c254 h · a5 u1)
    have u3 := yes (c510 h u0 · u2)
    have u4 := yes (c256 h u1 · u2 a3)
    have u5 := yes (c511 h u3 ·)
    exact c259 h u5 u4

theorem c726 : ¬ E m 0 2 3 → ¬ E m 2 2 4 → ¬ E m 1 2 4 → ¬ E m 0 3 4 → ¬ E m 0 2 4 → W m 472 2 4 → W m 468 2 4 → E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c117 h · a7)
    have u1 := (c119 h · a7)
    have u2 := (c354 h · u0 u1)
    have u3 := (c227 h · u0 u1)
    have u4 := (c260 h · u0)
    have u5 := yes (c508 h · a0)
    have u6 := yes (c246 h · a0 a4)
    have u7 := yes (c725 h · u6 u5 a1 a2 u4)
    have u8 := (c50 h u7 ·)
    have u9 := (c51 h u7 ·)
    have u10 := yes (c249 h u7 · u6)
    have u11 := yes (c257 h u10 u4 ·)
    have u12 := (c255 h · u4 u10)
    have u13 := (c218 h u11 u3 · a6)
    have u14 := (c346 h u11 u2 · a5)
    have u15 := yes (c700 h a0 · a4 a2 u13 a1 u12)
    have u16 := (c342 h · u14 u8 u9)
    have u17 := (c39 h u15 ·)
    exact c338 h u16 a3 u17

theorem c727 : ¬ E m 0 3 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 1 4 5 → ¬ E m 0 4 5 → ¬ W m 432 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c663 h · a5)
    have u1 := (c324 h · u0)
    have u2 := yes (c666 h a5 ·)
    have u3 := yes (c661 h u2 · a5)
    have u4 := yes (c655 h · u3)
    have u5 := yes (c644 h · u4)
    have u6 := (c630 h · u5)
    have u7 := yes (c528 h · a4 u6)
    have u8 := (c718 h · a3 u7 a5)
    have u9 := (c322 h · u1 u8)
    have u10 := yes (c339 h · a4)
    have u11 := yes (c343 h u10 · a3)
    have u12 := yes (c203 h · a4)
    have u13 := yes (c214 h u12 · a3)
    have u14 := (c649 h · a5 u4)
    have u15 := (c117 h · u2)
    have u16 := (c260 h · u15)
    have u17 := (c628 h u2 ·)
    have u18 := yes (c353 h u2 ·)
    have u19 := yes (c722 h · a0 a1 a2 a3 a4 a5)
    have u20 := (c19 h u19 ·)
    have u21 := (c20 h u19 ·)
    have u22 := yes (c515 h · a4 u6 u20)
    have u23 := yes (c539 h · a4 u6 u20)
    have u24 := yes (c625 h · a4 u6 u20)
    have u25 := yes (c575 h · a4 u6 u20 u21)
    have u26 := (c723 h · u25 u23 a3 u7 a5)
    have u27 := (c724 h · u22 a3 u7 a5)
    have u28 := yes (c726 h · u27 u26 a0 a2 u11 u13 u2)
    have u29 := (c12 h u28 ·)
    have u30 := (c13 h u28 ·)
    have u31 := (c14 h u28 ·)
    have u32 := yes (c245 h u28 ·)
    have u33 := yes (c309 h u28 ·)
    have u34 := (c340 h · u29 a4)
    have u35 := yes (c624 h · a0 u29 u30 u31)
    have u36 := (c314 h · u9 u33)
    have u37 := (c345 h u34 · u36 a3)
    have u38 := yes (c351 h u37 u18 · u14)
    have u39 := (c88 h · u38)
    have u40 := (c627 h u38 u17 ·)
    have u41 := (c257 h · u16 u39)
    have u42 := (c626 h · u40 u35 u24)
    exact c252 h u32 u41 u42

theorem c728 : E m 0 3 4 → ¬ E m 0 2 4 → ¬ E m 1 4 5 → ¬ E m 0 4 5 → ¬ W m 432 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c339 h · a3)
    have u1 := yes (c343 h u0 · a2)
    have u2 := yes (c666 h a4 ·)
    have u3 := yes (c661 h u2 · a4)
    have u4 := yes (c655 h · u3)
    have u5 := yes (c644 h · u4)
    have u6 := (c630 h · u5)
    have u7 := yes (c528 h · a3 u6)
    have u8 := (c117 h · u2)
    have u9 := (c119 h · u2)
    have u10 := (c354 h · u8 u9)
    have u11 := (c260 h · u8)
    have u12 := (c11 h · a0)
    have u13 := (c32 h a0 ·)
    have u14 := (c33 h a0 ·)
    have u15 := yes (c336 h a0 ·)
    have u16 := yes (c508 h · u12)
    have u17 := yes (c246 h · u12 a1)
    have u18 := yes (c515 h · a3 u6 u13)
    have u19 := yes (c539 h · a3 u6 u13)
    have u20 := yes (c575 h · a3 u6 u13 u14)
    have u21 := (c724 h · u18 a2 u7 a4)
    have u22 := (c723 h · u20 u19 a2 u7 a4)
    have u23 := yes (c725 h · u17 u16 u21 u22 u11)
    have u24 := (c50 h u23 ·)
    have u25 := (c51 h u23 ·)
    have u26 := yes (c249 h u23 · u17)
    have u27 := yes (c342 h u15 · u24 u25)
    have u28 := yes (c257 h u26 u11 ·)
    exact c346 h u28 u10 u27 u1

theorem c729 : ¬ E m 0 2 4 → ¬ E m 1 4 5 → ¬ E m 0 4 5 → ¬ W m 432 3 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c663 h · a3)
    have u1 := (c324 h · u0)
    have u2 := yes (c666 h a3 ·)
    have u3 := yes (c661 h u2 · a3)
    have u4 := yes (c655 h · u3)
    have u5 := yes (c644 h · u4)
    have u6 := (c630 h · u5)
    have u7 := yes (c528 h · a2 u6)
    have u8 := (c718 h · a1 u7 a3)
    have u9 := (c322 h · u1 u8)
    have u10 := yes (c339 h · a2)
    have u11 := yes (c343 h u10 · a1)
    have u12 := yes (c203 h · a2)
    have u13 := yes (c214 h u12 · a1)
    have u14 := (c649 h · a3 u4)
    have u15 := (c117 h · u2)
    have u16 := (c260 h · u15)
    have u17 := (c116 h · u2)
    have u18 := (c115 h · u2)
    have u19 := (c114 h · u2)
    have u20 := yes (c493 h · u19 u18 u17 u15)
    have u21 := (c536 h u2 ·)
    have u22 := (c728 h · a0 a1 a2 a3)
    have u23 := yes (c727 h u22 · a0 a1 a2 a3)
    have u24 := (c23 h u23 ·)
    have u25 := (c24 h u23 ·)
    have u26 := (c480 h u23 ·)
    have u27 := yes (c515 h · a2 u6 u24)
    have u28 := yes (c539 h · a2 u6 u24)
    have u29 := yes (c575 h · a2 u6 u24 u25)
    have u30 := (c720 h · u26 u22 a0 u9 u11 a1 a3)
    have u31 := (c724 h · u27 a1 u7 a3)
    have u32 := (c723 h · u29 u28 a1 u7 a3)
    have u33 := yes (c530 h u7 · a1 u30)
    have u34 := yes (c726 h · u31 u32 u22 a0 u11 u13 u2)
    have u35 := yes (c534 h u33 u21 u14 ·)
    have u36 := (c91 h · u35)
    have u37 := (c93 h · u35)
    have u38 := (c100 h · u35)
    have u39 := yes (c491 h · u20 u36 u37 u31 u38)
    have u40 := (c257 h · u16 u38)
    exact c721 h u34 u40 u39 u26

theorem c730 : E m 1 2 3 → ¬ E m 2 3 4 → E m 0 2 4 → E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c325 h a2 ·)
    have u1 := yes (c198 h a2 ·)
    have u2 := (c117 h · a3)
    have u3 := (c119 h · a3)
    have u4 := (c227 h · u2 u3)
    have u5 := (c335 h a3 ·)
    have u6 := yes (c205 h a0 · u1)
    have u7 := yes (c328 h a0 · u0)
    have u8 := yes (c221 h u6 u4 a1 ·)
    exact c332 h u8 u5 u7

theorem c731 : W m 468 1 5 → ¬ E m 0 2 5 → ¬ E m 0 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c199 h · a0)
    exact c204 h a0 a1 u0 a2

theorem c732 : E m 2 3 5 → ¬ E m 1 3 5 → ¬ W m 468 2 3 → ¬ W m 468 1 5 → W m 148 1 2 → E m 3 4 5 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c335 h a5 ·)
    have u1 := yes (c226 h a5 ·)
    have u2 := (c333 h a0 u0 ·)
    have u3 := yes (c219 h a0 u1 a2 ·)
    have u4 := (c329 h · u2 a4)
    exact c215 h a3 u3 u4 a1 a6

theorem c733 : ¬ E m 1 3 5 → ¬ W m 468 2 3 → W m 400 1 4 → ¬ W m 432 3 5 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c526 h · a2)
    have u1 := yes (c729 h · a4 u0 a3)
    have u2 := (c5 h u1 ·)
    have u3 := (c731 h · u2 u0)
    have u4 := yes (c325 h u1 ·)
    have u5 := (c663 h · a3)
    have u6 := (c623 h · u5)
    have u7 := (c718 h · a4 a2 a3)
    have u8 := (c622 h · u6 u7)
    have u9 := yes (c666 h a3 ·)
    have u10 := yes (c661 h u9 · a3)
    have u11 := yes (c655 h · u10)
    have u12 := yes (c644 h · u11)
    have u13 := (c630 h · u12)
    have u14 := (c649 h · a3 u11)
    have u15 := yes (c353 h u9 ·)
    have u16 := yes (c307 h u9 ·)
    have u17 := (c732 h · a0 a1 u3 u4 u9 a4)
    have u18 := yes (c351 h · u15 u17 u14)
    have u19 := yes (c305 h · u16 u17 u14)
    have u20 := yes (c345 h · u18 a0 a4)
    have u21 := yes (c297 h · u19 a0 a4)
    have u22 := yes (c340 h u20 · u0)
    have u23 := (c288 h · u21)
    have u24 := (c16 h u22 ·)
    have u25 := yes (c620 h · u23)
    have u26 := (c289 h · u24 u13 u23)
    have u27 := yes (c621 h u25 u8 ·)
    exact c295 h u27 u19 u26

theorem c734 : E m 1 2 6 → W m 487 2 2 → ¬ W m 487 1 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c48 h · a0)
    have u1 := (c49 h · a0)
    exact c426 h a2 a1 u0 u1

theorem c735 : ¬ E m 1 2 3 → W m 400 1 4 → ¬ W m 432 3 5 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c526 h · a1)
    have u1 := yes (c729 h · a3 u0 a2)
    have u2 := (c5 h u1 ·)
    have u3 := (c731 h · u2 u0)
    have u4 := yes (c666 h a2 ·)
    have u5 := yes (c661 h u4 · a2)
    have u6 := yes (c655 h · u5)
    have u7 := yes (c644 h · u6)
    have u8 := (c630 h · u7)
    have u9 := (c28 h u1 ·)
    have u10 := yes (c539 h · u0 u8 u9)
    have u11 := (c29 h u1 ·)
    have u12 := yes (c575 h · u0 u8 u9 u11)
    have u13 := (c723 h · u12 u10 a3 a1 a2)
    have u14 := (c2 h · u1)
    have u15 := yes (c508 h · u14)
    have u16 := (c202 h · u14)
    have u17 := (c421 h u1 ·)
    have u18 := yes (c361 h u1 ·)
    have u19 := yes (c198 h u1 ·)
    have u20 := (c25 h u1 ·)
    have u21 := (c718 h · a3 a1 a2)
    have u22 := (c656 h · a2 u21)
    have u23 := (c649 h · a2 u6)
    have u24 := (c117 h · u4)
    have u25 := (c119 h · u4)
    have u26 := (c227 h · u24 u25)
    have u27 := yes (c226 h u4 ·)
    have u28 := (c213 h u16 · a0)
    have u29 := yes (c509 h u15 · a0)
    have u30 := yes (c733 h · u28 a1 a2 a3)
    have u31 := (c74 h · u30)
    have u32 := (c76 h u30 ·)
    have u33 := (c209 h u30 · u16 u3)
    have u34 := yes (c211 h u19 · a0 u13 u31)
    have u35 := (c645 h · u22 u32)
    have u36 := (c219 h · u27 u28 u33)
    have u37 := (c217 h · u26 u34)
    have u38 := yes (c635 h u35 ·)
    have u39 := yes (c223 h u33 u27 · u36 u23)
    have u40 := yes (c510 h u29 · u37)
    have u41 := (c43 h · u38)
    have u42 := (c47 h · u38)
    have u43 := (c81 h · u39)
    have u44 := (c82 h · u39)
    have u45 := yes (c511 h u40 ·)
    have u46 := yes (c366 h · u20 u41 u42)
    have u47 := (c380 h u45 ·)
    have u48 := yes (c431 h u45 ·)
    have u49 := yes (c371 h u30 · u46)
    have u50 := yes (c429 h · u48 u43 u44)
    have u51 := (c734 h · u50 u17)
    have u52 := (c375 h u39 u47 · u49)
    exact c374 h u18 u52 a0 u13 u31 u51

theorem c736 : W m 400 1 4 → ¬ W m 432 3 5 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c666 h a1 ·)
    have u1 := (c117 h · u0)
    have u2 := (c119 h · u0)
    have u3 := (c227 h · u1 u2)
    have u4 := (c526 h · a0)
    have u5 := yes (c203 h · u4)
    have u6 := yes (c729 h · a2 u4 a1)
    have u7 := yes (c214 h u5 · a2)
    have u8 := yes (c198 h u6 ·)
    have u9 := yes (c735 h · a0 a1 a2)
    have u10 := yes (c205 h u9 · u8)
    have u11 := yes (c730 h u9 · u6 u0)
    exact c218 h u11 u3 u10 u7

theorem c737 : E m 2 3 4 → ¬ W m 432 3 5 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c666 h a1 ·)
    have u1 := yes (c661 h u0 · a1)
    have u2 := yes (c655 h · u1)
    have u3 := yes (c644 h · u2)
    have u4 := (c630 h · u3)
    have u5 := (c736 h · a1 a2)
    have u6 := yes (c528 h u5 · u4)
    have u7 := (c44 h u6 ·)
    have u8 := (c636 h · u4 u7)
    have u9 := (c640 h · u2 u8)
    have u10 := yes (c512 h u6 ·)
    have u11 := (c447 h u6 ·)
    have u12 := (c435 h u6 ·)
    have u13 := (c649 h · a1 u2)
    have u14 := (c524 h u0 ·)
    have u15 := (c100 h a0 ·)
    have u16 := (c101 h a0 ·)
    have u17 := (c523 h · u14 u13 u15 u16)
    have u18 := yes (c520 h u10 u17 a2 u9 ·)
    have u19 := (c56 h · u18)
    have u20 := (c60 h · u18)
    have u21 := (c65 h · u18)
    have u22 := (c69 h · u18)
    have u23 := (c440 h u12 · u19 u20 u21 u22)
    have u24 := (c450 h u11 · u21 u22)
    exact c676 h a0 u24 u23

theorem c738 : ¬ E m 2 4 6 → W m 304 2 4 → E m 1 3 4 → ¬ E m 2 3 4 → ¬ E m 0 3 4 → ¬ E m 0 2 4 → ¬ E m 2 4 5 → E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c62 h · a2)
    have u1 := yes (c352 h a7 ·)
    have u2 := yes (c350 h · u1 a3)
    have u3 := (c524 h a7 ·)
    have u4 := (c323 h a7 ·)
    have u5 := yes (c225 h a7 ·)
    have u6 := (c321 h · u4 a6 a0)
    have u7 := yes (c523 h a1 u3 a6 a0 ·)
    have u8 := (c313 h a2 u6 ·)
    have u9 := (c97 h · u7)
    have u10 := (c309 h · u8)
    have u11 := yes (c222 h · u5 u9 a3)
    exact c726 h u10 u9 u0 a4 a5 u2 u11 a7

theorem c739 : ¬ W m 432 3 5 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1
    have u0 := yes (c666 h a0 ·)
    have u1 := yes (c352 h u0 ·)
    have u2 := (c524 h u0 ·)
    have u3 := yes (c661 h u0 · a0)
    have u4 := yes (c655 h · u3)
    have u5 := yes (c644 h · u4)
    have u6 := (c649 h · a0 u4)
    have u7 := (c630 h · u5)
    have u8 := (c736 h · a0 a1)
    have u9 := yes (c528 h u8 · u7)
    have u10 := (c26 h · u9)
    have u11 := (c30 h · u9)
    have u12 := (c44 h u9 ·)
    have u13 := (c337 h u9 ·)
    have u14 := yes (c512 h u9 ·)
    have u15 := yes (c513 h u9 ·)
    have u16 := (c636 h · u7 u12)
    have u17 := (c640 h · u4 u16)
    have u18 := (c737 h · a0 a1)
    have u19 := yes (c350 h · u1 u18)
    have u20 := yes (c344 h u13 u19 ·)
    have u21 := (c69 h u20 ·)
    have u22 := yes (c520 h u14 · a1 u17 u21)
    have u23 := yes (c738 h · u22 u20 u18 u11 u10 u6 u0)
    have u24 := yes (c651 h u23 u3 ·)
    have u25 := (c522 h u23 u2 u22 ·)
    have u26 := yes (c648 h u16 u24 u17 ·)
    exact c519 h u26 u25 u15

theorem c740 : W m 432 3 5 → False :=
  by
    intro a0
    have u0 := (c717 h a0 ·)
    have u1 := (c658 h · u0)
    have u2 := (c664 h · u0)
    have u3 := (c647 h · u1)
    have u4 := (c653 h · a0 u1)
    have u5 := (c623 h · u2)
    have u6 := (c633 h · u3)
    have u7 := (c622 h · u5 u4)
    have u8 := yes (c620 h · u6)
    have u9 := yes (c635 h · u6)
    have u10 := yes (c621 h u8 u7 ·)
    exact c642 h u10 u1 u9

theorem c741 : ¬ E m 3 4 5 → False :=
  by
    intro a0
    have u0 := (c740 h ·)
    exact c666 h u0 a0

theorem c742 : ¬ E m 1 4 5 → False :=
  by
    intro a0
    have u0 := (c740 h ·)
    exact c739 h u0 a0

theorem c743 : ¬ W m 433 3 5 → False :=
  by
    intro a0
    have u0 := yes (c741 h ·)
    exact c161 h u0 a0

theorem c744 : ¬ W m 440 3 5 → False :=
  by
    intro a0
    have u0 := yes (c741 h ·)
    exact c307 h u0 a0

theorem c745 : W m 148 3 4 → False :=
  by
    intro a0
    have u0 := yes (c741 h ·)
    exact c334 h u0 a0

theorem c746 : ¬ W m 472 3 4 → False :=
  by
    intro a0
    have u0 := yes (c741 h ·)
    exact c352 h u0 a0

theorem c747 : ¬ W m 454 3 5 → False :=
  by
    intro a0
    have u0 := yes (c741 h ·)
    exact c360 h u0 a0

theorem c748 : ¬ W m 412 3 5 → False :=
  by
    intro a0
    have u0 := yes (c741 h ·)
    exact c382 h u0 a0

theorem c749 : W m 304 3 4 → False :=
  by
    intro a0
    have u0 := yes (c741 h ·)
    exact c524 h u0 a0

theorem c750 : ¬ W m 453 3 5 → False :=
  by
    intro a0
    have u0 := yes (c741 h ·)
    exact c608 h u0 a0

theorem c751 : ¬ W m 432 3 4 → False :=
  by
    intro a0
    have u0 := yes (c741 h ·)
    have u1 := (c740 h ·)
    exact c661 h u0 a0 u1

theorem c752 : E m 1 3 4 → False :=
  by
    intro a0
    have u0 := yes (c742 h ·)
    exact c67 h a0 u0

theorem c753 : E m 1 4 6 → False :=
  by
    intro a0
    have u0 := yes (c742 h ·)
    exact c71 h u0 a0

theorem c754 : E m 1 5 6 → False :=
  by
    intro a0
    have u0 := yes (c742 h ·)
    exact c77 h u0 a0

theorem c755 : ¬ W m 432 2 4 → False :=
  by
    intro a0
    have u0 := yes (c751 h ·)
    exact c655 h a0 u0

theorem c756 : ¬ W m 432 1 4 → False :=
  by
    intro a0
    have u0 := yes (c755 h ·)
    exact c644 h a0 u0

theorem c757 : E m 2 4 5 → False :=
  by
    intro a0
    have u0 := yes (c755 h ·)
    have u1 := (c740 h ·)
    exact c649 h a0 u1 u0

theorem c758 : ¬ W m 432 1 5 → False :=
  by
    intro a0
    have u0 := yes (c755 h ·)
    have u1 := yes (c742 h ·)
    exact c637 h u1 u0 a0

theorem c759 : E m 0 4 6 → False :=
  by
    intro a0
    have u0 := yes (c756 h ·)
    exact c630 h a0 u0

theorem c760 : ¬ W m 432 2 5 → False :=
  by
    intro a0
    have u0 := yes (c756 h ·)
    have u1 := yes (c742 h ·)
    exact c639 h u1 a0 u0

theorem c761 : E m 0 5 6 → False :=
  by
    intro a0
    have u0 := yes (c758 h ·)
    exact c632 h a0 u0

theorem c762 : ¬ E m 2 5 6 → False :=
  by
    intro a0
    have u0 := yes (c760 h ·)
    have u1 := (c740 h ·)
    exact c656 h u0 u1 a0

theorem c763 : E m 2 0 5 → False :=
  by
    intro a0
    have u0 := yes (c762 h ·)
    exact c104 h a0 u0

theorem c764 : E m 2 1 5 → False :=
  by
    intro a0
    have u0 := yes (c762 h ·)
    exact c105 h a0 u0

theorem c765 : E m 2 2 5 → False :=
  by
    intro a0
    have u0 := yes (c762 h ·)
    exact c106 h a0 u0

theorem c766 : E m 2 3 5 → False :=
  by
    intro a0
    have u0 := yes (c762 h ·)
    exact c108 h a0 u0

theorem c767 : E m 2 4 6 → False :=
  by
    intro a0
    have u0 := yes (c762 h ·)
    exact c110 h a0 u0

theorem c768 : ¬ W m 433 2 6 → False :=
  by
    intro a0
    have u0 := yes (c762 h ·)
    have u1 := yes (c743 h ·)
    exact c158 h u0 u1 a0

theorem c769 : ¬ W m 440 2 6 → False :=
  by
    intro a0
    have u0 := yes (c762 h ·)
    have u1 := yes (c744 h ·)
    exact c303 h u0 u1 a0

theorem c770 : ¬ W m 412 2 6 → False :=
  by
    intro a0
    have u0 := yes (c762 h ·)
    have u1 := yes (c748 h ·)
    exact c378 h u0 u1 a0

theorem c771 : ¬ W m 454 2 5 → False :=
  by
    intro a0
    have u0 := (c764 h ·)
    have u1 := yes (c747 h ·)
    have u2 := (c765 h ·)
    have u3 := (c766 h ·)
    have u4 := (c757 h ·)
    exact c359 h a0 u1 u0 u2 u3 u4

theorem c772 : ¬ W m 453 2 5 → False :=
  by
    intro a0
    have u0 := (c764 h ·)
    have u1 := yes (c750 h ·)
    have u2 := (c765 h ·)
    have u3 := (c763 h ·)
    have u4 := (c766 h ·)
    have u5 := (c757 h ·)
    exact c607 h a0 u1 u3 u0 u2 u4 u5

theorem c773 : E m 0 3 5 → False :=
  by
    intro a0
    have u0 := (c753 h ·)
    have u1 := yes (c769 h ·)
    have u2 := (c754 h ·)
    have u3 := yes (c768 h ·)
    have u4 := yes (c770 h ·)
    have u5 := (c759 h ·)
    have u6 := (c761 h ·)
    have u7 := (c16 h a0 ·)
    have u8 := (c146 h a0 ·)
    have u9 := (c362 h a0 ·)
    have u10 := (c289 h · u7 u5 u6)
    have u11 := yes (c298 h u10 u1 · u0 u2)
    have u12 := yes (c153 h u11 u3 u8 ·)
    have u13 := yes (c372 h u11 u4 u9 ·)
    have u14 := (c145 h · u12)
    exact c368 h u13 u14 u7 u5 u6

theorem c774 : W m 472 2 4 → False :=
  by
    intro a0
    have u0 := yes (c742 h ·)
    have u1 := (c752 h ·)
    have u2 := (c773 h ·)
    have u3 := yes (c341 h u0 a0 ·)
    have u4 := yes (c344 h · a0 u1)
    have u5 := yes (c340 h u3 u2 ·)
    exact c337 h u5 u4

theorem c775 : ¬ E m 2 3 4 → False :=
  by
    intro a0
    have u0 := (c774 h ·)
    have u1 := yes (c746 h ·)
    exact c350 h u0 u1 a0

theorem c776 : E m 2 4 7 → False :=
  by
    intro a0
    have u0 := yes (c775 h ·)
    exact c101 h u0 a0

theorem c777 : W m 148 2 4 → False :=
  by
    intro a0
    have u0 := yes (c775 h ·)
    have u1 := (c745 h ·)
    exact c331 h u0 u1 a0

theorem c778 : W m 304 2 4 → False :=
  by
    intro a0
    have u0 := (c776 h ·)
    have u1 := (c757 h ·)
    have u2 := (c749 h ·)
    have u3 := (c767 h ·)
    exact c523 h a0 u2 u1 u3 u0

theorem c779 : ¬ E m 0 0 5 → ¬ E m 0 4 5 → ¬ E m 0 2 5 → ¬ E m 0 1 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c775 h ·)
    have u1 := yes (c742 h ·)
    have u2 := (c773 h ·)
    have u3 := (c437 h · a0 a3 a2 u2 a1)
    have u4 := (c448 h · a2 u2 a1)
    have u5 := (c439 h u1 · u3)
    have u6 := (c449 h u1 · u4)
    exact c676 h u0 u6 u5

theorem c780 : ¬ W m 304 1 5 → False :=
  by
    intro a0
    have u0 := (c761 h ·)
    have u1 := (c513 h · a0)
    have u2 := yes (c516 h a0 u0 ·)
    have u3 := (c36 h · u2)
    have u4 := (c38 h · u2)
    have u5 := (c42 h · u2)
    exact c779 h u3 u1 u5 u4

theorem c781 : W m 304 1 4 → False :=
  by
    intro a0
    have u0 := yes (c780 h ·)
    have u1 := (c778 h ·)
    have u2 := yes (c742 h ·)
    exact c517 h u2 u1 a0 u0

theorem c782 : E m 0 4 5 → False :=
  by
    intro a0
    have u0 := (c781 h ·)
    exact c512 h a0 u0

theorem c783 : ¬ E m 0 4 7 → False :=
  by
    intro a0
    have u0 := (c781 h ·)
    have u1 := (c782 h ·)
    have u2 := (c759 h ·)
    exact c515 h u0 u1 u2 a0

theorem c784 : E m 0 0 4 → False :=
  by
    intro a0
    have u0 := yes (c783 h ·)
    exact c19 h a0 u0

theorem c785 : E m 0 1 4 → False :=
  by
    intro a0
    have u0 := yes (c783 h ·)
    exact c23 h a0 u0

theorem c786 : E m 0 2 4 → False :=
  by
    intro a0
    have u0 := yes (c783 h ·)
    exact c28 h a0 u0

theorem c787 : E m 0 3 4 → False :=
  by
    intro a0
    have u0 := yes (c783 h ·)
    exact c32 h a0 u0

theorem c788 : ¬ W m 148 1 4 → False :=
  by
    intro a0
    have u0 := yes (c783 h ·)
    exact c327 h u0 a0

theorem c789 : W m 454 1 4 → False :=
  by
    intro a0
    have u0 := (c786 h ·)
    have u1 := (c787 h ·)
    have u2 := (c785 h ·)
    exact c356 h a0 u2 u0 u1

theorem c790 : W m 453 1 4 → False :=
  by
    intro a0
    have u0 := (c786 h ·)
    have u1 := (c787 h ·)
    have u2 := (c785 h ·)
    have u3 := (c784 h ·)
    exact c605 h a0 u3 u2 u0 u1

theorem c791 : W m 148 1 5 → False :=
  by
    intro a0
    have u0 := yes (c788 h ·)
    have u1 := yes (c742 h ·)
    have u2 := (c777 h ·)
    exact c330 h u1 u2 u0 a0

theorem c792 : ¬ W m 454 1 5 → False :=
  by
    intro a0
    have u0 := (c789 h ·)
    have u1 := yes (c771 h ·)
    have u2 := yes (c742 h ·)
    exact c358 h u2 u1 u0 a0

theorem c793 : ¬ W m 453 1 5 → False :=
  by
    intro a0
    have u0 := (c790 h ·)
    have u1 := yes (c772 h ·)
    have u2 := yes (c742 h ·)
    exact c606 h u2 u1 u0 a0

theorem c794 : E m 0 2 5 → False :=
  by
    intro a0
    have u0 := (c791 h ·)
    exact c326 h a0 u0

theorem c795 : ¬ E m 0 1 5 → False :=
  by
    intro a0
    have u0 := yes (c792 h ·)
    have u1 := (c794 h ·)
    have u2 := (c773 h ·)
    have u3 := (c782 h ·)
    exact c357 h u0 a0 u1 u2 u3

theorem c796 : False :=
  by
    have u0 := yes (c795 h ·)
    have u1 := yes (c793 h ·)
    exact c604 h u0 u1

end DepthNineCase02

theorem Bounds.d9_prefix_02 : Bounds.d9_prefix_02.Statement := fun _ => DepthNineCase02.c796
