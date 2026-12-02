import Bounds.DepthNineStatements
open NinePrefix
namespace DepthNineCase04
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

private theorem finalYes {m : Layers} (h : (CompletesAt 4) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 4 x = r) (hi : i < 9) (one : outputOne x i) : W m r 4 i := by
  subst r
  exact (h x hx i hi).mpr one

private theorem finalNo {m : Layers} (h : (CompletesAt 4) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 4 x = r) (hi : i < 9) (zero : ¬ outputOne x i) : ¬ W m r 4 i := by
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
private theorem f0 (h : (CompletesAt 4) m) : W m 502 4 2 :=
  finalYes h (x := 223) (by decide) (by decide) (by decide) (by decide)

private theorem f1 (h : (CompletesAt 4) m) : ¬ W m 460 4 3 :=
  finalNo h (x := 110) (by decide) (by decide) (by decide) (by decide)

private theorem f2 (h : (CompletesAt 4) m) : W m 460 4 4 :=
  finalYes h (x := 110) (by decide) (by decide) (by decide) (by decide)

private theorem f3 (h : (CompletesAt 4) m) : W m 476 4 3 :=
  finalYes h (x := 126) (by decide) (by decide) (by decide) (by decide)

private theorem f4 (h : (CompletesAt 4) m) : W m 492 4 3 :=
  finalYes h (x := 111) (by decide) (by decide) (by decide) (by decide)

private theorem f5 (h : (CompletesAt 4) m) : ¬ W m 492 4 2 :=
  finalNo h (x := 111) (by decide) (by decide) (by decide) (by decide)

private theorem f6 (h : (CompletesAt 4) m) : ¬ W m 468 4 3 :=
  finalNo h (x := 87) (by decide) (by decide) (by decide) (by decide)

private theorem f7 (h : (CompletesAt 4) m) : W m 468 4 4 :=
  finalYes h (x := 87) (by decide) (by decide) (by decide) (by decide)

private theorem f8 (h : (CompletesAt 4) m) : W m 501 4 2 :=
  finalYes h (x := 351) (by decide) (by decide) (by decide) (by decide)

private theorem f9 (h : (CompletesAt 4) m) : ¬ W m 404 4 4 :=
  finalNo h (x := 147) (by decide) (by decide) (by decide) (by decide)

private theorem f10 (h : (CompletesAt 4) m) : W m 404 4 5 :=
  finalYes h (x := 147) (by decide) (by decide) (by decide) (by decide)

private theorem f11 (h : (CompletesAt 4) m) : W m 486 4 3 :=
  finalYes h (x := 207) (by decide) (by decide) (by decide) (by decide)

private theorem f12 (h : (CompletesAt 4) m) : ¬ W m 449 4 4 :=
  finalNo h (x := 263) (by decide) (by decide) (by decide) (by decide)

private theorem f13 (h : (CompletesAt 4) m) : W m 494 4 2 :=
  finalYes h (x := 239) (by decide) (by decide) (by decide) (by decide)

private theorem f14 (h : (CompletesAt 4) m) : W m 472 4 4 :=
  finalYes h (x := 62) (by decide) (by decide) (by decide) (by decide)

private theorem f15 (h : (CompletesAt 4) m) : ¬ W m 472 4 3 :=
  finalNo h (x := 62) (by decide) (by decide) (by decide) (by decide)

private theorem f16 (h : (CompletesAt 4) m) : W m 495 4 1 :=
  finalYes h (x := 495) (by decide) (by decide) (by decide) (by decide)

private theorem f17 (h : (CompletesAt 4) m) : ¬ W m 214 4 3 :=
  finalNo h (x := 214) (by decide) (by decide) (by decide) (by decide)

private theorem f18 (h : (CompletesAt 4) m) : W m 389 4 5 :=
  finalYes h (x := 387) (by decide) (by decide) (by decide) (by decide)

private theorem f19 (h : (CompletesAt 4) m) : ¬ W m 389 4 3 :=
  finalNo h (x := 387) (by decide) (by decide) (by decide) (by decide)

private theorem f20 (h : (CompletesAt 4) m) : ¬ W m 324 4 5 :=
  finalNo h (x := 69) (by decide) (by decide) (by decide) (by decide)

private theorem f21 (h : (CompletesAt 4) m) : W m 361 4 4 :=
  finalYes h (x := 301) (by decide) (by decide) (by decide) (by decide)

private theorem f22 (h : (CompletesAt 4) m) : W m 489 4 3 :=
  finalYes h (x := 303) (by decide) (by decide) (by decide) (by decide)

private theorem f23 (h : (CompletesAt 4) m) : ¬ W m 385 4 5 :=
  finalNo h (x := 259) (by decide) (by decide) (by decide) (by decide)

private theorem f24 (h : (CompletesAt 4) m) : ¬ W m 356 4 4 :=
  finalNo h (x := 77) (by decide) (by decide) (by decide) (by decide)

private theorem f25 (h : (CompletesAt 4) m) : ¬ W m 198 4 4 :=
  finalNo h (x := 198) (by decide) (by decide) (by decide) (by decide)

private theorem f26 (h : (CompletesAt 4) m) : W m 433 4 4 :=
  finalYes h (x := 283) (by decide) (by decide) (by decide) (by decide)

private theorem f27 (h : (CompletesAt 4) m) : W m 493 4 2 :=
  finalYes h (x := 367) (by decide) (by decide) (by decide) (by decide)

private theorem f28 (h : (CompletesAt 4) m) : ¬ W m 417 4 4 :=
  finalNo h (x := 267) (by decide) (by decide) (by decide) (by decide)

private theorem f29 (h : (CompletesAt 4) m) : ¬ W m 420 4 4 :=
  finalNo h (x := 139) (by decide) (by decide) (by decide) (by decide)

private theorem f30 (h : (CompletesAt 4) m) : W m 420 4 5 :=
  finalYes h (x := 139) (by decide) (by decide) (by decide) (by decide)

private theorem f31 (h : (CompletesAt 4) m) : ¬ W m 289 4 5 :=
  finalNo h (x := 265) (by decide) (by decide) (by decide) (by decide)

private theorem f32 (h : (CompletesAt 4) m) : ¬ W m 332 4 4 :=
  finalNo h (x := 108) (by decide) (by decide) (by decide) (by decide)

private theorem f33 (h : (CompletesAt 4) m) : ¬ W m 68 4 6 :=
  finalNo h (x := 68) (by decide) (by decide) (by decide) (by decide)

private theorem f34 (h : (CompletesAt 4) m) : ¬ W m 452 4 4 :=
  finalNo h (x := 71) (by decide) (by decide) (by decide) (by decide)

private theorem f35 (h : (CompletesAt 4) m) : W m 481 4 4 :=
  finalYes h (x := 271) (by decide) (by decide) (by decide) (by decide)

private theorem f36 (h : (CompletesAt 4) m) : W m 465 4 4 :=
  finalYes h (x := 279) (by decide) (by decide) (by decide) (by decide)

private theorem f37 (h : (CompletesAt 4) m) : ¬ W m 212 4 4 :=
  finalNo h (x := 86) (by decide) (by decide) (by decide) (by decide)

private theorem f38 (h : (CompletesAt 4) m) : ¬ W m 400 4 5 :=
  finalNo h (x := 19) (by decide) (by decide) (by decide) (by decide)

private theorem f39 (h : (CompletesAt 4) m) : W m 400 4 6 :=
  finalYes h (x := 19) (by decide) (by decide) (by decide) (by decide)

private theorem f40 (h : (CompletesAt 4) m) : W m 478 4 2 :=
  finalYes h (x := 254) (by decide) (by decide) (by decide) (by decide)

private theorem f41 (h : (CompletesAt 4) m) : ¬ W m 464 4 4 :=
  finalNo h (x := 23) (by decide) (by decide) (by decide) (by decide)

private theorem f42 (h : (CompletesAt 4) m) : W m 453 4 4 :=
  finalYes h (x := 327) (by decide) (by decide) (by decide) (by decide)

private theorem f43 (h : (CompletesAt 4) m) : ¬ W m 257 4 6 :=
  finalNo h (x := 257) (by decide) (by decide) (by decide) (by decide)

private theorem f44 (h : (CompletesAt 4) m) : ¬ W m 488 4 3 :=
  finalNo h (x := 47) (by decide) (by decide) (by decide) (by decide)

private theorem f45 (h : (CompletesAt 4) m) : ¬ W m 500 4 2 :=
  finalNo h (x := 95) (by decide) (by decide) (by decide) (by decide)

private theorem f46 (h : (CompletesAt 4) m) : ¬ W m 484 4 3 :=
  finalNo h (x := 79) (by decide) (by decide) (by decide) (by decide)

private theorem f47 (h : (CompletesAt 4) m) : W m 484 4 4 :=
  finalYes h (x := 79) (by decide) (by decide) (by decide) (by decide)

private theorem f48 (h : (CompletesAt 4) m) : W m 487 4 2 :=
  finalYes h (x := 463) (by decide) (by decide) (by decide) (by decide)

private theorem f49 (h : (CompletesAt 4) m) : ¬ W m 416 4 5 :=
  finalNo h (x := 11) (by decide) (by decide) (by decide) (by decide)

private theorem f50 (h : (CompletesAt 4) m) : W m 454 4 4 :=
  finalYes h (x := 199) (by decide) (by decide) (by decide) (by decide)

private theorem f51 (h : (CompletesAt 4) m) : ¬ W m 148 4 5 :=
  finalNo h (x := 146) (by decide) (by decide) (by decide) (by decide)

private theorem f52 (h : (CompletesAt 4) m) : ¬ W m 353 4 4 :=
  finalNo h (x := 269) (by decide) (by decide) (by decide) (by decide)

private theorem f53 (h : (CompletesAt 4) m) : W m 455 4 3 :=
  finalYes h (x := 455) (by decide) (by decide) (by decide) (by decide)

private theorem f54 (h : (CompletesAt 4) m) : ¬ W m 432 4 4 :=
  finalNo h (x := 27) (by decide) (by decide) (by decide) (by decide)

private theorem f55 (h : (CompletesAt 4) m) : W m 437 4 3 :=
  finalYes h (x := 411) (by decide) (by decide) (by decide) (by decide)

private theorem f56 (h : (CompletesAt 4) m) : ¬ W m 456 4 4 :=
  finalNo h (x := 46) (by decide) (by decide) (by decide) (by decide)

private theorem f57 (h : (CompletesAt 4) m) : W m 456 4 5 :=
  finalYes h (x := 46) (by decide) (by decide) (by decide) (by decide)

private theorem f58 (h : (CompletesAt 4) m) : ¬ W m 388 4 5 :=
  finalNo h (x := 131) (by decide) (by decide) (by decide) (by decide)

private theorem b0 {t : Nat} (lim : 1 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b1 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 5) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b2 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 5) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b3 {t : Nat} (lim : 2 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b4 {t : Nat} (lim : 2 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b5 {t : Nat} (lim : 2 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a2 : ¬ E m t 2 3) : False := by
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b6 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 4) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b7 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 4) (a4 : ¬ E m t 3 4) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b8 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 4) : False := by
  omega

private theorem b9 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 5) (a5 : ¬ E m t 4 5) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b10 {t : Nat} (lim : 0 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a0 : ¬ E m t 0 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h0 : m.partner t 3 ≠ 0 := fun v => a0 ((show E m t 3 0 from (edge m (by decide : 3 < 9)).mpr v))
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b11 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 6) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) (a6 : ¬ E m t 2 6) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  have h6 : m.partner t 2 ≠ 6 := fun v => a6 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b12 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 6) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b13 {t : Nat} (lim : 2 ≤ m.partner t 2 ∧ m.partner t 2 < 2) : False := by
  omega

private theorem b14 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 6) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b15 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 6) (a6 : ¬ E m t 5 6) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b16 {t : Nat} (lim : 2 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a2 : ¬ E m t 2 6) (a3 : ¬ E m t 3 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h2 : m.partner t 6 ≠ 2 := fun v => a2 ((show E m t 6 2 from (edge m (by decide : 6 < 9)).mpr v))
  have h3 : m.partner t 6 ≠ 3 := fun v => a3 ((show E m t 6 3 from (edge m (by decide : 6 < 9)).mpr v))
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b17 {t : Nat} (lim : 1 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b18 {t : Nat} (lim : 1 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a1 : ¬ E m t 1 2) : False := by
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b19 {t : Nat} (lim : 3 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b20 {t : Nat} (lim : 3 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a3 : ¬ E m t 3 4) : False := by
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b21 {t : Nat} (lim : 0 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a0 : ¬ E m t 0 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h0 : m.partner t 4 ≠ 0 := fun v => a0 ((show E m t 4 0 from (edge m (by decide : 4 < 9)).mpr v))
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b22 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 7) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) (a6 : ¬ E m t 2 6) (a7 : ¬ E m t 2 7) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  have h6 : m.partner t 2 ≠ 6 := fun v => a6 ((edge m (by decide : 2 < 9)).mpr v)
  have h7 : m.partner t 2 ≠ 7 := fun v => a7 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b23 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 7) (a7 : ¬ E m t 6 7) : False := by
  have h7 : m.partner t 6 ≠ 7 := fun v => a7 ((edge m (by decide : 6 < 9)).mpr v)
  omega

private theorem b24 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 7) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b25 {t : Nat} (lim : 0 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a0 : ¬ E m t 0 2) (a1 : ¬ E m t 1 2) : False := by
  have h0 : m.partner t 2 ≠ 0 := fun v => a0 ((show E m t 2 0 from (edge m (by decide : 2 < 9)).mpr v))
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b26 {t : Nat} (lim : 0 ≤ m.partner t 1 ∧ m.partner t 1 < 1) (a0 : ¬ E m t 0 1) : False := by
  have h0 : m.partner t 1 ≠ 0 := fun v => a0 ((show E m t 1 0 from (edge m (by decide : 1 < 9)).mpr v))
  omega

private theorem b27 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 8) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) (a8 : ¬ E m t 4 8) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  have h8 : m.partner t 4 ≠ 8 := fun v => a8 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b28 {t : Nat} (lim : 0 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a0 : ¬ E m t 0 5) (a1 : ¬ E m t 1 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h0 : m.partner t 5 ≠ 0 := fun v => a0 ((show E m t 5 0 from (edge m (by decide : 5 < 9)).mpr v))
  have h1 : m.partner t 5 ≠ 1 := fun v => a1 ((show E m t 5 1 from (edge m (by decide : 5 < 9)).mpr v))
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b29 {t : Nat} (lim : 4 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b30 {t : Nat} (lim : 3 ≤ m.partner t 3 ∧ m.partner t 3 < 3) : False := by
  omega

private theorem b31 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 3) (a3 : ¬ E m t 2 3) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b32 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 8) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) (a6 : ¬ E m t 2 6) (a7 : ¬ E m t 2 7) (a8 : ¬ E m t 2 8) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  have h6 : m.partner t 2 ≠ 6 := fun v => a6 ((edge m (by decide : 2 < 9)).mpr v)
  have h7 : m.partner t 2 ≠ 7 := fun v => a7 ((edge m (by decide : 2 < 9)).mpr v)
  have h8 : m.partner t 2 ≠ 8 := fun v => a8 ((edge m (by decide : 2 < 9)).mpr v)
  omega

variable (h : (CompletesAt 4) m)
include h

theorem c0 : E m 0 0 2 → E m 0 2 5 → False :=
  fun a0 a1 => X 2 0 5 0 lt29 (by decide) a0 a1

theorem c1 : E m 0 0 2 → E m 0 2 6 → False :=
  fun a0 a1 => X 2 0 6 0 lt29 (by decide) a0 a1

theorem c2 : E m 0 0 2 → E m 0 2 7 → False :=
  fun a0 a1 => X 2 0 7 0 lt29 (by decide) a0 a1

theorem c3 : E m 0 0 2 → E m 0 2 8 → False :=
  fun a0 a1 => X 2 0 8 0 lt29 (by decide) a0 a1

theorem c4 : E m 0 1 2 → E m 0 2 5 → False :=
  fun a0 a1 => X 2 1 5 0 lt29 (by decide) a0 a1

theorem c5 : E m 0 2 3 → E m 0 2 4 → False :=
  fun a0 a1 => X 2 3 4 0 lt29 (by decide) a0 a1

theorem c6 : E m 0 2 3 → E m 0 2 5 → False :=
  fun a0 a1 => X 2 3 5 0 lt29 (by decide) a0 a1

theorem c7 : E m 0 2 4 → E m 0 2 5 → False :=
  fun a0 a1 => X 2 4 5 0 lt29 (by decide) a0 a1

theorem c8 : E m 0 2 4 → E m 0 2 6 → False :=
  fun a0 a1 => X 2 4 6 0 lt29 (by decide) a0 a1

theorem c9 : E m 0 2 3 → E m 0 3 4 → False :=
  fun a0 a1 => X 3 2 4 0 lt39 (by decide) a0 a1

theorem c10 : E m 0 2 3 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 2 5 0 lt39 (by decide) a0 a1

theorem c11 : E m 0 3 4 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 4 5 0 lt39 (by decide) a0 a1

theorem c12 : E m 0 0 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 0 5 0 lt49 (by decide) a0 a1

theorem c13 : E m 0 1 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 1 5 0 lt49 (by decide) a0 a1

theorem c14 : E m 0 1 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 1 6 0 lt49 (by decide) a0 a1

theorem c15 : E m 0 2 4 → E m 0 3 4 → False :=
  fun a0 a1 => X 4 2 3 0 lt49 (by decide) a0 a1

theorem c16 : E m 0 2 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 2 5 0 lt49 (by decide) a0 a1

theorem c17 : E m 0 2 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 2 6 0 lt49 (by decide) a0 a1

theorem c18 : E m 0 3 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 3 5 0 lt49 (by decide) a0 a1

theorem c19 : E m 0 3 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 3 6 0 lt49 (by decide) a0 a1

theorem c20 : E m 0 2 5 → E m 0 3 5 → False :=
  fun a0 a1 => X 5 2 3 0 lt59 (by decide) a0 a1

theorem c21 : E m 0 2 5 → E m 0 4 5 → False :=
  fun a0 a1 => X 5 2 4 0 lt59 (by decide) a0 a1

theorem c22 : E m 0 3 5 → E m 0 4 5 → False :=
  fun a0 a1 => X 5 3 4 0 lt59 (by decide) a0 a1

theorem c23 : E m 0 3 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 3 6 0 lt59 (by decide) a0 a1

theorem c24 : E m 0 2 6 → E m 0 4 6 → False :=
  fun a0 a1 => X 6 2 4 0 lt69 (by decide) a0 a1

theorem c25 : E m 0 2 6 → E m 0 5 6 → False :=
  fun a0 a1 => X 6 2 5 0 lt69 (by decide) a0 a1

theorem c26 : E m 0 4 6 → E m 0 5 6 → False :=
  fun a0 a1 => X 6 4 5 0 lt69 (by decide) a0 a1

theorem c27 : E m 1 2 3 → E m 1 2 4 → False :=
  fun a0 a1 => X 2 3 4 1 lt29 (by decide) a0 a1

theorem c28 : E m 1 0 3 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 0 5 1 lt39 (by decide) a0 a1

theorem c29 : E m 1 1 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 1 4 1 lt39 (by decide) a0 a1

theorem c30 : E m 1 1 3 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 1 5 1 lt39 (by decide) a0 a1

theorem c31 : E m 1 2 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 2 4 1 lt39 (by decide) a0 a1

theorem c32 : E m 1 2 3 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 2 5 1 lt39 (by decide) a0 a1

theorem c33 : E m 1 3 4 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 4 5 1 lt39 (by decide) a0 a1

theorem c34 : E m 1 0 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 0 5 1 lt49 (by decide) a0 a1

theorem c35 : E m 1 0 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 0 6 1 lt49 (by decide) a0 a1

theorem c36 : E m 1 1 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 1 5 1 lt49 (by decide) a0 a1

theorem c37 : E m 1 1 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 1 6 1 lt49 (by decide) a0 a1

theorem c38 : E m 1 2 4 → E m 1 3 4 → False :=
  fun a0 a1 => X 4 2 3 1 lt49 (by decide) a0 a1

theorem c39 : E m 1 2 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 2 5 1 lt49 (by decide) a0 a1

theorem c40 : E m 1 2 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 2 6 1 lt49 (by decide) a0 a1

theorem c41 : E m 1 2 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 2 7 1 lt49 (by decide) a0 a1

theorem c42 : E m 1 2 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 2 8 1 lt49 (by decide) a0 a1

theorem c43 : E m 1 3 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 3 5 1 lt49 (by decide) a0 a1

theorem c44 : E m 1 3 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 3 6 1 lt49 (by decide) a0 a1

theorem c45 : E m 1 3 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 3 7 1 lt49 (by decide) a0 a1

theorem c46 : E m 1 3 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 3 8 1 lt49 (by decide) a0 a1

theorem c47 : E m 1 4 5 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 5 6 1 lt49 (by decide) a0 a1

theorem c48 : E m 1 2 5 → E m 1 3 5 → False :=
  fun a0 a1 => X 5 2 3 1 lt59 (by decide) a0 a1

theorem c49 : E m 1 2 5 → E m 1 4 5 → False :=
  fun a0 a1 => X 5 2 4 1 lt59 (by decide) a0 a1

theorem c50 : E m 1 2 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 2 6 1 lt59 (by decide) a0 a1

theorem c51 : E m 1 3 5 → E m 1 4 5 → False :=
  fun a0 a1 => X 5 3 4 1 lt59 (by decide) a0 a1

theorem c52 : E m 1 3 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 3 6 1 lt59 (by decide) a0 a1

theorem c53 : E m 1 4 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 4 6 1 lt59 (by decide) a0 a1

theorem c54 : E m 1 2 6 → E m 1 4 6 → False :=
  fun a0 a1 => X 6 2 4 1 lt69 (by decide) a0 a1

theorem c55 : E m 1 2 6 → E m 1 5 6 → False :=
  fun a0 a1 => X 6 2 5 1 lt69 (by decide) a0 a1

theorem c56 : E m 1 4 6 → E m 1 5 6 → False :=
  fun a0 a1 => X 6 4 5 1 lt69 (by decide) a0 a1

theorem c57 : E m 2 2 3 → E m 2 2 4 → False :=
  fun a0 a1 => X 2 3 4 2 lt29 (by decide) a0 a1

theorem c58 : E m 2 2 3 → E m 2 2 6 → False :=
  fun a0 a1 => X 2 3 6 2 lt29 (by decide) a0 a1

theorem c59 : E m 2 2 4 → E m 2 2 6 → False :=
  fun a0 a1 => X 2 4 6 2 lt29 (by decide) a0 a1

theorem c60 : E m 2 0 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 0 4 2 lt39 (by decide) a0 a1

theorem c61 : E m 2 0 3 → E m 2 3 6 → False :=
  fun a0 a1 => X 3 0 6 2 lt39 (by decide) a0 a1

theorem c62 : E m 2 1 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 1 4 2 lt39 (by decide) a0 a1

theorem c63 : E m 2 1 3 → E m 2 3 6 → False :=
  fun a0 a1 => X 3 1 6 2 lt39 (by decide) a0 a1

theorem c64 : E m 2 2 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 2 4 2 lt39 (by decide) a0 a1

theorem c65 : E m 2 2 3 → E m 2 3 6 → False :=
  fun a0 a1 => X 3 2 6 2 lt39 (by decide) a0 a1

theorem c66 : E m 2 3 4 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 4 5 2 lt39 (by decide) a0 a1

theorem c67 : E m 2 3 5 → E m 2 3 6 → False :=
  fun a0 a1 => X 3 5 6 2 lt39 (by decide) a0 a1

theorem c68 : E m 2 0 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 0 5 2 lt49 (by decide) a0 a1

theorem c69 : E m 2 0 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 0 6 2 lt49 (by decide) a0 a1

theorem c70 : E m 2 1 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 1 5 2 lt49 (by decide) a0 a1

theorem c71 : E m 2 1 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 1 6 2 lt49 (by decide) a0 a1

theorem c72 : E m 2 2 4 → E m 2 3 4 → False :=
  fun a0 a1 => X 4 2 3 2 lt49 (by decide) a0 a1

theorem c73 : E m 2 2 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 2 5 2 lt49 (by decide) a0 a1

theorem c74 : E m 2 2 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 2 6 2 lt49 (by decide) a0 a1

theorem c75 : E m 2 3 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 3 5 2 lt49 (by decide) a0 a1

theorem c76 : E m 2 3 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 3 6 2 lt49 (by decide) a0 a1

theorem c77 : E m 2 4 5 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 5 6 2 lt49 (by decide) a0 a1

theorem c78 : E m 2 2 5 → E m 2 4 5 → False :=
  fun a0 a1 => X 5 2 4 2 lt59 (by decide) a0 a1

theorem c79 : E m 2 3 5 → E m 2 4 5 → False :=
  fun a0 a1 => X 5 3 4 2 lt59 (by decide) a0 a1

theorem c80 : E m 2 3 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 3 6 2 lt59 (by decide) a0 a1

theorem c81 : E m 2 4 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 4 6 2 lt59 (by decide) a0 a1

theorem c82 : E m 3 1 2 → E m 3 1 3 → False :=
  fun a0 a1 => X 1 2 3 3 lt19 (by decide) a0 a1

theorem c83 : E m 3 2 3 → E m 3 2 4 → False :=
  fun a0 a1 => X 2 3 4 3 lt29 (by decide) a0 a1

theorem c84 : E m 3 2 3 → E m 3 3 4 → False :=
  fun a0 a1 => X 3 2 4 3 lt39 (by decide) a0 a1

theorem c85 : E m 3 3 4 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 4 5 3 lt39 (by decide) a0 a1

theorem c86 : E m 3 0 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 0 5 3 lt49 (by decide) a0 a1

theorem c87 : E m 3 1 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 1 5 3 lt49 (by decide) a0 a1

theorem c88 : E m 3 1 4 → E m 3 4 6 → False :=
  fun a0 a1 => X 4 1 6 3 lt49 (by decide) a0 a1

theorem c89 : E m 3 2 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 2 5 3 lt49 (by decide) a0 a1

theorem c90 : E m 3 3 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 3 5 3 lt49 (by decide) a0 a1

theorem c91 : E m 3 3 4 → E m 3 4 6 → False :=
  fun a0 a1 => X 4 3 6 3 lt49 (by decide) a0 a1

theorem c92 : E m 3 3 5 → E m 3 4 5 → False :=
  fun a0 a1 => X 5 3 4 3 lt59 (by decide) a0 a1

theorem c93 : E m 3 4 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 4 6 3 lt59 (by decide) a0 a1

theorem c94 : E m 3 4 6 → E m 3 5 6 → False :=
  fun a0 a1 => X 6 4 5 3 lt69 (by decide) a0 a1

theorem c95 : W m 502 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b0 (t := 0) (rises (r := 502) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c96 : ¬ W m 502 1 3 → W m 502 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b0 (t := 1) (rises (r := 502) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c97 : ¬ W m 502 2 3 → W m 502 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b0 (t := 2) (rises (r := 502) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c98 : E m 3 2 3 → ¬ W m 502 3 3 → False :=
  fun a0 a1 => G1 502 3 2 3 lt23 lt39 a0 (f0 h) a1

theorem c99 : E m 0 2 3 → ¬ W m 460 1 2 → False :=
  fun a0 a1 => G2 460 0 2 3 lt23 lt39 a0 a1 rfl rfl

theorem c100 : E m 0 2 3 → ¬ W m 460 1 3 → False :=
  fun a0 a1 => G3 460 0 2 3 lt23 lt39 a0 a1 rfl

theorem c101 : E m 0 3 4 → ¬ W m 460 1 4 → False :=
  fun a0 a1 => G3 460 0 3 4 lt34 lt49 a0 a1 rfl

theorem c102 : E m 0 4 5 → W m 460 1 4 → False :=
  fun a0 a1 => G0 460 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c103 : E m 0 4 5 → W m 460 1 5 → False :=
  fun a0 a1 => G5 460 0 4 5 lt45 lt59 a0 a1 bitZero bitZero

theorem c104 : ¬ W m 460 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → False :=
  fun a0 a1 a2 a3 => b1 (t := 0) (drops (r := 460) (i := 2) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c105 : ¬ W m 460 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → False :=
  fun a0 a1 a2 => b2 (t := 0) (drops (r := 460) (i := 3) (b := 5) (by decide) (by decide) rfl a0) a1 a2

theorem c106 : W m 460 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b3 (t := 0) (rises (r := 460) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c107 : W m 460 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 => b4 (t := 0) (rises (r := 460) (i := 5) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c108 : E m 1 2 4 → ¬ W m 460 2 2 → W m 460 1 2 → W m 460 1 4 → False :=
  fun a0 a1 a2 a3 => G2 460 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c109 : E m 1 2 4 → ¬ W m 460 2 4 → W m 460 1 2 → False :=
  fun a0 a1 a2 => G3 460 1 2 4 lt24 lt49 a0 a1 a2

theorem c110 : E m 1 3 4 → W m 460 2 3 → ¬ W m 460 1 4 → False :=
  fun a0 a1 a2 => G1 460 1 3 4 lt34 lt49 a0 a1 a2

theorem c111 : E m 1 3 4 → ¬ W m 460 2 4 → W m 460 1 3 → False :=
  fun a0 a1 a2 => G3 460 1 3 4 lt34 lt49 a0 a1 a2

theorem c112 : E m 1 3 5 → W m 460 2 3 → ¬ W m 460 1 5 → False :=
  fun a0 a1 a2 => G1 460 1 3 5 lt35 lt59 a0 a1 a2

theorem c113 : W m 460 1 2 → ¬ W m 460 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b1 (t := 1) (drops (r := 460) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c114 : W m 460 1 3 → ¬ W m 460 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b2 (t := 1) (drops (r := 460) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c115 : ¬ W m 460 1 4 → W m 460 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b3 (t := 1) (rises (r := 460) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c116 : ¬ W m 460 1 5 → W m 460 2 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 1) (rises (r := 460) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c117 : E m 2 2 3 → ¬ W m 460 3 3 → W m 460 2 2 → False :=
  fun a0 a1 a2 => G3 460 2 2 3 lt23 lt39 a0 a1 a2

theorem c118 : E m 2 2 4 → ¬ W m 460 3 2 → W m 460 2 2 → W m 460 2 4 → False :=
  fun a0 a1 a2 a3 => G2 460 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c119 : E m 2 3 4 → ¬ W m 460 3 3 → W m 460 2 3 → W m 460 2 4 → False :=
  fun a0 a1 a2 a3 => G2 460 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c120 : E m 2 3 4 → W m 460 3 4 → ¬ W m 460 2 3 → ¬ W m 460 2 4 → False :=
  fun a0 a1 a2 a3 => G5 460 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c121 : E m 2 3 5 → W m 460 3 5 → ¬ W m 460 2 3 → ¬ W m 460 2 5 → False :=
  fun a0 a1 a2 a3 => G5 460 2 3 5 lt35 lt59 a0 a1 a2 a3

theorem c122 : W m 460 2 2 → ¬ W m 460 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b1 (t := 2) (drops (r := 460) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c123 : E m 3 2 3 → W m 460 3 2 → False :=
  fun a0 a1 => G3 460 3 2 3 lt23 lt39 a0 (f1 h) a1

theorem c124 : E m 3 4 5 → ¬ W m 460 3 4 → False :=
  fun a0 a1 => G0 460 3 4 5 lt45 lt59 a0 (f2 h) a1

theorem c125 : E m 3 4 5 → ¬ W m 460 3 5 → False :=
  fun a0 a1 => G1 460 3 4 5 lt45 lt59 a0 (f2 h) a1

theorem c126 : W m 460 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b2 (t := 3) (drops (r := 460) (i := 3) (b := 5) (by decide) (by decide) a0 (f1 h)) a1 a2

theorem c127 : ¬ W m 460 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b3 (t := 3) (rises (r := 460) (i := 4) (b := 2) (by decide) (by decide) a0 (f2 h)) a1 a2

theorem c128 : E m 0 4 5 → W m 476 1 4 → False :=
  fun a0 a1 => G1 476 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c129 : W m 476 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 => b4 (t := 0) (rises (r := 476) (i := 5) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c130 : E m 1 4 5 → W m 476 2 4 → ¬ W m 476 1 4 → False :=
  fun a0 a1 a2 => G0 476 1 4 5 lt45 lt59 a0 a1 a2

theorem c131 : E m 1 4 5 → W m 476 2 4 → ¬ W m 476 1 5 → False :=
  fun a0 a1 a2 => G1 476 1 4 5 lt45 lt59 a0 a1 a2

theorem c132 : ¬ W m 476 1 4 → W m 476 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b3 (t := 1) (rises (r := 476) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c133 : E m 2 3 4 → W m 476 3 3 → ¬ W m 476 2 4 → False :=
  fun a0 a1 a2 => G1 476 2 3 4 lt34 lt49 a0 a1 a2

theorem c134 : E m 2 4 5 → W m 476 3 4 → ¬ W m 476 2 4 → False :=
  fun a0 a1 a2 => G0 476 2 4 5 lt45 lt59 a0 a1 a2

theorem c135 : ¬ W m 476 2 4 → W m 476 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b3 (t := 2) (rises (r := 476) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c136 : E m 3 3 4 → ¬ W m 476 3 3 → False :=
  fun a0 a1 => G0 476 3 3 4 lt34 lt49 a0 (f3 h) a1

theorem c137 : E m 3 3 4 → ¬ W m 476 3 4 → False :=
  fun a0 a1 => G1 476 3 3 4 lt34 lt49 a0 (f3 h) a1

theorem c138 : E m 3 3 5 → ¬ W m 476 3 3 → False :=
  fun a0 a1 => G0 476 3 3 5 lt35 lt59 a0 (f3 h) a1

theorem c139 : ¬ W m 476 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b5 (t := 3) (rises (r := 476) (i := 3) (b := 2) (by decide) (by decide) a0 (f3 h)) a1

theorem c140 : E m 0 2 4 → ¬ W m 492 1 4 → False :=
  fun a0 a1 => G3 492 0 2 4 lt24 lt49 a0 a1 rfl

theorem c141 : E m 0 3 4 → W m 492 1 3 → False :=
  fun a0 a1 => G1 492 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c142 : E m 0 3 4 → ¬ W m 492 1 4 → False :=
  fun a0 a1 => G3 492 0 3 4 lt34 lt49 a0 a1 rfl

theorem c143 : ¬ W m 492 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b6 (t := 0) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c144 : ¬ W m 492 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b7 (t := 0) (drops (r := 492) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c145 : W m 492 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b3 (t := 0) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c146 : E m 1 3 4 → W m 492 2 3 → ¬ W m 492 1 4 → False :=
  fun a0 a1 a2 => G1 492 1 3 4 lt34 lt49 a0 a1 a2

theorem c147 : E m 1 3 4 → ¬ W m 492 2 4 → W m 492 1 3 → False :=
  fun a0 a1 a2 => G3 492 1 3 4 lt34 lt49 a0 a1 a2

theorem c148 : W m 492 1 2 → ¬ W m 492 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b6 (t := 1) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c149 : ¬ W m 492 1 3 → W m 492 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b5 (t := 1) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c150 : W m 492 1 4 → ¬ W m 492 2 4 → False :=
  fun a0 a1 => b8 (t := 1) (drops (r := 492) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c151 : ¬ W m 492 1 4 → W m 492 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b3 (t := 1) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c152 : E m 2 2 4 → ¬ W m 492 3 2 → W m 492 2 2 → W m 492 2 4 → False :=
  fun a0 a1 a2 a3 => G2 492 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c153 : E m 2 3 4 → W m 492 3 3 → ¬ W m 492 2 3 → False :=
  fun a0 a1 a2 => G0 492 2 3 4 lt34 lt49 a0 a1 a2

theorem c154 : E m 2 3 4 → W m 492 3 3 → ¬ W m 492 2 4 → False :=
  fun a0 a1 a2 => G1 492 2 3 4 lt34 lt49 a0 a1 a2

theorem c155 : W m 492 2 2 → ¬ W m 492 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b6 (t := 2) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c156 : ¬ W m 492 2 3 → W m 492 3 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b5 (t := 2) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c157 : ¬ W m 492 2 4 → W m 492 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b3 (t := 2) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c158 : E m 3 3 4 → ¬ W m 492 3 3 → False :=
  fun a0 a1 => G0 492 3 3 4 lt34 lt49 a0 (f4 h) a1

theorem c159 : E m 3 3 4 → ¬ W m 492 3 4 → False :=
  fun a0 a1 => G1 492 3 3 4 lt34 lt49 a0 (f4 h) a1

theorem c160 : W m 492 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → False :=
  fun a0 a1 a2 => b6 (t := 3) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 (f5 h)) a1 a2

theorem c161 : ¬ W m 492 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b5 (t := 3) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 (f4 h)) a1

theorem c162 : E m 0 2 3 → ¬ W m 468 1 3 → False :=
  fun a0 a1 => G3 468 0 2 3 lt23 lt39 a0 a1 rfl

theorem c163 : E m 0 2 4 → ¬ W m 468 1 2 → False :=
  fun a0 a1 => G2 468 0 2 4 lt24 lt49 a0 a1 rfl rfl

theorem c164 : E m 0 2 4 → ¬ W m 468 1 4 → False :=
  fun a0 a1 => G3 468 0 2 4 lt24 lt49 a0 a1 rfl

theorem c165 : E m 0 2 5 → W m 468 1 2 → False :=
  fun a0 a1 => G1 468 0 2 5 lt25 lt59 a0 a1 bitZero

theorem c166 : E m 0 3 4 → ¬ W m 468 1 4 → False :=
  fun a0 a1 => G4 468 0 3 4 lt34 lt49 a0 a1 rfl

theorem c167 : E m 0 4 5 → W m 468 1 4 → False :=
  fun a0 a1 => G1 468 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c168 : ¬ W m 468 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → False :=
  fun a0 a1 a2 a3 => b1 (t := 0) (drops (r := 468) (i := 2) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c169 : W m 468 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b5 (t := 0) (rises (r := 468) (i := 3) (b := 2) (by decide) (by decide) bitZero a0) a1

theorem c170 : ¬ W m 468 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b9 (t := 0) (drops (r := 468) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c171 : E m 1 2 4 → ¬ W m 468 2 2 → W m 468 1 2 → W m 468 1 4 → False :=
  fun a0 a1 a2 a3 => G2 468 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c172 : E m 1 3 4 → W m 468 2 4 → ¬ W m 468 1 3 → ¬ W m 468 1 4 → False :=
  fun a0 a1 a2 a3 => G5 468 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c173 : E m 1 4 5 → ¬ W m 468 2 5 → W m 468 1 4 → False :=
  fun a0 a1 a2 => G3 468 1 4 5 lt45 lt59 a0 a1 a2

theorem c174 : W m 468 1 2 → ¬ W m 468 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b1 (t := 1) (drops (r := 468) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c175 : W m 468 1 3 → ¬ W m 468 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b2 (t := 1) (drops (r := 468) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c176 : W m 468 1 4 → ¬ W m 468 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b9 (t := 1) (drops (r := 468) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c177 : E m 2 2 3 → ¬ W m 468 3 3 → W m 468 2 2 → False :=
  fun a0 a1 a2 => G3 468 2 2 3 lt23 lt39 a0 a1 a2

theorem c178 : E m 2 2 5 → ¬ W m 468 3 2 → W m 468 2 2 → W m 468 2 5 → False :=
  fun a0 a1 a2 a3 => G2 468 2 2 5 lt25 lt59 a0 a1 a2 a3

theorem c179 : E m 2 3 4 → ¬ W m 468 3 3 → W m 468 2 3 → W m 468 2 4 → False :=
  fun a0 a1 a2 a3 => G2 468 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c180 : W m 468 2 2 → ¬ W m 468 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b1 (t := 2) (drops (r := 468) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c181 : ¬ W m 468 2 4 → W m 468 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b3 (t := 2) (rises (r := 468) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c182 : E m 3 2 3 → W m 468 3 2 → False :=
  fun a0 a1 => G3 468 3 2 3 lt23 lt39 a0 (f6 h) a1

theorem c183 : E m 3 4 5 → ¬ W m 468 3 4 → False :=
  fun a0 a1 => G0 468 3 4 5 lt45 lt59 a0 (f7 h) a1

theorem c184 : W m 468 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b2 (t := 3) (drops (r := 468) (i := 3) (b := 5) (by decide) (by decide) a0 (f6 h)) a1 a2

theorem c185 : E m 0 1 3 → W m 501 1 3 → False :=
  fun a0 a1 => G5 501 0 1 3 lt13 lt39 a0 a1 bitZero bitZero

theorem c186 : ¬ W m 501 1 3 → W m 501 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 1) (rises (r := 501) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c187 : ¬ W m 501 2 3 → W m 501 3 3 → ¬ E m 2 0 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 2) (rises (r := 501) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c188 : E m 3 2 3 → ¬ W m 501 3 3 → False :=
  fun a0 a1 => G1 501 3 2 3 lt23 lt39 a0 (f8 h) a1

theorem c189 : E m 0 2 3 → W m 404 1 2 → False :=
  fun a0 a1 => G1 404 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c190 : E m 0 2 3 → ¬ W m 404 1 3 → False :=
  fun a0 a1 => G3 404 0 2 3 lt23 lt39 a0 a1 rfl

theorem c191 : E m 0 2 4 → ¬ W m 404 1 2 → False :=
  fun a0 a1 => G2 404 0 2 4 lt24 lt49 a0 a1 rfl rfl

theorem c192 : E m 0 2 4 → ¬ W m 404 1 4 → False :=
  fun a0 a1 => G3 404 0 2 4 lt24 lt49 a0 a1 rfl

theorem c193 : E m 0 2 5 → ¬ W m 404 1 5 → False :=
  fun a0 a1 => G3 404 0 2 5 lt25 lt59 a0 a1 rfl

theorem c194 : E m 0 3 4 → ¬ W m 404 1 4 → False :=
  fun a0 a1 => G4 404 0 3 4 lt34 lt49 a0 a1 rfl

theorem c195 : E m 0 4 5 → ¬ W m 404 1 5 → False :=
  fun a0 a1 => G3 404 0 4 5 lt45 lt59 a0 a1 rfl

theorem c196 : E m 0 5 6 → W m 404 1 6 → False :=
  fun a0 a1 => G5 404 0 5 6 lt56 lt69 a0 a1 bitZero bitZero

theorem c197 : ¬ W m 404 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → False :=
  fun a0 a1 a2 a3 a4 => b11 (t := 0) (drops (r := 404) (i := 2) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c198 : W m 404 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b5 (t := 0) (rises (r := 404) (i := 3) (b := 2) (by decide) (by decide) bitZero a0) a1

theorem c199 : ¬ W m 404 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b12 (t := 0) (drops (r := 404) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c200 : E m 1 2 3 → W m 404 2 2 → ¬ W m 404 1 3 → False :=
  fun a0 a1 a2 => G1 404 1 2 3 lt23 lt39 a0 a1 a2

theorem c201 : E m 1 2 3 → ¬ W m 404 2 3 → W m 404 1 2 → False :=
  fun a0 a1 a2 => G3 404 1 2 3 lt23 lt39 a0 a1 a2

theorem c202 : E m 1 2 4 → ¬ W m 404 2 2 → W m 404 1 2 → W m 404 1 4 → False :=
  fun a0 a1 a2 a3 => G2 404 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c203 : E m 1 2 5 → ¬ W m 404 2 5 → W m 404 1 2 → False :=
  fun a0 a1 a2 => G3 404 1 2 5 lt25 lt59 a0 a1 a2

theorem c204 : E m 1 3 4 → ¬ W m 404 2 4 → W m 404 1 4 → False :=
  fun a0 a1 a2 => G4 404 1 3 4 lt34 lt49 a0 a1 a2

theorem c205 : E m 1 3 5 → ¬ W m 404 2 3 → W m 404 1 3 → W m 404 1 5 → False :=
  fun a0 a1 a2 a3 => G2 404 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c206 : E m 1 3 5 → ¬ W m 404 2 5 → W m 404 1 3 → False :=
  fun a0 a1 a2 => G3 404 1 3 5 lt35 lt59 a0 a1 a2

theorem c207 : E m 1 4 5 → ¬ W m 404 2 4 → W m 404 1 4 → W m 404 1 5 → False :=
  fun a0 a1 a2 a3 => G2 404 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c208 : E m 1 4 5 → ¬ W m 404 2 5 → W m 404 1 4 → False :=
  fun a0 a1 a2 => G3 404 1 4 5 lt45 lt59 a0 a1 a2

theorem c209 : W m 404 1 2 → ¬ W m 404 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b11 (t := 1) (drops (r := 404) (i := 2) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c210 : ¬ W m 404 1 2 → W m 404 2 2 → False :=
  fun a0 a1 => b13 (t := 1) (rises (r := 404) (i := 2) (b := 2) (by decide) (by decide) a0 a1)

theorem c211 : W m 404 1 3 → ¬ W m 404 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b14 (t := 1) (drops (r := 404) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c212 : W m 404 1 4 → ¬ W m 404 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b12 (t := 1) (drops (r := 404) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c213 : W m 404 1 5 → ¬ W m 404 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b15 (t := 1) (drops (r := 404) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c214 : ¬ W m 404 1 6 → W m 404 2 6 → ¬ E m 1 2 6 → ¬ E m 1 3 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b16 (t := 1) (rises (r := 404) (i := 6) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c215 : E m 2 2 3 → ¬ W m 404 3 3 → W m 404 2 2 → False :=
  fun a0 a1 a2 => G3 404 2 2 3 lt23 lt39 a0 a1 a2

theorem c216 : E m 2 3 4 → ¬ W m 404 3 4 → W m 404 2 3 → False :=
  fun a0 a1 a2 => G3 404 2 3 4 lt34 lt49 a0 a1 a2

theorem c217 : E m 2 3 5 → ¬ W m 404 3 3 → W m 404 2 3 → W m 404 2 5 → False :=
  fun a0 a1 a2 a3 => G2 404 2 3 5 lt35 lt59 a0 a1 a2 a3

theorem c218 : E m 2 4 5 → ¬ W m 404 3 4 → W m 404 2 4 → W m 404 2 5 → False :=
  fun a0 a1 a2 a3 => G2 404 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c219 : E m 2 5 6 → ¬ W m 404 3 6 → W m 404 2 5 → False :=
  fun a0 a1 a2 => G3 404 2 5 6 lt56 lt69 a0 a1 a2

theorem c220 : W m 404 2 3 → ¬ W m 404 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b14 (t := 2) (drops (r := 404) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c221 : W m 404 2 4 → ¬ W m 404 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b12 (t := 2) (drops (r := 404) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c222 : ¬ W m 404 2 6 → W m 404 3 6 → ¬ E m 2 2 6 → ¬ E m 2 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b16 (t := 2) (rises (r := 404) (i := 6) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c223 : E m 3 3 4 → W m 404 3 3 → False :=
  fun a0 a1 => G3 404 3 3 4 lt34 lt49 a0 (f9 h) a1

theorem c224 : E m 3 3 4 → W m 404 3 4 → False :=
  fun a0 a1 => G4 404 3 3 4 lt34 lt49 a0 (f9 h) a1

theorem c225 : E m 3 4 6 → W m 404 3 4 → W m 404 3 6 → False :=
  fun a0 a1 a2 => G2 404 3 4 6 lt46 lt69 a0 (f9 h) a1 a2

theorem c226 : E m 3 5 6 → ¬ W m 404 3 6 → False :=
  fun a0 a1 => G1 404 3 5 6 lt56 lt69 a0 (f10 h) a1

theorem c227 : W m 404 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b12 (t := 3) (drops (r := 404) (i := 4) (b := 6) (by decide) (by decide) a0 (f9 h)) a1 a2

theorem c228 : E m 0 2 3 → W m 486 1 2 → False :=
  fun a0 a1 => G1 486 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c229 : E m 0 3 4 → W m 486 1 3 → False :=
  fun a0 a1 => G0 486 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c230 : E m 0 3 4 → W m 486 1 4 → False :=
  fun a0 a1 => G5 486 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c231 : W m 486 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b17 (t := 0) (rises (r := 486) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c232 : E m 1 2 3 → W m 486 2 2 → ¬ W m 486 1 3 → False :=
  fun a0 a1 a2 => G1 486 1 2 3 lt23 lt39 a0 a1 a2

theorem c233 : E m 1 2 4 → W m 486 2 4 → ¬ W m 486 1 2 → ¬ W m 486 1 4 → False :=
  fun a0 a1 a2 a3 => G5 486 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c234 : ¬ W m 486 1 4 → W m 486 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b17 (t := 1) (rises (r := 486) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c235 : E m 2 1 2 → W m 486 3 1 → ¬ W m 486 2 2 → False :=
  fun a0 a1 a2 => G1 486 2 1 2 lt12 lt29 a0 a1 a2

theorem c236 : E m 2 2 4 → W m 486 3 4 → ¬ W m 486 2 2 → ¬ W m 486 2 4 → False :=
  fun a0 a1 a2 a3 => G5 486 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c237 : E m 2 3 4 → W m 486 3 3 → ¬ W m 486 2 4 → False :=
  fun a0 a1 a2 => G1 486 2 3 4 lt34 lt49 a0 a1 a2

theorem c238 : ¬ W m 486 2 4 → W m 486 3 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b17 (t := 2) (rises (r := 486) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c239 : E m 3 1 3 → ¬ W m 486 3 1 → ¬ W m 486 3 3 → False :=
  fun a0 a1 a2 => G5 486 3 1 3 lt13 lt39 a0 (f11 h) a1 a2

theorem c240 : E m 3 3 4 → ¬ W m 486 3 4 → False :=
  fun a0 a1 => G1 486 3 3 4 lt34 lt49 a0 (f11 h) a1

theorem c241 : ¬ W m 486 3 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 => b0 (t := 3) (rises (r := 486) (i := 3) (b := 1) (by decide) (by decide) a0 (f11 h)) a1 a2

theorem c242 : E m 0 0 4 → ¬ W m 449 1 4 → False :=
  fun a0 a1 => G3 449 0 0 4 lt04 lt49 a0 a1 rfl

theorem c243 : W m 449 1 4 → ¬ W m 449 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b9 (t := 1) (drops (r := 449) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c244 : W m 449 2 4 → ¬ W m 449 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b9 (t := 2) (drops (r := 449) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c245 : E m 3 3 4 → W m 449 3 4 → False :=
  fun a0 a1 => G4 449 3 3 4 lt34 lt49 a0 (f12 h) a1

theorem c246 : E m 0 2 4 → W m 494 1 2 → False :=
  fun a0 a1 => G1 494 0 2 4 lt24 lt49 a0 a1 bitZero

theorem c247 : E m 0 3 4 → W m 494 1 3 → False :=
  fun a0 a1 => G1 494 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c248 : W m 494 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b17 (t := 0) (rises (r := 494) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c249 : E m 1 2 3 → W m 494 2 2 → ¬ W m 494 1 2 → False :=
  fun a0 a1 a2 => G0 494 1 2 3 lt23 lt39 a0 a1 a2

theorem c250 : E m 1 2 3 → W m 494 2 2 → ¬ W m 494 1 3 → False :=
  fun a0 a1 a2 => G1 494 1 2 3 lt23 lt39 a0 a1 a2

theorem c251 : E m 1 3 4 → W m 494 2 3 → ¬ W m 494 1 4 → False :=
  fun a0 a1 a2 => G1 494 1 3 4 lt34 lt49 a0 a1 a2

theorem c252 : ¬ W m 494 1 4 → W m 494 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b17 (t := 1) (rises (r := 494) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c253 : E m 2 2 3 → W m 494 3 2 → ¬ W m 494 2 2 → False :=
  fun a0 a1 a2 => G0 494 2 2 3 lt23 lt39 a0 a1 a2

theorem c254 : E m 2 2 4 → W m 494 3 2 → ¬ W m 494 2 4 → False :=
  fun a0 a1 a2 => G1 494 2 2 4 lt24 lt49 a0 a1 a2

theorem c255 : E m 2 3 4 → W m 494 3 3 → ¬ W m 494 2 4 → False :=
  fun a0 a1 a2 => G1 494 2 3 4 lt34 lt49 a0 a1 a2

theorem c256 : ¬ W m 494 2 2 → W m 494 3 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b18 (t := 2) (rises (r := 494) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c257 : ¬ W m 494 2 3 → W m 494 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b0 (t := 2) (rises (r := 494) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c258 : E m 3 2 3 → ¬ W m 494 3 3 → False :=
  fun a0 a1 => G1 494 3 2 3 lt23 lt39 a0 (f13 h) a1

theorem c259 : ¬ W m 494 3 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b18 (t := 3) (rises (r := 494) (i := 2) (b := 1) (by decide) (by decide) a0 (f13 h)) a1

theorem c260 : E m 0 3 4 → ¬ W m 472 1 3 → False :=
  fun a0 a1 => G2 472 0 3 4 lt34 lt49 a0 a1 rfl rfl

theorem c261 : E m 0 4 5 → W m 472 1 4 → False :=
  fun a0 a1 => G1 472 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c262 : ¬ W m 472 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → False :=
  fun a0 a1 a2 => b2 (t := 0) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) rfl a0) a1 a2

theorem c263 : ¬ W m 472 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b9 (t := 0) (drops (r := 472) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c264 : W m 472 1 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 => b19 (t := 0) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) bitZero a0) a1 a2

theorem c265 : E m 1 3 4 → ¬ W m 472 2 3 → W m 472 1 3 → W m 472 1 4 → False :=
  fun a0 a1 a2 a3 => G2 472 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c266 : E m 1 4 5 → W m 472 2 4 → ¬ W m 472 1 5 → False :=
  fun a0 a1 a2 => G1 472 1 4 5 lt45 lt59 a0 a1 a2

theorem c267 : W m 472 1 3 → ¬ W m 472 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b2 (t := 1) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c268 : W m 472 1 4 → ¬ W m 472 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b9 (t := 1) (drops (r := 472) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c269 : ¬ W m 472 1 4 → W m 472 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b20 (t := 1) (rises (r := 472) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c270 : ¬ W m 472 1 5 → W m 472 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 => b19 (t := 1) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c271 : E m 2 3 4 → ¬ W m 472 3 3 → W m 472 2 3 → W m 472 2 4 → False :=
  fun a0 a1 a2 a3 => G2 472 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c272 : W m 472 2 3 → ¬ W m 472 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b2 (t := 2) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c273 : ¬ W m 472 2 4 → W m 472 3 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b20 (t := 2) (rises (r := 472) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c274 : ¬ W m 472 2 5 → W m 472 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b19 (t := 2) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c275 : E m 3 4 5 → ¬ W m 472 3 5 → False :=
  fun a0 a1 => G1 472 3 4 5 lt45 lt59 a0 (f14 h) a1

theorem c276 : W m 472 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b2 (t := 3) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) a0 (f15 h)) a1 a2

theorem c277 : ¬ W m 472 3 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b20 (t := 3) (rises (r := 472) (i := 4) (b := 3) (by decide) (by decide) a0 (f14 h)) a1

theorem c278 : E m 0 2 4 → W m 495 1 2 → False :=
  fun a0 a1 => G1 495 0 2 4 lt24 lt49 a0 a1 bitZero

theorem c279 : W m 495 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b21 (t := 0) (rises (r := 495) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c280 : E m 1 2 3 → W m 495 2 2 → ¬ W m 495 1 2 → False :=
  fun a0 a1 a2 => G0 495 1 2 3 lt23 lt39 a0 a1 a2

theorem c281 : ¬ W m 495 1 4 → W m 495 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b21 (t := 1) (rises (r := 495) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c282 : E m 2 2 3 → W m 495 3 2 → ¬ W m 495 2 2 → False :=
  fun a0 a1 a2 => G0 495 2 2 3 lt23 lt39 a0 a1 a2

theorem c283 : E m 2 2 4 → W m 495 3 2 → ¬ W m 495 2 4 → False :=
  fun a0 a1 a2 => G1 495 2 2 4 lt24 lt49 a0 a1 a2

theorem c284 : E m 3 1 2 → ¬ W m 495 3 2 → False :=
  fun a0 a1 => G1 495 3 1 2 lt12 lt29 a0 (f16 h) a1

theorem c285 : E m 0 1 3 → ¬ W m 214 1 3 → False :=
  fun a0 a1 => G3 214 0 1 3 lt13 lt39 a0 a1 rfl

theorem c286 : E m 0 4 6 → ¬ W m 214 1 4 → False :=
  fun a0 a1 => G2 214 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c287 : E m 1 3 4 → ¬ W m 214 2 3 → W m 214 1 3 → W m 214 1 4 → False :=
  fun a0 a1 a2 a3 => G2 214 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c288 : E m 2 1 3 → ¬ W m 214 3 3 → W m 214 2 3 → False :=
  fun a0 a1 a2 => G4 214 2 1 3 lt13 lt39 a0 a1 a2

theorem c289 : E m 3 2 3 → W m 214 3 3 → False :=
  fun a0 a1 => G4 214 3 2 3 lt23 lt39 a0 (f17 h) a1

theorem c290 : E m 0 0 3 → ¬ W m 389 1 3 → False :=
  fun a0 a1 => G3 389 0 0 3 lt03 lt39 a0 a1 rfl

theorem c291 : E m 0 1 4 → W m 389 1 4 → False :=
  fun a0 a1 => G5 389 0 1 4 lt14 lt49 a0 a1 bitZero bitZero

theorem c292 : E m 0 2 4 → ¬ W m 389 1 4 → False :=
  fun a0 a1 => G3 389 0 2 4 lt24 lt49 a0 a1 rfl

theorem c293 : E m 0 5 6 → W m 389 1 5 → False :=
  fun a0 a1 => G0 389 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c294 : E m 0 5 6 → W m 389 1 6 → False :=
  fun a0 a1 => G5 389 0 5 6 lt56 lt69 a0 a1 bitZero bitZero

theorem c295 : E m 1 3 4 → ¬ W m 389 2 3 → W m 389 1 3 → W m 389 1 4 → False :=
  fun a0 a1 a2 a3 => G2 389 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c296 : E m 1 3 6 → W m 389 2 3 → ¬ W m 389 1 6 → False :=
  fun a0 a1 a2 => G1 389 1 3 6 lt36 lt69 a0 a1 a2

theorem c297 : E m 1 4 5 → W m 389 2 5 → ¬ W m 389 1 4 → ¬ W m 389 1 5 → False :=
  fun a0 a1 a2 a3 => G5 389 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c298 : E m 2 1 3 → ¬ W m 389 3 3 → W m 389 2 3 → False :=
  fun a0 a1 a2 => G4 389 2 1 3 lt13 lt39 a0 a1 a2

theorem c299 : E m 2 2 3 → ¬ W m 389 3 3 → W m 389 2 3 → False :=
  fun a0 a1 a2 => G4 389 2 2 3 lt23 lt39 a0 a1 a2

theorem c300 : E m 2 3 5 → W m 389 3 5 → ¬ W m 389 2 3 → ¬ W m 389 2 5 → False :=
  fun a0 a1 a2 a3 => G5 389 2 3 5 lt35 lt59 a0 a1 a2 a3

theorem c301 : E m 3 5 6 → ¬ W m 389 3 5 → False :=
  fun a0 a1 => G0 389 3 5 6 lt56 lt69 a0 (f18 h) a1

theorem c302 : W m 389 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → ¬ E m 3 3 6 → False :=
  fun a0 a1 a2 a3 => b14 (t := 3) (drops (r := 389) (i := 3) (b := 6) (by decide) (by decide) a0 (f19 h)) a1 a2 a3

theorem c303 : E m 0 2 3 → ¬ W m 324 1 3 → False :=
  fun a0 a1 => G3 324 0 2 3 lt23 lt39 a0 a1 rfl

theorem c304 : E m 0 2 4 → ¬ W m 324 1 4 → False :=
  fun a0 a1 => G3 324 0 2 4 lt24 lt49 a0 a1 rfl

theorem c305 : E m 0 2 6 → ¬ W m 324 1 2 → False :=
  fun a0 a1 => G2 324 0 2 6 lt26 lt69 a0 a1 rfl rfl

theorem c306 : E m 0 5 6 → ¬ W m 324 1 6 → False :=
  fun a0 a1 => G4 324 0 5 6 lt56 lt69 a0 a1 rfl

theorem c307 : ¬ W m 324 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → ¬ E m 0 2 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b22 (t := 0) (drops (r := 324) (i := 2) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c308 : ¬ W m 324 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b23 (t := 0) (drops (r := 324) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c309 : E m 1 2 3 → ¬ W m 324 2 3 → W m 324 1 2 → False :=
  fun a0 a1 a2 => G3 324 1 2 3 lt23 lt39 a0 a1 a2

theorem c310 : E m 1 2 4 → ¬ W m 324 2 4 → W m 324 1 2 → False :=
  fun a0 a1 a2 => G3 324 1 2 4 lt24 lt49 a0 a1 a2

theorem c311 : E m 1 3 4 → ¬ W m 324 2 4 → W m 324 1 3 → False :=
  fun a0 a1 a2 => G3 324 1 3 4 lt34 lt49 a0 a1 a2

theorem c312 : E m 1 4 6 → ¬ W m 324 2 4 → W m 324 1 4 → W m 324 1 6 → False :=
  fun a0 a1 a2 a3 => G2 324 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c313 : W m 324 1 4 → ¬ W m 324 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b24 (t := 1) (drops (r := 324) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c314 : E m 2 2 4 → ¬ W m 324 3 4 → W m 324 2 4 → False :=
  fun a0 a1 a2 => G4 324 2 2 4 lt24 lt49 a0 a1 a2

theorem c315 : E m 2 3 4 → ¬ W m 324 3 4 → W m 324 2 3 → False :=
  fun a0 a1 a2 => G3 324 2 3 4 lt34 lt49 a0 a1 a2

theorem c316 : E m 2 3 4 → ¬ W m 324 3 4 → W m 324 2 4 → False :=
  fun a0 a1 a2 => G4 324 2 3 4 lt34 lt49 a0 a1 a2

theorem c317 : E m 3 4 5 → W m 324 3 4 → False :=
  fun a0 a1 => G3 324 3 4 5 lt45 lt59 a0 (f20 h) a1

theorem c318 : E m 0 2 4 → W m 361 1 4 → False :=
  fun a0 a1 => G5 361 0 2 4 lt24 lt49 a0 a1 bitZero bitZero

theorem c319 : E m 0 6 7 → W m 361 1 6 → False :=
  fun a0 a1 => G1 361 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c320 : E m 1 4 6 → W m 361 2 6 → ¬ W m 361 1 4 → ¬ W m 361 1 6 → False :=
  fun a0 a1 a2 a3 => G5 361 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c321 : E m 2 5 6 → W m 361 3 5 → ¬ W m 361 2 6 → False :=
  fun a0 a1 a2 => G1 361 2 5 6 lt56 lt69 a0 a1 a2

theorem c322 : E m 3 4 5 → ¬ W m 361 3 5 → False :=
  fun a0 a1 => G1 361 3 4 5 lt45 lt59 a0 (f21 h) a1

theorem c323 : E m 0 1 2 → W m 489 1 2 → False :=
  fun a0 a1 => G5 489 0 1 2 lt12 lt29 a0 a1 bitZero bitZero

theorem c324 : E m 0 2 4 → W m 489 1 2 → False :=
  fun a0 a1 => G0 489 0 2 4 lt24 lt49 a0 a1 bitZero

theorem c325 : E m 0 2 4 → W m 489 1 4 → False :=
  fun a0 a1 => G5 489 0 2 4 lt24 lt49 a0 a1 bitZero bitZero

theorem c326 : E m 0 3 4 → W m 489 1 3 → False :=
  fun a0 a1 => G1 489 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c327 : W m 489 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b25 (t := 0) (rises (r := 489) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c328 : W m 489 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b21 (t := 0) (rises (r := 489) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c329 : E m 1 2 3 → W m 489 2 2 → ¬ W m 489 1 2 → False :=
  fun a0 a1 a2 => G0 489 1 2 3 lt23 lt39 a0 a1 a2

theorem c330 : E m 1 2 3 → W m 489 2 3 → ¬ W m 489 1 2 → ¬ W m 489 1 3 → False :=
  fun a0 a1 a2 a3 => G5 489 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c331 : E m 1 2 4 → W m 489 2 4 → ¬ W m 489 1 2 → ¬ W m 489 1 4 → False :=
  fun a0 a1 a2 a3 => G5 489 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c332 : ¬ W m 489 1 4 → W m 489 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b21 (t := 1) (rises (r := 489) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c333 : E m 2 2 4 → W m 489 3 4 → ¬ W m 489 2 2 → ¬ W m 489 2 4 → False :=
  fun a0 a1 a2 a3 => G5 489 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c334 : ¬ W m 489 2 3 → W m 489 3 3 → ¬ E m 2 0 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 2) (rises (r := 489) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c335 : ¬ W m 489 2 4 → W m 489 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b21 (t := 2) (rises (r := 489) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c336 : E m 3 3 4 → ¬ W m 489 3 3 → False :=
  fun a0 a1 => G0 489 3 3 4 lt34 lt49 a0 (f22 h) a1

theorem c337 : E m 3 3 4 → ¬ W m 489 3 4 → False :=
  fun a0 a1 => G1 489 3 3 4 lt34 lt49 a0 (f22 h) a1

theorem c338 : E m 0 0 1 → ¬ W m 385 1 1 → False :=
  fun a0 a1 => G3 385 0 0 1 lt01 lt19 a0 a1 rfl

theorem c339 : E m 0 0 3 → ¬ W m 385 1 3 → False :=
  fun a0 a1 => G3 385 0 0 3 lt03 lt39 a0 a1 rfl

theorem c340 : E m 0 0 4 → ¬ W m 385 1 4 → False :=
  fun a0 a1 => G3 385 0 0 4 lt04 lt49 a0 a1 rfl

theorem c341 : E m 0 0 5 → ¬ W m 385 1 5 → False :=
  fun a0 a1 => G3 385 0 0 5 lt05 lt59 a0 a1 rfl

theorem c342 : E m 1 1 4 → ¬ W m 385 2 4 → W m 385 1 1 → False :=
  fun a0 a1 a2 => G3 385 1 1 4 lt14 lt49 a0 a1 a2

theorem c343 : E m 1 2 5 → ¬ W m 385 2 5 → W m 385 1 5 → False :=
  fun a0 a1 a2 => G4 385 1 2 5 lt25 lt59 a0 a1 a2

theorem c344 : E m 1 3 4 → ¬ W m 385 2 4 → W m 385 1 3 → False :=
  fun a0 a1 a2 => G3 385 1 3 4 lt34 lt49 a0 a1 a2

theorem c345 : E m 1 3 4 → ¬ W m 385 2 4 → W m 385 1 4 → False :=
  fun a0 a1 a2 => G4 385 1 3 4 lt34 lt49 a0 a1 a2

theorem c346 : W m 385 1 4 → ¬ W m 385 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b12 (t := 1) (drops (r := 385) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c347 : E m 2 2 4 → ¬ W m 385 3 4 → W m 385 2 4 → False :=
  fun a0 a1 a2 => G4 385 2 2 4 lt24 lt49 a0 a1 a2

theorem c348 : E m 2 3 5 → ¬ W m 385 3 5 → W m 385 2 5 → False :=
  fun a0 a1 a2 => G4 385 2 3 5 lt35 lt59 a0 a1 a2

theorem c349 : E m 2 4 5 → ¬ W m 385 3 5 → W m 385 2 4 → False :=
  fun a0 a1 a2 => G3 385 2 4 5 lt45 lt59 a0 a1 a2

theorem c350 : W m 385 2 4 → ¬ W m 385 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b12 (t := 2) (drops (r := 385) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c351 : E m 3 4 5 → W m 385 3 4 → False :=
  fun a0 a1 => G3 385 3 4 5 lt45 lt59 a0 (f23 h) a1

theorem c352 : E m 3 4 5 → W m 385 3 5 → False :=
  fun a0 a1 => G4 385 3 4 5 lt45 lt59 a0 (f23 h) a1

theorem c353 : W m 385 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b15 (t := 3) (drops (r := 385) (i := 5) (b := 6) (by decide) (by decide) a0 (f23 h)) a1

theorem c354 : E m 0 2 5 → ¬ W m 356 1 2 → False :=
  fun a0 a1 => G2 356 0 2 5 lt25 lt59 a0 a1 rfl rfl

theorem c355 : E m 0 2 5 → ¬ W m 356 1 5 → False :=
  fun a0 a1 => G3 356 0 2 5 lt25 lt59 a0 a1 rfl

theorem c356 : E m 0 4 6 → ¬ W m 356 1 6 → False :=
  fun a0 a1 => G4 356 0 4 6 lt46 lt69 a0 a1 rfl

theorem c357 : E m 1 2 3 → ¬ W m 356 2 3 → W m 356 1 2 → False :=
  fun a0 a1 a2 => G3 356 1 2 3 lt23 lt39 a0 a1 a2

theorem c358 : E m 1 2 4 → ¬ W m 356 2 4 → W m 356 1 2 → False :=
  fun a0 a1 a2 => G3 356 1 2 4 lt24 lt49 a0 a1 a2

theorem c359 : E m 1 2 5 → ¬ W m 356 2 2 → W m 356 1 2 → W m 356 1 5 → False :=
  fun a0 a1 a2 a3 => G2 356 1 2 5 lt25 lt59 a0 a1 a2 a3

theorem c360 : E m 1 2 6 → ¬ W m 356 2 2 → W m 356 1 2 → W m 356 1 6 → False :=
  fun a0 a1 a2 a3 => G2 356 1 2 6 lt26 lt69 a0 a1 a2 a3

theorem c361 : E m 1 3 5 → ¬ W m 356 2 5 → W m 356 1 5 → False :=
  fun a0 a1 a2 => G4 356 1 3 5 lt35 lt59 a0 a1 a2

theorem c362 : E m 2 2 3 → ¬ W m 356 3 3 → W m 356 2 2 → False :=
  fun a0 a1 a2 => G3 356 2 2 3 lt23 lt39 a0 a1 a2

theorem c363 : E m 2 2 3 → ¬ W m 356 3 3 → W m 356 2 3 → False :=
  fun a0 a1 a2 => G4 356 2 2 3 lt23 lt39 a0 a1 a2

theorem c364 : E m 2 4 5 → ¬ W m 356 3 4 → W m 356 2 4 → W m 356 2 5 → False :=
  fun a0 a1 a2 a3 => G2 356 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c365 : E m 3 3 4 → W m 356 3 3 → False :=
  fun a0 a1 => G3 356 3 3 4 lt34 lt49 a0 (f24 h) a1

theorem c366 : E m 3 3 4 → W m 356 3 4 → False :=
  fun a0 a1 => G4 356 3 3 4 lt34 lt49 a0 (f24 h) a1

theorem c367 : E m 0 1 4 → ¬ W m 198 1 4 → False :=
  fun a0 a1 => G3 198 0 1 4 lt14 lt49 a0 a1 rfl

theorem c368 : E m 0 2 5 → ¬ W m 198 1 5 → False :=
  fun a0 a1 => G3 198 0 2 5 lt25 lt59 a0 a1 rfl

theorem c369 : E m 1 4 5 → ¬ W m 198 2 4 → W m 198 1 4 → W m 198 1 5 → False :=
  fun a0 a1 a2 a3 => G2 198 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c370 : E m 2 2 4 → ¬ W m 198 3 4 → W m 198 2 4 → False :=
  fun a0 a1 a2 => G4 198 2 2 4 lt24 lt49 a0 a1 a2

theorem c371 : E m 3 3 4 → W m 198 3 4 → False :=
  fun a0 a1 => G4 198 3 3 4 lt34 lt49 a0 (f25 h) a1

theorem c372 : E m 0 2 3 → W m 433 1 2 → False :=
  fun a0 a1 => G0 433 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c373 : E m 0 2 3 → W m 433 1 3 → False :=
  fun a0 a1 => G5 433 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c374 : E m 0 4 6 → W m 433 1 4 → False :=
  fun a0 a1 => G1 433 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c375 : E m 1 2 4 → W m 433 2 4 → ¬ W m 433 1 2 → ¬ W m 433 1 4 → False :=
  fun a0 a1 a2 a3 => G5 433 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c376 : E m 1 3 5 → W m 433 2 3 → ¬ W m 433 1 3 → False :=
  fun a0 a1 a2 => G0 433 1 3 5 lt35 lt59 a0 a1 a2

theorem c377 : E m 2 3 4 → W m 433 3 4 → ¬ W m 433 2 3 → ¬ W m 433 2 4 → False :=
  fun a0 a1 a2 a3 => G5 433 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c378 : E m 3 4 5 → ¬ W m 433 3 4 → False :=
  fun a0 a1 => G0 433 3 4 5 lt45 lt59 a0 (f26 h) a1

theorem c379 : E m 0 1 4 → W m 493 1 4 → False :=
  fun a0 a1 => G5 493 0 1 4 lt14 lt49 a0 a1 bitZero bitZero

theorem c380 : W m 493 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b26 (t := 0) (rises (r := 493) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c381 : W m 493 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b21 (t := 0) (rises (r := 493) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c382 : E m 1 1 4 → W m 493 2 4 → ¬ W m 493 1 1 → ¬ W m 493 1 4 → False :=
  fun a0 a1 a2 a3 => G5 493 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c383 : ¬ W m 493 1 4 → W m 493 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b21 (t := 1) (rises (r := 493) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c384 : E m 2 3 4 → W m 493 3 3 → ¬ W m 493 2 4 → False :=
  fun a0 a1 a2 => G1 493 2 3 4 lt34 lt49 a0 a1 a2

theorem c385 : E m 3 2 3 → ¬ W m 493 3 3 → False :=
  fun a0 a1 => G1 493 3 2 3 lt23 lt39 a0 (f27 h) a1

theorem c386 : E m 0 0 4 → ¬ W m 417 1 4 → False :=
  fun a0 a1 => G3 417 0 0 4 lt04 lt49 a0 a1 rfl

theorem c387 : ¬ W m 417 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b15 (t := 0) (drops (r := 417) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c388 : E m 1 4 5 → ¬ W m 417 2 4 → W m 417 1 4 → W m 417 1 5 → False :=
  fun a0 a1 a2 a3 => G2 417 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c389 : E m 2 2 4 → ¬ W m 417 3 4 → W m 417 2 4 → False :=
  fun a0 a1 a2 => G4 417 2 2 4 lt24 lt49 a0 a1 a2

theorem c390 : E m 3 3 4 → W m 417 3 4 → False :=
  fun a0 a1 => G4 417 3 3 4 lt34 lt49 a0 (f28 h) a1

theorem c391 : E m 0 2 4 → W m 420 1 2 → False :=
  fun a0 a1 => G1 420 0 2 4 lt24 lt49 a0 a1 bitZero

theorem c392 : E m 0 2 4 → ¬ W m 420 1 4 → False :=
  fun a0 a1 => G3 420 0 2 4 lt24 lt49 a0 a1 rfl

theorem c393 : E m 0 2 5 → ¬ W m 420 1 2 → False :=
  fun a0 a1 => G2 420 0 2 5 lt25 lt59 a0 a1 rfl rfl

theorem c394 : E m 0 2 6 → W m 420 1 2 → False :=
  fun a0 a1 => G1 420 0 2 6 lt26 lt69 a0 a1 bitZero

theorem c395 : E m 0 3 5 → ¬ W m 420 1 5 → False :=
  fun a0 a1 => G4 420 0 3 5 lt35 lt59 a0 a1 rfl

theorem c396 : E m 0 3 6 → W m 420 1 6 → False :=
  fun a0 a1 => G5 420 0 3 6 lt36 lt69 a0 a1 bitZero bitZero

theorem c397 : E m 0 4 5 → ¬ W m 420 1 5 → False :=
  fun a0 a1 => G4 420 0 4 5 lt45 lt59 a0 a1 rfl

theorem c398 : E m 0 5 6 → ¬ W m 420 1 6 → False :=
  fun a0 a1 => G3 420 0 5 6 lt56 lt69 a0 a1 rfl

theorem c399 : ¬ W m 420 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → False :=
  fun a0 a1 a2 a3 a4 => b11 (t := 0) (drops (r := 420) (i := 2) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c400 : ¬ W m 420 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b15 (t := 0) (drops (r := 420) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c401 : W m 420 1 6 → ¬ E m 0 2 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b16 (t := 0) (rises (r := 420) (i := 6) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c402 : E m 1 2 3 → ¬ W m 420 2 3 → W m 420 1 2 → False :=
  fun a0 a1 a2 => G3 420 1 2 3 lt23 lt39 a0 a1 a2

theorem c403 : E m 1 2 5 → ¬ W m 420 2 2 → W m 420 1 2 → W m 420 1 5 → False :=
  fun a0 a1 a2 a3 => G2 420 1 2 5 lt25 lt59 a0 a1 a2 a3

theorem c404 : E m 1 2 6 → ¬ W m 420 2 2 → W m 420 1 2 → W m 420 1 6 → False :=
  fun a0 a1 a2 a3 => G2 420 1 2 6 lt26 lt69 a0 a1 a2 a3

theorem c405 : E m 1 2 6 → W m 420 2 6 → ¬ W m 420 1 2 → ¬ W m 420 1 6 → False :=
  fun a0 a1 a2 a3 => G5 420 1 2 6 lt26 lt69 a0 a1 a2 a3

theorem c406 : E m 1 4 5 → ¬ W m 420 2 4 → W m 420 1 4 → W m 420 1 5 → False :=
  fun a0 a1 a2 a3 => G2 420 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c407 : W m 420 1 2 → ¬ W m 420 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b11 (t := 1) (drops (r := 420) (i := 2) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c408 : E m 2 2 3 → ¬ W m 420 3 3 → W m 420 2 2 → False :=
  fun a0 a1 a2 => G3 420 2 2 3 lt23 lt39 a0 a1 a2

theorem c409 : E m 2 2 4 → ¬ W m 420 3 4 → W m 420 2 2 → False :=
  fun a0 a1 a2 => G3 420 2 2 4 lt24 lt49 a0 a1 a2

theorem c410 : W m 420 2 3 → ¬ W m 420 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b14 (t := 2) (drops (r := 420) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c411 : W m 420 2 4 → ¬ W m 420 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b12 (t := 2) (drops (r := 420) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c412 : ¬ W m 420 2 6 → W m 420 3 6 → ¬ E m 2 2 6 → ¬ E m 2 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b16 (t := 2) (rises (r := 420) (i := 6) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c413 : E m 3 3 4 → W m 420 3 3 → False :=
  fun a0 a1 => G3 420 3 3 4 lt34 lt49 a0 (f29 h) a1

theorem c414 : E m 3 3 4 → W m 420 3 4 → False :=
  fun a0 a1 => G4 420 3 3 4 lt34 lt49 a0 (f29 h) a1

theorem c415 : E m 3 5 6 → ¬ W m 420 3 6 → False :=
  fun a0 a1 => G1 420 3 5 6 lt56 lt69 a0 (f30 h) a1

theorem c416 : E m 0 1 5 → ¬ W m 289 1 5 → False :=
  fun a0 a1 => G4 289 0 1 5 lt15 lt59 a0 a1 rfl

theorem c417 : E m 1 2 5 → ¬ W m 289 2 5 → W m 289 1 5 → False :=
  fun a0 a1 a2 => G4 289 1 2 5 lt25 lt59 a0 a1 a2

theorem c418 : E m 2 3 5 → ¬ W m 289 3 5 → W m 289 2 5 → False :=
  fun a0 a1 a2 => G4 289 2 3 5 lt35 lt59 a0 a1 a2

theorem c419 : E m 3 4 5 → W m 289 3 5 → False :=
  fun a0 a1 => G4 289 3 4 5 lt45 lt59 a0 (f31 h) a1

theorem c420 : E m 0 2 3 → ¬ W m 332 1 2 → False :=
  fun a0 a1 => G2 332 0 2 3 lt23 lt39 a0 a1 rfl rfl

theorem c421 : E m 1 2 4 → ¬ W m 332 2 4 → W m 332 1 2 → False :=
  fun a0 a1 a2 => G3 332 1 2 4 lt24 lt49 a0 a1 a2

theorem c422 : E m 2 2 4 → ¬ W m 332 3 4 → W m 332 2 4 → False :=
  fun a0 a1 a2 => G4 332 2 2 4 lt24 lt49 a0 a1 a2

theorem c423 : E m 2 3 4 → ¬ W m 332 3 4 → W m 332 2 4 → False :=
  fun a0 a1 a2 => G4 332 2 3 4 lt34 lt49 a0 a1 a2

theorem c424 : E m 3 2 4 → W m 332 3 4 → False :=
  fun a0 a1 => G4 332 3 2 4 lt24 lt49 a0 (f32 h) a1

theorem c425 : E m 3 3 4 → W m 332 3 4 → False :=
  fun a0 a1 => G4 332 3 3 4 lt34 lt49 a0 (f32 h) a1

theorem c426 : E m 0 2 3 → ¬ W m 68 1 3 → False :=
  fun a0 a1 => G3 68 0 2 3 lt23 lt39 a0 a1 rfl

theorem c427 : E m 0 2 4 → ¬ W m 68 1 4 → False :=
  fun a0 a1 => G3 68 0 2 4 lt24 lt49 a0 a1 rfl

theorem c428 : E m 0 2 5 → ¬ W m 68 1 5 → False :=
  fun a0 a1 => G3 68 0 2 5 lt25 lt59 a0 a1 rfl

theorem c429 : E m 0 2 6 → ¬ W m 68 1 2 → False :=
  fun a0 a1 => G2 68 0 2 6 lt26 lt69 a0 a1 rfl rfl

theorem c430 : E m 1 2 4 → ¬ W m 68 2 4 → W m 68 1 2 → False :=
  fun a0 a1 a2 => G3 68 1 2 4 lt24 lt49 a0 a1 a2

theorem c431 : E m 1 2 4 → ¬ W m 68 2 4 → W m 68 1 4 → False :=
  fun a0 a1 a2 => G4 68 1 2 4 lt24 lt49 a0 a1 a2

theorem c432 : E m 1 2 5 → ¬ W m 68 2 5 → W m 68 1 2 → False :=
  fun a0 a1 a2 => G3 68 1 2 5 lt25 lt59 a0 a1 a2

theorem c433 : E m 1 3 4 → ¬ W m 68 2 4 → W m 68 1 3 → False :=
  fun a0 a1 a2 => G3 68 1 3 4 lt34 lt49 a0 a1 a2

theorem c434 : E m 1 3 4 → ¬ W m 68 2 4 → W m 68 1 4 → False :=
  fun a0 a1 a2 => G4 68 1 3 4 lt34 lt49 a0 a1 a2

theorem c435 : E m 1 3 5 → ¬ W m 68 2 5 → W m 68 1 5 → False :=
  fun a0 a1 a2 => G4 68 1 3 5 lt35 lt59 a0 a1 a2

theorem c436 : E m 1 4 5 → ¬ W m 68 2 5 → W m 68 1 4 → False :=
  fun a0 a1 a2 => G3 68 1 4 5 lt45 lt59 a0 a1 a2

theorem c437 : W m 68 1 4 → ¬ W m 68 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b27 (t := 1) (drops (r := 68) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c438 : E m 2 4 5 → ¬ W m 68 3 5 → W m 68 2 4 → False :=
  fun a0 a1 a2 => G3 68 2 4 5 lt45 lt59 a0 a1 a2

theorem c439 : E m 2 4 5 → ¬ W m 68 3 5 → W m 68 2 5 → False :=
  fun a0 a1 a2 => G4 68 2 4 5 lt45 lt59 a0 a1 a2

theorem c440 : E m 2 4 6 → ¬ W m 68 3 6 → W m 68 2 4 → False :=
  fun a0 a1 a2 => G3 68 2 4 6 lt46 lt69 a0 a1 a2

theorem c441 : E m 3 3 6 → W m 68 3 6 → False :=
  fun a0 a1 => G4 68 3 3 6 lt36 lt69 a0 (f33 h) a1

theorem c442 : E m 3 5 6 → W m 68 3 5 → False :=
  fun a0 a1 => G3 68 3 5 6 lt56 lt69 a0 (f33 h) a1

theorem c443 : E m 0 2 3 → ¬ W m 452 1 3 → False :=
  fun a0 a1 => G3 452 0 2 3 lt23 lt39 a0 a1 rfl

theorem c444 : E m 0 2 4 → ¬ W m 452 1 4 → False :=
  fun a0 a1 => G3 452 0 2 4 lt24 lt49 a0 a1 rfl

theorem c445 : E m 0 3 4 → W m 452 1 3 → False :=
  fun a0 a1 => G0 452 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c446 : E m 0 3 5 → W m 452 1 3 → False :=
  fun a0 a1 => G0 452 0 3 5 lt35 lt59 a0 a1 bitZero

theorem c447 : E m 0 4 5 → W m 452 1 4 → False :=
  fun a0 a1 => G0 452 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c448 : E m 0 4 5 → W m 452 1 5 → False :=
  fun a0 a1 => G5 452 0 4 5 lt45 lt59 a0 a1 bitZero bitZero

theorem c449 : ¬ W m 452 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → False :=
  fun a0 a1 a2 a3 => b1 (t := 0) (drops (r := 452) (i := 2) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c450 : W m 452 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b5 (t := 0) (rises (r := 452) (i := 3) (b := 2) (by decide) (by decide) bitZero a0) a1

theorem c451 : E m 1 2 3 → ¬ W m 452 2 3 → W m 452 1 2 → False :=
  fun a0 a1 a2 => G3 452 1 2 3 lt23 lt39 a0 a1 a2

theorem c452 : E m 1 2 3 → ¬ W m 452 2 3 → W m 452 1 3 → False :=
  fun a0 a1 a2 => G4 452 1 2 3 lt23 lt39 a0 a1 a2

theorem c453 : E m 1 2 4 → ¬ W m 452 2 4 → W m 452 1 2 → False :=
  fun a0 a1 a2 => G3 452 1 2 4 lt24 lt49 a0 a1 a2

theorem c454 : E m 1 2 5 → W m 452 2 2 → ¬ W m 452 1 5 → False :=
  fun a0 a1 a2 => G1 452 1 2 5 lt25 lt59 a0 a1 a2

theorem c455 : E m 1 3 4 → ¬ W m 452 2 4 → W m 452 1 3 → False :=
  fun a0 a1 a2 => G3 452 1 3 4 lt34 lt49 a0 a1 a2

theorem c456 : E m 1 3 4 → W m 452 2 4 → ¬ W m 452 1 3 → ¬ W m 452 1 4 → False :=
  fun a0 a1 a2 a3 => G5 452 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c457 : W m 452 1 2 → ¬ W m 452 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b1 (t := 1) (drops (r := 452) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c458 : W m 452 1 3 → ¬ W m 452 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b2 (t := 1) (drops (r := 452) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c459 : W m 452 1 4 → ¬ W m 452 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b9 (t := 1) (drops (r := 452) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c460 : E m 2 2 3 → ¬ W m 452 3 3 → W m 452 2 2 → False :=
  fun a0 a1 a2 => G3 452 2 2 3 lt23 lt39 a0 a1 a2

theorem c461 : E m 2 2 4 → ¬ W m 452 3 4 → W m 452 2 2 → False :=
  fun a0 a1 a2 => G3 452 2 2 4 lt24 lt49 a0 a1 a2

theorem c462 : E m 2 2 4 → W m 452 3 4 → ¬ W m 452 2 2 → ¬ W m 452 2 4 → False :=
  fun a0 a1 a2 a3 => G5 452 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c463 : E m 2 3 4 → ¬ W m 452 3 4 → W m 452 2 3 → False :=
  fun a0 a1 a2 => G3 452 2 3 4 lt34 lt49 a0 a1 a2

theorem c464 : W m 452 2 3 → ¬ W m 452 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b2 (t := 2) (drops (r := 452) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c465 : W m 452 2 4 → ¬ W m 452 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b9 (t := 2) (drops (r := 452) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c466 : ¬ W m 452 2 4 → W m 452 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b3 (t := 2) (rises (r := 452) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c467 : E m 3 3 4 → W m 452 3 3 → False :=
  fun a0 a1 => G3 452 3 3 4 lt34 lt49 a0 (f34 h) a1

theorem c468 : E m 3 3 4 → W m 452 3 4 → False :=
  fun a0 a1 => G4 452 3 3 4 lt34 lt49 a0 (f34 h) a1

theorem c469 : W m 452 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b9 (t := 3) (drops (r := 452) (i := 4) (b := 5) (by decide) (by decide) a0 (f34 h)) a1

theorem c470 : E m 0 1 2 → W m 481 1 2 → False :=
  fun a0 a1 => G5 481 0 1 2 lt12 lt29 a0 a1 bitZero bitZero

theorem c471 : E m 0 1 3 → W m 481 1 3 → False :=
  fun a0 a1 => G5 481 0 1 3 lt13 lt39 a0 a1 bitZero bitZero

theorem c472 : E m 0 2 3 → W m 481 1 3 → False :=
  fun a0 a1 => G5 481 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c473 : E m 0 2 4 → W m 481 1 4 → False :=
  fun a0 a1 => G5 481 0 2 4 lt24 lt49 a0 a1 bitZero bitZero

theorem c474 : E m 0 3 4 → W m 481 1 4 → False :=
  fun a0 a1 => G5 481 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c475 : W m 481 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b25 (t := 0) (rises (r := 481) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c476 : W m 481 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b10 (t := 0) (rises (r := 481) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c477 : W m 481 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b21 (t := 0) (rises (r := 481) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c478 : E m 1 2 4 → W m 481 2 4 → ¬ W m 481 1 2 → ¬ W m 481 1 4 → False :=
  fun a0 a1 a2 a3 => G5 481 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c479 : E m 1 3 4 → W m 481 2 4 → ¬ W m 481 1 3 → ¬ W m 481 1 4 → False :=
  fun a0 a1 a2 a3 => G5 481 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c480 : ¬ W m 481 2 4 → W m 481 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b21 (t := 2) (rises (r := 481) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c481 : ¬ W m 481 3 4 → ¬ E m 3 0 4 → ¬ E m 3 1 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b21 (t := 3) (rises (r := 481) (i := 4) (b := 0) (by decide) (by decide) a0 (f35 h)) a1 a2 a3 a4

theorem c482 : E m 0 2 3 → W m 465 1 2 → False :=
  fun a0 a1 => G0 465 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c483 : E m 0 2 3 → W m 465 1 3 → False :=
  fun a0 a1 => G5 465 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c484 : W m 465 1 5 → ¬ E m 0 0 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b28 (t := 0) (rises (r := 465) (i := 5) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c485 : E m 1 2 5 → W m 465 2 5 → ¬ W m 465 1 2 → ¬ W m 465 1 5 → False :=
  fun a0 a1 a2 a3 => G5 465 1 2 5 lt25 lt59 a0 a1 a2 a3

theorem c486 : E m 1 3 4 → W m 465 2 3 → ¬ W m 465 1 3 → False :=
  fun a0 a1 a2 => G0 465 1 3 4 lt34 lt49 a0 a1 a2

theorem c487 : E m 2 3 5 → W m 465 3 5 → ¬ W m 465 2 3 → ¬ W m 465 2 5 → False :=
  fun a0 a1 a2 a3 => G5 465 2 3 5 lt35 lt59 a0 a1 a2 a3

theorem c488 : E m 3 4 5 → ¬ W m 465 3 5 → False :=
  fun a0 a1 => G1 465 3 4 5 lt45 lt59 a0 (f36 h) a1

theorem c489 : E m 0 2 4 → ¬ W m 212 1 2 → False :=
  fun a0 a1 => G2 212 0 2 4 lt24 lt49 a0 a1 rfl rfl

theorem c490 : E m 0 5 6 → ¬ W m 212 1 6 → False :=
  fun a0 a1 => G4 212 0 5 6 lt56 lt69 a0 a1 rfl

theorem c491 : E m 1 2 6 → ¬ W m 212 2 2 → W m 212 1 2 → W m 212 1 6 → False :=
  fun a0 a1 a2 a3 => G2 212 1 2 6 lt26 lt69 a0 a1 a2 a3

theorem c492 : E m 2 2 3 → ¬ W m 212 3 3 → W m 212 2 2 → False :=
  fun a0 a1 a2 => G3 212 2 2 3 lt23 lt39 a0 a1 a2

theorem c493 : E m 3 3 4 → W m 212 3 3 → False :=
  fun a0 a1 => G3 212 3 3 4 lt34 lt49 a0 (f37 h) a1

theorem c494 : E m 0 4 5 → ¬ W m 400 1 5 → False :=
  fun a0 a1 => G3 400 0 4 5 lt45 lt59 a0 a1 rfl

theorem c495 : E m 0 5 6 → W m 400 1 6 → False :=
  fun a0 a1 => G5 400 0 5 6 lt56 lt69 a0 a1 bitZero bitZero

theorem c496 : ¬ W m 400 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b12 (t := 0) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c497 : E m 1 4 5 → ¬ W m 400 2 5 → W m 400 1 4 → False :=
  fun a0 a1 a2 => G3 400 1 4 5 lt45 lt59 a0 a1 a2

theorem c498 : W m 400 1 4 → ¬ W m 400 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b12 (t := 1) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c499 : W m 400 1 5 → ¬ W m 400 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b15 (t := 1) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c500 : ¬ W m 400 1 6 → W m 400 2 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 => b29 (t := 1) (rises (r := 400) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c501 : E m 2 4 5 → ¬ W m 400 3 5 → W m 400 2 4 → False :=
  fun a0 a1 a2 => G3 400 2 4 5 lt45 lt59 a0 a1 a2

theorem c502 : W m 400 2 4 → ¬ W m 400 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b12 (t := 2) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c503 : W m 400 2 5 → ¬ W m 400 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b15 (t := 2) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c504 : ¬ W m 400 2 6 → W m 400 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 => b29 (t := 2) (rises (r := 400) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c505 : E m 3 4 5 → W m 400 3 4 → False :=
  fun a0 a1 => G3 400 3 4 5 lt45 lt59 a0 (f38 h) a1

theorem c506 : W m 400 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b15 (t := 3) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 (f38 h)) a1

theorem c507 : ¬ W m 400 3 6 → ¬ E m 3 4 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 a2 => b29 (t := 3) (rises (r := 400) (i := 6) (b := 4) (by decide) (by decide) a0 (f39 h)) a1 a2

theorem c508 : E m 0 4 5 → W m 478 1 4 → False :=
  fun a0 a1 => G1 478 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c509 : ¬ W m 478 1 4 → W m 478 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b17 (t := 1) (rises (r := 478) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c510 : E m 2 2 4 → W m 478 3 2 → ¬ W m 478 2 4 → False :=
  fun a0 a1 a2 => G1 478 2 2 4 lt24 lt49 a0 a1 a2

theorem c511 : ¬ W m 478 3 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b18 (t := 3) (rises (r := 478) (i := 2) (b := 1) (by decide) (by decide) a0 (f40 h)) a1

theorem c512 : ¬ W m 464 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b9 (t := 0) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c513 : W m 464 1 4 → ¬ W m 464 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b9 (t := 1) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c514 : W m 464 2 4 → ¬ W m 464 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b9 (t := 2) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c515 : W m 464 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b9 (t := 3) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 (f41 h)) a1

theorem c516 : E m 0 1 3 → W m 453 1 3 → False :=
  fun a0 a1 => G5 453 0 1 3 lt13 lt39 a0 a1 bitZero bitZero

theorem c517 : E m 0 2 5 → W m 453 1 2 → False :=
  fun a0 a1 => G1 453 0 2 5 lt25 lt59 a0 a1 bitZero

theorem c518 : E m 0 3 4 → W m 453 1 4 → False :=
  fun a0 a1 => G5 453 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c519 : E m 0 4 5 → W m 453 1 4 → False :=
  fun a0 a1 => G0 453 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c520 : E m 0 4 5 → W m 453 1 5 → False :=
  fun a0 a1 => G5 453 0 4 5 lt45 lt59 a0 a1 bitZero bitZero

theorem c521 : E m 1 2 4 → W m 453 2 4 → ¬ W m 453 1 2 → ¬ W m 453 1 4 → False :=
  fun a0 a1 a2 a3 => G5 453 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c522 : E m 1 2 5 → W m 453 2 2 → ¬ W m 453 1 5 → False :=
  fun a0 a1 a2 => G1 453 1 2 5 lt25 lt59 a0 a1 a2

theorem c523 : E m 1 3 4 → W m 453 2 4 → ¬ W m 453 1 3 → ¬ W m 453 1 4 → False :=
  fun a0 a1 a2 a3 => G5 453 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c524 : E m 2 2 4 → W m 453 3 4 → ¬ W m 453 2 2 → ¬ W m 453 2 4 → False :=
  fun a0 a1 a2 a3 => G5 453 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c525 : ¬ W m 453 2 4 → W m 453 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b21 (t := 2) (rises (r := 453) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c526 : E m 3 4 5 → ¬ W m 453 3 4 → False :=
  fun a0 a1 => G0 453 3 4 5 lt45 lt59 a0 (f42 h) a1

theorem c527 : E m 0 0 2 → ¬ W m 257 1 2 → False :=
  fun a0 a1 => G3 257 0 0 2 lt02 lt29 a0 a1 rfl

theorem c528 : E m 0 0 4 → ¬ W m 257 1 4 → False :=
  fun a0 a1 => G3 257 0 0 4 lt04 lt49 a0 a1 rfl

theorem c529 : E m 1 2 4 → ¬ W m 257 2 4 → W m 257 1 2 → False :=
  fun a0 a1 a2 => G3 257 1 2 4 lt24 lt49 a0 a1 a2

theorem c530 : E m 1 2 4 → ¬ W m 257 2 4 → W m 257 1 4 → False :=
  fun a0 a1 a2 => G4 257 1 2 4 lt24 lt49 a0 a1 a2

theorem c531 : E m 2 4 5 → ¬ W m 257 3 5 → W m 257 2 4 → False :=
  fun a0 a1 a2 => G3 257 2 4 5 lt45 lt59 a0 a1 a2

theorem c532 : E m 3 5 6 → W m 257 3 5 → False :=
  fun a0 a1 => G3 257 3 5 6 lt56 lt69 a0 (f43 h) a1

theorem c533 : E m 0 3 4 → W m 488 1 3 → False :=
  fun a0 a1 => G1 488 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c534 : ¬ W m 488 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b7 (t := 0) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c535 : W m 488 1 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b20 (t := 0) (rises (r := 488) (i := 4) (b := 3) (by decide) (by decide) bitZero a0) a1

theorem c536 : E m 1 3 4 → W m 488 2 3 → ¬ W m 488 1 4 → False :=
  fun a0 a1 a2 => G1 488 1 3 4 lt34 lt49 a0 a1 a2

theorem c537 : W m 488 1 3 → ¬ W m 488 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b7 (t := 1) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c538 : ¬ W m 488 1 3 → W m 488 2 3 → False :=
  fun a0 a1 => b30 (t := 1) (rises (r := 488) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c539 : W m 488 2 3 → ¬ W m 488 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b7 (t := 2) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c540 : W m 488 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b7 (t := 3) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 (f44 h)) a1

theorem c541 : ¬ W m 500 1 2 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b31 (t := 0) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) rfl a0) a1

theorem c542 : W m 500 1 2 → ¬ W m 500 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b31 (t := 1) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c543 : W m 500 2 2 → ¬ W m 500 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b31 (t := 2) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c544 : W m 500 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b31 (t := 3) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 (f45 h)) a1

theorem c545 : E m 0 2 3 → ¬ W m 484 1 3 → False :=
  fun a0 a1 => G3 484 0 2 3 lt23 lt39 a0 a1 rfl

theorem c546 : E m 0 2 4 → W m 484 1 2 → False :=
  fun a0 a1 => G1 484 0 2 4 lt24 lt49 a0 a1 bitZero

theorem c547 : E m 0 3 4 → W m 484 1 4 → False :=
  fun a0 a1 => G5 484 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c548 : ¬ W m 484 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b6 (t := 0) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c549 : W m 484 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b5 (t := 0) (rises (r := 484) (i := 3) (b := 2) (by decide) (by decide) bitZero a0) a1

theorem c550 : W m 484 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b3 (t := 0) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c551 : E m 1 2 3 → ¬ W m 484 2 3 → W m 484 1 2 → False :=
  fun a0 a1 a2 => G3 484 1 2 3 lt23 lt39 a0 a1 a2

theorem c552 : E m 1 2 3 → ¬ W m 484 2 3 → W m 484 1 3 → False :=
  fun a0 a1 a2 => G4 484 1 2 3 lt23 lt39 a0 a1 a2

theorem c553 : E m 1 2 3 → W m 484 2 3 → ¬ W m 484 1 2 → ¬ W m 484 1 3 → False :=
  fun a0 a1 a2 a3 => G5 484 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c554 : E m 1 3 4 → W m 484 2 3 → ¬ W m 484 1 3 → False :=
  fun a0 a1 a2 => G0 484 1 3 4 lt34 lt49 a0 a1 a2

theorem c555 : E m 1 3 4 → W m 484 2 4 → ¬ W m 484 1 3 → ¬ W m 484 1 4 → False :=
  fun a0 a1 a2 a3 => G5 484 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c556 : W m 484 1 2 → ¬ W m 484 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b6 (t := 1) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c557 : W m 484 1 3 → ¬ W m 484 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b7 (t := 1) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c558 : ¬ W m 484 1 4 → W m 484 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b3 (t := 1) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c559 : E m 2 2 3 → ¬ W m 484 3 3 → W m 484 2 2 → False :=
  fun a0 a1 a2 => G3 484 2 2 3 lt23 lt39 a0 a1 a2

theorem c560 : E m 2 3 4 → W m 484 3 4 → ¬ W m 484 2 3 → ¬ W m 484 2 4 → False :=
  fun a0 a1 a2 a3 => G5 484 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c561 : W m 484 2 2 → ¬ W m 484 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b6 (t := 2) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c562 : W m 484 2 3 → ¬ W m 484 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b7 (t := 2) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c563 : ¬ W m 484 2 4 → W m 484 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b3 (t := 2) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c564 : E m 3 2 3 → W m 484 3 2 → False :=
  fun a0 a1 => G3 484 3 2 3 lt23 lt39 a0 (f46 h) a1

theorem c565 : W m 484 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b7 (t := 3) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 (f46 h)) a1

theorem c566 : ¬ W m 484 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b3 (t := 3) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 (f47 h)) a1 a2

theorem c567 : E m 0 3 4 → W m 487 1 4 → False :=
  fun a0 a1 => G5 487 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c568 : W m 487 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b10 (t := 0) (rises (r := 487) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c569 : W m 487 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b21 (t := 0) (rises (r := 487) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c570 : E m 1 3 4 → W m 487 2 4 → ¬ W m 487 1 3 → ¬ W m 487 1 4 → False :=
  fun a0 a1 a2 a3 => G5 487 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c571 : ¬ W m 487 1 4 → W m 487 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b21 (t := 1) (rises (r := 487) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c572 : E m 2 2 4 → W m 487 3 2 → ¬ W m 487 2 4 → False :=
  fun a0 a1 a2 => G1 487 2 2 4 lt24 lt49 a0 a1 a2

theorem c573 : E m 2 3 4 → W m 487 3 3 → ¬ W m 487 2 4 → False :=
  fun a0 a1 a2 => G1 487 2 3 4 lt34 lt49 a0 a1 a2

theorem c574 : E m 3 2 3 → ¬ W m 487 3 2 → False :=
  fun a0 a1 => G0 487 3 2 3 lt23 lt39 a0 (f48 h) a1

theorem c575 : E m 3 2 3 → ¬ W m 487 3 3 → False :=
  fun a0 a1 => G1 487 3 2 3 lt23 lt39 a0 (f48 h) a1

theorem c576 : ¬ W m 416 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b15 (t := 0) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c577 : W m 416 1 5 → ¬ W m 416 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b15 (t := 1) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c578 : W m 416 2 5 → ¬ W m 416 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b15 (t := 2) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c579 : W m 416 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b15 (t := 3) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 (f49 h)) a1

theorem c580 : E m 0 2 3 → W m 454 1 2 → False :=
  fun a0 a1 => G1 454 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c581 : E m 0 4 5 → W m 454 1 4 → False :=
  fun a0 a1 => G0 454 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c582 : E m 0 4 5 → W m 454 1 5 → False :=
  fun a0 a1 => G5 454 0 4 5 lt45 lt59 a0 a1 bitZero bitZero

theorem c583 : E m 1 2 4 → W m 454 2 4 → ¬ W m 454 1 2 → ¬ W m 454 1 4 → False :=
  fun a0 a1 a2 a3 => G5 454 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c584 : E m 1 3 5 → W m 454 2 3 → ¬ W m 454 1 5 → False :=
  fun a0 a1 a2 => G1 454 1 3 5 lt35 lt59 a0 a1 a2

theorem c585 : E m 2 3 4 → W m 454 3 4 → ¬ W m 454 2 3 → ¬ W m 454 2 4 → False :=
  fun a0 a1 a2 a3 => G5 454 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c586 : ¬ W m 454 3 4 → ¬ E m 3 1 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 a3 => b17 (t := 3) (rises (r := 454) (i := 4) (b := 1) (by decide) (by decide) a0 (f50 h)) a1 a2 a3

theorem c587 : E m 0 2 3 → ¬ W m 148 1 3 → False :=
  fun a0 a1 => G3 148 0 2 3 lt23 lt39 a0 a1 rfl

theorem c588 : E m 0 2 4 → ¬ W m 148 1 2 → False :=
  fun a0 a1 => G2 148 0 2 4 lt24 lt49 a0 a1 rfl rfl

theorem c589 : E m 0 2 7 → ¬ W m 148 1 2 → False :=
  fun a0 a1 => G2 148 0 2 7 lt27 lt79 a0 a1 rfl rfl

theorem c590 : E m 0 3 4 → ¬ W m 148 1 4 → False :=
  fun a0 a1 => G4 148 0 3 4 lt34 lt49 a0 a1 rfl

theorem c591 : E m 0 4 5 → ¬ W m 148 1 5 → False :=
  fun a0 a1 => G3 148 0 4 5 lt45 lt59 a0 a1 rfl

theorem c592 : ¬ W m 148 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → ¬ E m 0 2 7 → ¬ E m 0 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b32 (t := 0) (drops (r := 148) (i := 2) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5 a6

theorem c593 : E m 1 2 3 → ¬ W m 148 2 3 → W m 148 1 2 → False :=
  fun a0 a1 a2 => G3 148 1 2 3 lt23 lt39 a0 a1 a2

theorem c594 : E m 1 2 4 → ¬ W m 148 2 2 → W m 148 1 2 → W m 148 1 4 → False :=
  fun a0 a1 a2 a3 => G2 148 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c595 : E m 1 2 4 → ¬ W m 148 2 4 → W m 148 1 2 → False :=
  fun a0 a1 a2 => G3 148 1 2 4 lt24 lt49 a0 a1 a2

theorem c596 : E m 1 3 4 → ¬ W m 148 2 4 → W m 148 1 4 → False :=
  fun a0 a1 a2 => G4 148 1 3 4 lt34 lt49 a0 a1 a2

theorem c597 : E m 1 3 5 → ¬ W m 148 2 3 → W m 148 1 3 → W m 148 1 5 → False :=
  fun a0 a1 a2 a3 => G2 148 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c598 : W m 148 1 4 → ¬ W m 148 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b27 (t := 1) (drops (r := 148) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c599 : E m 2 2 4 → ¬ W m 148 3 4 → W m 148 2 4 → False :=
  fun a0 a1 a2 => G4 148 2 2 4 lt24 lt49 a0 a1 a2

theorem c600 : E m 2 2 5 → ¬ W m 148 3 5 → W m 148 2 2 → False :=
  fun a0 a1 a2 => G3 148 2 2 5 lt25 lt59 a0 a1 a2

theorem c601 : E m 2 3 4 → ¬ W m 148 3 4 → W m 148 2 3 → False :=
  fun a0 a1 a2 => G3 148 2 3 4 lt34 lt49 a0 a1 a2

theorem c602 : E m 2 3 4 → ¬ W m 148 3 4 → W m 148 2 4 → False :=
  fun a0 a1 a2 => G4 148 2 3 4 lt34 lt49 a0 a1 a2

theorem c603 : E m 2 4 5 → ¬ W m 148 3 5 → W m 148 2 4 → False :=
  fun a0 a1 a2 => G3 148 2 4 5 lt45 lt59 a0 a1 a2

theorem c604 : E m 3 3 5 → W m 148 3 5 → False :=
  fun a0 a1 => G4 148 3 3 5 lt35 lt59 a0 (f51 h) a1

theorem c605 : E m 3 4 5 → W m 148 3 4 → False :=
  fun a0 a1 => G3 148 3 4 5 lt45 lt59 a0 (f51 h) a1

theorem c606 : E m 3 4 5 → W m 148 3 5 → False :=
  fun a0 a1 => G4 148 3 4 5 lt45 lt59 a0 (f51 h) a1

theorem c607 : E m 0 0 4 → ¬ W m 353 1 4 → False :=
  fun a0 a1 => G3 353 0 0 4 lt04 lt49 a0 a1 rfl

theorem c608 : E m 0 5 6 → ¬ W m 353 1 5 → False :=
  fun a0 a1 => G2 353 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c609 : E m 1 4 5 → ¬ W m 353 2 4 → W m 353 1 4 → W m 353 1 5 → False :=
  fun a0 a1 a2 a3 => G2 353 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c610 : E m 2 2 4 → ¬ W m 353 3 4 → W m 353 2 4 → False :=
  fun a0 a1 a2 => G4 353 2 2 4 lt24 lt49 a0 a1 a2

theorem c611 : E m 3 3 4 → W m 353 3 4 → False :=
  fun a0 a1 => G4 353 3 3 4 lt34 lt49 a0 (f52 h) a1

theorem c612 : E m 0 2 4 → W m 455 1 2 → False :=
  fun a0 a1 => G1 455 0 2 4 lt24 lt49 a0 a1 bitZero

theorem c613 : E m 0 2 5 → W m 455 1 2 → False :=
  fun a0 a1 => G1 455 0 2 5 lt25 lt59 a0 a1 bitZero

theorem c614 : E m 0 3 4 → W m 455 1 4 → False :=
  fun a0 a1 => G5 455 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c615 : E m 0 3 5 → W m 455 1 3 → False :=
  fun a0 a1 => G0 455 0 3 5 lt35 lt59 a0 a1 bitZero

theorem c616 : W m 455 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b21 (t := 0) (rises (r := 455) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c617 : E m 1 2 3 → W m 455 2 3 → ¬ W m 455 1 2 → ¬ W m 455 1 3 → False :=
  fun a0 a1 a2 a3 => G5 455 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c618 : E m 1 2 4 → W m 455 2 4 → ¬ W m 455 1 2 → ¬ W m 455 1 4 → False :=
  fun a0 a1 a2 a3 => G5 455 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c619 : ¬ W m 455 1 4 → W m 455 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b21 (t := 1) (rises (r := 455) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c620 : E m 2 4 5 → W m 455 3 4 → ¬ W m 455 2 4 → False :=
  fun a0 a1 a2 => G0 455 2 4 5 lt45 lt59 a0 a1 a2

theorem c621 : ¬ W m 455 2 3 → W m 455 3 3 → ¬ E m 2 0 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 2) (rises (r := 455) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c622 : E m 3 3 4 → ¬ W m 455 3 3 → False :=
  fun a0 a1 => G0 455 3 3 4 lt34 lt49 a0 (f53 h) a1

theorem c623 : E m 3 3 4 → ¬ W m 455 3 4 → False :=
  fun a0 a1 => G1 455 3 3 4 lt34 lt49 a0 (f53 h) a1

theorem c624 : E m 0 4 5 → ¬ W m 432 1 4 → False :=
  fun a0 a1 => G2 432 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c625 : E m 0 4 5 → ¬ W m 432 1 5 → False :=
  fun a0 a1 => G3 432 0 4 5 lt45 lt59 a0 a1 rfl

theorem c626 : ¬ W m 432 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b12 (t := 0) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c627 : ¬ W m 432 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b15 (t := 0) (drops (r := 432) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c628 : E m 1 4 5 → ¬ W m 432 2 4 → W m 432 1 4 → W m 432 1 5 → False :=
  fun a0 a1 a2 a3 => G2 432 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c629 : W m 432 1 4 → ¬ W m 432 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b12 (t := 1) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c630 : W m 432 1 5 → ¬ W m 432 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b15 (t := 1) (drops (r := 432) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c631 : E m 2 4 5 → ¬ W m 432 3 4 → W m 432 2 4 → W m 432 2 5 → False :=
  fun a0 a1 a2 a3 => G2 432 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c632 : W m 432 2 4 → ¬ W m 432 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b12 (t := 2) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c633 : W m 432 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b12 (t := 3) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 (f54 h)) a1 a2

theorem c634 : E m 0 2 3 → W m 437 1 2 → False :=
  fun a0 a1 => G1 437 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c635 : E m 0 4 6 → W m 437 1 4 → False :=
  fun a0 a1 => G1 437 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c636 : E m 1 2 4 → W m 437 2 4 → ¬ W m 437 1 2 → ¬ W m 437 1 4 → False :=
  fun a0 a1 a2 a3 => G5 437 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c637 : E m 2 4 5 → W m 437 3 4 → ¬ W m 437 2 4 → False :=
  fun a0 a1 a2 => G0 437 2 4 5 lt45 lt59 a0 a1 a2

theorem c638 : E m 3 3 4 → ¬ W m 437 3 4 → False :=
  fun a0 a1 => G1 437 3 3 4 lt34 lt49 a0 (f55 h) a1

theorem c639 : E m 0 3 4 → ¬ W m 456 1 4 → False :=
  fun a0 a1 => G3 456 0 3 4 lt34 lt49 a0 a1 rfl

theorem c640 : E m 0 4 5 → W m 456 1 5 → False :=
  fun a0 a1 => G5 456 0 4 5 lt45 lt59 a0 a1 bitZero bitZero

theorem c641 : ¬ W m 456 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → False :=
  fun a0 a1 a2 => b2 (t := 0) (drops (r := 456) (i := 3) (b := 5) (by decide) (by decide) rfl a0) a1 a2

theorem c642 : W m 456 1 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b20 (t := 0) (rises (r := 456) (i := 4) (b := 3) (by decide) (by decide) bitZero a0) a1

theorem c643 : W m 456 1 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 => b19 (t := 0) (rises (r := 456) (i := 5) (b := 3) (by decide) (by decide) bitZero a0) a1 a2

theorem c644 : E m 1 3 4 → ¬ W m 456 2 4 → W m 456 1 3 → False :=
  fun a0 a1 a2 => G3 456 1 3 4 lt34 lt49 a0 a1 a2

theorem c645 : W m 456 1 3 → ¬ W m 456 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b2 (t := 1) (drops (r := 456) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c646 : W m 456 1 4 → ¬ W m 456 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b9 (t := 1) (drops (r := 456) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c647 : ¬ W m 456 1 4 → W m 456 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b20 (t := 1) (rises (r := 456) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c648 : ¬ W m 456 1 5 → W m 456 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 => b19 (t := 1) (rises (r := 456) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c649 : E m 2 4 5 → W m 456 3 5 → ¬ W m 456 2 4 → ¬ W m 456 2 5 → False :=
  fun a0 a1 a2 a3 => G5 456 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c650 : W m 456 2 3 → ¬ W m 456 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b2 (t := 2) (drops (r := 456) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c651 : W m 456 2 4 → ¬ W m 456 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b9 (t := 2) (drops (r := 456) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c652 : ¬ W m 456 2 5 → W m 456 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b19 (t := 2) (rises (r := 456) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c653 : E m 3 3 4 → W m 456 3 3 → False :=
  fun a0 a1 => G3 456 3 3 4 lt34 lt49 a0 (f56 h) a1

theorem c654 : E m 3 3 4 → W m 456 3 4 → False :=
  fun a0 a1 => G4 456 3 3 4 lt34 lt49 a0 (f56 h) a1

theorem c655 : W m 456 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b9 (t := 3) (drops (r := 456) (i := 4) (b := 5) (by decide) (by decide) a0 (f56 h)) a1

theorem c656 : ¬ W m 456 3 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 => b19 (t := 3) (rises (r := 456) (i := 5) (b := 3) (by decide) (by decide) a0 (f57 h)) a1 a2

theorem c657 : E m 0 2 3 → ¬ W m 388 1 3 → False :=
  fun a0 a1 => G3 388 0 2 3 lt23 lt39 a0 a1 rfl

theorem c658 : E m 0 2 4 → ¬ W m 388 1 4 → False :=
  fun a0 a1 => G3 388 0 2 4 lt24 lt49 a0 a1 rfl

theorem c659 : E m 0 2 5 → ¬ W m 388 1 5 → False :=
  fun a0 a1 => G3 388 0 2 5 lt25 lt59 a0 a1 rfl

theorem c660 : ¬ W m 388 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → False :=
  fun a0 a1 a2 a3 a4 => b11 (t := 0) (drops (r := 388) (i := 2) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c661 : E m 1 2 3 → ¬ W m 388 2 3 → W m 388 1 2 → False :=
  fun a0 a1 a2 => G3 388 1 2 3 lt23 lt39 a0 a1 a2

theorem c662 : E m 1 2 4 → ¬ W m 388 2 4 → W m 388 1 2 → False :=
  fun a0 a1 a2 => G3 388 1 2 4 lt24 lt49 a0 a1 a2

theorem c663 : E m 1 3 4 → ¬ W m 388 2 4 → W m 388 1 3 → False :=
  fun a0 a1 a2 => G3 388 1 3 4 lt34 lt49 a0 a1 a2

theorem c664 : E m 1 3 4 → ¬ W m 388 2 4 → W m 388 1 4 → False :=
  fun a0 a1 a2 => G4 388 1 3 4 lt34 lt49 a0 a1 a2

theorem c665 : E m 1 4 5 → ¬ W m 388 2 5 → W m 388 1 4 → False :=
  fun a0 a1 a2 => G3 388 1 4 5 lt45 lt59 a0 a1 a2

theorem c666 : E m 1 4 5 → ¬ W m 388 2 5 → W m 388 1 5 → False :=
  fun a0 a1 a2 => G4 388 1 4 5 lt45 lt59 a0 a1 a2

theorem c667 : W m 388 1 4 → ¬ W m 388 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b12 (t := 1) (drops (r := 388) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c668 : E m 2 3 4 → ¬ W m 388 3 4 → W m 388 2 3 → False :=
  fun a0 a1 a2 => G3 388 2 3 4 lt34 lt49 a0 a1 a2

theorem c669 : E m 2 3 4 → ¬ W m 388 3 4 → W m 388 2 4 → False :=
  fun a0 a1 a2 => G4 388 2 3 4 lt34 lt49 a0 a1 a2

theorem c670 : E m 2 4 5 → ¬ W m 388 3 5 → W m 388 2 4 → False :=
  fun a0 a1 a2 => G3 388 2 4 5 lt45 lt59 a0 a1 a2

theorem c671 : E m 2 4 5 → ¬ W m 388 3 5 → W m 388 2 5 → False :=
  fun a0 a1 a2 => G4 388 2 4 5 lt45 lt59 a0 a1 a2

theorem c672 : W m 388 2 4 → ¬ W m 388 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b12 (t := 2) (drops (r := 388) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c673 : E m 3 4 5 → W m 388 3 4 → False :=
  fun a0 a1 => G3 388 3 4 5 lt45 lt59 a0 (f58 h) a1

theorem c674 : W m 388 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b15 (t := 3) (drops (r := 388) (i := 5) (b := 6) (by decide) (by decide) a0 (f58 h)) a1

theorem c675 : W m 388 1 4 → ¬ E m 1 4 6 → ¬ W m 388 2 4 → ¬ W m 388 2 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c667 h a0 a2 · a1)
    exact c665 h u0 a3 a0

theorem c676 : E m 1 4 5 → W m 492 2 4 → W m 476 2 4 → ¬ W m 388 2 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c39 h · a0)
    have u1 := (c43 h · a0)
    have u2 := (c665 h a0 a3 ·)
    have u3 := (c666 h a0 a3 ·)
    have u4 := yes (c130 h a0 a2 ·)
    have u5 := yes (c131 h a0 a2 ·)
    have u6 := yes (c151 h · a1 u0 u1)
    have u7 := (c658 h · u2)
    have u8 := (c659 h · u3)
    have u9 := (c128 h · u4)
    have u10 := yes (c145 h u6 u7 ·)
    have u11 := yes (c129 h u5 u8 · u9)
    exact c11 h u10 u11

theorem c677 : E m 1 3 5 → ¬ E m 0 2 3 → W m 501 2 3 → W m 502 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c28 h · a0)
    have u1 := (c30 h · a0)
    have u2 := (c32 h · a0)
    have u3 := yes (c186 h · a2 u0 u1 u2)
    have u4 := yes (c96 h · a3 u1 u2)
    have u5 := (c185 h · u3)
    exact c95 h u4 u5 a1

theorem c678 : E m 0 4 5 → ¬ W m 456 1 3 → False :=
  by
    intro a0 a1
    have u0 := (c18 h · a0)
    have u1 := (c22 h · a0)
    exact c641 h a1 u0 u1

theorem c679 : W m 404 2 2 → E m 3 3 4 → False :=
  by
    intro a0 a1
    have u0 := (c84 h · a1)
    have u1 := (c544 h · u0)
    have u2 := (c223 h a1 ·)
    have u3 := yes (c210 h · a0)
    have u4 := (c215 h · u2 a0)
    have u5 := (c189 h · u3)
    have u6 := (c543 h · u1 u4)
    have u7 := (c198 h · u5)
    have u8 := yes (c541 h · u5)
    have u9 := (c200 h · a0 u7)
    exact c542 h u8 u6 u9

theorem c680 : ¬ E m 2 2 3 → ¬ E m 1 2 3 → ¬ W m 488 2 3 → E m 3 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c84 h · a3)
    have u1 := (c544 h · u0)
    have u2 := yes (c158 h a3 ·)
    have u3 := (c543 h · u1 a0)
    have u4 := yes (c156 h · u2 a0)
    have u5 := (c542 h · u3 a1)
    have u6 := yes (c149 h · u4 a1)
    have u7 := yes (c541 h u5 ·)
    have u8 := (c141 h · u6)
    have u9 := (c5 h u7 ·)
    have u10 := yes (c534 h · u8)
    have u11 := (c145 h · u9 u8)
    have u12 := yes (c537 h u10 a2 ·)
    exact c146 h u12 u4 u11

theorem c681 : E m 1 4 6 → W m 492 2 4 → W m 489 2 4 → W m 488 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c538 h · a3)
    have u1 := (c533 h · u0)
    have u2 := (c535 h · u1)
    have u3 := (c536 h · a3 u2)
    have u4 := (c35 h · a0)
    have u5 := (c37 h · a0)
    have u6 := (c40 h · a0)
    have u7 := yes (c332 h · a2 u4 u5 u6 u3)
    have u8 := yes (c151 h · a1 u6 u3)
    have u9 := (c325 h · u7)
    exact c145 h u8 u9 u1

theorem c682 : E m 0 4 6 → ¬ E m 0 0 4 → ¬ W m 388 1 2 → E m 1 2 4 → ¬ E m 0 2 4 → W m 455 2 4 → ¬ E m 0 2 3 → ¬ E m 0 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c14 h · a0)
    have u1 := (c24 h · a0)
    have u2 := (c616 h · a1 u0 a4 a7)
    have u3 := yes (c618 h a3 a5 · u2)
    have u4 := yes (c660 h a2 a6 a4 · u1)
    exact c613 h u4 u3

theorem c683 : ¬ E m 3 5 6 → ¬ W m 388 1 2 → E m 1 2 4 → ¬ E m 0 2 4 → ¬ E m 1 4 6 → ¬ E m 1 4 5 → W m 456 2 5 → W m 455 2 4 → E m 2 4 5 → ¬ E m 2 5 6 → ¬ E m 0 2 3 → ¬ E m 0 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    have u0 := (c353 h · a0)
    have u1 := (c506 h · a0)
    have u2 := (c349 h a8 u0 ·)
    have u3 := (c503 h · u1 a9)
    have u4 := (c501 h a8 u1 ·)
    have u5 := (c498 h · u4 a5 a4)
    have u6 := (c346 h · u2 a5 a4)
    have u7 := (c340 h · u6)
    have u8 := (c682 h · u7 a1 a2 a3 a7 a10 a11)
    have u9 := yes (c496 h u5 · u8)
    have u10 := yes (c494 h u9 ·)
    have u11 := (c640 h u9 ·)
    have u12 := yes (c499 h u10 u3 ·)
    have u13 := yes (c648 h u11 a6 · a5)
    exact c52 h u13 u12

theorem c684 : E m 2 4 5 → ¬ E m 2 5 6 → ¬ E m 2 3 4 → ¬ W m 456 2 3 → ¬ W m 388 2 5 → ¬ E m 0 2 3 → ¬ W m 388 3 5 → W m 488 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := yes (c539 h a7 · a2)
    have u1 := yes (c540 h u0 ·)
    have u2 := (c90 h u1 ·)
    have u3 := (c85 h u1 ·)
    have u4 := yes (c656 h · u3 u2)
    have u5 := yes (c623 h u1 ·)
    have u6 := yes (c337 h u1 ·)
    have u7 := yes (c159 h u1 ·)
    have u8 := yes (c137 h u1 ·)
    have u9 := yes (c538 h · a7)
    have u10 := (c533 h · u9)
    have u11 := (c535 h · u10)
    have u12 := (c536 h · a7 u11)
    have u13 := (c642 h · u10)
    have u14 := (c647 h u13 · u12)
    have u15 := (c68 h · a0)
    have u16 := (c70 h · a0)
    have u17 := (c73 h · a0)
    have u18 := yes (c134 h a0 u8 ·)
    have u19 := (c670 h a0 a6 ·)
    have u20 := yes (c620 h a0 u5 ·)
    have u21 := yes (c649 h a0 u4 u14 ·)
    have u22 := yes (c335 h · u6 u15 u16 u17 a2)
    have u23 := yes (c157 h · u7 u17 a2)
    have u24 := (c676 h · u23 u18 a4)
    have u25 := (c681 h · u23 u22 a7)
    have u26 := (c675 h · u25 u19 a4)
    have u27 := (c658 h · u26)
    have u28 := (c145 h · u27 u10)
    have u29 := yes (c151 h u28 u23 · u12)
    have u30 := (c662 h u29 u19 ·)
    have u31 := yes (c683 h · u30 u29 u27 u25 u24 u21 u20 a0 a1 a5 u10)
    have u32 := (c442 h u31 ·)
    have u33 := (c439 h a0 u32 ·)
    have u34 := (c438 h a0 u32 ·)
    have u35 := (c430 h u29 u34 ·)
    have u36 := (c429 h · u35)
    have u37 := yes (c660 h u30 a5 u27 · u36)
    have u38 := (c20 h u37 ·)
    have u39 := yes (c428 h u37 ·)
    have u40 := yes (c641 h · u10 u38)
    have u41 := yes (c645 h u40 a3 u12 ·)
    exact c435 h u41 u33 u39

theorem c685 : ¬ E m 3 4 5 → ¬ E m 2 4 5 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → E m 1 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c39 h a4 ·)
    have u1 := (c469 h · a0)
    have u2 := (c515 h · a0)
    have u3 := (c465 h · u1 a1)
    have u4 := (c514 h · u2 a1)
    have u5 := (c453 h a4 u3 ·)
    have u6 := (c513 h · u4 u0)
    have u7 := yes (c449 h u5 a2 a3 ·)
    have u8 := yes (c512 h u6 ·)
    exact c21 h u7 u8

theorem c686 : ¬ E m 2 4 5 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → W m 488 2 3 → E m 1 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c27 h · a4)
    have u1 := yes (c541 h · a1)
    have u2 := yes (c542 h u1 · u0)
    have u3 := (c39 h a4 ·)
    have u4 := yes (c685 h · a0 a1 a2 a4)
    have u5 := (c90 h · u4)
    have u6 := yes (c275 h u4 ·)
    have u7 := (c317 h u4 ·)
    have u8 := (c605 h u4 ·)
    have u9 := (c540 h · u5)
    have u10 := yes (c539 h a3 u9 ·)
    have u11 := (c60 h · u10)
    have u12 := (c62 h · u10)
    have u13 := (c64 h · u10)
    have u14 := (c66 h u10 ·)
    have u15 := (c316 h u10 u7 ·)
    have u16 := (c602 h u10 u8 ·)
    have u17 := yes (c543 h u2 · u13)
    have u18 := yes (c274 h · u6 u14 a0)
    have u19 := (c310 h a4 u15 ·)
    have u20 := (c595 h a4 u16 ·)
    have u21 := yes (c544 h u17 ·)
    have u22 := (c305 h · u19)
    have u23 := (c589 h · u20)
    have u24 := yes (c98 h u21 ·)
    have u25 := yes (c188 h u21 ·)
    have u26 := yes (c97 h · u24 u12 u13)
    have u27 := yes (c187 h · u25 u11 u12 u13)
    have u28 := (c677 h · a1 u27 u26)
    have u29 := yes (c270 h · u18 u28 u3)
    have u30 := yes (c307 h u19 a1 a2 · u22 u23)
    have u31 := (c20 h u30 ·)
    have u32 := (c21 h u30 ·)
    exact c264 h u29 u31 u32

theorem c687 : W m 488 2 3 → W m 356 2 4 → W m 356 1 5 → ¬ E m 0 3 5 → E m 2 4 5 → ¬ E m 1 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c79 h · a4)
    have u1 := (c75 h · a4)
    have u2 := yes (c538 h · a0)
    have u3 := yes (c539 h a0 · u1)
    have u4 := (c533 h · u2)
    have u5 := yes (c540 h u3 ·)
    have u6 := yes (c641 h · u4 a3)
    have u7 := (c366 h u5 ·)
    have u8 := (c653 h u5 ·)
    have u9 := (c364 h a4 u7 a1 ·)
    have u10 := (c650 h · u8 u1 u0)
    have u11 := (c361 h · u9 a2)
    exact c645 h u6 u10 a5 u11

theorem c688 : E m 0 2 5 → E m 2 4 5 → E m 1 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c79 h · a1)
    have u1 := (c75 h · a1)
    have u2 := (c42 h a2 ·)
    have u3 := (c41 h a2 ·)
    have u4 := (c40 h a2 ·)
    have u5 := (c39 h a2 ·)
    have u6 := (c38 h a2 ·)
    have u7 := (c20 h a0 ·)
    have u8 := (c21 h a0 ·)
    have u9 := yes (c354 h a0 ·)
    have u10 := yes (c355 h a0 ·)
    have u11 := yes (c428 h a0 ·)
    have u12 := (c613 h a0 ·)
    have u13 := yes (c358 h a2 · u9)
    have u14 := (c687 h · u13 u10 u7 a1 u6)
    have u15 := (c537 h · u14 u6)
    have u16 := yes (c534 h u15 ·)
    have u17 := (c19 h u16 ·)
    have u18 := yes (c260 h u16 ·)
    have u19 := yes (c590 h u16 ·)
    have u20 := (c614 h u16 ·)
    have u21 := yes (c496 h · u8 u17)
    have u22 := yes (c598 h u19 · u5 u4 u3 u2)
    have u23 := (c618 h a2 · u12 u20)
    have u24 := yes (c498 h u21 · u5 u4)
    have u25 := yes (c603 h a1 · u22)
    have u26 := (c620 h a1 · u23)
    have u27 := yes (c501 h a1 · u24)
    have u28 := (c604 h · u25)
    have u29 := (c623 h · u26)
    have u30 := yes (c506 h u27 ·)
    have u31 := (c276 h · u29 u28)
    have u32 := (c442 h u30 ·)
    have u33 := (c272 h · u31 u1 u0)
    have u34 := (c439 h a1 u32 ·)
    have u35 := yes (c267 h u18 u33 u6 ·)
    exact c435 h u35 u34 u11

theorem c689 : E m 0 3 4 → E m 2 4 5 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → E m 1 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c688 h · a1 a4)
    have u1 := yes (c104 h · a2 a3 u0)
    have u2 := (c78 h · a1)
    have u3 := (c73 h · a1)
    have u4 := (c27 h · a4)
    have u5 := yes (c541 h · a2)
    have u6 := yes (c542 h u5 · u4)
    have u7 := (c42 h a4 ·)
    have u8 := (c41 h a4 ·)
    have u9 := (c40 h a4 ·)
    have u10 := (c39 h a4 ·)
    have u11 := (c18 h a0 ·)
    have u12 := (c19 h a0 ·)
    have u13 := yes (c101 h a0 ·)
    have u14 := yes (c194 h a0 ·)
    have u15 := yes (c590 h a0 ·)
    have u16 := yes (c496 h · u11 u12)
    have u17 := yes (c108 h a4 · u1 u13)
    have u18 := yes (c598 h u15 · u10 u9 u8 u7)
    have u19 := yes (c498 h u16 · u10 u9)
    have u20 := yes (c603 h a1 · u18)
    have u21 := yes (c501 h a1 · u19)
    have u22 := (c604 h · u20)
    have u23 := yes (c506 h u21 ·)
    have u24 := (c442 h u23 ·)
    have u25 := (c438 h a1 u24 ·)
    have u26 := (c430 h a4 u25 ·)
    have u27 := (c429 h · u26)
    have u28 := yes (c197 h · a2 a3 u0 u27)
    have u29 := yes (c202 h a4 · u28 u14)
    have u30 := (c679 h u29 ·)
    have u31 := (c126 h · u30 u22)
    have u32 := (c117 h · u31 u17)
    have u33 := yes (c543 h u6 · u32)
    have u34 := yes (c122 h u17 · u32 u3 u2)
    have u35 := yes (c544 h u33 ·)
    exact c123 h u35 u34

theorem c690 : W m 404 1 4 → ¬ W m 68 2 4 → E m 3 3 4 → E m 2 4 5 → E m 1 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c431 h a4 a1 ·)
    have u1 := (c427 h · u0)
    have u2 := (c430 h a4 a1 ·)
    have u3 := (c429 h · u2)
    have u4 := (c75 h · a3)
    have u5 := (c79 h · a3)
    have u6 := (c467 h a2 ·)
    have u7 := (c464 h · u6 u4 u5)
    have u8 := (c679 h · a2)
    have u9 := (c224 h a2 ·)
    have u10 := (c688 h · a3 a4)
    have u11 := (c40 h a4 ·)
    have u12 := (c39 h a4 ·)
    have u13 := (c38 h a4 ·)
    have u14 := yes (c212 h a0 · u12 u11)
    have u15 := (c202 h a4 u8 · a0)
    have u16 := (c218 h a3 u9 u14 ·)
    have u17 := yes (c197 h u15 · u1 u10 u3)
    have u18 := yes (c190 h u17 ·)
    have u19 := yes (c443 h u17 ·)
    have u20 := (c206 h · u16 u18)
    exact c458 h u19 u7 u13 u20

theorem c691 : E m 3 5 6 → ¬ E m 0 4 5 → W m 488 1 3 → E m 2 4 5 → E m 1 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c68 h · a3)
    have u1 := (c73 h · a3)
    have u2 := (c70 h · a3)
    have u3 := (c75 h · a3)
    have u4 := (c38 h a4 ·)
    have u5 := yes (c537 h a2 · u4)
    have u6 := yes (c539 h u5 · u3)
    have u7 := yes (c540 h u6 ·)
    have u8 := yes (c337 h u7 ·)
    have u9 := yes (c335 h · u8 u0 u2 u1 u3)
    have u10 := (c533 h · a2)
    have u11 := (c442 h a0 ·)
    have u12 := (c532 h a0 ·)
    have u13 := (c438 h a3 u11 ·)
    have u14 := (c531 h a3 u12 ·)
    have u15 := (c431 h a4 u13 ·)
    have u16 := (c529 h a4 u14 ·)
    have u17 := (c530 h a4 u14 ·)
    have u18 := (c427 h · u15)
    have u19 := (c527 h · u16)
    have u20 := (c528 h · u17)
    have u21 := (c690 h · u13 u7 a3 a4)
    have u22 := yes (c199 h u21 a1 ·)
    have u23 := (c14 h · u22)
    have u24 := (c328 h · u20 u23 u18 u10)
    have u25 := yes (c331 h a4 u9 · u24)
    have u26 := (c323 h · u25)
    exact c327 h u25 u19 u26

theorem c692 : ¬ E m 0 4 5 → W m 488 1 3 → E m 2 4 5 → E m 1 2 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c75 h · a2)
    have u1 := (c79 h · a2)
    have u2 := (c38 h a3 ·)
    have u3 := yes (c537 h a1 · u2)
    have u4 := yes (c539 h u3 · u0)
    have u5 := yes (c540 h u4 ·)
    have u6 := (c653 h u5 ·)
    have u7 := (c650 h · u6 u0 u1)
    have u8 := yes (c638 h u5 ·)
    have u9 := yes (c637 h a2 u8 ·)
    have u10 := (c81 h a2 ·)
    have u11 := (c40 h a3 ·)
    have u12 := (c39 h a3 ·)
    have u13 := (c691 h · a0 a1 a2 a3)
    have u14 := (c506 h · u13)
    have u15 := (c674 h · u13)
    have u16 := (c501 h a2 u14 ·)
    have u17 := (c671 h a2 u15 ·)
    have u18 := (c498 h · u16 u12 u11)
    have u19 := yes (c684 h a2 u10 u0 u7 u17 · u15 u3)
    have u20 := yes (c496 h u18 a0 ·)
    have u21 := (c634 h u19 ·)
    have u22 := (c635 h u20 ·)
    exact c636 h a3 u9 u21 u22

theorem c693 : W m 488 1 3 → E m 2 4 5 → E m 1 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c75 h · a1)
    have u1 := (c40 h a2 ·)
    have u2 := (c39 h a2 ·)
    have u3 := (c38 h a2 ·)
    have u4 := (c533 h · a0)
    have u5 := yes (c537 h a0 · u3)
    have u6 := (c642 h · u4)
    have u7 := yes (c539 h u5 · u0)
    have u8 := (c647 h u6 · u3)
    have u9 := yes (c540 h u7 ·)
    have u10 := (c85 h u9 ·)
    have u11 := (c90 h u9 ·)
    have u12 := (c91 h u9 ·)
    have u13 := yes (c656 h · u10 u11)
    have u14 := (c633 h · u11 u12)
    have u15 := yes (c649 h a1 u13 u8 ·)
    have u16 := yes (c692 h · a0 a1 a2)
    have u17 := yes (c624 h u16 ·)
    have u18 := yes (c625 h u16 ·)
    have u19 := (c640 h u16 ·)
    have u20 := yes (c629 h u17 · u2 u1)
    have u21 := yes (c648 h u19 u15 · u2)
    have u22 := (c631 h a1 u14 u20 ·)
    have u23 := (c52 h u21 ·)
    exact c630 h u18 u22 u23

theorem c694 : E m 2 4 5 → E m 1 2 4 → False :=
  by
    intro a0 a1
    have u0 := (c693 h · a0 a1)
    have u1 := yes (c534 h u0 ·)
    have u2 := (c9 h · u1)
    have u3 := (c15 h · u1)
    exact c689 h u1 a0 u2 u3 a1

theorem c695 : E m 0 3 4 → E m 1 2 4 → False :=
  by
    intro a0 a1
    have u0 := (c694 h · a1)
    have u1 := (c42 h a1 ·)
    have u2 := (c41 h a1 ·)
    have u3 := (c40 h a1 ·)
    have u4 := (c39 h a1 ·)
    have u5 := (c27 h · a1)
    have u6 := (c9 h · a0)
    have u7 := (c15 h · a0)
    have u8 := (c18 h a0 ·)
    have u9 := (c19 h a0 ·)
    have u10 := yes (c101 h a0 ·)
    have u11 := yes (c166 h a0 ·)
    have u12 := (c474 h a0 ·)
    have u13 := (c518 h a0 ·)
    have u14 := yes (c590 h a0 ·)
    have u15 := yes (c541 h · u6)
    have u16 := yes (c685 h · u0 u6 u7 a1)
    have u17 := yes (c496 h · u8 u9)
    have u18 := yes (c598 h u14 · u4 u3 u2 u1)
    have u19 := yes (c542 h u15 · u5)
    have u20 := (c86 h · u16)
    have u21 := (c87 h · u16)
    have u22 := (c89 h · u16)
    have u23 := (c90 h · u16)
    have u24 := (c92 h · u16)
    have u25 := (c505 h u16 ·)
    have u26 := yes (c526 h u16 ·)
    have u27 := (c605 h u16 ·)
    have u28 := (c606 h u16 ·)
    have u29 := yes (c498 h u17 · u4 u3)
    have u30 := (c602 h · u27 u18)
    have u31 := (c599 h · u27 u18)
    have u32 := yes (c481 h · u20 u21 u22 u23)
    have u33 := (c184 h · u23 u24)
    have u34 := yes (c502 h u29 u25 u0 ·)
    have u35 := (c69 h · u34)
    have u36 := (c71 h · u34)
    have u37 := yes (c525 h · u26 u35 u36 u31 u30)
    have u38 := yes (c480 h · u32 u35 u36 u31 u30)
    have u39 := yes (c521 h a1 u37 · u13)
    have u40 := yes (c478 h a1 u38 · u12)
    have u41 := (c517 h · u39)
    have u42 := (c470 h · u40)
    have u43 := yes (c168 h · u6 u7 u41)
    have u44 := yes (c104 h · u6 u7 u41)
    have u45 := yes (c475 h u40 · u42)
    have u46 := yes (c171 h a1 · u43 u11)
    have u47 := yes (c108 h a1 · u44 u10)
    have u48 := (c1 h u45 ·)
    have u49 := (c2 h u45 ·)
    have u50 := (c3 h u45 ·)
    have u51 := (c177 h · u33 u46)
    have u52 := yes (c592 h · u6 u7 u41 u48 u49 u50)
    have u53 := yes (c543 h u19 · u51)
    have u54 := yes (c594 h a1 · u52 u14)
    have u55 := yes (c544 h u53 ·)
    have u56 := (c600 h · u28 u54)
    have u57 := (c123 h u55 ·)
    exact c122 h u47 u57 u51 u31 u56

theorem c696 : E m 0 2 4 → E m 1 2 4 → False :=
  by
    intro a0 a1
    have u0 := (c38 h a1 ·)
    have u1 := (c695 h · a1)
    have u2 := yes (c534 h · u1)
    have u3 := yes (c537 h u2 · u0)
    have u4 := (c694 h · a1)
    have u5 := (c40 h a1 ·)
    have u6 := (c39 h a1 ·)
    have u7 := yes (c191 h a0 ·)
    have u8 := yes (c192 h a0 ·)
    have u9 := yes (c444 h a0 ·)
    have u10 := yes (c658 h a0 ·)
    have u11 := yes (c202 h a1 · u7 u8)
    have u12 := yes (c459 h u9 · u6)
    have u13 := yes (c667 h u10 · u6 u5)
    have u14 := (c679 h u11 ·)
    have u15 := yes (c465 h u12 · u4)
    have u16 := (c540 h · u14)
    have u17 := yes (c469 h u15 ·)
    have u18 := yes (c539 h u3 u16 ·)
    have u19 := (c673 h u17 ·)
    exact c669 h u18 u19 u13

theorem c697 : E m 3 4 5 → E m 2 3 4 → E m 1 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c694 h · a2)
    have u1 := (c38 h a2 ·)
    have u2 := (c695 h · a2)
    have u3 := yes (c534 h · u2)
    have u4 := yes (c537 h u3 · u1)
    have u5 := (c696 h · a2)
    have u6 := yes (c686 h u0 · u5 u4 a2)
    have u7 := yes (c420 h u6 ·)
    have u8 := yes (c421 h a2 · u7)
    have u9 := yes (c423 h a1 · u8)
    have u10 := (c425 h · u9)
    have u11 := (c76 h a1 ·)
    have u12 := yes (c99 h u6 ·)
    have u13 := yes (c109 h a2 · u12)
    have u14 := yes (c587 h u6 ·)
    have u15 := (c373 h u6 ·)
    have u16 := (c372 h u6 ·)
    have u17 := yes (c100 h u6 ·)
    have u18 := (c40 h a2 ·)
    have u19 := (c39 h a2 ·)
    have u20 := (c92 h · a0)
    have u21 := yes (c378 h a0 ·)
    have u22 := (c505 h a0 ·)
    have u23 := (c605 h a0 ·)
    have u24 := (c126 h · u10 u20)
    have u25 := (c502 h · u22 u0 u11)
    have u26 := (c601 h a1 u23 ·)
    have u27 := (c119 h a1 u24 · u13)
    have u28 := (c498 h · u25 u19 u18)
    have u29 := yes (c114 h u17 u27 u1 ·)
    have u30 := (c376 h u29 · u15)
    have u31 := (c597 h u29 u26 u14 ·)
    have u32 := yes (c377 h a1 u21 u30 ·)
    have u33 := (c591 h · u31)
    have u34 := yes (c375 h a2 u32 u16 ·)
    have u35 := yes (c496 h u28 u33 ·)
    exact c374 h u35 u34

theorem c698 : E m 2 3 4 → E m 1 2 4 → False :=
  by
    intro a0 a1
    have u0 := (c694 h · a1)
    have u1 := (c38 h a1 ·)
    have u2 := (c695 h · a1)
    have u3 := yes (c534 h · u2)
    have u4 := yes (c537 h u3 · u1)
    have u5 := (c696 h · a1)
    have u6 := yes (c686 h u0 · u5 u4 a1)
    have u7 := yes (c420 h u6 ·)
    have u8 := yes (c421 h a1 · u7)
    have u9 := (c580 h u6 ·)
    have u10 := yes (c443 h u6 ·)
    have u11 := yes (c190 h u6 ·)
    have u12 := (c39 h a1 ·)
    have u13 := yes (c423 h a0 · u8)
    have u14 := (c424 h · u13)
    have u15 := (c425 h · u13)
    have u16 := (c697 h · a0 a1)
    have u17 := (c469 h · u16)
    have u18 := (c515 h · u16)
    have u19 := (c463 h a0 u17 ·)
    have u20 := (c514 h · u18 u0)
    have u21 := yes (c458 h u10 u19 u1 ·)
    have u22 := (c513 h · u20 u12)
    have u23 := yes (c512 h u22 ·)
    have u24 := yes (c195 h u23 ·)
    have u25 := (c581 h u23 ·)
    have u26 := (c582 h u23 ·)
    have u27 := yes (c205 h u21 · u11 u24)
    have u28 := (c583 h a1 · u9 u25)
    have u29 := (c584 h u21 · u26)
    have u30 := yes (c216 h a0 · u27)
    have u31 := (c585 h a0 · u29 u28)
    have u32 := yes (c227 h u30 u16 ·)
    have u33 := yes (c586 h u31 · u14 u15)
    exact c88 h u33 u32

theorem c699 : E m 1 2 4 → False :=
  by
    intro a0
    have u0 := (c38 h a0 ·)
    have u1 := (c39 h a0 ·)
    have u2 := (c40 h a0 ·)
    have u3 := (c694 h · a0)
    have u4 := (c695 h · a0)
    have u5 := yes (c534 h · u4)
    have u6 := yes (c537 h u5 · u0)
    have u7 := (c696 h · a0)
    have u8 := yes (c686 h u3 · u7 u6 a0)
    have u9 := (c228 h u8 ·)
    have u10 := yes (c420 h u8 ·)
    have u11 := yes (c421 h a0 · u10)
    have u12 := (c698 h · a0)
    have u13 := yes (c539 h u6 · u12)
    have u14 := yes (c540 h u13 ·)
    have u15 := (c90 h u14 ·)
    have u16 := (c91 h u14 ·)
    have u17 := yes (c240 h u14 ·)
    have u18 := (c425 h u14 ·)
    have u19 := (c515 h · u15)
    have u20 := (c633 h · u15 u16)
    have u21 := (c422 h · u18 u11)
    have u22 := (c514 h · u19 u3)
    have u23 := (c513 h · u22 u1)
    have u24 := yes (c512 h u23 ·)
    have u25 := (c13 h · u24)
    have u26 := yes (c624 h u24 ·)
    have u27 := (c231 h · u25 u7 u4)
    have u28 := yes (c629 h u26 · u1 u2)
    have u29 := (c233 h a0 · u9 u27)
    have u30 := yes (c632 h u28 u20 u3 ·)
    have u31 := yes (c238 h u29 u17 · u21 u12)
    exact c71 h u31 u30

theorem c700 : E m 3 3 4 → ¬ E m 2 3 4 → ¬ E m 1 4 5 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c699 h ·)
    have u1 := (c90 h a0 ·)
    have u2 := (c91 h a0 ·)
    have u3 := yes (c137 h a0 ·)
    have u4 := (c245 h a0 ·)
    have u5 := (c468 h a0 ·)
    have u6 := (c654 h a0 ·)
    have u7 := (c515 h · u1)
    have u8 := (c633 h · u1 u2)
    have u9 := (c244 h · u4 a3)
    have u10 := (c465 h · u5 a3)
    have u11 := (c651 h · u6 a3)
    have u12 := (c514 h · u7 a3)
    have u13 := (c243 h · u9 a2)
    have u14 := (c459 h · u10 a2)
    have u15 := (c646 h · u11 a2)
    have u16 := (c513 h · u12 a2)
    have u17 := (c242 h · u13)
    have u18 := (c444 h · u14)
    have u19 := (c639 h · u15)
    have u20 := yes (c512 h u16 ·)
    have u21 := (c13 h · u20)
    have u22 := (c128 h u20 ·)
    have u23 := (c508 h u20 ·)
    have u24 := yes (c624 h u20 ·)
    have u25 := yes (c678 h u20 ·)
    have u26 := (c279 h · u17 u21 u18 u19)
    have u27 := (c644 h · u11 u25)
    have u28 := (c132 h u22 · u0 u27)
    have u29 := yes (c135 h u28 u3 · a1)
    have u30 := (c74 h u29 ·)
    have u31 := (c632 h · u8 a3 u30)
    have u32 := yes (c629 h u24 u31 a2 ·)
    have u33 := (c35 h · u32)
    have u34 := (c37 h · u32)
    have u35 := (c509 h u23 · u34 u0 u27)
    have u36 := (c281 h u26 · u33 u34 u0 u27)
    have u37 := (c510 h u29 · u35)
    have u38 := (c283 h u29 · u36)
    have u39 := yes (c511 h u37 ·)
    exact c284 h u39 u38

theorem c701 : ¬ E m 3 4 5 → W m 472 2 4 → ¬ E m 1 4 5 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c515 h · a0)
    have u1 := (c655 h · a0)
    have u2 := (c514 h · u0 a3)
    have u3 := (c651 h · u1 a3)
    have u4 := (c513 h · u2 a2)
    have u5 := yes (c512 h u4 ·)
    have u6 := (c261 h u5 ·)
    have u7 := yes (c678 h u5 ·)
    have u8 := yes (c269 h u6 a1 ·)
    exact c644 h u8 u3 u7

theorem c702 : ¬ W m 452 3 4 → W m 492 2 4 → E m 1 3 4 → ¬ W m 487 1 4 → ¬ W m 453 1 5 → ¬ W m 453 1 4 → ¬ W m 468 1 4 → ¬ E m 0 2 5 → ¬ E m 0 2 4 → W m 453 3 4 → ¬ W m 385 3 4 → W m 468 3 4 → ¬ E m 3 2 4 → ¬ E m 2 3 4 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
    have u0 := (c699 h ·)
    have u1 := (c31 h · a2)
    have u2 := (c465 h · a0 a14)
    have u3 := (c455 h a2 u2 ·)
    have u4 := (c443 h · u3)
    have u5 := (c169 h · u4)
    have u6 := yes (c143 h · u4 a8)
    have u7 := yes (c449 h · u4 a8 a7)
    have u8 := (c172 h a2 · u5 a6)
    have u9 := yes (c148 h u6 · u1 u0)
    have u10 := yes (c181 h u8 a11 · a13)
    have u11 := yes (c152 h u10 · u9 a1)
    have u12 := (c347 h u10 a10 ·)
    have u13 := (c461 h u10 a0 ·)
    have u14 := yes (c160 h u11 · a12)
    have u15 := (c344 h a2 u12 ·)
    have u16 := yes (c457 h u7 u13 u1 u0 ·)
    have u17 := yes (c574 h u14 ·)
    have u18 := (c339 h · u15)
    have u19 := (c522 h u16 · a4)
    have u20 := yes (c572 h u10 u17 ·)
    have u21 := yes (c524 h u10 a9 u19 ·)
    have u22 := yes (c570 h a2 u20 · a3)
    have u23 := yes (c523 h a2 u21 · a5)
    have u24 := yes (c568 h u22 u18 · u4)
    exact c516 h u24 u23

theorem c703 : ¬ W m 452 2 4 → W m 452 3 4 → ¬ W m 492 2 3 → W m 460 2 4 → E m 1 3 4 → ¬ W m 452 1 5 → ¬ E m 0 2 5 → ¬ E m 0 2 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c699 h ·)
    have u1 := (c31 h · a4)
    have u2 := (c455 h a4 a0 ·)
    have u3 := yes (c466 h a0 a1 · a8)
    have u4 := (c443 h · u2)
    have u5 := (c57 h · u3)
    have u6 := yes (c462 h u3 a1 · a0)
    have u7 := yes (c104 h · u4 a7 a6)
    have u8 := (c156 h a2 · u5)
    have u9 := (c454 h · u6 a5)
    have u10 := yes (c161 h u8 ·)
    have u11 := yes (c113 h u7 · u1 u0 u9)
    have u12 := (c123 h u10 ·)
    exact c118 h u3 u12 u11 a3

theorem c704 : E m 0 4 5 → W m 481 3 4 → ¬ W m 388 3 4 → W m 453 3 4 → ¬ W m 385 3 4 → ¬ W m 324 3 4 → W m 468 3 4 → ¬ E m 3 2 4 → W m 472 2 4 → ¬ E m 2 3 4 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have u0 := (c12 h · a0)
    have u1 := (c13 h · a0)
    have u2 := (c16 h · a0)
    have u3 := (c18 h · a0)
    have u4 := (c21 h · a0)
    have u5 := (c22 h · a0)
    have u6 := (c167 h a0 ·)
    have u7 := (c261 h a0 ·)
    have u8 := (c447 h a0 ·)
    have u9 := (c448 h a0 ·)
    have u10 := (c519 h a0 ·)
    have u11 := (c520 h a0 ·)
    have u12 := (c477 h · u0 u1 u2 u3)
    have u13 := (c569 h · u0 u1 u2 u3)
    have u14 := (c145 h · u2 u3)
    have u15 := yes (c144 h · u3)
    have u16 := yes (c105 h · u3 u5)
    have u17 := yes (c269 h u7 a8 ·)
    have u18 := yes (c111 h u17 · u16)
    have u19 := yes (c147 h u17 · u15)
    have u20 := (c146 h u17 · u14)
    have u21 := yes (c702 h · u19 u17 u13 u11 u10 u6 u4 u2 a3 a4 a6 a7 a9 a10)
    have u22 := yes (c703 h · u21 u20 u18 u17 u9 u4 u2 a9)
    have u23 := yes (c456 h u17 u22 · u8)
    have u24 := yes (c450 h u23 ·)
    have u25 := yes (c303 h u24 ·)
    have u26 := (c472 h u24 ·)
    have u27 := yes (c657 h u24 ·)
    have u28 := yes (c311 h u17 · u25)
    have u29 := (c479 h u17 · u26 u12)
    have u30 := yes (c663 h u17 · u27)
    have u31 := (c314 h · a5 u28)
    have u32 := yes (c672 h u30 a2 a10 ·)
    have u33 := (c69 h · u32)
    have u34 := (c71 h · u32)
    exact c480 h u29 a1 u33 u34 u31 a9

theorem c705 : W m 452 1 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → E m 1 3 4 → ¬ E m 0 4 5 → ¬ W m 472 3 3 → W m 465 3 5 → ¬ W m 289 3 5 → ¬ W m 385 3 5 → W m 460 3 5 → ¬ E m 2 3 4 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    have u0 := (c33 h a3 ·)
    have u1 := yes (c263 h · a4)
    have u2 := (c445 h · a0)
    have u3 := (c446 h · a0)
    have u4 := yes (c450 h a0 ·)
    have u5 := (c106 h · a1 u2)
    have u6 := yes (c262 h · u2 u3)
    have u7 := (c107 h · a2 u3 a4)
    have u8 := (c482 h u4 ·)
    have u9 := (c483 h u4 ·)
    have u10 := (c110 h a3 · u5)
    have u11 := yes (c265 h a3 · u6 u1)
    have u12 := (c486 h a3 · u9)
    have u13 := yes (c272 h u11 a5 a10 ·)
    have u14 := (c348 h u13 a8 ·)
    have u15 := (c418 h u13 a7 ·)
    have u16 := yes (c487 h u13 a6 u12 ·)
    have u17 := yes (c121 h u13 a9 u10 ·)
    have u18 := yes (c116 h u7 u17 · u0 a11)
    have u19 := (c343 h u18 u14 ·)
    have u20 := (c417 h u18 u15 ·)
    have u21 := yes (c485 h u18 u16 u8 ·)
    have u22 := (c341 h · u19)
    have u23 := (c416 h · u20)
    exact c484 h u21 u22 u23 a2 u3 a4

theorem c706 : E m 0 2 4 → E m 1 3 4 → ¬ E m 2 3 4 → ¬ E m 1 4 5 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c46 h a1 ·)
    have u1 := (c45 h a1 ·)
    have u2 := (c44 h a1 ·)
    have u3 := (c31 h · a1)
    have u4 := (c29 h · a1)
    have u5 := (c700 h · a2 a3 a4)
    have u6 := yes (c277 h · u5)
    have u7 := yes (c273 h · u6 a2)
    have u8 := yes (c701 h · u7 a3 a4)
    have u9 := (c86 h · u8)
    have u10 := (c89 h · u8)
    have u11 := (c87 h · u8)
    have u12 := yes (c481 h · u9 u11 u10 u5)
    have u13 := (c673 h u8 ·)
    have u14 := (c317 h u8 ·)
    have u15 := (c92 h · u8)
    have u16 := (c5 h · a0)
    have u17 := yes (c292 h a0 ·)
    have u18 := yes (c304 h a0 ·)
    have u19 := yes (c427 h a0 ·)
    have u20 := (c473 h a0 ·)
    have u21 := yes (c658 h a0 ·)
    have u22 := yes (c541 h · u16)
    have u23 := yes (c313 h u18 · a3 u2 u1)
    have u24 := yes (c437 h u19 · a3 u2 u1 u0)
    have u25 := yes (c667 h u21 · a3 u2)
    have u26 := yes (c542 h u22 · u3)
    have u27 := (c314 h · u14 u23)
    have u28 := yes (c672 h u25 u13 a4 ·)
    have u29 := (c69 h · u28)
    have u30 := (c71 h · u28)
    have u31 := yes (c440 h u28 · u24)
    have u32 := yes (c480 h · u12 u29 u30 u27 a2)
    have u33 := (c441 h · u31)
    have u34 := yes (c479 h a1 u32 · u20)
    have u35 := (c302 h · u5 u15 u33)
    have u36 := (c471 h · u34)
    have u37 := (c95 h · u36 u16)
    have u38 := yes (c476 h u34 · u36 u16)
    have u39 := (c96 h u37 · u4 u3)
    have u40 := yes (c290 h u38 ·)
    have u41 := yes (c295 h a1 · u40 u17)
    have u42 := (c298 h · u35 u41)
    have u43 := (c299 h · u35 u41)
    have u44 := yes (c543 h u26 · u43)
    have u45 := (c97 h u39 · u42 u43)
    have u46 := yes (c544 h u44 ·)
    exact c98 h u46 u45

theorem c707 : ¬ E m 0 2 3 → E m 1 3 4 → ¬ E m 2 3 4 → ¬ E m 1 4 5 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c699 h ·)
    have u1 := (c706 h · a1 a2 a3 a4)
    have u2 := (c44 h a1 ·)
    have u3 := (c31 h · a1)
    have u4 := (c700 h · a2 a3 a4)
    have u5 := yes (c277 h · u4)
    have u6 := yes (c273 h · u5 a2)
    have u7 := yes (c701 h · u6 a3 a4)
    have u8 := (c89 h · u7)
    have u9 := yes (c183 h u7 ·)
    have u10 := (c317 h u7 ·)
    have u11 := (c351 h u7 ·)
    have u12 := yes (c526 h u7 ·)
    have u13 := (c673 h u7 ·)
    have u14 := (c86 h · u7)
    have u15 := (c87 h · u7)
    have u16 := yes (c481 h · u14 u15 u8 u4)
    have u17 := (c704 h · u16 u13 u12 u11 u10 u9 u8 u6 a2 a4)
    have u18 := (c605 h u7 ·)
    have u19 := (c505 h u7 ·)
    have u20 := (c565 h · u4)
    have u21 := yes (c541 h · a0)
    have u22 := yes (c548 h · a0 u1)
    have u23 := yes (c542 h u21 · u3)
    have u24 := yes (c556 h u22 · u3 u0)
    have u25 := (c559 h · u20 u24)
    have u26 := yes (c543 h u23 · u25)
    have u27 := yes (c544 h u26 ·)
    have u28 := yes (c258 h u27 ·)
    have u29 := (c289 h u27 ·)
    have u30 := (c564 h u27 ·)
    have u31 := yes (c574 h u27 ·)
    have u32 := yes (c561 h u24 u30 u25 ·)
    have u33 := yes (c572 h u32 u31 ·)
    have u34 := (c74 h u32 ·)
    have u35 := (c347 h u32 u11 ·)
    have u36 := (c599 h u32 u18 ·)
    have u37 := (c502 h · u19 a4 u34)
    have u38 := (c344 h a1 u35 ·)
    have u39 := (c345 h a1 u35 ·)
    have u40 := (c596 h a1 u36 ·)
    have u41 := (c498 h · u37 a3 u2)
    have u42 := (c339 h · u38)
    have u43 := (c340 h · u39)
    have u44 := (c590 h · u40)
    have u45 := yes (c496 h u41 u17 ·)
    have u46 := (c14 h · u45)
    have u47 := yes (c286 h u45 ·)
    have u48 := (c569 h · u43 u46 u1 u44)
    have u49 := (c248 h · u46 u1 u44)
    have u50 := yes (c570 h a1 u33 · u48)
    have u51 := (c251 h a1 · u49)
    have u52 := yes (c568 h u50 u42 · a0)
    have u53 := yes (c257 h u51 u28 · u25)
    have u54 := yes (c285 h u52 ·)
    have u55 := (c288 h u53 u29 ·)
    exact c287 h a1 u55 u54 u47

theorem c708 : E m 1 3 4 → ¬ E m 2 3 4 → ¬ E m 1 4 5 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c700 h · a1 a2 a3)
    have u1 := yes (c277 h · u0)
    have u2 := yes (c273 h · u1 a1)
    have u3 := yes (c701 h · u2 a2 a3)
    have u4 := (c89 h · u3)
    have u5 := yes (c183 h u3 ·)
    have u6 := (c317 h u3 ·)
    have u7 := (c351 h u3 ·)
    have u8 := yes (c526 h u3 ·)
    have u9 := (c673 h u3 ·)
    have u10 := (c86 h · u3)
    have u11 := (c87 h · u3)
    have u12 := yes (c481 h · u10 u11 u4 u0)
    have u13 := (c704 h · u12 u9 u8 u7 u6 u5 u4 u2 a1 a3)
    have u14 := (c92 h · u3)
    have u15 := (c276 h · u0 u14)
    have u16 := yes (c488 h u3 ·)
    have u17 := (c419 h u3 ·)
    have u18 := (c352 h u3 ·)
    have u19 := yes (c125 h u3 ·)
    have u20 := (c706 h · a0 a1 a2 a3)
    have u21 := yes (c707 h · a0 a1 a2 a3)
    have u22 := (c6 h u21 ·)
    have u23 := yes (c443 h u21 ·)
    exact c705 h u23 u20 u22 a0 u13 u15 u16 u17 u18 u19 a1 a2

theorem c709 : ¬ E m 2 3 4 → ¬ E m 1 4 5 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c699 h ·)
    have u1 := (c700 h · a0 a1 a2)
    have u2 := yes (c277 h · u1)
    have u3 := (c540 h · u1)
    have u4 := (c565 h · u1)
    have u5 := yes (c273 h · u2 a0)
    have u6 := (c539 h · u3 a0)
    have u7 := (c562 h · u4 a0)
    have u8 := yes (c701 h · u5 a1 a2)
    have u9 := (c86 h · u8)
    have u10 := (c87 h · u8)
    have u11 := (c89 h · u8)
    have u12 := yes (c183 h u8 ·)
    have u13 := (c317 h u8 ·)
    have u14 := (c351 h u8 ·)
    have u15 := (c505 h u8 ·)
    have u16 := yes (c526 h u8 ·)
    have u17 := (c673 h u8 ·)
    have u18 := yes (c481 h · u9 u10 u11 u1)
    have u19 := yes (c566 h · u11 u1)
    have u20 := (c704 h · u18 u17 u16 u14 u13 u12 u11 u5 a0 a2)
    have u21 := (c708 h · a0 a1 a2)
    have u22 := (c537 h · u6 u21)
    have u23 := (c557 h · u7 u21)
    have u24 := yes (c534 h u22 ·)
    have u25 := (c545 h · u23)
    have u26 := (c15 h · u24)
    have u27 := (c19 h u24 ·)
    have u28 := yes (c142 h u24 ·)
    have u29 := (c547 h u24 ·)
    have u30 := (c567 h u24 ·)
    have u31 := yes (c143 h · u25 u26)
    have u32 := yes (c548 h · u25 u26)
    have u33 := yes (c496 h · u20 u27)
    have u34 := yes (c150 h u28 ·)
    have u35 := (c558 h u29 · u0 u21)
    have u36 := (c551 h · u7 u32)
    have u37 := yes (c563 h u35 u19 · a0)
    have u38 := yes (c148 h u31 · u36 u0)
    have u39 := (c74 h u37 ·)
    have u40 := yes (c152 h u37 · u38 u34)
    have u41 := (c502 h · u15 a2 u39)
    have u42 := yes (c160 h u40 · u11)
    have u43 := yes (c498 h u33 u41 a1 ·)
    have u44 := yes (c574 h u42 ·)
    have u45 := (c35 h · u43)
    have u46 := (c37 h · u43)
    have u47 := yes (c572 h u37 u44 ·)
    exact c571 h u30 u47 u45 u46 u0 u21

theorem c710 : E m 3 2 3 → ¬ E m 0 2 3 → ¬ W m 472 2 3 → ¬ W m 388 2 3 → ¬ W m 324 2 3 → ¬ E m 0 2 4 → ¬ E m 1 3 4 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c699 h ·)
    have u1 := yes (c548 h · a1 a5)
    have u2 := (c72 h · a7)
    have u3 := (c64 h · a7)
    have u4 := (c62 h · a7)
    have u5 := (c60 h · a7)
    have u6 := yes (c98 h a0 ·)
    have u7 := yes (c188 h a0 ·)
    have u8 := (c564 h a0 ·)
    have u9 := yes (c97 h · u6 u4 u3)
    have u10 := yes (c187 h · u7 u5 u4 u3)
    have u11 := (c561 h · u8 u3 u2)
    have u12 := (c677 h · a1 u10 u9)
    have u13 := yes (c556 h u1 u11 · u0)
    have u14 := (c267 h · a2 a6 u12)
    have u15 := (c309 h u13 a4 ·)
    have u16 := (c661 h u13 a3 ·)
    have u17 := (c260 h · u14)
    have u18 := yes (c262 h u14 u17 ·)
    have u19 := (c305 h · u15)
    have u20 := yes (c660 h u16 a1 a5 · u19)
    exact c20 h u20 u18

theorem c711 : ¬ E m 0 2 3 → ¬ W m 472 2 3 → ¬ W m 388 2 3 → ¬ W m 324 2 3 → ¬ E m 3 2 4 → ¬ E m 0 2 4 → ¬ E m 1 3 4 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c699 h ·)
    have u1 := (c72 h · a7)
    have u2 := (c64 h · a7)
    have u3 := yes (c143 h · a0 a5)
    have u4 := (c710 h · a0 a1 a2 a3 a5 a6 a7)
    have u5 := (c160 h · u4 a4)
    have u6 := yes (c161 h · u4)
    have u7 := (c155 h · u5 u2 u1)
    have u8 := yes (c154 h a7 u6 ·)
    have u9 := yes (c148 h u3 u7 · u0)
    have u10 := yes (c151 h · u8 u0 a6)
    have u11 := (c32 h u9 ·)
    have u12 := yes (c145 h u10 a5 ·)
    have u13 := (c267 h · a1 a6 u11)
    exact c260 h u12 u13

theorem c712 : ¬ E m 0 4 5 → ¬ E m 0 2 4 → ¬ E m 1 3 4 → ¬ E m 1 4 5 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c699 h ·)
    have u1 := yes (c709 h · a3 a4)
    have u2 := yes (c170 h · a0)
    have u3 := yes (c263 h · a0)
    have u4 := yes (c176 h u2 · a3)
    have u5 := yes (c268 h u3 · a3)
    have u6 := yes (c701 h · u5 a3 a4)
    have u7 := (c89 h · u6)
    have u8 := (c90 h · u6)
    have u9 := (c92 h · u6)
    have u10 := yes (c124 h u6 ·)
    have u11 := (c317 h u6 ·)
    have u12 := (c673 h u6 ·)
    have u13 := (c184 h · u8 u9)
    have u14 := (c276 h · u8 u9)
    have u15 := (c315 h u1 u11 ·)
    have u16 := (c668 h u1 u12 ·)
    have u17 := (c179 h u1 u13 · u4)
    have u18 := (c271 h u1 u14 · u5)
    have u19 := yes (c711 h · u18 u16 u15 u7 a1 a2 u1)
    have u20 := (c6 h u19 ·)
    have u21 := (c9 h u19 ·)
    have u22 := (c10 h u19 ·)
    have u23 := yes (c162 h u19 ·)
    have u24 := (c107 h · u20 u22 a0)
    have u25 := (c106 h · a1 u21)
    have u26 := yes (c175 h u23 u17 a2 ·)
    have u27 := (c115 h u25 · u0 a2)
    have u28 := (c112 h u26 · u24)
    exact c120 h u1 u10 u28 u27

theorem c713 : ¬ E m 0 2 4 → ¬ E m 1 3 4 → ¬ E m 1 4 5 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c699 h ·)
    have u1 := yes (c709 h · a2 a3)
    have u2 := (c76 h u1 ·)
    have u3 := (c66 h u1 ·)
    have u4 := yes (c712 h · a0 a1 a2 a3)
    have u5 := (c12 h · u4)
    have u6 := (c13 h · u4)
    have u7 := (c18 h · u4)
    have u8 := (c102 h u4 ·)
    have u9 := (c103 h u4 ·)
    have u10 := (c128 h u4 ·)
    have u11 := (c640 h u4 ·)
    have u12 := (c381 h · u5 u6 a0 u7)
    have u13 := (c248 h · u6 a0 u7)
    have u14 := (c115 h u8 · u0 a1)
    have u15 := (c132 h u10 · u0 a1)
    have u16 := (c133 h u1 · u15)
    have u17 := (c136 h · u16)
    have u18 := (c138 h · u16)
    have u19 := yes (c139 h u16 ·)
    have u20 := (c83 h u19 ·)
    have u21 := yes (c258 h u19 ·)
    have u22 := yes (c385 h u19 ·)
    have u23 := yes (c127 h · u20 u17)
    have u24 := yes (c255 h u1 u21 ·)
    have u25 := yes (c384 h u1 u22 ·)
    have u26 := yes (c120 h u1 u23 · u14)
    have u27 := yes (c252 h u13 u24 · u0 a1)
    have u28 := (c112 h · u26 u9)
    have u29 := yes (c382 h u27 u25 · u12)
    have u30 := (c648 h u11 · u28 a2)
    have u31 := yes (c380 h u29 ·)
    have u32 := (c652 h u30 · u3 a3)
    have u33 := yes (c338 h u31 ·)
    have u34 := yes (c656 h u32 u18 ·)
    have u35 := yes (c342 h u27 · u33)
    have u36 := (c351 h u34 ·)
    exact c350 h u35 u36 a3 u2

theorem c714 : E m 0 2 4 → ¬ E m 1 4 5 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c709 h · a1 a2)
    have u1 := (c76 h u0 ·)
    have u2 := (c16 h a0 ·)
    have u3 := (c17 h a0 ·)
    have u4 := yes (c304 h a0 ·)
    have u5 := (c318 h a0 ·)
    have u6 := yes (c263 h · u2)
    have u7 := yes (c496 h · u2 u3)
    have u8 := yes (c268 h u6 · a1)
    have u9 := yes (c701 h · u8 a1 a2)
    have u10 := (c93 h u9 ·)
    have u11 := (c317 h u9 ·)
    have u12 := yes (c322 h u9 ·)
    have u13 := (c505 h u9 ·)
    have u14 := (c579 h · u10)
    have u15 := (c316 h u0 u11 ·)
    have u16 := (c502 h · u13 a2 u1)
    have u17 := yes (c498 h u7 u16 a1 ·)
    have u18 := (c56 h u17 ·)
    have u19 := (c312 h u17 u15 u4 ·)
    have u20 := (c306 h · u19)
    have u21 := yes (c308 h u19 ·)
    have u22 := yes (c576 h · u20)
    have u23 := (c319 h u21 ·)
    have u24 := yes (c577 h u22 · u18)
    have u25 := (c320 h u17 · u5 u23)
    have u26 := yes (c578 h u24 u14 ·)
    exact c321 h u26 u12 u25

theorem c715 : E m 3 4 5 → E m 1 3 4 → ¬ E m 0 2 4 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c89 h · a0)
    have u1 := (c90 h · a0)
    have u2 := (c317 h a0 ·)
    have u3 := (c605 h a0 ·)
    have u4 := yes (c566 h · u0 u1)
    have u5 := (c316 h a3 u2 ·)
    have u6 := (c602 h a3 u3 ·)
    have u7 := (c311 h a1 u5 ·)
    have u8 := (c596 h a1 u6 ·)
    have u9 := (c303 h · u7)
    have u10 := (c590 h · u8)
    have u11 := (c549 h · u9)
    have u12 := (c550 h · a2 u10)
    have u13 := (c554 h a1 · u11)
    have u14 := (c555 h a1 · u11 u12)
    exact c560 h a3 u4 u13 u14

theorem c716 : ¬ E m 1 4 5 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1
    have u0 := yes (c709 h · a0 a1)
    have u1 := (c714 h · a0 a1)
    have u2 := yes (c713 h u1 · a0 a1)
    have u3 := (c715 h · u2 u1 u0)
    have u4 := (c655 h · u3)
    have u5 := (c701 h u3 · a0 a1)
    have u6 := (c651 h · u4 a1)
    have u7 := (c268 h · u5 a0)
    have u8 := (c644 h u2 u6 ·)
    have u9 := yes (c263 h u7 ·)
    exact c678 h u9 u8

theorem c717 : E m 0 3 4 → E m 2 3 4 → E m 1 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c699 h ·)
    have u1 := (c43 h · a2)
    have u2 := (c36 h · a2)
    have u3 := (c34 h · a2)
    have u4 := (c141 h a0 ·)
    have u5 := (c229 h a0 ·)
    have u6 := (c230 h a0 ·)
    have u7 := (c247 h a0 ·)
    have u8 := (c567 h a0 ·)
    have u9 := (c234 h u6 · u2 u0 u1)
    have u10 := (c571 h u8 · u3 u2 u0 u1)
    have u11 := (c237 h a1 · u9)
    have u12 := (c573 h a1 · u10)
    have u13 := (c575 h · u12)
    have u14 := yes (c161 h · u13)
    have u15 := yes (c241 h u11 · u13)
    have u16 := yes (c153 h a1 u14 ·)
    have u17 := (c82 h · u15)
    have u18 := yes (c239 h u15 · u11)
    have u19 := yes (c149 h u4 u16 ·)
    have u20 := yes (c259 h · u17)
    have u21 := (c232 h u19 · u5)
    have u22 := (c250 h u19 · u7)
    have u23 := (c235 h · u18 u21)
    exact c256 h u22 u20 u23

theorem c718 : E m 2 3 4 → ¬ E m 0 2 4 → E m 1 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c699 h ·)
    have u1 := (c43 h · a2)
    have u2 := (c36 h · a2)
    have u3 := (c34 h · a2)
    have u4 := (c717 h · a0 a2)
    have u5 := (c145 h · a1 u4)
    have u6 := (c151 h u5 · u0 u1)
    have u7 := (c154 h a0 · u6)
    have u8 := yes (c161 h u7 ·)
    have u9 := yes (c258 h u8 ·)
    have u10 := yes (c385 h u8 ·)
    have u11 := yes (c255 h a0 u9 ·)
    have u12 := yes (c384 h a0 u10 ·)
    have u13 := yes (c252 h · u11 u2 u0 u1)
    have u14 := yes (c383 h · u12 u3 u2 u0 u1)
    have u15 := yes (c248 h u13 · a1 u4)
    exact c379 h u15 u14

theorem c719 : E m 0 1 4 → ¬ W m 432 2 4 → ¬ E m 0 3 4 → ¬ E m 0 2 4 → E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c699 h ·)
    have u1 := (c718 h · a3 a4)
    have u2 := (c43 h · a4)
    have u3 := (c145 h · a3 a2)
    have u4 := (c151 h u3 · u0 u2)
    have u5 := yes (c534 h · a2)
    have u6 := yes (c537 h u5 · u2)
    have u7 := yes (c539 h u6 · u1)
    have u8 := yes (c540 h u7 ·)
    have u9 := yes (c159 h u8 ·)
    have u10 := yes (c157 h u4 u9 · u1)
    have u11 := (c74 h u10 ·)
    have u12 := (c59 h u10 ·)
    have u13 := (c414 h u8 ·)
    have u14 := (c409 h u10 u13 ·)
    have u15 := (c371 h u8 ·)
    have u16 := (c370 h u10 u15 ·)
    have u17 := (c653 h u8 ·)
    have u18 := (c223 h u8 ·)
    have u19 := (c91 h u8 ·)
    have u20 := (c53 h a4 ·)
    have u21 := (c51 h · a4)
    have u22 := (c47 h a4 ·)
    have u23 := (c13 h a0 ·)
    have u24 := (c14 h a0 ·)
    have u25 := (c291 h a0 ·)
    have u26 := yes (c367 h a0 ·)
    have u27 := yes (c626 h · u23 u24)
    have u28 := yes (c199 h · u23 u24)
    have u29 := (c369 h a4 u16 u26 ·)
    have u30 := (c628 h a4 a1 u27 ·)
    have u31 := yes (c208 h a4 · u28)
    have u32 := (c368 h · u29)
    have u33 := yes (c627 h u30 ·)
    have u34 := (c23 h · u33)
    have u35 := (c25 h · u33)
    have u36 := (c196 h u33 ·)
    have u37 := (c293 h u33 ·)
    have u38 := (c294 h u33 ·)
    have u39 := yes (c398 h u33 ·)
    have u40 := (c495 h u33 ·)
    have u41 := yes (c641 h · a2 u34)
    have u42 := (c297 h a4 · u25 u37)
    have u43 := (c500 h u40 · u22 u20)
    have u44 := yes (c645 h u41 · u2 u21)
    have u45 := yes (c650 h u44 u17 u1 ·)
    have u46 := (c67 h u45 ·)
    have u47 := (c80 h u45 ·)
    have u48 := (c217 h u45 u18 · u31)
    have u49 := (c504 h u43 · u11 u47)
    have u50 := yes (c507 h u49 u19 ·)
    have u51 := yes (c226 h u50 ·)
    have u52 := yes (c301 h u50 ·)
    have u53 := yes (c222 h · u51 u12 u46 u11 u47)
    have u54 := yes (c300 h u45 u52 · u42)
    have u55 := (c296 h · u54 u38)
    have u56 := yes (c214 h u36 u53 · u55 u22 u20)
    have u57 := (c211 h · u48 u2 u21 u55)
    have u58 := (c404 h u56 u14 · u39)
    have u59 := (c190 h · u57)
    exact c399 h u58 u59 a3 u32 u35

theorem c720 : ¬ E m 0 3 4 → ¬ E m 0 2 4 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c699 h ·)
    have u1 := yes (c716 h · a2)
    have u2 := (c718 h · a1 u1)
    have u3 := (c43 h · u1)
    have u4 := (c36 h · u1)
    have u5 := (c34 h · u1)
    have u6 := yes (c534 h · a0)
    have u7 := (c145 h · a1 a0)
    have u8 := yes (c537 h u6 · u3)
    have u9 := (c151 h u7 · u0 u3)
    have u10 := yes (c539 h u8 · u2)
    have u11 := yes (c540 h u10 ·)
    have u12 := (c90 h u11 ·)
    have u13 := (c91 h u11 ·)
    have u14 := yes (c159 h u11 ·)
    have u15 := (c390 h u11 ·)
    have u16 := (c611 h u11 ·)
    have u17 := (c633 h · u12 u13)
    have u18 := yes (c157 h u9 u14 · u2)
    have u19 := (c389 h u18 u15 ·)
    have u20 := (c610 h u18 u16 ·)
    have u21 := (c74 h u18 ·)
    have u22 := (c632 h · u17 a2 u21)
    have u23 := (c719 h · u22 a0 a1 u1)
    have u24 := (c248 h · u23 a1 a0)
    have u25 := (c252 h u24 · u4 u0 u3)
    have u26 := (c254 h u18 · u25)
    have u27 := yes (c259 h u26 ·)
    have u28 := yes (c284 h u27 ·)
    have u29 := yes (c283 h u18 u28 ·)
    have u30 := yes (c281 h · u29 u5 u4 u0 u3)
    have u31 := yes (c279 h u30 · u23 a1 a0)
    have u32 := yes (c386 h u31 ·)
    have u33 := yes (c607 h u31 ·)
    have u34 := (c388 h u1 u19 u32 ·)
    have u35 := (c609 h u1 u20 u33 ·)
    have u36 := yes (c387 h u34 ·)
    exact c608 h u36 u35

theorem c721 : E m 2 2 4 → E m 3 3 4 → ¬ W m 488 2 3 → ¬ W m 486 2 4 → ¬ W m 486 1 3 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c240 h a1 ·)
    have u1 := (c57 h · a0)
    have u2 := yes (c236 h a0 u0 · a3)
    have u3 := yes (c680 h u1 · a2 a1)
    exact c232 h u3 u2 a4

theorem c722 : ¬ E m 0 2 4 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1
    have u0 := (c699 h ·)
    have u1 := yes (c716 h · a1)
    have u2 := (c43 h · u1)
    have u3 := (c36 h · u1)
    have u4 := (c718 h · a0 u1)
    have u5 := yes (c720 h · a0 a1)
    have u6 := (c11 h u5 ·)
    have u7 := (c18 h u5 ·)
    have u8 := yes (c194 h u5 ·)
    have u9 := (c229 h u5 ·)
    have u10 := (c230 h u5 ·)
    have u11 := (c533 h u5 ·)
    have u12 := (c264 h · u6 u7)
    have u13 := (c234 h u10 · u3 u0 u2)
    have u14 := (c538 h u11 ·)
    have u15 := (c266 h u1 · u12)
    have u16 := (c273 h u15 · u4)
    have u17 := yes (c277 h u16 ·)
    have u18 := yes (c137 h u17 ·)
    have u19 := (c224 h u17 ·)
    have u20 := yes (c240 h u17 ·)
    have u21 := (c721 h · u17 u14 u13 u9)
    have u22 := yes (c135 h · u18 u21 u4)
    have u23 := yes (c238 h u13 u20 · u21 u4)
    have u24 := yes (c131 h u1 u22 ·)
    have u25 := (c71 h u23 ·)
    have u26 := yes (c129 h u24 · u6 u7)
    have u27 := (c221 h · u19 a1 u25)
    have u28 := yes (c193 h u26 ·)
    exact c207 h u1 u27 u8 u28

theorem c723 : ¬ E m 2 2 4 → ¬ E m 2 3 4 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c699 h ·)
    have u1 := yes (c716 h · a2)
    have u2 := (c43 h · u1)
    have u3 := yes (c722 h · a2)
    have u4 := (c15 h u3 ·)
    have u5 := yes (c534 h · u4)
    have u6 := yes (c537 h u5 · u2)
    have u7 := yes (c539 h u6 · a1)
    have u8 := yes (c540 h u7 ·)
    have u9 := (c414 h u8 ·)
    have u10 := yes (c337 h u8 ·)
    have u11 := yes (c137 h u8 ·)
    have u12 := (c36 h · u1)
    have u13 := (c34 h · u1)
    have u14 := (c325 h u3 ·)
    have u15 := (c332 h u14 · u13 u12 u0 u2)
    have u16 := yes (c392 h u3 ·)
    have u17 := (c16 h u3 ·)
    have u18 := (c7 h u3 ·)
    have u19 := yes (c135 h · u11 a0 a1)
    have u20 := yes (c131 h u1 u19 ·)
    have u21 := yes (c129 h u20 u18 · u17)
    have u22 := yes (c395 h u21 ·)
    have u23 := yes (c406 h u1 · u16 u22)
    have u24 := yes (c411 h u23 u9 a2 ·)
    have u25 := (c69 h · u24)
    have u26 := (c71 h · u24)
    exact c335 h u15 u10 u25 u26 a0 a1

theorem c724 : ¬ E m 2 3 4 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1
    have u0 := (c699 h ·)
    have u1 := yes (c716 h · a1)
    have u2 := (c43 h · u1)
    have u3 := yes (c722 h · a1)
    have u4 := (c15 h u3 ·)
    have u5 := yes (c534 h · u4)
    have u6 := yes (c537 h u5 · u2)
    have u7 := (c36 h · u1)
    have u8 := (c34 h · u1)
    have u9 := (c325 h u3 ·)
    have u10 := (c332 h u9 · u8 u7 u0 u2)
    have u11 := (c5 h · u3)
    have u12 := yes (c541 h · u11)
    have u13 := (c324 h u3 ·)
    have u14 := yes (c539 h u6 · a0)
    have u15 := yes (c540 h u14 ·)
    have u16 := (c84 h · u15)
    have u17 := yes (c337 h u15 ·)
    have u18 := (c544 h · u16)
    have u19 := yes (c723 h · a0 a1)
    have u20 := (c57 h · u19)
    have u21 := yes (c333 h u19 u17 · u10)
    have u22 := (c543 h · u18 u20)
    have u23 := (c329 h · u21 u13)
    exact c542 h u12 u22 u23

theorem c725 : ¬ E m 1 2 3 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1
    have u0 := (c699 h ·)
    have u1 := yes (c724 h · a1)
    have u2 := (c72 h · u1)
    have u3 := (c64 h · u1)
    have u4 := yes (c716 h · a1)
    have u5 := yes (c722 h · a1)
    have u6 := yes (c164 h u5 ·)
    have u7 := yes (c173 h u4 · u6)
    have u8 := (c5 h · u5)
    have u9 := yes (c541 h · u8)
    have u10 := yes (c163 h u5 ·)
    have u11 := (c49 h · u4)
    have u12 := yes (c542 h u9 · a0)
    have u13 := yes (c174 h u10 · a0 u0 u11)
    have u14 := yes (c543 h u12 · u3)
    have u15 := yes (c544 h u14 ·)
    have u16 := (c182 h u15 ·)
    have u17 := yes (c180 h u13 u16 u3 u2 ·)
    exact c178 h u17 u16 u13 u7

theorem c726 : ¬ E m 2 4 5 → False :=
  by
    intro a0
    have u0 := yes (c716 h · a0)
    have u1 := yes (c722 h · a0)
    have u2 := (c16 h u1 ·)
    have u3 := (c17 h u1 ·)
    have u4 := yes (c191 h u1 ·)
    have u5 := yes (c192 h u1 ·)
    have u6 := yes (c588 h u1 ·)
    have u7 := yes (c496 h · u2 u3)
    have u8 := yes (c208 h u0 · u5)
    have u9 := yes (c497 h u0 · u7)
    have u10 := yes (c724 h · a0)
    have u11 := yes (c725 h · a0)
    have u12 := yes (c593 h u11 · u6)
    have u13 := yes (c201 h u11 · u4)
    have u14 := yes (c601 h u10 · u12)
    have u15 := yes (c216 h u10 · u13)
    have u16 := (c605 h · u14)
    have u17 := yes (c227 h u15 u16 ·)
    have u18 := (c94 h u17 ·)
    have u19 := (c225 h u17 u15 ·)
    have u20 := (c506 h · u18)
    have u21 := (c219 h · u19 u8)
    exact c503 h u9 u20 u21

theorem c727 : E m 2 0 4 → False :=
  by
    intro a0
    have u0 := yes (c726 h ·)
    exact c68 h a0 u0

theorem c728 : E m 2 1 4 → False :=
  by
    intro a0
    have u0 := yes (c726 h ·)
    exact c70 h a0 u0

theorem c729 : E m 2 2 4 → False :=
  by
    intro a0
    have u0 := yes (c726 h ·)
    exact c73 h a0 u0

theorem c730 : E m 2 3 4 → False :=
  by
    intro a0
    have u0 := yes (c726 h ·)
    exact c75 h a0 u0

theorem c731 : E m 2 4 6 → False :=
  by
    intro a0
    have u0 := yes (c726 h ·)
    exact c77 h u0 a0

theorem c732 : E m 2 3 5 → False :=
  by
    intro a0
    have u0 := yes (c726 h ·)
    exact c79 h a0 u0

theorem c733 : E m 2 5 6 → False :=
  by
    intro a0
    have u0 := yes (c726 h ·)
    exact c81 h u0 a0

theorem c734 : ¬ E m 0 2 3 → ¬ W m 468 1 2 → ¬ E m 2 2 3 → E m 1 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c729 h ·)
    have u1 := (c732 h ·)
    have u2 := (c730 h ·)
    have u3 := (c699 h ·)
    have u4 := (c163 h · a1)
    have u5 := (c31 h a3 ·)
    have u6 := yes (c548 h · a0 u4)
    have u7 := yes (c168 h a1 a0 u4 ·)
    have u8 := yes (c551 h a3 · u6)
    have u9 := (c0 h · u7)
    have u10 := (c4 h · u7)
    have u11 := yes (c393 h u7 ·)
    have u12 := yes (c562 h u8 · u2)
    have u13 := (c327 h · u9 u10)
    have u14 := yes (c402 h a3 · u11)
    have u15 := yes (c565 h u12 ·)
    have u16 := yes (c159 h u15 ·)
    have u17 := yes (c336 h u15 ·)
    have u18 := (c413 h u15 ·)
    have u19 := yes (c157 h · u16 u0 u2)
    have u20 := yes (c410 h u14 u18 u2 u1 ·)
    have u21 := yes (c151 h · u19 u3 u5)
    have u22 := (c61 h · u20)
    have u23 := (c63 h · u20)
    have u24 := yes (c145 h u21 u4 ·)
    have u25 := yes (c334 h · u17 u22 u23 a2)
    have u26 := (c326 h u24 ·)
    exact c330 h a3 u25 u13 u26

theorem c735 : E m 0 2 3 → E m 1 2 3 → False :=
  by
    intro a0 a1
    have u0 := (c732 h ·)
    have u1 := (c730 h ·)
    have u2 := yes (c443 h a0 ·)
    have u3 := yes (c545 h a0 ·)
    have u4 := yes (c452 h a1 · u2)
    have u5 := yes (c552 h a1 · u3)
    have u6 := yes (c464 h u4 · u1 u0)
    have u7 := yes (c562 h u5 · u1)
    have u8 := (c467 h · u6)
    exact c565 h u7 u8

theorem c736 : W m 484 2 3 → ¬ E m 0 2 5 → E m 1 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c730 h ·)
    have u1 := (c732 h ·)
    have u2 := (c735 h · a2)
    have u3 := (c549 h · u2)
    have u4 := yes (c562 h a0 · u0)
    have u5 := yes (c553 h a2 a0 · u3)
    have u6 := yes (c565 h u4 ·)
    have u7 := (c546 h · u5)
    have u8 := (c467 h u6 ·)
    have u9 := yes (c449 h · u2 u7 a1)
    have u10 := (c464 h · u8 u0 u1)
    exact c451 h a2 u10 u9

theorem c737 : ¬ E m 2 2 3 → E m 1 2 3 → False :=
  by
    intro a0 a1
    have u0 := (c730 h ·)
    have u1 := (c732 h ·)
    have u2 := (c735 h · a1)
    have u3 := (c32 h a1 ·)
    have u4 := (c31 h a1 ·)
    have u5 := yes (c734 h u2 · a0 a1)
    have u6 := (c165 h · u5)
    have u7 := (c736 h · u6 a1)
    have u8 := (c551 h a1 u7 ·)
    have u9 := yes (c548 h u8 u2 ·)
    have u10 := (c15 h u9 ·)
    have u11 := yes (c191 h u9 ·)
    have u12 := (c612 h u9 ·)
    have u13 := yes (c534 h · u10)
    have u14 := yes (c201 h a1 · u11)
    have u15 := yes (c537 h u13 · u4)
    have u16 := yes (c539 h u15 · u0)
    have u17 := yes (c540 h u16 ·)
    have u18 := (c223 h u17 ·)
    have u19 := yes (c622 h u17 ·)
    have u20 := (c653 h u17 ·)
    have u21 := yes (c220 h u14 u18 u0 u1 ·)
    have u22 := (c650 h · u20 u0 u1)
    have u23 := (c61 h · u21)
    have u24 := (c63 h · u21)
    have u25 := (c645 h · u22 u4 u3)
    have u26 := yes (c621 h · u19 u23 u24 a0)
    have u27 := yes (c641 h u25 u10 ·)
    have u28 := yes (c617 h a1 u26 u12 ·)
    exact c615 h u27 u28

theorem c738 : E m 0 2 4 → E m 1 2 3 → False :=
  by
    intro a0 a1
    have u0 := yes (c737 h · a1)
    have u1 := (c246 h a0 ·)
    have u2 := (c278 h a0 ·)
    have u3 := (c249 h a1 · u1)
    have u4 := (c280 h a1 · u2)
    have u5 := (c253 h u0 · u3)
    have u6 := (c282 h u0 · u4)
    have u7 := yes (c259 h u5 ·)
    exact c284 h u7 u6

theorem c739 : E m 1 2 3 → False :=
  by
    intro a0
    have u0 := (c730 h ·)
    have u1 := (c735 h · a0)
    have u2 := yes (c737 h · a0)
    have u3 := (c738 h · a0)
    have u4 := yes (c548 h · u1 u3)
    have u5 := yes (c551 h a0 · u4)
    have u6 := yes (c562 h u5 · u0)
    have u7 := yes (c736 h u5 · a0)
    have u8 := yes (c565 h u6 ·)
    have u9 := yes (c354 h u7 ·)
    have u10 := (c365 h u8 ·)
    have u11 := yes (c357 h a0 · u9)
    exact c363 h u2 u10 u11

theorem c740 : E m 0 2 5 → ¬ W m 420 2 2 → ¬ W m 356 2 2 → ¬ W m 404 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c699 h ·)
    have u1 := (c739 h ·)
    have u2 := yes (c726 h ·)
    have u3 := (c21 h a0 ·)
    have u4 := yes (c193 h a0 ·)
    have u5 := yes (c354 h a0 ·)
    have u6 := yes (c355 h a0 ·)
    have u7 := yes (c393 h a0 ·)
    have u8 := (c359 h · a2 u5 u6)
    have u9 := yes (c407 h u7 a1 u1 u0 u8 ·)
    have u10 := (c54 h u9 ·)
    have u11 := (c55 h u9 ·)
    have u12 := (c360 h u9 a2 u5 ·)
    have u13 := yes (c213 h u4 · u11)
    have u14 := (c356 h · u12)
    have u15 := (c218 h u2 a3 · u13)
    have u16 := yes (c199 h · u3 u14)
    have u17 := yes (c212 h u16 u15 · u10)
    exact c207 h u17 u15 u16 u4

theorem c741 : W m 420 1 2 → E m 2 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c739 h ·)
    have u1 := yes (c726 h ·)
    have u2 := (c699 h ·)
    have u3 := yes (c548 h · a3 a2)
    have u4 := yes (c556 h u3 · u0 u2)
    have u5 := yes (c559 h a1 · u4)
    have u6 := yes (c565 h u5 ·)
    have u7 := (c467 h u6 ·)
    have u8 := (c460 h a1 u7 ·)
    have u9 := (c224 h u6 ·)
    have u10 := (c365 h u6 ·)
    have u11 := (c362 h a1 u10 ·)
    have u12 := (c413 h u6 ·)
    have u13 := (c408 h a1 u12 ·)
    have u14 := (c740 h · u13 u11 u9)
    have u15 := yes (c449 h · a3 a2 u14)
    have u16 := yes (c457 h u15 u8 u0 u2 ·)
    have u17 := (c49 h u16 ·)
    have u18 := (c48 h u16 ·)
    have u19 := yes (c623 h u6 ·)
    have u20 := yes (c620 h u1 u19 ·)
    have u21 := (c85 h u6 ·)
    have u22 := (c90 h u6 ·)
    have u23 := yes (c656 h · u21 u22)
    have u24 := (c394 h · a0)
    have u25 := (c403 h u16 u13 a0 ·)
    have u26 := yes (c197 h · a3 a2 u14 u24)
    have u27 := (c395 h · u25)
    have u28 := (c397 h · u25)
    have u29 := yes (c400 h u25 ·)
    have u30 := yes (c203 h u16 · u26)
    have u31 := (c643 h · u27 u28)
    have u32 := (c26 h · u29)
    have u33 := (c218 h u1 u9 · u30)
    have u34 := (c648 h u31 · u18 u17)
    have u35 := yes (c199 h · u28 u32)
    have u36 := yes (c649 h u1 u23 · u34)
    have u37 := (c204 h · u33 u35)
    have u38 := yes (c212 h u35 u33 u17 ·)
    have u39 := yes (c647 h · u36 u37)
    have u40 := (c35 h · u38)
    have u41 := (c37 h · u38)
    have u42 := yes (c642 h u39 ·)
    have u43 := yes (c619 h · u20 u40 u41 u2 u37)
    exact c614 h u42 u43

theorem c742 : E m 2 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c699 h ·)
    have u1 := (c739 h ·)
    have u2 := yes (c726 h ·)
    have u3 := (c733 h ·)
    have u4 := yes (c548 h · a2 a1)
    have u5 := yes (c556 h u4 · u1 u0)
    have u6 := yes (c559 h a0 · u5)
    have u7 := yes (c565 h u6 ·)
    have u8 := (c224 h u7 ·)
    have u9 := (c365 h u7 ·)
    have u10 := (c413 h u7 ·)
    have u11 := (c467 h u7 ·)
    have u12 := (c362 h a0 u9 ·)
    have u13 := (c408 h a0 u10 ·)
    have u14 := (c460 h a0 u11 ·)
    have u15 := (c740 h · u13 u12 u8)
    have u16 := yes (c449 h · a2 a1 u15)
    have u17 := yes (c457 h u16 u14 u1 u0 ·)
    have u18 := (c50 h u17 ·)
    have u19 := (c741 h · a0 a1 a2)
    have u20 := yes (c399 h u19 a2 a1 u15 ·)
    have u21 := (c25 h u20 ·)
    have u22 := yes (c429 h u20 ·)
    have u23 := yes (c576 h · u21)
    have u24 := yes (c432 h u17 · u22)
    have u25 := yes (c577 h u23 · u18)
    have u26 := yes (c439 h u2 · u24)
    have u27 := yes (c578 h u25 · u3)
    have u28 := (c442 h · u26)
    exact c579 h u27 u28

theorem c743 : ¬ E m 0 2 4 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1
    have u0 := (c699 h ·)
    have u1 := (c739 h ·)
    have u2 := (c729 h ·)
    have u3 := yes (c541 h · a1)
    have u4 := yes (c542 h u3 · u1)
    have u5 := yes (c548 h · a1 a0)
    have u6 := yes (c556 h u5 · u1 u0)
    have u7 := (c742 h · a0 a1)
    have u8 := yes (c543 h u4 · u7)
    have u9 := yes (c561 h u6 · u7 u2)
    have u10 := yes (c544 h u8 ·)
    exact c564 h u10 u9

theorem c744 : E m 1 3 4 → E m 0 2 4 → False :=
  by
    intro a0 a1
    have u0 := yes (c726 h ·)
    have u1 := yes (c658 h a1 ·)
    have u2 := yes (c427 h a1 ·)
    have u3 := yes (c664 h a0 · u1)
    have u4 := yes (c434 h a0 · u2)
    have u5 := yes (c670 h u0 · u3)
    have u6 := yes (c438 h u0 · u4)
    have u7 := yes (c674 h u5 ·)
    exact c442 h u7 u6

theorem c745 : E m 3 5 6 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1
    have u0 := (c727 h ·)
    have u1 := (c728 h ·)
    have u2 := (c729 h ·)
    have u3 := (c730 h ·)
    have u4 := (c733 h ·)
    have u5 := (c731 h ·)
    have u6 := yes (c726 h ·)
    have u7 := (c699 h ·)
    have u8 := (c739 h ·)
    have u9 := yes (c743 h · a1)
    have u10 := (c15 h u9 ·)
    have u11 := yes (c534 h · u10)
    have u12 := (c744 h · u9)
    have u13 := yes (c537 h u11 · u12)
    have u14 := yes (c539 h u13 · u3)
    have u15 := yes (c540 h u14 ·)
    have u16 := (c493 h u15 ·)
    have u17 := yes (c541 h · a1)
    have u18 := yes (c542 h u17 · u8)
    have u19 := (c84 h · u15)
    have u20 := (c544 h · u19)
    have u21 := yes (c543 h u18 u20 ·)
    have u22 := (c492 h u21 u16 ·)
    have u23 := (c65 h u21 ·)
    have u24 := (c58 h u21 ·)
    have u25 := yes (c140 h u9 ·)
    have u26 := yes (c150 h u25 ·)
    have u27 := yes (c337 h u15 ·)
    have u28 := yes (c335 h · u27 u0 u1 u2 u3)
    have u29 := (c681 h · u26 u28 u13)
    have u30 := (c679 h · u15)
    have u31 := (c224 h u15 ·)
    have u32 := yes (c489 h u9 ·)
    have u33 := yes (c427 h u9 ·)
    have u34 := (c391 h u9 ·)
    have u35 := yes (c192 h u9 ·)
    have u36 := yes (c191 h u9 ·)
    have u37 := (c17 h u9 ·)
    have u38 := (c8 h u9 ·)
    have u39 := yes (c415 h a0 ·)
    have u40 := (c442 h a0 ·)
    have u41 := yes (c412 h · u39 u24 u23 u5 u4)
    have u42 := (c439 h u6 u40 ·)
    have u43 := (c436 h · u42 u33)
    have u44 := yes (c212 h u35 · u43 u29)
    have u45 := (c218 h u6 u31 u44 ·)
    have u46 := (c203 h · u45 u36)
    have u47 := yes (c209 h u36 u30 u8 u7 u46 ·)
    have u48 := yes (c405 h u47 u41 u34 ·)
    have u49 := (c491 h u47 u22 u32 ·)
    have u50 := (c396 h · u48)
    have u51 := yes (c401 h u48 u38 u50 u37 ·)
    exact c490 h u51 u49

theorem c746 : ¬ E m 0 2 3 → False :=
  by
    intro a0
    have u0 := (c732 h ·)
    have u1 := (c733 h ·)
    have u2 := yes (c726 h ·)
    have u3 := (c730 h ·)
    have u4 := yes (c743 h · a0)
    have u5 := (c15 h u4 ·)
    have u6 := yes (c534 h · u5)
    have u7 := (c744 h · u4)
    have u8 := yes (c537 h u6 · u7)
    have u9 := yes (c539 h u8 · u3)
    have u10 := yes (c540 h u9 ·)
    have u11 := (c653 h u10 ·)
    have u12 := (c650 h · u11 u3 u0)
    have u13 := (c745 h · a0)
    have u14 := (c674 h · u13)
    have u15 := (c671 h u2 u14 ·)
    exact c684 h u2 u1 u3 u12 u15 a0 u14 u8

theorem c747 : E m 0 2 4 → False :=
  by
    intro a0
    have u0 := yes (c746 h ·)
    exact c5 h u0 a0

theorem c748 : E m 0 3 4 → False :=
  by
    intro a0
    have u0 := yes (c746 h ·)
    exact c9 h u0 a0

theorem c749 : ¬ W m 68 1 3 → False :=
  by
    intro a0
    have u0 := yes (c746 h ·)
    exact c426 h u0 a0

theorem c750 : ¬ W m 388 1 3 → False :=
  by
    intro a0
    have u0 := yes (c746 h ·)
    exact c657 h u0 a0

theorem c751 : ¬ W m 488 1 3 → False :=
  by
    intro a0
    have u0 := (c748 h ·)
    exact c534 h a0 u0

theorem c752 : W m 492 1 4 → False :=
  by
    intro a0
    have u0 := (c748 h ·)
    have u1 := (c747 h ·)
    exact c145 h a0 u1 u0

theorem c753 : ¬ E m 1 3 4 → False :=
  by
    intro a0
    have u0 := (c699 h ·)
    have u1 := (c752 h ·)
    have u2 := yes (c751 h ·)
    have u3 := (c729 h ·)
    have u4 := (c730 h ·)
    have u5 := (c151 h u1 · u0 a0)
    have u6 := yes (c537 h u2 · a0)
    have u7 := (c157 h u5 · u3 u4)
    have u8 := yes (c539 h u6 · u4)
    have u9 := (c159 h · u7)
    exact c540 h u8 u9

theorem c754 : ¬ W m 68 2 4 → False :=
  by
    intro a0
    have u0 := yes (c753 h ·)
    have u1 := yes (c749 h ·)
    exact c433 h u0 a0 u1

theorem c755 : ¬ W m 388 2 4 → False :=
  by
    intro a0
    have u0 := yes (c753 h ·)
    have u1 := yes (c750 h ·)
    exact c663 h u0 a0 u1

theorem c756 : ¬ W m 68 3 5 → False :=
  by
    intro a0
    have u0 := yes (c754 h ·)
    have u1 := yes (c726 h ·)
    exact c438 h u1 a0 u0

theorem c757 : ¬ W m 388 3 5 → False :=
  by
    intro a0
    have u0 := yes (c755 h ·)
    have u1 := yes (c726 h ·)
    exact c670 h u1 a0 u0

theorem c758 : E m 3 5 6 → False :=
  by
    intro a0
    have u0 := yes (c756 h ·)
    exact c442 h a0 u0

theorem c759 : False :=
  by
    have u0 := yes (c757 h ·)
    have u1 := (c758 h ·)
    exact c674 h u0 u1

end DepthNineCase04

theorem Bounds.d9_prefix_04 : Bounds.d9_prefix_04.Statement := fun _ => DepthNineCase04.c759
