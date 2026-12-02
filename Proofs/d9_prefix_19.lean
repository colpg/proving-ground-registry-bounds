import Bounds.DepthNineStatements
open NinePrefix
namespace DepthNineCase19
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

private theorem finalYes {m : Layers} (h : (CompletesAt 19) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 19 x = r) (hi : i < 9) (one : outputOne x i) : W m r 4 i := by
  subst r
  exact (h x hx i hi).mpr one

private theorem finalNo {m : Layers} (h : (CompletesAt 19) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 19 x = r) (hi : i < 9) (zero : ¬ outputOne x i) : ¬ W m r 4 i := by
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
private theorem f0 (h : (CompletesAt 19) m) : ¬ W m 48 4 6 :=
  finalNo h (x := 24) (by decide) (by decide) (by decide) (by decide)

private theorem f1 (h : (CompletesAt 19) m) : ¬ W m 464 4 4 :=
  finalNo h (x := 23) (by decide) (by decide) (by decide) (by decide)

private theorem f2 (h : (CompletesAt 19) m) : W m 435 4 3 :=
  finalYes h (x := 411) (by decide) (by decide) (by decide) (by decide)

private theorem f3 (h : (CompletesAt 19) m) : W m 435 4 4 :=
  finalYes h (x := 411) (by decide) (by decide) (by decide) (by decide)

private theorem f4 (h : (CompletesAt 19) m) : ¬ W m 418 4 4 :=
  finalNo h (x := 139) (by decide) (by decide) (by decide) (by decide)

private theorem f5 (h : (CompletesAt 19) m) : W m 470 4 3 :=
  finalYes h (x := 215) (by decide) (by decide) (by decide) (by decide)

private theorem f6 (h : (CompletesAt 19) m) : W m 491 4 2 :=
  finalYes h (x := 431) (by decide) (by decide) (by decide) (by decide)

private theorem f7 (h : (CompletesAt 19) m) : W m 491 4 3 :=
  finalYes h (x := 431) (by decide) (by decide) (by decide) (by decide)

private theorem f8 (h : (CompletesAt 19) m) : ¬ W m 360 4 4 :=
  finalNo h (x := 45) (by decide) (by decide) (by decide) (by decide)

private theorem f9 (h : (CompletesAt 19) m) : W m 360 4 5 :=
  finalYes h (x := 45) (by decide) (by decide) (by decide) (by decide)

private theorem f10 (h : (CompletesAt 19) m) : ¬ W m 112 4 5 :=
  finalNo h (x := 28) (by decide) (by decide) (by decide) (by decide)

private theorem f11 (h : (CompletesAt 19) m) : W m 112 4 6 :=
  finalYes h (x := 28) (by decide) (by decide) (by decide) (by decide)

private theorem f12 (h : (CompletesAt 19) m) : ¬ W m 274 4 5 :=
  finalNo h (x := 146) (by decide) (by decide) (by decide) (by decide)

private theorem f13 (h : (CompletesAt 19) m) : ¬ W m 400 4 5 :=
  finalNo h (x := 19) (by decide) (by decide) (by decide) (by decide)

private theorem f14 (h : (CompletesAt 19) m) : W m 400 4 6 :=
  finalYes h (x := 19) (by decide) (by decide) (by decide) (by decide)

private theorem f15 (h : (CompletesAt 19) m) : W m 467 4 3 :=
  finalYes h (x := 407) (by decide) (by decide) (by decide) (by decide)

private theorem f16 (h : (CompletesAt 19) m) : ¬ W m 450 4 4 :=
  finalNo h (x := 135) (by decide) (by decide) (by decide) (by decide)

private theorem f17 (h : (CompletesAt 19) m) : W m 450 4 5 :=
  finalYes h (x := 135) (by decide) (by decide) (by decide) (by decide)

private theorem f18 (h : (CompletesAt 19) m) : ¬ W m 336 4 5 :=
  finalNo h (x := 21) (by decide) (by decide) (by decide) (by decide)

private theorem f19 (h : (CompletesAt 19) m) : W m 432 4 5 :=
  finalYes h (x := 27) (by decide) (by decide) (by decide) (by decide)

private theorem f20 (h : (CompletesAt 19) m) : ¬ W m 432 4 4 :=
  finalNo h (x := 27) (by decide) (by decide) (by decide) (by decide)

private theorem f21 (h : (CompletesAt 19) m) : W m 419 4 4 :=
  finalYes h (x := 395) (by decide) (by decide) (by decide) (by decide)

private theorem f22 (h : (CompletesAt 19) m) : W m 419 4 5 :=
  finalYes h (x := 395) (by decide) (by decide) (by decide) (by decide)

private theorem f23 (h : (CompletesAt 19) m) : ¬ W m 506 4 1 :=
  finalNo h (x := 191) (by decide) (by decide) (by decide) (by decide)

private theorem f24 (h : (CompletesAt 19) m) : ¬ W m 322 4 5 :=
  finalNo h (x := 134) (by decide) (by decide) (by decide) (by decide)

private theorem f25 (h : (CompletesAt 19) m) : W m 490 4 3 :=
  finalYes h (x := 175) (by decide) (by decide) (by decide) (by decide)

private theorem f26 (h : (CompletesAt 19) m) : W m 340 4 5 :=
  finalYes h (x := 85) (by decide) (by decide) (by decide) (by decide)

private theorem f27 (h : (CompletesAt 19) m) : W m 376 4 4 :=
  finalYes h (x := 61) (by decide) (by decide) (by decide) (by decide)

private theorem f28 (h : (CompletesAt 19) m) : ¬ W m 304 4 5 :=
  finalNo h (x := 25) (by decide) (by decide) (by decide) (by decide)

private theorem f29 (h : (CompletesAt 19) m) : ¬ W m 258 4 6 :=
  finalNo h (x := 130) (by decide) (by decide) (by decide) (by decide)

private theorem f30 (h : (CompletesAt 19) m) : ¬ W m 500 4 2 :=
  finalNo h (x := 95) (by decide) (by decide) (by decide) (by decide)

private theorem f31 (h : (CompletesAt 19) m) : W m 382 4 2 :=
  finalYes h (x := 254) (by decide) (by decide) (by decide) (by decide)

private theorem f32 (h : (CompletesAt 19) m) : W m 382 4 3 :=
  finalYes h (x := 254) (by decide) (by decide) (by decide) (by decide)

private theorem f33 (h : (CompletesAt 19) m) : W m 380 4 3 :=
  finalYes h (x := 125) (by decide) (by decide) (by decide) (by decide)

private theorem f34 (h : (CompletesAt 19) m) : ¬ W m 96 4 6 :=
  finalNo h (x := 12) (by decide) (by decide) (by decide) (by decide)

private theorem f35 (h : (CompletesAt 19) m) : W m 374 4 3 :=
  finalYes h (x := 222) (by decide) (by decide) (by decide) (by decide)

private theorem f36 (h : (CompletesAt 19) m) : ¬ W m 403 4 3 :=
  finalNo h (x := 403) (by decide) (by decide) (by decide) (by decide)

private theorem f37 (h : (CompletesAt 19) m) : W m 372 4 4 :=
  finalYes h (x := 93) (by decide) (by decide) (by decide) (by decide)

private theorem f38 (h : (CompletesAt 19) m) : ¬ W m 416 4 5 :=
  finalNo h (x := 11) (by decide) (by decide) (by decide) (by decide)

private theorem f39 (h : (CompletesAt 19) m) : ¬ W m 272 4 6 :=
  finalNo h (x := 17) (by decide) (by decide) (by decide) (by decide)

private theorem f40 (h : (CompletesAt 19) m) : W m 387 4 5 :=
  finalYes h (x := 387) (by decide) (by decide) (by decide) (by decide)

private theorem f41 (h : (CompletesAt 19) m) : ¬ W m 104 4 5 :=
  finalNo h (x := 44) (by decide) (by decide) (by decide) (by decide)

private theorem f42 (h : (CompletesAt 19) m) : ¬ W m 488 4 3 :=
  finalNo h (x := 47) (by decide) (by decide) (by decide) (by decide)

private theorem f43 (h : (CompletesAt 19) m) : ¬ W m 116 4 4 :=
  finalNo h (x := 92) (by decide) (by decide) (by decide) (by decide)

private theorem f44 (h : (CompletesAt 19) m) : ¬ W m 306 4 4 :=
  finalNo h (x := 154) (by decide) (by decide) (by decide) (by decide)

private theorem f45 (h : (CompletesAt 19) m) : ¬ W m 498 4 2 :=
  finalNo h (x := 159) (by decide) (by decide) (by decide) (by decide)

private theorem f46 (h : (CompletesAt 19) m) : W m 483 4 3 :=
  finalYes h (x := 399) (by decide) (by decide) (by decide) (by decide)

private theorem f47 (h : (CompletesAt 19) m) : W m 466 4 4 :=
  finalYes h (x := 151) (by decide) (by decide) (by decide) (by decide)

private theorem f48 (h : (CompletesAt 19) m) : ¬ W m 466 4 3 :=
  finalNo h (x := 151) (by decide) (by decide) (by decide) (by decide)

private theorem f49 (h : (CompletesAt 19) m) : W m 434 4 4 :=
  finalYes h (x := 155) (by decide) (by decide) (by decide) (by decide)

private theorem f50 (h : (CompletesAt 19) m) : W m 471 4 2 :=
  finalYes h (x := 471) (by decide) (by decide) (by decide) (by decide)

private theorem f51 (h : (CompletesAt 19) m) : W m 471 4 3 :=
  finalYes h (x := 471) (by decide) (by decide) (by decide) (by decide)

private theorem f52 (h : (CompletesAt 19) m) : ¬ W m 386 4 5 :=
  finalNo h (x := 131) (by decide) (by decide) (by decide) (by decide)

private theorem f53 (h : (CompletesAt 19) m) : W m 368 4 5 :=
  finalYes h (x := 29) (by decide) (by decide) (by decide) (by decide)

private theorem f54 (h : (CompletesAt 19) m) : ¬ W m 368 4 4 :=
  finalNo h (x := 29) (by decide) (by decide) (by decide) (by decide)

private theorem f55 (h : (CompletesAt 19) m) : W m 378 4 3 :=
  finalYes h (x := 190) (by decide) (by decide) (by decide) (by decide)

private theorem f56 (h : (CompletesAt 19) m) : W m 468 4 4 :=
  finalYes h (x := 87) (by decide) (by decide) (by decide) (by decide)

private theorem f57 (h : (CompletesAt 19) m) : ¬ W m 468 4 3 :=
  finalNo h (x := 87) (by decide) (by decide) (by decide) (by decide)

private theorem f58 (h : (CompletesAt 19) m) : ¬ W m 402 4 4 :=
  finalNo h (x := 147) (by decide) (by decide) (by decide) (by decide)

private theorem f59 (h : (CompletesAt 19) m) : ¬ W m 16 4 7 :=
  finalNo h (x := 16) (by decide) (by decide) (by decide) (by decide)

private theorem f60 (h : (CompletesAt 19) m) : ¬ W m 84 4 5 :=
  finalNo h (x := 84) (by decide) (by decide) (by decide) (by decide)

private theorem f61 (h : (CompletesAt 19) m) : ¬ W m 80 4 6 :=
  finalNo h (x := 20) (by decide) (by decide) (by decide) (by decide)

private theorem f62 (h : (CompletesAt 19) m) : W m 482 4 4 :=
  finalYes h (x := 143) (by decide) (by decide) (by decide) (by decide)

private theorem f63 (h : (CompletesAt 19) m) : ¬ W m 338 4 4 :=
  finalNo h (x := 150) (by decide) (by decide) (by decide) (by decide)

private theorem f64 (h : (CompletesAt 19) m) : ¬ W m 354 4 4 :=
  finalNo h (x := 142) (by decide) (by decide) (by decide) (by decide)

private theorem f65 (h : (CompletesAt 19) m) : W m 354 4 5 :=
  finalYes h (x := 142) (by decide) (by decide) (by decide) (by decide)

private theorem b0 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 8) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) (a8 : ¬ E m t 4 8) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  have h8 : m.partner t 4 ≠ 8 := fun v => a8 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b1 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 8) (a6 : ¬ E m t 5 6) (a7 : ¬ E m t 5 7) (a8 : ¬ E m t 5 8) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  have h7 : m.partner t 5 ≠ 7 := fun v => a7 ((edge m (by decide : 5 < 9)).mpr v)
  have h8 : m.partner t 5 ≠ 8 := fun v => a8 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b2 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 5) (a5 : ¬ E m t 4 5) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b3 {t : Nat} (lim : 4 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a4 : ¬ E m t 4 5) : False := by
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b4 {t : Nat} (lim : 4 ≤ m.partner t 4 ∧ m.partner t 4 < 4) : False := by
  omega

private theorem b5 {t : Nat} (lim : 0 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a0 : ¬ E m t 0 6) (a1 : ¬ E m t 1 6) (a2 : ¬ E m t 2 6) (a3 : ¬ E m t 3 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h0 : m.partner t 6 ≠ 0 := fun v => a0 ((show E m t 6 0 from (edge m (by decide : 6 < 9)).mpr v))
  have h1 : m.partner t 6 ≠ 1 := fun v => a1 ((show E m t 6 1 from (edge m (by decide : 6 < 9)).mpr v))
  have h2 : m.partner t 6 ≠ 2 := fun v => a2 ((show E m t 6 2 from (edge m (by decide : 6 < 9)).mpr v))
  have h3 : m.partner t 6 ≠ 3 := fun v => a3 ((show E m t 6 3 from (edge m (by decide : 6 < 9)).mpr v))
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b6 {t : Nat} (lim : 0 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a0 : ¬ E m t 0 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h0 : m.partner t 4 ≠ 0 := fun v => a0 ((show E m t 4 0 from (edge m (by decide : 4 < 9)).mpr v))
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b7 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 6) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) (a5 : ¬ E m t 1 5) (a6 : ¬ E m t 1 6) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  have h5 : m.partner t 1 ≠ 5 := fun v => a5 ((edge m (by decide : 1 < 9)).mpr v)
  have h6 : m.partner t 1 ≠ 6 := fun v => a6 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b8 {t : Nat} (lim : 1 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a1 : ¬ E m t 1 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h1 : m.partner t 5 ≠ 1 := fun v => a1 ((show E m t 5 1 from (edge m (by decide : 5 < 9)).mpr v))
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b9 {t : Nat} (lim : 1 ≤ m.partner t 1 ∧ m.partner t 1 < 1) : False := by
  omega

private theorem b10 {t : Nat} (lim : 1 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b11 {t : Nat} (lim : 1 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b12 {t : Nat} (lim : 3 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a3 : ¬ E m t 3 4) : False := by
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b13 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 7) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b14 {t : Nat} (lim : 3 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b15 {t : Nat} (lim : 4 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b16 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 6) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b17 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 6) (a6 : ¬ E m t 5 6) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b18 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 5) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) (a5 : ¬ E m t 1 5) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  have h5 : m.partner t 1 ≠ 5 := fun v => a5 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b19 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 7) (a7 : ¬ E m t 6 7) : False := by
  have h7 : m.partner t 6 ≠ 7 := fun v => a7 ((edge m (by decide : 6 < 9)).mpr v)
  omega

private theorem b20 {t : Nat} (lim : 4 ≤ m.partner t 7 ∧ m.partner t 7 < 7) (a4 : ¬ E m t 4 7) (a5 : ¬ E m t 5 7) (a6 : ¬ E m t 6 7) : False := by
  have h4 : m.partner t 7 ≠ 4 := fun v => a4 ((show E m t 7 4 from (edge m (by decide : 7 < 9)).mpr v))
  have h5 : m.partner t 7 ≠ 5 := fun v => a5 ((show E m t 7 5 from (edge m (by decide : 7 < 9)).mpr v))
  have h6 : m.partner t 7 ≠ 6 := fun v => a6 ((show E m t 7 6 from (edge m (by decide : 7 < 9)).mpr v))
  omega

private theorem b21 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 7) (a6 : ¬ E m t 5 6) (a7 : ¬ E m t 5 7) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  have h7 : m.partner t 5 ≠ 7 := fun v => a7 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b22 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 2) (a2 : ¬ E m t 1 2) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b23 {t : Nat} (lim : 1 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a1 : ¬ E m t 1 2) : False := by
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b24 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 4) (a4 : ¬ E m t 3 4) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b25 {t : Nat} (lim : 2 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b26 {t : Nat} (lim : 3 ≤ m.partner t 7 ∧ m.partner t 7 < 7) (a3 : ¬ E m t 3 7) (a4 : ¬ E m t 4 7) (a5 : ¬ E m t 5 7) (a6 : ¬ E m t 6 7) : False := by
  have h3 : m.partner t 7 ≠ 3 := fun v => a3 ((show E m t 7 3 from (edge m (by decide : 7 < 9)).mpr v))
  have h4 : m.partner t 7 ≠ 4 := fun v => a4 ((show E m t 7 4 from (edge m (by decide : 7 < 9)).mpr v))
  have h5 : m.partner t 7 ≠ 5 := fun v => a5 ((show E m t 7 5 from (edge m (by decide : 7 < 9)).mpr v))
  have h6 : m.partner t 7 ≠ 6 := fun v => a6 ((show E m t 7 6 from (edge m (by decide : 7 < 9)).mpr v))
  omega

private theorem b27 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 3) (a3 : ¬ E m t 2 3) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b28 {t : Nat} (lim : 2 ≤ m.partner t 7 ∧ m.partner t 7 < 7) (a2 : ¬ E m t 2 7) (a3 : ¬ E m t 3 7) (a4 : ¬ E m t 4 7) (a5 : ¬ E m t 5 7) (a6 : ¬ E m t 6 7) : False := by
  have h2 : m.partner t 7 ≠ 2 := fun v => a2 ((show E m t 7 2 from (edge m (by decide : 7 < 9)).mpr v))
  have h3 : m.partner t 7 ≠ 3 := fun v => a3 ((show E m t 7 3 from (edge m (by decide : 7 < 9)).mpr v))
  have h4 : m.partner t 7 ≠ 4 := fun v => a4 ((show E m t 7 4 from (edge m (by decide : 7 < 9)).mpr v))
  have h5 : m.partner t 7 ≠ 5 := fun v => a5 ((show E m t 7 5 from (edge m (by decide : 7 < 9)).mpr v))
  have h6 : m.partner t 7 ≠ 6 := fun v => a6 ((show E m t 7 6 from (edge m (by decide : 7 < 9)).mpr v))
  omega

private theorem b29 {t : Nat} (lim : 2 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b30 {t : Nat} (lim : 2 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a2 : ¬ E m t 2 3) : False := by
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b31 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 6) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b32 {t : Nat} (lim : 0 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a0 : ¬ E m t 0 5) (a1 : ¬ E m t 1 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h0 : m.partner t 5 ≠ 0 := fun v => a0 ((show E m t 5 0 from (edge m (by decide : 5 < 9)).mpr v))
  have h1 : m.partner t 5 ≠ 1 := fun v => a1 ((show E m t 5 1 from (edge m (by decide : 5 < 9)).mpr v))
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b33 {t : Nat} (lim : 3 ≤ m.partner t 3 ∧ m.partner t 3 < 3) : False := by
  omega

private theorem b34 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 3) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b35 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 5) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b36 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 8) (a7 : ¬ E m t 6 7) (a8 : ¬ E m t 6 8) : False := by
  have h7 : m.partner t 6 ≠ 7 := fun v => a7 ((edge m (by decide : 6 < 9)).mpr v)
  have h8 : m.partner t 6 ≠ 8 := fun v => a8 ((edge m (by decide : 6 < 9)).mpr v)
  omega

variable (h : (CompletesAt 19) m)
include h

theorem c0 : E m 0 1 2 → E m 0 1 3 → False :=
  fun a0 a1 => X 1 2 3 0 lt19 (by decide) a0 a1

theorem c1 : E m 0 1 4 → E m 0 1 5 → False :=
  fun a0 a1 => X 1 4 5 0 lt19 (by decide) a0 a1

theorem c2 : E m 0 1 4 → E m 0 1 6 → False :=
  fun a0 a1 => X 1 4 6 0 lt19 (by decide) a0 a1

theorem c3 : E m 0 1 2 → E m 0 2 3 → False :=
  fun a0 a1 => X 2 1 3 0 lt29 (by decide) a0 a1

theorem c4 : E m 0 1 3 → E m 0 2 3 → False :=
  fun a0 a1 => X 3 1 2 0 lt39 (by decide) a0 a1

theorem c5 : E m 0 2 3 → E m 0 3 4 → False :=
  fun a0 a1 => X 3 2 4 0 lt39 (by decide) a0 a1

theorem c6 : E m 0 3 4 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 4 5 0 lt39 (by decide) a0 a1

theorem c7 : E m 0 3 4 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 4 6 0 lt39 (by decide) a0 a1

theorem c8 : E m 0 3 4 → E m 0 3 7 → False :=
  fun a0 a1 => X 3 4 7 0 lt39 (by decide) a0 a1

theorem c9 : E m 0 0 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 0 5 0 lt49 (by decide) a0 a1

theorem c10 : E m 0 0 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 0 6 0 lt49 (by decide) a0 a1

theorem c11 : E m 0 0 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 0 7 0 lt49 (by decide) a0 a1

theorem c12 : E m 0 0 4 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 0 8 0 lt49 (by decide) a0 a1

theorem c13 : E m 0 1 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 1 5 0 lt49 (by decide) a0 a1

theorem c14 : E m 0 1 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 1 6 0 lt49 (by decide) a0 a1

theorem c15 : E m 0 1 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 1 7 0 lt49 (by decide) a0 a1

theorem c16 : E m 0 1 4 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 1 8 0 lt49 (by decide) a0 a1

theorem c17 : E m 0 2 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 2 5 0 lt49 (by decide) a0 a1

theorem c18 : E m 0 2 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 2 6 0 lt49 (by decide) a0 a1

theorem c19 : E m 0 2 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 2 7 0 lt49 (by decide) a0 a1

theorem c20 : E m 0 2 4 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 2 8 0 lt49 (by decide) a0 a1

theorem c21 : E m 0 3 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 3 5 0 lt49 (by decide) a0 a1

theorem c22 : E m 0 3 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 3 6 0 lt49 (by decide) a0 a1

theorem c23 : E m 0 3 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 3 7 0 lt49 (by decide) a0 a1

theorem c24 : E m 0 3 4 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 3 8 0 lt49 (by decide) a0 a1

theorem c25 : E m 0 4 5 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 5 6 0 lt49 (by decide) a0 a1

theorem c26 : E m 0 0 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 0 6 0 lt59 (by decide) a0 a1

theorem c27 : E m 0 1 5 → E m 0 4 5 → False :=
  fun a0 a1 => X 5 1 4 0 lt59 (by decide) a0 a1

theorem c28 : E m 0 1 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 1 6 0 lt59 (by decide) a0 a1

theorem c29 : E m 0 1 5 → E m 0 5 8 → False :=
  fun a0 a1 => X 5 1 8 0 lt59 (by decide) a0 a1

theorem c30 : E m 0 2 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 2 6 0 lt59 (by decide) a0 a1

theorem c31 : E m 0 3 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 3 6 0 lt59 (by decide) a0 a1

theorem c32 : E m 0 4 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 4 6 0 lt59 (by decide) a0 a1

theorem c33 : E m 0 5 6 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 6 7 0 lt59 (by decide) a0 a1

theorem c34 : E m 0 0 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 0 7 0 lt69 (by decide) a0 a1

theorem c35 : E m 0 0 6 → E m 0 6 8 → False :=
  fun a0 a1 => X 6 0 8 0 lt69 (by decide) a0 a1

theorem c36 : E m 0 1 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 1 7 0 lt69 (by decide) a0 a1

theorem c37 : E m 0 1 6 → E m 0 6 8 → False :=
  fun a0 a1 => X 6 1 8 0 lt69 (by decide) a0 a1

theorem c38 : E m 0 2 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 2 7 0 lt69 (by decide) a0 a1

theorem c39 : E m 0 2 6 → E m 0 6 8 → False :=
  fun a0 a1 => X 6 2 8 0 lt69 (by decide) a0 a1

theorem c40 : E m 0 4 6 → E m 0 5 6 → False :=
  fun a0 a1 => X 6 4 5 0 lt69 (by decide) a0 a1

theorem c41 : E m 0 4 7 → E m 0 6 7 → False :=
  fun a0 a1 => X 7 4 6 0 lt79 (by decide) a0 a1

theorem c42 : E m 1 2 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 2 4 1 lt39 (by decide) a0 a1

theorem c43 : E m 1 0 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 0 5 1 lt49 (by decide) a0 a1

theorem c44 : E m 1 0 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 0 6 1 lt49 (by decide) a0 a1

theorem c45 : E m 1 0 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 0 7 1 lt49 (by decide) a0 a1

theorem c46 : E m 1 0 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 0 8 1 lt49 (by decide) a0 a1

theorem c47 : E m 1 1 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 1 5 1 lt49 (by decide) a0 a1

theorem c48 : E m 1 1 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 1 6 1 lt49 (by decide) a0 a1

theorem c49 : E m 1 1 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 1 7 1 lt49 (by decide) a0 a1

theorem c50 : E m 1 1 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 1 8 1 lt49 (by decide) a0 a1

theorem c51 : E m 1 2 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 2 5 1 lt49 (by decide) a0 a1

theorem c52 : E m 1 2 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 2 6 1 lt49 (by decide) a0 a1

theorem c53 : E m 1 2 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 2 7 1 lt49 (by decide) a0 a1

theorem c54 : E m 1 2 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 2 8 1 lt49 (by decide) a0 a1

theorem c55 : E m 1 3 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 3 5 1 lt49 (by decide) a0 a1

theorem c56 : E m 1 3 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 3 6 1 lt49 (by decide) a0 a1

theorem c57 : E m 1 3 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 3 7 1 lt49 (by decide) a0 a1

theorem c58 : E m 1 3 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 3 8 1 lt49 (by decide) a0 a1

theorem c59 : E m 1 4 5 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 5 6 1 lt49 (by decide) a0 a1

theorem c60 : E m 1 4 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 4 6 1 lt59 (by decide) a0 a1

theorem c61 : E m 1 4 5 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 4 7 1 lt59 (by decide) a0 a1

theorem c62 : E m 1 4 5 → E m 1 5 8 → False :=
  fun a0 a1 => X 5 4 8 1 lt59 (by decide) a0 a1

theorem c63 : E m 1 4 6 → E m 1 5 6 → False :=
  fun a0 a1 => X 6 4 5 1 lt69 (by decide) a0 a1

theorem c64 : E m 2 2 3 → E m 2 2 4 → False :=
  fun a0 a1 => X 2 3 4 2 lt29 (by decide) a0 a1

theorem c65 : E m 2 2 4 → E m 2 2 5 → False :=
  fun a0 a1 => X 2 4 5 2 lt29 (by decide) a0 a1

theorem c66 : E m 2 2 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 2 4 2 lt39 (by decide) a0 a1

theorem c67 : E m 2 0 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 0 5 2 lt49 (by decide) a0 a1

theorem c68 : E m 2 0 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 0 6 2 lt49 (by decide) a0 a1

theorem c69 : E m 2 0 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 0 7 2 lt49 (by decide) a0 a1

theorem c70 : E m 2 1 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 1 5 2 lt49 (by decide) a0 a1

theorem c71 : E m 2 1 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 1 6 2 lt49 (by decide) a0 a1

theorem c72 : E m 2 1 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 1 7 2 lt49 (by decide) a0 a1

theorem c73 : E m 2 2 4 → E m 2 3 4 → False :=
  fun a0 a1 => X 4 2 3 2 lt49 (by decide) a0 a1

theorem c74 : E m 2 2 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 2 5 2 lt49 (by decide) a0 a1

theorem c75 : E m 2 2 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 2 6 2 lt49 (by decide) a0 a1

theorem c76 : E m 2 2 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 2 7 2 lt49 (by decide) a0 a1

theorem c77 : E m 2 2 4 → E m 2 4 8 → False :=
  fun a0 a1 => X 4 2 8 2 lt49 (by decide) a0 a1

theorem c78 : E m 2 3 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 3 5 2 lt49 (by decide) a0 a1

theorem c79 : E m 2 3 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 3 6 2 lt49 (by decide) a0 a1

theorem c80 : E m 2 3 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 3 7 2 lt49 (by decide) a0 a1

theorem c81 : E m 2 3 4 → E m 2 4 8 → False :=
  fun a0 a1 => X 4 3 8 2 lt49 (by decide) a0 a1

theorem c82 : E m 2 4 5 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 5 6 2 lt49 (by decide) a0 a1

theorem c83 : E m 2 0 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 0 7 2 lt59 (by decide) a0 a1

theorem c84 : E m 2 1 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 1 7 2 lt59 (by decide) a0 a1

theorem c85 : E m 2 2 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 2 7 2 lt59 (by decide) a0 a1

theorem c86 : E m 2 3 5 → E m 2 4 5 → False :=
  fun a0 a1 => X 5 3 4 2 lt59 (by decide) a0 a1

theorem c87 : E m 2 3 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 3 7 2 lt59 (by decide) a0 a1

theorem c88 : E m 2 3 5 → E m 2 5 8 → False :=
  fun a0 a1 => X 5 3 8 2 lt59 (by decide) a0 a1

theorem c89 : E m 2 4 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 4 6 2 lt59 (by decide) a0 a1

theorem c90 : E m 2 0 6 → E m 2 6 7 → False :=
  fun a0 a1 => X 6 0 7 2 lt69 (by decide) a0 a1

theorem c91 : E m 2 1 6 → E m 2 6 7 → False :=
  fun a0 a1 => X 6 1 7 2 lt69 (by decide) a0 a1

theorem c92 : E m 2 2 6 → E m 2 6 7 → False :=
  fun a0 a1 => X 6 2 7 2 lt69 (by decide) a0 a1

theorem c93 : E m 2 3 6 → E m 2 4 6 → False :=
  fun a0 a1 => X 6 3 4 2 lt69 (by decide) a0 a1

theorem c94 : E m 2 3 6 → E m 2 6 7 → False :=
  fun a0 a1 => X 6 3 7 2 lt69 (by decide) a0 a1

theorem c95 : E m 2 4 6 → E m 2 5 6 → False :=
  fun a0 a1 => X 6 4 5 2 lt69 (by decide) a0 a1

theorem c96 : E m 3 1 2 → E m 3 1 3 → False :=
  fun a0 a1 => X 1 2 3 3 lt19 (by decide) a0 a1

theorem c97 : E m 3 2 3 → E m 3 2 4 → False :=
  fun a0 a1 => X 2 3 4 3 lt29 (by decide) a0 a1

theorem c98 : E m 3 2 3 → E m 3 3 4 → False :=
  fun a0 a1 => X 3 2 4 3 lt39 (by decide) a0 a1

theorem c99 : E m 3 3 4 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 4 5 3 lt39 (by decide) a0 a1

theorem c100 : E m 3 1 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 1 5 3 lt49 (by decide) a0 a1

theorem c101 : E m 3 2 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 2 5 3 lt49 (by decide) a0 a1

theorem c102 : E m 3 3 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 3 5 3 lt49 (by decide) a0 a1

theorem c103 : E m 3 3 4 → E m 3 4 6 → False :=
  fun a0 a1 => X 4 3 6 3 lt49 (by decide) a0 a1

theorem c104 : E m 3 3 4 → E m 3 4 7 → False :=
  fun a0 a1 => X 4 3 7 3 lt49 (by decide) a0 a1

theorem c105 : E m 3 1 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 1 6 3 lt59 (by decide) a0 a1

theorem c106 : E m 3 2 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 2 6 3 lt59 (by decide) a0 a1

theorem c107 : E m 3 3 5 → E m 3 4 5 → False :=
  fun a0 a1 => X 5 3 4 3 lt59 (by decide) a0 a1

theorem c108 : E m 3 3 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 3 6 3 lt59 (by decide) a0 a1

theorem c109 : E m 3 4 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 4 6 3 lt59 (by decide) a0 a1

theorem c110 : E m 3 3 6 → E m 3 6 7 → False :=
  fun a0 a1 => X 6 3 7 3 lt69 (by decide) a0 a1

theorem c111 : E m 3 4 6 → E m 3 5 6 → False :=
  fun a0 a1 => X 6 4 5 3 lt69 (by decide) a0 a1

theorem c112 : E m 3 4 7 → E m 3 5 7 → False :=
  fun a0 a1 => X 7 4 5 3 lt79 (by decide) a0 a1

theorem c113 : E m 3 5 7 → E m 3 6 7 → False :=
  fun a0 a1 => X 7 5 6 3 lt79 (by decide) a0 a1

theorem c114 : E m 0 4 5 → ¬ W m 48 1 4 → False :=
  fun a0 a1 => G2 48 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c115 : E m 0 4 5 → ¬ W m 48 1 5 → False :=
  fun a0 a1 => G3 48 0 4 5 lt45 lt59 a0 a1 rfl

theorem c116 : E m 0 5 6 → ¬ W m 48 1 6 → False :=
  fun a0 a1 => G3 48 0 5 6 lt56 lt69 a0 a1 rfl

theorem c117 : E m 0 5 7 → ¬ W m 48 1 7 → False :=
  fun a0 a1 => G3 48 0 5 7 lt57 lt79 a0 a1 rfl

theorem c118 : ¬ W m 48 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → ¬ E m 0 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b0 (t := 0) (drops (r := 48) (i := 4) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c119 : ¬ W m 48 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → ¬ E m 0 5 8 → False :=
  fun a0 a1 a2 a3 => b1 (t := 0) (drops (r := 48) (i := 5) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c120 : E m 1 4 5 → ¬ W m 48 2 4 → W m 48 1 4 → W m 48 1 5 → False :=
  fun a0 a1 a2 a3 => G2 48 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c121 : E m 1 4 6 → ¬ W m 48 2 4 → W m 48 1 4 → W m 48 1 6 → False :=
  fun a0 a1 a2 a3 => G2 48 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c122 : E m 1 4 7 → ¬ W m 48 2 4 → W m 48 1 4 → W m 48 1 7 → False :=
  fun a0 a1 a2 a3 => G2 48 1 4 7 lt47 lt79 a0 a1 a2 a3

theorem c123 : W m 48 1 4 → ¬ W m 48 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b0 (t := 1) (drops (r := 48) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c124 : E m 2 4 5 → ¬ W m 48 3 5 → W m 48 2 4 → False :=
  fun a0 a1 a2 => G3 48 2 4 5 lt45 lt59 a0 a1 a2

theorem c125 : E m 2 4 6 → ¬ W m 48 3 6 → W m 48 2 4 → False :=
  fun a0 a1 a2 => G3 48 2 4 6 lt46 lt69 a0 a1 a2

theorem c126 : W m 48 2 4 → ¬ W m 48 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → ¬ E m 2 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b0 (t := 2) (drops (r := 48) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c127 : E m 3 4 6 → W m 48 3 4 → False :=
  fun a0 a1 => G3 48 3 4 6 lt46 lt69 a0 (f0 h) a1

theorem c128 : E m 3 5 6 → W m 48 3 5 → False :=
  fun a0 a1 => G3 48 3 5 6 lt56 lt69 a0 (f0 h) a1

theorem c129 : E m 3 5 6 → W m 48 3 6 → False :=
  fun a0 a1 => G4 48 3 5 6 lt56 lt69 a0 (f0 h) a1

theorem c130 : E m 0 4 5 → W m 464 1 4 → False :=
  fun a0 a1 => G1 464 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c131 : ¬ W m 464 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b2 (t := 0) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c132 : W m 464 1 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b3 (t := 0) (rises (r := 464) (i := 5) (b := 4) (by decide) (by decide) bitZero a0) a1

theorem c133 : E m 1 4 5 → W m 464 2 4 → ¬ W m 464 1 5 → False :=
  fun a0 a1 a2 => G1 464 1 4 5 lt45 lt59 a0 a1 a2

theorem c134 : W m 464 1 4 → ¬ W m 464 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b2 (t := 1) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c135 : ¬ W m 464 1 4 → W m 464 2 4 → False :=
  fun a0 a1 => b4 (t := 1) (rises (r := 464) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c136 : W m 464 2 4 → ¬ W m 464 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b2 (t := 2) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c137 : W m 464 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b2 (t := 3) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 (f1 h)) a1

theorem c138 : E m 0 2 3 → W m 435 1 3 → False :=
  fun a0 a1 => G5 435 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c139 : E m 0 2 6 → W m 435 1 6 → False :=
  fun a0 a1 => G5 435 0 2 6 lt26 lt69 a0 a1 bitZero bitZero

theorem c140 : E m 0 3 6 → W m 435 1 6 → False :=
  fun a0 a1 => G5 435 0 3 6 lt36 lt69 a0 a1 bitZero bitZero

theorem c141 : E m 0 4 6 → W m 435 1 4 → False :=
  fun a0 a1 => G1 435 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c142 : W m 435 1 6 → ¬ E m 0 0 6 → ¬ E m 0 1 6 → ¬ E m 0 2 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b5 (t := 0) (rises (r := 435) (i := 6) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5 a6

theorem c143 : E m 1 3 4 → W m 435 2 4 → ¬ W m 435 1 3 → ¬ W m 435 1 4 → False :=
  fun a0 a1 a2 a3 => G5 435 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c144 : E m 1 4 6 → W m 435 2 4 → ¬ W m 435 1 6 → False :=
  fun a0 a1 a2 => G1 435 1 4 6 lt46 lt69 a0 a1 a2

theorem c145 : ¬ W m 435 1 4 → W m 435 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b6 (t := 1) (rises (r := 435) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c146 : E m 2 4 5 → W m 435 3 4 → ¬ W m 435 2 4 → False :=
  fun a0 a1 a2 => G0 435 2 4 5 lt45 lt59 a0 a1 a2

theorem c147 : ¬ W m 435 2 4 → W m 435 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b6 (t := 2) (rises (r := 435) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c148 : E m 3 3 4 → ¬ W m 435 3 4 → False :=
  fun a0 a1 => G1 435 3 3 4 lt34 lt49 a0 (f2 h) a1

theorem c149 : E m 3 4 5 → ¬ W m 435 3 4 → False :=
  fun a0 a1 => G0 435 3 4 5 lt45 lt59 a0 (f3 h) a1

theorem c150 : ¬ W m 418 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 5 → ¬ E m 0 1 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b7 (t := 0) (drops (r := 418) (i := 1) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c151 : E m 1 1 2 → ¬ W m 418 2 2 → W m 418 1 1 → False :=
  fun a0 a1 a2 => G3 418 1 1 2 lt12 lt29 a0 a1 a2

theorem c152 : E m 2 2 4 → ¬ W m 418 3 4 → W m 418 2 2 → False :=
  fun a0 a1 a2 => G3 418 2 2 4 lt24 lt49 a0 a1 a2

theorem c153 : E m 3 3 4 → W m 418 3 4 → False :=
  fun a0 a1 => G4 418 3 3 4 lt34 lt49 a0 (f4 h) a1

theorem c154 : E m 0 1 3 → W m 470 1 1 → False :=
  fun a0 a1 => G1 470 0 1 3 lt13 lt39 a0 a1 bitZero

theorem c155 : E m 0 3 5 → W m 470 1 5 → False :=
  fun a0 a1 => G5 470 0 3 5 lt35 lt59 a0 a1 bitZero bitZero

theorem c156 : E m 0 4 5 → W m 470 1 4 → False :=
  fun a0 a1 => G1 470 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c157 : W m 470 1 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b8 (t := 0) (rises (r := 470) (i := 5) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c158 : E m 1 1 4 → W m 470 2 4 → ¬ W m 470 1 1 → ¬ W m 470 1 4 → False :=
  fun a0 a1 a2 a3 => G5 470 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c159 : E m 1 4 5 → W m 470 2 4 → ¬ W m 470 1 4 → False :=
  fun a0 a1 a2 => G0 470 1 4 5 lt45 lt59 a0 a1 a2

theorem c160 : E m 1 4 5 → W m 470 2 4 → ¬ W m 470 1 5 → False :=
  fun a0 a1 a2 => G1 470 1 4 5 lt45 lt59 a0 a1 a2

theorem c161 : ¬ W m 470 1 1 → W m 470 2 1 → False :=
  fun a0 a1 => b9 (t := 1) (rises (r := 470) (i := 1) (b := 1) (by decide) (by decide) a0 a1)

theorem c162 : ¬ W m 470 1 4 → W m 470 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 1) (rises (r := 470) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c163 : ¬ W m 470 1 5 → W m 470 2 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b8 (t := 1) (rises (r := 470) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c164 : E m 2 3 4 → W m 470 3 3 → ¬ W m 470 2 4 → False :=
  fun a0 a1 a2 => G1 470 2 3 4 lt34 lt49 a0 a1 a2

theorem c165 : E m 2 4 5 → W m 470 3 4 → ¬ W m 470 2 5 → False :=
  fun a0 a1 a2 => G1 470 2 4 5 lt45 lt59 a0 a1 a2

theorem c166 : ¬ W m 470 2 1 → W m 470 3 1 → False :=
  fun a0 a1 => b9 (t := 2) (rises (r := 470) (i := 1) (b := 1) (by decide) (by decide) a0 a1)

theorem c167 : ¬ W m 470 2 4 → W m 470 3 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 2) (rises (r := 470) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c168 : E m 3 1 3 → ¬ W m 470 3 1 → ¬ W m 470 3 3 → False :=
  fun a0 a1 a2 => G5 470 3 1 3 lt13 lt39 a0 (f5 h) a1 a2

theorem c169 : E m 3 3 4 → ¬ W m 470 3 4 → False :=
  fun a0 a1 => G1 470 3 3 4 lt34 lt49 a0 (f5 h) a1

theorem c170 : ¬ W m 470 3 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 => b11 (t := 3) (rises (r := 470) (i := 3) (b := 1) (by decide) (by decide) a0 (f5 h)) a1 a2

theorem c171 : E m 0 2 4 → W m 491 1 4 → False :=
  fun a0 a1 => G5 491 0 2 4 lt24 lt49 a0 a1 bitZero bitZero

theorem c172 : W m 491 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b6 (t := 0) (rises (r := 491) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c173 : E m 1 3 4 → W m 491 2 3 → ¬ W m 491 1 4 → False :=
  fun a0 a1 a2 => G1 491 1 3 4 lt34 lt49 a0 a1 a2

theorem c174 : ¬ W m 491 1 4 → W m 491 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b6 (t := 1) (rises (r := 491) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c175 : E m 2 2 3 → W m 491 3 2 → ¬ W m 491 2 3 → False :=
  fun a0 a1 a2 => G1 491 2 2 3 lt23 lt39 a0 a1 a2

theorem c176 : E m 2 3 4 → W m 491 3 3 → ¬ W m 491 2 4 → False :=
  fun a0 a1 a2 => G1 491 2 3 4 lt34 lt49 a0 a1 a2

theorem c177 : ¬ W m 491 2 4 → W m 491 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b6 (t := 2) (rises (r := 491) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c178 : E m 3 2 3 → ¬ W m 491 3 3 → False :=
  fun a0 a1 => G1 491 3 2 3 lt23 lt39 a0 (f6 h) a1

theorem c179 : E m 3 2 4 → ¬ W m 491 3 2 → False :=
  fun a0 a1 => G0 491 3 2 4 lt24 lt49 a0 (f6 h) a1

theorem c180 : E m 3 3 4 → ¬ W m 491 3 4 → False :=
  fun a0 a1 => G1 491 3 3 4 lt34 lt49 a0 (f7 h) a1

theorem c181 : E m 0 3 4 → ¬ W m 360 1 4 → False :=
  fun a0 a1 => G3 360 0 3 4 lt34 lt49 a0 a1 rfl

theorem c182 : E m 0 4 5 → W m 360 1 4 → False :=
  fun a0 a1 => G0 360 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c183 : E m 0 5 6 → ¬ W m 360 1 5 → False :=
  fun a0 a1 => G2 360 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c184 : E m 0 5 7 → W m 360 1 5 → False :=
  fun a0 a1 => G1 360 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c185 : E m 0 6 7 → W m 360 1 6 → False :=
  fun a0 a1 => G1 360 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c186 : W m 360 1 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b12 (t := 0) (rises (r := 360) (i := 4) (b := 3) (by decide) (by decide) bitZero a0) a1

theorem c187 : E m 1 4 5 → ¬ W m 360 2 4 → W m 360 1 4 → W m 360 1 5 → False :=
  fun a0 a1 a2 a3 => G2 360 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c188 : E m 1 4 5 → W m 360 2 5 → ¬ W m 360 1 4 → ¬ W m 360 1 5 → False :=
  fun a0 a1 a2 a3 => G5 360 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c189 : E m 1 4 7 → W m 360 2 4 → ¬ W m 360 1 4 → False :=
  fun a0 a1 a2 => G0 360 1 4 7 lt47 lt79 a0 a1 a2

theorem c190 : E m 1 5 6 → W m 360 2 5 → ¬ W m 360 1 6 → False :=
  fun a0 a1 a2 => G1 360 1 5 6 lt56 lt69 a0 a1 a2

theorem c191 : ¬ W m 360 1 4 → W m 360 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b12 (t := 1) (rises (r := 360) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c192 : E m 2 4 5 → W m 360 3 5 → ¬ W m 360 2 4 → ¬ W m 360 2 5 → False :=
  fun a0 a1 a2 a3 => G5 360 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c193 : E m 2 5 6 → W m 360 3 5 → ¬ W m 360 2 5 → False :=
  fun a0 a1 a2 => G0 360 2 5 6 lt56 lt69 a0 a1 a2

theorem c194 : E m 2 5 7 → W m 360 3 5 → ¬ W m 360 2 5 → False :=
  fun a0 a1 a2 => G0 360 2 5 7 lt57 lt79 a0 a1 a2

theorem c195 : W m 360 2 4 → ¬ W m 360 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b13 (t := 2) (drops (r := 360) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c196 : ¬ W m 360 2 5 → W m 360 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b14 (t := 2) (rises (r := 360) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c197 : E m 3 3 4 → W m 360 3 4 → False :=
  fun a0 a1 => G4 360 3 3 4 lt34 lt49 a0 (f8 h) a1

theorem c198 : E m 3 5 6 → ¬ W m 360 3 5 → False :=
  fun a0 a1 => G0 360 3 5 6 lt56 lt69 a0 (f9 h) a1

theorem c199 : ¬ W m 360 3 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 => b14 (t := 3) (rises (r := 360) (i := 5) (b := 3) (by decide) (by decide) a0 (f9 h)) a1 a2

theorem c200 : E m 0 4 5 → ¬ W m 112 1 4 → False :=
  fun a0 a1 => G2 112 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c201 : E m 0 4 5 → ¬ W m 112 1 5 → False :=
  fun a0 a1 => G3 112 0 4 5 lt45 lt59 a0 a1 rfl

theorem c202 : E m 0 4 6 → ¬ W m 112 1 4 → False :=
  fun a0 a1 => G2 112 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c203 : E m 0 4 6 → ¬ W m 112 1 6 → False :=
  fun a0 a1 => G3 112 0 4 6 lt46 lt69 a0 a1 rfl

theorem c204 : E m 1 5 6 → ¬ W m 112 2 6 → W m 112 1 5 → False :=
  fun a0 a1 a2 => G3 112 1 5 6 lt56 lt69 a0 a1 a2

theorem c205 : E m 1 5 6 → ¬ W m 112 2 6 → W m 112 1 6 → False :=
  fun a0 a1 a2 => G4 112 1 5 6 lt56 lt69 a0 a1 a2

theorem c206 : W m 112 1 4 → ¬ W m 112 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b0 (t := 1) (drops (r := 112) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c207 : E m 2 4 5 → ¬ W m 112 3 5 → W m 112 2 4 → False :=
  fun a0 a1 a2 => G3 112 2 4 5 lt45 lt59 a0 a1 a2

theorem c208 : E m 2 4 6 → ¬ W m 112 3 4 → W m 112 2 4 → W m 112 2 6 → False :=
  fun a0 a1 a2 a3 => G2 112 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c209 : E m 2 6 7 → ¬ W m 112 3 7 → W m 112 2 6 → False :=
  fun a0 a1 a2 => G3 112 2 6 7 lt67 lt79 a0 a1 a2

theorem c210 : ¬ W m 112 2 6 → W m 112 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 => b15 (t := 2) (rises (r := 112) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c211 : E m 3 4 5 → W m 112 3 4 → False :=
  fun a0 a1 => G3 112 3 4 5 lt45 lt59 a0 (f10 h) a1

theorem c212 : E m 3 5 7 → W m 112 3 5 → W m 112 3 7 → False :=
  fun a0 a1 a2 => G2 112 3 5 7 lt57 lt79 a0 (f10 h) a1 a2

theorem c213 : ¬ W m 112 3 6 → ¬ E m 3 4 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 a2 => b15 (t := 3) (rises (r := 112) (i := 6) (b := 4) (by decide) (by decide) a0 (f11 h)) a1 a2

theorem c214 : E m 0 1 3 → ¬ W m 274 1 3 → False :=
  fun a0 a1 => G3 274 0 1 3 lt13 lt39 a0 a1 rfl

theorem c215 : ¬ W m 274 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b13 (t := 0) (drops (r := 274) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c216 : E m 1 3 4 → ¬ W m 274 2 3 → W m 274 1 3 → W m 274 1 4 → False :=
  fun a0 a1 a2 a3 => G2 274 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c217 : E m 2 3 5 → ¬ W m 274 3 5 → W m 274 2 3 → False :=
  fun a0 a1 a2 => G3 274 2 3 5 lt35 lt59 a0 a1 a2

theorem c218 : E m 3 4 5 → W m 274 3 5 → False :=
  fun a0 a1 => G4 274 3 4 5 lt45 lt59 a0 (f12 h) a1

theorem c219 : E m 0 4 5 → ¬ W m 400 1 5 → False :=
  fun a0 a1 => G3 400 0 4 5 lt45 lt59 a0 a1 rfl

theorem c220 : ¬ W m 400 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b16 (t := 0) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c221 : W m 400 1 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b3 (t := 0) (rises (r := 400) (i := 5) (b := 4) (by decide) (by decide) bitZero a0) a1

theorem c222 : W m 400 1 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 => b15 (t := 0) (rises (r := 400) (i := 6) (b := 4) (by decide) (by decide) bitZero a0) a1 a2

theorem c223 : E m 1 4 5 → W m 400 2 4 → ¬ W m 400 1 5 → False :=
  fun a0 a1 a2 => G1 400 1 4 5 lt45 lt59 a0 a1 a2

theorem c224 : E m 1 4 5 → ¬ W m 400 2 5 → W m 400 1 4 → False :=
  fun a0 a1 a2 => G3 400 1 4 5 lt45 lt59 a0 a1 a2

theorem c225 : W m 400 1 4 → ¬ W m 400 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b16 (t := 1) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c226 : W m 400 1 5 → ¬ W m 400 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b17 (t := 1) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c227 : ¬ W m 400 1 6 → W m 400 2 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 => b15 (t := 1) (rises (r := 400) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c228 : E m 2 4 5 → ¬ W m 400 3 5 → W m 400 2 4 → False :=
  fun a0 a1 a2 => G3 400 2 4 5 lt45 lt59 a0 a1 a2

theorem c229 : E m 2 4 5 → ¬ W m 400 3 5 → W m 400 2 5 → False :=
  fun a0 a1 a2 => G4 400 2 4 5 lt45 lt59 a0 a1 a2

theorem c230 : W m 400 2 4 → ¬ W m 400 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b16 (t := 2) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c231 : ¬ W m 400 2 4 → W m 400 3 4 → False :=
  fun a0 a1 => b4 (t := 2) (rises (r := 400) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c232 : W m 400 2 5 → ¬ W m 400 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b17 (t := 2) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c233 : ¬ W m 400 2 6 → W m 400 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 => b15 (t := 2) (rises (r := 400) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c234 : E m 3 4 5 → W m 400 3 4 → False :=
  fun a0 a1 => G3 400 3 4 5 lt45 lt59 a0 (f13 h) a1

theorem c235 : E m 3 4 5 → W m 400 3 5 → False :=
  fun a0 a1 => G4 400 3 4 5 lt45 lt59 a0 (f13 h) a1

theorem c236 : E m 3 4 6 → ¬ W m 400 3 4 → ¬ W m 400 3 6 → False :=
  fun a0 a1 a2 => G5 400 3 4 6 lt46 lt69 a0 (f14 h) a1 a2

theorem c237 : W m 400 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b17 (t := 3) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 (f13 h)) a1

theorem c238 : E m 0 2 5 → W m 467 1 5 → False :=
  fun a0 a1 => G5 467 0 2 5 lt25 lt59 a0 a1 bitZero bitZero

theorem c239 : E m 0 3 5 → W m 467 1 5 → False :=
  fun a0 a1 => G5 467 0 3 5 lt35 lt59 a0 a1 bitZero bitZero

theorem c240 : E m 1 4 5 → W m 467 2 4 → ¬ W m 467 1 5 → False :=
  fun a0 a1 a2 => G1 467 1 4 5 lt45 lt59 a0 a1 a2

theorem c241 : E m 2 4 5 → W m 467 3 4 → ¬ W m 467 2 4 → False :=
  fun a0 a1 a2 => G0 467 2 4 5 lt45 lt59 a0 a1 a2

theorem c242 : ¬ W m 467 2 4 → W m 467 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b6 (t := 2) (rises (r := 467) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c243 : E m 3 3 4 → ¬ W m 467 3 4 → False :=
  fun a0 a1 => G1 467 3 3 4 lt34 lt49 a0 (f15 h) a1

theorem c244 : E m 0 1 2 → ¬ W m 450 1 2 → False :=
  fun a0 a1 => G3 450 0 1 2 lt12 lt29 a0 a1 rfl

theorem c245 : E m 0 1 4 → ¬ W m 450 1 4 → False :=
  fun a0 a1 => G3 450 0 1 4 lt14 lt49 a0 a1 rfl

theorem c246 : E m 0 3 4 → W m 450 1 4 → False :=
  fun a0 a1 => G5 450 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c247 : ¬ W m 450 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 5 → False :=
  fun a0 a1 a2 a3 a4 => b18 (t := 0) (drops (r := 450) (i := 1) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c248 : W m 450 1 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b8 (t := 0) (rises (r := 450) (i := 5) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c249 : E m 1 1 4 → ¬ W m 450 2 4 → W m 450 1 1 → False :=
  fun a0 a1 a2 => G3 450 1 1 4 lt14 lt49 a0 a1 a2

theorem c250 : E m 1 2 4 → ¬ W m 450 2 4 → W m 450 1 2 → False :=
  fun a0 a1 a2 => G3 450 1 2 4 lt24 lt49 a0 a1 a2

theorem c251 : E m 1 4 5 → W m 450 2 5 → ¬ W m 450 1 4 → ¬ W m 450 1 5 → False :=
  fun a0 a1 a2 a3 => G5 450 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c252 : W m 450 1 4 → ¬ W m 450 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b2 (t := 1) (drops (r := 450) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c253 : W m 450 2 4 → ¬ W m 450 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b2 (t := 2) (drops (r := 450) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c254 : ¬ W m 450 2 5 → W m 450 3 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b8 (t := 2) (rises (r := 450) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c255 : E m 3 3 4 → W m 450 3 4 → False :=
  fun a0 a1 => G4 450 3 3 4 lt34 lt49 a0 (f16 h) a1

theorem c256 : W m 450 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b2 (t := 3) (drops (r := 450) (i := 4) (b := 5) (by decide) (by decide) a0 (f16 h)) a1

theorem c257 : ¬ W m 450 3 5 → ¬ E m 3 1 5 → ¬ E m 3 2 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b8 (t := 3) (rises (r := 450) (i := 5) (b := 1) (by decide) (by decide) a0 (f17 h)) a1 a2 a3 a4

theorem c258 : E m 0 4 6 → ¬ W m 336 1 4 → False :=
  fun a0 a1 => G2 336 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c259 : E m 0 4 6 → ¬ W m 336 1 6 → False :=
  fun a0 a1 => G3 336 0 4 6 lt46 lt69 a0 a1 rfl

theorem c260 : E m 0 4 7 → W m 336 1 4 → False :=
  fun a0 a1 => G1 336 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c261 : E m 0 5 6 → ¬ W m 336 1 6 → False :=
  fun a0 a1 => G4 336 0 5 6 lt56 lt69 a0 a1 rfl

theorem c262 : E m 0 5 7 → W m 336 1 7 → False :=
  fun a0 a1 => G5 336 0 5 7 lt57 lt79 a0 a1 bitZero bitZero

theorem c263 : E m 0 6 7 → W m 336 1 6 → False :=
  fun a0 a1 => G1 336 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c264 : E m 0 6 7 → ¬ W m 336 1 7 → False :=
  fun a0 a1 => G3 336 0 6 7 lt67 lt79 a0 a1 rfl

theorem c265 : ¬ W m 336 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b13 (t := 0) (drops (r := 336) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c266 : ¬ W m 336 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b19 (t := 0) (drops (r := 336) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c267 : W m 336 1 7 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 a3 => b20 (t := 0) (rises (r := 336) (i := 7) (b := 4) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c268 : E m 1 4 6 → W m 336 2 4 → ¬ W m 336 1 4 → False :=
  fun a0 a1 a2 => G0 336 1 4 6 lt46 lt69 a0 a1 a2

theorem c269 : E m 1 4 6 → W m 336 2 4 → ¬ W m 336 1 6 → False :=
  fun a0 a1 a2 => G1 336 1 4 6 lt46 lt69 a0 a1 a2

theorem c270 : E m 1 4 6 → ¬ W m 336 2 4 → W m 336 1 4 → W m 336 1 6 → False :=
  fun a0 a1 a2 a3 => G2 336 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c271 : E m 1 4 6 → ¬ W m 336 2 6 → W m 336 1 4 → False :=
  fun a0 a1 a2 => G3 336 1 4 6 lt46 lt69 a0 a1 a2

theorem c272 : E m 1 4 7 → W m 336 2 4 → ¬ W m 336 1 7 → False :=
  fun a0 a1 a2 => G1 336 1 4 7 lt47 lt79 a0 a1 a2

theorem c273 : E m 1 4 7 → ¬ W m 336 2 4 → W m 336 1 4 → W m 336 1 7 → False :=
  fun a0 a1 a2 a3 => G2 336 1 4 7 lt47 lt79 a0 a1 a2 a3

theorem c274 : W m 336 1 4 → ¬ W m 336 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b13 (t := 1) (drops (r := 336) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c275 : ¬ W m 336 1 4 → W m 336 2 4 → False :=
  fun a0 a1 => b4 (t := 1) (rises (r := 336) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c276 : E m 2 4 5 → ¬ W m 336 3 5 → W m 336 2 4 → False :=
  fun a0 a1 a2 => G3 336 2 4 5 lt45 lt59 a0 a1 a2

theorem c277 : E m 2 4 6 → ¬ W m 336 3 4 → W m 336 2 4 → W m 336 2 6 → False :=
  fun a0 a1 a2 a3 => G2 336 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c278 : W m 336 2 4 → ¬ W m 336 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b13 (t := 2) (drops (r := 336) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c279 : E m 3 4 5 → W m 336 3 4 → False :=
  fun a0 a1 => G3 336 3 4 5 lt45 lt59 a0 (f18 h) a1

theorem c280 : E m 3 4 5 → W m 336 3 5 → False :=
  fun a0 a1 => G4 336 3 4 5 lt45 lt59 a0 (f18 h) a1

theorem c281 : W m 336 3 5 → ¬ E m 3 5 6 → ¬ E m 3 5 7 → False :=
  fun a0 a1 a2 => b21 (t := 3) (drops (r := 336) (i := 5) (b := 7) (by decide) (by decide) a0 (f18 h)) a1 a2

theorem c282 : E m 0 4 5 → ¬ W m 432 1 4 → False :=
  fun a0 a1 => G2 432 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c283 : E m 0 4 5 → ¬ W m 432 1 5 → False :=
  fun a0 a1 => G3 432 0 4 5 lt45 lt59 a0 a1 rfl

theorem c284 : E m 0 4 6 → W m 432 1 4 → False :=
  fun a0 a1 => G1 432 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c285 : E m 0 5 6 → W m 432 1 5 → False :=
  fun a0 a1 => G1 432 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c286 : ¬ W m 432 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b16 (t := 0) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c287 : ¬ W m 432 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b17 (t := 0) (drops (r := 432) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c288 : W m 432 1 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 => b15 (t := 0) (rises (r := 432) (i := 6) (b := 4) (by decide) (by decide) bitZero a0) a1 a2

theorem c289 : E m 1 4 5 → W m 432 2 4 → ¬ W m 432 1 4 → False :=
  fun a0 a1 a2 => G0 432 1 4 5 lt45 lt59 a0 a1 a2

theorem c290 : E m 1 4 5 → W m 432 2 4 → ¬ W m 432 1 5 → False :=
  fun a0 a1 a2 => G1 432 1 4 5 lt45 lt59 a0 a1 a2

theorem c291 : E m 1 4 5 → ¬ W m 432 2 4 → W m 432 1 4 → W m 432 1 5 → False :=
  fun a0 a1 a2 a3 => G2 432 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c292 : E m 1 4 6 → W m 432 2 4 → ¬ W m 432 1 6 → False :=
  fun a0 a1 a2 => G1 432 1 4 6 lt46 lt69 a0 a1 a2

theorem c293 : E m 1 5 6 → W m 432 2 5 → ¬ W m 432 1 6 → False :=
  fun a0 a1 a2 => G1 432 1 5 6 lt56 lt69 a0 a1 a2

theorem c294 : W m 432 1 4 → ¬ W m 432 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b16 (t := 1) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c295 : ¬ W m 432 1 4 → W m 432 2 4 → False :=
  fun a0 a1 => b4 (t := 1) (rises (r := 432) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c296 : W m 432 1 5 → ¬ W m 432 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b17 (t := 1) (drops (r := 432) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c297 : ¬ W m 432 1 6 → W m 432 2 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 => b15 (t := 1) (rises (r := 432) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c298 : E m 2 4 5 → ¬ W m 432 3 4 → W m 432 2 4 → W m 432 2 5 → False :=
  fun a0 a1 a2 a3 => G2 432 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c299 : E m 2 5 6 → W m 432 3 5 → ¬ W m 432 2 6 → False :=
  fun a0 a1 a2 => G1 432 2 5 6 lt56 lt69 a0 a1 a2

theorem c300 : W m 432 2 4 → ¬ W m 432 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b16 (t := 2) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c301 : ¬ W m 432 2 5 → W m 432 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b3 (t := 2) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c302 : ¬ W m 432 2 6 → W m 432 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 => b15 (t := 2) (rises (r := 432) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c303 : E m 3 5 6 → ¬ W m 432 3 6 → False :=
  fun a0 a1 => G1 432 3 5 6 lt56 lt69 a0 (f19 h) a1

theorem c304 : W m 432 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b16 (t := 3) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 (f20 h)) a1 a2

theorem c305 : ¬ W m 432 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b3 (t := 3) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 (f19 h)) a1

theorem c306 : E m 0 2 3 → W m 419 1 3 → False :=
  fun a0 a1 => G5 419 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c307 : E m 0 3 4 → W m 419 1 3 → False :=
  fun a0 a1 => G0 419 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c308 : E m 0 3 4 → W m 419 1 4 → False :=
  fun a0 a1 => G5 419 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c309 : E m 0 4 5 → W m 419 1 4 → False :=
  fun a0 a1 => G0 419 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c310 : W m 419 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b6 (t := 0) (rises (r := 419) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c311 : W m 419 1 6 → ¬ E m 0 0 6 → ¬ E m 0 1 6 → ¬ E m 0 2 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b5 (t := 0) (rises (r := 419) (i := 6) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5 a6

theorem c312 : E m 1 3 4 → W m 419 2 4 → ¬ W m 419 1 3 → ¬ W m 419 1 4 → False :=
  fun a0 a1 a2 a3 => G5 419 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c313 : E m 1 4 6 → W m 419 2 4 → ¬ W m 419 1 4 → False :=
  fun a0 a1 a2 => G0 419 1 4 6 lt46 lt69 a0 a1 a2

theorem c314 : E m 1 4 6 → W m 419 2 6 → ¬ W m 419 1 4 → ¬ W m 419 1 6 → False :=
  fun a0 a1 a2 a3 => G5 419 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c315 : ¬ W m 419 1 4 → W m 419 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b6 (t := 1) (rises (r := 419) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c316 : E m 2 4 5 → W m 419 3 4 → ¬ W m 419 2 4 → False :=
  fun a0 a1 a2 => G0 419 2 4 5 lt45 lt59 a0 a1 a2

theorem c317 : E m 2 4 6 → W m 419 3 4 → ¬ W m 419 2 4 → False :=
  fun a0 a1 a2 => G0 419 2 4 6 lt46 lt69 a0 a1 a2

theorem c318 : E m 2 5 6 → W m 419 3 5 → ¬ W m 419 2 6 → False :=
  fun a0 a1 a2 => G1 419 2 5 6 lt56 lt69 a0 a1 a2

theorem c319 : ¬ W m 419 2 6 → W m 419 3 6 → ¬ E m 2 0 6 → ¬ E m 2 1 6 → ¬ E m 2 2 6 → ¬ E m 2 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b5 (t := 2) (rises (r := 419) (i := 6) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c320 : E m 3 4 5 → ¬ W m 419 3 4 → False :=
  fun a0 a1 => G0 419 3 4 5 lt45 lt59 a0 (f21 h) a1

theorem c321 : E m 3 4 5 → ¬ W m 419 3 5 → False :=
  fun a0 a1 => G1 419 3 4 5 lt45 lt59 a0 (f21 h) a1

theorem c322 : E m 3 4 6 → ¬ W m 419 3 4 → False :=
  fun a0 a1 => G0 419 3 4 6 lt46 lt69 a0 (f21 h) a1

theorem c323 : E m 3 5 6 → ¬ W m 419 3 6 → False :=
  fun a0 a1 => G1 419 3 5 6 lt56 lt69 a0 (f22 h) a1

theorem c324 : ¬ W m 506 1 1 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b22 (t := 0) (drops (r := 506) (i := 1) (b := 2) (by decide) (by decide) rfl a0) a1

theorem c325 : W m 506 1 1 → ¬ W m 506 2 1 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b22 (t := 1) (drops (r := 506) (i := 1) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c326 : W m 506 2 1 → ¬ W m 506 3 1 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b22 (t := 2) (drops (r := 506) (i := 1) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c327 : W m 506 3 1 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b22 (t := 3) (drops (r := 506) (i := 1) (b := 2) (by decide) (by decide) a0 (f23 h)) a1

theorem c328 : E m 0 1 4 → ¬ W m 322 1 4 → False :=
  fun a0 a1 => G3 322 0 1 4 lt14 lt49 a0 a1 rfl

theorem c329 : ¬ W m 322 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b19 (t := 0) (drops (r := 322) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c330 : E m 1 4 6 → ¬ W m 322 2 4 → W m 322 1 4 → W m 322 1 6 → False :=
  fun a0 a1 a2 a3 => G2 322 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c331 : E m 2 3 4 → ¬ W m 322 3 4 → W m 322 2 4 → False :=
  fun a0 a1 a2 => G4 322 2 3 4 lt34 lt49 a0 a1 a2

theorem c332 : E m 3 4 5 → W m 322 3 4 → False :=
  fun a0 a1 => G3 322 3 4 5 lt45 lt59 a0 (f24 h) a1

theorem c333 : E m 0 1 2 → W m 490 1 1 → False :=
  fun a0 a1 => G1 490 0 1 2 lt12 lt29 a0 a1 bitZero

theorem c334 : E m 0 2 4 → W m 490 1 4 → False :=
  fun a0 a1 => G5 490 0 2 4 lt24 lt49 a0 a1 bitZero bitZero

theorem c335 : W m 490 1 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b23 (t := 0) (rises (r := 490) (i := 2) (b := 1) (by decide) (by decide) bitZero a0) a1

theorem c336 : ¬ W m 490 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b24 (t := 0) (drops (r := 490) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c337 : W m 490 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b10 (t := 0) (rises (r := 490) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c338 : E m 1 1 2 → W m 490 2 1 → ¬ W m 490 1 2 → False :=
  fun a0 a1 a2 => G1 490 1 1 2 lt12 lt29 a0 a1 a2

theorem c339 : E m 1 1 4 → W m 490 2 4 → ¬ W m 490 1 1 → ¬ W m 490 1 4 → False :=
  fun a0 a1 a2 a3 => G5 490 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c340 : E m 1 2 3 → W m 490 2 2 → ¬ W m 490 1 2 → False :=
  fun a0 a1 a2 => G0 490 1 2 3 lt23 lt39 a0 a1 a2

theorem c341 : E m 1 2 4 → W m 490 2 4 → ¬ W m 490 1 2 → ¬ W m 490 1 4 → False :=
  fun a0 a1 a2 a3 => G5 490 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c342 : E m 1 3 4 → ¬ W m 490 2 4 → W m 490 1 3 → False :=
  fun a0 a1 a2 => G3 490 1 3 4 lt34 lt49 a0 a1 a2

theorem c343 : ¬ W m 490 1 1 → W m 490 2 1 → False :=
  fun a0 a1 => b9 (t := 1) (rises (r := 490) (i := 1) (b := 1) (by decide) (by decide) a0 a1)

theorem c344 : ¬ W m 490 1 2 → W m 490 2 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b23 (t := 1) (rises (r := 490) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c345 : ¬ W m 490 1 4 → W m 490 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 1) (rises (r := 490) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c346 : E m 2 1 2 → W m 490 3 1 → ¬ W m 490 2 2 → False :=
  fun a0 a1 a2 => G1 490 2 1 2 lt12 lt29 a0 a1 a2

theorem c347 : E m 2 2 4 → W m 490 3 4 → ¬ W m 490 2 2 → ¬ W m 490 2 4 → False :=
  fun a0 a1 a2 a3 => G5 490 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c348 : E m 2 3 4 → W m 490 3 3 → ¬ W m 490 2 4 → False :=
  fun a0 a1 a2 => G1 490 2 3 4 lt34 lt49 a0 a1 a2

theorem c349 : ¬ W m 490 2 1 → W m 490 3 1 → False :=
  fun a0 a1 => b9 (t := 2) (rises (r := 490) (i := 1) (b := 1) (by decide) (by decide) a0 a1)

theorem c350 : ¬ W m 490 2 4 → W m 490 3 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 2) (rises (r := 490) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c351 : E m 3 1 3 → ¬ W m 490 3 1 → ¬ W m 490 3 3 → False :=
  fun a0 a1 a2 => G5 490 3 1 3 lt13 lt39 a0 (f25 h) a1 a2

theorem c352 : E m 3 3 4 → ¬ W m 490 3 4 → False :=
  fun a0 a1 => G1 490 3 3 4 lt34 lt49 a0 (f25 h) a1

theorem c353 : ¬ W m 490 3 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 => b11 (t := 3) (rises (r := 490) (i := 3) (b := 1) (by decide) (by decide) a0 (f25 h)) a1 a2

theorem c354 : E m 0 4 7 → W m 340 1 4 → False :=
  fun a0 a1 => G1 340 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c355 : E m 0 5 6 → W m 340 1 5 → False :=
  fun a0 a1 => G0 340 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c356 : E m 1 4 5 → W m 340 2 5 → ¬ W m 340 1 4 → ¬ W m 340 1 5 → False :=
  fun a0 a1 a2 a3 => G5 340 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c357 : E m 2 5 6 → W m 340 3 5 → ¬ W m 340 2 5 → False :=
  fun a0 a1 a2 => G0 340 2 5 6 lt56 lt69 a0 a1 a2

theorem c358 : E m 2 5 7 → W m 340 3 5 → ¬ W m 340 2 5 → False :=
  fun a0 a1 a2 => G0 340 2 5 7 lt57 lt79 a0 a1 a2

theorem c359 : ¬ W m 340 2 5 → W m 340 3 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b25 (t := 2) (rises (r := 340) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c360 : ¬ W m 340 3 5 → ¬ E m 3 2 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 a3 => b25 (t := 3) (rises (r := 340) (i := 5) (b := 2) (by decide) (by decide) a0 (f26 h)) a1 a2 a3

theorem c361 : E m 0 4 7 → W m 376 1 4 → False :=
  fun a0 a1 => G1 376 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c362 : E m 0 5 7 → W m 376 1 5 → False :=
  fun a0 a1 => G1 376 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c363 : E m 0 6 7 → W m 376 1 6 → False :=
  fun a0 a1 => G1 376 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c364 : W m 376 1 7 → ¬ E m 0 3 7 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 a3 a4 => b26 (t := 0) (rises (r := 376) (i := 7) (b := 3) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c365 : E m 1 4 5 → W m 376 2 4 → ¬ W m 376 1 5 → False :=
  fun a0 a1 a2 => G1 376 1 4 5 lt45 lt59 a0 a1 a2

theorem c366 : E m 1 4 6 → W m 376 2 4 → ¬ W m 376 1 4 → False :=
  fun a0 a1 a2 => G0 376 1 4 6 lt46 lt69 a0 a1 a2

theorem c367 : E m 1 4 6 → W m 376 2 4 → ¬ W m 376 1 6 → False :=
  fun a0 a1 a2 => G1 376 1 4 6 lt46 lt69 a0 a1 a2

theorem c368 : E m 1 4 7 → W m 376 2 4 → ¬ W m 376 1 7 → False :=
  fun a0 a1 a2 => G1 376 1 4 7 lt47 lt79 a0 a1 a2

theorem c369 : E m 1 5 7 → W m 376 2 5 → ¬ W m 376 1 7 → False :=
  fun a0 a1 a2 => G1 376 1 5 7 lt57 lt79 a0 a1 a2

theorem c370 : ¬ W m 376 1 4 → W m 376 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b12 (t := 1) (rises (r := 376) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c371 : E m 2 4 5 → W m 376 3 4 → ¬ W m 376 2 4 → False :=
  fun a0 a1 a2 => G0 376 2 4 5 lt45 lt59 a0 a1 a2

theorem c372 : E m 2 4 5 → W m 376 3 4 → ¬ W m 376 2 5 → False :=
  fun a0 a1 a2 => G1 376 2 4 5 lt45 lt59 a0 a1 a2

theorem c373 : ¬ W m 376 2 4 → W m 376 3 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b12 (t := 2) (rises (r := 376) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c374 : E m 3 4 5 → ¬ W m 376 3 4 → False :=
  fun a0 a1 => G0 376 3 4 5 lt45 lt59 a0 (f27 h) a1

theorem c375 : ¬ W m 376 3 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b12 (t := 3) (rises (r := 376) (i := 4) (b := 3) (by decide) (by decide) a0 (f27 h)) a1

theorem c376 : E m 0 4 5 → ¬ W m 304 1 4 → False :=
  fun a0 a1 => G2 304 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c377 : E m 0 4 5 → ¬ W m 304 1 5 → False :=
  fun a0 a1 => G3 304 0 4 5 lt45 lt59 a0 a1 rfl

theorem c378 : ¬ W m 304 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b13 (t := 0) (drops (r := 304) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c379 : ¬ W m 304 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b21 (t := 0) (drops (r := 304) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c380 : E m 1 4 5 → ¬ W m 304 2 4 → W m 304 1 4 → W m 304 1 5 → False :=
  fun a0 a1 a2 a3 => G2 304 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c381 : W m 304 1 4 → ¬ W m 304 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b13 (t := 1) (drops (r := 304) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c382 : E m 2 4 5 → ¬ W m 304 3 5 → W m 304 2 4 → False :=
  fun a0 a1 a2 => G3 304 2 4 5 lt45 lt59 a0 a1 a2

theorem c383 : W m 304 2 4 → ¬ W m 304 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b13 (t := 2) (drops (r := 304) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c384 : E m 3 4 5 → W m 304 3 4 → False :=
  fun a0 a1 => G3 304 3 4 5 lt45 lt59 a0 (f28 h) a1

theorem c385 : E m 3 4 5 → W m 304 3 5 → False :=
  fun a0 a1 => G4 304 3 4 5 lt45 lt59 a0 (f28 h) a1

theorem c386 : W m 304 3 5 → ¬ E m 3 5 6 → ¬ E m 3 5 7 → False :=
  fun a0 a1 a2 => b21 (t := 3) (drops (r := 304) (i := 5) (b := 7) (by decide) (by decide) a0 (f28 h)) a1 a2

theorem c387 : E m 0 1 2 → ¬ W m 258 1 2 → False :=
  fun a0 a1 => G3 258 0 1 2 lt12 lt29 a0 a1 rfl

theorem c388 : E m 0 1 3 → ¬ W m 258 1 3 → False :=
  fun a0 a1 => G3 258 0 1 3 lt13 lt39 a0 a1 rfl

theorem c389 : E m 0 1 4 → ¬ W m 258 1 4 → False :=
  fun a0 a1 => G3 258 0 1 4 lt14 lt49 a0 a1 rfl

theorem c390 : E m 1 2 4 → ¬ W m 258 2 4 → W m 258 1 2 → False :=
  fun a0 a1 a2 => G3 258 1 2 4 lt24 lt49 a0 a1 a2

theorem c391 : E m 1 3 4 → ¬ W m 258 2 4 → W m 258 1 3 → False :=
  fun a0 a1 a2 => G3 258 1 3 4 lt34 lt49 a0 a1 a2

theorem c392 : E m 1 4 5 → ¬ W m 258 2 5 → W m 258 1 4 → False :=
  fun a0 a1 a2 => G3 258 1 4 5 lt45 lt59 a0 a1 a2

theorem c393 : E m 2 4 5 → ¬ W m 258 3 5 → W m 258 2 4 → False :=
  fun a0 a1 a2 => G3 258 2 4 5 lt45 lt59 a0 a1 a2

theorem c394 : W m 258 2 5 → ¬ W m 258 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → False :=
  fun a0 a1 a2 a3 => b21 (t := 2) (drops (r := 258) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c395 : E m 3 5 6 → W m 258 3 5 → False :=
  fun a0 a1 => G3 258 3 5 6 lt56 lt69 a0 (f29 h) a1

theorem c396 : ¬ W m 500 1 2 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b27 (t := 0) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) rfl a0) a1

theorem c397 : W m 500 1 2 → ¬ W m 500 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b27 (t := 1) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c398 : W m 500 2 2 → ¬ W m 500 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b27 (t := 2) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c399 : W m 500 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b27 (t := 3) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 (f30 h)) a1

theorem c400 : E m 0 4 7 → W m 382 1 4 → False :=
  fun a0 a1 => G1 382 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c401 : E m 0 6 7 → W m 382 1 6 → False :=
  fun a0 a1 => G1 382 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c402 : E m 1 4 6 → W m 382 2 4 → ¬ W m 382 1 6 → False :=
  fun a0 a1 a2 => G1 382 1 4 6 lt46 lt69 a0 a1 a2

theorem c403 : ¬ W m 382 1 4 → W m 382 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 1) (rises (r := 382) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c404 : E m 2 3 4 → W m 382 3 3 → ¬ W m 382 2 4 → False :=
  fun a0 a1 a2 => G1 382 2 3 4 lt34 lt49 a0 a1 a2

theorem c405 : E m 2 4 5 → W m 382 3 4 → ¬ W m 382 2 4 → False :=
  fun a0 a1 a2 => G0 382 2 4 5 lt45 lt59 a0 a1 a2

theorem c406 : E m 3 2 3 → ¬ W m 382 3 3 → False :=
  fun a0 a1 => G1 382 3 2 3 lt23 lt39 a0 (f31 h) a1

theorem c407 : E m 3 3 4 → ¬ W m 382 3 4 → False :=
  fun a0 a1 => G1 382 3 3 4 lt34 lt49 a0 (f32 h) a1

theorem c408 : E m 0 4 7 → W m 380 1 4 → False :=
  fun a0 a1 => G1 380 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c409 : E m 0 5 7 → W m 380 1 5 → False :=
  fun a0 a1 => G1 380 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c410 : E m 0 6 7 → W m 380 1 6 → False :=
  fun a0 a1 => G1 380 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c411 : W m 380 1 7 → ¬ E m 0 2 7 → ¬ E m 0 3 7 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b28 (t := 0) (rises (r := 380) (i := 7) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c412 : E m 1 4 5 → W m 380 2 4 → ¬ W m 380 1 4 → False :=
  fun a0 a1 a2 => G0 380 1 4 5 lt45 lt59 a0 a1 a2

theorem c413 : E m 1 4 5 → W m 380 2 4 → ¬ W m 380 1 5 → False :=
  fun a0 a1 a2 => G1 380 1 4 5 lt45 lt59 a0 a1 a2

theorem c414 : E m 1 4 6 → W m 380 2 4 → ¬ W m 380 1 6 → False :=
  fun a0 a1 a2 => G1 380 1 4 6 lt46 lt69 a0 a1 a2

theorem c415 : E m 1 4 7 → W m 380 2 4 → ¬ W m 380 1 7 → False :=
  fun a0 a1 a2 => G1 380 1 4 7 lt47 lt79 a0 a1 a2

theorem c416 : ¬ W m 380 1 4 → W m 380 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b29 (t := 1) (rises (r := 380) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c417 : E m 2 3 4 → W m 380 3 3 → ¬ W m 380 2 4 → False :=
  fun a0 a1 a2 => G1 380 2 3 4 lt34 lt49 a0 a1 a2

theorem c418 : ¬ W m 380 2 4 → W m 380 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b29 (t := 2) (rises (r := 380) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c419 : E m 3 3 4 → ¬ W m 380 3 4 → False :=
  fun a0 a1 => G1 380 3 3 4 lt34 lt49 a0 (f33 h) a1

theorem c420 : ¬ W m 380 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b30 (t := 3) (rises (r := 380) (i := 3) (b := 2) (by decide) (by decide) a0 (f33 h)) a1

theorem c421 : E m 0 5 6 → ¬ W m 96 1 5 → False :=
  fun a0 a1 => G2 96 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c422 : W m 96 1 5 → ¬ W m 96 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → ¬ E m 1 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b1 (t := 1) (drops (r := 96) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c423 : W m 96 2 5 → ¬ W m 96 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → ¬ E m 2 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b1 (t := 2) (drops (r := 96) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c424 : E m 3 5 6 → W m 96 3 5 → False :=
  fun a0 a1 => G3 96 3 5 6 lt56 lt69 a0 (f34 h) a1

theorem c425 : E m 0 3 7 → W m 374 1 7 → False :=
  fun a0 a1 => G5 374 0 3 7 lt37 lt79 a0 a1 bitZero bitZero

theorem c426 : E m 0 4 7 → W m 374 1 4 → False :=
  fun a0 a1 => G1 374 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c427 : E m 0 6 7 → W m 374 1 6 → False :=
  fun a0 a1 => G1 374 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c428 : W m 374 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b11 (t := 0) (rises (r := 374) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c429 : E m 1 2 3 → W m 374 2 2 → ¬ W m 374 1 3 → False :=
  fun a0 a1 a2 => G1 374 1 2 3 lt23 lt39 a0 a1 a2

theorem c430 : E m 1 3 4 → W m 374 2 4 → ¬ W m 374 1 3 → ¬ W m 374 1 4 → False :=
  fun a0 a1 a2 a3 => G5 374 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c431 : E m 1 4 6 → W m 374 2 4 → ¬ W m 374 1 6 → False :=
  fun a0 a1 a2 => G1 374 1 4 6 lt46 lt69 a0 a1 a2

theorem c432 : E m 1 4 7 → W m 374 2 4 → ¬ W m 374 1 7 → False :=
  fun a0 a1 a2 => G1 374 1 4 7 lt47 lt79 a0 a1 a2

theorem c433 : E m 2 2 4 → W m 374 3 4 → ¬ W m 374 2 2 → ¬ W m 374 2 4 → False :=
  fun a0 a1 a2 a3 => G5 374 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c434 : E m 2 4 5 → W m 374 3 4 → ¬ W m 374 2 4 → False :=
  fun a0 a1 a2 => G0 374 2 4 5 lt45 lt59 a0 a1 a2

theorem c435 : ¬ W m 374 2 4 → W m 374 3 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 2) (rises (r := 374) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c436 : E m 3 3 4 → ¬ W m 374 3 4 → False :=
  fun a0 a1 => G1 374 3 3 4 lt34 lt49 a0 (f35 h) a1

theorem c437 : E m 0 1 3 → ¬ W m 403 1 3 → False :=
  fun a0 a1 => G3 403 0 1 3 lt13 lt39 a0 a1 rfl

theorem c438 : ¬ W m 403 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b16 (t := 0) (drops (r := 403) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c439 : E m 1 3 4 → ¬ W m 403 2 3 → W m 403 1 3 → W m 403 1 4 → False :=
  fun a0 a1 a2 a3 => G2 403 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c440 : W m 403 2 3 → ¬ W m 403 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b31 (t := 2) (drops (r := 403) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c441 : W m 403 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → ¬ E m 3 3 6 → False :=
  fun a0 a1 a2 a3 => b31 (t := 3) (drops (r := 403) (i := 3) (b := 6) (by decide) (by decide) a0 (f36 h)) a1 a2 a3

theorem c442 : E m 0 4 7 → W m 372 1 4 → False :=
  fun a0 a1 => G1 372 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c443 : W m 372 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b30 (t := 0) (rises (r := 372) (i := 3) (b := 2) (by decide) (by decide) bitZero a0) a1

theorem c444 : E m 1 3 4 → W m 372 2 4 → ¬ W m 372 1 3 → ¬ W m 372 1 4 → False :=
  fun a0 a1 a2 a3 => G5 372 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c445 : ¬ W m 372 2 4 → W m 372 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b29 (t := 2) (rises (r := 372) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c446 : E m 3 4 5 → ¬ W m 372 3 4 → False :=
  fun a0 a1 => G0 372 3 4 5 lt45 lt59 a0 (f37 h) a1

theorem c447 : ¬ W m 372 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b29 (t := 3) (rises (r := 372) (i := 4) (b := 2) (by decide) (by decide) a0 (f37 h)) a1 a2

theorem c448 : ¬ W m 416 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b17 (t := 0) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c449 : W m 416 1 5 → ¬ W m 416 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b17 (t := 1) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c450 : W m 416 2 5 → ¬ W m 416 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b17 (t := 2) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c451 : W m 416 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b17 (t := 3) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 (f38 h)) a1

theorem c452 : E m 0 4 5 → ¬ W m 272 1 5 → False :=
  fun a0 a1 => G3 272 0 4 5 lt45 lt59 a0 a1 rfl

theorem c453 : E m 0 4 6 → ¬ W m 272 1 6 → False :=
  fun a0 a1 => G3 272 0 4 6 lt46 lt69 a0 a1 rfl

theorem c454 : ¬ W m 272 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b13 (t := 0) (drops (r := 272) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c455 : E m 1 4 5 → ¬ W m 272 2 5 → W m 272 1 4 → False :=
  fun a0 a1 a2 => G3 272 1 4 5 lt45 lt59 a0 a1 a2

theorem c456 : E m 1 4 6 → ¬ W m 272 2 6 → W m 272 1 4 → False :=
  fun a0 a1 a2 => G3 272 1 4 6 lt46 lt69 a0 a1 a2

theorem c457 : E m 1 5 6 → ¬ W m 272 2 6 → W m 272 1 5 → False :=
  fun a0 a1 a2 => G3 272 1 5 6 lt56 lt69 a0 a1 a2

theorem c458 : E m 1 5 6 → ¬ W m 272 2 6 → W m 272 1 6 → False :=
  fun a0 a1 a2 => G4 272 1 5 6 lt56 lt69 a0 a1 a2

theorem c459 : W m 272 1 4 → ¬ W m 272 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b13 (t := 1) (drops (r := 272) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c460 : E m 2 4 5 → ¬ W m 272 3 5 → W m 272 2 4 → False :=
  fun a0 a1 a2 => G3 272 2 4 5 lt45 lt59 a0 a1 a2

theorem c461 : E m 2 4 5 → ¬ W m 272 3 5 → W m 272 2 5 → False :=
  fun a0 a1 a2 => G4 272 2 4 5 lt45 lt59 a0 a1 a2

theorem c462 : E m 2 4 6 → ¬ W m 272 3 6 → W m 272 2 4 → False :=
  fun a0 a1 a2 => G3 272 2 4 6 lt46 lt69 a0 a1 a2

theorem c463 : E m 2 5 6 → ¬ W m 272 3 6 → W m 272 2 5 → False :=
  fun a0 a1 a2 => G3 272 2 5 6 lt56 lt69 a0 a1 a2

theorem c464 : W m 272 2 5 → ¬ W m 272 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → False :=
  fun a0 a1 a2 a3 => b21 (t := 2) (drops (r := 272) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c465 : W m 272 2 6 → ¬ W m 272 3 6 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 => b19 (t := 2) (drops (r := 272) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c466 : E m 3 5 6 → W m 272 3 5 → False :=
  fun a0 a1 => G3 272 3 5 6 lt56 lt69 a0 (f39 h) a1

theorem c467 : E m 3 5 6 → W m 272 3 6 → False :=
  fun a0 a1 => G4 272 3 5 6 lt56 lt69 a0 (f39 h) a1

theorem c468 : W m 272 3 6 → ¬ E m 3 6 7 → False :=
  fun a0 a1 => b19 (t := 3) (drops (r := 272) (i := 6) (b := 7) (by decide) (by decide) a0 (f39 h)) a1

theorem c469 : E m 0 2 5 → W m 387 1 5 → False :=
  fun a0 a1 => G5 387 0 2 5 lt25 lt59 a0 a1 bitZero bitZero

theorem c470 : E m 0 3 4 → W m 387 1 4 → False :=
  fun a0 a1 => G5 387 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c471 : E m 0 5 6 → W m 387 1 5 → False :=
  fun a0 a1 => G0 387 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c472 : E m 1 4 5 → W m 387 2 5 → ¬ W m 387 1 4 → ¬ W m 387 1 5 → False :=
  fun a0 a1 a2 a3 => G5 387 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c473 : ¬ W m 387 2 5 → W m 387 3 5 → ¬ E m 2 0 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b32 (t := 2) (rises (r := 387) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c474 : E m 3 5 6 → ¬ W m 387 3 5 → False :=
  fun a0 a1 => G0 387 3 5 6 lt56 lt69 a0 (f40 h) a1

theorem c475 : E m 0 3 4 → ¬ W m 104 1 4 → False :=
  fun a0 a1 => G3 104 0 3 4 lt34 lt49 a0 a1 rfl

theorem c476 : E m 0 5 6 → ¬ W m 104 1 5 → False :=
  fun a0 a1 => G2 104 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c477 : E m 1 4 5 → ¬ W m 104 2 4 → W m 104 1 4 → W m 104 1 5 → False :=
  fun a0 a1 a2 a3 => G2 104 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c478 : W m 104 2 4 → ¬ W m 104 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → ¬ E m 2 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b0 (t := 2) (drops (r := 104) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c479 : E m 3 4 5 → W m 104 3 4 → False :=
  fun a0 a1 => G3 104 3 4 5 lt45 lt59 a0 (f41 h) a1

theorem c480 : E m 0 3 4 → W m 488 1 3 → False :=
  fun a0 a1 => G1 488 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c481 : ¬ W m 488 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b24 (t := 0) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c482 : W m 488 1 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b12 (t := 0) (rises (r := 488) (i := 4) (b := 3) (by decide) (by decide) bitZero a0) a1

theorem c483 : E m 1 3 4 → W m 488 2 3 → ¬ W m 488 1 4 → False :=
  fun a0 a1 a2 => G1 488 1 3 4 lt34 lt49 a0 a1 a2

theorem c484 : W m 488 1 3 → ¬ W m 488 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b24 (t := 1) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c485 : ¬ W m 488 1 3 → W m 488 2 3 → False :=
  fun a0 a1 => b33 (t := 1) (rises (r := 488) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c486 : W m 488 2 3 → ¬ W m 488 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b24 (t := 2) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c487 : W m 488 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b24 (t := 3) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 (f42 h)) a1

theorem c488 : E m 0 4 5 → ¬ W m 116 1 4 → False :=
  fun a0 a1 => G2 116 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c489 : E m 0 4 5 → ¬ W m 116 1 5 → False :=
  fun a0 a1 => G3 116 0 4 5 lt45 lt59 a0 a1 rfl

theorem c490 : E m 1 4 5 → ¬ W m 116 2 4 → W m 116 1 4 → W m 116 1 5 → False :=
  fun a0 a1 a2 a3 => G2 116 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c491 : E m 2 2 4 → ¬ W m 116 3 4 → W m 116 2 4 → False :=
  fun a0 a1 a2 => G4 116 2 2 4 lt24 lt49 a0 a1 a2

theorem c492 : E m 3 3 4 → W m 116 3 4 → False :=
  fun a0 a1 => G4 116 3 3 4 lt34 lt49 a0 (f43 h) a1

theorem c493 : E m 0 1 6 → ¬ W m 306 1 6 → False :=
  fun a0 a1 => G3 306 0 1 6 lt16 lt69 a0 a1 rfl

theorem c494 : E m 0 4 5 → ¬ W m 306 1 4 → False :=
  fun a0 a1 => G2 306 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c495 : E m 0 4 5 → ¬ W m 306 1 5 → False :=
  fun a0 a1 => G3 306 0 4 5 lt45 lt59 a0 a1 rfl

theorem c496 : E m 1 1 4 → ¬ W m 306 2 4 → W m 306 1 4 → False :=
  fun a0 a1 a2 => G4 306 1 1 4 lt14 lt49 a0 a1 a2

theorem c497 : E m 1 2 4 → ¬ W m 306 2 4 → W m 306 1 4 → False :=
  fun a0 a1 a2 => G4 306 1 2 4 lt24 lt49 a0 a1 a2

theorem c498 : E m 1 4 5 → ¬ W m 306 2 4 → W m 306 1 4 → W m 306 1 5 → False :=
  fun a0 a1 a2 a3 => G2 306 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c499 : E m 1 4 6 → ¬ W m 306 2 4 → W m 306 1 4 → W m 306 1 6 → False :=
  fun a0 a1 a2 a3 => G2 306 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c500 : W m 306 1 4 → ¬ W m 306 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b13 (t := 1) (drops (r := 306) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c501 : E m 2 1 4 → ¬ W m 306 3 4 → W m 306 2 4 → False :=
  fun a0 a1 a2 => G4 306 2 1 4 lt14 lt49 a0 a1 a2

theorem c502 : E m 2 2 4 → ¬ W m 306 3 4 → W m 306 2 4 → False :=
  fun a0 a1 a2 => G4 306 2 2 4 lt24 lt49 a0 a1 a2

theorem c503 : E m 3 3 4 → W m 306 3 4 → False :=
  fun a0 a1 => G4 306 3 3 4 lt34 lt49 a0 (f44 h) a1

theorem c504 : E m 0 1 2 → W m 498 1 1 → False :=
  fun a0 a1 => G1 498 0 1 2 lt12 lt29 a0 a1 bitZero

theorem c505 : E m 0 1 2 → ¬ W m 498 1 2 → False :=
  fun a0 a1 => G3 498 0 1 2 lt12 lt29 a0 a1 rfl

theorem c506 : ¬ W m 498 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → False :=
  fun a0 a1 a2 => b34 (t := 0) (drops (r := 498) (i := 1) (b := 3) (by decide) (by decide) rfl a0) a1 a2

theorem c507 : E m 1 1 2 → ¬ W m 498 2 2 → W m 498 1 1 → False :=
  fun a0 a1 a2 => G3 498 1 1 2 lt12 lt29 a0 a1 a2

theorem c508 : W m 498 1 2 → ¬ W m 498 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b27 (t := 1) (drops (r := 498) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c509 : W m 498 2 2 → ¬ W m 498 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b27 (t := 2) (drops (r := 498) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c510 : W m 498 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b27 (t := 3) (drops (r := 498) (i := 2) (b := 3) (by decide) (by decide) a0 (f45 h)) a1

theorem c511 : E m 0 2 3 → W m 483 1 3 → False :=
  fun a0 a1 => G5 483 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c512 : E m 0 3 4 → W m 483 1 4 → False :=
  fun a0 a1 => G5 483 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c513 : W m 483 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b6 (t := 0) (rises (r := 483) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c514 : E m 1 3 4 → W m 483 2 4 → ¬ W m 483 1 3 → ¬ W m 483 1 4 → False :=
  fun a0 a1 a2 a3 => G5 483 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c515 : ¬ W m 483 1 4 → W m 483 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b6 (t := 1) (rises (r := 483) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c516 : ¬ W m 483 2 4 → W m 483 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b6 (t := 2) (rises (r := 483) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c517 : E m 3 3 4 → ¬ W m 483 3 4 → False :=
  fun a0 a1 => G1 483 3 3 4 lt34 lt49 a0 (f46 h) a1

theorem c518 : E m 0 1 3 → ¬ W m 466 1 3 → False :=
  fun a0 a1 => G3 466 0 1 3 lt13 lt39 a0 a1 rfl

theorem c519 : E m 0 2 3 → W m 466 1 3 → False :=
  fun a0 a1 => G5 466 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c520 : E m 0 4 5 → W m 466 1 4 → False :=
  fun a0 a1 => G1 466 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c521 : ¬ W m 466 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b2 (t := 0) (drops (r := 466) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c522 : E m 1 3 4 → ¬ W m 466 2 3 → W m 466 1 3 → W m 466 1 4 → False :=
  fun a0 a1 a2 a3 => G2 466 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c523 : E m 1 3 4 → W m 466 2 4 → ¬ W m 466 1 3 → ¬ W m 466 1 4 → False :=
  fun a0 a1 a2 a3 => G5 466 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c524 : W m 466 2 3 → ¬ W m 466 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b35 (t := 2) (drops (r := 466) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c525 : ¬ W m 466 2 4 → W m 466 3 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 2) (rises (r := 466) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c526 : E m 3 4 5 → ¬ W m 466 3 4 → False :=
  fun a0 a1 => G0 466 3 4 5 lt45 lt59 a0 (f47 h) a1

theorem c527 : W m 466 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b35 (t := 3) (drops (r := 466) (i := 3) (b := 5) (by decide) (by decide) a0 (f48 h)) a1 a2

theorem c528 : E m 0 4 6 → W m 434 1 4 → False :=
  fun a0 a1 => G1 434 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c529 : W m 434 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b11 (t := 0) (rises (r := 434) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c530 : E m 1 3 4 → W m 434 2 4 → ¬ W m 434 1 3 → ¬ W m 434 1 4 → False :=
  fun a0 a1 a2 a3 => G5 434 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c531 : E m 2 4 5 → W m 434 3 4 → ¬ W m 434 2 4 → False :=
  fun a0 a1 a2 => G0 434 2 4 5 lt45 lt59 a0 a1 a2

theorem c532 : ¬ W m 434 2 4 → W m 434 3 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 2) (rises (r := 434) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c533 : E m 3 4 5 → ¬ W m 434 3 4 → False :=
  fun a0 a1 => G0 434 3 4 5 lt45 lt59 a0 (f49 h) a1

theorem c534 : E m 3 4 6 → ¬ W m 434 3 4 → False :=
  fun a0 a1 => G0 434 3 4 6 lt46 lt69 a0 (f49 h) a1

theorem c535 : E m 0 4 5 → W m 471 1 4 → False :=
  fun a0 a1 => G1 471 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c536 : W m 471 1 5 → ¬ E m 0 0 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b32 (t := 0) (rises (r := 471) (i := 5) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c537 : E m 1 4 5 → W m 471 2 4 → ¬ W m 471 1 5 → False :=
  fun a0 a1 a2 => G1 471 1 4 5 lt45 lt59 a0 a1 a2

theorem c538 : ¬ W m 471 1 4 → W m 471 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b6 (t := 1) (rises (r := 471) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c539 : E m 2 2 4 → W m 471 3 2 → ¬ W m 471 2 4 → False :=
  fun a0 a1 a2 => G1 471 2 2 4 lt24 lt49 a0 a1 a2

theorem c540 : E m 2 3 4 → W m 471 3 3 → ¬ W m 471 2 4 → False :=
  fun a0 a1 a2 => G1 471 2 3 4 lt34 lt49 a0 a1 a2

theorem c541 : E m 2 4 5 → W m 471 3 4 → ¬ W m 471 2 4 → False :=
  fun a0 a1 a2 => G0 471 2 4 5 lt45 lt59 a0 a1 a2

theorem c542 : E m 3 2 3 → ¬ W m 471 3 2 → False :=
  fun a0 a1 => G0 471 3 2 3 lt23 lt39 a0 (f50 h) a1

theorem c543 : E m 3 2 3 → ¬ W m 471 3 3 → False :=
  fun a0 a1 => G1 471 3 2 3 lt23 lt39 a0 (f50 h) a1

theorem c544 : E m 3 2 4 → ¬ W m 471 3 2 → False :=
  fun a0 a1 => G0 471 3 2 4 lt24 lt49 a0 (f50 h) a1

theorem c545 : E m 3 2 4 → ¬ W m 471 3 4 → False :=
  fun a0 a1 => G1 471 3 2 4 lt24 lt49 a0 (f50 h) a1

theorem c546 : E m 3 2 5 → ¬ W m 471 3 2 → False :=
  fun a0 a1 => G0 471 3 2 5 lt25 lt59 a0 (f50 h) a1

theorem c547 : E m 3 3 4 → ¬ W m 471 3 4 → False :=
  fun a0 a1 => G1 471 3 3 4 lt34 lt49 a0 (f51 h) a1

theorem c548 : E m 0 1 3 → ¬ W m 386 1 3 → False :=
  fun a0 a1 => G3 386 0 1 3 lt13 lt39 a0 a1 rfl

theorem c549 : E m 1 3 4 → ¬ W m 386 2 4 → W m 386 1 3 → False :=
  fun a0 a1 a2 => G3 386 1 3 4 lt34 lt49 a0 a1 a2

theorem c550 : W m 386 2 4 → ¬ W m 386 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b16 (t := 2) (drops (r := 386) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c551 : E m 3 4 5 → W m 386 3 4 → False :=
  fun a0 a1 => G3 386 3 4 5 lt45 lt59 a0 (f52 h) a1

theorem c552 : E m 0 4 5 → ¬ W m 368 1 4 → False :=
  fun a0 a1 => G2 368 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c553 : E m 0 4 5 → ¬ W m 368 1 5 → False :=
  fun a0 a1 => G3 368 0 4 5 lt45 lt59 a0 a1 rfl

theorem c554 : E m 0 4 6 → ¬ W m 368 1 4 → False :=
  fun a0 a1 => G2 368 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c555 : E m 0 5 6 → ¬ W m 368 1 5 → False :=
  fun a0 a1 => G2 368 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c556 : E m 0 6 7 → W m 368 1 6 → False :=
  fun a0 a1 => G1 368 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c557 : ¬ W m 368 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b13 (t := 0) (drops (r := 368) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c558 : ¬ W m 368 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b21 (t := 0) (drops (r := 368) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c559 : ¬ W m 368 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b19 (t := 0) (drops (r := 368) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c560 : E m 1 4 5 → ¬ W m 368 2 4 → W m 368 1 4 → W m 368 1 5 → False :=
  fun a0 a1 a2 a3 => G2 368 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c561 : E m 1 4 6 → ¬ W m 368 2 4 → W m 368 1 4 → W m 368 1 6 → False :=
  fun a0 a1 a2 a3 => G2 368 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c562 : E m 1 5 6 → ¬ W m 368 2 5 → W m 368 1 5 → W m 368 1 6 → False :=
  fun a0 a1 a2 a3 => G2 368 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c563 : W m 368 1 4 → ¬ W m 368 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b13 (t := 1) (drops (r := 368) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c564 : W m 368 1 5 → ¬ W m 368 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → False :=
  fun a0 a1 a2 a3 => b21 (t := 1) (drops (r := 368) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c565 : ¬ W m 368 1 6 → W m 368 2 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 => b15 (t := 1) (rises (r := 368) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c566 : E m 2 4 5 → ¬ W m 368 3 4 → W m 368 2 4 → W m 368 2 5 → False :=
  fun a0 a1 a2 a3 => G2 368 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c567 : W m 368 2 4 → ¬ W m 368 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b13 (t := 2) (drops (r := 368) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c568 : ¬ W m 368 2 6 → W m 368 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 => b15 (t := 2) (rises (r := 368) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c569 : E m 3 5 6 → ¬ W m 368 3 6 → False :=
  fun a0 a1 => G1 368 3 5 6 lt56 lt69 a0 (f53 h) a1

theorem c570 : W m 368 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → ¬ E m 3 4 7 → False :=
  fun a0 a1 a2 a3 => b13 (t := 3) (drops (r := 368) (i := 4) (b := 7) (by decide) (by decide) a0 (f54 h)) a1 a2 a3

theorem c571 : E m 0 2 7 → W m 378 1 7 → False :=
  fun a0 a1 => G5 378 0 2 7 lt27 lt79 a0 a1 bitZero bitZero

theorem c572 : E m 1 4 7 → W m 378 2 4 → ¬ W m 378 1 7 → False :=
  fun a0 a1 a2 => G1 378 1 4 7 lt47 lt79 a0 a1 a2

theorem c573 : ¬ W m 378 2 4 → W m 378 3 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 2) (rises (r := 378) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c574 : E m 3 3 4 → ¬ W m 378 3 4 → False :=
  fun a0 a1 => G1 378 3 3 4 lt34 lt49 a0 (f55 h) a1

theorem c575 : E m 0 2 3 → ¬ W m 468 1 3 → False :=
  fun a0 a1 => G3 468 0 2 3 lt23 lt39 a0 a1 rfl

theorem c576 : E m 0 3 4 → W m 468 1 3 → False :=
  fun a0 a1 => G0 468 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c577 : E m 0 4 5 → W m 468 1 4 → False :=
  fun a0 a1 => G1 468 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c578 : W m 468 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b30 (t := 0) (rises (r := 468) (i := 3) (b := 2) (by decide) (by decide) bitZero a0) a1

theorem c579 : ¬ W m 468 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b2 (t := 0) (drops (r := 468) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c580 : W m 468 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 => b25 (t := 0) (rises (r := 468) (i := 5) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c581 : E m 1 2 3 → W m 468 2 2 → ¬ W m 468 1 3 → False :=
  fun a0 a1 a2 => G1 468 1 2 3 lt23 lt39 a0 a1 a2

theorem c582 : E m 1 3 4 → ¬ W m 468 2 3 → W m 468 1 3 → W m 468 1 4 → False :=
  fun a0 a1 a2 a3 => G2 468 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c583 : E m 1 3 4 → W m 468 2 4 → ¬ W m 468 1 3 → ¬ W m 468 1 4 → False :=
  fun a0 a1 a2 a3 => G5 468 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c584 : E m 1 4 5 → W m 468 2 4 → ¬ W m 468 1 5 → False :=
  fun a0 a1 a2 => G1 468 1 4 5 lt45 lt59 a0 a1 a2

theorem c585 : ¬ W m 468 1 4 → W m 468 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b29 (t := 1) (rises (r := 468) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c586 : E m 2 2 4 → W m 468 3 4 → ¬ W m 468 2 2 → ¬ W m 468 2 4 → False :=
  fun a0 a1 a2 a3 => G5 468 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c587 : E m 2 4 5 → W m 468 3 4 → ¬ W m 468 2 4 → False :=
  fun a0 a1 a2 => G0 468 2 4 5 lt45 lt59 a0 a1 a2

theorem c588 : W m 468 2 3 → ¬ W m 468 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b35 (t := 2) (drops (r := 468) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c589 : ¬ W m 468 2 4 → W m 468 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b29 (t := 2) (rises (r := 468) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c590 : E m 3 4 5 → ¬ W m 468 3 4 → False :=
  fun a0 a1 => G0 468 3 4 5 lt45 lt59 a0 (f56 h) a1

theorem c591 : W m 468 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b35 (t := 3) (drops (r := 468) (i := 3) (b := 5) (by decide) (by decide) a0 (f57 h)) a1 a2

theorem c592 : ¬ W m 468 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b29 (t := 3) (rises (r := 468) (i := 4) (b := 2) (by decide) (by decide) a0 (f56 h)) a1 a2

theorem c593 : E m 0 1 5 → ¬ W m 402 1 5 → False :=
  fun a0 a1 => G3 402 0 1 5 lt15 lt59 a0 a1 rfl

theorem c594 : ¬ W m 402 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b16 (t := 0) (drops (r := 402) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c595 : E m 1 4 5 → ¬ W m 402 2 4 → W m 402 1 4 → W m 402 1 5 → False :=
  fun a0 a1 a2 a3 => G2 402 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c596 : W m 402 1 4 → ¬ W m 402 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b16 (t := 1) (drops (r := 402) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c597 : E m 2 1 4 → ¬ W m 402 3 4 → W m 402 2 4 → False :=
  fun a0 a1 a2 => G4 402 2 1 4 lt14 lt49 a0 a1 a2

theorem c598 : W m 402 2 4 → ¬ W m 402 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b16 (t := 2) (drops (r := 402) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c599 : E m 3 3 4 → W m 402 3 4 → False :=
  fun a0 a1 => G4 402 3 3 4 lt34 lt49 a0 (f58 h) a1

theorem c600 : ¬ W m 16 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → ¬ E m 0 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b0 (t := 0) (drops (r := 16) (i := 4) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c601 : E m 1 4 5 → ¬ W m 16 2 5 → W m 16 1 4 → False :=
  fun a0 a1 a2 => G3 16 1 4 5 lt45 lt59 a0 a1 a2

theorem c602 : W m 16 1 4 → ¬ W m 16 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b0 (t := 1) (drops (r := 16) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c603 : E m 2 4 6 → ¬ W m 16 3 6 → W m 16 2 4 → False :=
  fun a0 a1 a2 => G3 16 2 4 6 lt46 lt69 a0 a1 a2

theorem c604 : E m 2 5 6 → ¬ W m 16 3 6 → W m 16 2 5 → False :=
  fun a0 a1 a2 => G3 16 2 5 6 lt56 lt69 a0 a1 a2

theorem c605 : E m 3 6 7 → W m 16 3 6 → False :=
  fun a0 a1 => G3 16 3 6 7 lt67 lt79 a0 (f59 h) a1

theorem c606 : E m 0 4 6 → ¬ W m 84 1 4 → False :=
  fun a0 a1 => G2 84 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c607 : E m 1 3 4 → ¬ W m 84 2 4 → W m 84 1 4 → False :=
  fun a0 a1 a2 => G4 84 1 3 4 lt34 lt49 a0 a1 a2

theorem c608 : E m 2 2 4 → ¬ W m 84 3 4 → W m 84 2 4 → False :=
  fun a0 a1 a2 => G4 84 2 2 4 lt24 lt49 a0 a1 a2

theorem c609 : E m 2 4 5 → ¬ W m 84 3 5 → W m 84 2 4 → False :=
  fun a0 a1 a2 => G3 84 2 4 5 lt45 lt59 a0 a1 a2

theorem c610 : E m 3 3 5 → W m 84 3 5 → False :=
  fun a0 a1 => G4 84 3 3 5 lt35 lt59 a0 (f60 h) a1

theorem c611 : E m 3 4 5 → W m 84 3 4 → False :=
  fun a0 a1 => G3 84 3 4 5 lt45 lt59 a0 (f60 h) a1

theorem c612 : E m 0 4 6 → ¬ W m 80 1 4 → False :=
  fun a0 a1 => G2 80 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c613 : E m 0 6 7 → ¬ W m 80 1 7 → False :=
  fun a0 a1 => G3 80 0 6 7 lt67 lt79 a0 a1 rfl

theorem c614 : ¬ W m 80 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → ¬ E m 0 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b0 (t := 0) (drops (r := 80) (i := 4) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c615 : ¬ W m 80 1 6 → ¬ E m 0 6 7 → ¬ E m 0 6 8 → False :=
  fun a0 a1 a2 => b36 (t := 0) (drops (r := 80) (i := 6) (b := 8) (by decide) (by decide) rfl a0) a1 a2

theorem c616 : E m 1 4 5 → ¬ W m 80 2 5 → W m 80 1 4 → False :=
  fun a0 a1 a2 => G3 80 1 4 5 lt45 lt59 a0 a1 a2

theorem c617 : E m 1 4 6 → ¬ W m 80 2 4 → W m 80 1 4 → W m 80 1 6 → False :=
  fun a0 a1 a2 a3 => G2 80 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c618 : E m 1 4 7 → ¬ W m 80 2 4 → W m 80 1 4 → W m 80 1 7 → False :=
  fun a0 a1 a2 a3 => G2 80 1 4 7 lt47 lt79 a0 a1 a2 a3

theorem c619 : W m 80 1 4 → ¬ W m 80 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b0 (t := 1) (drops (r := 80) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c620 : E m 2 4 5 → ¬ W m 80 3 5 → W m 80 2 4 → False :=
  fun a0 a1 a2 => G3 80 2 4 5 lt45 lt59 a0 a1 a2

theorem c621 : W m 80 2 5 → ¬ W m 80 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → ¬ E m 2 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b1 (t := 2) (drops (r := 80) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c622 : E m 3 5 6 → W m 80 3 5 → False :=
  fun a0 a1 => G3 80 3 5 6 lt56 lt69 a0 (f61 h) a1

theorem c623 : E m 0 2 4 → W m 482 1 4 → False :=
  fun a0 a1 => G5 482 0 2 4 lt24 lt49 a0 a1 bitZero bitZero

theorem c624 : E m 0 3 4 → W m 482 1 4 → False :=
  fun a0 a1 => G5 482 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c625 : W m 482 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b11 (t := 0) (rises (r := 482) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c626 : W m 482 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b10 (t := 0) (rises (r := 482) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c627 : E m 1 3 4 → W m 482 2 4 → ¬ W m 482 1 3 → ¬ W m 482 1 4 → False :=
  fun a0 a1 a2 a3 => G5 482 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c628 : ¬ W m 482 1 4 → W m 482 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 1) (rises (r := 482) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c629 : ¬ W m 482 2 4 → W m 482 3 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 2) (rises (r := 482) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c630 : ¬ W m 482 3 4 → ¬ E m 3 1 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 a3 => b10 (t := 3) (rises (r := 482) (i := 4) (b := 1) (by decide) (by decide) a0 (f62 h)) a1 a2 a3

theorem c631 : E m 0 1 4 → ¬ W m 338 1 1 → False :=
  fun a0 a1 => G2 338 0 1 4 lt14 lt49 a0 a1 rfl rfl

theorem c632 : E m 0 4 6 → ¬ W m 338 1 4 → False :=
  fun a0 a1 => G2 338 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c633 : E m 0 4 6 → ¬ W m 338 1 6 → False :=
  fun a0 a1 => G3 338 0 4 6 lt46 lt69 a0 a1 rfl

theorem c634 : ¬ W m 338 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b13 (t := 0) (drops (r := 338) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c635 : ¬ W m 338 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b19 (t := 0) (drops (r := 338) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c636 : E m 1 1 5 → ¬ W m 338 2 5 → W m 338 1 1 → False :=
  fun a0 a1 a2 => G3 338 1 1 5 lt15 lt59 a0 a1 a2

theorem c637 : E m 1 4 6 → ¬ W m 338 2 4 → W m 338 1 4 → W m 338 1 6 → False :=
  fun a0 a1 a2 a3 => G2 338 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c638 : W m 338 1 4 → ¬ W m 338 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b13 (t := 1) (drops (r := 338) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c639 : E m 2 1 4 → ¬ W m 338 3 4 → W m 338 2 4 → False :=
  fun a0 a1 a2 => G4 338 2 1 4 lt14 lt49 a0 a1 a2

theorem c640 : E m 2 4 5 → ¬ W m 338 3 4 → W m 338 2 4 → W m 338 2 5 → False :=
  fun a0 a1 a2 a3 => G2 338 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c641 : E m 3 3 4 → W m 338 3 4 → False :=
  fun a0 a1 => G4 338 3 3 4 lt34 lt49 a0 (f63 h) a1

theorem c642 : E m 0 1 4 → ¬ W m 354 1 4 → False :=
  fun a0 a1 => G3 354 0 1 4 lt14 lt49 a0 a1 rfl

theorem c643 : E m 0 3 4 → W m 354 1 4 → False :=
  fun a0 a1 => G5 354 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c644 : E m 0 5 6 → ¬ W m 354 1 5 → False :=
  fun a0 a1 => G2 354 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c645 : E m 0 5 7 → W m 354 1 5 → False :=
  fun a0 a1 => G1 354 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c646 : ¬ W m 354 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b19 (t := 0) (drops (r := 354) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c647 : E m 1 2 5 → ¬ W m 354 2 5 → W m 354 1 5 → False :=
  fun a0 a1 a2 => G4 354 1 2 5 lt25 lt59 a0 a1 a2

theorem c648 : E m 1 3 5 → ¬ W m 354 2 5 → W m 354 1 5 → False :=
  fun a0 a1 a2 => G4 354 1 3 5 lt35 lt59 a0 a1 a2

theorem c649 : E m 1 4 5 → ¬ W m 354 2 4 → W m 354 1 4 → W m 354 1 5 → False :=
  fun a0 a1 a2 a3 => G2 354 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c650 : E m 1 4 5 → ¬ W m 354 2 5 → W m 354 1 4 → False :=
  fun a0 a1 a2 => G3 354 1 4 5 lt45 lt59 a0 a1 a2

theorem c651 : E m 1 4 5 → W m 354 2 5 → ¬ W m 354 1 4 → ¬ W m 354 1 5 → False :=
  fun a0 a1 a2 a3 => G5 354 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c652 : E m 1 4 6 → ¬ W m 354 2 4 → W m 354 1 4 → W m 354 1 6 → False :=
  fun a0 a1 a2 a3 => G2 354 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c653 : E m 2 3 4 → ¬ W m 354 3 4 → W m 354 2 4 → False :=
  fun a0 a1 a2 => G4 354 2 3 4 lt34 lt49 a0 a1 a2

theorem c654 : E m 2 4 5 → ¬ W m 354 3 4 → W m 354 2 4 → W m 354 2 5 → False :=
  fun a0 a1 a2 a3 => G2 354 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c655 : E m 2 5 7 → W m 354 3 5 → ¬ W m 354 2 5 → False :=
  fun a0 a1 a2 => G0 354 2 5 7 lt57 lt79 a0 a1 a2

theorem c656 : E m 2 5 7 → ¬ W m 354 3 7 → W m 354 2 5 → False :=
  fun a0 a1 a2 => G3 354 2 5 7 lt57 lt79 a0 a1 a2

theorem c657 : E m 3 3 4 → W m 354 3 4 → False :=
  fun a0 a1 => G4 354 3 3 4 lt34 lt49 a0 (f64 h) a1

theorem c658 : E m 3 4 5 → W m 354 3 4 → W m 354 3 5 → False :=
  fun a0 a1 a2 => G2 354 3 4 5 lt45 lt59 a0 (f64 h) a1 a2

theorem c659 : E m 3 4 6 → W m 354 3 4 → W m 354 3 6 → False :=
  fun a0 a1 a2 => G2 354 3 4 6 lt46 lt69 a0 (f64 h) a1 a2

theorem c660 : E m 3 4 7 → W m 354 3 4 → W m 354 3 7 → False :=
  fun a0 a1 a2 => G2 354 3 4 7 lt47 lt79 a0 (f64 h) a1 a2

theorem c661 : E m 3 5 6 → ¬ W m 354 3 5 → False :=
  fun a0 a1 => G0 354 3 5 6 lt56 lt69 a0 (f65 h) a1

theorem c662 : E m 3 5 6 → ¬ W m 354 3 6 → False :=
  fun a0 a1 => G1 354 3 5 6 lt56 lt69 a0 (f65 h) a1

theorem c663 : W m 354 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → ¬ E m 3 4 7 → False :=
  fun a0 a1 a2 a3 => b13 (t := 3) (drops (r := 354) (i := 4) (b := 7) (by decide) (by decide) a0 (f64 h)) a1 a2 a3

theorem c664 : W m 354 3 4 → W m 354 3 5 → W m 354 3 6 → W m 354 3 7 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c658 h · a0 a1)
    have u1 := (c659 h · a0 a2)
    have u2 := (c660 h · a0 a3)
    exact c663 h a0 u0 u1 u2

theorem c665 : W m 498 1 1 → ¬ W m 506 2 1 → ¬ W m 498 2 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c504 h · a0)
    have u1 := (c507 h · a2 a0)
    have u2 := yes (c324 h · u0)
    exact c325 h u2 a1 u1

theorem c666 : E m 0 3 4 → ¬ W m 360 2 4 → ¬ W m 464 2 4 → ¬ W m 432 2 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c21 h a0 ·)
    have u1 := (c22 h a0 ·)
    have u2 := yes (c181 h a0 ·)
    have u3 := yes (c131 h · u0)
    have u4 := yes (c286 h · u0 u1)
    have u5 := yes (c134 h u3 a2 ·)
    have u6 := (c187 h u5 a1 u2 ·)
    have u7 := (c291 h u5 a3 u4 ·)
    have u8 := (c183 h · u6)
    exact c287 h u7 u8

theorem c667 : ¬ E m 0 4 5 → ¬ E m 0 4 6 → W m 470 2 4 → ¬ W m 402 2 4 → ¬ W m 464 2 4 → ¬ W m 432 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c131 h · a0)
    have u1 := yes (c286 h · a0 a1)
    have u2 := yes (c594 h · a0 a1)
    have u3 := yes (c134 h u0 a4 ·)
    have u4 := (c291 h u3 a5 u1 ·)
    have u5 := (c595 h u3 a3 u2 ·)
    have u6 := yes (c160 h u3 a2 ·)
    have u7 := yes (c287 h u4 ·)
    have u8 := (c593 h · u5)
    have u9 := (c155 h · u6)
    have u10 := yes (c157 h u6 u8 · u9 a0)
    exact c30 h u10 u7

theorem c668 : E m 0 4 5 → W m 490 2 4 → ¬ E m 1 3 4 → ¬ E m 0 3 4 → ¬ W m 306 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c13 h · a0)
    have u1 := (c17 h · a0)
    have u2 := yes (c494 h a0 ·)
    have u3 := (c337 h · u0 u1 a3)
    have u4 := (c496 h · a4 u2)
    have u5 := (c497 h · a4 u2)
    exact c345 h u3 a1 u4 u5 a2

theorem c669 : E m 0 4 6 → ¬ W m 466 2 3 → ¬ W m 468 2 3 → ¬ W m 488 2 3 → W m 434 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c22 h · a0)
    have u1 := (c25 h · a0)
    have u2 := (c528 h a0 ·)
    have u3 := yes (c481 h · u0)
    have u4 := yes (c521 h · u1)
    have u5 := yes (c579 h · u1)
    have u6 := yes (c484 h u3 a3 ·)
    have u7 := (c522 h u6 a1 · u4)
    have u8 := (c582 h u6 a2 · u5)
    have u9 := yes (c530 h u6 a4 · u2)
    have u10 := (c518 h · u7)
    have u11 := (c575 h · u8)
    exact c529 h u9 u10 u11

theorem c670 : ¬ E m 0 4 5 → E m 1 3 4 → ¬ E m 0 4 6 → ¬ W m 468 2 3 → E m 2 4 5 → W m 372 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c57 h a1 ·)
    have u1 := (c56 h a1 ·)
    have u2 := (c55 h a1 ·)
    have u3 := yes (c579 h · a0)
    have u4 := yes (c220 h · a0 a2)
    have u5 := (c582 h a1 a3 · u3)
    have u6 := yes (c225 h u4 · u2 u1)
    have u7 := (c575 h · u5)
    have u8 := yes (c228 h a4 · u6)
    have u9 := (c443 h · u7)
    have u10 := yes (c237 h u8 ·)
    have u11 := yes (c444 h a1 a5 u9 ·)
    have u12 := (c466 h u10 ·)
    have u13 := (c442 h · u11)
    have u14 := (c460 h a4 u12 ·)
    have u15 := yes (c454 h · a0 a2 u13)
    exact c459 h u15 u14 u2 u1 u0

theorem c671 : E m 1 3 4 → ¬ W m 432 2 4 → ¬ W m 464 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c55 h a0 ·)
    have u1 := (c56 h a0 ·)
    have u2 := (c134 h · a2 u0)
    have u3 := (c294 h · a1 u0 u1)
    have u4 := yes (c131 h u2 ·)
    exact c282 h u4 u3

theorem c672 : E m 2 4 6 → W m 482 3 4 → ¬ W m 482 2 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c71 h · a0)
    have u1 := (c75 h · a0)
    exact c629 h a2 a1 u0 u1 a3

theorem c673 : E m 0 1 4 → ¬ W m 354 2 4 → ¬ W m 450 2 4 → ¬ W m 432 2 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c13 h a0 ·)
    have u1 := (c14 h a0 ·)
    have u2 := yes (c245 h a0 ·)
    have u3 := yes (c642 h a0 ·)
    have u4 := yes (c286 h · u0 u1)
    have u5 := yes (c252 h u2 a2 ·)
    have u6 := (c649 h u5 a1 u3 ·)
    have u7 := (c291 h u5 a3 u4 ·)
    have u8 := (c644 h · u6)
    exact c287 h u7 u8

theorem c674 : W m 482 1 4 → ¬ E m 0 1 4 → ¬ E m 0 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c623 h · a0)
    exact c626 h a0 a1 u0 a2

theorem c675 : E m 0 5 6 → ¬ W m 490 3 3 → E m 1 4 5 → ¬ E m 0 4 5 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c66 h · a4)
    have u1 := (c26 h · a0)
    have u2 := (c28 h · a0)
    have u3 := (c30 h · a0)
    have u4 := (c31 h · a0)
    have u5 := (c536 h · u1 u2 u3 u4 a3)
    have u6 := (c157 h · u2 u3 u4 a3)
    have u7 := (c537 h a2 · u5)
    have u8 := (c160 h a2 · u6)
    have u9 := (c540 h a4 · u7)
    have u10 := (c164 h a4 · u8)
    have u11 := (c543 h · u9)
    have u12 := (c510 h · u11)
    have u13 := yes (c170 h u10 · u11)
    have u14 := (c509 h · u12 u0)
    have u15 := (c96 h · u13)
    have u16 := yes (c168 h u13 · u10)
    have u17 := yes (c351 h u13 · a1)
    have u18 := (c327 h · u15)
    have u19 := yes (c166 h · u16)
    have u20 := yes (c349 h · u17)
    have u21 := yes (c161 h · u19)
    have u22 := yes (c343 h · u20)
    have u23 := (c154 h · u21)
    have u24 := (c333 h · u22)
    have u25 := (c335 h · u24)
    have u26 := yes (c506 h · u24 u23)
    have u27 := (c338 h · u20 u25)
    have u28 := yes (c665 h u26 · u14)
    have u29 := (c344 h u25 · u27)
    have u30 := yes (c326 h u28 u18 ·)
    exact c346 h u30 u17 u29

theorem c676 : ¬ E m 3 2 3 → ¬ W m 490 3 3 → False :=
  by
    intro a0 a1
    have u0 := yes (c353 h a1 · a0)
    have u1 := (c96 h · u0)
    have u2 := yes (c351 h u0 · a1)
    have u3 := (c327 h · u1)
    have u4 := yes (c349 h · u2)
    have u5 := yes (c343 h · u4)
    have u6 := (c333 h · u5)
    have u7 := yes (c324 h · u6)
    have u8 := (c335 h · u6)
    have u9 := (c338 h · u4 u8)
    have u10 := yes (c325 h u7 · u9)
    have u11 := (c344 h u8 · u9)
    have u12 := yes (c326 h u10 u3 ·)
    exact c346 h u12 u2 u11

theorem c677 : ¬ E m 0 4 5 → E m 2 3 4 → ¬ W m 464 2 4 → ¬ E m 0 2 4 → ¬ W m 432 2 4 → ¬ E m 0 3 4 → ¬ E m 0 1 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c671 h · a4 a2)
    have u1 := (c337 h · a6 a3 a5)
    have u2 := yes (c131 h · a0)
    have u3 := yes (c134 h u2 a2 ·)
    have u4 := (c43 h · u3)
    have u5 := (c47 h · u3)
    have u6 := (c51 h · u3)
    have u7 := (c345 h u1 · u5 u6 u0)
    have u8 := (c348 h a1 · u7)
    have u9 := (c675 h · u8 u3 a0 a1)
    have u10 := yes (c287 h · u9)
    have u11 := (c291 h u3 a4 · u10)
    have u12 := yes (c286 h u11 a0 ·)
    have u13 := (c10 h · u12)
    have u14 := (c172 h · u13 a6 a3 a5)
    have u15 := (c174 h u14 · u4 u5 u6 u0)
    have u16 := (c176 h a1 · u15)
    have u17 := (c178 h · u16)
    exact c676 h u17 u8

theorem c678 : E m 2 3 4 → ¬ W m 464 2 4 → ¬ E m 0 2 4 → ¬ W m 432 2 4 → ¬ E m 0 3 4 → ¬ E m 0 1 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c671 h · a3 a1)
    have u1 := (c337 h · a5 a2 a4)
    have u2 := yes (c677 h · a0 a1 a2 a3 a4 a5)
    have u3 := (c9 h · u2)
    have u4 := yes (c282 h u2 ·)
    have u5 := yes (c283 h u2 ·)
    have u6 := (c172 h · u3 a5 a2 a4)
    have u7 := (c291 h · a3 u4 u5)
    have u8 := yes (c294 h u4 a3 u7 ·)
    have u9 := (c44 h · u8)
    have u10 := (c48 h · u8)
    have u11 := (c52 h · u8)
    have u12 := (c174 h u6 · u9 u10 u11 u0)
    have u13 := (c345 h u1 · u10 u11 u0)
    have u14 := (c176 h a0 · u12)
    have u15 := (c348 h a0 · u13)
    have u16 := (c178 h · u14)
    exact c676 h u16 u15

theorem c679 : ¬ E m 2 2 4 → ¬ E m 2 4 5 → E m 1 4 6 → ¬ W m 368 3 4 → W m 380 3 4 → W m 490 3 4 → ¬ W m 490 2 4 → W m 368 1 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := yes (c418 h · a4 a0 a8)
    have u1 := yes (c350 h a6 a5 · a0 a8)
    have u2 := yes (c414 h a2 u0 ·)
    have u3 := (c71 h u1 ·)
    have u4 := (c72 h u1 ·)
    have u5 := (c410 h · u2)
    have u6 := (c567 h · a3 a1 u3 u4)
    have u7 := yes (c559 h · u5)
    exact c561 h a2 u6 a7 u7

theorem c680 : ¬ E m 0 1 2 → ¬ E m 0 1 6 → ¬ W m 500 2 2 → W m 490 2 2 → ¬ W m 418 2 2 → E m 0 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c27 h · a5)
    have u1 := (c13 h · a5)
    have u2 := (c335 h · a0)
    have u3 := (c340 h · a3 u2)
    have u4 := yes (c344 h u2 a3 ·)
    have u5 := (c397 h · a2 u3)
    have u6 := (c151 h u4 a4 ·)
    have u7 := yes (c396 h u5 ·)
    have u8 := yes (c150 h u6 a0 · u1 u0 a1)
    exact c4 h u8 u7

theorem c681 : E m 1 4 6 → ¬ W m 490 2 4 → E m 0 4 5 → ¬ E m 2 3 4 → ¬ E m 3 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c21 h · a2)
    have u1 := yes (c481 h · u0)
    have u2 := yes (c336 h · u0)
    have u3 := (c342 h · a1 u2)
    have u4 := yes (c484 h u1 · u3)
    have u5 := yes (c486 h u4 · a3)
    have u6 := yes (c487 h u5 ·)
    have u7 := (c104 h u6 ·)
    have u8 := (c102 h u6 ·)
    have u9 := (c103 h u6 ·)
    have u10 := (c570 h · u8 u9 u7)
    have u11 := yes (c547 h u6 ·)
    have u12 := (c503 h u6 ·)
    have u13 := yes (c436 h u6 ·)
    have u14 := yes (c419 h u6 ·)
    have u15 := yes (c352 h u6 ·)
    have u16 := (c153 h u6 ·)
    have u17 := yes (c552 h a2 ·)
    have u18 := (c535 h a2 ·)
    have u19 := yes (c494 h a2 ·)
    have u20 := (c510 h · a4)
    have u21 := (c399 h · a4)
    have u22 := (c44 h · a0)
    have u23 := (c48 h · a0)
    have u24 := (c52 h · a0)
    have u25 := (c538 h u18 · u22 u23 u24 u3)
    have u26 := (c541 h · u11 u25)
    have u27 := yes (c679 h · u26 a0 u10 u14 u15 a1 u17 a3)
    have u28 := (c64 h · u27)
    have u29 := (c75 h u27 ·)
    have u30 := (c76 h u27 ·)
    have u31 := (c152 h u27 u16 ·)
    have u32 := yes (c347 h u27 u15 · a1)
    have u33 := (c502 h u27 u12 ·)
    have u34 := (c398 h · u21 u28)
    have u35 := (c509 h · u20 u28)
    have u36 := (c567 h · u10 u26 u29 u30)
    have u37 := (c499 h a0 u33 u19 ·)
    have u38 := (c561 h a0 u36 u17 ·)
    have u39 := (c493 h · u37)
    have u40 := yes (c559 h u38 ·)
    have u41 := (c427 h u40 ·)
    have u42 := yes (c680 h · u39 u34 u32 u31 a2)
    have u43 := (c431 h a0 · u41)
    have u44 := (c0 h u42 ·)
    have u45 := (c3 h u42 ·)
    have u46 := yes (c505 h u42 ·)
    have u47 := yes (c433 h u27 u13 · u43)
    have u48 := (c428 h · u44 u45)
    have u49 := yes (c508 h u46 u35 ·)
    exact c429 h u49 u47 u48

theorem c682 : ¬ W m 490 2 4 → E m 0 4 5 → E m 2 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c21 h · a1)
    have u1 := yes (c481 h · u0)
    have u2 := yes (c336 h · u0)
    have u3 := yes (c489 h a1 ·)
    have u4 := yes (c488 h a1 ·)
    have u5 := yes (c282 h a1 ·)
    have u6 := (c75 h a2 ·)
    have u7 := (c74 h a2 ·)
    have u8 := (c73 h a2 ·)
    have u9 := (c342 h · a0 u2)
    have u10 := yes (c484 h u1 · u9)
    have u11 := yes (c486 h u10 · u8)
    have u12 := yes (c487 h u11 ·)
    have u13 := (c98 h · u12)
    have u14 := (c102 h u12 ·)
    have u15 := (c103 h u12 ·)
    have u16 := (c492 h u12 ·)
    have u17 := (c681 h · a0 a1 u8 u13)
    have u18 := (c304 h · u14 u15)
    have u19 := (c491 h a2 u16 ·)
    have u20 := (c300 h · u18 u7 u6)
    have u21 := (c490 h · u19 u4 u3)
    exact c294 h u5 u20 u21 u17

theorem c683 : ¬ W m 432 2 4 → ¬ E m 1 4 5 → W m 490 2 4 → ¬ W m 464 2 4 → ¬ W m 490 1 4 → W m 432 1 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c671 h · a0 a3)
    have u1 := yes (c294 h a5 a0 a1 ·)
    have u2 := (c48 h · u1)
    have u3 := (c52 h · u1)
    exact c345 h a4 a2 u2 u3 u0

theorem c684 : ¬ E m 1 3 4 → E m 0 4 5 → E m 2 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c682 h · a1 a2)
    have u1 := (c21 h · a1)
    have u2 := yes (c481 h · u1)
    have u3 := (c73 h a2 ·)
    have u4 := yes (c484 h u2 · a0)
    have u5 := yes (c668 h a1 u0 a0 u1 ·)
    have u6 := yes (c486 h u4 · u3)
    have u7 := yes (c502 h a2 · u5)
    have u8 := yes (c487 h u6 ·)
    exact c503 h u8 u7

theorem c685 : ¬ E m 1 4 5 → E m 0 4 5 → E m 2 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c684 h · a1 a2)
    have u1 := (c58 h u0 ·)
    have u2 := (c57 h u0 ·)
    have u3 := yes (c682 h · a1 a2)
    have u4 := (c130 h a1 ·)
    have u5 := (c135 h u4 ·)
    have u6 := (c32 h a1 ·)
    have u7 := (c25 h a1 ·)
    have u8 := (c288 h · u7 u6)
    have u9 := (c13 h · a1)
    have u10 := (c21 h · a1)
    have u11 := (c17 h · a1)
    have u12 := (c337 h · u9 u11 u10)
    have u13 := yes (c376 h a1 ·)
    have u14 := yes (c282 h a1 ·)
    have u15 := yes (c114 h a1 ·)
    have u16 := (c77 h a2 ·)
    have u17 := (c76 h a2 ·)
    have u18 := (c75 h a2 ·)
    have u19 := (c74 h a2 ·)
    have u20 := yes (c683 h · a0 u3 u5 u12 u14)
    have u21 := (c292 h · u20 u8)
    have u22 := yes (c300 h u20 · u19 u18)
    have u23 := yes (c381 h u13 · a0 u21 u2)
    have u24 := yes (c123 h u15 · a0 u21 u2 u1)
    have u25 := yes (c383 h u23 · u19 u18 u17)
    have u26 := yes (c126 h u24 · u19 u18 u17 u16)
    have u27 := (c384 h · u25)
    have u28 := (c127 h · u26)
    exact c304 h u22 u27 u28

theorem c686 : E m 0 4 5 → E m 2 2 4 → False :=
  by
    intro a0 a1
    have u0 := yes (c684 h · a0 a1)
    have u1 := yes (c685 h · a0 a1)
    exact c55 h u0 u1

theorem c687 : ¬ E m 3 4 5 → ¬ W m 432 2 6 → ¬ W m 400 2 6 → W m 432 3 4 → ¬ W m 400 3 4 → ¬ E m 2 4 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c305 h · a0)
    have u1 := yes (c304 h a3 a0 ·)
    have u2 := (c299 h · u0 a1)
    have u3 := yes (c236 h u1 a4 ·)
    exact c233 h a2 u3 a5 u2

theorem c688 : W m 432 2 4 → E m 1 4 5 → E m 2 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c686 h · a2)
    have u1 := (c221 h · u0)
    have u2 := (c223 h a1 · u1)
    have u3 := (c231 h u2 ·)
    have u4 := (c60 h a1 ·)
    have u5 := (c59 h a1 ·)
    have u6 := (c55 h · a1)
    have u7 := (c76 h a2 ·)
    have u8 := (c75 h a2 ·)
    have u9 := (c74 h a2 ·)
    have u10 := (c73 h a2 ·)
    have u11 := yes (c289 h a1 a0 ·)
    have u12 := yes (c290 h a1 a0 ·)
    have u13 := yes (c300 h a0 · u9 u8)
    have u14 := (c284 h · u11)
    have u15 := (c285 h · u12)
    have u16 := (c222 h · u14 u15)
    have u17 := (c288 h · u14 u15)
    have u18 := (c227 h u16 · u5 u4)
    have u19 := (c297 h u17 · u5 u4)
    have u20 := yes (c687 h · u19 u18 u13 u3 u8)
    have u21 := yes (c374 h u20 ·)
    have u22 := (c384 h u20 ·)
    have u23 := yes (c373 h · u21 u10)
    have u24 := (c383 h · u22 u9 u8 u7)
    have u25 := yes (c370 h · u23 u6)
    have u26 := yes (c365 h a1 u23 ·)
    have u27 := (c361 h · u25)
    have u28 := (c362 h · u26)
    have u29 := yes (c378 h · u0 u14 u27)
    have u30 := yes (c379 h · u15 u28)
    exact c380 h a1 u24 u29 u30

theorem c689 : E m 3 4 5 → E m 1 4 5 → E m 2 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c688 h · a1 a2)
    have u1 := (c55 h · a1)
    have u2 := (c686 h · a2)
    have u3 := (c77 h a2 ·)
    have u4 := (c76 h a2 ·)
    have u5 := (c75 h a2 ·)
    have u6 := (c74 h a2 ·)
    have u7 := (c73 h a2 ·)
    have u8 := (c102 h · a0)
    have u9 := (c479 h a0 ·)
    have u10 := (c487 h · u8)
    have u11 := (c478 h · u9 u6 u5 u4 u3)
    have u12 := (c486 h · u10 u7)
    have u13 := (c484 h · u12 u1)
    have u14 := yes (c481 h u13 ·)
    have u15 := (c22 h u14 ·)
    have u16 := yes (c475 h u14 ·)
    have u17 := yes (c286 h · u2 u15)
    have u18 := (c477 h a1 u11 u16 ·)
    have u19 := (c291 h a1 u0 u17 ·)
    have u20 := (c476 h · u18)
    exact c287 h u19 u20

theorem c690 : E m 0 3 4 → E m 0 5 6 → E m 1 4 5 → E m 2 2 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c64 h · a3)
    have u1 := (c686 h · a3)
    have u2 := (c31 h · a1)
    have u3 := (c30 h · a1)
    have u4 := (c28 h · a1)
    have u5 := (c26 h · a1)
    have u6 := (c536 h · u5 u4 u3 u2 u1)
    have u7 := (c537 h a2 · u6)
    have u8 := (c539 h a3 · u7)
    have u9 := (c542 h · u8)
    have u10 := (c399 h · u9)
    have u11 := (c398 h · u10 u0)
    have u12 := (c544 h · u8)
    have u13 := (c580 h · u3 u2 u1)
    have u14 := (c584 h a2 · u13)
    have u15 := (c688 h · a2 a3)
    have u16 := (c132 h · u1)
    have u17 := (c133 h a2 · u16)
    have u18 := (c76 h a3 ·)
    have u19 := (c75 h a3 ·)
    have u20 := (c74 h a3 ·)
    have u21 := (c5 h · a0)
    have u22 := (c576 h a0 ·)
    have u23 := yes (c666 h a0 · u17 u15)
    have u24 := yes (c396 h · u21)
    have u25 := yes (c195 h u23 · u20 u19 u18)
    have u26 := yes (c397 h u24 u11 ·)
    have u27 := (c197 h · u25)
    have u28 := (c581 h u26 · u22)
    have u29 := yes (c592 h · u12 u27)
    exact c586 h a3 u29 u28 u14

theorem c691 : E m 0 3 4 → E m 1 4 5 → E m 2 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c688 h · a1 a2)
    have u1 := (c686 h · a2)
    have u2 := (c22 h a0 ·)
    have u3 := (c690 h a0 · a1 a2)
    have u4 := yes (c286 h · u1 u2)
    have u5 := yes (c287 h · u3)
    exact c291 h a1 u0 u4 u5

theorem c692 : ¬ E m 0 5 6 → E m 1 4 5 → E m 2 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c75 h a2 ·)
    have u1 := (c74 h a2 ·)
    have u2 := (c76 h a2 ·)
    have u3 := (c73 h a2 ·)
    have u4 := (c55 h · a1)
    have u5 := (c691 h · a1 a2)
    have u6 := yes (c481 h · u5)
    have u7 := yes (c484 h u6 · u4)
    have u8 := yes (c486 h u7 · u3)
    have u9 := yes (c487 h u8 ·)
    have u10 := (c104 h u9 ·)
    have u11 := (c689 h · a1 a2)
    have u12 := (c103 h u9 ·)
    have u13 := (c570 h · u11 u12 u10)
    have u14 := (c567 h · u13 u1 u0 u2)
    have u15 := (c99 h u9 ·)
    have u16 := yes (c199 h · u15 u11)
    have u17 := (c186 h · u5)
    have u18 := (c688 h · a1 a2)
    have u19 := (c60 h a1 ·)
    have u20 := (c686 h · a2)
    have u21 := yes (c287 h · a0)
    have u22 := yes (c448 h · a0)
    have u23 := (c291 h a1 u18 · u21)
    have u24 := yes (c449 h u22 · u19)
    have u25 := yes (c286 h u23 u20 ·)
    have u26 := yes (c554 h u25 ·)
    have u27 := yes (c612 h u25 ·)
    have u28 := (c560 h a1 u14 u26 ·)
    have u29 := yes (c616 h a1 · u27)
    have u30 := yes (c558 h u28 a0 ·)
    have u31 := (c184 h u30 ·)
    have u32 := (c188 h a1 · u17 u31)
    have u33 := yes (c196 h u32 u16 · u1)
    have u34 := (c193 h · u16 u32)
    have u35 := (c194 h · u16 u32)
    have u36 := (c88 h u33 ·)
    have u37 := yes (c450 h u24 · u34)
    have u38 := yes (c621 h u29 · u34 u35 u36)
    have u39 := yes (c451 h u37 ·)
    exact c622 h u39 u38

theorem c693 : E m 1 4 5 → E m 2 2 4 → False :=
  by
    intro a0 a1
    have u0 := (c686 h · a1)
    have u1 := (c76 h a1 ·)
    have u2 := (c75 h a1 ·)
    have u3 := (c74 h a1 ·)
    have u4 := (c73 h a1 ·)
    have u5 := (c65 h a1 ·)
    have u6 := (c55 h · a0)
    have u7 := (c60 h a0 ·)
    have u8 := (c61 h a0 ·)
    have u9 := (c62 h a0 ·)
    have u10 := (c689 h · a0 a1)
    have u11 := (c691 h · a0 a1)
    have u12 := yes (c481 h · u11)
    have u13 := yes (c484 h u12 · u6)
    have u14 := yes (c486 h u13 · u4)
    have u15 := yes (c487 h u14 ·)
    have u16 := (c99 h u15 ·)
    have u17 := (c103 h u15 ·)
    have u18 := (c104 h u15 ·)
    have u19 := (c570 h · u10 u17 u18)
    have u20 := (c567 h · u19 u3 u2 u1)
    have u21 := yes (c692 h · a0 a1)
    have u22 := (c26 h · u21)
    have u23 := (c28 h · u21)
    have u24 := (c30 h · u21)
    have u25 := (c31 h · u21)
    have u26 := (c40 h · u21)
    have u27 := (c355 h u21 ·)
    have u28 := yes (c421 h u21 ·)
    have u29 := yes (c555 h u21 ·)
    have u30 := (c536 h · u22 u23 u24 u25 u0)
    have u31 := yes (c220 h · u0 u26)
    have u32 := yes (c422 h u28 · u7 u8 u9)
    have u33 := (c560 h a0 u20 · u29)
    have u34 := (c537 h a0 · u30)
    have u35 := yes (c224 h a0 · u31)
    have u36 := yes (c557 h u33 u0 u26 ·)
    have u37 := (c539 h a1 · u34)
    have u38 := (c354 h u36 ·)
    have u39 := (c546 h · u37)
    have u40 := (c356 h a0 · u38 u27)
    have u41 := yes (c360 h · u39 u16 u10)
    have u42 := (c358 h · u41 u40)
    have u43 := (c357 h · u41 u40)
    have u44 := yes (c359 h u40 u41 u5 · u3)
    have u45 := yes (c232 h u35 · u43)
    have u46 := (c88 h u44 ·)
    have u47 := yes (c237 h u45 ·)
    have u48 := yes (c423 h u32 · u43 u42 u46)
    exact c424 h u47 u48

theorem c694 : ¬ E m 0 4 6 → E m 2 2 4 → False :=
  by
    intro a0 a1
    have u0 := (c73 h a1 ·)
    have u1 := (c74 h a1 ·)
    have u2 := (c686 h · a1)
    have u3 := yes (c131 h · u2)
    have u4 := (c693 h · a1)
    have u5 := yes (c134 h u3 · u4)
    have u6 := yes (c136 h u5 · u1)
    have u7 := yes (c137 h u6 ·)
    have u8 := yes (c374 h u7 ·)
    have u9 := yes (c373 h · u8 u0)
    have u10 := (c75 h a1 ·)
    have u11 := (c76 h a1 ·)
    have u12 := (c279 h u7 ·)
    have u13 := (c278 h · u12 u1 u10 u11)
    have u14 := (c234 h u7 ·)
    have u15 := (c230 h · u14 u1 u10)
    have u16 := yes (c220 h · u2 a0)
    have u17 := yes (c225 h u16 u15 u4 ·)
    have u18 := yes (c366 h u17 u9 ·)
    have u19 := yes (c367 h u17 u9 ·)
    have u20 := (c361 h · u18)
    have u21 := (c363 h · u19)
    have u22 := yes (c265 h · u2 a0 u20)
    have u23 := yes (c266 h · u21)
    exact c270 h u17 u13 u22 u23

theorem c695 : E m 2 2 4 → False :=
  by
    intro a0
    have u0 := (c73 h a0 ·)
    have u1 := (c74 h a0 ·)
    have u2 := (c686 h · a0)
    have u3 := yes (c131 h · u2)
    have u4 := (c693 h · a0)
    have u5 := yes (c134 h u3 · u4)
    have u6 := yes (c136 h u5 · u1)
    have u7 := yes (c137 h u6 ·)
    have u8 := (c102 h · u7)
    have u9 := (c611 h u7 ·)
    have u10 := (c487 h · u8)
    have u11 := (c608 h a0 u9 ·)
    have u12 := (c486 h · u10 u0)
    have u13 := yes (c694 h · a0)
    have u14 := (c22 h · u13)
    have u15 := yes (c606 h u13 ·)
    have u16 := yes (c481 h · u14)
    have u17 := (c607 h · u11 u15)
    exact c484 h u16 u12 u17

theorem c696 : E m 2 3 4 → ¬ W m 490 2 4 → ¬ W m 491 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c348 h a0 · a1)
    have u1 := (c176 h a0 · a2)
    have u2 := yes (c676 h · u0)
    exact c178 h u2 u1

theorem c697 : E m 1 4 7 → E m 0 4 6 → W m 464 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c22 h · a1)
    have u1 := yes (c481 h · u0)
    have u2 := (c14 h · a1)
    have u3 := (c18 h · a1)
    have u4 := (c337 h · u2 u3 u0)
    have u5 := (c10 h · a1)
    have u6 := (c172 h · u5 u2 u3 u0)
    have u7 := (c141 h a1 ·)
    have u8 := (c45 h · a0)
    have u9 := (c49 h · a0)
    have u10 := (c53 h · a0)
    have u11 := (c57 h · a0)
    have u12 := (c174 h u6 · u8 u9 u10 u11)
    have u13 := (c345 h u4 · u9 u10 u11)
    have u14 := yes (c484 h u1 · u11)
    have u15 := (c145 h u7 · u8 u9 u10 u11)
    have u16 := (c696 h · u13 u12)
    have u17 := yes (c486 h u14 · u16)
    have u18 := yes (c487 h u17 ·)
    have u19 := (c102 h u18 ·)
    have u20 := yes (c148 h u18 ·)
    have u21 := (c137 h · u19)
    have u22 := (c146 h · u20 u15)
    exact c136 h a2 u21 u22

theorem c698 : ¬ E m 1 4 8 → W m 336 3 5 → E m 2 4 5 → ¬ E m 3 4 6 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → W m 416 1 5 → W m 80 1 4 → W m 272 1 6 → W m 112 1 4 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have u0 := (c89 h a2 ·)
    have u1 := (c82 h a2 ·)
    have u2 := yes (c206 h a9 · a10 a4 a5 a0)
    have u3 := yes (c619 h a7 · a10 a4 a5 a0)
    have u4 := yes (c207 h a2 · u2)
    have u5 := yes (c620 h a2 · u3)
    have u6 := (c622 h · u5)
    have u7 := yes (c281 h a1 u6 ·)
    have u8 := (c451 h · u6)
    have u9 := yes (c213 h · a3 u6)
    have u10 := (c113 h u7 ·)
    have u11 := (c212 h u7 u4 ·)
    have u12 := (c450 h · u8 u0)
    have u13 := yes (c210 h · u9 u1 u0)
    have u14 := (c468 h · u10)
    have u15 := (c209 h · u11 u13)
    have u16 := yes (c449 h a6 u12 ·)
    have u17 := (c465 h · u14 u15)
    exact c458 h u16 u17 a8

theorem c699 : ¬ E m 2 3 4 → ¬ E m 1 3 4 → ¬ E m 1 4 6 → E m 0 4 6 → W m 464 2 4 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c695 h ·)
    have u1 := (c22 h · a3)
    have u2 := yes (c481 h · u1)
    have u3 := yes (c484 h u2 · a1)
    have u4 := yes (c632 h a3 ·)
    have u5 := (c697 h · a3 a4)
    have u6 := yes (c638 h u4 · a5 a2 u5)
    have u7 := yes (c258 h a3 ·)
    have u8 := yes (c274 h u7 · a5 a2 u5)
    have u9 := (c40 h a3 ·)
    have u10 := yes (c448 h · u9)
    have u11 := (c18 h · a3)
    have u12 := (c14 h · a3)
    have u13 := (c10 h · a3)
    have u14 := (c172 h · u13 u12 u11 u1)
    have u15 := yes (c612 h a3 ·)
    have u16 := yes (c453 h a3 ·)
    have u17 := yes (c202 h a3 ·)
    have u18 := yes (c486 h u3 · a0)
    have u19 := yes (c487 h u18 ·)
    have u20 := (c102 h u19 ·)
    have u21 := (c103 h u19 ·)
    have u22 := yes (c180 h u19 ·)
    have u23 := (c641 h u19 ·)
    have u24 := (c137 h · u20)
    have u25 := (c639 h · u23 u6)
    have u26 := yes (c136 h a4 u24 ·)
    have u27 := (c67 h · u26)
    have u28 := yes (c276 h u26 · u8)
    have u29 := yes (c177 h · u22 u27 u25 u0 a0)
    have u30 := yes (c698 h · u28 u26 u21 a2 u5 u10 u15 u16 u17 a5)
    have u31 := (c46 h · u30)
    have u32 := (c50 h · u30)
    have u33 := (c54 h · u30)
    exact c174 h u14 u29 u31 u32 u33 a1

theorem c700 : E m 2 3 4 → W m 336 2 4 → W m 464 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c78 h a0 ·)
    have u1 := (c79 h a0 ·)
    have u2 := (c80 h a0 ·)
    have u3 := yes (c136 h a2 · u0)
    have u4 := yes (c278 h a1 · u0 u1 u2)
    have u5 := yes (c137 h u3 ·)
    exact c279 h u5 u4

theorem c701 : ¬ E m 2 4 6 → ¬ W m 386 3 4 → W m 434 3 4 → ¬ W m 336 3 4 → W m 435 3 4 → ¬ E m 2 4 5 → E m 1 3 4 → ¬ E m 2 3 4 → W m 336 2 4 → E m 0 4 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c695 h ·)
    have u1 := (c528 h a9 ·)
    have u2 := (c141 h a9 ·)
    have u3 := yes (c278 h a8 a3 a5 a0 ·)
    have u4 := (c550 h · a1 a5 a0)
    have u5 := (c69 h · u3)
    have u6 := (c72 h · u3)
    have u7 := (c549 h a6 u4 ·)
    have u8 := yes (c147 h · a4 u5 u6 u0 a7)
    have u9 := yes (c532 h · a2 u6 u0 a7)
    have u10 := (c548 h · u7)
    have u11 := yes (c143 h a6 u8 · u2)
    have u12 := yes (c530 h a6 u9 · u1)
    have u13 := (c138 h · u11)
    exact c529 h u12 u10 u13

theorem c702 : ¬ E m 2 4 5 → W m 112 2 4 → E m 1 3 4 → W m 336 2 4 → E m 0 4 6 → W m 464 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c700 h · a3 a5)
    have u1 := (c40 h a4 ·)
    have u2 := yes (c448 h · u1)
    have u3 := yes (c203 h a4 ·)
    have u4 := yes (c136 h a5 · a0)
    have u5 := yes (c137 h u4 ·)
    have u6 := (c109 h u5 ·)
    have u7 := yes (c149 h u5 ·)
    have u8 := (c211 h u5 ·)
    have u9 := (c279 h u5 ·)
    have u10 := yes (c533 h u5 ·)
    have u11 := (c551 h u5 ·)
    have u12 := (c451 h · u6)
    have u13 := yes (c701 h · u11 u10 u9 u7 a0 a2 u0 a3 a4)
    have u14 := (c95 h u13 ·)
    have u15 := (c208 h u13 u8 a1 ·)
    have u16 := (c450 h · u12 u14)
    have u17 := (c205 h · u15 u3)
    exact c449 h u2 u16 u17

theorem c703 : ¬ E m 1 4 6 → E m 0 4 6 → W m 464 2 4 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c697 h · a1 a2)
    have u1 := (c40 h a1 ·)
    have u2 := yes (c448 h · u1)
    have u3 := (c22 h · a1)
    have u4 := (c482 h · u3)
    have u5 := yes (c612 h a1 ·)
    have u6 := yes (c606 h a1 ·)
    have u7 := yes (c453 h a1 ·)
    have u8 := yes (c258 h a1 ·)
    have u9 := yes (c202 h a1 ·)
    have u10 := yes (c274 h u8 · a3 a0 u0)
    have u11 := (c700 h · u10 a2)
    have u12 := yes (c699 h u11 · a0 a1 a2 a3)
    have u13 := (c58 h u12 ·)
    have u14 := (c483 h u12 · u4)
    have u15 := yes (c607 h u12 · u6)
    have u16 := yes (c206 h u9 · a3 a0 u0 u13)
    have u17 := yes (c702 h · u16 u12 u10 a1 a2)
    have u18 := (c86 h · u17)
    have u19 := yes (c276 h u17 · u10)
    have u20 := yes (c609 h u17 · u15)
    have u21 := yes (c698 h u13 u19 u17 · a0 u0 u2 u5 u7 u9 a3)
    have u22 := (c610 h · u20)
    have u23 := (c103 h · u21)
    have u24 := yes (c534 h u21 ·)
    have u25 := (c527 h · u23 u22)
    have u26 := (c591 h · u23 u22)
    have u27 := yes (c531 h u17 u24 ·)
    have u28 := (c524 h · u25 u11 u18)
    have u29 := (c588 h · u26 u11 u18)
    exact c669 h a1 u28 u29 u14 u27

theorem c704 : E m 0 4 6 → W m 464 2 4 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c695 h ·)
    have u1 := (c14 h · a0)
    have u2 := (c18 h · a0)
    have u3 := (c22 h · a0)
    have u4 := yes (c258 h a0 ·)
    have u5 := yes (c259 h a0 ·)
    have u6 := yes (c632 h a0 ·)
    have u7 := yes (c633 h a0 ·)
    have u8 := (c337 h · u1 u2 u3)
    have u9 := yes (c481 h · u3)
    have u10 := yes (c703 h · a0 a1 a2)
    have u11 := (c48 h · u10)
    have u12 := (c52 h · u10)
    have u13 := (c56 h · u10)
    have u14 := yes (c270 h u10 · u4 u5)
    have u15 := yes (c637 h u10 · u6 u7)
    have u16 := (c345 h u8 · u11 u12 u13)
    have u17 := yes (c484 h u9 · u13)
    have u18 := (c700 h · u14 a1)
    have u19 := yes (c486 h u17 · u18)
    have u20 := yes (c487 h u19 ·)
    have u21 := yes (c352 h u20 ·)
    have u22 := (c641 h u20 ·)
    have u23 := yes (c350 h u16 u21 · u0 u18)
    exact c639 h u23 u22 u15

theorem c705 : E m 0 5 6 → ¬ W m 354 2 5 → ¬ E m 1 1 5 → ¬ E m 0 1 5 → W m 470 2 5 → ¬ E m 0 4 5 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c30 h · a0)
    have u1 := (c31 h · a0)
    have u2 := yes (c644 h a0 ·)
    have u3 := (c157 h · a3 u0 u1 a5)
    have u4 := (c648 h · a1 u2)
    have u5 := (c647 h · a1 u2)
    exact c163 h u3 a4 a2 u5 u4 a6

theorem c706 : E m 3 3 4 → W m 336 2 4 → E m 1 4 6 → ¬ E m 0 4 5 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c695 h ·)
    have u1 := yes (c269 h a2 a1 ·)
    have u2 := (c263 h · u1)
    have u3 := yes (c635 h · u2)
    have u4 := yes (c131 h · a3)
    have u5 := yes (c134 h u4 · a4)
    have u6 := (c704 h · u5 a4)
    have u7 := yes (c268 h a2 a1 ·)
    have u8 := (c260 h · u7)
    have u9 := yes (c634 h · a3 u6 u8)
    have u10 := yes (c637 h a2 · u9 u3)
    have u11 := yes (c646 h · u2)
    have u12 := (c700 h · a1 u5)
    have u13 := (c63 h a2 ·)
    have u14 := (c56 h · a2)
    have u15 := (c52 h · a2)
    have u16 := (c48 h · a2)
    have u17 := (c44 h · a2)
    have u18 := (c102 h a0 ·)
    have u19 := yes (c148 h a0 ·)
    have u20 := yes (c169 h a0 ·)
    have u21 := yes (c352 h a0 ·)
    have u22 := yes (c517 h a0 ·)
    have u23 := (c641 h a0 ·)
    have u24 := (c657 h a0 ·)
    have u25 := (c137 h · u18)
    have u26 := (c639 h · u23 u10)
    have u27 := yes (c136 h u5 u25 ·)
    have u28 := yes (c350 h · u21 u26 u0 u12)
    have u29 := (c67 h · u27)
    have u30 := (c89 h u27 ·)
    have u31 := yes (c146 h u27 u19 ·)
    have u32 := yes (c165 h u27 u20 ·)
    have u33 := (c640 h u27 u23 u10 ·)
    have u34 := yes (c345 h · u28 u16 u15 u14)
    have u35 := yes (c516 h · u22 u29 u26 u0 u12)
    have u36 := yes (c144 h a2 u31 ·)
    have u37 := (c334 h · u34)
    have u38 := yes (c515 h · u35 u17 u16 u15 u14)
    have u39 := (c139 h · u36)
    have u40 := (c140 h · u36)
    have u41 := (c512 h · u38)
    have u42 := yes (c337 h u34 · u37 u41)
    have u43 := (c1 h u42 ·)
    have u44 := (c2 h u42 ·)
    have u45 := (c16 h u42 ·)
    have u46 := yes (c631 h u42 ·)
    have u47 := yes (c642 h u42 ·)
    have u48 := yes (c614 h · a3 u6 u8 u45)
    have u49 := (c636 h · u33 u46)
    have u50 := yes (c652 h a2 · u47 u11)
    have u51 := (c654 h u27 u24 u50 ·)
    have u52 := (c705 h · u51 u49 u43 u32 a3 a4)
    have u53 := yes (c448 h · u52)
    have u54 := yes (c142 h u36 · u44 u39 u40 u6 u52)
    have u55 := yes (c449 h u53 · u13)
    have u56 := (c35 h u54 ·)
    have u57 := yes (c450 h u55 · u30)
    have u58 := yes (c615 h · u2 u56)
    have u59 := yes (c451 h u57 ·)
    have u60 := yes (c617 h a2 · u48 u58)
    have u61 := (c622 h u59 ·)
    exact c620 h u27 u61 u60

theorem c707 : ¬ E m 0 5 6 → E m 2 4 5 → W m 80 1 4 → ¬ W m 419 1 4 → ¬ E m 0 3 6 → W m 272 2 6 → ¬ E m 0 6 7 → E m 1 4 6 → ¬ E m 0 4 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c89 h a1 ·)
    have u1 := (c82 h a1 ·)
    have u2 := (c63 h a7 ·)
    have u3 := yes (c448 h · a0)
    have u4 := yes (c449 h u3 · u2)
    have u5 := yes (c450 h u4 · u0)
    have u6 := yes (c451 h u5 ·)
    have u7 := yes (c323 h u6 ·)
    have u8 := (c467 h u6 ·)
    have u9 := (c622 h u6 ·)
    have u10 := yes (c465 h a5 u8 ·)
    have u11 := (c620 h a1 u9 ·)
    have u12 := (c90 h · u10)
    have u13 := (c91 h · u10)
    have u14 := (c92 h · u10)
    have u15 := (c94 h · u10)
    have u16 := (c617 h a7 u11 a2 ·)
    have u17 := yes (c319 h · u7 u12 u13 u14 u15 u1 u0)
    have u18 := yes (c615 h u16 a6 ·)
    have u19 := yes (c314 h a7 u17 a3 ·)
    have u20 := (c35 h · u18)
    have u21 := (c37 h · u18)
    have u22 := (c39 h · u18)
    exact c311 h u19 u20 u21 u22 a4 a8 a0

theorem c708 : E m 2 4 5 → W m 80 1 4 → W m 48 1 4 → ¬ W m 419 1 4 → ¬ E m 0 3 7 → ¬ E m 0 3 6 → W m 376 3 4 → W m 368 2 4 → W m 272 2 6 → W m 336 2 4 → E m 1 4 6 → ¬ E m 0 4 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    have u0 := (c313 h a10 · a3)
    have u1 := yes (c269 h a10 a9 ·)
    have u2 := (c263 h · u1)
    have u3 := yes (c268 h a10 a9 ·)
    have u4 := (c260 h · u3)
    have u5 := (c63 h a10 ·)
    have u6 := yes (c276 h a0 · a9)
    have u7 := yes (c372 h a0 a6 ·)
    have u8 := (c316 h a0 · u0)
    have u9 := (c280 h · u6)
    have u10 := (c322 h · u8)
    have u11 := yes (c707 h · a0 a1 a3 a5 a8 u2 a10 a11)
    have u12 := (c33 h u11 ·)
    have u13 := yes (c116 h u11 ·)
    have u14 := yes (c555 h u11 ·)
    have u15 := (c364 h · a4 u4 u12 u2)
    have u16 := yes (c121 h a10 · a2 u13)
    have u17 := (c369 h · u7 u15)
    have u18 := yes (c124 h a0 · u16)
    have u19 := yes (c564 h u14 · u5 u17)
    have u20 := (c128 h · u18)
    have u21 := yes (c566 h a0 · a7 u19)
    have u22 := yes (c281 h u6 u20 ·)
    have u23 := yes (c570 h u21 u9 u10 ·)
    exact c112 h u23 u22

theorem c709 : W m 336 2 4 → E m 1 4 6 → ¬ E m 0 4 5 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c695 h ·)
    have u1 := (c56 h · a1)
    have u2 := (c52 h · a1)
    have u3 := (c48 h · a1)
    have u4 := yes (c131 h · a2)
    have u5 := yes (c134 h u4 · a3)
    have u6 := (c704 h · u5 a3)
    have u7 := yes (c268 h a1 a0 ·)
    have u8 := yes (c269 h a1 a0 ·)
    have u9 := (c700 h · a0 u5)
    have u10 := (c260 h · u7)
    have u11 := yes (c271 h a1 · u7)
    have u12 := (c263 h · u8)
    have u13 := yes (c454 h · a2 u6 u10)
    have u14 := yes (c557 h · a2 u6 u10)
    have u15 := yes (c559 h · u12)
    have u16 := yes (c456 h a1 · u13)
    have u17 := yes (c561 h a1 · u14 u15)
    have u18 := (c706 h · a0 a1 a2 a3)
    have u19 := yes (c375 h · u18)
    have u20 := (c487 h · u18)
    have u21 := (c486 h · u20 u9)
    have u22 := (c484 h · u21 u1)
    have u23 := yes (c481 h u22 ·)
    have u24 := (c7 h u23 ·)
    have u25 := (c8 h u23 ·)
    have u26 := (c24 h u23 ·)
    have u27 := (c308 h u23 ·)
    have u28 := (c624 h u23 ·)
    have u29 := yes (c118 h · a2 u6 u10 u26)
    have u30 := yes (c614 h · a2 u6 u10 u26)
    have u31 := (c628 h u28 · u3 u2 u1)
    have u32 := (c708 h · u30 u29 u27 u25 u24 u19 u17 u16 a0 a1 u6)
    have u33 := yes (c136 h u5 · u32)
    have u34 := yes (c137 h u33 ·)
    have u35 := (c100 h · u34)
    have u36 := (c101 h · u34)
    have u37 := (c279 h u34 ·)
    have u38 := yes (c630 h · u35 u36 u18)
    have u39 := (c277 h · u37 a0 u11)
    have u40 := yes (c629 h u31 u38 · u0 u9)
    have u41 := yes (c278 h a0 u37 u32 u39 ·)
    exact c72 h u40 u41

theorem c710 : E m 0 3 4 → ¬ E m 0 3 6 → E m 3 4 5 → ¬ W m 336 2 4 → E m 1 4 6 → ¬ E m 0 4 6 → ¬ E m 0 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c109 h a2 ·)
    have u1 := (c451 h · u0)
    have u2 := yes (c321 h a2 ·)
    have u3 := (c63 h a4 ·)
    have u4 := (c23 h a0 ·)
    have u5 := (c308 h a0 ·)
    have u6 := yes (c265 h · a6 a5 u4)
    have u7 := (c270 h a4 a3 u6 ·)
    have u8 := (c261 h · u7)
    have u9 := yes (c266 h u7 ·)
    have u10 := yes (c448 h · u8)
    have u11 := (c34 h · u9)
    have u12 := (c36 h · u9)
    have u13 := (c38 h · u9)
    have u14 := yes (c449 h u10 · u3)
    have u15 := (c311 h · u11 u12 u13 a1 a5 u8)
    have u16 := yes (c450 h u14 u1 ·)
    have u17 := (c314 h a4 · u5 u15)
    exact c318 h u16 u2 u17

theorem c711 : E m 0 6 7 → E m 2 3 4 → E m 1 4 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c401 h a0 ·)
    have u1 := (c410 h a0 ·)
    have u2 := (c402 h a2 · u0)
    have u3 := (c414 h a2 · u1)
    have u4 := (c404 h a1 · u2)
    have u5 := (c417 h a1 · u3)
    have u6 := (c406 h · u4)
    exact c420 h u5 u6

theorem c712 : ¬ E m 0 3 4 → E m 3 4 5 → ¬ W m 336 2 4 → E m 1 4 6 → ¬ E m 0 4 6 → ¬ E m 0 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c102 h · a1)
    have u1 := (c487 h · u0)
    have u2 := (c332 h a1 ·)
    have u3 := (c56 h · a3)
    have u4 := (c52 h · a3)
    have u5 := (c48 h · a3)
    have u6 := (c44 h · a3)
    have u7 := yes (c481 h · a0)
    have u8 := yes (c484 h u7 · u3)
    have u9 := yes (c486 h u8 u1 ·)
    have u10 := (c331 h u9 u2 ·)
    have u11 := (c711 h · u9 a3)
    have u12 := yes (c266 h · u11)
    have u13 := yes (c329 h · u11)
    have u14 := (c270 h a3 a2 · u12)
    have u15 := (c330 h a3 u10 · u13)
    have u16 := yes (c265 h u14 a5 a4 ·)
    have u17 := (c328 h · u15)
    have u18 := (c11 h · u16)
    have u19 := (c19 h · u16)
    have u20 := (c172 h · u18 u17 u19 a0)
    have u21 := (c337 h · u17 u19 a0)
    have u22 := (c174 h u20 · u6 u5 u4 u3)
    have u23 := (c345 h u21 · u5 u4 u3)
    exact c696 h u9 u23 u22

theorem c713 : E m 3 4 5 → ¬ W m 336 2 4 → ¬ E m 0 4 5 → E m 1 4 6 → ¬ E m 0 4 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c712 h · a0 a1 a3 a4 a2)
    have u1 := (c7 h u0 ·)
    exact c710 h u0 u1 a0 a1 a3 a4 a2

theorem c714 : E m 0 3 4 → E m 2 4 5 → ¬ W m 336 2 4 → E m 1 4 6 → ¬ E m 0 4 6 → ¬ E m 0 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c695 h ·)
    have u1 := (c78 h · a1)
    have u2 := (c70 h · a1)
    have u3 := (c67 h · a1)
    have u4 := (c56 h · a3)
    have u5 := (c52 h · a3)
    have u6 := (c48 h · a3)
    have u7 := (c44 h · a3)
    have u8 := (c23 h a0 ·)
    have u9 := (c512 h a0 ·)
    have u10 := yes (c265 h · a5 a4 u8)
    have u11 := (c515 h u9 · u7 u6 u5 u4)
    have u12 := (c270 h a3 a2 u10 ·)
    have u13 := (c516 h u11 · u3 u2 u0 u1)
    have u14 := yes (c266 h u12 ·)
    have u15 := (c517 h · u13)
    have u16 := (c363 h u14 ·)
    have u17 := yes (c375 h · u15)
    have u18 := (c367 h a3 · u16)
    exact c371 h a1 u17 u18

theorem c715 : E m 1 4 6 → ¬ E m 0 4 5 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c131 h · a1)
    have u1 := yes (c134 h u0 · a2)
    have u2 := (c704 h · u1 a2)
    have u3 := (c48 h · a0)
    have u4 := (c52 h · a0)
    have u5 := (c56 h · a0)
    have u6 := (c709 h · a0 a1 a2)
    have u7 := (c713 h · u6 a1 a0 u2)
    have u8 := (c137 h · u7)
    have u9 := yes (c136 h u1 u8 ·)
    have u10 := (c78 h · u9)
    have u11 := (c714 h · u9 u6 a0 u2 a1)
    have u12 := yes (c481 h · u11)
    have u13 := yes (c484 h u12 · u5)
    have u14 := yes (c486 h u13 · u10)
    have u15 := yes (c487 h u14 ·)
    have u16 := yes (c407 h u15 ·)
    have u17 := yes (c405 h u9 u16 ·)
    have u18 := yes (c403 h · u17 u3 u4 u5)
    have u19 := yes (c402 h a0 u17 ·)
    have u20 := (c400 h · u18)
    have u21 := (c401 h · u19)
    have u22 := yes (c265 h · a1 u2 u20)
    have u23 := yes (c266 h · u21)
    exact c270 h a0 u6 u22 u23

theorem c716 : ¬ E m 0 4 7 → ¬ E m 2 3 4 → ¬ E m 0 6 7 → ¬ W m 336 2 4 → ¬ E m 0 3 4 → ¬ E m 0 4 5 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c695 h ·)
    have u1 := yes (c481 h · a4)
    have u2 := yes (c131 h · a5)
    have u3 := yes (c134 h u2 · a6)
    have u4 := (c704 h · u3 a6)
    have u5 := yes (c594 h · a5 u4)
    have u6 := (c715 h · a5 a6)
    have u7 := yes (c596 h u5 · a6 u6)
    have u8 := yes (c220 h · a5 u4)
    have u9 := yes (c225 h u8 · a6 u6)
    have u10 := yes (c265 h · a5 u4 a0)
    have u11 := yes (c274 h u10 a3 a6 u6 ·)
    have u12 := (c49 h · u11)
    have u13 := (c53 h · u11)
    have u14 := (c57 h · u11)
    have u15 := yes (c484 h u1 · u14)
    have u16 := yes (c486 h u15 · a1)
    have u17 := yes (c487 h u16 ·)
    have u18 := (c102 h u17 ·)
    have u19 := yes (c352 h u17 ·)
    have u20 := yes (c419 h u17 ·)
    have u21 := yes (c436 h u17 ·)
    have u22 := yes (c574 h u17 ·)
    have u23 := (c599 h u17 ·)
    have u24 := (c137 h · u18)
    have u25 := yes (c418 h · u20 u0 a1)
    have u26 := (c597 h · u23 u7)
    have u27 := yes (c136 h u3 u24 ·)
    have u28 := yes (c415 h u11 u25 ·)
    have u29 := yes (c350 h · u19 u26 u0 a1)
    have u30 := yes (c435 h · u21 u26 u0 a1)
    have u31 := yes (c573 h · u22 u26 u0 a1)
    have u32 := yes (c228 h u27 · u9)
    have u33 := yes (c345 h · u29 u12 u13 u14)
    have u34 := yes (c432 h u11 u30 ·)
    have u35 := yes (c572 h u11 u31 ·)
    have u36 := yes (c237 h u32 ·)
    have u37 := (c334 h · u33)
    have u38 := (c425 h · u34)
    have u39 := (c571 h · u35)
    have u40 := (c128 h u36 ·)
    have u41 := yes (c337 h u33 · u37 a4)
    have u42 := yes (c411 h u28 u39 u38 a0 · a2)
    have u43 := (c124 h u27 u40 ·)
    have u44 := (c16 h u41 ·)
    have u45 := yes (c117 h u42 ·)
    have u46 := (c122 h u11 u43 · u45)
    exact c118 h u46 a5 u4 a0 u44

theorem c717 : ¬ E m 1 3 4 → ¬ W m 258 2 4 → ¬ E m 2 1 4 → ¬ W m 490 1 4 → ¬ W m 380 1 4 → ¬ E m 2 3 4 → W m 488 1 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c695 h ·)
    have u1 := yes (c484 h a6 · a0)
    have u2 := yes (c486 h u1 · a5)
    have u3 := yes (c487 h u2 ·)
    have u4 := yes (c352 h u3 ·)
    have u5 := yes (c419 h u3 ·)
    have u6 := yes (c350 h · u4 a2 u0 a5)
    have u7 := yes (c418 h · u5 u0 a5)
    have u8 := yes (c416 h a4 u7 · a0)
    have u9 := yes (c341 h u8 u6 · a3)
    have u10 := (c390 h u8 a1 ·)
    have u11 := yes (c335 h u9 ·)
    exact c387 h u11 u10

theorem c718 : E m 3 3 4 → ¬ E m 0 1 3 → E m 1 3 4 → E m 2 4 5 → ¬ W m 483 1 4 → ¬ W m 374 1 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c695 h ·)
    have u1 := (c70 h · a3)
    have u2 := (c67 h · a3)
    have u3 := yes (c436 h a0 ·)
    have u4 := yes (c517 h a0 ·)
    have u5 := yes (c434 h a3 u3 ·)
    have u6 := yes (c516 h · u4 u2 u1 u0 a6)
    have u7 := yes (c430 h a2 u5 · a5)
    have u8 := yes (c514 h a2 u6 · a4)
    have u9 := yes (c428 h u7 a1 ·)
    exact c511 h u9 u8

theorem c719 : E m 2 4 5 → ¬ W m 490 1 4 → ¬ W m 483 1 4 → ¬ W m 491 1 4 → ¬ W m 374 1 4 → ¬ W m 380 1 4 → ¬ E m 2 3 4 → W m 488 1 3 → W m 400 2 4 → ¬ E m 0 4 6 → ¬ E m 0 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have u0 := (c695 h ·)
    have u1 := yes (c579 h · a10)
    have u2 := (c70 h · a0)
    have u3 := (c86 h · a0)
    have u4 := yes (c228 h a0 · a8)
    have u5 := yes (c237 h u4 ·)
    have u6 := (c108 h · u5)
    have u7 := (c395 h u5 ·)
    have u8 := (c393 h a0 u7 ·)
    have u9 := yes (c717 h · u8 u2 a1 a5 a6 a7)
    have u10 := (c42 h · u9)
    have u11 := (c173 h u9 · a3)
    have u12 := (c391 h u9 u8 ·)
    have u13 := (c388 h · u12)
    have u14 := (c718 h · u13 u9 a0 a2 a4 a6)
    have u15 := (c591 h · u14 u6)
    have u16 := (c588 h · u15 a6 u3)
    have u17 := (c670 h a10 u9 a9 u16 a0 ·)
    have u18 := (c582 h u9 u16 · u1)
    have u19 := (c445 h u17 · u0 a6)
    have u20 := (c575 h · u18)
    have u21 := yes (c447 h u19 · u14)
    have u22 := yes (c396 h · u20)
    have u23 := (c97 h · u21)
    have u24 := yes (c179 h u21 ·)
    have u25 := yes (c397 h u22 · u10)
    have u26 := (c399 h · u23)
    have u27 := (c175 h · u24 u11)
    exact c398 h u25 u26 u27

theorem c720 : ¬ E m 2 3 4 → ¬ E m 0 6 7 → ¬ W m 336 2 4 → ¬ E m 0 3 4 → ¬ E m 0 4 5 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c695 h ·)
    have u1 := yes (c481 h · a3)
    have u2 := yes (c131 h · a4)
    have u3 := yes (c134 h u2 · a5)
    have u4 := (c704 h · u3 a5)
    have u5 := yes (c220 h · a4 u4)
    have u6 := (c715 h · a4 a5)
    have u7 := yes (c225 h u5 · a5 u6)
    have u8 := yes (c716 h · a0 a1 a2 a3 a4 a5)
    have u9 := (c11 h · u8)
    have u10 := (c15 h · u8)
    have u11 := (c19 h · u8)
    have u12 := (c361 h u8 ·)
    have u13 := (c408 h u8 ·)
    have u14 := (c426 h u8 ·)
    have u15 := (c442 h u8 ·)
    have u16 := (c310 h · u9 u10 u11 a3)
    have u17 := (c172 h · u9 u10 u11 a3)
    have u18 := (c513 h · u9 u10 u11 a3)
    have u19 := (c337 h · u10 u11 a3)
    have u20 := (c719 h · u19 u18 u17 u14 u13 a0 u1 u7 u4 a4)
    have u21 := yes (c136 h u3 · u20)
    have u22 := yes (c137 h u21 ·)
    have u23 := (c234 h u22 ·)
    have u24 := yes (c320 h u22 ·)
    have u25 := yes (c374 h u22 ·)
    have u26 := yes (c446 h u22 ·)
    have u27 := yes (c230 h u7 u23 u20 ·)
    have u28 := yes (c373 h · u25 a0)
    have u29 := yes (c445 h · u26 u0 a0)
    have u30 := yes (c317 h u27 u24 ·)
    have u31 := yes (c370 h u12 u28 ·)
    have u32 := yes (c444 h u31 u29 · u15)
    have u33 := yes (c312 h u31 u30 · u16)
    have u34 := yes (c443 h u32 ·)
    exact c306 h u34 u33

theorem c721 : E m 2 3 4 → W m 400 2 4 → W m 464 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c78 h a0 ·)
    have u1 := (c79 h a0 ·)
    have u2 := yes (c136 h a2 · u0)
    have u3 := yes (c230 h a1 · u0 u1)
    have u4 := yes (c137 h u2 ·)
    exact c234 h u4 u3

theorem c722 : ¬ W m 336 2 4 → ¬ E m 1 4 7 → ¬ E m 0 3 4 → ¬ E m 0 4 5 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c131 h · a3)
    have u1 := yes (c134 h u0 · a4)
    have u2 := (c704 h · u1 a4)
    have u3 := yes (c220 h · a3 u2)
    have u4 := (c715 h · a3 a4)
    have u5 := yes (c225 h u3 · a4 u4)
    have u6 := (c721 h · u5 u1)
    have u7 := yes (c720 h u6 · a0 a2 a3 a4)
    have u8 := (c274 h · a0 a4 u4 a1)
    have u9 := (c41 h · u7)
    exact c265 h u8 a3 u2 u9

theorem c723 : ¬ E m 2 4 5 → ¬ E m 0 3 4 → ¬ E m 0 4 5 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c481 h · a1)
    have u1 := yes (c131 h · a2)
    have u2 := yes (c134 h u1 · a3)
    have u3 := (c704 h · u2 a3)
    have u4 := yes (c220 h · a2 u3)
    have u5 := (c715 h · a2 a3)
    have u6 := yes (c225 h u4 · a3 u5)
    have u7 := (c721 h · u6 u2)
    have u8 := yes (c438 h · a2 u3)
    have u9 := yes (c136 h u2 · a0)
    have u10 := yes (c137 h u9 ·)
    have u11 := (c100 h · u10)
    have u12 := (c101 h · u10)
    have u13 := (c102 h · u10)
    have u14 := (c107 h · u10)
    have u15 := (c218 h u10 ·)
    have u16 := (c234 h u10 ·)
    have u17 := yes (c320 h u10 ·)
    have u18 := yes (c630 h · u11 u12 u13)
    have u19 := (c487 h · u13)
    have u20 := yes (c230 h u6 u16 a0 ·)
    have u21 := (c486 h · u19 u7)
    have u22 := (c93 h · u20)
    have u23 := yes (c317 h u20 u17 ·)
    have u24 := yes (c672 h u20 u18 · u7)
    have u25 := yes (c484 h u0 u21 ·)
    have u26 := (c57 h u25 ·)
    have u27 := (c58 h u25 ·)
    have u28 := yes (c722 h · u26 a1 a2 a3)
    have u29 := yes (c275 h · u28)
    have u30 := (c260 h · u29)
    have u31 := yes (c215 h · a2 u3 u30)
    have u32 := yes (c454 h · a2 u3 u30)
    have u33 := yes (c459 h u32 · a3 u5 u26)
    have u34 := yes (c462 h u20 · u33)
    have u35 := yes (c468 h u34 ·)
    have u36 := (c110 h · u35)
    have u37 := (c605 h u35 ·)
    have u38 := (c441 h · u13 u14 u36)
    have u39 := (c603 h u20 u37 ·)
    have u40 := (c602 h · u39 a3 u5 u26 u27)
    have u41 := yes (c600 h u40 a2 u3 u30 ·)
    have u42 := (c12 h · u41)
    have u43 := (c16 h · u41)
    have u44 := (c20 h · u41)
    have u45 := (c310 h · u42 u43 u44 a1)
    have u46 := (c674 h · u43 a1)
    have u47 := yes (c312 h u25 u23 · u45)
    have u48 := yes (c627 h u25 u24 · u46)
    have u49 := (c306 h · u47)
    have u50 := yes (c625 h u48 · u49)
    have u51 := yes (c214 h u50 ·)
    have u52 := yes (c437 h u50 ·)
    have u53 := yes (c216 h u25 · u51 u31)
    have u54 := yes (c439 h u25 · u52 u8)
    have u55 := (c217 h · u15 u53)
    exact c440 h u54 u38 u7 u55 u22

theorem c724 : W m 336 2 4 → ¬ E m 0 3 4 → ¬ E m 0 4 5 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c723 h · a1 a2 a3)
    have u1 := (c89 h u0 ·)
    have u2 := (c82 h u0 ·)
    have u3 := yes (c131 h · a2)
    have u4 := yes (c134 h u3 · a3)
    have u5 := (c704 h · u4 a3)
    have u6 := yes (c220 h · a2 u5)
    have u7 := (c715 h · a2 a3)
    have u8 := yes (c225 h u6 · a3 u7)
    have u9 := yes (c228 h u0 · u8)
    have u10 := yes (c237 h u9 ·)
    have u11 := yes (c569 h u10 ·)
    have u12 := yes (c568 h · u11 u2 u1)
    have u13 := (c466 h u10 ·)
    have u14 := (c460 h u0 u13 ·)
    have u15 := yes (c198 h u10 ·)
    have u16 := (c186 h · a1)
    have u17 := yes (c275 h · a0)
    have u18 := (c260 h · u17)
    have u19 := yes (c454 h · a2 u5 u18)
    have u20 := yes (c459 h u19 u14 a3 u7 ·)
    have u21 := (c189 h u20 · u16)
    have u22 := yes (c272 h u20 a0 ·)
    have u23 := yes (c192 h u0 u15 u21 ·)
    have u24 := (c262 h · u22)
    have u25 := yes (c267 h u22 u18 u24 ·)
    have u26 := (c185 h u25 ·)
    have u27 := (c556 h u25 ·)
    have u28 := (c190 h · u23 u26)
    exact c565 h u27 u12 u7 u28

theorem c725 : ¬ E m 0 3 4 → ¬ E m 0 4 5 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c131 h · a1)
    have u1 := yes (c134 h u0 · a2)
    have u2 := (c704 h · u1 a2)
    have u3 := yes (c220 h · a1 u2)
    have u4 := (c715 h · a1 a2)
    have u5 := yes (c225 h u3 · a2 u4)
    have u6 := (c721 h · u5 u1)
    have u7 := (c724 h · a0 a1 a2)
    have u8 := yes (c720 h u6 · u7 a0 a1 a2)
    have u9 := yes (c722 h u7 · a0 a1 a2)
    have u10 := (c41 h · u8)
    have u11 := yes (c264 h u8 ·)
    have u12 := yes (c265 h · a1 u2 u10)
    exact c273 h u9 u7 u12 u11

theorem c726 : E m 2 4 5 → ¬ E m 0 6 7 → ¬ W m 483 2 4 → E m 1 4 7 → W m 48 1 4 → ¬ E m 0 4 7 → ¬ E m 0 3 7 → ¬ E m 2 3 4 → W m 400 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c695 h ·)
    have u1 := (c67 h · a0)
    have u2 := (c70 h · a0)
    have u3 := yes (c228 h a0 · a8)
    have u4 := (c516 h a2 · u1 u2 u0 a7)
    have u5 := yes (c237 h u3 ·)
    have u6 := (c517 h · u4)
    have u7 := (c128 h u5 ·)
    have u8 := yes (c375 h · u6)
    have u9 := (c124 h a0 u7 ·)
    have u10 := yes (c371 h a0 u8 ·)
    have u11 := (c122 h a3 u9 a4 ·)
    have u12 := yes (c368 h a3 u10 ·)
    have u13 := (c117 h · u11)
    exact c364 h u12 a6 a5 u13 a1

theorem c727 : ¬ W m 336 2 4 → ¬ E m 0 4 5 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c725 h · a1 a2)
    have u1 := (c23 h u0 ·)
    have u2 := yes (c131 h · a1)
    have u3 := yes (c134 h u2 · a2)
    have u4 := (c704 h · u3 a2)
    have u5 := (c24 h u0 ·)
    have u6 := yes (c118 h · a1 u4 u1 u5)
    have u7 := yes (c265 h · a1 u4 u1)
    have u8 := (c512 h u0 ·)
    have u9 := (c308 h u0 ·)
    have u10 := (c8 h u0 ·)
    have u11 := yes (c220 h · a1 u4)
    have u12 := (c715 h · a1 a2)
    have u13 := yes (c225 h u11 · a2 u12)
    have u14 := (c721 h · u13 u3)
    have u15 := yes (c274 h u7 a0 a2 u12 ·)
    have u16 := (c45 h · u15)
    have u17 := (c49 h · u15)
    have u18 := (c53 h · u15)
    have u19 := (c57 h · u15)
    have u20 := (c273 h u15 a0 u7 ·)
    have u21 := (c315 h u9 · u16 u17 u18 u19)
    have u22 := (c515 h u8 · u16 u17 u18 u19)
    have u23 := (c264 h · u20)
    have u24 := (c726 h · u23 u22 u15 u6 u1 u10 u14 u13)
    have u25 := yes (c136 h u3 · u24)
    have u26 := yes (c137 h u25 ·)
    have u27 := (c234 h u26 ·)
    have u28 := yes (c320 h u26 ·)
    have u29 := yes (c230 h u13 u27 u24 ·)
    exact c317 h u29 u28 u21

theorem c728 : ¬ E m 2 4 5 → ¬ W m 419 2 4 → W m 400 2 4 → W m 464 2 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c136 h a3 · a0)
    have u1 := yes (c137 h u0 ·)
    have u2 := (c234 h u1 ·)
    have u3 := yes (c320 h u1 ·)
    have u4 := yes (c230 h a2 u2 a0 ·)
    exact c317 h u4 u3 a1

theorem c729 : E m 1 4 7 → W m 336 2 4 → W m 80 1 4 → ¬ W m 419 1 4 → ¬ E m 0 4 7 → W m 400 2 4 → W m 464 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c45 h · a0)
    have u1 := (c49 h · a0)
    have u2 := (c53 h · a0)
    have u3 := (c57 h · a0)
    have u4 := yes (c272 h a0 a1 ·)
    have u5 := (c315 h a3 · u0 u1 u2 u3)
    have u6 := (c262 h · u4)
    have u7 := yes (c267 h u4 a4 u6 ·)
    have u8 := yes (c613 h u7 ·)
    have u9 := yes (c618 h a0 · a2 u8)
    have u10 := yes (c728 h · u5 a5 a6)
    have u11 := yes (c228 h u10 · a5)
    have u12 := yes (c620 h u10 · u9)
    have u13 := yes (c237 h u11 ·)
    exact c622 h u13 u12

theorem c730 : E m 2 4 5 → W m 272 2 4 → W m 400 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c228 h a0 · a2)
    have u1 := yes (c460 h a0 · a1)
    have u2 := yes (c237 h u0 ·)
    exact c466 h u2 u1

theorem c731 : ¬ E m 0 4 5 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1
    have u0 := yes (c131 h · a0)
    have u1 := yes (c134 h u0 · a1)
    have u2 := (c704 h · u1 a1)
    have u3 := yes (c220 h · a0 u2)
    have u4 := (c715 h · a0 a1)
    have u5 := yes (c225 h u3 · a1 u4)
    have u6 := yes (c725 h · a0 a1)
    have u7 := (c23 h u6 ·)
    have u8 := (c24 h u6 ·)
    have u9 := (c307 h u6 ·)
    have u10 := (c308 h u6 ·)
    have u11 := yes (c454 h · a0 u2 u7)
    have u12 := yes (c600 h · a0 u2 u7 u8)
    have u13 := yes (c614 h · a0 u2 u7 u8)
    have u14 := yes (c727 h · a0 a1)
    have u15 := (c729 h · u14 u13 u10 u7 u5 u1)
    have u16 := yes (c459 h u11 · a1 u4 u15)
    have u17 := (c730 h · u16 u5)
    have u18 := yes (c136 h u1 · u17)
    have u19 := yes (c728 h u17 · u5 u1)
    have u20 := yes (c137 h u18 ·)
    have u21 := (c312 h · u19 u9 u10)
    have u22 := (c234 h u20 ·)
    have u23 := yes (c230 h u5 u22 u17 ·)
    have u24 := yes (c462 h u23 · u16)
    have u25 := yes (c468 h u24 ·)
    have u26 := (c605 h u25 ·)
    have u27 := (c603 h u23 u26 ·)
    have u28 := yes (c602 h u12 u27 a1 u4 u15 ·)
    have u29 := (c46 h · u28)
    have u30 := (c50 h · u28)
    have u31 := (c54 h · u28)
    exact c315 h u10 u19 u29 u30 u31 u21

theorem c732 : ¬ E m 2 3 4 → ¬ W m 470 2 4 → W m 488 2 3 → W m 306 2 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c695 h ·)
    have u1 := yes (c486 h a2 · a0)
    have u2 := yes (c487 h u1 ·)
    have u3 := yes (c169 h u2 ·)
    have u4 := (c503 h u2 ·)
    have u5 := yes (c167 h a1 u3 · u0 a0)
    exact c501 h u5 u4 a3

theorem c733 : ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → ¬ E m 1 4 7 → ¬ E m 2 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c731 h · a6)
    have u1 := (c21 h · u0)
    have u2 := yes (c481 h · u1)
    have u3 := yes (c484 h u2 · a2)
    have u4 := yes (c376 h u0 ·)
    have u5 := yes (c381 h u4 · a6 a5 a3)
    have u6 := yes (c494 h u0 ·)
    have u7 := yes (c500 h u6 · a6 a5 a3)
    have u8 := yes (c282 h u0 ·)
    have u9 := yes (c294 h u8 · a6 a5)
    have u10 := (c13 h · u0)
    have u11 := (c17 h · u0)
    have u12 := (c337 h · u10 u11 u1)
    have u13 := (c9 h · u0)
    have u14 := (c172 h · u13 u10 u11 u1)
    have u15 := (c156 h u0 ·)
    have u16 := yes (c114 h u0 ·)
    have u17 := (c162 h u15 · a0 a1 a2)
    have u18 := (c345 h u12 · a0 a1 a2)
    have u19 := yes (c732 h · u17 u3 u7)
    have u20 := (c79 h u19 ·)
    have u21 := (c80 h u19 ·)
    have u22 := (c81 h u19 ·)
    have u23 := yes (c696 h u19 u18 ·)
    have u24 := yes (c300 h u9 · a4 u20)
    have u25 := yes (c383 h u5 · a4 u20 u21)
    have u26 := yes (c174 h u14 u23 · a0 a1 a2)
    have u27 := (c384 h · u25)
    have u28 := (c46 h u26 ·)
    have u29 := yes (c304 h u24 u27 ·)
    have u30 := yes (c123 h u16 · a6 a5 a3 u28)
    have u31 := (c127 h u29 ·)
    exact c126 h u30 u31 a4 u20 u21 u22

theorem c734 : E m 2 3 4 → W m 48 2 4 → W m 304 2 4 → ¬ E m 2 4 5 → W m 432 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c79 h a0 ·)
    have u1 := (c80 h a0 ·)
    have u2 := (c81 h a0 ·)
    have u3 := yes (c300 h a4 · a3 u0)
    have u4 := yes (c383 h a2 · a3 u0 u1)
    have u5 := yes (c126 h a1 · a3 u0 u1 u2)
    have u6 := (c384 h · u4)
    have u7 := (c127 h · u5)
    exact c304 h u3 u6 u7

theorem c735 : E m 1 1 4 → W m 488 2 3 → ¬ E m 1 4 7 → ¬ E m 2 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c695 h ·)
    have u1 := yes (c731 h · a5)
    have u2 := yes (c376 h u1 ·)
    have u3 := yes (c381 h u2 · a5 a4 a2)
    have u4 := yes (c494 h u1 ·)
    have u5 := yes (c500 h u4 · a5 a4 a2)
    have u6 := yes (c282 h u1 ·)
    have u7 := yes (c294 h u6 · a5 a4)
    have u8 := (c13 h · u1)
    have u9 := (c21 h · u1)
    have u10 := (c17 h · u1)
    have u11 := (c337 h · u8 u10 u9)
    have u12 := (c156 h u1 ·)
    have u13 := yes (c114 h u1 ·)
    have u14 := (c27 h · u1)
    have u15 := (c50 h a0 ·)
    have u16 := yes (c123 h u13 · a5 a4 a2 u15)
    have u17 := (c734 h · u16 u3 a3 u7)
    have u18 := yes (c486 h a1 · u17)
    have u19 := yes (c732 h u17 · a1 u5)
    have u20 := yes (c487 h u18 ·)
    have u21 := yes (c158 h a0 u19 · u12)
    have u22 := (c255 h u20 ·)
    have u23 := yes (c352 h u20 ·)
    have u24 := (c503 h u20 ·)
    have u25 := (c154 h · u21)
    have u26 := (c253 h · u22 a3)
    have u27 := (c501 h · u24 u5)
    have u28 := (c249 h a0 u26 ·)
    have u29 := yes (c350 h · u23 u27 u0 u17)
    have u30 := yes (c247 h u28 · u25 u8 u14)
    have u31 := yes (c339 h a0 u29 · u11)
    exact c333 h u30 u31

theorem c736 : ¬ E m 1 3 4 → ¬ E m 1 4 7 → ¬ E m 2 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c695 h ·)
    have u1 := yes (c731 h · a4)
    have u2 := yes (c376 h u1 ·)
    have u3 := yes (c381 h u2 · a4 a3 a1)
    have u4 := yes (c494 h u1 ·)
    have u5 := yes (c500 h u4 · a4 a3 a1)
    have u6 := yes (c282 h u1 ·)
    have u7 := yes (c294 h u6 · a4 a3)
    have u8 := (c21 h · u1)
    have u9 := yes (c481 h · u8)
    have u10 := (c13 h · u1)
    have u11 := (c17 h · u1)
    have u12 := (c337 h · u10 u11 u8)
    have u13 := yes (c114 h u1 ·)
    have u14 := yes (c484 h u9 · a0)
    have u15 := (c735 h · u14 a1 a2 a3 a4)
    have u16 := yes (c733 h u15 · a0 a1 a2 a3 a4)
    have u17 := (c54 h u16 ·)
    have u18 := yes (c123 h u13 · a4 a3 a1 u17)
    have u19 := (c734 h · u18 u3 a2 u7)
    have u20 := yes (c486 h u14 · u19)
    have u21 := yes (c487 h u20 ·)
    have u22 := (c255 h u21 ·)
    have u23 := yes (c352 h u21 ·)
    have u24 := (c503 h u21 ·)
    have u25 := (c253 h · u22 a2)
    have u26 := (c501 h · u24 u5)
    have u27 := (c250 h u16 u25 ·)
    have u28 := yes (c350 h · u23 u26 u0 u19)
    have u29 := (c244 h · u27)
    have u30 := yes (c341 h u16 u28 · u12)
    exact c335 h u30 u29

theorem c737 : W m 432 3 5 → W m 48 2 4 → ¬ E m 2 4 5 → ¬ E m 1 4 6 → E m 0 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c25 h a4 ·)
    have u1 := (c32 h a4 ·)
    have u2 := (c288 h · u0 u1)
    have u3 := yes (c448 h · u1)
    have u4 := yes (c301 h · a0 a2)
    have u5 := (c293 h · u4 u2)
    have u6 := (c297 h u2 · a3 u5)
    have u7 := yes (c449 h u3 · u5)
    have u8 := (c299 h · a0 u6)
    have u9 := yes (c450 h u7 · u8)
    have u10 := yes (c451 h u9 ·)
    have u11 := (c129 h u10 ·)
    have u12 := yes (c303 h u10 ·)
    have u13 := (c125 h · u11 a1)
    exact c302 h u6 u12 u13 u8

theorem c738 : ¬ E m 1 4 7 → ¬ E m 2 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c695 h ·)
    have u1 := yes (c731 h · a3)
    have u2 := yes (c282 h u1 ·)
    have u3 := yes (c294 h u2 · a3 a2)
    have u4 := (c577 h u1 ·)
    have u5 := (c520 h u1 ·)
    have u6 := yes (c376 h u1 ·)
    have u7 := (c309 h u1 ·)
    have u8 := yes (c114 h u1 ·)
    have u9 := yes (c381 h u6 · a3 a2 a0)
    have u10 := yes (c736 h · a0 a1 a2 a3)
    have u11 := (c58 h u10 ·)
    have u12 := yes (c123 h u8 · a3 a2 a0 u11)
    have u13 := (c734 h · u12 u9 a1 u3)
    have u14 := (c737 h · u12 a1 a2 u1)
    have u15 := yes (c305 h u14 ·)
    have u16 := yes (c320 h u15 ·)
    have u17 := (c384 h u15 ·)
    have u18 := yes (c526 h u15 ·)
    have u19 := yes (c590 h u15 ·)
    have u20 := yes (c589 h · u19 u0 u13)
    have u21 := yes (c583 h u10 u20 · u4)
    have u22 := yes (c578 h u21 ·)
    have u23 := (c306 h u22 ·)
    have u24 := (c519 h u22 ·)
    have u25 := (c312 h u10 · u23 u7)
    have u26 := (c523 h u10 · u24 u5)
    have u27 := (c317 h · u16 u25)
    have u28 := yes (c525 h u26 u18 · u0 u13)
    have u29 := yes (c383 h u9 u17 a1 u27 ·)
    exact c72 h u28 u29

theorem c739 : ¬ E m 2 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c695 h ·)
    have u1 := yes (c731 h · a2)
    have u2 := yes (c282 h u1 ·)
    have u3 := yes (c294 h u2 · a2 a1)
    have u4 := (c21 h · u1)
    have u5 := yes (c481 h · u4)
    have u6 := (c13 h · u1)
    have u7 := (c17 h · u1)
    have u8 := (c337 h · u6 u7 u4)
    have u9 := (c9 h · u1)
    have u10 := (c172 h · u9 u6 u7 u4)
    have u11 := (c577 h u1 ·)
    have u12 := (c156 h u1 ·)
    have u13 := yes (c738 h · a0 a1 a2)
    have u14 := (c45 h · u13)
    have u15 := (c49 h · u13)
    have u16 := (c53 h · u13)
    have u17 := (c57 h · u13)
    have u18 := (c174 h u10 · u14 u15 u16 u17)
    have u19 := (c585 h u11 · u16 u17)
    have u20 := (c162 h u12 · u15 u16 u17)
    have u21 := (c345 h u8 · u15 u16 u17)
    have u22 := yes (c484 h u5 · u17)
    have u23 := (c696 h · u21 u18)
    have u24 := yes (c486 h u22 · u23)
    have u25 := (c589 h u19 · u0 u23)
    have u26 := yes (c487 h u24 ·)
    have u27 := (c590 h · u25)
    have u28 := (c103 h u26 ·)
    have u29 := yes (c169 h u26 ·)
    have u30 := (c304 h · u27 u28)
    have u31 := yes (c167 h u20 u29 · u0 u23)
    have u32 := yes (c300 h u3 u30 a0 ·)
    exact c71 h u31 u32

theorem c740 : E m 1 4 7 → E m 2 4 5 → E m 0 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c577 h a2 ·)
    have u1 := (c535 h a2 ·)
    have u2 := (c45 h · a0)
    have u3 := (c49 h · a0)
    have u4 := (c53 h · a0)
    have u5 := (c57 h · a0)
    have u6 := (c538 h u1 · u2 u3 u4 u5)
    have u7 := (c585 h u0 · u4 u5)
    have u8 := (c541 h a1 · u6)
    have u9 := (c587 h a1 · u7)
    have u10 := (c545 h · u8)
    have u11 := (c547 h · u8)
    exact c592 h u9 u10 u11

theorem c741 : ¬ E m 1 3 4 → ¬ E m 3 4 5 → W m 368 2 4 → E m 2 4 5 → W m 432 2 4 → E m 0 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c78 h · a3)
    have u1 := (c21 h · a5)
    have u2 := yes (c481 h · u1)
    have u3 := yes (c553 h a5 ·)
    have u4 := yes (c283 h a5 ·)
    have u5 := (c182 h a5 ·)
    have u6 := (c191 h u5 · a0)
    have u7 := yes (c484 h u2 · a0)
    have u8 := yes (c486 h u7 · u0)
    have u9 := yes (c487 h u8 ·)
    have u10 := (c99 h u9 ·)
    have u11 := (c103 h u9 ·)
    have u12 := (c104 h u9 ·)
    have u13 := yes (c199 h · u10 a1)
    have u14 := (c304 h · a1 u11)
    have u15 := (c570 h · a1 u11 u12)
    have u16 := yes (c192 h a3 u13 u6 ·)
    have u17 := (c298 h a3 u14 a4 ·)
    have u18 := (c566 h a3 u15 a2 ·)
    have u19 := yes (c296 h u4 u17 ·)
    have u20 := yes (c190 h u19 u16 ·)
    have u21 := (c562 h u19 u18 u3 ·)
    have u22 := (c185 h · u20)
    exact c559 h u21 u22

theorem c742 : ¬ E m 1 4 6 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1
    have u0 := yes (c731 h · a1)
    have u1 := yes (c552 h u0 ·)
    have u2 := yes (c452 h u0 ·)
    have u3 := yes (c376 h u0 ·)
    have u4 := yes (c282 h u0 ·)
    have u5 := yes (c219 h u0 ·)
    have u6 := yes (c201 h u0 ·)
    have u7 := yes (c200 h u0 ·)
    have u8 := yes (c114 h u0 ·)
    have u9 := yes (c294 h u4 · a1 a0)
    have u10 := yes (c739 h · a0 a1)
    have u11 := (c740 h · u10 u0)
    have u12 := yes (c381 h u3 · a1 a0 u11)
    have u13 := yes (c563 h u1 · a1 a0 u11)
    have u14 := yes (c382 h u10 · u12)
    have u15 := (c385 h · u14)
    have u16 := yes (c741 h · u15 u13 u10 u9 u0)
    have u17 := (c58 h u16 ·)
    have u18 := yes (c123 h u8 · a1 a0 u11 u17)
    have u19 := yes (c206 h u7 · a1 a0 u11 u17)
    have u20 := yes (c124 h u10 · u18)
    have u21 := yes (c207 h u10 · u19)
    have u22 := (c128 h · u20)
    have u23 := (c237 h · u22)
    have u24 := yes (c386 h u14 u22 ·)
    have u25 := (c229 h u10 u23 ·)
    have u26 := (c113 h u24 ·)
    have u27 := (c212 h u24 u21 ·)
    have u28 := yes (c226 h u5 u25 ·)
    have u29 := (c468 h · u26)
    have u30 := yes (c204 h u28 · u6)
    have u31 := yes (c457 h u28 · u2)
    have u32 := yes (c465 h u31 u29 ·)
    exact c209 h u32 u27 u30

theorem c743 : ¬ E m 1 4 5 → False :=
  by
    intro a0
    have u0 := yes (c731 h · a0)
    have u1 := (c13 h · u0)
    have u2 := (c17 h · u0)
    have u3 := (c21 h · u0)
    have u4 := (c25 h u0 ·)
    have u5 := (c32 h u0 ·)
    have u6 := (c130 h u0 ·)
    have u7 := (c337 h · u1 u2 u3)
    have u8 := yes (c481 h · u3)
    have u9 := (c288 h · u4 u5)
    have u10 := (c135 h u6 ·)
    have u11 := yes (c742 h · a0)
    have u12 := (c48 h · u11)
    have u13 := (c52 h · u11)
    have u14 := (c56 h · u11)
    have u15 := (c292 h u11 · u9)
    have u16 := (c345 h u7 · u12 u13 u14)
    have u17 := yes (c484 h u8 · u14)
    have u18 := (c678 h · u10 u2 u15 u3 u1)
    have u19 := yes (c486 h u17 · u18)
    have u20 := yes (c681 h u11 u16 u0 u18 ·)
    have u21 := yes (c487 h u19 ·)
    exact c98 h u20 u21

theorem c744 : E m 1 0 4 → False :=
  by
    intro a0
    have u0 := yes (c743 h ·)
    exact c43 h a0 u0

theorem c745 : E m 1 1 4 → False :=
  by
    intro a0
    have u0 := yes (c743 h ·)
    exact c47 h a0 u0

theorem c746 : E m 1 2 4 → False :=
  by
    intro a0
    have u0 := yes (c743 h ·)
    exact c51 h a0 u0

theorem c747 : E m 1 3 4 → False :=
  by
    intro a0
    have u0 := yes (c743 h ·)
    exact c55 h a0 u0

theorem c748 : E m 1 4 6 → False :=
  by
    intro a0
    have u0 := yes (c743 h ·)
    exact c59 h u0 a0

theorem c749 : E m 1 5 6 → False :=
  by
    intro a0
    have u0 := yes (c743 h ·)
    exact c60 h u0 a0

theorem c750 : E m 0 4 5 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1
    have u0 := yes (c743 h ·)
    have u1 := (c747 h ·)
    have u2 := (c21 h · a0)
    have u3 := (c156 h a0 ·)
    have u4 := yes (c494 h a0 ·)
    have u5 := yes (c495 h a0 ·)
    have u6 := yes (c481 h · u2)
    have u7 := (c159 h u0 · u3)
    have u8 := yes (c498 h u0 · u4 u5)
    have u9 := yes (c484 h u6 · u1)
    exact c732 h a1 u7 u9 u8

theorem c751 : W m 488 2 3 → E m 2 4 5 → False :=
  by
    intro a0 a1
    have u0 := (c695 h ·)
    have u1 := (c744 h ·)
    have u2 := yes (c743 h ·)
    have u3 := (c746 h ·)
    have u4 := (c745 h ·)
    have u5 := (c747 h ·)
    have u6 := (c78 h · a1)
    have u7 := (c750 h · u6)
    have u8 := (c70 h · a1)
    have u9 := (c67 h · a1)
    have u10 := yes (c485 h · a0)
    have u11 := yes (c486 h a0 · u6)
    have u12 := (c480 h · u10)
    have u13 := yes (c487 h u11 ·)
    have u14 := yes (c169 h u13 ·)
    have u15 := yes (c180 h u13 ·)
    have u16 := yes (c243 h u13 ·)
    have u17 := yes (c352 h u13 ·)
    have u18 := yes (c167 h · u14 u8 u0 u6)
    have u19 := yes (c177 h · u15 u9 u8 u0 u6)
    have u20 := yes (c241 h a1 u16 ·)
    have u21 := yes (c350 h · u17 u8 u0 u6)
    have u22 := yes (c160 h u2 u18 ·)
    have u23 := yes (c174 h · u19 u1 u4 u3 u5)
    have u24 := yes (c240 h u2 u20 ·)
    have u25 := yes (c345 h · u21 u4 u3 u5)
    have u26 := (c155 h · u22)
    have u27 := (c171 h · u23)
    have u28 := (c238 h · u24)
    have u29 := yes (c337 h u25 · u27 u12)
    have u30 := yes (c157 h u22 · u28 u26 u7)
    exact c1 h u29 u30

theorem c752 : E m 2 4 5 → False :=
  by
    intro a0
    have u0 := (c747 h ·)
    have u1 := yes (c743 h ·)
    have u2 := (c78 h · a0)
    have u3 := (c750 h · u2)
    have u4 := (c751 h · a0)
    have u5 := (c484 h · u4 u0)
    have u6 := yes (c481 h u5 ·)
    have u7 := (c22 h u6 ·)
    have u8 := (c23 h u6 ·)
    have u9 := yes (c220 h · u3 u7)
    have u10 := yes (c454 h · u3 u7 u8)
    have u11 := yes (c224 h u1 · u9)
    have u12 := yes (c455 h u1 · u10)
    have u13 := yes (c229 h a0 · u11)
    have u14 := yes (c461 h a0 · u12)
    have u15 := yes (c237 h u13 ·)
    exact c466 h u15 u14

theorem c753 : ¬ E m 2 5 6 → W m 48 2 4 → ¬ W m 432 2 6 → W m 400 2 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c232 h a3 · a0)
    have u1 := yes (c237 h u0 ·)
    have u2 := (c129 h u1 ·)
    have u3 := yes (c303 h u1 ·)
    have u4 := (c125 h · u2 a1)
    exact c302 h a2 u3 u4 a0

theorem c754 : E m 2 5 6 → W m 16 2 5 → W m 272 2 5 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c463 h a0 · a2)
    have u1 := yes (c604 h a0 · a1)
    have u2 := yes (c468 h u0 ·)
    exact c605 h u2 u1

theorem c755 : E m 0 3 4 → ¬ E m 0 4 5 → False :=
  by
    intro a0 a1
    have u0 := (c752 h ·)
    have u1 := (c749 h ·)
    have u2 := (c748 h ·)
    have u3 := yes (c743 h ·)
    have u4 := (c6 h a0 ·)
    have u5 := (c22 h a0 ·)
    have u6 := (c23 h a0 ·)
    have u7 := (c24 h a0 ·)
    have u8 := (c246 h a0 ·)
    have u9 := (c470 h a0 ·)
    have u10 := (c643 h a0 ·)
    have u11 := yes (c220 h · a1 u5)
    have u12 := yes (c454 h · a1 u5 u6)
    have u13 := yes (c118 h · a1 u5 u6 u7)
    have u14 := yes (c600 h · a1 u5 u6 u7)
    have u15 := yes (c224 h u3 · u11)
    have u16 := yes (c455 h u3 · u12)
    have u17 := yes (c601 h u3 · u14)
    have u18 := (c754 h · u17 u16)
    have u19 := yes (c232 h u15 · u18)
    have u20 := (c235 h · u19)
    have u21 := yes (c237 h u19 ·)
    have u22 := (c105 h · u21)
    have u23 := (c106 h · u21)
    have u24 := (c108 h · u21)
    have u25 := (c466 h u21 ·)
    have u26 := yes (c474 h u21 ·)
    have u27 := yes (c661 h u21 ·)
    have u28 := yes (c257 h · u22 u23 u24 u20)
    have u29 := yes (c464 h u16 u25 u18 ·)
    have u30 := (c83 h · u29)
    have u31 := (c84 h · u29)
    have u32 := (c85 h · u29)
    have u33 := (c87 h · u29)
    have u34 := yes (c655 h u29 u27 ·)
    have u35 := yes (c473 h · u26 u30 u31 u32 u33 u0)
    have u36 := yes (c254 h · u28 u31 u32 u33 u0)
    have u37 := yes (c651 h u3 u34 u10 ·)
    have u38 := yes (c472 h u3 u35 u9 ·)
    have u39 := yes (c251 h u3 u36 u8 ·)
    have u40 := (c645 h · u37)
    have u41 := (c469 h · u38)
    have u42 := (c471 h · u38)
    have u43 := (c288 h · u5 u42)
    have u44 := (c297 h u43 · u2 u1)
    have u45 := (c753 h u18 · u44 u15)
    have u46 := (c120 h u3 u45 u13 ·)
    have u47 := yes (c248 h u39 · u41 u4 a1)
    have u48 := yes (c119 h u46 u42 u40 ·)
    exact c29 h u47 u48

theorem c756 : E m 2 4 6 → ¬ E m 2 3 4 → ¬ E m 0 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c695 h ·)
    have u1 := (c744 h ·)
    have u2 := yes (c743 h ·)
    have u3 := (c746 h ·)
    have u4 := (c745 h ·)
    have u5 := (c747 h ·)
    have u6 := (c755 h · a2)
    have u7 := yes (c481 h · u6)
    have u8 := yes (c484 h u7 · u5)
    have u9 := yes (c486 h u8 · a1)
    have u10 := yes (c487 h u9 ·)
    have u11 := yes (c352 h u10 ·)
    have u12 := yes (c243 h u10 ·)
    have u13 := yes (c180 h u10 ·)
    have u14 := yes (c169 h u10 ·)
    have u15 := (c68 h · a0)
    have u16 := (c71 h · a0)
    have u17 := yes (c242 h · u12 u15 u16 u0 a1)
    have u18 := yes (c177 h · u13 u15 u16 u0 a1)
    have u19 := yes (c167 h · u14 u16 u0 a1)
    have u20 := yes (c350 h · u11 u16 u0 a1)
    have u21 := yes (c240 h u2 u17 ·)
    have u22 := yes (c174 h · u18 u1 u4 u3 u5)
    have u23 := yes (c160 h u2 u19 ·)
    have u24 := yes (c345 h · u20 u4 u3 u5)
    have u25 := (c238 h · u21)
    have u26 := (c239 h · u21)
    have u27 := (c171 h · u22)
    have u28 := yes (c157 h u23 · u25 u26 a2)
    have u29 := yes (c337 h u24 · u27 u6)
    exact c1 h u29 u28

theorem c757 : ¬ E m 0 4 6 → ¬ E m 2 3 4 → ¬ E m 0 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c747 h ·)
    have u1 := (c695 h ·)
    have u2 := yes (c743 h ·)
    have u3 := (c752 h ·)
    have u4 := (c755 h · a2)
    have u5 := yes (c481 h · u4)
    have u6 := yes (c484 h u5 · u0)
    have u7 := yes (c486 h u6 · a1)
    have u8 := yes (c487 h u7 ·)
    have u9 := (c599 h u8 ·)
    have u10 := (c756 h · a1 a2)
    have u11 := (c598 h · u9 u3 u10)
    have u12 := (c102 h u8 ·)
    have u13 := (c103 h u8 ·)
    have u14 := (c304 h · u12 u13)
    have u15 := (c300 h · u14 u3 u10)
    have u16 := yes (c419 h u8 ·)
    have u17 := yes (c418 h · u16 u1 a1)
    have u18 := yes (c412 h u2 u17 ·)
    have u19 := (c408 h · u18)
    have u20 := (c104 h u8 ·)
    have u21 := (c570 h · u12 u13 u20)
    have u22 := yes (c169 h u8 ·)
    have u23 := (c132 h · a2)
    have u24 := (c133 h u2 · u23)
    have u25 := yes (c286 h · a2 a0)
    have u26 := yes (c557 h · a2 a0 u19)
    have u27 := (c291 h u2 u15 u25 ·)
    have u28 := (c667 h a2 a0 · u11 u24 u15)
    have u29 := yes (c287 h u27 ·)
    have u30 := yes (c167 h u28 u22 · u1 a1)
    have u31 := yes (c555 h u29 ·)
    have u32 := (c72 h u30 ·)
    have u33 := yes (c560 h u2 · u26 u31)
    exact c567 h u33 u21 u3 u10 u32

theorem c758 : ¬ E m 2 3 4 → ¬ E m 0 4 5 → False :=
  by
    intro a0 a1
    have u0 := (c746 h ·)
    have u1 := (c745 h ·)
    have u2 := (c747 h ·)
    have u3 := yes (c743 h ·)
    have u4 := (c695 h ·)
    have u5 := (c752 h ·)
    have u6 := (c755 h · a1)
    have u7 := yes (c481 h · u6)
    have u8 := yes (c484 h u7 · u2)
    have u9 := yes (c486 h u8 · a0)
    have u10 := yes (c487 h u9 ·)
    have u11 := (c102 h u10 ·)
    have u12 := (c103 h u10 ·)
    have u13 := (c104 h u10 ·)
    have u14 := yes (c352 h u10 ·)
    have u15 := yes (c419 h u10 ·)
    have u16 := (c570 h · u11 u12 u13)
    have u17 := yes (c418 h · u15 u4 a0)
    have u18 := yes (c413 h u3 u17 ·)
    have u19 := (c409 h · u18)
    have u20 := (c756 h · a0 a1)
    have u21 := yes (c757 h · a0 a1)
    have u22 := (c14 h · u21)
    have u23 := (c18 h · u21)
    have u24 := (c40 h u21 ·)
    have u25 := yes (c554 h u21 ·)
    have u26 := (c337 h · u22 u23 u6)
    have u27 := yes (c558 h · u24 u19)
    have u28 := (c345 h u26 · u1 u0 u2)
    have u29 := yes (c560 h u3 · u25 u27)
    have u30 := yes (c350 h u28 u14 · u4 a0)
    have u31 := yes (c567 h u29 u16 u5 u20 ·)
    exact c72 h u30 u31

theorem c759 : E m 0 4 6 → ¬ E m 0 4 5 → False :=
  by
    intro a0 a1
    have u0 := yes (c743 h ·)
    have u1 := yes (c758 h · a1)
    have u2 := (c755 h · a1)
    have u3 := (c132 h · a1)
    have u4 := (c133 h u0 · u3)
    have u5 := (c14 h · a0)
    have u6 := (c18 h · a0)
    have u7 := (c284 h a0 ·)
    have u8 := yes (c678 h u1 u4 u6 · u2 u5)
    exact c295 h u7 u8

theorem c760 : ¬ E m 0 2 4 → ¬ E m 0 1 4 → ¬ E m 0 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c752 h ·)
    have u1 := (c746 h ·)
    have u2 := (c745 h ·)
    have u3 := (c744 h ·)
    have u4 := (c747 h ·)
    have u5 := (c749 h ·)
    have u6 := (c748 h ·)
    have u7 := yes (c743 h ·)
    have u8 := (c759 h · a2)
    have u9 := yes (c220 h · a2 u8)
    have u10 := yes (c224 h u7 · u9)
    have u11 := yes (c758 h · a2)
    have u12 := (c79 h u11 ·)
    have u13 := (c755 h · a2)
    have u14 := (c221 h · a2)
    have u15 := (c223 h u7 · u14)
    have u16 := (c231 h u15 ·)
    have u17 := (c132 h · a2)
    have u18 := (c133 h u7 · u17)
    have u19 := (c337 h · a1 a0 u13)
    have u20 := yes (c678 h u11 u18 a0 · u13 a1)
    have u21 := (c345 h u19 · u2 u1 u4)
    have u22 := yes (c290 h u7 u20 ·)
    have u23 := yes (c300 h u20 · u0 u12)
    have u24 := yes (c696 h u11 u21 ·)
    have u25 := (c285 h · u22)
    have u26 := yes (c174 h · u24 u3 u2 u1 u4)
    have u27 := (c222 h · u8 u25)
    have u28 := (c288 h · u8 u25)
    have u29 := yes (c172 h u26 · a1 a0 u13)
    have u30 := (c227 h u27 · u6 u5)
    have u31 := (c297 h u28 · u6 u5)
    have u32 := (c11 h u29 ·)
    have u33 := (c12 h u29 ·)
    have u34 := yes (c687 h · u31 u30 u23 u16 u12)
    have u35 := yes (c454 h · a2 u8 u32)
    have u36 := yes (c600 h · a2 u8 u32 u33)
    have u37 := (c235 h u34 ·)
    have u38 := yes (c455 h u7 · u35)
    have u39 := yes (c601 h u7 · u36)
    have u40 := yes (c232 h u10 u37 ·)
    exact c754 h u40 u39 u38

theorem c761 : E m 0 2 4 → E m 2 3 4 → False :=
  by
    intro a0 a1
    have u0 := (c744 h ·)
    have u1 := (c746 h ·)
    have u2 := (c745 h ·)
    have u3 := (c747 h ·)
    have u4 := (c171 h a0 ·)
    have u5 := (c334 h a0 ·)
    have u6 := (c174 h u4 · u0 u2 u1 u3)
    have u7 := (c345 h u5 · u2 u1 u3)
    exact c696 h a1 u7 u6

theorem c762 : ¬ E m 0 4 5 → False :=
  by
    intro a0
    have u0 := yes (c743 h ·)
    have u1 := (c752 h ·)
    have u2 := yes (c758 h · a0)
    have u3 := (c79 h u2 ·)
    have u4 := (c759 h · a0)
    have u5 := yes (c220 h · a0 u4)
    have u6 := yes (c224 h u0 · u5)
    have u7 := (c761 h · u2)
    have u8 := yes (c760 h u7 · a0)
    have u9 := (c15 h u8 ·)
    have u10 := (c16 h u8 ·)
    have u11 := yes (c389 h u8 ·)
    have u12 := yes (c642 h u8 ·)
    have u13 := yes (c454 h · a0 u4 u9)
    have u14 := yes (c600 h · a0 u4 u9 u10)
    have u15 := yes (c392 h u0 · u11)
    have u16 := yes (c650 h u0 · u12)
    have u17 := yes (c455 h u0 · u13)
    have u18 := yes (c601 h u0 · u14)
    have u19 := (c754 h · u18 u17)
    have u20 := yes (c232 h u6 · u19)
    have u21 := (c235 h · u20)
    have u22 := yes (c237 h u20 ·)
    have u23 := (c256 h · u21)
    have u24 := (c111 h · u22)
    have u25 := (c395 h u22 ·)
    have u26 := yes (c661 h u22 ·)
    have u27 := yes (c662 h u22 ·)
    have u28 := (c253 h · u23 u1)
    have u29 := (c304 h · u21 u24)
    have u30 := yes (c394 h u15 u25 u19 ·)
    have u31 := (c300 h · u29 u1 u3)
    have u32 := yes (c656 h u30 · u16)
    have u33 := yes (c673 h u8 · u28 u31)
    have u34 := (c664 h · u26 u27 u32)
    exact c653 h u2 u34 u33

theorem c763 : ¬ W m 48 1 4 → False :=
  by
    intro a0
    have u0 := yes (c762 h ·)
    exact c114 h u0 a0

theorem c764 : ¬ W m 48 1 5 → False :=
  by
    intro a0
    have u0 := yes (c762 h ·)
    exact c115 h u0 a0

theorem c765 : ¬ W m 432 1 4 → False :=
  by
    intro a0
    have u0 := yes (c762 h ·)
    exact c282 h u0 a0

theorem c766 : ¬ W m 432 1 5 → False :=
  by
    intro a0
    have u0 := yes (c762 h ·)
    exact c283 h u0 a0

theorem c767 : ¬ W m 304 1 4 → False :=
  by
    intro a0
    have u0 := yes (c762 h ·)
    exact c376 h u0 a0

theorem c768 : ¬ W m 304 1 5 → False :=
  by
    intro a0
    have u0 := yes (c762 h ·)
    exact c377 h u0 a0

theorem c769 : ¬ E m 2 3 4 → False :=
  by
    intro a0
    have u0 := yes (c762 h ·)
    exact c750 h u0 a0

theorem c770 : ¬ W m 48 2 4 → False :=
  by
    intro a0
    have u0 := yes (c764 h ·)
    have u1 := yes (c763 h ·)
    have u2 := yes (c743 h ·)
    exact c120 h u2 a0 u1 u0

theorem c771 : ¬ W m 432 2 4 → False :=
  by
    intro a0
    have u0 := yes (c766 h ·)
    have u1 := yes (c765 h ·)
    have u2 := yes (c743 h ·)
    exact c291 h u2 a0 u1 u0

theorem c772 : ¬ W m 304 2 4 → False :=
  by
    intro a0
    have u0 := yes (c768 h ·)
    have u1 := yes (c767 h ·)
    have u2 := yes (c743 h ·)
    exact c380 h u2 a0 u1 u0

theorem c773 : False :=
  by
    have u0 := yes (c770 h ·)
    have u1 := yes (c772 h ·)
    have u2 := yes (c769 h ·)
    have u3 := (c752 h ·)
    have u4 := yes (c771 h ·)
    exact c734 h u2 u0 u1 u3 u4

end DepthNineCase19

theorem Bounds.d9_prefix_19 : Bounds.d9_prefix_19.Statement := fun _ => DepthNineCase19.c773
