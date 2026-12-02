import Bounds.DepthNineStatements
open NinePrefix
namespace DepthNineCase18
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

private theorem finalYes {m : Layers} (h : (CompletesAt 18) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 18 x = r) (hi : i < 9) (one : outputOne x i) : W m r 4 i := by
  subst r
  exact (h x hx i hi).mpr one

private theorem finalNo {m : Layers} (h : (CompletesAt 18) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 18 x = r) (hi : i < 9) (zero : ¬ outputOne x i) : ¬ W m r 4 i := by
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
private theorem f0 (h : (CompletesAt 18) m) : ¬ W m 488 4 3 :=
  finalNo h (x := 47) (by decide) (by decide) (by decide) (by decide)

private theorem f1 (h : (CompletesAt 18) m) : ¬ W m 416 4 5 :=
  finalNo h (x := 11) (by decide) (by decide) (by decide) (by decide)

private theorem f2 (h : (CompletesAt 18) m) : W m 416 4 6 :=
  finalYes h (x := 11) (by decide) (by decide) (by decide) (by decide)

private theorem f3 (h : (CompletesAt 18) m) : ¬ W m 456 4 4 :=
  finalNo h (x := 71) (by decide) (by decide) (by decide) (by decide)

private theorem f4 (h : (CompletesAt 18) m) : W m 456 4 5 :=
  finalYes h (x := 71) (by decide) (by decide) (by decide) (by decide)

private theorem f5 (h : (CompletesAt 18) m) : ¬ W m 288 4 6 :=
  finalNo h (x := 9) (by decide) (by decide) (by decide) (by decide)

private theorem f6 (h : (CompletesAt 18) m) : W m 492 4 3 :=
  finalYes h (x := 111) (by decide) (by decide) (by decide) (by decide)

private theorem f7 (h : (CompletesAt 18) m) : ¬ W m 492 4 2 :=
  finalNo h (x := 111) (by decide) (by decide) (by decide) (by decide)

private theorem f8 (h : (CompletesAt 18) m) : ¬ W m 192 4 6 :=
  finalNo h (x := 6) (by decide) (by decide) (by decide) (by decide)

private theorem f9 (h : (CompletesAt 18) m) : W m 432 4 5 :=
  finalYes h (x := 27) (by decide) (by decide) (by decide) (by decide)

private theorem f10 (h : (CompletesAt 18) m) : ¬ W m 432 4 4 :=
  finalNo h (x := 27) (by decide) (by decide) (by decide) (by decide)

private theorem f11 (h : (CompletesAt 18) m) : ¬ W m 498 4 2 :=
  finalNo h (x := 159) (by decide) (by decide) (by decide) (by decide)

private theorem f12 (h : (CompletesAt 18) m) : W m 498 4 3 :=
  finalYes h (x := 159) (by decide) (by decide) (by decide) (by decide)

private theorem f13 (h : (CompletesAt 18) m) : W m 490 4 3 :=
  finalYes h (x := 175) (by decide) (by decide) (by decide) (by decide)

private theorem f14 (h : (CompletesAt 18) m) : ¬ W m 490 4 2 :=
  finalNo h (x := 175) (by decide) (by decide) (by decide) (by decide)

private theorem f15 (h : (CompletesAt 18) m) : W m 424 4 5 :=
  finalYes h (x := 43) (by decide) (by decide) (by decide) (by decide)

private theorem f16 (h : (CompletesAt 18) m) : ¬ W m 304 4 5 :=
  finalNo h (x := 25) (by decide) (by decide) (by decide) (by decide)

private theorem f17 (h : (CompletesAt 18) m) : W m 304 4 6 :=
  finalYes h (x := 25) (by decide) (by decide) (by decide) (by decide)

private theorem f18 (h : (CompletesAt 18) m) : W m 494 4 2 :=
  finalYes h (x := 239) (by decide) (by decide) (by decide) (by decide)

private theorem f19 (h : (CompletesAt 18) m) : ¬ W m 224 4 5 :=
  finalNo h (x := 14) (by decide) (by decide) (by decide) (by decide)

private theorem f20 (h : (CompletesAt 18) m) : ¬ W m 392 4 5 :=
  finalNo h (x := 69) (by decide) (by decide) (by decide) (by decide)

private theorem f21 (h : (CompletesAt 18) m) : W m 440 4 4 :=
  finalYes h (x := 59) (by decide) (by decide) (by decide) (by decide)

private theorem f22 (h : (CompletesAt 18) m) : ¬ W m 440 4 3 :=
  finalNo h (x := 59) (by decide) (by decide) (by decide) (by decide)

private theorem f23 (h : (CompletesAt 18) m) : W m 499 4 2 :=
  finalYes h (x := 415) (by decide) (by decide) (by decide) (by decide)

private theorem f24 (h : (CompletesAt 18) m) : ¬ W m 482 4 3 :=
  finalNo h (x := 143) (by decide) (by decide) (by decide) (by decide)

private theorem f25 (h : (CompletesAt 18) m) : W m 482 4 4 :=
  finalYes h (x := 143) (by decide) (by decide) (by decide) (by decide)

private theorem f26 (h : (CompletesAt 18) m) : ¬ W m 450 4 4 :=
  finalNo h (x := 135) (by decide) (by decide) (by decide) (by decide)

private theorem f27 (h : (CompletesAt 18) m) : W m 444 4 3 :=
  finalYes h (x := 125) (by decide) (by decide) (by decide) (by decide)

private theorem f28 (h : (CompletesAt 18) m) : W m 444 4 4 :=
  finalYes h (x := 125) (by decide) (by decide) (by decide) (by decide)

private theorem f29 (h : (CompletesAt 18) m) : ¬ W m 240 4 4 :=
  finalNo h (x := 30) (by decide) (by decide) (by decide) (by decide)

private theorem f30 (h : (CompletesAt 18) m) : ¬ W m 312 4 4 :=
  finalNo h (x := 57) (by decide) (by decide) (by decide) (by decide)

private theorem f31 (h : (CompletesAt 18) m) : W m 312 4 5 :=
  finalYes h (x := 57) (by decide) (by decide) (by decide) (by decide)

private theorem f32 (h : (CompletesAt 18) m) : W m 495 4 1 :=
  finalYes h (x := 495) (by decide) (by decide) (by decide) (by decide)

private theorem f33 (h : (CompletesAt 18) m) : ¬ W m 458 4 3 :=
  finalNo h (x := 199) (by decide) (by decide) (by decide) (by decide)

private theorem f34 (h : (CompletesAt 18) m) : W m 458 4 4 :=
  finalYes h (x := 199) (by decide) (by decide) (by decide) (by decide)

private theorem f35 (h : (CompletesAt 18) m) : ¬ W m 48 4 6 :=
  finalNo h (x := 24) (by decide) (by decide) (by decide) (by decide)

private theorem f36 (h : (CompletesAt 18) m) : W m 491 4 2 :=
  finalYes h (x := 431) (by decide) (by decide) (by decide) (by decide)

private theorem f37 (h : (CompletesAt 18) m) : ¬ W m 176 4 5 :=
  finalNo h (x := 26) (by decide) (by decide) (by decide) (by decide)

private theorem f38 (h : (CompletesAt 18) m) : W m 428 4 4 :=
  finalYes h (x := 109) (by decide) (by decide) (by decide) (by decide)

private theorem f39 (h : (CompletesAt 18) m) : ¬ W m 296 4 5 :=
  finalNo h (x := 41) (by decide) (by decide) (by decide) (by decide)

private theorem f40 (h : (CompletesAt 18) m) : W m 483 4 3 :=
  finalYes h (x := 399) (by decide) (by decide) (by decide) (by decide)

private theorem f41 (h : (CompletesAt 18) m) : W m 451 4 4 :=
  finalYes h (x := 391) (by decide) (by decide) (by decide) (by decide)

private theorem f42 (h : (CompletesAt 18) m) : ¬ W m 232 4 4 :=
  finalNo h (x := 46) (by decide) (by decide) (by decide) (by decide)

private theorem f43 (h : (CompletesAt 18) m) : W m 232 4 5 :=
  finalYes h (x := 46) (by decide) (by decide) (by decide) (by decide)

private theorem f44 (h : (CompletesAt 18) m) : ¬ W m 136 4 6 :=
  finalNo h (x := 68) (by decide) (by decide) (by decide) (by decide)

private theorem f45 (h : (CompletesAt 18) m) : ¬ W m 459 4 2 :=
  finalNo h (x := 455) (by decide) (by decide) (by decide) (by decide)

private theorem f46 (h : (CompletesAt 18) m) : W m 459 4 3 :=
  finalYes h (x := 455) (by decide) (by decide) (by decide) (by decide)

private theorem f47 (h : (CompletesAt 18) m) : W m 434 4 4 :=
  finalYes h (x := 155) (by decide) (by decide) (by decide) (by decide)

private theorem f48 (h : (CompletesAt 18) m) : W m 446 4 2 :=
  finalYes h (x := 381) (by decide) (by decide) (by decide) (by decide)

private theorem f49 (h : (CompletesAt 18) m) : W m 446 4 3 :=
  finalYes h (x := 381) (by decide) (by decide) (by decide) (by decide)

private theorem f50 (h : (CompletesAt 18) m) : W m 248 4 4 :=
  finalYes h (x := 62) (by decide) (by decide) (by decide) (by decide)

private theorem f51 (h : (CompletesAt 18) m) : ¬ W m 248 4 3 :=
  finalNo h (x := 62) (by decide) (by decide) (by decide) (by decide)

private theorem f52 (h : (CompletesAt 18) m) : W m 442 4 3 :=
  finalYes h (x := 187) (by decide) (by decide) (by decide) (by decide)

private theorem f53 (h : (CompletesAt 18) m) : W m 442 4 4 :=
  finalYes h (x := 187) (by decide) (by decide) (by decide) (by decide)

private theorem f54 (h : (CompletesAt 18) m) : ¬ W m 418 4 4 :=
  finalNo h (x := 139) (by decide) (by decide) (by decide) (by decide)

private theorem f55 (h : (CompletesAt 18) m) : W m 418 4 5 :=
  finalYes h (x := 139) (by decide) (by decide) (by decide) (by decide)

private theorem f56 (h : (CompletesAt 18) m) : ¬ W m 200 4 5 :=
  finalNo h (x := 70) (by decide) (by decide) (by decide) (by decide)

private theorem f57 (h : (CompletesAt 18) m) : ¬ W m 40 4 6 :=
  finalNo h (x := 40) (by decide) (by decide) (by decide) (by decide)

private theorem f58 (h : (CompletesAt 18) m) : W m 430 4 3 :=
  finalYes h (x := 365) (by decide) (by decide) (by decide) (by decide)

private theorem f59 (h : (CompletesAt 18) m) : ¬ W m 386 4 5 :=
  finalNo h (x := 131) (by decide) (by decide) (by decide) (by decide)

private theorem f60 (h : (CompletesAt 18) m) : W m 184 4 5 :=
  finalYes h (x := 58) (by decide) (by decide) (by decide) (by decide)

private theorem f61 (h : (CompletesAt 18) m) : W m 426 4 4 :=
  finalYes h (x := 171) (by decide) (by decide) (by decide) (by decide)

private theorem f62 (h : (CompletesAt 18) m) : ¬ W m 56 4 5 :=
  finalNo h (x := 56) (by decide) (by decide) (by decide) (by decide)

private theorem b0 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 4) (a4 : ¬ E m t 3 4) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b1 {t : Nat} (lim : 3 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a3 : ¬ E m t 3 4) : False := by
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b2 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 6) (a6 : ¬ E m t 5 6) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b3 {t : Nat} (lim : 5 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a5 : ¬ E m t 5 6) : False := by
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b4 {t : Nat} (lim : 5 ≤ m.partner t 5 ∧ m.partner t 5 < 5) : False := by
  omega

private theorem b5 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 5) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b6 {t : Nat} (lim : 3 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b7 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 5) (a5 : ¬ E m t 4 5) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b8 {t : Nat} (lim : 3 ≤ m.partner t 3 ∧ m.partner t 3 < 3) : False := by
  omega

private theorem b9 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 7) (a6 : ¬ E m t 5 6) (a7 : ¬ E m t 5 7) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  have h7 : m.partner t 5 ≠ 7 := fun v => a7 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b10 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 4) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b11 {t : Nat} (lim : 2 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b12 {t : Nat} (lim : 2 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a2 : ¬ E m t 2 3) : False := by
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b13 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 8) (a7 : ¬ E m t 6 7) (a8 : ¬ E m t 6 8) : False := by
  have h7 : m.partner t 6 ≠ 7 := fun v => a7 ((edge m (by decide : 6 < 9)).mpr v)
  have h8 : m.partner t 6 ≠ 8 := fun v => a8 ((edge m (by decide : 6 < 9)).mpr v)
  omega

private theorem b14 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 6) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b15 {t : Nat} (lim : 4 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b16 {t : Nat} (lim : 4 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a4 : ¬ E m t 4 5) : False := by
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b17 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 3) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b18 {t : Nat} (lim : 1 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a1 : ¬ E m t 1 2) : False := by
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b19 {t : Nat} (lim : 1 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b20 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 4) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b21 {t : Nat} (lim : 1 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b22 {t : Nat} (lim : 3 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a3 : ¬ E m t 3 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h3 : m.partner t 6 ≠ 3 := fun v => a3 ((show E m t 6 3 from (edge m (by decide : 6 < 9)).mpr v))
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b23 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 7) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b24 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 7) (a7 : ¬ E m t 6 7) : False := by
  have h7 : m.partner t 6 ≠ 7 := fun v => a7 ((edge m (by decide : 6 < 9)).mpr v)
  omega

private theorem b25 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 8) (a6 : ¬ E m t 5 6) (a7 : ¬ E m t 5 7) (a8 : ¬ E m t 5 8) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  have h7 : m.partner t 5 ≠ 7 := fun v => a7 ((edge m (by decide : 5 < 9)).mpr v)
  have h8 : m.partner t 5 ≠ 8 := fun v => a8 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b26 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 6) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b27 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 6) : False := by
  omega

private theorem b28 {t : Nat} (lim : 0 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a0 : ¬ E m t 0 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h0 : m.partner t 3 ≠ 0 := fun v => a0 ((show E m t 3 0 from (edge m (by decide : 3 < 9)).mpr v))
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b29 {t : Nat} (lim : 2 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a2 : ¬ E m t 2 6) (a3 : ¬ E m t 3 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h2 : m.partner t 6 ≠ 2 := fun v => a2 ((show E m t 6 2 from (edge m (by decide : 6 < 9)).mpr v))
  have h3 : m.partner t 6 ≠ 3 := fun v => a3 ((show E m t 6 3 from (edge m (by decide : 6 < 9)).mpr v))
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b30 {t : Nat} (lim : 2 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b31 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 8) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) (a8 : ¬ E m t 4 8) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  have h8 : m.partner t 4 ≠ 8 := fun v => a8 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b32 {t : Nat} (lim : 3 ≤ m.partner t 7 ∧ m.partner t 7 < 7) (a3 : ¬ E m t 3 7) (a4 : ¬ E m t 4 7) (a5 : ¬ E m t 5 7) (a6 : ¬ E m t 6 7) : False := by
  have h3 : m.partner t 7 ≠ 3 := fun v => a3 ((show E m t 7 3 from (edge m (by decide : 7 < 9)).mpr v))
  have h4 : m.partner t 7 ≠ 4 := fun v => a4 ((show E m t 7 4 from (edge m (by decide : 7 < 9)).mpr v))
  have h5 : m.partner t 7 ≠ 5 := fun v => a5 ((show E m t 7 5 from (edge m (by decide : 7 < 9)).mpr v))
  have h6 : m.partner t 7 ≠ 6 := fun v => a6 ((show E m t 7 6 from (edge m (by decide : 7 < 9)).mpr v))
  omega

private theorem b33 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 7) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) (a7 : ¬ E m t 3 7) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  have h7 : m.partner t 3 ≠ 7 := fun v => a7 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b34 {t : Nat} (lim : 0 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a0 : ¬ E m t 0 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h0 : m.partner t 4 ≠ 0 := fun v => a0 ((show E m t 4 0 from (edge m (by decide : 4 < 9)).mpr v))
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b35 {t : Nat} (lim : 1 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a1 : ¬ E m t 1 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h1 : m.partner t 5 ≠ 1 := fun v => a1 ((show E m t 5 1 from (edge m (by decide : 5 < 9)).mpr v))
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b36 {t : Nat} (lim : 0 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a0 : ¬ E m t 0 5) (a1 : ¬ E m t 1 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h0 : m.partner t 5 ≠ 0 := fun v => a0 ((show E m t 5 0 from (edge m (by decide : 5 < 9)).mpr v))
  have h1 : m.partner t 5 ≠ 1 := fun v => a1 ((show E m t 5 1 from (edge m (by decide : 5 < 9)).mpr v))
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b37 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 8) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) (a7 : ¬ E m t 3 7) (a8 : ¬ E m t 3 8) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  have h7 : m.partner t 3 ≠ 7 := fun v => a7 ((edge m (by decide : 3 < 9)).mpr v)
  have h8 : m.partner t 3 ≠ 8 := fun v => a8 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b38 {t : Nat} (lim : 1 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a1 : ¬ E m t 1 6) (a2 : ¬ E m t 2 6) (a3 : ¬ E m t 3 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h1 : m.partner t 6 ≠ 1 := fun v => a1 ((show E m t 6 1 from (edge m (by decide : 6 < 9)).mpr v))
  have h2 : m.partner t 6 ≠ 2 := fun v => a2 ((show E m t 6 2 from (edge m (by decide : 6 < 9)).mpr v))
  have h3 : m.partner t 6 ≠ 3 := fun v => a3 ((show E m t 6 3 from (edge m (by decide : 6 < 9)).mpr v))
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

variable (h : (CompletesAt 18) m)
include h

theorem c0 : E m 0 1 2 → E m 0 1 4 → False :=
  fun a0 a1 => X 1 2 4 0 lt19 (by decide) a0 a1

theorem c1 : E m 0 1 3 → E m 0 1 4 → False :=
  fun a0 a1 => X 1 3 4 0 lt19 (by decide) a0 a1

theorem c2 : E m 0 1 3 → E m 0 1 6 → False :=
  fun a0 a1 => X 1 3 6 0 lt19 (by decide) a0 a1

theorem c3 : E m 0 1 4 → E m 0 1 5 → False :=
  fun a0 a1 => X 1 4 5 0 lt19 (by decide) a0 a1

theorem c4 : E m 0 1 2 → E m 0 2 4 → False :=
  fun a0 a1 => X 2 1 4 0 lt29 (by decide) a0 a1

theorem c5 : E m 0 1 2 → E m 0 2 6 → False :=
  fun a0 a1 => X 2 1 6 0 lt29 (by decide) a0 a1

theorem c6 : E m 0 2 3 → E m 0 2 4 → False :=
  fun a0 a1 => X 2 3 4 0 lt29 (by decide) a0 a1

theorem c7 : E m 0 2 3 → E m 0 2 6 → False :=
  fun a0 a1 => X 2 3 6 0 lt29 (by decide) a0 a1

theorem c8 : E m 0 2 4 → E m 0 2 6 → False :=
  fun a0 a1 => X 2 4 6 0 lt29 (by decide) a0 a1

theorem c9 : E m 0 0 3 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 0 5 0 lt39 (by decide) a0 a1

theorem c10 : E m 0 0 3 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 0 6 0 lt39 (by decide) a0 a1

theorem c11 : E m 0 0 3 → E m 0 3 7 → False :=
  fun a0 a1 => X 3 0 7 0 lt39 (by decide) a0 a1

theorem c12 : E m 0 0 3 → E m 0 3 8 → False :=
  fun a0 a1 => X 3 0 8 0 lt39 (by decide) a0 a1

theorem c13 : E m 0 1 3 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 1 5 0 lt39 (by decide) a0 a1

theorem c14 : E m 0 1 3 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 1 6 0 lt39 (by decide) a0 a1

theorem c15 : E m 0 1 3 → E m 0 3 8 → False :=
  fun a0 a1 => X 3 1 8 0 lt39 (by decide) a0 a1

theorem c16 : E m 0 2 3 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 2 6 0 lt39 (by decide) a0 a1

theorem c17 : E m 0 2 3 → E m 0 3 8 → False :=
  fun a0 a1 => X 3 2 8 0 lt39 (by decide) a0 a1

theorem c18 : E m 0 3 4 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 4 6 0 lt39 (by decide) a0 a1

theorem c19 : E m 0 3 5 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 5 6 0 lt39 (by decide) a0 a1

theorem c20 : E m 0 3 5 → E m 0 3 7 → False :=
  fun a0 a1 => X 3 5 7 0 lt39 (by decide) a0 a1

theorem c21 : E m 0 0 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 0 5 0 lt49 (by decide) a0 a1

theorem c22 : E m 0 0 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 0 6 0 lt49 (by decide) a0 a1

theorem c23 : E m 0 0 4 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 0 8 0 lt49 (by decide) a0 a1

theorem c24 : E m 0 1 4 → E m 0 2 4 → False :=
  fun a0 a1 => X 4 1 2 0 lt49 (by decide) a0 a1

theorem c25 : E m 0 1 4 → E m 0 3 4 → False :=
  fun a0 a1 => X 4 1 3 0 lt49 (by decide) a0 a1

theorem c26 : E m 0 1 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 1 5 0 lt49 (by decide) a0 a1

theorem c27 : E m 0 1 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 1 6 0 lt49 (by decide) a0 a1

theorem c28 : E m 0 1 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 1 7 0 lt49 (by decide) a0 a1

theorem c29 : E m 0 1 4 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 1 8 0 lt49 (by decide) a0 a1

theorem c30 : E m 0 2 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 2 5 0 lt49 (by decide) a0 a1

theorem c31 : E m 0 2 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 2 6 0 lt49 (by decide) a0 a1

theorem c32 : E m 0 2 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 2 7 0 lt49 (by decide) a0 a1

theorem c33 : E m 0 2 4 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 2 8 0 lt49 (by decide) a0 a1

theorem c34 : E m 0 3 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 3 5 0 lt49 (by decide) a0 a1

theorem c35 : E m 0 3 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 3 6 0 lt49 (by decide) a0 a1

theorem c36 : E m 0 4 5 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 5 6 0 lt49 (by decide) a0 a1

theorem c37 : E m 0 4 6 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 6 7 0 lt49 (by decide) a0 a1

theorem c38 : E m 0 0 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 0 6 0 lt59 (by decide) a0 a1

theorem c39 : E m 0 0 5 → E m 0 5 8 → False :=
  fun a0 a1 => X 5 0 8 0 lt59 (by decide) a0 a1

theorem c40 : E m 0 1 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 1 6 0 lt59 (by decide) a0 a1

theorem c41 : E m 0 2 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 2 6 0 lt59 (by decide) a0 a1

theorem c42 : E m 0 3 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 3 6 0 lt59 (by decide) a0 a1

theorem c43 : E m 0 3 5 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 3 7 0 lt59 (by decide) a0 a1

theorem c44 : E m 0 4 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 4 6 0 lt59 (by decide) a0 a1

theorem c45 : E m 0 1 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 1 7 0 lt69 (by decide) a0 a1

theorem c46 : E m 0 1 6 → E m 0 6 8 → False :=
  fun a0 a1 => X 6 1 8 0 lt69 (by decide) a0 a1

theorem c47 : E m 0 2 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 2 7 0 lt69 (by decide) a0 a1

theorem c48 : E m 0 2 6 → E m 0 6 8 → False :=
  fun a0 a1 => X 6 2 8 0 lt69 (by decide) a0 a1

theorem c49 : E m 0 3 6 → E m 0 4 6 → False :=
  fun a0 a1 => X 6 3 4 0 lt69 (by decide) a0 a1

theorem c50 : E m 0 3 6 → E m 0 5 6 → False :=
  fun a0 a1 => X 6 3 5 0 lt69 (by decide) a0 a1

theorem c51 : E m 0 4 6 → E m 0 5 6 → False :=
  fun a0 a1 => X 6 4 5 0 lt69 (by decide) a0 a1

theorem c52 : E m 0 4 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 4 7 0 lt69 (by decide) a0 a1

theorem c53 : E m 0 4 6 → E m 0 6 8 → False :=
  fun a0 a1 => X 6 4 8 0 lt69 (by decide) a0 a1

theorem c54 : E m 0 3 8 → E m 0 6 8 → False :=
  fun a0 a1 => X 8 3 6 0 lt89 (by decide) a0 a1

theorem c55 : E m 0 4 8 → E m 0 6 8 → False :=
  fun a0 a1 => X 8 4 6 0 lt89 (by decide) a0 a1

theorem c56 : E m 1 1 3 → E m 1 1 6 → False :=
  fun a0 a1 => X 1 3 6 1 lt19 (by decide) a0 a1

theorem c57 : E m 1 2 3 → E m 1 2 5 → False :=
  fun a0 a1 => X 2 3 5 1 lt29 (by decide) a0 a1

theorem c58 : E m 1 2 3 → E m 1 2 6 → False :=
  fun a0 a1 => X 2 3 6 1 lt29 (by decide) a0 a1

theorem c59 : E m 1 2 4 → E m 1 2 5 → False :=
  fun a0 a1 => X 2 4 5 1 lt29 (by decide) a0 a1

theorem c60 : E m 1 2 4 → E m 1 2 6 → False :=
  fun a0 a1 => X 2 4 6 1 lt29 (by decide) a0 a1

theorem c61 : E m 1 0 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 0 4 1 lt39 (by decide) a0 a1

theorem c62 : E m 1 0 3 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 0 5 1 lt39 (by decide) a0 a1

theorem c63 : E m 1 0 3 → E m 1 3 6 → False :=
  fun a0 a1 => X 3 0 6 1 lt39 (by decide) a0 a1

theorem c64 : E m 1 1 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 1 4 1 lt39 (by decide) a0 a1

theorem c65 : E m 1 1 3 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 1 5 1 lt39 (by decide) a0 a1

theorem c66 : E m 1 1 3 → E m 1 3 6 → False :=
  fun a0 a1 => X 3 1 6 1 lt39 (by decide) a0 a1

theorem c67 : E m 1 1 3 → E m 1 3 7 → False :=
  fun a0 a1 => X 3 1 7 1 lt39 (by decide) a0 a1

theorem c68 : E m 1 1 3 → E m 1 3 8 → False :=
  fun a0 a1 => X 3 1 8 1 lt39 (by decide) a0 a1

theorem c69 : E m 1 2 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 2 4 1 lt39 (by decide) a0 a1

theorem c70 : E m 1 2 3 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 2 5 1 lt39 (by decide) a0 a1

theorem c71 : E m 1 2 3 → E m 1 3 6 → False :=
  fun a0 a1 => X 3 2 6 1 lt39 (by decide) a0 a1

theorem c72 : E m 1 2 3 → E m 1 3 7 → False :=
  fun a0 a1 => X 3 2 7 1 lt39 (by decide) a0 a1

theorem c73 : E m 1 2 3 → E m 1 3 8 → False :=
  fun a0 a1 => X 3 2 8 1 lt39 (by decide) a0 a1

theorem c74 : E m 1 3 4 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 4 5 1 lt39 (by decide) a0 a1

theorem c75 : E m 1 3 4 → E m 1 3 6 → False :=
  fun a0 a1 => X 3 4 6 1 lt39 (by decide) a0 a1

theorem c76 : E m 1 3 5 → E m 1 3 6 → False :=
  fun a0 a1 => X 3 5 6 1 lt39 (by decide) a0 a1

theorem c77 : E m 1 0 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 0 5 1 lt49 (by decide) a0 a1

theorem c78 : E m 1 0 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 0 6 1 lt49 (by decide) a0 a1

theorem c79 : E m 1 0 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 0 7 1 lt49 (by decide) a0 a1

theorem c80 : E m 1 0 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 0 8 1 lt49 (by decide) a0 a1

theorem c81 : E m 1 1 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 1 5 1 lt49 (by decide) a0 a1

theorem c82 : E m 1 1 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 1 6 1 lt49 (by decide) a0 a1

theorem c83 : E m 1 1 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 1 7 1 lt49 (by decide) a0 a1

theorem c84 : E m 1 1 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 1 8 1 lt49 (by decide) a0 a1

theorem c85 : E m 1 2 4 → E m 1 3 4 → False :=
  fun a0 a1 => X 4 2 3 1 lt49 (by decide) a0 a1

theorem c86 : E m 1 2 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 2 5 1 lt49 (by decide) a0 a1

theorem c87 : E m 1 2 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 2 6 1 lt49 (by decide) a0 a1

theorem c88 : E m 1 2 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 2 7 1 lt49 (by decide) a0 a1

theorem c89 : E m 1 2 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 2 8 1 lt49 (by decide) a0 a1

theorem c90 : E m 1 3 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 3 5 1 lt49 (by decide) a0 a1

theorem c91 : E m 1 3 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 3 6 1 lt49 (by decide) a0 a1

theorem c92 : E m 1 3 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 3 7 1 lt49 (by decide) a0 a1

theorem c93 : E m 1 3 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 3 8 1 lt49 (by decide) a0 a1

theorem c94 : E m 1 4 5 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 5 6 1 lt49 (by decide) a0 a1

theorem c95 : E m 1 0 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 0 6 1 lt59 (by decide) a0 a1

theorem c96 : E m 1 1 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 1 6 1 lt59 (by decide) a0 a1

theorem c97 : E m 1 2 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 2 6 1 lt59 (by decide) a0 a1

theorem c98 : E m 1 3 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 3 6 1 lt59 (by decide) a0 a1

theorem c99 : E m 1 3 5 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 3 7 1 lt59 (by decide) a0 a1

theorem c100 : E m 1 4 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 4 6 1 lt59 (by decide) a0 a1

theorem c101 : E m 1 1 6 → E m 1 6 7 → False :=
  fun a0 a1 => X 6 1 7 1 lt69 (by decide) a0 a1

theorem c102 : E m 1 1 6 → E m 1 6 8 → False :=
  fun a0 a1 => X 6 1 8 1 lt69 (by decide) a0 a1

theorem c103 : E m 1 3 6 → E m 1 4 6 → False :=
  fun a0 a1 => X 6 3 4 1 lt69 (by decide) a0 a1

theorem c104 : E m 1 3 6 → E m 1 5 6 → False :=
  fun a0 a1 => X 6 3 5 1 lt69 (by decide) a0 a1

theorem c105 : E m 1 3 6 → E m 1 6 7 → False :=
  fun a0 a1 => X 6 3 7 1 lt69 (by decide) a0 a1

theorem c106 : E m 1 3 6 → E m 1 6 8 → False :=
  fun a0 a1 => X 6 3 8 1 lt69 (by decide) a0 a1

theorem c107 : E m 1 4 6 → E m 1 6 7 → False :=
  fun a0 a1 => X 6 4 7 1 lt69 (by decide) a0 a1

theorem c108 : E m 1 4 6 → E m 1 6 8 → False :=
  fun a0 a1 => X 6 4 8 1 lt69 (by decide) a0 a1

theorem c109 : E m 2 1 2 → E m 2 2 3 → False :=
  fun a0 a1 => X 2 1 3 2 lt29 (by decide) a0 a1

theorem c110 : E m 2 2 3 → E m 2 2 4 → False :=
  fun a0 a1 => X 2 3 4 2 lt29 (by decide) a0 a1

theorem c111 : E m 2 0 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 0 4 2 lt39 (by decide) a0 a1

theorem c112 : E m 2 0 3 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 0 5 2 lt39 (by decide) a0 a1

theorem c113 : E m 2 0 3 → E m 2 3 7 → False :=
  fun a0 a1 => X 3 0 7 2 lt39 (by decide) a0 a1

theorem c114 : E m 2 1 3 → E m 2 2 3 → False :=
  fun a0 a1 => X 3 1 2 2 lt39 (by decide) a0 a1

theorem c115 : E m 2 1 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 1 4 2 lt39 (by decide) a0 a1

theorem c116 : E m 2 1 3 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 1 5 2 lt39 (by decide) a0 a1

theorem c117 : E m 2 1 3 → E m 2 3 6 → False :=
  fun a0 a1 => X 3 1 6 2 lt39 (by decide) a0 a1

theorem c118 : E m 2 1 3 → E m 2 3 7 → False :=
  fun a0 a1 => X 3 1 7 2 lt39 (by decide) a0 a1

theorem c119 : E m 2 1 3 → E m 2 3 8 → False :=
  fun a0 a1 => X 3 1 8 2 lt39 (by decide) a0 a1

theorem c120 : E m 2 2 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 2 4 2 lt39 (by decide) a0 a1

theorem c121 : E m 2 2 3 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 2 5 2 lt39 (by decide) a0 a1

theorem c122 : E m 2 2 3 → E m 2 3 6 → False :=
  fun a0 a1 => X 3 2 6 2 lt39 (by decide) a0 a1

theorem c123 : E m 2 2 3 → E m 2 3 7 → False :=
  fun a0 a1 => X 3 2 7 2 lt39 (by decide) a0 a1

theorem c124 : E m 2 2 3 → E m 2 3 8 → False :=
  fun a0 a1 => X 3 2 8 2 lt39 (by decide) a0 a1

theorem c125 : E m 2 3 4 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 4 5 2 lt39 (by decide) a0 a1

theorem c126 : E m 2 3 4 → E m 2 3 6 → False :=
  fun a0 a1 => X 3 4 6 2 lt39 (by decide) a0 a1

theorem c127 : E m 2 0 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 0 5 2 lt49 (by decide) a0 a1

theorem c128 : E m 2 0 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 0 6 2 lt49 (by decide) a0 a1

theorem c129 : E m 2 1 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 1 5 2 lt49 (by decide) a0 a1

theorem c130 : E m 2 1 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 1 6 2 lt49 (by decide) a0 a1

theorem c131 : E m 2 1 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 1 7 2 lt49 (by decide) a0 a1

theorem c132 : E m 2 1 4 → E m 2 4 8 → False :=
  fun a0 a1 => X 4 1 8 2 lt49 (by decide) a0 a1

theorem c133 : E m 2 2 4 → E m 2 3 4 → False :=
  fun a0 a1 => X 4 2 3 2 lt49 (by decide) a0 a1

theorem c134 : E m 2 2 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 2 5 2 lt49 (by decide) a0 a1

theorem c135 : E m 2 2 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 2 6 2 lt49 (by decide) a0 a1

theorem c136 : E m 2 2 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 2 7 2 lt49 (by decide) a0 a1

theorem c137 : E m 2 2 4 → E m 2 4 8 → False :=
  fun a0 a1 => X 4 2 8 2 lt49 (by decide) a0 a1

theorem c138 : E m 2 3 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 3 5 2 lt49 (by decide) a0 a1

theorem c139 : E m 2 3 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 3 6 2 lt49 (by decide) a0 a1

theorem c140 : E m 2 3 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 3 7 2 lt49 (by decide) a0 a1

theorem c141 : E m 2 3 4 → E m 2 4 8 → False :=
  fun a0 a1 => X 4 3 8 2 lt49 (by decide) a0 a1

theorem c142 : E m 2 4 5 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 5 6 2 lt49 (by decide) a0 a1

theorem c143 : E m 2 1 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 1 7 2 lt59 (by decide) a0 a1

theorem c144 : E m 2 2 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 2 6 2 lt59 (by decide) a0 a1

theorem c145 : E m 2 2 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 2 7 2 lt59 (by decide) a0 a1

theorem c146 : E m 2 2 5 → E m 2 5 8 → False :=
  fun a0 a1 => X 5 2 8 2 lt59 (by decide) a0 a1

theorem c147 : E m 2 3 5 → E m 2 4 5 → False :=
  fun a0 a1 => X 5 3 4 2 lt59 (by decide) a0 a1

theorem c148 : E m 2 3 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 3 6 2 lt59 (by decide) a0 a1

theorem c149 : E m 2 4 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 4 6 2 lt59 (by decide) a0 a1

theorem c150 : E m 2 4 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 4 7 2 lt59 (by decide) a0 a1

theorem c151 : E m 2 3 6 → E m 2 5 6 → False :=
  fun a0 a1 => X 6 3 5 2 lt69 (by decide) a0 a1

theorem c152 : E m 2 3 6 → E m 2 6 7 → False :=
  fun a0 a1 => X 6 3 7 2 lt69 (by decide) a0 a1

theorem c153 : E m 2 3 6 → E m 2 6 8 → False :=
  fun a0 a1 => X 6 3 8 2 lt69 (by decide) a0 a1

theorem c154 : E m 2 4 6 → E m 2 5 6 → False :=
  fun a0 a1 => X 6 4 5 2 lt69 (by decide) a0 a1

theorem c155 : E m 2 4 6 → E m 2 6 7 → False :=
  fun a0 a1 => X 6 4 7 2 lt69 (by decide) a0 a1

theorem c156 : E m 2 4 6 → E m 2 6 8 → False :=
  fun a0 a1 => X 6 4 8 2 lt69 (by decide) a0 a1

theorem c157 : E m 3 1 2 → E m 3 1 3 → False :=
  fun a0 a1 => X 1 2 3 3 lt19 (by decide) a0 a1

theorem c158 : E m 3 2 3 → E m 3 2 4 → False :=
  fun a0 a1 => X 2 3 4 3 lt29 (by decide) a0 a1

theorem c159 : E m 3 1 3 → E m 3 3 4 → False :=
  fun a0 a1 => X 3 1 4 3 lt39 (by decide) a0 a1

theorem c160 : E m 3 2 3 → E m 3 3 4 → False :=
  fun a0 a1 => X 3 2 4 3 lt39 (by decide) a0 a1

theorem c161 : E m 3 2 3 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 2 5 3 lt39 (by decide) a0 a1

theorem c162 : E m 3 2 3 → E m 3 3 6 → False :=
  fun a0 a1 => X 3 2 6 3 lt39 (by decide) a0 a1

theorem c163 : E m 3 2 3 → E m 3 3 7 → False :=
  fun a0 a1 => X 3 2 7 3 lt39 (by decide) a0 a1

theorem c164 : E m 3 2 3 → E m 3 3 8 → False :=
  fun a0 a1 => X 3 2 8 3 lt39 (by decide) a0 a1

theorem c165 : E m 3 3 4 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 4 5 3 lt39 (by decide) a0 a1

theorem c166 : E m 3 1 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 1 5 3 lt49 (by decide) a0 a1

theorem c167 : E m 3 2 4 → E m 3 3 4 → False :=
  fun a0 a1 => X 4 2 3 3 lt49 (by decide) a0 a1

theorem c168 : E m 3 2 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 2 5 3 lt49 (by decide) a0 a1

theorem c169 : E m 3 3 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 3 5 3 lt49 (by decide) a0 a1

theorem c170 : E m 3 3 4 → E m 3 4 6 → False :=
  fun a0 a1 => X 4 3 6 3 lt49 (by decide) a0 a1

theorem c171 : E m 3 3 4 → E m 3 4 7 → False :=
  fun a0 a1 => X 4 3 7 3 lt49 (by decide) a0 a1

theorem c172 : E m 3 3 4 → E m 3 4 8 → False :=
  fun a0 a1 => X 4 3 8 3 lt49 (by decide) a0 a1

theorem c173 : E m 3 4 5 → E m 3 4 6 → False :=
  fun a0 a1 => X 4 5 6 3 lt49 (by decide) a0 a1

theorem c174 : E m 3 3 5 → E m 3 4 5 → False :=
  fun a0 a1 => X 5 3 4 3 lt59 (by decide) a0 a1

theorem c175 : E m 3 3 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 3 6 3 lt59 (by decide) a0 a1

theorem c176 : E m 3 4 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 4 6 3 lt59 (by decide) a0 a1

theorem c177 : E m 3 4 5 → E m 3 5 7 → False :=
  fun a0 a1 => X 5 4 7 3 lt59 (by decide) a0 a1

theorem c178 : E m 3 4 5 → E m 3 5 8 → False :=
  fun a0 a1 => X 5 4 8 3 lt59 (by decide) a0 a1

theorem c179 : E m 3 3 6 → E m 3 5 6 → False :=
  fun a0 a1 => X 6 3 5 3 lt69 (by decide) a0 a1

theorem c180 : E m 3 4 6 → E m 3 5 6 → False :=
  fun a0 a1 => X 6 4 5 3 lt69 (by decide) a0 a1

theorem c181 : E m 3 5 6 → E m 3 6 7 → False :=
  fun a0 a1 => X 6 5 7 3 lt69 (by decide) a0 a1

theorem c182 : E m 3 5 6 → E m 3 6 8 → False :=
  fun a0 a1 => X 6 5 8 3 lt69 (by decide) a0 a1

theorem c183 : E m 3 4 7 → E m 3 5 7 → False :=
  fun a0 a1 => X 7 4 5 3 lt79 (by decide) a0 a1

theorem c184 : ¬ W m 488 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b0 (t := 0) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c185 : W m 488 1 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b1 (t := 0) (rises (r := 488) (i := 4) (b := 3) (by decide) (by decide) bitZero a0) a1

theorem c186 : E m 1 3 4 → W m 488 2 3 → ¬ W m 488 1 4 → False :=
  fun a0 a1 a2 => G1 488 1 3 4 lt34 lt49 a0 a1 a2

theorem c187 : W m 488 1 3 → ¬ W m 488 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b0 (t := 1) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c188 : W m 488 2 3 → ¬ W m 488 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b0 (t := 2) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c189 : W m 488 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b0 (t := 3) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 (f0 h)) a1

theorem c190 : E m 0 5 6 → W m 416 1 5 → False :=
  fun a0 a1 => G1 416 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c191 : ¬ W m 416 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b2 (t := 0) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c192 : W m 416 1 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b3 (t := 0) (rises (r := 416) (i := 6) (b := 5) (by decide) (by decide) bitZero a0) a1

theorem c193 : E m 1 5 6 → W m 416 2 5 → ¬ W m 416 1 6 → False :=
  fun a0 a1 a2 => G1 416 1 5 6 lt56 lt69 a0 a1 a2

theorem c194 : W m 416 1 5 → ¬ W m 416 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b2 (t := 1) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c195 : ¬ W m 416 1 5 → W m 416 2 5 → False :=
  fun a0 a1 => b4 (t := 1) (rises (r := 416) (i := 5) (b := 5) (by decide) (by decide) a0 a1)

theorem c196 : ¬ W m 416 1 6 → W m 416 2 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b3 (t := 1) (rises (r := 416) (i := 6) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c197 : E m 2 5 6 → ¬ W m 416 3 6 → W m 416 2 5 → False :=
  fun a0 a1 a2 => G3 416 2 5 6 lt56 lt69 a0 a1 a2

theorem c198 : W m 416 2 5 → ¬ W m 416 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b2 (t := 2) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c199 : ¬ W m 416 2 6 → W m 416 3 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b3 (t := 2) (rises (r := 416) (i := 6) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c200 : W m 416 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b2 (t := 3) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 (f1 h)) a1

theorem c201 : ¬ W m 416 3 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b3 (t := 3) (rises (r := 416) (i := 6) (b := 5) (by decide) (by decide) a0 (f2 h)) a1

theorem c202 : E m 0 3 4 → W m 456 1 3 → False :=
  fun a0 a1 => G1 456 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c203 : E m 0 3 4 → ¬ W m 456 1 4 → False :=
  fun a0 a1 => G3 456 0 3 4 lt34 lt49 a0 a1 rfl

theorem c204 : ¬ W m 456 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → False :=
  fun a0 a1 a2 => b5 (t := 0) (drops (r := 456) (i := 3) (b := 5) (by decide) (by decide) rfl a0) a1 a2

theorem c205 : W m 456 1 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b1 (t := 0) (rises (r := 456) (i := 4) (b := 3) (by decide) (by decide) bitZero a0) a1

theorem c206 : W m 456 1 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 => b6 (t := 0) (rises (r := 456) (i := 5) (b := 3) (by decide) (by decide) bitZero a0) a1 a2

theorem c207 : E m 1 3 4 → W m 456 2 3 → ¬ W m 456 1 4 → False :=
  fun a0 a1 a2 => G1 456 1 3 4 lt34 lt49 a0 a1 a2

theorem c208 : E m 1 3 4 → ¬ W m 456 2 4 → W m 456 1 3 → False :=
  fun a0 a1 a2 => G3 456 1 3 4 lt34 lt49 a0 a1 a2

theorem c209 : E m 1 4 5 → W m 456 2 4 → ¬ W m 456 1 5 → False :=
  fun a0 a1 a2 => G1 456 1 4 5 lt45 lt59 a0 a1 a2

theorem c210 : W m 456 1 3 → ¬ W m 456 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b5 (t := 1) (drops (r := 456) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c211 : W m 456 1 4 → ¬ W m 456 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b7 (t := 1) (drops (r := 456) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c212 : ¬ W m 456 1 5 → W m 456 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 => b6 (t := 1) (rises (r := 456) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c213 : E m 2 3 4 → ¬ W m 456 3 4 → W m 456 2 3 → False :=
  fun a0 a1 a2 => G3 456 2 3 4 lt34 lt49 a0 a1 a2

theorem c214 : W m 456 2 3 → ¬ W m 456 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b5 (t := 2) (drops (r := 456) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c215 : ¬ W m 456 2 3 → W m 456 3 3 → False :=
  fun a0 a1 => b8 (t := 2) (rises (r := 456) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c216 : W m 456 2 4 → ¬ W m 456 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b7 (t := 2) (drops (r := 456) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c217 : ¬ W m 456 2 5 → W m 456 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b6 (t := 2) (rises (r := 456) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c218 : E m 3 3 4 → W m 456 3 3 → False :=
  fun a0 a1 => G3 456 3 3 4 lt34 lt49 a0 (f3 h) a1

theorem c219 : E m 3 3 4 → W m 456 3 4 → False :=
  fun a0 a1 => G4 456 3 3 4 lt34 lt49 a0 (f3 h) a1

theorem c220 : E m 3 3 5 → ¬ W m 456 3 3 → ¬ W m 456 3 5 → False :=
  fun a0 a1 a2 => G5 456 3 3 5 lt35 lt59 a0 (f4 h) a1 a2

theorem c221 : W m 456 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b7 (t := 3) (drops (r := 456) (i := 4) (b := 5) (by decide) (by decide) a0 (f3 h)) a1

theorem c222 : ¬ W m 456 3 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 => b6 (t := 3) (rises (r := 456) (i := 5) (b := 3) (by decide) (by decide) a0 (f4 h)) a1 a2

theorem c223 : ¬ W m 288 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b9 (t := 0) (drops (r := 288) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c224 : W m 288 1 5 → ¬ W m 288 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → False :=
  fun a0 a1 a2 a3 => b9 (t := 1) (drops (r := 288) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c225 : W m 288 2 5 → ¬ W m 288 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → False :=
  fun a0 a1 a2 a3 => b9 (t := 2) (drops (r := 288) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c226 : E m 3 5 6 → W m 288 3 5 → False :=
  fun a0 a1 => G3 288 3 5 6 lt56 lt69 a0 (f5 h) a1

theorem c227 : E m 0 2 4 → ¬ W m 492 1 4 → False :=
  fun a0 a1 => G3 492 0 2 4 lt24 lt49 a0 a1 rfl

theorem c228 : E m 0 3 4 → W m 492 1 3 → False :=
  fun a0 a1 => G1 492 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c229 : ¬ W m 492 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b10 (t := 0) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c230 : ¬ W m 492 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b0 (t := 0) (drops (r := 492) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c231 : W m 492 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b11 (t := 0) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c232 : E m 1 3 4 → W m 492 2 3 → ¬ W m 492 1 3 → False :=
  fun a0 a1 a2 => G0 492 1 3 4 lt34 lt49 a0 a1 a2

theorem c233 : E m 1 3 4 → W m 492 2 3 → ¬ W m 492 1 4 → False :=
  fun a0 a1 a2 => G1 492 1 3 4 lt34 lt49 a0 a1 a2

theorem c234 : E m 1 3 4 → ¬ W m 492 2 3 → W m 492 1 3 → W m 492 1 4 → False :=
  fun a0 a1 a2 a3 => G2 492 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c235 : W m 492 1 2 → ¬ W m 492 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b10 (t := 1) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c236 : ¬ W m 492 1 3 → W m 492 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b12 (t := 1) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c237 : ¬ W m 492 1 4 → W m 492 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b11 (t := 1) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c238 : W m 492 2 2 → ¬ W m 492 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b10 (t := 2) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c239 : ¬ W m 492 2 3 → W m 492 3 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b12 (t := 2) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c240 : ¬ W m 492 2 4 → W m 492 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b11 (t := 2) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c241 : E m 3 3 4 → ¬ W m 492 3 3 → False :=
  fun a0 a1 => G0 492 3 3 4 lt34 lt49 a0 (f6 h) a1

theorem c242 : E m 3 3 4 → ¬ W m 492 3 4 → False :=
  fun a0 a1 => G1 492 3 3 4 lt34 lt49 a0 (f6 h) a1

theorem c243 : W m 492 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → False :=
  fun a0 a1 a2 => b10 (t := 3) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 (f7 h)) a1 a2

theorem c244 : ¬ W m 492 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b12 (t := 3) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 (f6 h)) a1

theorem c245 : E m 0 6 7 → ¬ W m 192 1 6 → False :=
  fun a0 a1 => G2 192 0 6 7 lt67 lt79 a0 a1 rfl rfl

theorem c246 : ¬ W m 192 1 6 → ¬ E m 0 6 7 → ¬ E m 0 6 8 → False :=
  fun a0 a1 a2 => b13 (t := 0) (drops (r := 192) (i := 6) (b := 8) (by decide) (by decide) rfl a0) a1 a2

theorem c247 : W m 192 1 6 → ¬ W m 192 2 6 → ¬ E m 1 6 7 → ¬ E m 1 6 8 → False :=
  fun a0 a1 a2 a3 => b13 (t := 1) (drops (r := 192) (i := 6) (b := 8) (by decide) (by decide) a0 a1) a2 a3

theorem c248 : W m 192 2 6 → ¬ W m 192 3 6 → ¬ E m 2 6 7 → ¬ E m 2 6 8 → False :=
  fun a0 a1 a2 a3 => b13 (t := 2) (drops (r := 192) (i := 6) (b := 8) (by decide) (by decide) a0 a1) a2 a3

theorem c249 : W m 192 3 6 → ¬ E m 3 6 7 → ¬ E m 3 6 8 → False :=
  fun a0 a1 a2 => b13 (t := 3) (drops (r := 192) (i := 6) (b := 8) (by decide) (by decide) a0 (f8 h)) a1 a2

theorem c250 : E m 0 4 6 → ¬ W m 432 1 6 → False :=
  fun a0 a1 => G3 432 0 4 6 lt46 lt69 a0 a1 rfl

theorem c251 : E m 0 5 6 → W m 432 1 5 → False :=
  fun a0 a1 => G1 432 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c252 : ¬ W m 432 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b14 (t := 0) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c253 : ¬ W m 432 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b2 (t := 0) (drops (r := 432) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c254 : W m 432 1 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 => b15 (t := 0) (rises (r := 432) (i := 6) (b := 4) (by decide) (by decide) bitZero a0) a1 a2

theorem c255 : E m 1 4 5 → ¬ W m 432 2 5 → W m 432 1 4 → False :=
  fun a0 a1 a2 => G3 432 1 4 5 lt45 lt59 a0 a1 a2

theorem c256 : E m 1 5 6 → W m 432 2 5 → ¬ W m 432 1 6 → False :=
  fun a0 a1 a2 => G1 432 1 5 6 lt56 lt69 a0 a1 a2

theorem c257 : E m 1 5 6 → ¬ W m 432 2 5 → W m 432 1 5 → W m 432 1 6 → False :=
  fun a0 a1 a2 a3 => G2 432 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c258 : W m 432 1 4 → ¬ W m 432 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b14 (t := 1) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c259 : W m 432 1 5 → ¬ W m 432 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b2 (t := 1) (drops (r := 432) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c260 : ¬ W m 432 1 5 → W m 432 2 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b16 (t := 1) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c261 : ¬ W m 432 1 6 → W m 432 2 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 => b15 (t := 1) (rises (r := 432) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c262 : E m 2 4 5 → ¬ W m 432 3 4 → W m 432 2 4 → W m 432 2 5 → False :=
  fun a0 a1 a2 a3 => G2 432 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c263 : E m 2 5 6 → W m 432 3 5 → ¬ W m 432 2 6 → False :=
  fun a0 a1 a2 => G1 432 2 5 6 lt56 lt69 a0 a1 a2

theorem c264 : W m 432 2 5 → ¬ W m 432 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b2 (t := 2) (drops (r := 432) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c265 : ¬ W m 432 2 5 → W m 432 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b16 (t := 2) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c266 : ¬ W m 432 2 6 → W m 432 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 => b15 (t := 2) (rises (r := 432) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c267 : E m 3 5 6 → ¬ W m 432 3 5 → False :=
  fun a0 a1 => G0 432 3 5 6 lt56 lt69 a0 (f9 h) a1

theorem c268 : E m 3 5 6 → ¬ W m 432 3 6 → False :=
  fun a0 a1 => G1 432 3 5 6 lt56 lt69 a0 (f9 h) a1

theorem c269 : W m 432 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b14 (t := 3) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 (f10 h)) a1 a2

theorem c270 : ¬ W m 432 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b16 (t := 3) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 (f9 h)) a1

theorem c271 : ¬ W m 498 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → False :=
  fun a0 a1 a2 => b17 (t := 0) (drops (r := 498) (i := 1) (b := 3) (by decide) (by decide) rfl a0) a1 a2

theorem c272 : W m 498 1 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b18 (t := 0) (rises (r := 498) (i := 2) (b := 1) (by decide) (by decide) bitZero a0) a1

theorem c273 : W m 498 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b19 (t := 0) (rises (r := 498) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c274 : E m 1 2 3 → W m 498 2 3 → ¬ W m 498 1 2 → ¬ W m 498 1 3 → False :=
  fun a0 a1 a2 a3 => G5 498 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c275 : W m 498 1 1 → ¬ W m 498 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → False :=
  fun a0 a1 a2 a3 => b17 (t := 1) (drops (r := 498) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c276 : W m 498 2 1 → ¬ W m 498 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → False :=
  fun a0 a1 a2 a3 => b17 (t := 2) (drops (r := 498) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c277 : ¬ W m 498 2 3 → W m 498 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b19 (t := 2) (rises (r := 498) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c278 : E m 3 1 2 → W m 498 3 1 → False :=
  fun a0 a1 => G3 498 3 1 2 lt12 lt29 a0 (f11 h) a1

theorem c279 : ¬ W m 498 3 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 => b19 (t := 3) (rises (r := 498) (i := 3) (b := 1) (by decide) (by decide) a0 (f12 h)) a1 a2

theorem c280 : ¬ W m 490 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → False :=
  fun a0 a1 a2 a3 => b20 (t := 0) (drops (r := 490) (i := 1) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c281 : W m 490 1 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b18 (t := 0) (rises (r := 490) (i := 2) (b := 1) (by decide) (by decide) bitZero a0) a1

theorem c282 : ¬ W m 490 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b0 (t := 0) (drops (r := 490) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c283 : W m 490 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b21 (t := 0) (rises (r := 490) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c284 : E m 1 1 2 → ¬ W m 490 2 2 → W m 490 1 1 → False :=
  fun a0 a1 a2 => G3 490 1 1 2 lt12 lt29 a0 a1 a2

theorem c285 : E m 1 2 4 → W m 490 2 2 → ¬ W m 490 1 4 → False :=
  fun a0 a1 a2 => G1 490 1 2 4 lt24 lt49 a0 a1 a2

theorem c286 : E m 1 2 4 → W m 490 2 4 → ¬ W m 490 1 2 → ¬ W m 490 1 4 → False :=
  fun a0 a1 a2 a3 => G5 490 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c287 : E m 1 3 4 → W m 490 2 3 → ¬ W m 490 1 4 → False :=
  fun a0 a1 a2 => G1 490 1 3 4 lt34 lt49 a0 a1 a2

theorem c288 : ¬ W m 490 1 2 → W m 490 2 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b18 (t := 1) (rises (r := 490) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c289 : W m 490 1 3 → ¬ W m 490 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b0 (t := 1) (drops (r := 490) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c290 : E m 2 2 3 → ¬ W m 490 3 2 → W m 490 2 2 → W m 490 2 3 → False :=
  fun a0 a1 a2 a3 => G2 490 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c291 : E m 2 2 3 → W m 490 3 3 → ¬ W m 490 2 2 → ¬ W m 490 2 3 → False :=
  fun a0 a1 a2 a3 => G5 490 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c292 : E m 2 2 4 → W m 490 3 4 → ¬ W m 490 2 2 → ¬ W m 490 2 4 → False :=
  fun a0 a1 a2 a3 => G5 490 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c293 : E m 3 3 4 → ¬ W m 490 3 4 → False :=
  fun a0 a1 => G1 490 3 3 4 lt34 lt49 a0 (f13 h) a1

theorem c294 : W m 490 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → False :=
  fun a0 a1 a2 => b10 (t := 3) (drops (r := 490) (i := 2) (b := 4) (by decide) (by decide) a0 (f14 h)) a1 a2

theorem c295 : ¬ W m 490 3 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 => b19 (t := 3) (rises (r := 490) (i := 3) (b := 1) (by decide) (by decide) a0 (f13 h)) a1 a2

theorem c296 : E m 0 3 4 → ¬ W m 424 1 4 → False :=
  fun a0 a1 => G3 424 0 3 4 lt34 lt49 a0 a1 rfl

theorem c297 : E m 0 4 6 → W m 424 1 4 → False :=
  fun a0 a1 => G0 424 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c298 : E m 0 4 6 → W m 424 1 6 → False :=
  fun a0 a1 => G5 424 0 4 6 lt46 lt69 a0 a1 bitZero bitZero

theorem c299 : E m 0 5 6 → W m 424 1 5 → False :=
  fun a0 a1 => G1 424 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c300 : W m 424 1 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b1 (t := 0) (rises (r := 424) (i := 4) (b := 3) (by decide) (by decide) bitZero a0) a1

theorem c301 : ¬ W m 424 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b2 (t := 0) (drops (r := 424) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c302 : W m 424 1 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 => b22 (t := 0) (rises (r := 424) (i := 6) (b := 3) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c303 : E m 1 3 4 → W m 424 2 3 → ¬ W m 424 1 4 → False :=
  fun a0 a1 a2 => G1 424 1 3 4 lt34 lt49 a0 a1 a2

theorem c304 : E m 1 4 5 → W m 424 2 4 → ¬ W m 424 1 5 → False :=
  fun a0 a1 a2 => G1 424 1 4 5 lt45 lt59 a0 a1 a2

theorem c305 : E m 1 4 5 → ¬ W m 424 2 4 → W m 424 1 4 → W m 424 1 5 → False :=
  fun a0 a1 a2 a3 => G2 424 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c306 : E m 1 4 5 → W m 424 2 5 → ¬ W m 424 1 4 → ¬ W m 424 1 5 → False :=
  fun a0 a1 a2 a3 => G5 424 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c307 : E m 1 4 6 → W m 424 2 4 → ¬ W m 424 1 4 → False :=
  fun a0 a1 a2 => G0 424 1 4 6 lt46 lt69 a0 a1 a2

theorem c308 : E m 1 4 6 → W m 424 2 6 → ¬ W m 424 1 4 → ¬ W m 424 1 6 → False :=
  fun a0 a1 a2 a3 => G5 424 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c309 : E m 1 5 6 → W m 424 2 5 → ¬ W m 424 1 6 → False :=
  fun a0 a1 a2 => G1 424 1 5 6 lt56 lt69 a0 a1 a2

theorem c310 : ¬ W m 424 1 4 → W m 424 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b1 (t := 1) (rises (r := 424) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c311 : ¬ W m 424 1 6 → W m 424 2 6 → ¬ E m 1 3 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b22 (t := 1) (rises (r := 424) (i := 6) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c312 : E m 2 3 4 → W m 424 3 3 → ¬ W m 424 2 3 → False :=
  fun a0 a1 a2 => G0 424 2 3 4 lt34 lt49 a0 a1 a2

theorem c313 : E m 2 3 4 → W m 424 3 3 → ¬ W m 424 2 4 → False :=
  fun a0 a1 a2 => G1 424 2 3 4 lt34 lt49 a0 a1 a2

theorem c314 : E m 2 3 6 → W m 424 3 6 → ¬ W m 424 2 3 → ¬ W m 424 2 6 → False :=
  fun a0 a1 a2 a3 => G5 424 2 3 6 lt36 lt69 a0 a1 a2 a3

theorem c315 : E m 2 4 6 → W m 424 3 6 → ¬ W m 424 2 4 → ¬ W m 424 2 6 → False :=
  fun a0 a1 a2 a3 => G5 424 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c316 : E m 2 5 6 → W m 424 3 5 → ¬ W m 424 2 6 → False :=
  fun a0 a1 a2 => G1 424 2 5 6 lt56 lt69 a0 a1 a2

theorem c317 : ¬ W m 424 2 5 → W m 424 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b6 (t := 2) (rises (r := 424) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c318 : ¬ W m 424 2 6 → W m 424 3 6 → ¬ E m 2 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b22 (t := 2) (rises (r := 424) (i := 6) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c319 : E m 3 3 5 → ¬ W m 424 3 3 → ¬ W m 424 3 5 → False :=
  fun a0 a1 a2 => G5 424 3 3 5 lt35 lt59 a0 (f15 h) a1 a2

theorem c320 : E m 3 5 6 → ¬ W m 424 3 5 → False :=
  fun a0 a1 => G0 424 3 5 6 lt56 lt69 a0 (f15 h) a1

theorem c321 : E m 3 5 6 → ¬ W m 424 3 6 → False :=
  fun a0 a1 => G1 424 3 5 6 lt56 lt69 a0 (f15 h) a1

theorem c322 : ¬ W m 424 3 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 => b6 (t := 3) (rises (r := 424) (i := 5) (b := 3) (by decide) (by decide) a0 (f15 h)) a1 a2

theorem c323 : E m 0 4 6 → ¬ W m 304 1 6 → False :=
  fun a0 a1 => G3 304 0 4 6 lt46 lt69 a0 a1 rfl

theorem c324 : E m 0 5 7 → W m 304 1 5 → False :=
  fun a0 a1 => G1 304 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c325 : ¬ W m 304 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b23 (t := 0) (drops (r := 304) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c326 : ¬ W m 304 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b9 (t := 0) (drops (r := 304) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c327 : W m 304 1 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 => b15 (t := 0) (rises (r := 304) (i := 6) (b := 4) (by decide) (by decide) bitZero a0) a1 a2

theorem c328 : E m 1 5 6 → ¬ W m 304 2 6 → W m 304 1 5 → False :=
  fun a0 a1 a2 => G3 304 1 5 6 lt56 lt69 a0 a1 a2

theorem c329 : E m 1 5 6 → W m 304 2 6 → ¬ W m 304 1 5 → ¬ W m 304 1 6 → False :=
  fun a0 a1 a2 a3 => G5 304 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c330 : W m 304 1 4 → ¬ W m 304 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b23 (t := 1) (drops (r := 304) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c331 : W m 304 1 5 → ¬ W m 304 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → False :=
  fun a0 a1 a2 a3 => b9 (t := 1) (drops (r := 304) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c332 : W m 304 1 6 → ¬ W m 304 2 6 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 => b24 (t := 1) (drops (r := 304) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c333 : E m 2 4 6 → ¬ W m 304 3 4 → W m 304 2 4 → W m 304 2 6 → False :=
  fun a0 a1 a2 a3 => G2 304 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c334 : E m 2 5 6 → ¬ W m 304 3 5 → W m 304 2 5 → W m 304 2 6 → False :=
  fun a0 a1 a2 a3 => G2 304 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c335 : W m 304 2 4 → ¬ W m 304 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b23 (t := 2) (drops (r := 304) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c336 : ¬ W m 304 2 6 → W m 304 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 => b15 (t := 2) (rises (r := 304) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c337 : E m 3 4 5 → W m 304 3 4 → False :=
  fun a0 a1 => G3 304 3 4 5 lt45 lt59 a0 (f16 h) a1

theorem c338 : W m 304 3 5 → ¬ E m 3 5 6 → ¬ E m 3 5 7 → False :=
  fun a0 a1 a2 => b9 (t := 3) (drops (r := 304) (i := 5) (b := 7) (by decide) (by decide) a0 (f16 h)) a1 a2

theorem c339 : ¬ W m 304 3 6 → ¬ E m 3 4 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 a2 => b15 (t := 3) (rises (r := 304) (i := 6) (b := 4) (by decide) (by decide) a0 (f17 h)) a1 a2

theorem c340 : E m 0 2 4 → W m 494 1 2 → False :=
  fun a0 a1 => G1 494 0 2 4 lt24 lt49 a0 a1 bitZero

theorem c341 : E m 0 3 4 → W m 494 1 3 → False :=
  fun a0 a1 => G1 494 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c342 : W m 494 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b21 (t := 0) (rises (r := 494) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c343 : E m 1 3 4 → W m 494 2 3 → ¬ W m 494 1 3 → False :=
  fun a0 a1 a2 => G0 494 1 3 4 lt34 lt49 a0 a1 a2

theorem c344 : E m 1 3 4 → W m 494 2 3 → ¬ W m 494 1 4 → False :=
  fun a0 a1 a2 => G1 494 1 3 4 lt34 lt49 a0 a1 a2

theorem c345 : ¬ W m 494 1 2 → W m 494 2 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b18 (t := 1) (rises (r := 494) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c346 : ¬ W m 494 1 3 → W m 494 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b19 (t := 1) (rises (r := 494) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c347 : ¬ W m 494 1 4 → W m 494 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b21 (t := 1) (rises (r := 494) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c348 : E m 2 2 3 → W m 494 3 2 → ¬ W m 494 2 2 → False :=
  fun a0 a1 a2 => G0 494 2 2 3 lt23 lt39 a0 a1 a2

theorem c349 : E m 2 2 3 → W m 494 3 2 → ¬ W m 494 2 3 → False :=
  fun a0 a1 a2 => G1 494 2 2 3 lt23 lt39 a0 a1 a2

theorem c350 : E m 2 2 4 → W m 494 3 2 → ¬ W m 494 2 4 → False :=
  fun a0 a1 a2 => G1 494 2 2 4 lt24 lt49 a0 a1 a2

theorem c351 : ¬ W m 494 2 3 → W m 494 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b19 (t := 2) (rises (r := 494) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c352 : E m 3 2 3 → ¬ W m 494 3 2 → False :=
  fun a0 a1 => G0 494 3 2 3 lt23 lt39 a0 (f18 h) a1

theorem c353 : E m 3 2 3 → ¬ W m 494 3 3 → False :=
  fun a0 a1 => G1 494 3 2 3 lt23 lt39 a0 (f18 h) a1

theorem c354 : ¬ W m 494 3 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b18 (t := 3) (rises (r := 494) (i := 2) (b := 1) (by decide) (by decide) a0 (f18 h)) a1

theorem c355 : E m 0 5 7 → ¬ W m 224 1 5 → False :=
  fun a0 a1 => G2 224 0 5 7 lt57 lt79 a0 a1 rfl rfl

theorem c356 : ¬ W m 224 1 6 → ¬ E m 0 6 7 → ¬ E m 0 6 8 → False :=
  fun a0 a1 a2 => b13 (t := 0) (drops (r := 224) (i := 6) (b := 8) (by decide) (by decide) rfl a0) a1 a2

theorem c357 : E m 1 5 6 → ¬ W m 224 2 5 → W m 224 1 5 → W m 224 1 6 → False :=
  fun a0 a1 a2 a3 => G2 224 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c358 : W m 224 2 5 → ¬ W m 224 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → ¬ E m 2 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b25 (t := 2) (drops (r := 224) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c359 : W m 224 3 5 → ¬ E m 3 5 6 → ¬ E m 3 5 7 → ¬ E m 3 5 8 → False :=
  fun a0 a1 a2 a3 => b25 (t := 3) (drops (r := 224) (i := 5) (b := 8) (by decide) (by decide) a0 (f19 h)) a1 a2 a3

theorem c360 : ¬ W m 392 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → False :=
  fun a0 a1 a2 a3 => b26 (t := 0) (drops (r := 392) (i := 3) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c361 : E m 1 3 4 → ¬ W m 392 2 4 → W m 392 1 3 → False :=
  fun a0 a1 a2 => G3 392 1 3 4 lt34 lt49 a0 a1 a2

theorem c362 : W m 392 1 3 → ¬ W m 392 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b26 (t := 1) (drops (r := 392) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c363 : E m 2 3 4 → ¬ W m 392 3 4 → W m 392 2 3 → False :=
  fun a0 a1 a2 => G3 392 2 3 4 lt34 lt49 a0 a1 a2

theorem c364 : W m 392 2 4 → ¬ W m 392 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b14 (t := 2) (drops (r := 392) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c365 : E m 3 4 5 → W m 392 3 4 → False :=
  fun a0 a1 => G3 392 3 4 5 lt45 lt59 a0 (f20 h) a1

theorem c366 : E m 0 3 4 → ¬ W m 440 1 3 → False :=
  fun a0 a1 => G2 440 0 3 4 lt34 lt49 a0 a1 rfl rfl

theorem c367 : E m 0 3 4 → ¬ W m 440 1 4 → False :=
  fun a0 a1 => G3 440 0 3 4 lt34 lt49 a0 a1 rfl

theorem c368 : E m 0 3 5 → ¬ W m 440 1 3 → False :=
  fun a0 a1 => G2 440 0 3 5 lt35 lt59 a0 a1 rfl rfl

theorem c369 : E m 0 3 6 → W m 440 1 3 → False :=
  fun a0 a1 => G1 440 0 3 6 lt36 lt69 a0 a1 bitZero

theorem c370 : E m 0 4 5 → ¬ W m 440 1 4 → False :=
  fun a0 a1 => G2 440 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c371 : E m 0 4 6 → W m 440 1 4 → False :=
  fun a0 a1 => G1 440 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c372 : E m 0 5 6 → W m 440 1 5 → False :=
  fun a0 a1 => G1 440 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c373 : ¬ W m 440 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → False :=
  fun a0 a1 a2 a3 => b26 (t := 0) (drops (r := 440) (i := 3) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c374 : ¬ W m 440 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b14 (t := 0) (drops (r := 440) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c375 : ¬ W m 440 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b2 (t := 0) (drops (r := 440) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c376 : W m 440 1 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 => b22 (t := 0) (rises (r := 440) (i := 6) (b := 3) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c377 : E m 1 3 4 → ¬ W m 440 2 3 → W m 440 1 3 → W m 440 1 4 → False :=
  fun a0 a1 a2 a3 => G2 440 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c378 : E m 1 3 4 → ¬ W m 440 2 4 → W m 440 1 3 → False :=
  fun a0 a1 a2 => G3 440 1 3 4 lt34 lt49 a0 a1 a2

theorem c379 : E m 1 3 5 → ¬ W m 440 2 3 → W m 440 1 3 → W m 440 1 5 → False :=
  fun a0 a1 a2 a3 => G2 440 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c380 : E m 1 4 5 → W m 440 2 4 → ¬ W m 440 1 5 → False :=
  fun a0 a1 a2 => G1 440 1 4 5 lt45 lt59 a0 a1 a2

theorem c381 : E m 1 4 5 → ¬ W m 440 2 4 → W m 440 1 4 → W m 440 1 5 → False :=
  fun a0 a1 a2 a3 => G2 440 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c382 : E m 1 4 6 → W m 440 2 4 → ¬ W m 440 1 4 → False :=
  fun a0 a1 a2 => G0 440 1 4 6 lt46 lt69 a0 a1 a2

theorem c383 : E m 1 4 6 → W m 440 2 4 → ¬ W m 440 1 6 → False :=
  fun a0 a1 a2 => G1 440 1 4 6 lt46 lt69 a0 a1 a2

theorem c384 : E m 1 5 6 → W m 440 2 5 → ¬ W m 440 1 6 → False :=
  fun a0 a1 a2 => G1 440 1 5 6 lt56 lt69 a0 a1 a2

theorem c385 : E m 1 5 6 → ¬ W m 440 2 6 → W m 440 1 5 → False :=
  fun a0 a1 a2 => G3 440 1 5 6 lt56 lt69 a0 a1 a2

theorem c386 : W m 440 1 3 → ¬ W m 440 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b26 (t := 1) (drops (r := 440) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c387 : ¬ W m 440 1 3 → W m 440 2 3 → False :=
  fun a0 a1 => b8 (t := 1) (rises (r := 440) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c388 : W m 440 1 4 → ¬ W m 440 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b14 (t := 1) (drops (r := 440) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c389 : ¬ W m 440 1 4 → W m 440 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b1 (t := 1) (rises (r := 440) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c390 : W m 440 1 5 → ¬ W m 440 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b2 (t := 1) (drops (r := 440) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c391 : ¬ W m 440 1 5 → W m 440 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 => b6 (t := 1) (rises (r := 440) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c392 : ¬ W m 440 1 6 → W m 440 2 6 → ¬ E m 1 3 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b22 (t := 1) (rises (r := 440) (i := 6) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c393 : E m 2 3 4 → W m 440 3 3 → ¬ W m 440 2 4 → False :=
  fun a0 a1 a2 => G1 440 2 3 4 lt34 lt49 a0 a1 a2

theorem c394 : E m 2 3 5 → ¬ W m 440 3 3 → W m 440 2 3 → W m 440 2 5 → False :=
  fun a0 a1 a2 a3 => G2 440 2 3 5 lt35 lt59 a0 a1 a2 a3

theorem c395 : E m 2 3 5 → W m 440 3 5 → ¬ W m 440 2 3 → ¬ W m 440 2 5 → False :=
  fun a0 a1 a2 a3 => G5 440 2 3 5 lt35 lt59 a0 a1 a2 a3

theorem c396 : E m 2 3 6 → ¬ W m 440 3 3 → W m 440 2 3 → W m 440 2 6 → False :=
  fun a0 a1 a2 a3 => G2 440 2 3 6 lt36 lt69 a0 a1 a2 a3

theorem c397 : E m 2 4 5 → W m 440 3 4 → ¬ W m 440 2 5 → False :=
  fun a0 a1 a2 => G1 440 2 4 5 lt45 lt59 a0 a1 a2

theorem c398 : E m 2 4 5 → ¬ W m 440 3 5 → W m 440 2 4 → False :=
  fun a0 a1 a2 => G3 440 2 4 5 lt45 lt59 a0 a1 a2

theorem c399 : E m 2 4 6 → W m 440 3 4 → ¬ W m 440 2 6 → False :=
  fun a0 a1 a2 => G1 440 2 4 6 lt46 lt69 a0 a1 a2

theorem c400 : E m 2 4 6 → ¬ W m 440 3 6 → W m 440 2 4 → False :=
  fun a0 a1 a2 => G3 440 2 4 6 lt46 lt69 a0 a1 a2

theorem c401 : E m 2 5 6 → W m 440 3 5 → ¬ W m 440 2 6 → False :=
  fun a0 a1 a2 => G1 440 2 5 6 lt56 lt69 a0 a1 a2

theorem c402 : E m 2 5 6 → ¬ W m 440 3 6 → W m 440 2 5 → False :=
  fun a0 a1 a2 => G3 440 2 5 6 lt56 lt69 a0 a1 a2

theorem c403 : W m 440 2 3 → ¬ W m 440 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b26 (t := 2) (drops (r := 440) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c404 : ¬ W m 440 2 3 → W m 440 3 3 → False :=
  fun a0 a1 => b8 (t := 2) (rises (r := 440) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c405 : ¬ W m 440 2 4 → W m 440 3 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b1 (t := 2) (rises (r := 440) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c406 : ¬ W m 440 2 5 → W m 440 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b6 (t := 2) (rises (r := 440) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c407 : W m 440 2 6 → ¬ W m 440 3 6 → False :=
  fun a0 a1 => b27 (t := 2) (drops (r := 440) (i := 6) (b := 6) (by decide) (by decide) a0 a1)

theorem c408 : E m 3 3 4 → ¬ W m 440 3 3 → ¬ W m 440 3 4 → False :=
  fun a0 a1 a2 => G5 440 3 3 4 lt34 lt49 a0 (f21 h) a1 a2

theorem c409 : E m 3 3 5 → W m 440 3 3 → W m 440 3 5 → False :=
  fun a0 a1 a2 => G2 440 3 3 5 lt35 lt59 a0 (f22 h) a1 a2

theorem c410 : E m 3 3 6 → W m 440 3 3 → W m 440 3 6 → False :=
  fun a0 a1 a2 => G2 440 3 3 6 lt36 lt69 a0 (f22 h) a1 a2

theorem c411 : E m 3 4 5 → ¬ W m 440 3 4 → False :=
  fun a0 a1 => G0 440 3 4 5 lt45 lt59 a0 (f21 h) a1

theorem c412 : E m 3 4 5 → ¬ W m 440 3 5 → False :=
  fun a0 a1 => G1 440 3 4 5 lt45 lt59 a0 (f21 h) a1

theorem c413 : E m 3 4 6 → ¬ W m 440 3 4 → False :=
  fun a0 a1 => G0 440 3 4 6 lt46 lt69 a0 (f21 h) a1

theorem c414 : W m 440 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → ¬ E m 3 3 6 → False :=
  fun a0 a1 a2 a3 => b26 (t := 3) (drops (r := 440) (i := 3) (b := 6) (by decide) (by decide) a0 (f22 h)) a1 a2 a3

theorem c415 : ¬ W m 440 3 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b1 (t := 3) (rises (r := 440) (i := 4) (b := 3) (by decide) (by decide) a0 (f21 h)) a1

theorem c416 : E m 0 2 3 → W m 499 1 3 → False :=
  fun a0 a1 => G5 499 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c417 : W m 499 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b28 (t := 0) (rises (r := 499) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c418 : ¬ W m 499 1 3 → W m 499 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b28 (t := 1) (rises (r := 499) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c419 : ¬ W m 499 2 3 → W m 499 3 3 → ¬ E m 2 0 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b28 (t := 2) (rises (r := 499) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c420 : E m 3 2 3 → ¬ W m 499 3 3 → False :=
  fun a0 a1 => G1 499 3 2 3 lt23 lt39 a0 (f23 h) a1

theorem c421 : E m 0 1 2 → ¬ W m 482 1 2 → False :=
  fun a0 a1 => G3 482 0 1 2 lt12 lt29 a0 a1 rfl

theorem c422 : E m 0 1 3 → ¬ W m 482 1 3 → False :=
  fun a0 a1 => G3 482 0 1 3 lt13 lt39 a0 a1 rfl

theorem c423 : E m 0 2 4 → W m 482 1 4 → False :=
  fun a0 a1 => G5 482 0 2 4 lt24 lt49 a0 a1 bitZero bitZero

theorem c424 : ¬ W m 482 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → False :=
  fun a0 a1 a2 a3 => b20 (t := 0) (drops (r := 482) (i := 1) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c425 : W m 482 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b19 (t := 0) (rises (r := 482) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c426 : E m 1 1 2 → ¬ W m 482 2 2 → W m 482 1 1 → False :=
  fun a0 a1 a2 => G3 482 1 1 2 lt12 lt29 a0 a1 a2

theorem c427 : E m 1 1 3 → ¬ W m 482 2 3 → W m 482 1 1 → False :=
  fun a0 a1 a2 => G3 482 1 1 3 lt13 lt39 a0 a1 a2

theorem c428 : E m 1 3 4 → W m 482 2 4 → ¬ W m 482 1 3 → ¬ W m 482 1 4 → False :=
  fun a0 a1 a2 a3 => G5 482 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c429 : W m 482 1 2 → ¬ W m 482 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b10 (t := 1) (drops (r := 482) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c430 : W m 482 1 3 → ¬ W m 482 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b0 (t := 1) (drops (r := 482) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c431 : E m 2 2 3 → ¬ W m 482 3 3 → W m 482 2 2 → False :=
  fun a0 a1 a2 => G3 482 2 2 3 lt23 lt39 a0 a1 a2

theorem c432 : W m 482 2 2 → ¬ W m 482 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b10 (t := 2) (drops (r := 482) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c433 : W m 482 2 3 → ¬ W m 482 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b0 (t := 2) (drops (r := 482) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c434 : ¬ W m 482 2 4 → W m 482 3 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b21 (t := 2) (rises (r := 482) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c435 : E m 3 2 3 → W m 482 3 2 → False :=
  fun a0 a1 => G3 482 3 2 3 lt23 lt39 a0 (f24 h) a1

theorem c436 : W m 482 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b0 (t := 3) (drops (r := 482) (i := 3) (b := 4) (by decide) (by decide) a0 (f24 h)) a1

theorem c437 : ¬ W m 482 3 4 → ¬ E m 3 1 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 a3 => b21 (t := 3) (rises (r := 482) (i := 4) (b := 1) (by decide) (by decide) a0 (f25 h)) a1 a2 a3

theorem c438 : E m 0 1 2 → ¬ W m 450 1 2 → False :=
  fun a0 a1 => G3 450 0 1 2 lt12 lt29 a0 a1 rfl

theorem c439 : E m 0 1 3 → ¬ W m 450 1 3 → False :=
  fun a0 a1 => G3 450 0 1 3 lt13 lt39 a0 a1 rfl

theorem c440 : E m 0 1 4 → ¬ W m 450 1 4 → False :=
  fun a0 a1 => G3 450 0 1 4 lt14 lt49 a0 a1 rfl

theorem c441 : E m 1 2 4 → ¬ W m 450 2 4 → W m 450 1 2 → False :=
  fun a0 a1 a2 => G3 450 1 2 4 lt24 lt49 a0 a1 a2

theorem c442 : E m 1 3 4 → ¬ W m 450 2 4 → W m 450 1 3 → False :=
  fun a0 a1 a2 => G3 450 1 3 4 lt34 lt49 a0 a1 a2

theorem c443 : W m 450 1 4 → ¬ W m 450 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b7 (t := 1) (drops (r := 450) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c444 : W m 450 2 4 → ¬ W m 450 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b7 (t := 2) (drops (r := 450) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c445 : E m 3 3 4 → W m 450 3 4 → False :=
  fun a0 a1 => G4 450 3 3 4 lt34 lt49 a0 (f26 h) a1

theorem c446 : W m 450 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b7 (t := 3) (drops (r := 450) (i := 4) (b := 5) (by decide) (by decide) a0 (f26 h)) a1

theorem c447 : E m 0 3 6 → W m 444 1 3 → False :=
  fun a0 a1 => G1 444 0 3 6 lt36 lt69 a0 a1 bitZero

theorem c448 : E m 0 4 6 → W m 444 1 4 → False :=
  fun a0 a1 => G1 444 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c449 : E m 0 5 6 → W m 444 1 5 → False :=
  fun a0 a1 => G1 444 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c450 : W m 444 1 6 → ¬ E m 0 2 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b29 (t := 0) (rises (r := 444) (i := 6) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c451 : E m 1 2 4 → W m 444 2 2 → ¬ W m 444 1 4 → False :=
  fun a0 a1 a2 => G1 444 1 2 4 lt24 lt49 a0 a1 a2

theorem c452 : E m 1 3 4 → W m 444 2 3 → ¬ W m 444 1 3 → False :=
  fun a0 a1 a2 => G0 444 1 3 4 lt34 lt49 a0 a1 a2

theorem c453 : E m 1 3 4 → W m 444 2 3 → ¬ W m 444 1 4 → False :=
  fun a0 a1 a2 => G1 444 1 3 4 lt34 lt49 a0 a1 a2

theorem c454 : E m 1 3 5 → W m 444 2 3 → ¬ W m 444 1 3 → False :=
  fun a0 a1 a2 => G0 444 1 3 5 lt35 lt59 a0 a1 a2

theorem c455 : E m 1 3 5 → W m 444 2 3 → ¬ W m 444 1 5 → False :=
  fun a0 a1 a2 => G1 444 1 3 5 lt35 lt59 a0 a1 a2

theorem c456 : E m 1 3 6 → W m 444 2 3 → ¬ W m 444 1 6 → False :=
  fun a0 a1 a2 => G1 444 1 3 6 lt36 lt69 a0 a1 a2

theorem c457 : E m 1 4 5 → W m 444 2 4 → ¬ W m 444 1 4 → False :=
  fun a0 a1 a2 => G0 444 1 4 5 lt45 lt59 a0 a1 a2

theorem c458 : E m 1 4 5 → W m 444 2 4 → ¬ W m 444 1 5 → False :=
  fun a0 a1 a2 => G1 444 1 4 5 lt45 lt59 a0 a1 a2

theorem c459 : E m 1 4 6 → W m 444 2 4 → ¬ W m 444 1 4 → False :=
  fun a0 a1 a2 => G0 444 1 4 6 lt46 lt69 a0 a1 a2

theorem c460 : E m 1 4 6 → W m 444 2 4 → ¬ W m 444 1 6 → False :=
  fun a0 a1 a2 => G1 444 1 4 6 lt46 lt69 a0 a1 a2

theorem c461 : E m 1 5 6 → W m 444 2 5 → ¬ W m 444 1 6 → False :=
  fun a0 a1 a2 => G1 444 1 5 6 lt56 lt69 a0 a1 a2

theorem c462 : ¬ W m 444 1 3 → W m 444 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b12 (t := 1) (rises (r := 444) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c463 : ¬ W m 444 1 4 → W m 444 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b11 (t := 1) (rises (r := 444) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c464 : ¬ W m 444 1 5 → W m 444 2 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b30 (t := 1) (rises (r := 444) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c465 : E m 2 2 4 → W m 444 3 4 → ¬ W m 444 2 2 → ¬ W m 444 2 4 → False :=
  fun a0 a1 a2 a3 => G5 444 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c466 : E m 2 3 4 → W m 444 3 3 → ¬ W m 444 2 3 → False :=
  fun a0 a1 a2 => G0 444 2 3 4 lt34 lt49 a0 a1 a2

theorem c467 : E m 2 3 4 → W m 444 3 3 → ¬ W m 444 2 4 → False :=
  fun a0 a1 a2 => G1 444 2 3 4 lt34 lt49 a0 a1 a2

theorem c468 : E m 2 3 5 → W m 444 3 3 → ¬ W m 444 2 3 → False :=
  fun a0 a1 a2 => G0 444 2 3 5 lt35 lt59 a0 a1 a2

theorem c469 : E m 2 3 5 → W m 444 3 3 → ¬ W m 444 2 5 → False :=
  fun a0 a1 a2 => G1 444 2 3 5 lt35 lt59 a0 a1 a2

theorem c470 : E m 2 4 5 → W m 444 3 4 → ¬ W m 444 2 4 → False :=
  fun a0 a1 a2 => G0 444 2 4 5 lt45 lt59 a0 a1 a2

theorem c471 : E m 2 4 5 → W m 444 3 4 → ¬ W m 444 2 5 → False :=
  fun a0 a1 a2 => G1 444 2 4 5 lt45 lt59 a0 a1 a2

theorem c472 : E m 2 4 6 → W m 444 3 4 → ¬ W m 444 2 4 → False :=
  fun a0 a1 a2 => G0 444 2 4 6 lt46 lt69 a0 a1 a2

theorem c473 : E m 2 5 6 → W m 444 3 5 → ¬ W m 444 2 5 → False :=
  fun a0 a1 a2 => G0 444 2 5 6 lt56 lt69 a0 a1 a2

theorem c474 : ¬ W m 444 2 3 → W m 444 3 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b12 (t := 2) (rises (r := 444) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c475 : ¬ W m 444 2 4 → W m 444 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b11 (t := 2) (rises (r := 444) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c476 : E m 3 3 4 → ¬ W m 444 3 3 → False :=
  fun a0 a1 => G0 444 3 3 4 lt34 lt49 a0 (f27 h) a1

theorem c477 : E m 3 3 4 → ¬ W m 444 3 4 → False :=
  fun a0 a1 => G1 444 3 3 4 lt34 lt49 a0 (f27 h) a1

theorem c478 : E m 3 3 5 → ¬ W m 444 3 3 → False :=
  fun a0 a1 => G0 444 3 3 5 lt35 lt59 a0 (f27 h) a1

theorem c479 : E m 3 3 6 → ¬ W m 444 3 3 → False :=
  fun a0 a1 => G0 444 3 3 6 lt36 lt69 a0 (f27 h) a1

theorem c480 : E m 3 4 5 → ¬ W m 444 3 5 → False :=
  fun a0 a1 => G1 444 3 4 5 lt45 lt59 a0 (f28 h) a1

theorem c481 : ¬ W m 444 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b12 (t := 3) (rises (r := 444) (i := 3) (b := 2) (by decide) (by decide) a0 (f27 h)) a1

theorem c482 : E m 0 4 6 → ¬ W m 240 1 4 → False :=
  fun a0 a1 => G2 240 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c483 : E m 0 4 6 → ¬ W m 240 1 6 → False :=
  fun a0 a1 => G3 240 0 4 6 lt46 lt69 a0 a1 rfl

theorem c484 : E m 0 4 7 → ¬ W m 240 1 4 → False :=
  fun a0 a1 => G2 240 0 4 7 lt47 lt79 a0 a1 rfl rfl

theorem c485 : E m 0 5 6 → ¬ W m 240 1 5 → False :=
  fun a0 a1 => G2 240 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c486 : ¬ W m 240 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → ¬ E m 0 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b31 (t := 0) (drops (r := 240) (i := 4) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c487 : ¬ W m 240 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → ¬ E m 0 5 8 → False :=
  fun a0 a1 a2 a3 => b25 (t := 0) (drops (r := 240) (i := 5) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c488 : E m 1 4 5 → ¬ W m 240 2 4 → W m 240 1 4 → W m 240 1 5 → False :=
  fun a0 a1 a2 a3 => G2 240 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c489 : E m 1 4 6 → ¬ W m 240 2 4 → W m 240 1 4 → W m 240 1 6 → False :=
  fun a0 a1 a2 a3 => G2 240 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c490 : W m 240 1 4 → ¬ W m 240 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b31 (t := 1) (drops (r := 240) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c491 : W m 240 2 4 → ¬ W m 240 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → ¬ E m 2 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b31 (t := 2) (drops (r := 240) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c492 : W m 240 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → ¬ E m 3 4 7 → ¬ E m 3 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b31 (t := 3) (drops (r := 240) (i := 4) (b := 8) (by decide) (by decide) a0 (f29 h)) a1 a2 a3 a4

theorem c493 : E m 0 3 5 → ¬ W m 312 1 3 → False :=
  fun a0 a1 => G2 312 0 3 5 lt35 lt59 a0 a1 rfl rfl

theorem c494 : E m 0 3 6 → W m 312 1 3 → False :=
  fun a0 a1 => G1 312 0 3 6 lt36 lt69 a0 a1 bitZero

theorem c495 : E m 0 4 6 → W m 312 1 4 → False :=
  fun a0 a1 => G1 312 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c496 : E m 0 4 6 → ¬ W m 312 1 6 → False :=
  fun a0 a1 => G3 312 0 4 6 lt46 lt69 a0 a1 rfl

theorem c497 : E m 0 5 7 → W m 312 1 5 → False :=
  fun a0 a1 => G1 312 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c498 : W m 312 1 7 → ¬ E m 0 3 7 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 a3 a4 => b32 (t := 0) (rises (r := 312) (i := 7) (b := 3) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c499 : E m 1 3 5 → W m 312 2 5 → ¬ W m 312 1 3 → ¬ W m 312 1 5 → False :=
  fun a0 a1 a2 a3 => G5 312 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c500 : E m 1 3 6 → ¬ W m 312 2 3 → W m 312 1 3 → W m 312 1 6 → False :=
  fun a0 a1 a2 a3 => G2 312 1 3 6 lt36 lt69 a0 a1 a2 a3

theorem c501 : E m 1 4 5 → W m 312 2 5 → ¬ W m 312 1 4 → ¬ W m 312 1 5 → False :=
  fun a0 a1 a2 a3 => G5 312 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c502 : E m 1 5 7 → W m 312 2 5 → ¬ W m 312 1 7 → False :=
  fun a0 a1 a2 => G1 312 1 5 7 lt57 lt79 a0 a1 a2

theorem c503 : E m 2 3 4 → ¬ W m 312 3 4 → W m 312 2 3 → False :=
  fun a0 a1 a2 => G3 312 2 3 4 lt34 lt49 a0 a1 a2

theorem c504 : E m 2 5 6 → W m 312 3 5 → ¬ W m 312 2 5 → False :=
  fun a0 a1 a2 => G0 312 2 5 6 lt56 lt69 a0 a1 a2

theorem c505 : E m 2 5 7 → ¬ W m 312 3 7 → W m 312 2 5 → False :=
  fun a0 a1 a2 => G3 312 2 5 7 lt57 lt79 a0 a1 a2

theorem c506 : W m 312 2 3 → ¬ W m 312 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b33 (t := 2) (drops (r := 312) (i := 3) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c507 : ¬ W m 312 2 5 → W m 312 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b6 (t := 2) (rises (r := 312) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c508 : E m 3 3 4 → W m 312 3 3 → False :=
  fun a0 a1 => G3 312 3 3 4 lt34 lt49 a0 (f30 h) a1

theorem c509 : E m 3 4 7 → W m 312 3 4 → W m 312 3 7 → False :=
  fun a0 a1 a2 => G2 312 3 4 7 lt47 lt79 a0 (f30 h) a1 a2

theorem c510 : E m 3 5 6 → ¬ W m 312 3 5 → False :=
  fun a0 a1 => G0 312 3 5 6 lt56 lt69 a0 (f31 h) a1

theorem c511 : W m 312 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → ¬ E m 3 4 7 → False :=
  fun a0 a1 a2 a3 => b23 (t := 3) (drops (r := 312) (i := 4) (b := 7) (by decide) (by decide) a0 (f30 h)) a1 a2 a3

theorem c512 : ¬ W m 312 3 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 => b6 (t := 3) (rises (r := 312) (i := 5) (b := 3) (by decide) (by decide) a0 (f31 h)) a1 a2

theorem c513 : E m 0 1 4 → ¬ W m 495 1 4 → False :=
  fun a0 a1 => G3 495 0 1 4 lt14 lt49 a0 a1 rfl

theorem c514 : E m 0 2 4 → ¬ W m 495 1 4 → False :=
  fun a0 a1 => G3 495 0 2 4 lt24 lt49 a0 a1 rfl

theorem c515 : E m 0 3 4 → W m 495 1 3 → False :=
  fun a0 a1 => G1 495 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c516 : E m 0 3 4 → ¬ W m 495 1 4 → False :=
  fun a0 a1 => G3 495 0 3 4 lt34 lt49 a0 a1 rfl

theorem c517 : W m 495 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b34 (t := 0) (rises (r := 495) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c518 : E m 1 3 4 → W m 495 2 3 → ¬ W m 495 1 3 → False :=
  fun a0 a1 a2 => G0 495 1 3 4 lt34 lt49 a0 a1 a2

theorem c519 : E m 1 3 4 → W m 495 2 3 → ¬ W m 495 1 4 → False :=
  fun a0 a1 a2 => G1 495 1 3 4 lt34 lt49 a0 a1 a2

theorem c520 : ¬ W m 495 1 3 → W m 495 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b28 (t := 1) (rises (r := 495) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c521 : ¬ W m 495 1 4 → W m 495 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b34 (t := 1) (rises (r := 495) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c522 : E m 2 1 3 → W m 495 3 1 → ¬ W m 495 2 3 → False :=
  fun a0 a1 a2 => G1 495 2 1 3 lt13 lt39 a0 a1 a2

theorem c523 : E m 2 2 3 → W m 495 3 2 → ¬ W m 495 2 3 → False :=
  fun a0 a1 a2 => G1 495 2 2 3 lt23 lt39 a0 a1 a2

theorem c524 : E m 2 2 4 → W m 495 3 2 → ¬ W m 495 2 4 → False :=
  fun a0 a1 a2 => G1 495 2 2 4 lt24 lt49 a0 a1 a2

theorem c525 : E m 3 1 2 → ¬ W m 495 3 2 → False :=
  fun a0 a1 => G1 495 3 1 2 lt12 lt29 a0 (f32 h) a1

theorem c526 : E m 3 1 4 → ¬ W m 495 3 1 → False :=
  fun a0 a1 => G0 495 3 1 4 lt14 lt49 a0 (f32 h) a1

theorem c527 : E m 0 1 4 → ¬ W m 458 1 4 → False :=
  fun a0 a1 => G3 458 0 1 4 lt14 lt49 a0 a1 rfl

theorem c528 : E m 0 2 4 → W m 458 1 2 → False :=
  fun a0 a1 => G0 458 0 2 4 lt24 lt49 a0 a1 bitZero

theorem c529 : E m 0 2 4 → W m 458 1 4 → False :=
  fun a0 a1 => G5 458 0 2 4 lt24 lt49 a0 a1 bitZero bitZero

theorem c530 : ¬ W m 458 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → False :=
  fun a0 a1 a2 => b5 (t := 0) (drops (r := 458) (i := 3) (b := 5) (by decide) (by decide) rfl a0) a1 a2

theorem c531 : W m 458 1 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b35 (t := 0) (rises (r := 458) (i := 5) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c532 : E m 1 2 5 → W m 458 2 5 → ¬ W m 458 1 2 → ¬ W m 458 1 5 → False :=
  fun a0 a1 a2 a3 => G5 458 1 2 5 lt25 lt59 a0 a1 a2 a3

theorem c533 : E m 1 3 4 → W m 458 2 3 → ¬ W m 458 1 4 → False :=
  fun a0 a1 a2 => G1 458 1 3 4 lt34 lt49 a0 a1 a2

theorem c534 : E m 1 3 4 → ¬ W m 458 2 3 → W m 458 1 3 → W m 458 1 4 → False :=
  fun a0 a1 a2 a3 => G2 458 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c535 : E m 1 3 4 → ¬ W m 458 2 4 → W m 458 1 3 → False :=
  fun a0 a1 a2 => G3 458 1 3 4 lt34 lt49 a0 a1 a2

theorem c536 : ¬ W m 458 1 5 → W m 458 2 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b35 (t := 1) (rises (r := 458) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c537 : E m 2 3 5 → W m 458 3 5 → ¬ W m 458 2 3 → ¬ W m 458 2 5 → False :=
  fun a0 a1 a2 a3 => G5 458 2 3 5 lt35 lt59 a0 a1 a2 a3

theorem c538 : E m 2 4 5 → ¬ W m 458 3 5 → W m 458 2 4 → False :=
  fun a0 a1 a2 => G3 458 2 4 5 lt45 lt59 a0 a1 a2

theorem c539 : W m 458 2 3 → ¬ W m 458 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b5 (t := 2) (drops (r := 458) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c540 : E m 3 3 5 → W m 458 3 3 → W m 458 3 5 → False :=
  fun a0 a1 a2 => G2 458 3 3 5 lt35 lt59 a0 (f33 h) a1 a2

theorem c541 : E m 3 4 5 → ¬ W m 458 3 5 → False :=
  fun a0 a1 => G1 458 3 4 5 lt45 lt59 a0 (f34 h) a1

theorem c542 : W m 458 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b5 (t := 3) (drops (r := 458) (i := 3) (b := 5) (by decide) (by decide) a0 (f33 h)) a1 a2

theorem c543 : E m 0 4 5 → ¬ W m 48 1 4 → False :=
  fun a0 a1 => G2 48 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c544 : E m 0 4 6 → ¬ W m 48 1 6 → False :=
  fun a0 a1 => G3 48 0 4 6 lt46 lt69 a0 a1 rfl

theorem c545 : ¬ W m 48 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → ¬ E m 0 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b31 (t := 0) (drops (r := 48) (i := 4) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c546 : E m 1 4 6 → ¬ W m 48 2 6 → W m 48 1 4 → False :=
  fun a0 a1 a2 => G3 48 1 4 6 lt46 lt69 a0 a1 a2

theorem c547 : W m 48 1 4 → ¬ W m 48 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b31 (t := 1) (drops (r := 48) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c548 : W m 48 1 6 → ¬ W m 48 2 6 → ¬ E m 1 6 7 → ¬ E m 1 6 8 → False :=
  fun a0 a1 a2 a3 => b13 (t := 1) (drops (r := 48) (i := 6) (b := 8) (by decide) (by decide) a0 a1) a2 a3

theorem c549 : E m 2 4 5 → ¬ W m 48 3 5 → W m 48 2 4 → False :=
  fun a0 a1 a2 => G3 48 2 4 5 lt45 lt59 a0 a1 a2

theorem c550 : E m 2 5 6 → ¬ W m 48 3 6 → W m 48 2 6 → False :=
  fun a0 a1 a2 => G4 48 2 5 6 lt56 lt69 a0 a1 a2

theorem c551 : W m 48 2 6 → ¬ W m 48 3 6 → ¬ E m 2 6 7 → ¬ E m 2 6 8 → False :=
  fun a0 a1 a2 a3 => b13 (t := 2) (drops (r := 48) (i := 6) (b := 8) (by decide) (by decide) a0 a1) a2 a3

theorem c552 : E m 3 4 6 → W m 48 3 6 → False :=
  fun a0 a1 => G4 48 3 4 6 lt46 lt69 a0 (f35 h) a1

theorem c553 : E m 3 5 6 → W m 48 3 5 → False :=
  fun a0 a1 => G3 48 3 5 6 lt56 lt69 a0 (f35 h) a1

theorem c554 : E m 3 5 6 → W m 48 3 6 → False :=
  fun a0 a1 => G4 48 3 5 6 lt56 lt69 a0 (f35 h) a1

theorem c555 : E m 0 2 4 → W m 491 1 4 → False :=
  fun a0 a1 => G5 491 0 2 4 lt24 lt49 a0 a1 bitZero bitZero

theorem c556 : E m 1 3 4 → W m 491 2 3 → ¬ W m 491 1 4 → False :=
  fun a0 a1 a2 => G1 491 1 3 4 lt34 lt49 a0 a1 a2

theorem c557 : ¬ W m 491 1 4 → W m 491 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b34 (t := 1) (rises (r := 491) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c558 : E m 2 2 3 → W m 491 3 2 → ¬ W m 491 2 3 → False :=
  fun a0 a1 a2 => G1 491 2 2 3 lt23 lt39 a0 a1 a2

theorem c559 : E m 2 3 4 → W m 491 3 3 → ¬ W m 491 2 4 → False :=
  fun a0 a1 a2 => G1 491 2 3 4 lt34 lt49 a0 a1 a2

theorem c560 : ¬ W m 491 2 3 → W m 491 3 3 → ¬ E m 2 0 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b28 (t := 2) (rises (r := 491) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c561 : E m 3 2 3 → ¬ W m 491 3 3 → False :=
  fun a0 a1 => G1 491 3 2 3 lt23 lt39 a0 (f36 h) a1

theorem c562 : E m 3 2 4 → ¬ W m 491 3 2 → False :=
  fun a0 a1 => G0 491 3 2 4 lt24 lt49 a0 (f36 h) a1

theorem c563 : E m 0 5 7 → ¬ W m 176 1 5 → False :=
  fun a0 a1 => G2 176 0 5 7 lt57 lt79 a0 a1 rfl rfl

theorem c564 : ¬ W m 176 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → ¬ E m 0 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b31 (t := 0) (drops (r := 176) (i := 4) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c565 : E m 1 5 6 → ¬ W m 176 2 6 → W m 176 1 5 → False :=
  fun a0 a1 a2 => G3 176 1 5 6 lt56 lt69 a0 a1 a2

theorem c566 : W m 176 1 4 → ¬ W m 176 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b31 (t := 1) (drops (r := 176) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c567 : E m 2 4 6 → ¬ W m 176 3 4 → W m 176 2 4 → W m 176 2 6 → False :=
  fun a0 a1 a2 a3 => G2 176 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c568 : E m 3 4 5 → W m 176 3 4 → False :=
  fun a0 a1 => G3 176 3 4 5 lt45 lt59 a0 (f37 h) a1

theorem c569 : E m 0 3 4 → W m 428 1 3 → False :=
  fun a0 a1 => G1 428 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c570 : E m 0 3 6 → W m 428 1 3 → False :=
  fun a0 a1 => G1 428 0 3 6 lt36 lt69 a0 a1 bitZero

theorem c571 : E m 0 4 6 → W m 428 1 4 → False :=
  fun a0 a1 => G0 428 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c572 : E m 0 4 6 → W m 428 1 6 → False :=
  fun a0 a1 => G5 428 0 4 6 lt46 lt69 a0 a1 bitZero bitZero

theorem c573 : W m 428 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b11 (t := 0) (rises (r := 428) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c574 : W m 428 1 6 → ¬ E m 0 2 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b29 (t := 0) (rises (r := 428) (i := 6) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c575 : E m 1 3 4 → W m 428 2 4 → ¬ W m 428 1 3 → ¬ W m 428 1 4 → False :=
  fun a0 a1 a2 a3 => G5 428 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c576 : E m 1 3 6 → W m 428 2 3 → ¬ W m 428 1 6 → False :=
  fun a0 a1 a2 => G1 428 1 3 6 lt36 lt69 a0 a1 a2

theorem c577 : E m 1 3 6 → W m 428 2 6 → ¬ W m 428 1 3 → ¬ W m 428 1 6 → False :=
  fun a0 a1 a2 a3 => G5 428 1 3 6 lt36 lt69 a0 a1 a2 a3

theorem c578 : E m 1 4 6 → W m 428 2 6 → ¬ W m 428 1 4 → ¬ W m 428 1 6 → False :=
  fun a0 a1 a2 a3 => G5 428 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c579 : E m 1 5 6 → W m 428 2 5 → ¬ W m 428 1 6 → False :=
  fun a0 a1 a2 => G1 428 1 5 6 lt56 lt69 a0 a1 a2

theorem c580 : ¬ W m 428 1 3 → W m 428 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b12 (t := 1) (rises (r := 428) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c581 : ¬ W m 428 1 4 → W m 428 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b11 (t := 1) (rises (r := 428) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c582 : ¬ W m 428 1 6 → W m 428 2 6 → ¬ E m 1 2 6 → ¬ E m 1 3 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b29 (t := 1) (rises (r := 428) (i := 6) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c583 : E m 2 3 4 → W m 428 3 4 → ¬ W m 428 2 3 → ¬ W m 428 2 4 → False :=
  fun a0 a1 a2 a3 => G5 428 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c584 : E m 2 3 5 → W m 428 3 5 → ¬ W m 428 2 3 → ¬ W m 428 2 5 → False :=
  fun a0 a1 a2 a3 => G5 428 2 3 5 lt35 lt59 a0 a1 a2 a3

theorem c585 : E m 2 4 5 → W m 428 3 4 → ¬ W m 428 2 4 → False :=
  fun a0 a1 a2 => G0 428 2 4 5 lt45 lt59 a0 a1 a2

theorem c586 : E m 2 4 5 → W m 428 3 4 → ¬ W m 428 2 5 → False :=
  fun a0 a1 a2 => G1 428 2 4 5 lt45 lt59 a0 a1 a2

theorem c587 : E m 2 4 6 → W m 428 3 4 → ¬ W m 428 2 4 → False :=
  fun a0 a1 a2 => G0 428 2 4 6 lt46 lt69 a0 a1 a2

theorem c588 : E m 2 5 6 → W m 428 3 5 → ¬ W m 428 2 6 → False :=
  fun a0 a1 a2 => G1 428 2 5 6 lt56 lt69 a0 a1 a2

theorem c589 : ¬ W m 428 2 4 → W m 428 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b11 (t := 2) (rises (r := 428) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c590 : ¬ W m 428 2 5 → W m 428 3 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b30 (t := 2) (rises (r := 428) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c591 : E m 3 4 5 → ¬ W m 428 3 4 → False :=
  fun a0 a1 => G0 428 3 4 5 lt45 lt59 a0 (f38 h) a1

theorem c592 : E m 3 4 5 → ¬ W m 428 3 5 → False :=
  fun a0 a1 => G1 428 3 4 5 lt45 lt59 a0 (f38 h) a1

theorem c593 : ¬ W m 428 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b11 (t := 3) (rises (r := 428) (i := 4) (b := 2) (by decide) (by decide) a0 (f38 h)) a1 a2

theorem c594 : E m 0 3 5 → ¬ W m 296 1 3 → False :=
  fun a0 a1 => G2 296 0 3 5 lt35 lt59 a0 a1 rfl rfl

theorem c595 : E m 0 3 6 → ¬ W m 296 1 6 → False :=
  fun a0 a1 => G3 296 0 3 6 lt36 lt69 a0 a1 rfl

theorem c596 : ¬ W m 296 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b9 (t := 0) (drops (r := 296) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c597 : E m 1 3 4 → ¬ W m 296 2 4 → W m 296 1 3 → False :=
  fun a0 a1 a2 => G3 296 1 3 4 lt34 lt49 a0 a1 a2

theorem c598 : E m 1 5 6 → ¬ W m 296 2 5 → W m 296 1 5 → W m 296 1 6 → False :=
  fun a0 a1 a2 a3 => G2 296 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c599 : W m 296 2 4 → ¬ W m 296 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b23 (t := 2) (drops (r := 296) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c600 : W m 296 2 5 → ¬ W m 296 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → False :=
  fun a0 a1 a2 a3 => b9 (t := 2) (drops (r := 296) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c601 : E m 3 4 5 → W m 296 3 4 → False :=
  fun a0 a1 => G3 296 3 4 5 lt45 lt59 a0 (f39 h) a1

theorem c602 : E m 3 4 5 → W m 296 3 5 → False :=
  fun a0 a1 => G4 296 3 4 5 lt45 lt59 a0 (f39 h) a1

theorem c603 : E m 0 2 4 → W m 483 1 4 → False :=
  fun a0 a1 => G5 483 0 2 4 lt24 lt49 a0 a1 bitZero bitZero

theorem c604 : E m 0 3 4 → W m 483 1 4 → False :=
  fun a0 a1 => G5 483 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c605 : W m 483 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b28 (t := 0) (rises (r := 483) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c606 : E m 1 3 4 → W m 483 2 4 → ¬ W m 483 1 3 → ¬ W m 483 1 4 → False :=
  fun a0 a1 a2 a3 => G5 483 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c607 : ¬ W m 483 1 4 → W m 483 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b34 (t := 1) (rises (r := 483) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c608 : ¬ W m 483 2 4 → W m 483 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b34 (t := 2) (rises (r := 483) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c609 : E m 3 3 4 → ¬ W m 483 3 4 → False :=
  fun a0 a1 => G1 483 3 3 4 lt34 lt49 a0 (f40 h) a1

theorem c610 : E m 0 1 3 → W m 451 1 1 → False :=
  fun a0 a1 => G1 451 0 1 3 lt13 lt39 a0 a1 bitZero

theorem c611 : E m 0 2 4 → W m 451 1 4 → False :=
  fun a0 a1 => G5 451 0 2 4 lt24 lt49 a0 a1 bitZero bitZero

theorem c612 : W m 451 1 5 → ¬ E m 0 0 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b36 (t := 0) (rises (r := 451) (i := 5) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c613 : E m 1 1 5 → W m 451 2 5 → ¬ W m 451 1 1 → ¬ W m 451 1 5 → False :=
  fun a0 a1 a2 a3 => G5 451 1 1 5 lt15 lt59 a0 a1 a2 a3

theorem c614 : E m 1 3 4 → W m 451 2 3 → ¬ W m 451 1 4 → False :=
  fun a0 a1 a2 => G1 451 1 3 4 lt34 lt49 a0 a1 a2

theorem c615 : E m 2 3 5 → W m 451 3 5 → ¬ W m 451 2 3 → ¬ W m 451 2 5 → False :=
  fun a0 a1 a2 a3 => G5 451 2 3 5 lt35 lt59 a0 a1 a2 a3

theorem c616 : E m 3 4 5 → ¬ W m 451 3 5 → False :=
  fun a0 a1 => G1 451 3 4 5 lt45 lt59 a0 (f41 h) a1

theorem c617 : E m 0 3 4 → ¬ W m 232 1 4 → False :=
  fun a0 a1 => G3 232 0 3 4 lt34 lt49 a0 a1 rfl

theorem c618 : E m 0 3 6 → ¬ W m 232 1 3 → False :=
  fun a0 a1 => G2 232 0 3 6 lt36 lt69 a0 a1 rfl rfl

theorem c619 : E m 0 3 6 → ¬ W m 232 1 6 → False :=
  fun a0 a1 => G3 232 0 3 6 lt36 lt69 a0 a1 rfl

theorem c620 : E m 0 3 7 → ¬ W m 232 1 3 → False :=
  fun a0 a1 => G2 232 0 3 7 lt37 lt79 a0 a1 rfl rfl

theorem c621 : E m 0 5 6 → ¬ W m 232 1 5 → False :=
  fun a0 a1 => G2 232 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c622 : E m 0 5 7 → ¬ W m 232 1 5 → False :=
  fun a0 a1 => G2 232 0 5 7 lt57 lt79 a0 a1 rfl rfl

theorem c623 : E m 0 5 8 → W m 232 1 5 → False :=
  fun a0 a1 => G1 232 0 5 8 lt58 lt89 a0 a1 bitZero

theorem c624 : ¬ W m 232 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → ¬ E m 0 3 7 → ¬ E m 0 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b37 (t := 0) (drops (r := 232) (i := 3) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c625 : W m 232 1 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b1 (t := 0) (rises (r := 232) (i := 4) (b := 3) (by decide) (by decide) bitZero a0) a1

theorem c626 : ¬ W m 232 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → ¬ E m 0 5 8 → False :=
  fun a0 a1 a2 a3 => b25 (t := 0) (drops (r := 232) (i := 5) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c627 : E m 1 3 4 → ¬ W m 232 2 4 → W m 232 1 3 → False :=
  fun a0 a1 a2 => G3 232 1 3 4 lt34 lt49 a0 a1 a2

theorem c628 : E m 1 3 5 → ¬ W m 232 2 3 → W m 232 1 3 → W m 232 1 5 → False :=
  fun a0 a1 a2 a3 => G2 232 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c629 : E m 1 4 5 → ¬ W m 232 2 4 → W m 232 1 4 → W m 232 1 5 → False :=
  fun a0 a1 a2 a3 => G2 232 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c630 : E m 1 4 5 → W m 232 2 5 → ¬ W m 232 1 4 → ¬ W m 232 1 5 → False :=
  fun a0 a1 a2 a3 => G5 232 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c631 : E m 1 5 6 → ¬ W m 232 2 5 → W m 232 1 5 → W m 232 1 6 → False :=
  fun a0 a1 a2 a3 => G2 232 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c632 : E m 2 4 5 → ¬ W m 232 3 4 → W m 232 2 4 → W m 232 2 5 → False :=
  fun a0 a1 a2 a3 => G2 232 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c633 : E m 2 5 6 → W m 232 3 5 → ¬ W m 232 2 5 → False :=
  fun a0 a1 a2 => G0 232 2 5 6 lt56 lt69 a0 a1 a2

theorem c634 : W m 232 2 3 → ¬ W m 232 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → ¬ E m 2 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b37 (t := 2) (drops (r := 232) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c635 : W m 232 2 4 → ¬ W m 232 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → ¬ E m 2 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b31 (t := 2) (drops (r := 232) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c636 : E m 3 3 4 → W m 232 3 3 → False :=
  fun a0 a1 => G3 232 3 3 4 lt34 lt49 a0 (f42 h) a1

theorem c637 : E m 3 3 4 → W m 232 3 4 → False :=
  fun a0 a1 => G4 232 3 3 4 lt34 lt49 a0 (f42 h) a1

theorem c638 : ¬ W m 232 3 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 => b6 (t := 3) (rises (r := 232) (i := 5) (b := 3) (by decide) (by decide) a0 (f43 h)) a1 a2

theorem c639 : E m 0 3 7 → ¬ W m 136 1 3 → False :=
  fun a0 a1 => G2 136 0 3 7 lt37 lt79 a0 a1 rfl rfl

theorem c640 : E m 1 3 6 → ¬ W m 136 2 6 → W m 136 1 3 → False :=
  fun a0 a1 a2 => G3 136 1 3 6 lt36 lt69 a0 a1 a2

theorem c641 : E m 2 4 6 → ¬ W m 136 3 6 → W m 136 2 6 → False :=
  fun a0 a1 a2 => G4 136 2 4 6 lt46 lt69 a0 a1 a2

theorem c642 : E m 3 5 6 → W m 136 3 6 → False :=
  fun a0 a1 => G4 136 3 5 6 lt56 lt69 a0 (f44 h) a1

theorem c643 : E m 0 0 4 → ¬ W m 459 1 4 → False :=
  fun a0 a1 => G3 459 0 0 4 lt04 lt49 a0 a1 rfl

theorem c644 : E m 0 1 2 → W m 459 1 1 → False :=
  fun a0 a1 => G1 459 0 1 2 lt12 lt29 a0 a1 bitZero

theorem c645 : E m 0 1 3 → ¬ W m 459 1 1 → False :=
  fun a0 a1 => G2 459 0 1 3 lt13 lt39 a0 a1 rfl rfl

theorem c646 : E m 0 1 3 → ¬ W m 459 1 3 → False :=
  fun a0 a1 => G3 459 0 1 3 lt13 lt39 a0 a1 rfl

theorem c647 : E m 0 2 3 → W m 459 1 2 → False :=
  fun a0 a1 => G0 459 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c648 : E m 0 2 4 → W m 459 1 2 → False :=
  fun a0 a1 => G0 459 0 2 4 lt24 lt49 a0 a1 bitZero

theorem c649 : E m 0 2 5 → W m 459 1 5 → False :=
  fun a0 a1 => G5 459 0 2 5 lt25 lt59 a0 a1 bitZero bitZero

theorem c650 : E m 0 3 4 → W m 459 1 3 → False :=
  fun a0 a1 => G1 459 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c651 : E m 0 3 5 → W m 459 1 3 → False :=
  fun a0 a1 => G1 459 0 3 5 lt35 lt59 a0 a1 bitZero

theorem c652 : W m 459 1 5 → ¬ E m 0 0 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b36 (t := 0) (rises (r := 459) (i := 5) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c653 : E m 1 1 2 → ¬ W m 459 2 2 → W m 459 1 1 → False :=
  fun a0 a1 a2 => G3 459 1 1 2 lt12 lt29 a0 a1 a2

theorem c654 : E m 1 1 3 → W m 459 2 3 → ¬ W m 459 1 1 → ¬ W m 459 1 3 → False :=
  fun a0 a1 a2 a3 => G5 459 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c655 : E m 1 2 5 → W m 459 2 2 → ¬ W m 459 1 5 → False :=
  fun a0 a1 a2 => G1 459 1 2 5 lt25 lt59 a0 a1 a2

theorem c656 : E m 1 2 5 → W m 459 2 5 → ¬ W m 459 1 2 → ¬ W m 459 1 5 → False :=
  fun a0 a1 a2 a3 => G5 459 1 2 5 lt25 lt59 a0 a1 a2 a3

theorem c657 : E m 1 3 4 → ¬ W m 459 2 3 → W m 459 1 3 → W m 459 1 4 → False :=
  fun a0 a1 a2 a3 => G2 459 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c658 : ¬ W m 459 1 3 → W m 459 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b28 (t := 1) (rises (r := 459) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c659 : ¬ W m 459 1 5 → W m 459 2 5 → ¬ E m 1 0 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b36 (t := 1) (rises (r := 459) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c660 : E m 2 2 3 → ¬ W m 459 3 2 → W m 459 2 2 → W m 459 2 3 → False :=
  fun a0 a1 a2 a3 => G2 459 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c661 : E m 2 2 3 → W m 459 3 3 → ¬ W m 459 2 2 → ¬ W m 459 2 3 → False :=
  fun a0 a1 a2 a3 => G5 459 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c662 : E m 2 4 5 → W m 459 3 4 → ¬ W m 459 2 5 → False :=
  fun a0 a1 a2 => G1 459 2 4 5 lt45 lt59 a0 a1 a2

theorem c663 : ¬ W m 459 2 3 → W m 459 3 3 → ¬ E m 2 0 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b28 (t := 2) (rises (r := 459) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c664 : E m 3 1 2 → W m 459 3 2 → False :=
  fun a0 a1 => G4 459 3 1 2 lt12 lt29 a0 (f45 h) a1

theorem c665 : E m 3 3 4 → ¬ W m 459 3 3 → False :=
  fun a0 a1 => G0 459 3 3 4 lt34 lt49 a0 (f46 h) a1

theorem c666 : E m 3 3 4 → ¬ W m 459 3 4 → False :=
  fun a0 a1 => G1 459 3 3 4 lt34 lt49 a0 (f46 h) a1

theorem c667 : E m 0 1 6 → ¬ W m 434 1 6 → False :=
  fun a0 a1 => G3 434 0 1 6 lt16 lt69 a0 a1 rfl

theorem c668 : E m 0 2 4 → W m 434 1 2 → False :=
  fun a0 a1 => G0 434 0 2 4 lt24 lt49 a0 a1 bitZero

theorem c669 : E m 0 2 6 → W m 434 1 2 → False :=
  fun a0 a1 => G0 434 0 2 6 lt26 lt69 a0 a1 bitZero

theorem c670 : E m 0 2 6 → W m 434 1 6 → False :=
  fun a0 a1 => G5 434 0 2 6 lt26 lt69 a0 a1 bitZero bitZero

theorem c671 : E m 0 3 4 → W m 434 1 3 → False :=
  fun a0 a1 => G0 434 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c672 : E m 0 3 5 → W m 434 1 3 → False :=
  fun a0 a1 => G0 434 0 3 5 lt35 lt59 a0 a1 bitZero

theorem c673 : E m 0 3 6 → W m 434 1 3 → False :=
  fun a0 a1 => G0 434 0 3 6 lt36 lt69 a0 a1 bitZero

theorem c674 : E m 0 3 6 → W m 434 1 6 → False :=
  fun a0 a1 => G5 434 0 3 6 lt36 lt69 a0 a1 bitZero bitZero

theorem c675 : E m 0 4 6 → W m 434 1 4 → False :=
  fun a0 a1 => G1 434 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c676 : E m 0 5 6 → W m 434 1 5 → False :=
  fun a0 a1 => G1 434 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c677 : W m 434 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b19 (t := 0) (rises (r := 434) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c678 : W m 434 1 6 → ¬ E m 0 1 6 → ¬ E m 0 2 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b38 (t := 0) (rises (r := 434) (i := 6) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c679 : E m 1 2 3 → W m 434 2 3 → ¬ W m 434 1 2 → ¬ W m 434 1 3 → False :=
  fun a0 a1 a2 a3 => G5 434 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c680 : E m 1 2 6 → W m 434 2 6 → ¬ W m 434 1 2 → ¬ W m 434 1 6 → False :=
  fun a0 a1 a2 a3 => G5 434 1 2 6 lt26 lt69 a0 a1 a2 a3

theorem c681 : E m 1 3 4 → W m 434 2 4 → ¬ W m 434 1 3 → ¬ W m 434 1 4 → False :=
  fun a0 a1 a2 a3 => G5 434 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c682 : E m 1 3 5 → W m 434 2 3 → ¬ W m 434 1 3 → False :=
  fun a0 a1 a2 => G0 434 1 3 5 lt35 lt59 a0 a1 a2

theorem c683 : E m 1 3 5 → W m 434 2 3 → ¬ W m 434 1 5 → False :=
  fun a0 a1 a2 => G1 434 1 3 5 lt35 lt59 a0 a1 a2

theorem c684 : E m 1 3 5 → W m 434 2 5 → ¬ W m 434 1 3 → ¬ W m 434 1 5 → False :=
  fun a0 a1 a2 a3 => G5 434 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c685 : E m 1 3 6 → W m 434 2 6 → ¬ W m 434 1 3 → ¬ W m 434 1 6 → False :=
  fun a0 a1 a2 a3 => G5 434 1 3 6 lt36 lt69 a0 a1 a2 a3

theorem c686 : E m 1 4 6 → W m 434 2 4 → ¬ W m 434 1 6 → False :=
  fun a0 a1 a2 => G1 434 1 4 6 lt46 lt69 a0 a1 a2

theorem c687 : E m 1 5 6 → W m 434 2 5 → ¬ W m 434 1 6 → False :=
  fun a0 a1 a2 => G1 434 1 5 6 lt56 lt69 a0 a1 a2

theorem c688 : ¬ W m 434 1 2 → W m 434 2 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b18 (t := 1) (rises (r := 434) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c689 : ¬ W m 434 1 3 → W m 434 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b19 (t := 1) (rises (r := 434) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c690 : ¬ W m 434 1 6 → W m 434 2 6 → ¬ E m 1 1 6 → ¬ E m 1 2 6 → ¬ E m 1 3 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b38 (t := 1) (rises (r := 434) (i := 6) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c691 : E m 2 2 3 → W m 434 3 3 → ¬ W m 434 2 2 → ¬ W m 434 2 3 → False :=
  fun a0 a1 a2 a3 => G5 434 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c692 : E m 2 3 4 → W m 434 3 4 → ¬ W m 434 2 3 → ¬ W m 434 2 4 → False :=
  fun a0 a1 a2 a3 => G5 434 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c693 : E m 2 3 5 → W m 434 3 5 → ¬ W m 434 2 3 → ¬ W m 434 2 5 → False :=
  fun a0 a1 a2 a3 => G5 434 2 3 5 lt35 lt59 a0 a1 a2 a3

theorem c694 : E m 2 4 5 → W m 434 3 4 → ¬ W m 434 2 5 → False :=
  fun a0 a1 a2 => G1 434 2 4 5 lt45 lt59 a0 a1 a2

theorem c695 : E m 2 4 6 → W m 434 3 4 → ¬ W m 434 2 4 → False :=
  fun a0 a1 a2 => G0 434 2 4 6 lt46 lt69 a0 a1 a2

theorem c696 : E m 2 5 6 → W m 434 3 5 → ¬ W m 434 2 5 → False :=
  fun a0 a1 a2 => G0 434 2 5 6 lt56 lt69 a0 a1 a2

theorem c697 : E m 2 5 6 → W m 434 3 5 → ¬ W m 434 2 6 → False :=
  fun a0 a1 a2 => G1 434 2 5 6 lt56 lt69 a0 a1 a2

theorem c698 : ¬ W m 434 2 5 → W m 434 3 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b35 (t := 2) (rises (r := 434) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c699 : E m 3 3 4 → ¬ W m 434 3 3 → ¬ W m 434 3 4 → False :=
  fun a0 a1 a2 => G5 434 3 3 4 lt34 lt49 a0 (f47 h) a1 a2

theorem c700 : E m 3 4 5 → ¬ W m 434 3 4 → False :=
  fun a0 a1 => G0 434 3 4 5 lt45 lt59 a0 (f47 h) a1

theorem c701 : E m 3 4 5 → ¬ W m 434 3 5 → False :=
  fun a0 a1 => G1 434 3 4 5 lt45 lt59 a0 (f47 h) a1

theorem c702 : ¬ W m 434 3 4 → ¬ E m 3 1 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 a3 => b21 (t := 3) (rises (r := 434) (i := 4) (b := 1) (by decide) (by decide) a0 (f47 h)) a1 a2 a3

theorem c703 : E m 0 1 3 → ¬ W m 446 1 3 → False :=
  fun a0 a1 => G3 446 0 1 3 lt13 lt39 a0 a1 rfl

theorem c704 : E m 0 2 3 → ¬ W m 446 1 3 → False :=
  fun a0 a1 => G3 446 0 2 3 lt23 lt39 a0 a1 rfl

theorem c705 : E m 0 3 4 → ¬ W m 446 1 3 → False :=
  fun a0 a1 => G2 446 0 3 4 lt34 lt49 a0 a1 rfl rfl

theorem c706 : E m 0 3 5 → ¬ W m 446 1 3 → False :=
  fun a0 a1 => G2 446 0 3 5 lt35 lt59 a0 a1 rfl rfl

theorem c707 : E m 0 3 6 → W m 446 1 3 → False :=
  fun a0 a1 => G1 446 0 3 6 lt36 lt69 a0 a1 bitZero

theorem c708 : E m 0 4 5 → ¬ W m 446 1 4 → False :=
  fun a0 a1 => G2 446 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c709 : E m 0 4 6 → W m 446 1 4 → False :=
  fun a0 a1 => G1 446 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c710 : E m 0 5 6 → W m 446 1 5 → False :=
  fun a0 a1 => G1 446 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c711 : ¬ W m 446 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → False :=
  fun a0 a1 a2 a3 => b26 (t := 0) (drops (r := 446) (i := 3) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c712 : ¬ W m 446 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b14 (t := 0) (drops (r := 446) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c713 : W m 446 1 6 → ¬ E m 0 1 6 → ¬ E m 0 2 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b38 (t := 0) (rises (r := 446) (i := 6) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c714 : E m 1 3 4 → W m 446 2 3 → ¬ W m 446 1 3 → False :=
  fun a0 a1 a2 => G0 446 1 3 4 lt34 lt49 a0 a1 a2

theorem c715 : E m 1 3 4 → W m 446 2 3 → ¬ W m 446 1 4 → False :=
  fun a0 a1 a2 => G1 446 1 3 4 lt34 lt49 a0 a1 a2

theorem c716 : E m 1 3 4 → ¬ W m 446 2 3 → W m 446 1 3 → W m 446 1 4 → False :=
  fun a0 a1 a2 a3 => G2 446 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c717 : E m 1 3 5 → W m 446 2 3 → ¬ W m 446 1 5 → False :=
  fun a0 a1 a2 => G1 446 1 3 5 lt35 lt59 a0 a1 a2

theorem c718 : E m 1 3 6 → W m 446 2 3 → ¬ W m 446 1 6 → False :=
  fun a0 a1 a2 => G1 446 1 3 6 lt36 lt69 a0 a1 a2

theorem c719 : E m 1 4 5 → W m 446 2 4 → ¬ W m 446 1 5 → False :=
  fun a0 a1 a2 => G1 446 1 4 5 lt45 lt59 a0 a1 a2

theorem c720 : E m 1 4 6 → W m 446 2 4 → ¬ W m 446 1 6 → False :=
  fun a0 a1 a2 => G1 446 1 4 6 lt46 lt69 a0 a1 a2

theorem c721 : ¬ W m 446 1 3 → W m 446 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b19 (t := 1) (rises (r := 446) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c722 : ¬ W m 446 1 4 → W m 446 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b21 (t := 1) (rises (r := 446) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c723 : E m 2 2 3 → W m 446 3 2 → ¬ W m 446 2 3 → False :=
  fun a0 a1 a2 => G1 446 2 2 3 lt23 lt39 a0 a1 a2

theorem c724 : E m 2 2 4 → W m 446 3 2 → ¬ W m 446 2 4 → False :=
  fun a0 a1 a2 => G1 446 2 2 4 lt24 lt49 a0 a1 a2

theorem c725 : E m 2 3 4 → W m 446 3 3 → ¬ W m 446 2 3 → False :=
  fun a0 a1 a2 => G0 446 2 3 4 lt34 lt49 a0 a1 a2

theorem c726 : E m 2 3 4 → W m 446 3 3 → ¬ W m 446 2 4 → False :=
  fun a0 a1 a2 => G1 446 2 3 4 lt34 lt49 a0 a1 a2

theorem c727 : E m 2 3 5 → W m 446 3 3 → ¬ W m 446 2 3 → False :=
  fun a0 a1 a2 => G0 446 2 3 5 lt35 lt59 a0 a1 a2

theorem c728 : E m 2 3 6 → W m 446 3 3 → ¬ W m 446 2 3 → False :=
  fun a0 a1 a2 => G0 446 2 3 6 lt36 lt69 a0 a1 a2

theorem c729 : ¬ W m 446 2 3 → W m 446 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b19 (t := 2) (rises (r := 446) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c730 : E m 3 2 3 → ¬ W m 446 3 3 → False :=
  fun a0 a1 => G1 446 3 2 3 lt23 lt39 a0 (f48 h) a1

theorem c731 : ¬ W m 446 3 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b18 (t := 3) (rises (r := 446) (i := 2) (b := 1) (by decide) (by decide) a0 (f48 h)) a1

theorem c732 : ¬ W m 446 3 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 => b19 (t := 3) (rises (r := 446) (i := 3) (b := 1) (by decide) (by decide) a0 (f49 h)) a1 a2

theorem c733 : E m 0 3 4 → ¬ W m 248 1 3 → False :=
  fun a0 a1 => G2 248 0 3 4 lt34 lt49 a0 a1 rfl rfl

theorem c734 : E m 0 3 5 → ¬ W m 248 1 3 → False :=
  fun a0 a1 => G2 248 0 3 5 lt35 lt59 a0 a1 rfl rfl

theorem c735 : E m 0 3 6 → ¬ W m 248 1 3 → False :=
  fun a0 a1 => G2 248 0 3 6 lt36 lt69 a0 a1 rfl rfl

theorem c736 : E m 0 3 7 → ¬ W m 248 1 3 → False :=
  fun a0 a1 => G2 248 0 3 7 lt37 lt79 a0 a1 rfl rfl

theorem c737 : E m 0 4 5 → ¬ W m 248 1 4 → False :=
  fun a0 a1 => G2 248 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c738 : E m 0 4 6 → ¬ W m 248 1 4 → False :=
  fun a0 a1 => G2 248 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c739 : E m 0 4 7 → ¬ W m 248 1 4 → False :=
  fun a0 a1 => G2 248 0 4 7 lt47 lt79 a0 a1 rfl rfl

theorem c740 : E m 0 5 6 → ¬ W m 248 1 5 → False :=
  fun a0 a1 => G2 248 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c741 : E m 0 5 8 → W m 248 1 5 → False :=
  fun a0 a1 => G1 248 0 5 8 lt58 lt89 a0 a1 bitZero

theorem c742 : ¬ W m 248 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → ¬ E m 0 3 7 → ¬ E m 0 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b37 (t := 0) (drops (r := 248) (i := 3) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c743 : ¬ W m 248 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → ¬ E m 0 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b31 (t := 0) (drops (r := 248) (i := 4) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c744 : E m 1 3 4 → ¬ W m 248 2 3 → W m 248 1 3 → W m 248 1 4 → False :=
  fun a0 a1 a2 a3 => G2 248 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c745 : E m 1 3 5 → ¬ W m 248 2 3 → W m 248 1 3 → W m 248 1 5 → False :=
  fun a0 a1 a2 a3 => G2 248 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c746 : E m 1 5 6 → W m 248 2 5 → ¬ W m 248 1 5 → False :=
  fun a0 a1 a2 => G0 248 1 5 6 lt56 lt69 a0 a1 a2

theorem c747 : W m 248 2 3 → ¬ W m 248 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → ¬ E m 2 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b37 (t := 2) (drops (r := 248) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c748 : ¬ W m 248 2 5 → W m 248 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b6 (t := 2) (rises (r := 248) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c749 : E m 3 4 5 → ¬ W m 248 3 5 → False :=
  fun a0 a1 => G1 248 3 4 5 lt45 lt59 a0 (f50 h) a1

theorem c750 : W m 248 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → ¬ E m 3 3 6 → ¬ E m 3 3 7 → ¬ E m 3 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b37 (t := 3) (drops (r := 248) (i := 3) (b := 8) (by decide) (by decide) a0 (f51 h)) a1 a2 a3 a4 a5

theorem c751 : E m 0 2 6 → W m 442 1 6 → False :=
  fun a0 a1 => G5 442 0 2 6 lt26 lt69 a0 a1 bitZero bitZero

theorem c752 : E m 0 4 6 → W m 442 1 4 → False :=
  fun a0 a1 => G1 442 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c753 : E m 0 5 6 → W m 442 1 5 → False :=
  fun a0 a1 => G1 442 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c754 : W m 442 1 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b18 (t := 0) (rises (r := 442) (i := 2) (b := 1) (by decide) (by decide) bitZero a0) a1

theorem c755 : E m 1 2 4 → W m 442 2 4 → ¬ W m 442 1 2 → ¬ W m 442 1 4 → False :=
  fun a0 a1 a2 a3 => G5 442 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c756 : E m 1 2 5 → W m 442 2 5 → ¬ W m 442 1 2 → ¬ W m 442 1 5 → False :=
  fun a0 a1 a2 a3 => G5 442 1 2 5 lt25 lt59 a0 a1 a2 a3

theorem c757 : E m 1 4 6 → W m 442 2 4 → ¬ W m 442 1 6 → False :=
  fun a0 a1 a2 => G1 442 1 4 6 lt46 lt69 a0 a1 a2

theorem c758 : E m 1 5 6 → W m 442 2 5 → ¬ W m 442 1 6 → False :=
  fun a0 a1 a2 => G1 442 1 5 6 lt56 lt69 a0 a1 a2

theorem c759 : E m 2 4 5 → W m 442 3 4 → ¬ W m 442 2 4 → False :=
  fun a0 a1 a2 => G0 442 2 4 5 lt45 lt59 a0 a1 a2

theorem c760 : E m 2 4 5 → W m 442 3 4 → ¬ W m 442 2 5 → False :=
  fun a0 a1 a2 => G1 442 2 4 5 lt45 lt59 a0 a1 a2

theorem c761 : E m 2 4 6 → W m 442 3 4 → ¬ W m 442 2 4 → False :=
  fun a0 a1 a2 => G0 442 2 4 6 lt46 lt69 a0 a1 a2

theorem c762 : E m 2 5 6 → W m 442 3 5 → ¬ W m 442 2 5 → False :=
  fun a0 a1 a2 => G0 442 2 5 6 lt56 lt69 a0 a1 a2

theorem c763 : ¬ W m 442 2 4 → W m 442 3 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b21 (t := 2) (rises (r := 442) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c764 : E m 3 3 4 → ¬ W m 442 3 4 → False :=
  fun a0 a1 => G1 442 3 3 4 lt34 lt49 a0 (f52 h) a1

theorem c765 : E m 3 4 5 → ¬ W m 442 3 5 → False :=
  fun a0 a1 => G1 442 3 4 5 lt45 lt59 a0 (f53 h) a1

theorem c766 : E m 0 1 2 → ¬ W m 418 1 2 → False :=
  fun a0 a1 => G3 418 0 1 2 lt12 lt29 a0 a1 rfl

theorem c767 : E m 0 2 6 → W m 418 1 6 → False :=
  fun a0 a1 => G5 418 0 2 6 lt26 lt69 a0 a1 bitZero bitZero

theorem c768 : E m 0 3 4 → W m 418 1 3 → False :=
  fun a0 a1 => G0 418 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c769 : E m 0 3 4 → W m 418 1 4 → False :=
  fun a0 a1 => G5 418 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c770 : ¬ W m 418 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b2 (t := 0) (drops (r := 418) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c771 : W m 418 1 6 → ¬ E m 0 1 6 → ¬ E m 0 2 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b38 (t := 0) (rises (r := 418) (i := 6) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c772 : E m 1 2 3 → ¬ W m 418 2 3 → W m 418 1 2 → False :=
  fun a0 a1 a2 => G3 418 1 2 3 lt23 lt39 a0 a1 a2

theorem c773 : E m 1 2 4 → ¬ W m 418 2 4 → W m 418 1 2 → False :=
  fun a0 a1 a2 => G3 418 1 2 4 lt24 lt49 a0 a1 a2

theorem c774 : E m 1 3 6 → W m 418 2 6 → ¬ W m 418 1 3 → ¬ W m 418 1 6 → False :=
  fun a0 a1 a2 a3 => G5 418 1 3 6 lt36 lt69 a0 a1 a2 a3

theorem c775 : E m 1 4 5 → W m 418 2 4 → ¬ W m 418 1 4 → False :=
  fun a0 a1 a2 => G0 418 1 4 5 lt45 lt59 a0 a1 a2

theorem c776 : W m 418 1 5 → ¬ W m 418 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b2 (t := 1) (drops (r := 418) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c777 : E m 2 3 5 → ¬ W m 418 3 3 → W m 418 2 3 → W m 418 2 5 → False :=
  fun a0 a1 a2 a3 => G2 418 2 3 5 lt35 lt59 a0 a1 a2 a3

theorem c778 : E m 2 4 5 → ¬ W m 418 3 4 → W m 418 2 4 → W m 418 2 5 → False :=
  fun a0 a1 a2 a3 => G2 418 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c779 : E m 2 4 6 → W m 418 3 6 → ¬ W m 418 2 4 → ¬ W m 418 2 6 → False :=
  fun a0 a1 a2 a3 => G5 418 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c780 : E m 3 3 4 → W m 418 3 3 → False :=
  fun a0 a1 => G3 418 3 3 4 lt34 lt49 a0 (f54 h) a1

theorem c781 : E m 3 5 6 → ¬ W m 418 3 6 → False :=
  fun a0 a1 => G1 418 3 5 6 lt56 lt69 a0 (f55 h) a1

theorem c782 : W m 418 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b14 (t := 3) (drops (r := 418) (i := 4) (b := 6) (by decide) (by decide) a0 (f54 h)) a1 a2

theorem c783 : E m 0 3 4 → ¬ W m 200 1 4 → False :=
  fun a0 a1 => G3 200 0 3 4 lt34 lt49 a0 a1 rfl

theorem c784 : E m 0 3 6 → ¬ W m 200 1 3 → False :=
  fun a0 a1 => G2 200 0 3 6 lt36 lt69 a0 a1 rfl rfl

theorem c785 : E m 0 3 6 → ¬ W m 200 1 6 → False :=
  fun a0 a1 => G3 200 0 3 6 lt36 lt69 a0 a1 rfl

theorem c786 : E m 0 3 7 → ¬ W m 200 1 3 → False :=
  fun a0 a1 => G2 200 0 3 7 lt37 lt79 a0 a1 rfl rfl

theorem c787 : ¬ W m 200 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → ¬ E m 0 3 7 → ¬ E m 0 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b37 (t := 0) (drops (r := 200) (i := 3) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c788 : ¬ W m 200 1 6 → ¬ E m 0 6 7 → ¬ E m 0 6 8 → False :=
  fun a0 a1 a2 => b13 (t := 0) (drops (r := 200) (i := 6) (b := 8) (by decide) (by decide) rfl a0) a1 a2

theorem c789 : E m 1 3 4 → ¬ W m 200 2 4 → W m 200 1 3 → False :=
  fun a0 a1 a2 => G3 200 1 3 4 lt34 lt49 a0 a1 a2

theorem c790 : E m 1 3 5 → ¬ W m 200 2 5 → W m 200 1 3 → False :=
  fun a0 a1 a2 => G3 200 1 3 5 lt35 lt59 a0 a1 a2

theorem c791 : E m 1 3 6 → ¬ W m 200 2 3 → W m 200 1 3 → W m 200 1 6 → False :=
  fun a0 a1 a2 a3 => G2 200 1 3 6 lt36 lt69 a0 a1 a2 a3

theorem c792 : E m 1 4 6 → ¬ W m 200 2 4 → W m 200 1 4 → W m 200 1 6 → False :=
  fun a0 a1 a2 a3 => G2 200 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c793 : W m 200 1 3 → ¬ W m 200 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → ¬ E m 1 3 7 → ¬ E m 1 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b37 (t := 1) (drops (r := 200) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c794 : W m 200 1 6 → ¬ W m 200 2 6 → ¬ E m 1 6 7 → ¬ E m 1 6 8 → False :=
  fun a0 a1 a2 a3 => b13 (t := 1) (drops (r := 200) (i := 6) (b := 8) (by decide) (by decide) a0 a1) a2 a3

theorem c795 : E m 2 3 4 → ¬ W m 200 3 4 → W m 200 2 3 → False :=
  fun a0 a1 a2 => G3 200 2 3 4 lt34 lt49 a0 a1 a2

theorem c796 : E m 2 5 6 → ¬ W m 200 3 5 → W m 200 2 5 → W m 200 2 6 → False :=
  fun a0 a1 a2 a3 => G2 200 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c797 : W m 200 2 4 → ¬ W m 200 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → ¬ E m 2 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b31 (t := 2) (drops (r := 200) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c798 : E m 3 4 5 → W m 200 3 4 → False :=
  fun a0 a1 => G3 200 3 4 5 lt45 lt59 a0 (f56 h) a1

theorem c799 : E m 3 4 5 → W m 200 3 5 → False :=
  fun a0 a1 => G4 200 3 4 5 lt45 lt59 a0 (f56 h) a1

theorem c800 : E m 0 3 5 → ¬ W m 40 1 3 → False :=
  fun a0 a1 => G2 40 0 3 5 lt35 lt59 a0 a1 rfl rfl

theorem c801 : ¬ W m 40 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → ¬ E m 0 3 7 → ¬ E m 0 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b37 (t := 0) (drops (r := 40) (i := 3) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c802 : E m 1 3 4 → ¬ W m 40 2 4 → W m 40 1 3 → False :=
  fun a0 a1 a2 => G3 40 1 3 4 lt34 lt49 a0 a1 a2

theorem c803 : E m 1 3 6 → ¬ W m 40 2 6 → W m 40 1 3 → False :=
  fun a0 a1 a2 => G3 40 1 3 6 lt36 lt69 a0 a1 a2

theorem c804 : E m 2 4 6 → ¬ W m 40 3 6 → W m 40 2 4 → False :=
  fun a0 a1 a2 => G3 40 2 4 6 lt46 lt69 a0 a1 a2

theorem c805 : E m 2 4 6 → ¬ W m 40 3 6 → W m 40 2 6 → False :=
  fun a0 a1 a2 => G4 40 2 4 6 lt46 lt69 a0 a1 a2

theorem c806 : E m 3 5 6 → W m 40 3 6 → False :=
  fun a0 a1 => G4 40 3 5 6 lt56 lt69 a0 (f57 h) a1

theorem c807 : E m 0 3 4 → W m 430 1 3 → False :=
  fun a0 a1 => G1 430 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c808 : E m 0 3 6 → W m 430 1 3 → False :=
  fun a0 a1 => G1 430 0 3 6 lt36 lt69 a0 a1 bitZero

theorem c809 : E m 0 4 6 → W m 430 1 6 → False :=
  fun a0 a1 => G5 430 0 4 6 lt46 lt69 a0 a1 bitZero bitZero

theorem c810 : E m 0 5 6 → W m 430 1 5 → False :=
  fun a0 a1 => G1 430 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c811 : W m 430 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b21 (t := 0) (rises (r := 430) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c812 : W m 430 1 6 → ¬ E m 0 1 6 → ¬ E m 0 2 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b38 (t := 0) (rises (r := 430) (i := 6) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c813 : E m 1 2 4 → W m 430 2 2 → ¬ W m 430 1 4 → False :=
  fun a0 a1 a2 => G1 430 1 2 4 lt24 lt49 a0 a1 a2

theorem c814 : E m 1 2 5 → W m 430 2 2 → ¬ W m 430 1 5 → False :=
  fun a0 a1 a2 => G1 430 1 2 5 lt25 lt59 a0 a1 a2

theorem c815 : E m 1 3 4 → W m 430 2 3 → ¬ W m 430 1 4 → False :=
  fun a0 a1 a2 => G1 430 1 3 4 lt34 lt49 a0 a1 a2

theorem c816 : E m 1 3 4 → W m 430 2 4 → ¬ W m 430 1 3 → ¬ W m 430 1 4 → False :=
  fun a0 a1 a2 a3 => G5 430 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c817 : E m 1 3 5 → W m 430 2 3 → ¬ W m 430 1 3 → False :=
  fun a0 a1 a2 => G0 430 1 3 5 lt35 lt59 a0 a1 a2

theorem c818 : E m 1 3 5 → W m 430 2 3 → ¬ W m 430 1 5 → False :=
  fun a0 a1 a2 => G1 430 1 3 5 lt35 lt59 a0 a1 a2

theorem c819 : E m 1 3 6 → W m 430 2 3 → ¬ W m 430 1 6 → False :=
  fun a0 a1 a2 => G1 430 1 3 6 lt36 lt69 a0 a1 a2

theorem c820 : E m 1 4 6 → W m 430 2 6 → ¬ W m 430 1 4 → ¬ W m 430 1 6 → False :=
  fun a0 a1 a2 a3 => G5 430 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c821 : E m 1 5 6 → W m 430 2 5 → ¬ W m 430 1 6 → False :=
  fun a0 a1 a2 => G1 430 1 5 6 lt56 lt69 a0 a1 a2

theorem c822 : ¬ W m 430 1 3 → W m 430 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b19 (t := 1) (rises (r := 430) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c823 : E m 2 2 3 → W m 430 3 3 → ¬ W m 430 2 2 → ¬ W m 430 2 3 → False :=
  fun a0 a1 a2 a3 => G5 430 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c824 : E m 2 3 4 → W m 430 3 3 → ¬ W m 430 2 3 → False :=
  fun a0 a1 a2 => G0 430 2 3 4 lt34 lt49 a0 a1 a2

theorem c825 : E m 2 3 5 → W m 430 3 3 → ¬ W m 430 2 5 → False :=
  fun a0 a1 a2 => G1 430 2 3 5 lt35 lt59 a0 a1 a2

theorem c826 : E m 2 3 6 → W m 430 3 3 → ¬ W m 430 2 3 → False :=
  fun a0 a1 a2 => G0 430 2 3 6 lt36 lt69 a0 a1 a2

theorem c827 : E m 2 3 6 → W m 430 3 3 → ¬ W m 430 2 6 → False :=
  fun a0 a1 a2 => G1 430 2 3 6 lt36 lt69 a0 a1 a2

theorem c828 : E m 2 4 5 → W m 430 3 4 → ¬ W m 430 2 4 → False :=
  fun a0 a1 a2 => G0 430 2 4 5 lt45 lt59 a0 a1 a2

theorem c829 : E m 2 4 5 → W m 430 3 4 → ¬ W m 430 2 5 → False :=
  fun a0 a1 a2 => G1 430 2 4 5 lt45 lt59 a0 a1 a2

theorem c830 : E m 2 5 6 → W m 430 3 5 → ¬ W m 430 2 5 → False :=
  fun a0 a1 a2 => G0 430 2 5 6 lt56 lt69 a0 a1 a2

theorem c831 : E m 3 3 4 → ¬ W m 430 3 3 → False :=
  fun a0 a1 => G0 430 3 3 4 lt34 lt49 a0 (f58 h) a1

theorem c832 : E m 3 3 4 → ¬ W m 430 3 4 → False :=
  fun a0 a1 => G1 430 3 3 4 lt34 lt49 a0 (f58 h) a1

theorem c833 : E m 3 3 5 → ¬ W m 430 3 3 → False :=
  fun a0 a1 => G0 430 3 3 5 lt35 lt59 a0 (f58 h) a1

theorem c834 : E m 3 3 5 → ¬ W m 430 3 5 → False :=
  fun a0 a1 => G1 430 3 3 5 lt35 lt59 a0 (f58 h) a1

theorem c835 : E m 0 1 2 → ¬ W m 386 1 2 → False :=
  fun a0 a1 => G3 386 0 1 2 lt12 lt29 a0 a1 rfl

theorem c836 : E m 0 1 4 → ¬ W m 386 1 4 → False :=
  fun a0 a1 => G3 386 0 1 4 lt14 lt49 a0 a1 rfl

theorem c837 : E m 1 2 4 → ¬ W m 386 2 4 → W m 386 1 2 → False :=
  fun a0 a1 a2 => G3 386 1 2 4 lt24 lt49 a0 a1 a2

theorem c838 : W m 386 1 4 → ¬ W m 386 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b14 (t := 1) (drops (r := 386) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c839 : E m 2 4 5 → ¬ W m 386 3 5 → W m 386 2 4 → False :=
  fun a0 a1 a2 => G3 386 2 4 5 lt45 lt59 a0 a1 a2

theorem c840 : W m 386 2 4 → ¬ W m 386 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b14 (t := 2) (drops (r := 386) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c841 : E m 3 4 5 → W m 386 3 4 → False :=
  fun a0 a1 => G3 386 3 4 5 lt45 lt59 a0 (f59 h) a1

theorem c842 : W m 386 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b2 (t := 3) (drops (r := 386) (i := 5) (b := 6) (by decide) (by decide) a0 (f59 h)) a1

theorem c843 : E m 0 3 6 → W m 184 1 3 → False :=
  fun a0 a1 => G1 184 0 3 6 lt36 lt69 a0 a1 bitZero

theorem c844 : E m 0 5 8 → W m 184 1 5 → False :=
  fun a0 a1 => G1 184 0 5 8 lt58 lt89 a0 a1 bitZero

theorem c845 : E m 1 3 5 → W m 184 2 5 → ¬ W m 184 1 3 → ¬ W m 184 1 5 → False :=
  fun a0 a1 a2 a3 => G5 184 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c846 : ¬ W m 184 2 5 → W m 184 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b6 (t := 2) (rises (r := 184) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c847 : ¬ W m 184 3 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 => b6 (t := 3) (rises (r := 184) (i := 5) (b := 3) (by decide) (by decide) a0 (f60 h)) a1 a2

theorem c848 : E m 0 2 6 → W m 426 1 6 → False :=
  fun a0 a1 => G5 426 0 2 6 lt26 lt69 a0 a1 bitZero bitZero

theorem c849 : E m 0 4 6 → W m 426 1 4 → False :=
  fun a0 a1 => G0 426 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c850 : E m 0 4 6 → W m 426 1 6 → False :=
  fun a0 a1 => G5 426 0 4 6 lt46 lt69 a0 a1 bitZero bitZero

theorem c851 : W m 426 1 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b18 (t := 0) (rises (r := 426) (i := 2) (b := 1) (by decide) (by decide) bitZero a0) a1

theorem c852 : W m 426 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b21 (t := 0) (rises (r := 426) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c853 : E m 1 2 4 → W m 426 2 4 → ¬ W m 426 1 2 → ¬ W m 426 1 4 → False :=
  fun a0 a1 a2 a3 => G5 426 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c854 : E m 1 2 6 → W m 426 2 6 → ¬ W m 426 1 2 → ¬ W m 426 1 6 → False :=
  fun a0 a1 a2 a3 => G5 426 1 2 6 lt26 lt69 a0 a1 a2 a3

theorem c855 : E m 1 3 6 → W m 426 2 3 → ¬ W m 426 1 6 → False :=
  fun a0 a1 a2 => G1 426 1 3 6 lt36 lt69 a0 a1 a2

theorem c856 : E m 1 4 6 → W m 426 2 6 → ¬ W m 426 1 4 → ¬ W m 426 1 6 → False :=
  fun a0 a1 a2 a3 => G5 426 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c857 : E m 2 3 4 → W m 426 3 4 → ¬ W m 426 2 3 → ¬ W m 426 2 4 → False :=
  fun a0 a1 a2 a3 => G5 426 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c858 : E m 2 5 6 → W m 426 3 5 → ¬ W m 426 2 6 → False :=
  fun a0 a1 a2 => G1 426 2 5 6 lt56 lt69 a0 a1 a2

theorem c859 : E m 3 4 5 → ¬ W m 426 3 4 → False :=
  fun a0 a1 => G0 426 3 4 5 lt45 lt59 a0 (f61 h) a1

theorem c860 : E m 3 4 5 → ¬ W m 426 3 5 → False :=
  fun a0 a1 => G1 426 3 4 5 lt45 lt59 a0 (f61 h) a1

theorem c861 : E m 0 3 4 → ¬ W m 56 1 3 → False :=
  fun a0 a1 => G2 56 0 3 4 lt34 lt49 a0 a1 rfl rfl

theorem c862 : E m 0 3 5 → ¬ W m 56 1 3 → False :=
  fun a0 a1 => G2 56 0 3 5 lt35 lt59 a0 a1 rfl rfl

theorem c863 : E m 0 4 6 → ¬ W m 56 1 6 → False :=
  fun a0 a1 => G3 56 0 4 6 lt46 lt69 a0 a1 rfl

theorem c864 : E m 0 5 6 → W m 56 1 5 → False :=
  fun a0 a1 => G1 56 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c865 : E m 0 5 6 → ¬ W m 56 1 6 → False :=
  fun a0 a1 => G3 56 0 5 6 lt56 lt69 a0 a1 rfl

theorem c866 : ¬ W m 56 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → ¬ E m 0 3 7 → ¬ E m 0 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b37 (t := 0) (drops (r := 56) (i := 3) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c867 : ¬ W m 56 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → ¬ E m 0 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b31 (t := 0) (drops (r := 56) (i := 4) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c868 : ¬ W m 56 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → ¬ E m 0 5 8 → False :=
  fun a0 a1 a2 a3 => b25 (t := 0) (drops (r := 56) (i := 5) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c869 : E m 1 3 4 → ¬ W m 56 2 3 → W m 56 1 3 → W m 56 1 4 → False :=
  fun a0 a1 a2 a3 => G2 56 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c870 : E m 1 3 4 → ¬ W m 56 2 4 → W m 56 1 3 → False :=
  fun a0 a1 a2 => G3 56 1 3 4 lt34 lt49 a0 a1 a2

theorem c871 : E m 1 3 6 → ¬ W m 56 2 3 → W m 56 1 3 → W m 56 1 6 → False :=
  fun a0 a1 a2 a3 => G2 56 1 3 6 lt36 lt69 a0 a1 a2 a3

theorem c872 : E m 1 4 5 → W m 56 2 4 → ¬ W m 56 1 5 → False :=
  fun a0 a1 a2 => G1 56 1 4 5 lt45 lt59 a0 a1 a2

theorem c873 : E m 1 5 6 → ¬ W m 56 2 5 → W m 56 1 5 → W m 56 1 6 → False :=
  fun a0 a1 a2 a3 => G2 56 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c874 : W m 56 1 3 → ¬ W m 56 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → ¬ E m 1 3 7 → ¬ E m 1 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b37 (t := 1) (drops (r := 56) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c875 : E m 2 3 4 → ¬ W m 56 3 4 → W m 56 2 3 → False :=
  fun a0 a1 a2 => G3 56 2 3 4 lt34 lt49 a0 a1 a2

theorem c876 : E m 2 3 5 → ¬ W m 56 3 5 → W m 56 2 3 → False :=
  fun a0 a1 a2 => G3 56 2 3 5 lt35 lt59 a0 a1 a2

theorem c877 : W m 56 2 5 → ¬ W m 56 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → ¬ E m 2 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b25 (t := 2) (drops (r := 56) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c878 : E m 3 4 5 → W m 56 3 4 → False :=
  fun a0 a1 => G3 56 3 4 5 lt45 lt59 a0 (f62 h) a1

theorem c879 : E m 3 4 5 → W m 56 3 5 → False :=
  fun a0 a1 => G4 56 3 4 5 lt45 lt59 a0 (f62 h) a1

theorem c880 : E m 0 5 6 → W m 440 2 4 → W m 432 2 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c251 h a0 ·)
    have u1 := (c372 h a0 ·)
    have u2 := yes (c260 h u0 a2 ·)
    exact c380 h u2 a1 u1

theorem c881 : ¬ E m 0 5 6 → W m 424 2 5 → W m 432 2 5 → ¬ W m 416 2 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c191 h · a0)
    have u1 := yes (c194 h u0 a3 ·)
    have u2 := yes (c256 h u1 a2 ·)
    have u3 := yes (c309 h u1 a1 ·)
    have u4 := yes (c254 h u2 · a0)
    exact c298 h u4 u3

theorem c882 : ¬ E m 0 3 4 → ¬ W m 488 2 3 → ¬ W m 200 2 4 → ¬ W m 296 2 4 → ¬ W m 392 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c184 h · a0)
    have u1 := yes (c187 h u0 a1 ·)
    have u2 := (c361 h u1 a4 ·)
    have u3 := (c597 h u1 a3 ·)
    have u4 := (c789 h u1 a2 ·)
    have u5 := (c594 h · u3)
    have u6 := (c784 h · u4)
    exact c360 h u2 a0 u5 u6

theorem c883 : ¬ E m 0 3 4 → ¬ W m 488 2 3 → ¬ W m 456 2 4 → ¬ W m 56 2 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c184 h · a0)
    have u1 := yes (c187 h u0 a1 ·)
    have u2 := (c870 h u1 a3 ·)
    have u3 := (c208 h u1 a2 ·)
    have u4 := (c862 h · u2)
    exact c204 h u3 a0 u4

theorem c884 : ¬ E m 2 3 4 → ¬ W m 424 2 4 → ¬ W m 456 2 4 → W m 432 2 5 → ¬ W m 56 2 4 → ¬ E m 3 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c415 h · a5)
    have u1 := (c189 h · a5)
    have u2 := (c188 h · u1 a0)
    have u3 := yes (c405 h · u0 a0)
    have u4 := (c880 h · u3 a3)
    have u5 := yes (c301 h · u4)
    have u6 := yes (c883 h · u2 a2 a4)
    have u7 := yes (c203 h u6 ·)
    have u8 := yes (c296 h u6 ·)
    have u9 := yes (c211 h u7 a2 ·)
    exact c305 h u9 a1 u8 u5

theorem c885 : W m 424 2 5 → ¬ W m 424 1 4 → W m 432 2 5 → ¬ W m 416 2 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c881 h · a0 a2 a3)
    have u1 := (c251 h u0 ·)
    have u2 := (c299 h u0 ·)
    have u3 := yes (c260 h u1 a2 ·)
    exact c306 h u3 a0 a1 u2

theorem c886 : ¬ E m 2 4 5 → ¬ E m 2 3 5 → ¬ W m 416 2 5 → ¬ W m 424 1 4 → W m 424 3 5 → W m 432 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c265 h · a5 a0)
    have u1 := yes (c317 h · a4 a1 a0)
    exact c885 h u1 a3 u0 a2

theorem c887 : ¬ E m 1 5 6 → ¬ W m 432 1 6 → ¬ W m 416 1 6 → ¬ E m 1 4 6 → W m 432 3 5 → W m 416 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c196 h a2 · a0)
    have u1 := (c261 h a1 · a3 a0)
    have u2 := yes (c199 h u0 a5 ·)
    exact c263 h u2 a4 u1

theorem c888 : E m 0 5 6 → W m 432 2 5 → W m 440 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c251 h a0 ·)
    have u1 := (c449 h a0 ·)
    have u2 := (c710 h a0 ·)
    have u3 := (c880 h a0 · a1)
    have u4 := yes (c260 h u0 a1 ·)
    have u5 := yes (c405 h u3 a2 ·)
    have u6 := (c458 h u4 · u1)
    have u7 := (c719 h u4 · u2)
    have u8 := (c467 h u5 · u6)
    have u9 := (c726 h u5 · u7)
    have u10 := yes (c481 h u8 ·)
    exact c730 h u10 u9

theorem c889 : ¬ E m 0 4 6 → ¬ E m 0 3 6 → W m 440 2 4 → W m 432 2 5 → ¬ E m 0 5 6 → W m 432 3 5 → W m 416 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c192 h · a4)
    have u1 := (c254 h · a0 a4)
    have u2 := (c376 h · a1 a0 a4)
    have u3 := (c256 h · a3 u1)
    have u4 := (c383 h · a2 u2)
    exact c887 h u3 u1 u0 u4 a5 a6

theorem c890 : E m 2 4 5 → W m 432 2 5 → ¬ E m 0 5 6 → W m 430 3 4 → ¬ W m 416 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c191 h · a2)
    have u1 := (c149 h a0 ·)
    have u2 := yes (c829 h a0 a3 ·)
    have u3 := (c198 h · a4 u1)
    have u4 := yes (c194 h u0 u3 ·)
    have u5 := yes (c256 h u4 a1 ·)
    have u6 := yes (c821 h u4 u2 ·)
    have u7 := yes (c254 h u5 · a2)
    exact c809 h u7 u6

theorem c891 : E m 1 5 6 → ¬ W m 430 1 6 → ¬ W m 424 1 4 → ¬ E m 2 4 5 → ¬ W m 440 3 4 → ¬ W m 416 1 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c411 h · a4)
    have u1 := yes (c415 h a4 ·)
    have u2 := (c165 h u1 ·)
    have u3 := yes (c322 h · u2 u0)
    have u4 := yes (c831 h u1 ·)
    have u5 := yes (c270 h · u0)
    have u6 := (c193 h a0 · a5)
    have u7 := (c821 h a0 · a1)
    have u8 := yes (c886 h a3 · u6 a2 u3 u5)
    exact c825 h u8 u4 u7

theorem c892 : E m 0 4 6 → ¬ E m 1 4 5 → ¬ E m 2 4 5 → W m 416 3 6 → ¬ W m 440 3 4 → ¬ E m 2 3 4 → ¬ W m 416 1 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c411 h · a4)
    have u1 := (c221 h · u0)
    have u2 := (c216 h · u1 a2)
    have u3 := (c211 h · u2 a1)
    have u4 := (c203 h · u3)
    have u5 := (c300 h · u4)
    have u6 := yes (c415 h a4 ·)
    have u7 := (c165 h u6 ·)
    have u8 := yes (c322 h · u7 u0)
    have u9 := yes (c222 h · u7 u0)
    have u10 := yes (c665 h u6 ·)
    have u11 := (c508 h u6 ·)
    have u12 := (c36 h · a0)
    have u13 := (c298 h a0 ·)
    have u14 := yes (c496 h a0 ·)
    have u15 := (c809 h a0 ·)
    have u16 := (c891 h · u15 u5 a2 a4 a6)
    have u17 := (c196 h a6 · u16)
    have u18 := yes (c199 h u17 a3 ·)
    have u19 := (c148 h · u18)
    have u20 := (c151 h · u18)
    have u21 := yes (c316 h u18 u8 ·)
    have u22 := yes (c217 h · u9 u19 a2)
    have u23 := (c308 h · u21 u5 u13)
    have u24 := yes (c311 h u13 u21 · u23 u16)
    have u25 := (c63 h · u24)
    have u26 := (c66 h · u24)
    have u27 := (c71 h · u24)
    have u28 := (c76 h · u24)
    have u29 := yes (c212 h · u22 u28 a1)
    have u30 := yes (c206 h u29 · u12)
    have u31 := yes (c493 h u30 ·)
    have u32 := (c651 h u30 ·)
    have u33 := yes (c500 h u24 · u31 u14)
    have u34 := (c658 h u32 · u25 u26 u27)
    have u35 := yes (c506 h u33 u11 a5 u19 u20 ·)
    have u36 := (c113 h · u35)
    have u37 := (c118 h · u35)
    have u38 := (c123 h · u35)
    exact c663 h u34 u10 u36 u37 u38

theorem c893 : ¬ E m 1 4 5 → ¬ E m 3 5 6 → W m 432 2 5 → ¬ W m 440 3 4 → ¬ E m 2 3 4 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c411 h · a3)
    have u1 := (c221 h · u0)
    have u2 := yes (c415 h a3 ·)
    have u3 := yes (c832 h u2 ·)
    have u4 := (c200 h · a1)
    have u5 := (c890 h · a2 a5 u3 u4)
    have u6 := (c216 h · u1 u5)
    have u7 := yes (c201 h · a1)
    have u8 := yes (c408 h u2 · a3)
    have u9 := yes (c404 h · u8)
    have u10 := yes (c387 h · u9)
    have u11 := (c369 h · u10)
    have u12 := (c165 h u2 ·)
    have u13 := yes (c322 h · u12 u0)
    have u14 := yes (c270 h · u0)
    have u15 := (c192 h · a5)
    have u16 := (c211 h · u6 a0)
    have u17 := (c203 h · u16)
    have u18 := (c300 h · u17)
    have u19 := (c892 h · a0 u5 u7 a3 a4 u15)
    have u20 := (c254 h · u19 a5)
    have u21 := (c302 h · u11 u19 a5)
    have u22 := (c256 h · a2 u20)
    have u23 := (c196 h u15 · u22)
    have u24 := yes (c887 h u22 u20 u15 · u14 u7)
    have u25 := yes (c199 h u23 u7 ·)
    have u26 := (c308 h u24 · u18 u21)
    exact c316 h u25 u13 u26

theorem c894 : ¬ E m 3 5 6 → W m 432 2 5 → ¬ W m 440 2 4 → ¬ E m 2 3 4 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c405 h a2 · a3)
    have u1 := yes (c415 h u0 ·)
    have u2 := (c172 h u1 ·)
    have u3 := (c411 h · u0)
    have u4 := (c413 h · u0)
    have u5 := (c171 h u1 ·)
    have u6 := (c492 h · u3 u4 u5 u2)
    have u7 := (c165 h u1 ·)
    have u8 := yes (c638 h · u7 u3)
    have u9 := yes (c512 h · u7 u3)
    have u10 := yes (c832 h u1 ·)
    have u11 := yes (c477 h u1 ·)
    have u12 := yes (c270 h · u3)
    have u13 := yes (c375 h · a4)
    have u14 := (c192 h · a4)
    have u15 := (c200 h · a0)
    have u16 := yes (c201 h · a0)
    have u17 := (c890 h · a1 a4 u10 u15)
    have u18 := yes (c893 h · a0 a1 u0 a3 a4)
    have u19 := (c94 h u18 ·)
    have u20 := (c100 h u18 ·)
    have u21 := (c381 h u18 a2 · u13)
    have u22 := (c196 h u14 · u20)
    have u23 := yes (c887 h u20 · u14 u19 u12 u16)
    have u24 := (c367 h · u21)
    have u25 := yes (c199 h u22 u16 ·)
    have u26 := yes (c254 h u23 · a4)
    have u27 := (c625 h · u24)
    have u28 := (c154 h · u25)
    have u29 := yes (c504 h u25 u9 ·)
    have u30 := yes (c633 h u25 u8 ·)
    have u31 := (c448 h u26 ·)
    have u32 := yes (c482 h u26 ·)
    have u33 := (c495 h u26 ·)
    have u34 := yes (c501 h u18 u29 u33 ·)
    have u35 := yes (c630 h u18 u30 u27 ·)
    have u36 := (c457 h u18 · u31)
    have u37 := (c497 h · u34)
    have u38 := (c623 h · u35)
    have u39 := yes (c475 h u36 u11 · a3)
    have u40 := yes (c487 h · a4 u37 u38)
    have u41 := (c136 h u39 ·)
    have u42 := (c137 h u39 ·)
    have u43 := yes (c488 h u18 · u32 u40)
    exact c491 h u43 u6 u17 u28 u41 u42

theorem c895 : E m 1 4 5 → E m 0 4 6 → ¬ W m 440 2 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c35 h · a1)
    have u1 := (c27 h · a1)
    have u2 := (c31 h · a1)
    have u3 := (c342 h · u1 u2 u0)
    have u4 := (c22 h · a1)
    have u5 := (c517 h · u4 u1 u2 u0)
    have u6 := (c448 h a1 ·)
    have u7 := (c405 h a2 · a3)
    have u8 := yes (c415 h u7 ·)
    have u9 := yes (c408 h u8 · u7)
    have u10 := yes (c404 h · u9)
    have u11 := yes (c387 h · u10)
    have u12 := (c378 h · a2 u11)
    have u13 := yes (c477 h u8 ·)
    have u14 := (c77 h · a0)
    have u15 := (c81 h · a0)
    have u16 := (c86 h · a0)
    have u17 := (c457 h a0 · u6)
    have u18 := (c347 h u3 · u15 u16 u12)
    have u19 := (c521 h u5 · u14 u15 u16 u12)
    have u20 := yes (c475 h u17 u13 · a3)
    have u21 := (c350 h u20 · u18)
    have u22 := (c524 h u20 · u19)
    have u23 := yes (c354 h u21 ·)
    exact c525 h u23 u22

theorem c896 : E m 1 1 4 → ¬ E m 1 4 6 → ¬ W m 240 2 4 → ¬ E m 1 4 5 → W m 240 1 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c83 h a0 ·)
    have u1 := (c84 h a0 ·)
    exact c490 h a4 a2 a3 a1 u0 u1

theorem c897 : ¬ W m 444 2 4 → E m 0 4 6 → ¬ E m 2 4 5 → ¬ W m 440 2 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c895 h · a1 a3 a4)
    have u1 := (c35 h · a1)
    have u2 := (c22 h · a1)
    have u3 := (c27 h · a1)
    have u4 := (c31 h · a1)
    have u5 := (c517 h · u2 u3 u4 u1)
    have u6 := (c709 h a1 ·)
    have u7 := yes (c483 h a1 ·)
    have u8 := yes (c482 h a1 ·)
    have u9 := (c448 h a1 ·)
    have u10 := (c405 h a3 · a4)
    have u11 := yes (c415 h u10 ·)
    have u12 := yes (c408 h u11 · u10)
    have u13 := yes (c404 h · u12)
    have u14 := yes (c387 h · u13)
    have u15 := (c378 h · a3 u14)
    have u16 := (c172 h u11 ·)
    have u17 := (c411 h · u10)
    have u18 := (c413 h · u10)
    have u19 := (c171 h u11 ·)
    have u20 := (c492 h · u17 u18 u19 u16)
    have u21 := yes (c477 h u11 ·)
    have u22 := yes (c475 h a0 u21 · a4)
    have u23 := (c472 h · u21 a0)
    have u24 := (c136 h u22 ·)
    have u25 := (c137 h u22 ·)
    have u26 := yes (c465 h u22 u21 · a0)
    have u27 := (c491 h · u20 a2 u23 u24 u25)
    have u28 := (c451 h · u26 u9)
    have u29 := (c489 h · u27 u8 u7)
    have u30 := (c896 h · u29 u27 u0 u8)
    have u31 := (c722 h u6 · u30 u28 u15)
    have u32 := (c724 h u22 · u31)
    have u33 := yes (c731 h u32 ·)
    have u34 := yes (c525 h u33 ·)
    have u35 := yes (c524 h u22 u34 ·)
    have u36 := yes (c521 h u5 u35 · u30 u28 u15)
    have u37 := (c79 h u36 ·)
    have u38 := (c80 h u36 ·)
    exact c490 h u8 u27 u0 u29 u37 u38

theorem c898 : E m 0 4 6 → ¬ E m 2 4 5 → ¬ W m 440 2 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c405 h a2 · a3)
    have u1 := (c411 h · u0)
    have u2 := (c446 h · u1)
    have u3 := (c444 h · u2 a1)
    have u4 := yes (c415 h u0 ·)
    have u5 := yes (c408 h u4 · u0)
    have u6 := yes (c404 h · u5)
    have u7 := yes (c387 h · u6)
    have u8 := (c378 h · a2 u7)
    have u9 := (c172 h u4 ·)
    have u10 := (c413 h · u0)
    have u11 := (c171 h u4 ·)
    have u12 := (c492 h · u1 u10 u11 u9)
    have u13 := yes (c764 h u4 ·)
    have u14 := yes (c293 h u4 ·)
    have u15 := (c27 h · a0)
    have u16 := (c31 h · a0)
    have u17 := (c35 h · a0)
    have u18 := (c448 h a0 ·)
    have u19 := yes (c482 h a0 ·)
    have u20 := (c752 h a0 ·)
    have u21 := (c283 h · u15 u16 u17)
    have u22 := (c895 h · a0 a2 a3)
    have u23 := yes (c897 h · a0 a1 a2 a3)
    have u24 := yes (c463 h u18 u23 · u8)
    have u25 := (c459 h · u23 u18)
    have u26 := (c88 h u24 ·)
    have u27 := (c89 h u24 ·)
    have u28 := (c285 h u24 · u21)
    have u29 := (c441 h u24 u3 ·)
    have u30 := yes (c490 h u19 · u22 u25 u26 u27)
    have u31 := (c438 h · u29)
    have u32 := (c281 h · u31)
    have u33 := (c754 h · u31)
    have u34 := (c286 h u24 · u32 u21)
    have u35 := (c755 h u24 · u33 u20)
    have u36 := (c292 h · u14 u28 u34)
    have u37 := yes (c763 h u35 u13 · u36 a3)
    have u38 := (c761 h · u13 u35)
    have u39 := (c131 h u37 ·)
    have u40 := (c132 h u37 ·)
    exact c491 h u30 u12 a1 u38 u39 u40

theorem c899 : ¬ W m 440 1 4 → ¬ E m 0 4 6 → False :=
  by
    intro a0 a1
    have u0 := (c370 h · a0)
    exact c374 h a0 u0 a1

theorem c900 : ¬ E m 1 4 5 → ¬ E m 0 4 6 → ¬ W m 192 3 6 → ¬ W m 48 3 6 → W m 424 3 6 → ¬ W m 450 2 4 → ¬ W m 456 2 4 → ¬ E m 1 3 4 → ¬ E m 0 3 6 → W m 424 3 5 → W m 430 3 3 → ¬ W m 440 2 4 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    have u0 := yes (c899 h · a1)
    have u1 := (c302 h · a8 a1 a12)
    have u2 := (c211 h · a6 a0)
    have u3 := (c443 h · a5 a0)
    have u4 := (c203 h · u2)
    have u5 := (c440 h · u3)
    have u6 := (c300 h · u4)
    have u7 := (c310 h u6 · a7)
    have u8 := yes (c388 h u0 a11 a0 ·)
    have u9 := (c107 h u8 ·)
    have u10 := (c108 h u8 ·)
    have u11 := (c308 h u8 · u6 u1)
    have u12 := (c316 h · a9 u11)
    have u13 := (c315 h · a4 u7 u11)
    have u14 := yes (c318 h u11 a4 · u13 u12)
    have u15 := (c152 h u14 ·)
    have u16 := (c153 h u14 ·)
    have u17 := yes (c827 h u14 a10 ·)
    have u18 := (c551 h · a3 u15 u16)
    have u19 := (c248 h · a2 u15 u16)
    have u20 := (c546 h u8 u18 ·)
    have u21 := (c247 h · u19 u9 u10)
    have u22 := (c543 h · u20)
    have u23 := (c245 h · u21)
    have u24 := yes (c246 h u21 u23 ·)
    have u25 := (c46 h · u24)
    have u26 := (c48 h · u24)
    have u27 := (c55 h · u24)
    have u28 := (c812 h · u25 u26 a8 a1 a12)
    have u29 := yes (c545 h u20 u22 a1 · u27)
    have u30 := yes (c820 h u8 u17 · u28)
    have u31 := (c32 h · u29)
    exact c811 h u30 u5 u31 u4

theorem c901 : ¬ E m 2 4 5 → ¬ W m 440 2 4 → ¬ E m 2 3 4 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c405 h a1 · a2)
    have u1 := yes (c415 h u0 ·)
    have u2 := yes (c408 h u1 · u0)
    have u3 := yes (c404 h · u2)
    have u4 := yes (c387 h · u3)
    have u5 := (c378 h · a1 u4)
    have u6 := (c369 h · u4)
    have u7 := (c411 h · u0)
    have u8 := (c165 h u1 ·)
    have u9 := yes (c322 h · u8 u7)
    have u10 := yes (c831 h u1 ·)
    have u11 := (c446 h · u7)
    have u12 := yes (c270 h · u7)
    have u13 := (c221 h · u7)
    have u14 := yes (c375 h · a3)
    have u15 := (c216 h · u13 a0)
    have u16 := yes (c265 h · u12 a0)
    have u17 := (c444 h · u11 a0)
    have u18 := yes (c894 h · u16 a1 a2 a3)
    have u19 := (c181 h u18 ·)
    have u20 := (c182 h u18 ·)
    have u21 := yes (c321 h u18 ·)
    have u22 := (c554 h u18 ·)
    have u23 := (c249 h · u19 u20)
    have u24 := (c898 h · a0 a1 a2)
    have u25 := yes (c899 h · u24)
    have u26 := yes (c900 h · u24 u23 u22 u21 u17 u15 u5 u6 u9 u10 a1 a3)
    exact c381 h u26 a1 u25 u14

theorem c902 : ¬ E m 0 4 6 → W m 442 2 4 → W m 444 2 4 → ¬ E m 0 3 6 → ¬ W m 440 2 4 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c375 h · a5)
    have u1 := yes (c899 h · a0)
    have u2 := (c381 h · a4 u1 u0)
    have u3 := yes (c388 h u1 a4 u2 ·)
    have u4 := yes (c460 h u3 a2 ·)
    have u5 := yes (c757 h u3 a1 ·)
    have u6 := yes (c450 h u4 · a3 a0 a5)
    exact c751 h u6 u5

theorem c903 : ¬ W m 440 2 4 → ¬ E m 2 3 4 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c770 h · a2)
    have u1 := (c405 h a0 · a1)
    have u2 := (c411 h · u1)
    have u3 := (c413 h · u1)
    have u4 := yes (c415 h u1 ·)
    have u5 := yes (c408 h u4 · u1)
    have u6 := (c782 h · u2 u3)
    have u7 := yes (c477 h u4 ·)
    have u8 := yes (c764 h u4 ·)
    have u9 := yes (c832 h u4 ·)
    have u10 := yes (c404 h · u5)
    have u11 := yes (c387 h · u10)
    have u12 := (c369 h · u11)
    have u13 := (c378 h · a0 u11)
    have u14 := yes (c901 h · a0 a1 a2)
    have u15 := yes (c470 h u14 u7 ·)
    have u16 := yes (c759 h u14 u8 ·)
    have u17 := yes (c829 h u14 u9 ·)
    have u18 := yes (c902 h · u16 u15 u12 a0 a2)
    have u19 := (c448 h u18 ·)
    have u20 := (c752 h u18 ·)
    have u21 := (c809 h u18 ·)
    have u22 := yes (c463 h u19 u15 · u13)
    have u23 := (c821 h · u17 u21)
    have u24 := yes (c755 h u22 u16 · u20)
    have u25 := yes (c776 h u0 · u23)
    have u26 := yes (c754 h u24 ·)
    have u27 := (c778 h u14 u6 · u25)
    have u28 := yes (c766 h u26 ·)
    exact c773 h u22 u27 u28

theorem c904 : E m 2 2 3 → ¬ W m 494 2 3 → ¬ W m 495 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c349 h a0 · a1)
    have u1 := (c523 h a0 · a2)
    have u2 := yes (c354 h u0 ·)
    exact c525 h u2 u1

theorem c905 : E m 2 4 5 → ¬ E m 2 3 6 → W m 428 3 4 → ¬ E m 1 3 6 → ¬ E m 1 4 6 → ¬ W m 428 1 6 → ¬ W m 424 1 6 → ¬ W m 416 1 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c142 h a0 ·)
    have u1 := (c149 h a0 ·)
    have u2 := yes (c586 h a0 a2 ·)
    have u3 := (c579 h · u2 a5)
    have u4 := (c196 h a7 · u3)
    have u5 := (c311 h a6 · a3 a4 u3)
    have u6 := (c199 h u4 · u1)
    have u7 := (c318 h u5 · a1 u0 u1)
    have u8 := yes (c201 h u6 ·)
    exact c321 h u8 u7

theorem c906 : E m 0 4 6 → W m 440 2 4 → ¬ E m 2 3 4 → ¬ W m 416 1 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c22 h · a0)
    have u1 := (c27 h · a0)
    have u2 := (c31 h · a0)
    have u3 := (c35 h · a0)
    have u4 := (c49 h · a0)
    have u5 := (c298 h a0 ·)
    have u6 := (c371 h a0 ·)
    have u7 := (c448 h a0 ·)
    have u8 := (c572 h a0 ·)
    have u9 := (c675 h a0 ·)
    have u10 := (c709 h a0 ·)
    have u11 := yes (c738 h a0 ·)
    have u12 := (c231 h · u2 u3)
    have u13 := (c517 h · u0 u1 u2 u3)
    have u14 := (c342 h · u1 u2 u3)
    have u15 := yes (c389 h u6 a1 ·)
    have u16 := (c382 h · a1 u6)
    have u17 := (c453 h u15 · u7)
    have u18 := (c715 h u15 · u10)
    have u19 := (c233 h u15 · u12)
    have u20 := (c519 h u15 · u13)
    have u21 := (c344 h u15 · u14)
    have u22 := (c75 h u15 ·)
    have u23 := (c904 h · u21 u20)
    have u24 := (c239 h u19 · u23)
    have u25 := (c474 h u17 · u23)
    have u26 := (c241 h · u24)
    have u27 := yes (c244 h u24 ·)
    have u28 := (c478 h · u25)
    have u29 := (c479 h · u25)
    have u30 := (c158 h u27 ·)
    have u31 := (c163 h u27 ·)
    have u32 := (c164 h u27 ·)
    have u33 := yes (c353 h u27 ·)
    have u34 := yes (c730 h u27 ·)
    have u35 := yes (c593 h · u30 u26)
    have u36 := (c750 h · u26 u28 u29 u31 u32)
    have u37 := yes (c351 h u21 u33 · u23)
    have u38 := (c728 h · u34 u18)
    have u39 := (c118 h u37 ·)
    have u40 := (c119 h u37 ·)
    have u41 := (c522 h u37 · u20)
    have u42 := (c526 h · u41)
    have u43 := yes (c702 h · u42 u30 u26)
    have u44 := (c905 h · u38 u35 u22 u16 u8 u5 a3)
    have u45 := (c727 h · u34 u18)
    have u46 := (c747 h · u36 a2 u45 u38 u39 u40)
    have u47 := (c744 h u15 u46 · u11)
    have u48 := (c734 h · u47)
    have u49 := (c736 h · u47)
    have u50 := yes (c204 h · u3 u48)
    have u51 := yes (c360 h · u3 u48 u4)
    have u52 := yes (c742 h u47 u3 u48 u4 u49 ·)
    have u53 := yes (c208 h u15 · u50)
    have u54 := yes (c361 h u15 · u51)
    have u55 := (c15 h · u52)
    have u56 := (c17 h · u52)
    have u57 := yes (c216 h u53 · u44)
    have u58 := (c677 h · u55 u56)
    have u59 := yes (c221 h u57 ·)
    have u60 := (c681 h u15 · u58 u9)
    have u61 := (c365 h u59 ·)
    have u62 := (c695 h · u43 u60)
    exact c364 h u54 u61 u44 u62

theorem c907 : ¬ W m 495 1 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 0 3 6 → ¬ E m 3 3 4 → E m 1 3 4 → W m 440 1 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c513 h · a0)
    have u1 := (c514 h · a0)
    have u2 := (c516 h · a0)
    have u3 := (c519 h a5 · a0)
    have u4 := (c231 h · u1 u2)
    have u5 := (c342 h · u0 u1 u2)
    have u6 := (c233 h a5 · u4)
    have u7 := (c344 h a5 · u5)
    have u8 := (c904 h · u7 u3)
    have u9 := (c239 h u6 · u8)
    have u10 := yes (c244 h u9 ·)
    have u11 := (c161 h u10 ·)
    have u12 := (c162 h u10 ·)
    have u13 := (c414 h · a4 u11 u12)
    have u14 := (c403 h · u13 a7 a1 a2)
    have u15 := (c377 h a5 u14 · a6)
    have u16 := (c368 h · u15)
    exact c373 h u15 u2 u16 a3

theorem c908 : ¬ W m 446 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c706 h · a0)
    exact c711 h a0 a1 u0 a2

theorem c909 : ¬ W m 446 1 4 → ¬ E m 0 4 6 → False :=
  by
    intro a0 a1
    have u0 := (c708 h · a0)
    exact c712 h a0 u0 a1

theorem c910 : ¬ E m 2 3 5 → W m 458 2 3 → ¬ E m 3 3 4 → ¬ W m 456 2 5 → ¬ W m 456 3 3 → W m 458 2 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c539 h a1 · a6 a0)
    have u1 := yes (c542 h u0 a2 ·)
    have u2 := yes (c220 h u1 a4 ·)
    have u3 := (c540 h u1 u0 ·)
    have u4 := yes (c217 h a3 u2 a0 ·)
    exact c538 h u4 u3 a5

theorem c911 : E m 2 3 5 → ¬ W m 444 2 3 → ¬ W m 446 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c468 h a0 · a1)
    have u1 := (c727 h a0 · a2)
    have u2 := yes (c481 h u0 ·)
    exact c730 h u2 u1

theorem c912 : ¬ W m 446 3 3 → ¬ W m 444 2 3 → ¬ W m 446 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c730 h · a0)
    have u1 := yes (c732 h a0 · u0)
    have u2 := yes (c481 h · u0)
    have u3 := (c157 h · u1)
    have u4 := yes (c474 h a1 u2 ·)
    have u5 := yes (c731 h · u3)
    exact c723 h u4 u5 a2

theorem c913 : E m 2 2 3 → ¬ E m 0 1 4 → ¬ W m 482 3 3 → ¬ E m 0 1 3 → ¬ W m 446 2 3 → E m 1 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c85 h · a5)
    have u1 := (c69 h · a5)
    have u2 := (c64 h · a5)
    have u3 := (c109 h · a0)
    have u4 := (c114 h · a0)
    have u5 := (c723 h a0 · a4)
    have u6 := (c431 h a0 a2 ·)
    have u7 := yes (c731 h u5 ·)
    have u8 := (c429 h · u6 u1 u0)
    have u9 := (c278 h u7 ·)
    have u10 := (c421 h · u8)
    have u11 := (c276 h · u9 u3 u4)
    have u12 := yes (c271 h · u10 a3)
    have u13 := yes (c424 h · u10 a3 a1)
    have u14 := yes (c275 h u12 u11 · u2)
    exact c426 h u14 u6 u13

theorem c914 : ¬ E m 3 3 4 → ¬ E m 0 4 5 → ¬ W m 446 2 3 → E m 1 3 4 → ¬ E m 0 4 6 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c90 h a3 ·)
    have u1 := (c74 h a3 ·)
    have u2 := yes (c909 h · a4)
    have u3 := (c716 h a3 a2 · u2)
    have u4 := (c706 h · u3)
    have u5 := (c206 h · u4 a1)
    have u6 := (c212 h u5 · u1 u0)
    have u7 := (c705 h · u3)
    have u8 := yes (c908 h u3 u7 ·)
    have u9 := (c447 h u8 ·)
    have u10 := (c452 h a3 · u9)
    have u11 := yes (c912 h · u10 a2)
    have u12 := (c728 h · u11 a2)
    have u13 := (c911 h · u10 a2)
    have u14 := (c205 h · u7)
    have u15 := (c207 h a3 · u14)
    have u16 := (c215 h u15 ·)
    have u17 := yes (c530 h · u7 u4)
    have u18 := yes (c535 h a3 · u17)
    have u19 := yes (c204 h · u7 u4)
    have u20 := yes (c208 h a3 · u19)
    have u21 := yes (c735 h u8 ·)
    have u22 := (c570 h u8 ·)
    have u23 := (c703 h · u3)
    have u24 := (c92 h a3 ·)
    have u25 := (c91 h a3 ·)
    have u26 := (c436 h · a0)
    have u27 := (c910 h u13 · a0 u6 u16 u18 a5)
    have u28 := (c534 h a3 u27 u17 ·)
    have u29 := (c527 h · u28)
    have u30 := (c913 h · u29 u26 u23 a2 a3)
    have u31 := yes (c729 h a2 u11 · u30)
    have u32 := (c474 h u10 · u30)
    have u33 := (c118 h u31 ·)
    have u34 := (c119 h u31 ·)
    have u35 := (c478 h · u32)
    have u36 := (c479 h · u32)
    have u37 := yes (c481 h u32 ·)
    have u38 := (c158 h u37 ·)
    have u39 := (c163 h u37 ·)
    have u40 := (c164 h u37 ·)
    have u41 := yes (c593 h · u38 a0)
    have u42 := (c750 h · a0 u35 u36 u39 u40)
    have u43 := (c747 h · u42 a5 u13 u12 u33 u34)
    have u44 := (c744 h a3 u43 u21 ·)
    have u45 := (c739 h · u44)
    have u46 := yes (c743 h u44 a1 a4 u45 ·)
    have u47 := yes (c325 h · a1 a4 u45)
    have u48 := (c33 h · u46)
    have u49 := yes (c330 h u47 · u0 u25 u24)
    have u50 := (c573 h · u48 u7)
    have u51 := (c575 h a3 · u22 u50)
    have u52 := yes (c589 h u51 u41 · a5)
    have u53 := (c585 h · u41 u51)
    have u54 := (c587 h · u41 u51)
    have u55 := (c136 h u52 ·)
    have u56 := yes (c216 h u20 · u53)
    have u57 := yes (c335 h u49 · u53 u54 u55)
    have u58 := yes (c221 h u56 ·)
    exact c337 h u58 u57

theorem c915 : ¬ E m 0 4 5 → ¬ W m 446 2 3 → E m 1 3 4 → ¬ E m 2 3 4 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c192 h · a4)
    have u1 := yes (c903 h · a3 a4)
    have u2 := (c906 h · u1 a3 u0)
    have u3 := yes (c909 h · u2)
    have u4 := (c716 h a2 a1 · u3)
    have u5 := (c705 h · u4)
    have u6 := yes (c908 h u4 u5 ·)
    have u7 := yes (c618 h u6 ·)
    have u8 := yes (c627 h a2 · u7)
    have u9 := (c704 h · u4)
    have u10 := (c703 h · u4)
    have u11 := (c10 h · u6)
    have u12 := (c605 h · u11 u10 u9)
    have u13 := (c706 h · u4)
    have u14 := yes (c204 h · u5 u13)
    have u15 := yes (c208 h a2 · u14)
    have u16 := (c808 h u6 ·)
    have u17 := yes (c619 h u6 ·)
    have u18 := (c91 h a2 ·)
    have u19 := (c90 h a2 ·)
    have u20 := (c74 h a2 ·)
    have u21 := yes (c253 h · a4)
    have u22 := yes (c252 h · a0 u2)
    have u23 := yes (c258 h u22 · u19 u18)
    have u24 := yes (c914 h · a0 a1 a2 u2 a3)
    have u25 := (c169 h u24 ·)
    have u26 := (c170 h u24 ·)
    have u27 := (c219 h u24 ·)
    have u28 := yes (c609 h u24 ·)
    have u29 := (c637 h u24 ·)
    have u30 := yes (c666 h u24 ·)
    have u31 := yes (c832 h u24 ·)
    have u32 := (c269 h · u25 u26)
    have u33 := yes (c216 h u15 u27 ·)
    have u34 := yes (c662 h u33 u30 ·)
    have u35 := (c127 h · u33)
    have u36 := (c129 h · u33)
    have u37 := (c134 h · u33)
    have u38 := (c632 h u33 u29 u8 ·)
    have u39 := (c262 h u33 u32 u23 ·)
    have u40 := yes (c828 h u33 u31 ·)
    have u41 := yes (c608 h · u28 u35 u36 u37 a3)
    have u42 := yes (c259 h u21 u39 ·)
    have u43 := yes (c816 h a2 u40 u16 ·)
    have u44 := yes (c606 h a2 u41 u12 ·)
    have u45 := (c95 h · u42)
    have u46 := (c96 h · u42)
    have u47 := (c97 h · u42)
    have u48 := (c631 h u42 u38 · u17)
    have u49 := (c603 h · u44)
    have u50 := yes (c659 h · u34 u45 u46 u47 u20 u19)
    have u51 := (c622 h · u48)
    have u52 := yes (c811 h u43 · u49 u5)
    have u53 := (c649 h · u50)
    have u54 := yes (c626 h u48 a4 u51 ·)
    have u55 := (c3 h u52 ·)
    have u56 := (c39 h · u54)
    exact c652 h u50 u56 u55 u53 u13 a0

theorem c916 : ¬ W m 446 2 3 → E m 1 3 4 → ¬ E m 2 3 4 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c192 h · a3)
    have u1 := yes (c903 h · a2 a3)
    have u2 := (c906 h · u1 a2 u0)
    have u3 := yes (c909 h · u2)
    have u4 := (c716 h a1 a0 · u3)
    have u5 := (c705 h · u4)
    have u6 := yes (c908 h u4 u5 ·)
    have u7 := (c447 h u6 ·)
    have u8 := yes (c735 h u6 ·)
    have u9 := (c452 h a1 · u7)
    have u10 := (c911 h · u9 a0)
    have u11 := yes (c912 h · u9 a0)
    have u12 := (c728 h · u11 a0)
    have u13 := yes (c915 h · a0 a1 a2 a3)
    have u14 := (c21 h · u13)
    have u15 := (c26 h · u13)
    have u16 := (c30 h · u13)
    have u17 := yes (c737 h u13 ·)
    have u18 := (c342 h · u15 u16 u5)
    have u19 := (c517 h · u14 u15 u16 u5)
    have u20 := yes (c744 h a1 · u8 u17)
    have u21 := (c344 h a1 · u18)
    have u22 := (c519 h a1 · u19)
    have u23 := (c904 h · u21 u22)
    have u24 := yes (c729 h a0 u11 · u23)
    have u25 := (c474 h u9 · u23)
    have u26 := (c118 h u24 ·)
    have u27 := (c119 h u24 ·)
    have u28 := (c476 h · u25)
    have u29 := (c478 h · u25)
    have u30 := (c479 h · u25)
    have u31 := yes (c481 h u25 ·)
    have u32 := yes (c747 h u20 · a2 u10 u12 u26 u27)
    have u33 := (c163 h u31 ·)
    have u34 := (c164 h u31 ·)
    exact c750 h u32 u28 u29 u30 u33 u34

theorem c917 : E m 0 4 5 → ¬ E m 0 1 4 → ¬ E m 3 3 4 → ¬ E m 0 3 6 → E m 1 3 4 → W m 440 1 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c21 h · a0)
    have u1 := (c30 h · a0)
    have u2 := (c34 h · a0)
    have u3 := (c231 h · u1 u2)
    have u4 := (c517 h · u0 a1 u1 u2)
    have u5 := (c342 h · a1 u1 u2)
    have u6 := (c233 h a4 · u3)
    have u7 := (c519 h a4 · u4)
    have u8 := (c344 h a4 · u5)
    have u9 := (c904 h · u8 u7)
    have u10 := (c239 h u6 · u9)
    have u11 := yes (c244 h u10 ·)
    have u12 := yes (c353 h u11 ·)
    have u13 := yes (c351 h u8 u12 · u9)
    have u14 := (c116 h u13 ·)
    have u15 := (c117 h u13 ·)
    exact c907 h u4 u14 u15 a3 a2 a4 a5 a6

theorem c918 : ¬ W m 440 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c368 h · a0)
    exact c373 h a0 a1 u0 a2

theorem c919 : ¬ E m 2 2 3 → ¬ W m 494 2 3 → ¬ W m 492 2 3 → W m 440 2 3 → ¬ E m 3 3 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c239 h a2 · a0)
    have u1 := yes (c244 h u0 ·)
    have u2 := (c161 h u1 ·)
    have u3 := (c162 h u1 ·)
    have u4 := yes (c353 h u1 ·)
    have u5 := (c414 h · a4 u2 u3)
    have u6 := yes (c351 h a1 u4 · a0)
    have u7 := (c116 h u6 ·)
    have u8 := (c117 h u6 ·)
    exact c403 h a3 u5 a5 u7 u8

theorem c920 : ¬ E m 0 2 4 → ¬ E m 0 3 4 → ¬ E m 0 1 4 → ¬ E m 3 3 4 → ¬ E m 0 3 6 → E m 1 3 4 → W m 440 1 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := yes (c918 h · a1 a4)
    have u1 := yes (c377 h a5 · u0 a6)
    have u2 := (c436 h · a3)
    have u3 := (c85 h · a5)
    have u4 := (c69 h · a5)
    have u5 := (c231 h · a0 a1)
    have u6 := (c283 h · a2 a0 a1)
    have u7 := (c342 h · a2 a0 a1)
    have u8 := (c233 h a5 · u5)
    have u9 := (c287 h a5 · u6)
    have u10 := (c344 h a5 · u7)
    have u11 := yes (c919 h · u10 u8 u1 a3 a7)
    have u12 := (c121 h u11 ·)
    have u13 := (c122 h u11 ·)
    have u14 := (c349 h u11 · u10)
    have u15 := (c431 h u11 u2 ·)
    have u16 := yes (c907 h · u12 u13 a4 a3 a5 a6 a7)
    have u17 := (c352 h · u14)
    have u18 := yes (c354 h u14 ·)
    have u19 := (c429 h · u15 u4 u3)
    have u20 := yes (c517 h u16 · a2 a0 a1)
    have u21 := (c157 h u18 ·)
    have u22 := (c664 h u18 ·)
    have u23 := (c421 h · u19)
    have u24 := yes (c643 h u20 ·)
    have u25 := yes (c295 h · u21 u17)
    have u26 := (c281 h · u23)
    have u27 := yes (c291 h u11 u25 · u9)
    have u28 := yes (c288 h u26 u27 ·)
    have u29 := (c426 h u28 u15 ·)
    have u30 := yes (c424 h u29 u23 · a2)
    have u31 := yes (c645 h u30 ·)
    have u32 := yes (c646 h u30 ·)
    have u33 := yes (c653 h u28 · u31)
    have u34 := yes (c657 h a5 · u32 u24)
    exact c660 h u11 u22 u33 u34

theorem c921 : E m 0 1 3 → ¬ E m 2 4 5 → W m 440 3 3 → ¬ E m 2 3 5 → ¬ E m 0 3 4 → ¬ E m 0 4 5 → ¬ E m 3 3 4 → ¬ E m 0 3 6 → E m 1 3 4 → W m 440 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c205 h · a4)
    have u1 := (c207 h a8 · u0)
    have u2 := (c215 h u1 ·)
    have u3 := (c90 h a8 ·)
    have u4 := (c74 h a8 ·)
    have u5 := (c13 h a0 ·)
    have u6 := yes (c439 h a0 ·)
    have u7 := yes (c360 h · a4 u5 a7)
    have u8 := (c206 h · u5 a5)
    have u9 := yes (c442 h a8 · u6)
    have u10 := yes (c361 h a8 · u7)
    have u11 := (c212 h u8 · u4 u3)
    have u12 := yes (c444 h u9 · a1)
    have u13 := (c217 h u11 · a3 a1)
    have u14 := yes (c446 h u12 ·)
    have u15 := (c220 h · u2 u13)
    have u16 := (c365 h u14 ·)
    have u17 := yes (c414 h a2 a6 u15 ·)
    have u18 := yes (c364 h u10 u16 a1 ·)
    have u19 := (c410 h u17 a2 ·)
    exact c400 h u18 u19 a9

theorem c922 : E m 2 2 3 → ¬ W m 428 1 6 → ¬ E m 0 3 4 → ¬ E m 0 1 4 → ¬ E m 3 3 4 → ¬ W m 424 1 6 → ¬ E m 0 3 6 → E m 1 3 4 → W m 440 2 4 → ¬ E m 2 3 4 → ¬ W m 416 1 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have u0 := (c906 h · a8 a9 a10)
    have u1 := yes (c899 h · u0)
    have u2 := yes (c920 h · a2 a3 a4 a6 a7 u1 a9)
    have u3 := (c555 h u2 ·)
    have u4 := (c556 h a7 · u3)
    have u5 := (c340 h u2 ·)
    have u6 := (c4 h · u2)
    have u7 := yes (c918 h · a2 a6)
    have u8 := yes (c377 h a7 · u7 u1)
    have u9 := (c917 h · a3 a4 a6 a7 u1 a9)
    have u10 := (c436 h · a4)
    have u11 := (c91 h a7 ·)
    have u12 := (c75 h a7 ·)
    have u13 := (c64 h · a7)
    have u14 := (c109 h · a0)
    have u15 := (c114 h · a0)
    have u16 := (c121 h a0 ·)
    have u17 := (c122 h a0 ·)
    have u18 := (c431 h a0 u10 ·)
    have u19 := (c558 h a0 · u4)
    have u20 := yes (c403 h u8 · a9 u16 u17)
    have u21 := (c562 h · u19)
    have u22 := yes (c593 h · u21 a4)
    have u23 := (c905 h · u17 u22 u12 u11 a1 a5 a10)
    have u24 := (c921 h · u23 u20 u16 a2 u9 a4 a6 a7 a8)
    have u25 := yes (c271 h · u6 u24)
    have u26 := yes (c424 h · u6 u24 a3)
    have u27 := (c426 h · u18 u26)
    have u28 := (c345 h u5 · u27)
    have u29 := yes (c275 h u25 · u27 u13)
    have u30 := (c348 h a0 · u28)
    have u31 := yes (c276 h u29 · u14 u15)
    have u32 := yes (c354 h u30 ·)
    exact c278 h u32 u31

theorem c923 : E m 3 3 6 → W m 440 3 3 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c375 h · a2)
    have u1 := (c192 h · a2)
    have u2 := (c179 h a0 ·)
    have u3 := (c410 h a0 a1 ·)
    have u4 := yes (c201 h · u2)
    have u5 := (c407 h · u3)
    have u6 := (c385 h · u5 u0)
    have u7 := yes (c390 h u0 · u6)
    have u8 := (c196 h u1 · u6)
    have u9 := (c402 h · u3 u7)
    exact c199 h u8 u4 u9

theorem c924 : W m 440 3 3 → ¬ E m 3 3 4 → ¬ E m 0 3 6 → ¬ E m 2 3 4 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c192 h · a4)
    have u1 := yes (c903 h · a3 a4)
    have u2 := (c906 h · u1 a3 u0)
    have u3 := (c923 h · a0 a4)
    have u4 := yes (c414 h a0 a1 · u3)
    have u5 := (c174 h u4 ·)
    have u6 := (c175 h u4 ·)
    have u7 := (c409 h u4 a0 ·)
    have u8 := yes (c270 h · u5)
    have u9 := yes (c201 h · u6)
    have u10 := (c398 h · u7 u1)
    have u11 := yes (c265 h · u8 u10)
    exact c889 h u2 a2 u1 u11 a4 u8 u9

theorem c925 : E m 2 3 6 → W m 440 2 3 → ¬ W m 424 2 3 → ¬ W m 440 3 3 → ¬ W m 424 1 6 → ¬ E m 1 4 6 → ¬ E m 1 3 6 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := yes (c375 h · a7)
    have u1 := (c192 h · a7)
    have u2 := (c151 h a0 ·)
    have u3 := (c396 h a0 a3 a1 ·)
    have u4 := (c385 h · u3 u0)
    have u5 := (c196 h u1 · u4)
    have u6 := (c311 h a4 · a6 a5 u4)
    have u7 := (c199 h u5 · u2)
    have u8 := (c314 h a0 · a2 u6)
    have u9 := yes (c201 h u7 ·)
    exact c321 h u9 u8

theorem c926 : ¬ E m 0 3 4 → ¬ E m 0 1 4 → ¬ E m 3 3 4 → E m 1 3 4 → ¬ E m 2 3 4 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c916 h · a3 a4 a5)
    have u1 := yes (c714 h a3 u0 ·)
    have u2 := (c707 h · u1)
    have u3 := (c924 h · a2 u2 a4 a5)
    have u4 := (c192 h · a5)
    have u5 := yes (c903 h · a4 a5)
    have u6 := (c906 h · u5 a4 u4)
    have u7 := (c302 h · u2 u6 a5)
    have u8 := (c91 h a3 ·)
    have u9 := (c75 h a3 ·)
    have u10 := yes (c899 h · u6)
    have u11 := yes (c375 h · a5)
    have u12 := (c300 h · a0)
    have u13 := (c303 h a3 · u12)
    have u14 := yes (c918 h · a0 u2)
    have u15 := yes (c377 h a3 · u14 u10)
    have u16 := yes (c920 h · a0 a1 a2 u2 a3 u10 a4)
    have u17 := (c8 h u16 ·)
    have u18 := (c555 h u16 ·)
    have u19 := (c450 h · u17 u2 u6 a5)
    have u20 := (c574 h · u17 u2 u6 a5)
    have u21 := (c556 h a3 · u18)
    have u22 := (c922 h · u20 a0 a1 a2 u7 u2 a3 u5 a4 u4)
    have u23 := (c925 h · u15 u13 u3 u7 u8 u9 a5)
    have u24 := yes (c403 h u15 u3 a4 · u23)
    have u25 := (c112 h · u24)
    have u26 := (c116 h · u24)
    have u27 := (c394 h u24 u3 u15 ·)
    have u28 := (c560 h u21 · u25 u26 u22)
    have u29 := yes (c390 h u11 u27 ·)
    have u30 := (c561 h · u28)
    have u31 := (c461 h u29 · u19)
    have u32 := yes (c481 h · u30)
    exact c469 h u24 u32 u31

theorem c927 : E m 0 3 4 → ¬ E m 3 3 4 → E m 1 3 4 → W m 440 1 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c228 h a0 ·)
    have u1 := (c341 h a0 ·)
    have u2 := yes (c366 h a0 ·)
    have u3 := (c515 h a0 ·)
    have u4 := (c232 h a2 · u0)
    have u5 := (c343 h a2 · u1)
    have u6 := yes (c377 h a2 · u2 a3)
    have u7 := (c518 h a2 · u3)
    have u8 := yes (c919 h · u5 u4 u6 a1 a4)
    exact c904 h u8 u5 u7

theorem c928 : ¬ E m 3 3 4 → E m 1 3 4 → ¬ E m 2 3 4 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c192 h · a3)
    have u1 := yes (c903 h · a2 a3)
    have u2 := (c906 h · u1 a2 u0)
    have u3 := yes (c916 h · a1 a2 a3)
    have u4 := yes (c714 h a1 u3 ·)
    have u5 := (c707 h · u4)
    have u6 := (c302 h · u5 u2 a3)
    have u7 := (c93 h a1 ·)
    have u8 := (c92 h a1 ·)
    have u9 := (c91 h a1 ·)
    have u10 := (c90 h a1 ·)
    have u11 := (c75 h a1 ·)
    have u12 := yes (c899 h · u2)
    have u13 := yes (c375 h · a3)
    have u14 := (c924 h · a0 u5 a2 a3)
    have u15 := (c927 h · a0 a1 u12 a2)
    have u16 := (c300 h · u15)
    have u17 := yes (c918 h · u15 u5)
    have u18 := yes (c926 h u15 · a0 a1 a2 a3)
    have u19 := (c303 h a1 · u16)
    have u20 := yes (c377 h a1 · u17 u12)
    have u21 := (c26 h u18 ·)
    have u22 := (c28 h u18 ·)
    have u23 := (c29 h u18 ·)
    have u24 := yes (c440 h u18 ·)
    have u25 := yes (c836 h u18 ·)
    have u26 := (c925 h · u20 u19 u14 u6 u9 u11 a3)
    have u27 := yes (c325 h · u21 u2 u22)
    have u28 := yes (c564 h · u21 u2 u22 u23)
    have u29 := yes (c443 h u24 · u10)
    have u30 := yes (c838 h u25 · u10 u9)
    have u31 := yes (c403 h u20 u14 a2 · u26)
    have u32 := yes (c330 h u27 · u10 u9 u8)
    have u33 := yes (c566 h u28 · u10 u9 u8 u7)
    have u34 := (c147 h u31 ·)
    have u35 := (c394 h u31 u14 u20 ·)
    have u36 := yes (c444 h u29 · u34)
    have u37 := yes (c390 h u13 u35 ·)
    have u38 := yes (c446 h u36 ·)
    have u39 := (c337 h u38 ·)
    have u40 := (c568 h u38 ·)
    have u41 := (c841 h u38 ·)
    have u42 := yes (c840 h u30 u41 u34 ·)
    have u43 := (c333 h u42 u39 u32 ·)
    have u44 := (c567 h u42 u40 u33 ·)
    have u45 := (c328 h u37 u43 ·)
    have u46 := (c565 h u37 u44 ·)
    have u47 := yes (c326 h u45 a3 ·)
    exact c563 h u47 u46

theorem c929 : E m 0 1 4 → ¬ W m 450 3 4 → ¬ E m 1 4 8 → ¬ E m 1 4 7 → ¬ E m 1 4 6 → ¬ E m 1 4 5 → ¬ E m 0 4 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c26 h a0 ·)
    have u1 := (c28 h a0 ·)
    have u2 := (c29 h a0 ·)
    have u3 := yes (c440 h a0 ·)
    have u4 := yes (c836 h a0 ·)
    have u5 := yes (c545 h · u0 a6 u1 u2)
    have u6 := yes (c443 h u3 · a5)
    have u7 := yes (c838 h u4 · a5 a4)
    have u8 := yes (c547 h u5 · a5 a4 a3 a2)
    have u9 := yes (c444 h u6 a1 ·)
    have u10 := yes (c549 h u9 · u8)
    have u11 := yes (c839 h u9 · u7)
    have u12 := (c553 h · u10)
    exact c842 h u11 u12

theorem c930 : E m 1 5 6 → W m 442 2 5 → W m 444 2 5 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c461 h a0 a2 ·)
    have u1 := yes (c758 h a0 a1 ·)
    have u2 := yes (c450 h u0 · a3 a4 a5)
    exact c751 h u2 u1

theorem c931 : E m 2 4 5 → W m 432 3 5 → W m 442 3 4 → W m 444 3 4 → ¬ E m 0 3 6 → ¬ E m 1 4 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c254 h · a6 a7)
    have u1 := (c192 h · a7)
    have u2 := (c142 h a0 ·)
    have u3 := (c149 h a0 ·)
    have u4 := yes (c471 h a0 a3 ·)
    have u5 := yes (c760 h a0 a2 ·)
    have u6 := (c930 h · u5 u4 a4 a6 a7)
    have u7 := (c261 h u0 · a5 u6)
    have u8 := (c887 h u6 u0 u1 a5 a1 ·)
    have u9 := (c266 h u7 · u2 u3)
    have u10 := yes (c201 h u8 ·)
    exact c268 h u10 u9

theorem c932 : E m 1 3 4 → ¬ E m 2 3 4 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c192 h · a2)
    have u1 := yes (c903 h · a1 a2)
    have u2 := (c906 h · u1 a1 u0)
    have u3 := (c254 h · u2 a2)
    have u4 := yes (c191 h · a2)
    have u5 := (c90 h a0 ·)
    have u6 := (c91 h a0 ·)
    have u7 := yes (c916 h · a0 a1 a2)
    have u8 := yes (c714 h a0 u7 ·)
    have u9 := (c707 h · u8)
    have u10 := yes (c928 h · a0 a1 a2)
    have u11 := (c169 h u10 ·)
    have u12 := (c219 h u10 ·)
    have u13 := yes (c477 h u10 ·)
    have u14 := yes (c764 h u10 ·)
    have u15 := yes (c270 h · u11)
    have u16 := (c931 h · u15 u14 u13 u9 u6 u2 a2)
    have u17 := (c216 h · u12 u16)
    have u18 := yes (c265 h · u15 u16)
    have u19 := (c211 h · u17 u5)
    have u20 := (c208 h a0 u17 ·)
    have u21 := (c256 h · u18 u3)
    have u22 := (c889 h u2 u9 u1 u18 a2 u15 ·)
    have u23 := (c203 h · u19)
    have u24 := yes (c204 h u20 u23 ·)
    have u25 := yes (c194 h u4 · u21)
    have u26 := (c261 h u3 · u6 u21)
    have u27 := yes (c201 h u22 ·)
    have u28 := (c197 h · u22 u25)
    have u29 := yes (c800 h u24 ·)
    have u30 := yes (c268 h u27 ·)
    have u31 := (c806 h u27 ·)
    have u32 := yes (c802 h a0 · u29)
    have u33 := yes (c266 h u26 u30 · u28)
    exact c804 h u33 u31 u32

theorem c933 : ¬ E m 0 3 4 → ¬ W m 192 2 6 → ¬ W m 40 2 6 → ¬ W m 136 2 6 → E m 2 4 6 → W m 424 3 6 → ¬ E m 1 5 6 → ¬ E m 1 4 6 → ¬ W m 424 1 6 → ¬ E m 0 3 6 → ¬ E m 1 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have u0 := (c300 h · a0)
    have u1 := (c310 h u0 · a10)
    have u2 := yes (c315 h a4 a5 u1 ·)
    have u3 := yes (c311 h a8 u2 · a7 a6)
    have u4 := (c105 h u3 ·)
    have u5 := (c106 h u3 ·)
    have u6 := (c640 h u3 a3 ·)
    have u7 := (c803 h u3 a2 ·)
    have u8 := (c247 h · a1 u4 u5)
    have u9 := (c639 h · u6)
    have u10 := (c800 h · u7)
    have u11 := (c245 h · u8)
    have u12 := yes (c246 h u8 u11 ·)
    have u13 := yes (c801 h u7 a0 u10 a9 u9 ·)
    exact c54 h u13 u12

theorem c934 : E m 3 3 4 → ¬ E m 1 5 6 → ¬ E m 1 4 6 → ¬ W m 424 1 6 → ¬ E m 0 3 6 → ¬ E m 2 4 5 → ¬ E m 1 3 4 → ¬ W m 432 1 6 → ¬ E m 2 3 4 → ¬ W m 416 1 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c261 h a7 · a2 a1)
    have u1 := (c169 h a0 ·)
    have u2 := (c219 h a0 ·)
    have u3 := yes (c609 h a0 ·)
    have u4 := yes (c270 h · u1)
    have u5 := (c216 h · u2 a5)
    have u6 := (c887 h a1 a7 a9 a2 u4 ·)
    have u7 := (c263 h · u4 u0)
    have u8 := yes (c201 h u6 ·)
    have u9 := (c181 h u8 ·)
    have u10 := (c182 h u8 ·)
    have u11 := yes (c268 h u8 ·)
    have u12 := yes (c321 h u8 ·)
    have u13 := (c642 h u8 ·)
    have u14 := (c806 h u8 ·)
    have u15 := (c249 h · u9 u10)
    have u16 := yes (c266 h u0 u11 · u7)
    have u17 := (c641 h u16 u13 ·)
    have u18 := (c805 h u16 u14 ·)
    have u19 := (c128 h · u16)
    have u20 := (c130 h · u16)
    have u21 := (c135 h · u16)
    have u22 := (c155 h u16 ·)
    have u23 := (c156 h u16 ·)
    have u24 := yes (c608 h · u3 u19 u20 u21 a8)
    have u25 := (c248 h · u15 u22 u23)
    have u26 := yes (c933 h · u25 u18 u17 u16 u12 a1 a2 a3 a4 a6)
    have u27 := yes (c203 h u26 ·)
    have u28 := (c604 h u26 ·)
    have u29 := yes (c211 h u27 u5 ·)
    have u30 := (c77 h · u29)
    have u31 := (c81 h · u29)
    have u32 := (c86 h · u29)
    exact c607 h u28 u24 u30 u31 u32 a6

theorem c935 : E m 3 5 6 → ¬ W m 418 1 4 → ¬ W m 418 1 3 → W m 456 1 4 → W m 440 3 4 → ¬ E m 1 5 6 → ¬ E m 1 4 6 → ¬ E m 0 3 6 → ¬ E m 2 4 5 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have u0 := (c254 h · a9 a10)
    have u1 := (c261 h u0 · a6 a5)
    have u2 := (c376 h · a7 a9 a10)
    have u3 := (c176 h · a0)
    have u4 := (c181 h a0 ·)
    have u5 := (c182 h a0 ·)
    have u6 := yes (c267 h a0 ·)
    have u7 := yes (c268 h a0 ·)
    have u8 := yes (c781 h a0 ·)
    have u9 := (c221 h · u3)
    have u10 := (c249 h · u4 u5)
    have u11 := (c263 h · u6 u1)
    have u12 := yes (c266 h u1 u7 · u11)
    have u13 := (c216 h · u9 a8)
    have u14 := (c155 h u12 ·)
    have u15 := (c156 h u12 ·)
    have u16 := yes (c399 h u12 a4 ·)
    have u17 := yes (c211 h a3 u13 ·)
    have u18 := (c248 h · u10 u14 u15)
    have u19 := yes (c392 h u2 u16 · a6 a5)
    have u20 := (c775 h u17 · a1)
    have u21 := (c105 h u19 ·)
    have u22 := (c106 h u19 ·)
    have u23 := yes (c779 h u12 u8 u20 ·)
    have u24 := (c247 h · u18 u21 u22)
    have u25 := yes (c774 h u19 u23 a2 ·)
    have u26 := (c245 h · u24)
    have u27 := yes (c246 h u24 u26 ·)
    have u28 := (c767 h · u25)
    have u29 := (c46 h · u27)
    exact c771 h u25 u29 u28 a7 a9 a10

theorem c936 : ¬ E m 1 5 6 → ¬ E m 0 3 6 → ¬ E m 2 4 5 → ¬ E m 2 3 4 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c903 h · a3 a4)
    have u1 := (c192 h · a4)
    have u2 := (c906 h · u0 a3 u1)
    have u3 := (c376 h · a1 u2 a4)
    have u4 := (c383 h · u0 u3)
    have u5 := (c302 h · a1 u2 a4)
    have u6 := (c932 h · a3 a4)
    have u7 := (c254 h · u2 a4)
    have u8 := yes (c375 h · a4)
    have u9 := yes (c191 h · a4)
    have u10 := yes (c194 h u9 · a0)
    have u11 := (c934 h · a0 u4 u5 a1 a2 u6 u7 a3 u1)
    have u12 := (c189 h · u11)
    have u13 := yes (c415 h · u11)
    have u14 := (c924 h · u11 a1 a3 a4)
    have u15 := (c188 h · u12 a3)
    have u16 := (c187 h · u15 u6)
    have u17 := yes (c184 h u16 ·)
    have u18 := yes (c203 h u17 ·)
    have u19 := yes (c366 h u17 ·)
    have u20 := (c569 h u17 ·)
    have u21 := (c671 h u17 ·)
    have u22 := (c768 h u17 ·)
    have u23 := (c769 h u17 ·)
    have u24 := (c935 h · u23 u22 u18 u13 a0 u4 a1 a2 u2 a4)
    have u25 := (c200 h · u24)
    have u26 := yes (c201 h · u24)
    have u27 := yes (c198 h u10 u25 ·)
    have u28 := (c887 h a0 u7 u1 u4 · u26)
    have u29 := (c148 h · u27)
    have u30 := (c151 h · u27)
    have u31 := yes (c270 h u28 ·)
    have u32 := (c403 h · u14 a3 u29 u30)
    have u33 := yes (c592 h u31 ·)
    have u34 := yes (c701 h u31 ·)
    have u35 := (c379 h · u32 u19 u8)
    have u36 := yes (c588 h u27 u33 ·)
    have u37 := yes (c697 h u27 u34 ·)
    have u38 := yes (c386 h u19 u32 u6 u35 ·)
    have u39 := yes (c577 h u38 u36 u20 ·)
    have u40 := yes (c685 h u38 u37 u21 ·)
    have u41 := yes (c574 h u39 · a1 u2 a4)
    exact c670 h u41 u40

theorem c937 : E m 0 2 6 → ¬ W m 434 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 3 → ¬ W m 482 2 3 → E m 2 3 5 → W m 434 3 5 → E m 1 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c5 h · a0)
    have u1 := (c669 h a0 ·)
    have u2 := (c670 h a0 ·)
    have u3 := yes (c424 h · u0 a3 a2)
    have u4 := (c687 h a7 · u2)
    have u5 := (c427 h · a4 u3)
    have u6 := yes (c693 h a5 a6 · u4)
    have u7 := (c679 h · u6 u1 a1)
    exact c689 h a1 u6 u5 u7

theorem c938 : ¬ E m 0 3 6 → ¬ E m 2 4 5 → ¬ E m 2 3 4 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c932 h · a2 a3)
    have u1 := (c192 h · a3)
    have u2 := yes (c903 h · a2 a3)
    have u3 := (c906 h · u2 a2 u1)
    have u4 := (c254 h · u3 a3)
    have u5 := (c376 h · a0 u3 a3)
    have u6 := yes (c936 h · a0 a1 a2 a3)
    have u7 := (c98 h · u6)
    have u8 := (c104 h · u6)
    have u9 := (c256 h u6 · u4)
    have u10 := (c384 h u6 · u5)
    have u11 := (c265 h u9 · a1)
    have u12 := yes (c270 h u11 ·)
    have u13 := (c169 h · u12)
    have u14 := yes (c412 h u12 ·)
    have u15 := yes (c592 h u12 ·)
    have u16 := yes (c701 h u12 ·)
    have u17 := (c879 h u12 ·)
    have u18 := (c189 h · u13)
    have u19 := (c436 h · u13)
    have u20 := yes (c406 h u10 u14 · a1)
    have u21 := (c876 h u20 u17 ·)
    have u22 := (c188 h · u18 a2)
    have u23 := (c433 h · u19 a2)
    have u24 := (c187 h · u22 u0)
    have u25 := (c430 h · u23 u0)
    have u26 := yes (c184 h u24 ·)
    have u27 := (c422 h · u25)
    have u28 := (c25 h · u26)
    have u29 := (c569 h u26 ·)
    have u30 := (c671 h u26 ·)
    have u31 := yes (c861 h u26 ·)
    have u32 := (c937 h · u30 u28 u27 u23 u20 u16 u6)
    have u33 := (c574 h · u32 a0 u3 a3)
    have u34 := (c579 h u6 · u33)
    have u35 := yes (c584 h u20 u15 · u34)
    have u36 := yes (c580 h u29 u35 ·)
    have u37 := (c72 h u36 ·)
    have u38 := (c73 h u36 ·)
    exact c874 h u31 u21 u0 u7 u8 u37 u38

theorem c939 : E m 2 3 5 → W m 418 2 5 → W m 498 3 3 → ¬ W m 418 3 3 → W m 444 3 3 → ¬ W m 498 1 3 → ¬ W m 444 1 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c116 h · a0)
    have u1 := (c121 h · a0)
    have u2 := yes (c468 h a0 a4 ·)
    have u3 := (c777 h a0 a3 · a1)
    have u4 := yes (c277 h · a2 u0 u1)
    have u5 := yes (c462 h a6 u2 ·)
    have u6 := (c772 h u5 u3 ·)
    have u7 := yes (c274 h u5 u4 · a5)
    have u8 := (c766 h · u6)
    exact c272 h u7 u8

theorem c940 : ¬ E m 2 4 5 → ¬ E m 2 3 4 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c932 h · a1 a2)
    have u1 := (c192 h · a2)
    have u2 := yes (c903 h · a1 a2)
    have u3 := (c906 h · u2 a1 u1)
    have u4 := (c254 h · u3 a2)
    have u5 := yes (c770 h · a2)
    have u6 := yes (c938 h · a0 a1 a2)
    have u7 := (c14 h · u6)
    have u8 := (c16 h · u6)
    have u9 := (c18 h · u6)
    have u10 := (c19 h · u6)
    have u11 := (c447 h u6 ·)
    have u12 := (c494 h u6 ·)
    have u13 := yes (c618 h u6 ·)
    have u14 := (c808 h u6 ·)
    have u15 := (c843 h u6 ·)
    have u16 := (c273 h · u7 u8)
    have u17 := yes (c184 h · u9)
    have u18 := yes (c204 h · u9 u10)
    have u19 := yes (c187 h u17 · u0)
    have u20 := yes (c188 h u19 · a1)
    have u21 := yes (c189 h u20 ·)
    have u22 := (c159 h · u21)
    have u23 := (c160 h · u21)
    have u24 := (c165 h u21 ·)
    have u25 := (c169 h u21 ·)
    have u26 := (c218 h u21 ·)
    have u27 := yes (c476 h u21 ·)
    have u28 := (c636 h u21 ·)
    have u29 := (c780 h u21 ·)
    have u30 := yes (c831 h u21 ·)
    have u31 := yes (c279 h · u22 u23)
    have u32 := yes (c270 h · u25)
    have u33 := yes (c512 h · u24 u25)
    have u34 := yes (c847 h · u24 u25)
    have u35 := yes (c265 h · u32 a0)
    have u36 := (c256 h · u35 u4)
    have u37 := yes (c776 h u5 · u36)
    have u38 := (c939 h · u37 u31 u29 u27 u16 u11)
    have u39 := (c214 h · u26 a1 u38)
    have u40 := yes (c507 h · u33 u38 a0)
    have u41 := yes (c846 h · u34 u38 a0)
    have u42 := yes (c210 h u18 u39 u0 ·)
    have u43 := (c817 h u42 · u14)
    have u44 := yes (c499 h u42 u40 u12 ·)
    have u45 := yes (c845 h u42 u41 u15 ·)
    have u46 := (c454 h u42 · u11)
    have u47 := (c826 h · u30 u43)
    have u48 := (c497 h · u44)
    have u49 := (c844 h · u45)
    have u50 := yes (c474 h u46 u27 ·)
    have u51 := yes (c626 h · a2 u48 u49)
    have u52 := (c123 h u50 ·)
    have u53 := (c124 h u50 ·)
    have u54 := yes (c628 h u42 · u13 u51)
    exact c634 h u54 u28 a1 u38 u47 u52 u53

theorem c941 : E m 0 3 6 → ¬ E m 2 3 4 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c940 h · a1 a2)
    have u1 := (c150 h u0 ·)
    have u2 := (c149 h u0 ·)
    have u3 := (c147 h · u0)
    have u4 := (c932 h · a1 a2)
    have u5 := (c192 h · a2)
    have u6 := (c18 h · a0)
    have u7 := (c19 h · a0)
    have u8 := (c447 h a0 ·)
    have u9 := yes (c618 h a0 ·)
    have u10 := (c808 h a0 ·)
    have u11 := yes (c184 h · u6)
    have u12 := yes (c204 h · u6 u7)
    have u13 := yes (c187 h u11 · u4)
    have u14 := yes (c188 h u13 · a1)
    have u15 := yes (c189 h u14 ·)
    have u16 := (c218 h u15 ·)
    have u17 := yes (c476 h u15 ·)
    have u18 := (c636 h u15 ·)
    have u19 := yes (c831 h u15 ·)
    have u20 := (c214 h · u16 a1 u3)
    have u21 := yes (c210 h u12 u20 u4 ·)
    have u22 := (c98 h u21 ·)
    have u23 := (c99 h u21 ·)
    have u24 := (c817 h u21 · u10)
    have u25 := (c454 h u21 · u8)
    have u26 := (c196 h u5 · u22)
    have u27 := (c826 h · u19 u24)
    have u28 := yes (c474 h u25 u17 ·)
    have u29 := (c199 h u26 · u2)
    have u30 := (c123 h u28 ·)
    have u31 := (c124 h u28 ·)
    have u32 := yes (c201 h u29 ·)
    have u33 := (c634 h · u18 a1 u3 u27 u30 u31)
    have u34 := (c226 h u32 ·)
    have u35 := (c628 h u21 u33 u9 ·)
    have u36 := (c225 h · u34 u2 u1)
    have u37 := (c622 h · u35)
    have u38 := (c224 h · u36 u22 u23)
    exact c223 h u38 a2 u37

theorem c942 : ¬ E m 1 5 6 → ¬ E m 1 4 6 → ¬ E m 2 5 6 → ¬ E m 2 4 6 → ¬ W m 432 1 6 → ¬ W m 416 1 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c196 h a5 · a0)
    have u1 := (c261 h a4 · a1 a0)
    have u2 := (c199 h u0 · a2)
    have u3 := (c266 h u1 · a3 a2)
    have u4 := yes (c201 h u2 ·)
    exact c268 h u4 u3

theorem c943 : ¬ E m 2 3 4 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1
    have u0 := (c192 h · a1)
    have u1 := yes (c903 h · a0 a1)
    have u2 := (c906 h · u1 a0 u0)
    have u3 := (c254 h · u2 a1)
    have u4 := yes (c940 h · a0 a1)
    have u5 := (c142 h u4 ·)
    have u6 := (c149 h u4 ·)
    have u7 := (c941 h · a0 a1)
    have u8 := (c376 h · u7 u2 a1)
    have u9 := (c383 h · u1 u8)
    have u10 := yes (c942 h · u9 u6 u5 u3 u0)
    have u11 := (c384 h u10 · u8)
    have u12 := (c397 h u4 · u11)
    have u13 := (c411 h · u12)
    have u14 := yes (c415 h u12 ·)
    have u15 := yes (c270 h · u13)
    have u16 := yes (c477 h u14 ·)
    have u17 := yes (c764 h u14 ·)
    exact c931 h u4 u15 u17 u16 u7 u9 u2 a1

theorem c944 : ¬ W m 432 1 6 → ¬ E m 2 5 6 → E m 1 5 6 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c943 h · a3)
    have u1 := (c139 h u0 ·)
    have u2 := (c138 h u0 ·)
    have u3 := (c125 h u0 ·)
    have u4 := (c250 h · a0)
    have u5 := (c256 h a2 · a0)
    have u6 := (c327 h · u4 a3)
    have u7 := (c265 h u5 · u2)
    have u8 := (c267 h · u7)
    have u9 := yes (c270 h u7 ·)
    have u10 := (c173 h u9 ·)
    have u11 := yes (c412 h u9 ·)
    have u12 := (c602 h u9 ·)
    have u13 := yes (c701 h u9 ·)
    have u14 := yes (c339 h · u10 u8)
    have u15 := yes (c406 h · u11 u3 u2)
    have u16 := yes (c336 h · u14 u1 a1)
    have u17 := yes (c384 h a2 u15 ·)
    have u18 := yes (c329 h a2 u16 · u6)
    have u19 := yes (c376 h u17 · u4 a3)
    have u20 := (c324 h · u18)
    have u21 := yes (c595 h u19 ·)
    have u22 := (c674 h u19 ·)
    have u23 := yes (c596 h · a3 u20)
    have u24 := (c687 h a2 · u22)
    have u25 := yes (c598 h a2 · u23 u21)
    have u26 := yes (c600 h u25 u12 a1 ·)
    have u27 := (c143 h · u26)
    have u28 := (c145 h · u26)
    exact c698 h u24 u13 u27 u28 u3 u2

theorem c945 : E m 3 4 5 → ¬ E m 2 5 6 → E m 1 5 6 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c943 h · a3)
    have u1 := (c125 h u0 ·)
    have u2 := (c138 h u0 ·)
    have u3 := yes (c944 h · a1 a2 a3)
    have u4 := yes (c254 h u3 · a3)
    have u5 := (c297 h u4 ·)
    have u6 := (c192 h · a3)
    have u7 := (c193 h a2 · u6)
    have u8 := yes (c253 h · a3)
    have u9 := yes (c257 h a2 · u8 u3)
    have u10 := yes (c264 h u9 · a1)
    have u11 := (c886 h u2 u1 u7 u5 · u10)
    have u12 := (c320 h · u11)
    have u13 := (c572 h u4 ·)
    have u14 := (c579 h a2 · u13)
    have u15 := (c53 h u4 ·)
    have u16 := (c52 h u4 ·)
    have u17 := yes (c356 h · u16 u15)
    have u18 := yes (c863 h u4 ·)
    have u19 := (c177 h a0 ·)
    have u20 := (c178 h a0 ·)
    have u21 := yes (c592 h a0 ·)
    have u22 := yes (c749 h a0 ·)
    have u23 := (c879 h a0 ·)
    have u24 := (c359 h · u12 u19 u20)
    have u25 := yes (c590 h u14 u21 · u1 u2)
    have u26 := yes (c748 h · u22 u1 u2)
    have u27 := (c145 h u25 ·)
    have u28 := (c146 h u25 ·)
    have u29 := yes (c746 h a2 u26 ·)
    have u30 := (c877 h · u23 a1 u27 u28)
    have u31 := (c358 h · u24 a1 u27 u28)
    have u32 := (c741 h · u29)
    have u33 := (c873 h a2 u30 · u18)
    have u34 := (c357 h a2 u31 · u17)
    have u35 := yes (c868 h u33 a3 · u32)
    exact c355 h u35 u34

theorem c946 : ¬ E m 2 5 6 → E m 1 5 6 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c192 h · a2)
    have u1 := (c193 h a1 · u0)
    have u2 := yes (c943 h · a2)
    have u3 := (c138 h u2 ·)
    have u4 := (c125 h u2 ·)
    have u5 := yes (c253 h · a2)
    have u6 := yes (c944 h · a0 a1 a2)
    have u7 := yes (c254 h u6 · a2)
    have u8 := yes (c257 h a1 · u5 u6)
    have u9 := (c297 h u7 ·)
    have u10 := yes (c264 h u8 · a0)
    have u11 := (c886 h u3 u4 u1 u9 · u10)
    have u12 := (c945 h · a0 a1 a2)
    have u13 := yes (c322 h u11 · u12)
    have u14 := yes (c319 h u13 · u11)
    have u15 := yes (c312 h u2 u14 ·)
    have u16 := yes (c313 h u2 u14 ·)
    have u17 := (c303 h · u15 u9)
    exact c310 h u9 u16 u17

theorem c947 : ¬ E m 3 4 5 → E m 1 5 6 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c946 h · a1 a2)
    have u1 := (c192 h · a2)
    have u2 := (c193 h a1 · u1)
    have u3 := yes (c943 h · a2)
    have u4 := (c138 h u3 ·)
    have u5 := (c125 h u3 ·)
    have u6 := yes (c270 h · a0)
    have u7 := yes (c265 h · u6 u4)
    have u8 := yes (c256 h a1 u7 ·)
    have u9 := (c881 h a2 · u7 u2)
    have u10 := yes (c254 h u8 · a2)
    have u11 := (c317 h u9 · u5 u4)
    have u12 := (c809 h u10 ·)
    have u13 := yes (c322 h u11 · a0)
    have u14 := (c821 h a1 · u12)
    have u15 := yes (c834 h u13 ·)
    exact c830 h u0 u15 u14

theorem c948 : E m 1 5 6 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1
    have u0 := yes (c943 h · a1)
    have u1 := (c138 h u0 ·)
    have u2 := (c125 h u0 ·)
    have u3 := yes (c946 h · a0 a1)
    have u4 := (c144 h · u3)
    have u5 := yes (c947 h · a0 a1)
    have u6 := yes (c480 h u5 ·)
    have u7 := yes (c592 h u5 ·)
    have u8 := yes (c701 h u5 ·)
    have u9 := yes (c765 h u5 ·)
    have u10 := yes (c473 h u3 u6 ·)
    have u11 := yes (c590 h · u7 u4 u2 u1)
    have u12 := yes (c696 h u3 u8 ·)
    have u13 := yes (c762 h u3 u9 ·)
    have u14 := yes (c579 h a0 u11 ·)
    have u15 := yes (c687 h a0 u12 ·)
    have u16 := (c572 h · u14)
    have u17 := (c674 h · u15)
    exact c930 h a0 u13 u10 u17 u16 a1

theorem c949 : E m 1 4 6 → W m 200 1 6 → ¬ W m 428 1 6 → ¬ W m 444 1 6 → ¬ W m 200 2 4 → W m 428 2 6 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c78 h · a0)
    have u1 := (c82 h · a0)
    have u2 := (c87 h · a0)
    have u3 := (c91 h · a0)
    have u4 := (c460 h a0 · a3)
    have u5 := yes (c578 h a0 a5 · a2)
    have u6 := (c792 h a0 a4 · a1)
    have u7 := (c467 h a6 · u4)
    have u8 := (c783 h · u6)
    have u9 := yes (c481 h u7 ·)
    have u10 := yes (c573 h u5 · u8)
    have u11 := yes (c561 h u9 ·)
    have u12 := (c555 h u10 ·)
    have u13 := yes (c559 h a6 u11 ·)
    exact c557 h u12 u13 u0 u1 u2 u3

theorem c950 : W m 434 1 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ W m 200 2 3 → ¬ W m 200 2 4 → W m 428 2 6 → W m 440 2 6 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c376 h · a1 a2 a7)
    have u1 := (c948 h · a7)
    have u2 := yes (c943 h · a7)
    have u3 := (c120 h · u2)
    have u4 := (c115 h · u2)
    have u5 := (c111 h · u2)
    have u6 := (c670 h · a0)
    have u7 := yes (c678 h a0 · u6 a1 a2 a7)
    have u8 := (c450 h · u6 a1 a2 a7)
    have u9 := (c574 h · u6 a1 a2 a7)
    have u10 := (c2 h · u7)
    have u11 := (c45 h u7 ·)
    have u12 := (c46 h u7 ·)
    have u13 := yes (c788 h · u11 u12)
    have u14 := (c949 h · u13 u9 u8 a4 a5 u2)
    have u15 := yes (c392 h u0 a6 · u14 u1)
    have u16 := (c63 h · u15)
    have u17 := (c66 h · u15)
    have u18 := (c71 h · u15)
    have u19 := (c791 h u15 a3 · u13)
    have u20 := yes (c577 h u15 a5 · u9)
    have u21 := (c456 h u15 · u8)
    have u22 := (c786 h · u19)
    have u23 := (c569 h · u20)
    have u24 := (c466 h u2 · u21)
    have u25 := yes (c481 h u24 ·)
    have u26 := yes (c420 h u25 ·)
    have u27 := yes (c419 h · u26 u5 u4 u3)
    have u28 := yes (c418 h · u27 u16 u17 u18)
    have u29 := (c416 h · u28)
    have u30 := yes (c417 h u28 · u10 u29)
    have u31 := (c9 h u30 ·)
    have u32 := (c12 h u30 ·)
    exact c787 h u19 u23 u31 a1 u22 u32

theorem c951 : E m 1 3 6 → ¬ W m 446 1 6 → ¬ W m 444 1 6 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c456 h a0 · a2)
    have u1 := (c718 h a0 · a1)
    have u2 := (c725 h a3 · u1)
    exact c912 h u2 u0 u1

theorem c952 : ¬ E m 0 2 6 → ¬ E m 0 1 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → W m 440 2 6 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c376 h · a2 a3 a5)
    have u1 := (c948 h · a5)
    have u2 := yes (c943 h · a5)
    have u3 := (c450 h · a0 a2 a3 a5)
    have u4 := (c713 h · a1 a0 a2 a3 a5)
    have u5 := (c951 h · u4 u3 u2)
    have u6 := yes (c392 h u0 a4 u5 · u1)
    have u7 := (c460 h u6 · u3)
    have u8 := (c720 h u6 · u4)
    have u9 := (c467 h u2 · u7)
    have u10 := (c726 h u2 · u8)
    have u11 := yes (c481 h u9 ·)
    exact c730 h u11 u10

theorem c953 : E m 1 4 6 → W m 200 1 6 → ¬ W m 426 1 6 → ¬ W m 434 1 2 → ¬ E m 0 2 4 → ¬ E m 0 2 3 → ¬ W m 434 1 6 → ¬ E m 0 3 6 → ¬ W m 56 2 3 → W m 426 2 6 → ¬ W m 200 2 4 → ¬ W m 392 2 3 → W m 434 3 4 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
    have u0 := (c91 h · a0)
    have u1 := (c103 h · a0)
    have u2 := (c686 h a0 · a6)
    have u3 := yes (c856 h a0 a9 · a2)
    have u4 := (c792 h a0 a10 · a1)
    have u5 := yes (c692 h a13 a12 · u2)
    have u6 := (c783 h · u4)
    have u7 := yes (c852 h u3 · a4 u6)
    have u8 := (c1 h · u7)
    have u9 := (c677 h · u8 a5)
    have u10 := (c679 h · u5 a3 u9)
    have u11 := (c682 h · u5 u9)
    have u12 := yes (c689 h u9 u5 · u10)
    have u13 := (c362 h · a11 u0 u11 u1)
    have u14 := (c67 h u12 ·)
    have u15 := (c68 h u12 ·)
    have u16 := yes (c360 h u13 u6 · a7)
    have u17 := (c874 h · a8 u0 u11 u1 u14 u15)
    exact c862 h u16 u17

theorem c954 : ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ W m 56 2 3 → W m 426 2 6 → ¬ W m 200 2 3 → ¬ W m 200 2 4 → W m 434 2 6 → W m 428 2 6 → W m 440 2 6 → ¬ W m 392 2 3 → W m 434 3 4 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    have u0 := (c948 h · a11)
    have u1 := yes (c943 h · a11)
    have u2 := (c376 h · a0 a1 a11)
    have u3 := (c950 h · a0 a1 a4 a5 a7 a8 a11)
    have u4 := (c667 h · u3)
    have u5 := yes (c952 h · u4 a0 a1 a8 a11)
    have u6 := (c7 h · u5)
    have u7 := (c8 h · u5)
    have u8 := (c47 h u5 ·)
    have u9 := (c48 h u5 ·)
    have u10 := (c669 h u5 ·)
    have u11 := (c848 h u5 ·)
    have u12 := yes (c788 h · u8 u9)
    have u13 := (c953 h · u12 u11 u10 u7 u6 u3 a0 a2 a3 a5 a9 a10 u1)
    have u14 := yes (c392 h u2 a8 · u13 u0)
    have u15 := yes (c685 h u14 a6 · u3)
    have u16 := (c791 h u14 a4 · u12)
    have u17 := (c671 h · u15)
    have u18 := (c672 h · u15)
    have u19 := yes (c677 h u15 · u6)
    have u20 := (c786 h · u16)
    have u21 := yes (c787 h u16 u17 u18 a0 u20 ·)
    exact c15 h u19 u21

theorem c955 : ¬ E m 1 2 3 → ¬ E m 1 1 3 → E m 0 3 6 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c707 h a2 ·)
    have u1 := (c447 h a2 ·)
    have u2 := (c462 h u1 · a0)
    have u3 := (c721 h u0 · a1 a0)
    have u4 := (c725 h a3 · u3)
    exact c912 h u4 u2 u3

theorem c956 : E m 1 1 6 → E m 0 3 6 → E m 3 4 5 → E m 2 5 6 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c139 h a4 ·)
    have u1 := (c138 h a4 ·)
    have u2 := (c141 h a4 ·)
    have u3 := (c140 h a4 ·)
    have u4 := (c798 h a2 ·)
    have u5 := (c797 h · u4 u1 u0 u3 u2)
    have u6 := yes (c784 h a1 ·)
    have u7 := (c789 h · u5 u6)
    have u8 := yes (c701 h a2 ·)
    have u9 := yes (c697 h a3 u8 ·)
    have u10 := (c674 h a1 ·)
    have u11 := (c673 h a1 ·)
    have u12 := (c685 h · u9 u11 u10)
    have u13 := yes (c785 h a1 ·)
    have u14 := (c795 h a4 u4 ·)
    have u15 := (c799 h a2 ·)
    have u16 := (c56 h · a0)
    have u17 := (c101 h a0 ·)
    have u18 := (c102 h a0 ·)
    have u19 := yes (c794 h u13 · u17 u18)
    have u20 := (c796 h a3 u15 · u19)
    have u21 := (c790 h · u20 u6)
    have u22 := yes (c955 h · u16 a1 a4)
    have u23 := (c72 h u22 ·)
    have u24 := (c73 h u22 ·)
    exact c793 h u6 u14 u7 u21 u12 u23 u24

theorem c957 : E m 1 2 6 → ¬ E m 1 3 4 → ¬ W m 434 1 6 → ¬ W m 428 1 3 → ¬ E m 0 3 4 → W m 434 2 6 → W m 428 3 4 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c58 h · a0)
    have u1 := (c60 h · a0)
    have u2 := yes (c680 h a0 a5 · a2)
    have u3 := (c580 h a3 · u0)
    have u4 := yes (c583 h a7 a6 u3 ·)
    have u5 := (c668 h · u2)
    have u6 := yes (c581 h · u4 u1 a1)
    exact c573 h u6 u5 a4

theorem c958 : E m 1 1 3 → ¬ E m 1 3 5 → ¬ E m 1 3 4 → ¬ E m 1 3 6 → W m 200 1 3 → ¬ W m 200 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c67 h a0 ·)
    have u1 := (c68 h a0 ·)
    exact c793 h a4 a5 a2 a1 a3 u0 u1

theorem c959 : E m 0 3 6 → E m 3 4 5 → E m 2 5 6 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c943 h · a3)
    have u1 := (c798 h a1 ·)
    have u2 := (c795 h u0 u1 ·)
    have u3 := (c139 h u0 ·)
    have u4 := (c138 h u0 ·)
    have u5 := (c141 h u0 ·)
    have u6 := (c140 h u0 ·)
    have u7 := (c797 h · u1 u4 u3 u6 u5)
    have u8 := yes (c701 h a1 ·)
    have u9 := yes (c697 h a2 u8 ·)
    have u10 := yes (c700 h a1 ·)
    have u11 := yes (c591 h a1 ·)
    have u12 := (c948 h · a3)
    have u13 := (c18 h · a0)
    have u14 := (c570 h a0 ·)
    have u15 := (c673 h a0 ·)
    have u16 := (c674 h a0 ·)
    have u17 := yes (c784 h a0 ·)
    have u18 := (c685 h · u9 u15 u16)
    have u19 := (c789 h · u7 u17)
    have u20 := (c956 h · a0 a1 a2 u0)
    have u21 := (c957 h · u19 u16 u14 u13 u9 u11 u0)
    have u22 := yes (c690 h u16 u9 u20 u21 u18 · u12)
    have u23 := (c686 h u22 · u16)
    have u24 := yes (c692 h u0 u10 · u23)
    have u25 := (c682 h · u24 u15)
    have u26 := (c958 h · u25 u19 u18 u17 u2)
    have u27 := yes (c955 h · u26 a0 u0)
    have u28 := (c72 h u27 ·)
    have u29 := (c73 h u27 ·)
    exact c793 h u17 u2 u19 u25 u18 u28 u29

theorem c960 : E m 1 2 3 → ¬ E m 1 4 6 → ¬ W m 428 1 6 → W m 428 2 6 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c58 h a0 ·)
    have u1 := (c71 h a0 ·)
    exact c582 h a2 a3 u0 u1 a1 a4

theorem c961 : E m 1 2 6 → ¬ E m 1 2 3 → ¬ E m 1 3 4 → ¬ W m 426 1 6 → ¬ W m 444 1 4 → W m 426 2 6 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c133 h · a6)
    have u1 := (c120 h · a6)
    have u2 := (c60 h · a0)
    have u3 := yes (c854 h a0 a5 · a3)
    have u4 := (c463 h a4 · u2 a2)
    have u5 := yes (c851 h u3 ·)
    have u6 := (c467 h a6 · u4)
    have u7 := yes (c421 h u5 ·)
    have u8 := yes (c481 h u6 ·)
    have u9 := yes (c429 h u7 · a1 u2)
    have u10 := (c435 h u8 ·)
    exact c432 h u9 u10 u1 u0

theorem c962 : E m 3 4 5 → E m 2 5 6 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c948 h · a2)
    have u1 := yes (c943 h · a2)
    have u2 := (c141 h u1 ·)
    have u3 := (c140 h u1 ·)
    have u4 := (c139 h u1 ·)
    have u5 := (c138 h u1 ·)
    have u6 := (c365 h a0 ·)
    have u7 := yes (c412 h a0 ·)
    have u8 := yes (c591 h a0 ·)
    have u9 := yes (c592 h a0 ·)
    have u10 := (c601 h a0 ·)
    have u11 := yes (c700 h a0 ·)
    have u12 := yes (c701 h a0 ·)
    have u13 := (c798 h a0 ·)
    have u14 := (c841 h a0 ·)
    have u15 := yes (c859 h a0 ·)
    have u16 := yes (c860 h a0 ·)
    have u17 := (c878 h a0 ·)
    have u18 := (c364 h · u6 u5 u4)
    have u19 := (c363 h u1 u6 ·)
    have u20 := yes (c401 h a1 u7 ·)
    have u21 := yes (c588 h a1 u9 ·)
    have u22 := (c599 h · u10 u5 u4 u3)
    have u23 := yes (c697 h a1 u12 ·)
    have u24 := (c797 h · u13 u5 u4 u3 u2)
    have u25 := (c795 h u1 u13 ·)
    have u26 := (c840 h · u14 u5 u4)
    have u27 := yes (c858 h a1 u16 ·)
    have u28 := (c875 h u1 u17 ·)
    have u29 := (c959 h · a0 a1 a2)
    have u30 := yes (c954 h u29 · u28 u27 u25 u24 u23 u21 u20 u19 u11 a2)
    have u31 := (c35 h · u30)
    have u32 := (c448 h u30 ·)
    have u33 := (c571 h u30 ·)
    have u34 := (c572 h u30 ·)
    have u35 := (c849 h u30 ·)
    have u36 := (c850 h u30 ·)
    have u37 := (c185 h · u31)
    have u38 := yes (c882 h u31 · u24 u22 u18)
    have u39 := (c578 h · u21 u33 u34)
    have u40 := (c186 h · u38 u37)
    have u41 := (c960 h · u39 u34 u21 u0)
    have u42 := (c961 h · u41 u40 u36 u32 u27 u1)
    have u43 := yes (c582 h u34 u21 u42 · u39 u0)
    have u44 := (c576 h u43 · u34)
    have u45 := (c855 h u43 · u36)
    have u46 := yes (c583 h u1 u8 u44 ·)
    have u47 := yes (c857 h u1 u15 u45 ·)
    have u48 := yes (c581 h u33 u46 · u40)
    have u49 := (c837 h u48 u26 ·)
    have u50 := yes (c853 h u48 u47 · u35)
    have u51 := (c835 h · u49)
    exact c851 h u50 u51

theorem c963 : E m 1 3 6 → E m 2 5 6 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c962 h · a1 a2)
    have u1 := yes (c270 h · u0)
    have u2 := yes (c263 h a1 u1 ·)
    have u3 := yes (c943 h · a2)
    have u4 := (c221 h · u0)
    have u5 := (c213 h u3 u4 ·)
    have u6 := (c948 h · a2)
    have u7 := (c138 h u3 ·)
    have u8 := (c125 h u3 ·)
    have u9 := (c75 h · a0)
    have u10 := (c76 h · a0)
    have u11 := (c103 h a0 ·)
    have u12 := (c105 h a0 ·)
    have u13 := (c106 h a0 ·)
    have u14 := (c210 h · u5 u9 u10)
    have u15 := yes (c261 h · u2 u11 u6)
    have u16 := yes (c254 h u15 · a2)
    have u17 := (c35 h · u16)
    have u18 := (c37 h u16 ·)
    have u19 := (c52 h u16 ·)
    have u20 := yes (c323 h u16 ·)
    have u21 := yes (c496 h u16 ·)
    have u22 := yes (c544 h u16 ·)
    have u23 := (c809 h u16 ·)
    have u24 := yes (c204 h u14 u17 ·)
    have u25 := yes (c332 h u20 · u12)
    have u26 := yes (c548 h u22 · u12 u13)
    have u27 := (c819 h a0 · u23)
    have u28 := (c20 h u24 ·)
    have u29 := (c43 h u24 ·)
    have u30 := yes (c493 h u24 ·)
    have u31 := yes (c550 h a1 · u26)
    have u32 := (c824 h u3 · u27)
    have u33 := yes (c326 h · a2 u29)
    have u34 := (c498 h · u28 u18 u29 u19)
    have u35 := yes (c500 h a0 · u30 u21)
    have u36 := (c552 h · u31)
    have u37 := (c554 h · u31)
    have u38 := (c833 h · u32)
    have u39 := yes (c503 h u3 · u35)
    have u40 := yes (c512 h · u38 u0)
    have u41 := yes (c511 h u39 u0 u36 ·)
    have u42 := yes (c507 h · u40 u8 u7)
    have u43 := (c183 h u41 ·)
    have u44 := (c502 h · u42 u34)
    have u45 := (c338 h · u37 u43)
    have u46 := yes (c331 h u33 · u6 u44)
    exact c334 h a1 u45 u46 u25

theorem c964 : ¬ E m 1 4 6 → E m 2 5 6 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c963 h · a1 a2)
    have u1 := (c962 h · a1 a2)
    have u2 := yes (c270 h · u1)
    have u3 := yes (c263 h a1 u2 ·)
    have u4 := (c948 h · a2)
    have u5 := yes (c943 h · a2)
    have u6 := yes (c261 h · u3 a0 u4)
    have u7 := yes (c254 h u6 · a2)
    have u8 := (c297 h u7 ·)
    have u9 := (c298 h u7 ·)
    have u10 := (c311 h u9 · u0 a0 u4)
    have u11 := (c316 h a1 · u10)
    have u12 := yes (c322 h u11 · u1)
    have u13 := yes (c319 h u12 · u11)
    have u14 := yes (c312 h u5 u13 ·)
    have u15 := yes (c313 h u5 u13 ·)
    have u16 := (c303 h · u14 u8)
    exact c310 h u8 u15 u16

theorem c965 : ¬ W m 424 3 5 → ¬ W m 424 3 3 → ¬ E m 3 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c322 h a0 · a2)
    exact c319 h u0 a1 a0

theorem c966 : E m 2 5 6 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1
    have u0 := yes (c943 h · a1)
    have u1 := (c138 h u0 ·)
    have u2 := (c962 h · a0 a1)
    have u3 := (c221 h · u2)
    have u4 := (c216 h · u3 u1)
    have u5 := (c213 h u0 u3 ·)
    have u6 := yes (c964 h · a0 a1)
    have u7 := (c91 h · u6)
    have u8 := (c94 h · u6)
    have u9 := (c211 h · u4 u8)
    have u10 := (c203 h · u9)
    have u11 := (c300 h · u10)
    have u12 := (c307 h u6 · u11)
    have u13 := (c313 h u0 · u12)
    have u14 := yes (c965 h · u13 u2)
    have u15 := yes (c316 h a0 u14 ·)
    have u16 := yes (c308 h u6 u15 u11 ·)
    have u17 := (c298 h · u16)
    have u18 := yes (c302 h u16 · u17 a1)
    have u19 := (c19 h · u18)
    have u20 := yes (c204 h · u10 u19)
    have u21 := yes (c210 h u20 u5 u7 ·)
    have u22 := (c65 h · u21)
    have u23 := (c70 h · u21)
    exact c955 h u23 u22 u18 u0

theorem c967 : E m 1 4 6 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1
    have u0 := yes (c943 h · a1)
    have u1 := (c192 h · a1)
    have u2 := (c948 h · a1)
    have u3 := (c196 h u1 · u2)
    have u4 := (c966 h · a1)
    have u5 := (c199 h u3 · u4)
    have u6 := yes (c201 h u5 ·)
    have u7 := (c176 h · u6)
    have u8 := (c221 h · u7)
    have u9 := (c213 h u0 u8 ·)
    have u10 := (c138 h u0 ·)
    have u11 := (c216 h · u8 u10)
    have u12 := (c139 h u0 ·)
    have u13 := (c126 h u0 ·)
    have u14 := yes (c321 h u6 ·)
    have u15 := yes (c318 h · u14 u13 u12 u4)
    have u16 := (c91 h · a0)
    have u17 := (c94 h · a0)
    have u18 := (c211 h · u11 u17)
    have u19 := (c203 h · u18)
    have u20 := (c300 h · u19)
    have u21 := yes (c308 h a0 u15 u20 ·)
    have u22 := (c298 h · u21)
    have u23 := yes (c302 h u21 · u22 a1)
    have u24 := (c19 h · u23)
    have u25 := yes (c204 h · u19 u24)
    have u26 := yes (c210 h u25 u9 u16 ·)
    have u27 := (c65 h · u26)
    have u28 := (c70 h · u26)
    exact c955 h u28 u27 u23 u0

theorem c968 : ¬ E m 0 5 6 → False :=
  by
    intro a0
    have u0 := (c192 h · a0)
    have u1 := yes (c943 h · a0)
    have u2 := (c125 h u1 ·)
    have u3 := (c126 h u1 ·)
    have u4 := (c138 h u1 ·)
    have u5 := (c139 h u1 ·)
    have u6 := (c948 h · a0)
    have u7 := (c196 h u0 · u6)
    have u8 := (c966 h · a0)
    have u9 := (c199 h u7 · u8)
    have u10 := yes (c201 h u9 ·)
    have u11 := (c176 h · u10)
    have u12 := (c180 h · u10)
    have u13 := (c226 h u10 ·)
    have u14 := yes (c321 h u10 ·)
    have u15 := yes (c510 h u10 ·)
    have u16 := (c221 h · u11)
    have u17 := yes (c318 h · u14 u3 u5 u8)
    have u18 := yes (c507 h · u15 u2 u4)
    have u19 := (c213 h u1 u16 ·)
    have u20 := (c967 h · a0)
    have u21 := yes (c942 h u6 u20 u8 u5 · u0)
    have u22 := yes (c254 h u21 · a0)
    have u23 := (c35 h · u22)
    have u24 := (c37 h u22 ·)
    have u25 := (c52 h u22 ·)
    have u26 := (c298 h u22 ·)
    have u27 := yes (c496 h u22 ·)
    have u28 := yes (c311 h u26 u17 · u20 u6)
    have u29 := (c75 h · u28)
    have u30 := (c76 h · u28)
    have u31 := (c210 h · u19 u29 u30)
    have u32 := yes (c204 h u31 u23 ·)
    have u33 := (c20 h u32 ·)
    have u34 := (c43 h u32 ·)
    have u35 := yes (c493 h u32 ·)
    have u36 := yes (c223 h · a0 u34)
    have u37 := (c498 h · u33 u24 u34 u25)
    have u38 := yes (c500 h u28 · u35 u27)
    have u39 := (c502 h · u18 u37)
    have u40 := yes (c503 h u1 · u38)
    have u41 := yes (c224 h u36 · u6 u39)
    have u42 := yes (c511 h u40 u11 u12 ·)
    have u43 := yes (c225 h u41 u13 u8 ·)
    have u44 := (c509 h u42 u40 ·)
    exact c505 h u43 u44 u18

theorem c969 : E m 0 0 5 → False :=
  by
    intro a0
    have u0 := yes (c968 h ·)
    exact c38 h a0 u0

theorem c970 : E m 0 1 5 → False :=
  by
    intro a0
    have u0 := yes (c968 h ·)
    exact c40 h a0 u0

theorem c971 : E m 0 2 5 → False :=
  by
    intro a0
    have u0 := yes (c968 h ·)
    exact c41 h a0 u0

theorem c972 : E m 0 3 5 → False :=
  by
    intro a0
    have u0 := yes (c968 h ·)
    exact c42 h a0 u0

theorem c973 : E m 0 4 5 → False :=
  by
    intro a0
    have u0 := yes (c968 h ·)
    exact c44 h a0 u0

theorem c974 : E m 0 3 6 → False :=
  by
    intro a0
    have u0 := yes (c968 h ·)
    exact c50 h a0 u0

theorem c975 : E m 0 4 6 → False :=
  by
    intro a0
    have u0 := yes (c968 h ·)
    exact c51 h a0 u0

theorem c976 : W m 416 1 5 → False :=
  by
    intro a0
    have u0 := yes (c968 h ·)
    exact c190 h u0 a0

theorem c977 : W m 432 1 5 → False :=
  by
    intro a0
    have u0 := yes (c968 h ·)
    exact c251 h u0 a0

theorem c978 : W m 424 1 5 → False :=
  by
    intro a0
    have u0 := yes (c968 h ·)
    exact c299 h u0 a0

theorem c979 : W m 440 1 5 → False :=
  by
    intro a0
    have u0 := yes (c968 h ·)
    exact c372 h u0 a0

theorem c980 : W m 444 1 5 → False :=
  by
    intro a0
    have u0 := yes (c968 h ·)
    exact c449 h u0 a0

theorem c981 : ¬ W m 240 1 5 → False :=
  by
    intro a0
    have u0 := yes (c968 h ·)
    exact c485 h u0 a0

theorem c982 : ¬ W m 232 1 5 → False :=
  by
    intro a0
    have u0 := yes (c968 h ·)
    exact c621 h u0 a0

theorem c983 : W m 434 1 5 → False :=
  by
    intro a0
    have u0 := yes (c968 h ·)
    exact c676 h u0 a0

theorem c984 : W m 446 1 5 → False :=
  by
    intro a0
    have u0 := yes (c968 h ·)
    exact c710 h u0 a0

theorem c985 : ¬ W m 248 1 5 → False :=
  by
    intro a0
    have u0 := yes (c968 h ·)
    exact c740 h u0 a0

theorem c986 : W m 442 1 5 → False :=
  by
    intro a0
    have u0 := yes (c968 h ·)
    exact c753 h u0 a0

theorem c987 : W m 430 1 5 → False :=
  by
    intro a0
    have u0 := yes (c968 h ·)
    exact c810 h u0 a0

theorem c988 : W m 56 1 5 → False :=
  by
    intro a0
    have u0 := yes (c968 h ·)
    exact c864 h u0 a0

theorem c989 : ¬ W m 56 1 6 → False :=
  by
    intro a0
    have u0 := yes (c968 h ·)
    exact c865 h u0 a0

theorem c990 : W m 451 1 5 → False :=
  by
    intro a0
    have u0 := (c969 h ·)
    have u1 := (c970 h ·)
    have u2 := (c971 h ·)
    have u3 := (c972 h ·)
    have u4 := (c973 h ·)
    exact c612 h a0 u0 u1 u2 u3 u4

theorem c991 : W m 459 1 5 → False :=
  by
    intro a0
    have u0 := (c969 h ·)
    have u1 := (c970 h ·)
    have u2 := (c971 h ·)
    have u3 := (c972 h ·)
    have u4 := (c973 h ·)
    exact c652 h a0 u0 u1 u2 u3 u4

theorem c992 : W m 458 1 5 → False :=
  by
    intro a0
    have u0 := (c970 h ·)
    have u1 := (c973 h ·)
    have u2 := (c971 h ·)
    have u3 := (c972 h ·)
    exact c531 h a0 u0 u2 u3 u1

theorem c993 : W m 456 1 5 → False :=
  by
    intro a0
    have u0 := (c972 h ·)
    have u1 := (c973 h ·)
    exact c206 h a0 u0 u1

theorem c994 : ¬ W m 432 1 4 → False :=
  by
    intro a0
    have u0 := (c973 h ·)
    have u1 := (c975 h ·)
    exact c252 h a0 u0 u1

theorem c995 : ¬ W m 440 1 4 → False :=
  by
    intro a0
    have u0 := (c973 h ·)
    have u1 := (c975 h ·)
    exact c374 h a0 u0 u1

theorem c996 : W m 416 2 5 → False :=
  by
    intro a0
    have u0 := (c976 h ·)
    exact c195 h u0 a0

theorem c997 : E m 1 3 5 → E m 2 3 4 → False :=
  by
    intro a0 a1
    have u0 := (c980 h ·)
    have u1 := (c984 h ·)
    have u2 := (c455 h a0 · u0)
    have u3 := (c717 h a0 · u1)
    have u4 := (c725 h a1 · u3)
    exact c912 h u4 u2 u3

theorem c998 : ¬ E m 1 4 5 → E m 2 3 4 → False :=
  by
    intro a0 a1
    have u0 := (c977 h ·)
    have u1 := (c979 h ·)
    have u2 := (c997 h · a1)
    have u3 := (c138 h a1 ·)
    have u4 := (c125 h a1 ·)
    have u5 := (c260 h u0 · a0)
    have u6 := (c391 h u1 · u2 a0)
    have u7 := (c265 h u5 · u3)
    have u8 := (c406 h u6 · u4 u3)
    have u9 := yes (c270 h u7 ·)
    exact c412 h u9 u8

theorem c999 : E m 2 3 4 → False :=
  by
    intro a0
    have u0 := yes (c994 h ·)
    have u1 := (c979 h ·)
    have u2 := yes (c968 h ·)
    have u3 := yes (c998 h · a0)
    have u4 := yes (c255 h u3 · u0)
    have u5 := (c380 h u3 · u1)
    have u6 := (c888 h u2 u4 ·)
    have u7 := (c393 h a0 · u5)
    have u8 := yes (c415 h u6 ·)
    exact c408 h u8 u7 u6

theorem c1000 : E m 1 4 5 → False :=
  by
    intro a0
    have u0 := (c993 h ·)
    have u1 := yes (c994 h ·)
    have u2 := (c978 h ·)
    have u3 := (c980 h ·)
    have u4 := (c984 h ·)
    have u5 := (c988 h ·)
    have u6 := yes (c968 h ·)
    have u7 := (c999 h ·)
    have u8 := yes (c981 h ·)
    have u9 := yes (c982 h ·)
    have u10 := (c975 h ·)
    have u11 := (c973 h ·)
    have u12 := (c77 h · a0)
    have u13 := (c81 h · a0)
    have u14 := (c86 h · a0)
    have u15 := (c90 h · a0)
    have u16 := (c209 h a0 · u0)
    have u17 := yes (c255 h a0 · u1)
    have u18 := (c304 h a0 · u2)
    have u19 := (c458 h a0 · u3)
    have u20 := (c719 h a0 · u4)
    have u21 := (c872 h a0 · u5)
    have u22 := (c888 h u6 u17 ·)
    have u23 := yes (c884 h u7 u18 u16 u17 u21 ·)
    have u24 := (c411 h · u22)
    have u25 := (c413 h · u22)
    have u26 := (c171 h u23 ·)
    have u27 := (c172 h u23 ·)
    have u28 := yes (c477 h u23 ·)
    have u29 := (c637 h u23 ·)
    have u30 := (c492 h · u24 u25 u26 u27)
    have u31 := (c470 h · u28 u19)
    have u32 := yes (c475 h u19 u28 · u7)
    have u33 := (c472 h · u28 u19)
    have u34 := (c136 h u32 ·)
    have u35 := (c137 h u32 ·)
    have u36 := (c724 h u32 · u20)
    have u37 := (c491 h · u30 u31 u33 u34 u35)
    have u38 := (c635 h · u29 u31 u33 u34 u35)
    have u39 := yes (c731 h u36 ·)
    have u40 := (c488 h a0 u37 · u8)
    have u41 := (c629 h a0 u38 · u9)
    have u42 := yes (c525 h u39 ·)
    have u43 := (c484 h · u40)
    have u44 := (c617 h · u41)
    have u45 := yes (c524 h u32 u42 ·)
    have u46 := yes (c486 h u40 u11 u10 u43 ·)
    have u47 := yes (c521 h · u45 u12 u13 u14 u15)
    have u48 := (c23 h · u46)
    have u49 := (c29 h · u46)
    have u50 := (c33 h · u46)
    exact c517 h u47 u48 u49 u50 u44

theorem c1001 : W m 432 2 5 → False :=
  by
    intro a0
    have u0 := (c1000 h ·)
    have u1 := (c977 h ·)
    exact c260 h u1 a0 u0

theorem c1002 : W m 456 1 3 → E m 2 4 5 → ¬ E m 1 3 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c999 h ·)
    have u1 := (c986 h ·)
    have u2 := (c991 h ·)
    have u3 := (c980 h ·)
    have u4 := (c987 h ·)
    have u5 := (c1000 h ·)
    have u6 := (c979 h ·)
    have u7 := (c391 h u6 · a2 u5)
    have u8 := (c397 h a1 · u7)
    have u9 := yes (c415 h u8 ·)
    have u10 := yes (c831 h u9 ·)
    have u11 := yes (c477 h u9 ·)
    have u12 := yes (c471 h a1 u11 ·)
    have u13 := yes (c464 h u3 u12 · a2 u5)
    have u14 := (c814 h u13 · u4)
    have u15 := (c160 h · u9)
    have u16 := (c167 h · u9)
    have u17 := (c243 h · u15 u16)
    have u18 := (c134 h · a1)
    have u19 := (c57 h · u13)
    have u20 := (c59 h · u13)
    have u21 := yes (c666 h u9 ·)
    have u22 := yes (c662 h a1 u21 ·)
    have u23 := yes (c656 h u13 u22 · u2)
    have u24 := (c648 h · u23)
    have u25 := (c647 h · u23)
    have u26 := yes (c229 h · u25 u24)
    have u27 := yes (c235 h u26 · u19 u20)
    have u28 := yes (c238 h u27 u17 · u18)
    have u29 := yes (c823 h u28 u10 u14 ·)
    have u30 := yes (c764 h u9 ·)
    have u31 := yes (c760 h a1 u30 ·)
    have u32 := yes (c756 h u13 u31 · u1)
    have u33 := yes (c754 h u32 ·)
    have u34 := (c0 h u33 ·)
    have u35 := (c147 h · a1)
    have u36 := (c218 h u9 ·)
    have u37 := (c214 h · u36 u0 u35)
    have u38 := (c202 h · a0)
    have u39 := yes (c210 h a0 u37 · a2)
    have u40 := (c811 h · u34 u24 u38)
    exact c815 h u39 u29 u40

theorem c1003 : E m 2 4 5 → ¬ E m 1 3 5 → False :=
  by
    intro a0 a1
    have u0 := (c979 h ·)
    have u1 := (c1000 h ·)
    have u2 := (c980 h ·)
    have u3 := (c991 h ·)
    have u4 := (c986 h ·)
    have u5 := (c987 h ·)
    have u6 := (c972 h ·)
    have u7 := (c391 h u0 · a1 u1)
    have u8 := (c134 h · a0)
    have u9 := (c397 h a0 · u7)
    have u10 := yes (c415 h u9 ·)
    have u11 := (c160 h · u10)
    have u12 := (c167 h · u10)
    have u13 := yes (c477 h u10 ·)
    have u14 := yes (c665 h u10 ·)
    have u15 := yes (c666 h u10 ·)
    have u16 := yes (c764 h u10 ·)
    have u17 := yes (c831 h u10 ·)
    have u18 := (c243 h · u11 u12)
    have u19 := yes (c471 h a0 u13 ·)
    have u20 := yes (c662 h a0 u15 ·)
    have u21 := yes (c760 h a0 u16 ·)
    have u22 := yes (c464 h u2 u19 · a1 u1)
    have u23 := (c57 h · u22)
    have u24 := (c59 h · u22)
    have u25 := (c655 h u22 · u3)
    have u26 := yes (c656 h u22 u20 · u3)
    have u27 := yes (c756 h u22 u21 · u4)
    have u28 := (c814 h u22 · u5)
    have u29 := (c647 h · u26)
    have u30 := (c648 h · u26)
    have u31 := yes (c754 h u27 ·)
    have u32 := yes (c229 h · u29 u30)
    have u33 := (c644 h u31 ·)
    have u34 := yes (c235 h u32 · u23 u24)
    have u35 := yes (c238 h u34 u18 · u8)
    have u36 := yes (c823 h u35 u17 u28 ·)
    have u37 := yes (c661 h u35 u14 u25 ·)
    have u38 := (c1002 h · a0 a1)
    have u39 := yes (c204 h u38 · u6)
    have u40 := (c650 h u39 ·)
    have u41 := (c807 h u39 ·)
    have u42 := (c654 h · u37 u33 u40)
    exact c822 h u41 u36 u42 u23

theorem c1004 : E m 1 1 3 → E m 0 3 4 → ¬ E m 1 3 5 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c995 h ·)
    have u1 := (c999 h ·)
    have u2 := yes (c989 h ·)
    have u3 := (c1001 h ·)
    have u4 := (c1000 h ·)
    have u5 := (c979 h ·)
    have u6 := (c1003 h · a2)
    have u7 := (c391 h u5 · a2 u4)
    have u8 := (c265 h u3 · u6)
    have u9 := yes (c270 h u8 ·)
    have u10 := yes (c412 h u9 ·)
    have u11 := yes (c406 h u7 u10 · u6)
    have u12 := (c879 h u9 ·)
    have u13 := (c876 h u11 u12 ·)
    have u14 := yes (c861 h a1 ·)
    have u15 := (c871 h · u13 u14 u2)
    have u16 := (c169 h · u9)
    have u17 := (c927 h a1 u16 · u0 u1)
    have u18 := (c67 h a0 ·)
    have u19 := (c68 h a0 ·)
    exact c874 h u14 u13 u17 a2 u15 u18 u19

theorem c1005 : E m 1 2 3 → E m 0 3 4 → ¬ E m 1 3 5 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c995 h ·)
    have u1 := (c999 h ·)
    have u2 := yes (c989 h ·)
    have u3 := (c1001 h ·)
    have u4 := (c1000 h ·)
    have u5 := (c979 h ·)
    have u6 := (c1003 h · a2)
    have u7 := (c391 h u5 · a2 u4)
    have u8 := (c265 h u3 · u6)
    have u9 := yes (c270 h u8 ·)
    have u10 := yes (c412 h u9 ·)
    have u11 := yes (c406 h u7 u10 · u6)
    have u12 := (c879 h u9 ·)
    have u13 := (c876 h u11 u12 ·)
    have u14 := yes (c861 h a1 ·)
    have u15 := (c871 h · u13 u14 u2)
    have u16 := (c169 h · u9)
    have u17 := (c927 h a1 u16 · u0 u1)
    have u18 := (c72 h a0 ·)
    have u19 := (c73 h a0 ·)
    exact c874 h u14 u13 u17 a2 u15 u18 u19

theorem c1006 : E m 0 3 4 → ¬ E m 1 3 5 → False :=
  by
    intro a0 a1
    have u0 := (c1000 h ·)
    have u1 := (c979 h ·)
    have u2 := (c1001 h ·)
    have u3 := (c999 h ·)
    have u4 := (c1003 h · a1)
    have u5 := (c265 h u2 · u4)
    have u6 := yes (c270 h u5 ·)
    have u7 := yes (c412 h u6 ·)
    have u8 := (c391 h u1 · a1 u0)
    have u9 := yes (c406 h u8 u7 · u4)
    have u10 := yes (c395 h u9 u7 · u8)
    have u11 := (c121 h · u9)
    have u12 := (c169 h · u6)
    have u13 := (c228 h a0 ·)
    have u14 := (c341 h a0 ·)
    have u15 := (c1004 h · a0 a1)
    have u16 := (c1005 h · a0 a1)
    have u17 := (c346 h u14 · u15 u16)
    have u18 := (c236 h u13 · u16)
    exact c919 h u11 u17 u18 u10 u12 u3

theorem c1007 : ¬ W m 492 2 3 → ¬ E m 1 3 5 → False :=
  by
    intro a0 a1
    have u0 := (c1000 h ·)
    have u1 := (c979 h ·)
    have u2 := (c1001 h ·)
    have u3 := (c999 h ·)
    have u4 := yes (c995 h ·)
    have u5 := (c975 h ·)
    have u6 := (c973 h ·)
    have u7 := (c974 h ·)
    have u8 := (c972 h ·)
    have u9 := (c1003 h · a1)
    have u10 := (c265 h u2 · u9)
    have u11 := yes (c270 h u10 ·)
    have u12 := (c169 h · u11)
    have u13 := (c189 h · u12)
    have u14 := (c188 h · u13 u3)
    have u15 := (c1006 h · a1)
    have u16 := yes (c184 h · u15)
    have u17 := yes (c187 h u16 u14 ·)
    have u18 := (c69 h · u17)
    have u19 := (c64 h · u17)
    have u20 := (c61 h · u17)
    have u21 := yes (c230 h · u15)
    have u22 := (c391 h u1 · a1 u0)
    have u23 := yes (c412 h u11 ·)
    have u24 := yes (c406 h u22 u23 · u9)
    have u25 := (c121 h · u24)
    have u26 := (c116 h · u24)
    have u27 := (c112 h · u24)
    have u28 := (c879 h u11 ·)
    have u29 := (c876 h u24 u28 ·)
    have u30 := (c239 h a0 · u25)
    have u31 := (c234 h u17 a0 u21 ·)
    have u32 := yes (c244 h u30 ·)
    have u33 := (c227 h · u31)
    have u34 := yes (c420 h u32 ·)
    have u35 := yes (c920 h u33 u15 · u12 u7 u17 u4 u3)
    have u36 := yes (c419 h · u34 u27 u26 u25)
    have u37 := (c1 h · u35)
    have u38 := (c28 h u35 ·)
    have u39 := (c29 h u35 ·)
    have u40 := yes (c418 h · u36 u20 u19 u18)
    have u41 := yes (c867 h · u6 u5 u38 u39)
    have u42 := (c416 h · u40)
    have u43 := yes (c417 h u40 · u37 u42)
    have u44 := (c869 h u17 u29 · u41)
    have u45 := (c11 h u43 ·)
    have u46 := (c12 h u43 ·)
    exact c866 h u44 u15 u8 u7 u45 u46

theorem c1008 : ¬ E m 1 3 5 → False :=
  by
    intro a0
    have u0 := (c979 h ·)
    have u1 := (c1001 h ·)
    have u2 := (c972 h ·)
    have u3 := (c974 h ·)
    have u4 := (c999 h ·)
    have u5 := (c1000 h ·)
    have u6 := (c992 h ·)
    have u7 := (c990 h ·)
    have u8 := (c391 h u0 · a0 u5)
    have u9 := (c1003 h · a0)
    have u10 := (c265 h u1 · u9)
    have u11 := yes (c270 h u10 ·)
    have u12 := (c166 h · u11)
    have u13 := (c168 h · u11)
    have u14 := (c169 h · u11)
    have u15 := (c365 h u11 ·)
    have u16 := yes (c412 h u11 ·)
    have u17 := yes (c541 h u11 ·)
    have u18 := yes (c616 h u11 ·)
    have u19 := yes (c437 h · u12 u13 u14)
    have u20 := (c189 h · u14)
    have u21 := yes (c406 h u8 u16 · u9)
    have u22 := (c188 h · u20 u4)
    have u23 := (c1006 h · a0)
    have u24 := yes (c184 h · u23)
    have u25 := yes (c360 h · u23 u2 u3)
    have u26 := yes (c187 h u24 u22 ·)
    have u27 := yes (c361 h u26 · u25)
    have u28 := yes (c364 h u27 u15 u9 ·)
    have u29 := (c130 h · u28)
    have u30 := (c135 h · u28)
    have u31 := yes (c434 h · u19 u29 u30 u4)
    have u32 := yes (c1007 h · a0)
    have u33 := yes (c233 h u26 u32 ·)
    have u34 := yes (c231 h u33 · u23)
    have u35 := (c6 h · u34)
    have u36 := (c423 h u34 ·)
    have u37 := (c528 h u34 ·)
    have u38 := (c529 h u34 ·)
    have u39 := (c611 h u34 ·)
    have u40 := yes (c428 h u26 u31 · u36)
    have u41 := (c533 h u26 · u38)
    have u42 := (c614 h u26 · u39)
    have u43 := yes (c425 h u40 · u35)
    have u44 := yes (c537 h u21 u17 u41 ·)
    have u45 := yes (c615 h u21 u18 u42 ·)
    have u46 := (c610 h u43 ·)
    have u47 := (c532 h · u44 u37 u6)
    have u48 := yes (c536 h u6 u44 · u47 a0 u5)
    exact c613 h u48 u45 u46 u7

theorem c1009 : E m 1 0 3 → False :=
  by
    intro a0
    have u0 := yes (c1008 h ·)
    exact c62 h a0 u0

theorem c1010 : E m 1 1 3 → False :=
  by
    intro a0
    have u0 := yes (c1008 h ·)
    exact c65 h a0 u0

theorem c1011 : E m 1 2 3 → False :=
  by
    intro a0
    have u0 := yes (c1008 h ·)
    exact c70 h a0 u0

theorem c1012 : E m 1 3 4 → False :=
  by
    intro a0
    have u0 := yes (c1008 h ·)
    exact c74 h a0 u0

theorem c1013 : W m 444 2 3 → False :=
  by
    intro a0
    have u0 := yes (c1008 h ·)
    have u1 := (c980 h ·)
    exact c455 h u0 a0 u1

theorem c1014 : W m 434 2 3 → False :=
  by
    intro a0
    have u0 := yes (c1008 h ·)
    have u1 := (c983 h ·)
    exact c683 h u0 a0 u1

theorem c1015 : W m 446 2 3 → False :=
  by
    intro a0
    have u0 := yes (c1008 h ·)
    have u1 := (c984 h ·)
    exact c717 h u0 a0 u1

theorem c1016 : W m 430 2 3 → False :=
  by
    intro a0
    have u0 := yes (c1008 h ·)
    have u1 := (c987 h ·)
    exact c818 h u0 a0 u1

theorem c1017 : E m 2 3 5 → False :=
  by
    intro a0
    have u0 := (c1015 h ·)
    have u1 := (c1013 h ·)
    exact c911 h a0 u1 u0

theorem c1018 : ¬ W m 446 3 3 → False :=
  by
    intro a0
    have u0 := (c1015 h ·)
    have u1 := (c1013 h ·)
    exact c912 h a0 u1 u0

theorem c1019 : E m 2 3 6 → False :=
  by
    intro a0
    have u0 := yes (c1018 h ·)
    have u1 := (c1015 h ·)
    exact c728 h a0 u0 u1

theorem c1020 : E m 0 2 4 → ¬ E m 0 3 4 → False :=
  by
    intro a0 a1
    have u0 := (c972 h ·)
    have u1 := (c974 h ·)
    have u2 := (c1019 h ·)
    have u3 := yes (c982 h ·)
    have u4 := (c983 h ·)
    have u5 := yes (c1008 h ·)
    have u6 := (c996 h ·)
    have u7 := (c1017 h ·)
    have u8 := (c1012 h ·)
    have u9 := (c999 h ·)
    have u10 := (c1013 h ·)
    have u11 := (c1014 h ·)
    have u12 := yes (c184 h · a1)
    have u13 := yes (c187 h u12 · u8)
    have u14 := yes (c188 h u13 · u9)
    have u15 := yes (c189 h u14 ·)
    have u16 := yes (c476 h u15 ·)
    have u17 := yes (c474 h u10 u16 ·)
    have u18 := (c300 h · a1)
    have u19 := (c169 h u15 ·)
    have u20 := yes (c270 h · u19)
    have u21 := (c165 h u15 ·)
    have u22 := yes (c322 h · u21 u19)
    have u23 := yes (c886 h · u7 u6 u18 u22 u20)
    have u24 := (c636 h u15 ·)
    have u25 := (c123 h u17 ·)
    have u26 := (c124 h u17 ·)
    have u27 := (c634 h · u24 u9 u7 u2 u25 u26)
    have u28 := (c628 h u5 u27 · u3)
    have u29 := (c620 h · u28)
    have u30 := yes (c624 h u28 a1 u0 u1 u29 ·)
    have u31 := (c17 h · u30)
    have u32 := (c15 h · u30)
    have u33 := (c677 h · u32 u31)
    have u34 := (c684 h u5 · u33 u4)
    have u35 := (c694 h u23 · u34)
    have u36 := yes (c699 h u15 · u35)
    have u37 := yes (c691 h u17 u36 · u11)
    have u38 := yes (c282 h · a1)
    have u39 := yes (c289 h u38 · u8)
    have u40 := (c167 h · u15)
    have u41 := (c160 h · u15)
    have u42 := (c294 h · u41 u40)
    have u43 := (c290 h u17 u42 · u39)
    have u44 := (c4 h · a0)
    have u45 := (c24 h · a0)
    have u46 := (c668 h a0 ·)
    have u47 := yes (c280 h · u44 u32 u45)
    have u48 := yes (c688 h u46 u37 ·)
    exact c284 h u48 u43 u47

theorem c1021 : ¬ E m 0 3 4 → False :=
  by
    intro a0
    have u0 := (c1013 h ·)
    have u1 := (c1016 h ·)
    have u2 := (c999 h ·)
    have u3 := (c1012 h ·)
    have u4 := (c975 h ·)
    have u5 := (c1000 h ·)
    have u6 := yes (c184 h · a0)
    have u7 := yes (c187 h u6 · u3)
    have u8 := yes (c188 h u7 · u2)
    have u9 := yes (c189 h u8 ·)
    have u10 := yes (c242 h u9 ·)
    have u11 := (c445 h u9 ·)
    have u12 := yes (c476 h u9 ·)
    have u13 := yes (c831 h u9 ·)
    have u14 := yes (c474 h u0 u12 ·)
    have u15 := (c110 h u14 ·)
    have u16 := yes (c823 h u14 u13 · u1)
    have u17 := yes (c240 h · u10 u15 u2)
    have u18 := (c1020 h · a0)
    have u19 := (c231 h · u18 a0)
    have u20 := yes (c237 h u19 u17 · u3)
    have u21 := (c87 h u20 ·)
    have u22 := (c88 h u20 ·)
    have u23 := (c89 h u20 ·)
    have u24 := yes (c813 h u20 u16 ·)
    have u25 := (c929 h · u11 u23 u22 u21 u5 u4)
    exact c811 h u24 u25 u18 a0

theorem c1022 : W m 494 1 3 → False :=
  by
    intro a0
    have u0 := yes (c1021 h ·)
    exact c341 h u0 a0

theorem c1023 : W m 495 1 3 → False :=
  by
    intro a0
    have u0 := yes (c1021 h ·)
    exact c515 h u0 a0

theorem c1024 : ¬ W m 248 1 3 → False :=
  by
    intro a0
    have u0 := yes (c1021 h ·)
    exact c733 h u0 a0

theorem c1025 : W m 494 2 3 → False :=
  by
    intro a0
    have u0 := (c1022 h ·)
    have u1 := (c1011 h ·)
    have u2 := (c1010 h ·)
    exact c346 h u0 a0 u2 u1

theorem c1026 : W m 495 2 3 → False :=
  by
    intro a0
    have u0 := (c1023 h ·)
    have u1 := (c1009 h ·)
    have u2 := (c1010 h ·)
    have u3 := (c1011 h ·)
    exact c520 h u0 a0 u1 u2 u3

theorem c1027 : ¬ W m 248 2 3 → False :=
  by
    intro a0
    have u0 := yes (c1024 h ·)
    have u1 := yes (c985 h ·)
    have u2 := yes (c1008 h ·)
    exact c745 h u2 a0 u0 u1

theorem c1028 : E m 2 2 3 → False :=
  by
    intro a0
    have u0 := (c1026 h ·)
    have u1 := (c1025 h ·)
    exact c904 h a0 u1 u0

theorem c1029 : W m 444 3 3 → False :=
  by
    intro a0
    have u0 := (c1028 h ·)
    have u1 := (c1013 h ·)
    exact c474 h u1 a0 u0

theorem c1030 : ¬ E m 2 1 3 → False :=
  by
    intro a0
    have u0 := (c1028 h ·)
    have u1 := yes (c1018 h ·)
    have u2 := (c1015 h ·)
    exact c729 h u2 u1 a0 u0

theorem c1031 : E m 3 3 4 → False :=
  by
    intro a0
    have u0 := (c1029 h ·)
    exact c476 h a0 u0

theorem c1032 : E m 3 3 5 → False :=
  by
    intro a0
    have u0 := (c1029 h ·)
    exact c478 h a0 u0

theorem c1033 : E m 3 3 6 → False :=
  by
    intro a0
    have u0 := (c1029 h ·)
    exact c479 h a0 u0

theorem c1034 : ¬ E m 3 2 3 → False :=
  by
    intro a0
    have u0 := (c1029 h ·)
    exact c481 h u0 a0

theorem c1035 : E m 2 3 7 → False :=
  by
    intro a0
    have u0 := yes (c1030 h ·)
    exact c118 h u0 a0

theorem c1036 : E m 2 3 8 → False :=
  by
    intro a0
    have u0 := yes (c1030 h ·)
    exact c119 h u0 a0

theorem c1037 : E m 3 3 7 → False :=
  by
    intro a0
    have u0 := yes (c1034 h ·)
    exact c163 h u0 a0

theorem c1038 : E m 3 3 8 → False :=
  by
    intro a0
    have u0 := yes (c1034 h ·)
    exact c164 h u0 a0

theorem c1039 : ¬ W m 248 3 3 → False :=
  by
    intro a0
    have u0 := (c1036 h ·)
    have u1 := yes (c1027 h ·)
    have u2 := (c999 h ·)
    have u3 := (c1019 h ·)
    have u4 := (c1035 h ·)
    have u5 := (c1017 h ·)
    exact c747 h u1 a0 u2 u5 u3 u4 u0

theorem c1040 : False :=
  by
    have u0 := (c1038 h ·)
    have u1 := yes (c1039 h ·)
    have u2 := (c1032 h ·)
    have u3 := (c1033 h ·)
    have u4 := (c1031 h ·)
    have u5 := (c1037 h ·)
    exact c750 h u1 u4 u2 u3 u5 u0

end DepthNineCase18

theorem Bounds.d9_prefix_18 : Bounds.d9_prefix_18.Statement := fun _ => DepthNineCase18.c1040
