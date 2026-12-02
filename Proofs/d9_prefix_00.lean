import Bounds.DepthNineStatements
open NinePrefix
namespace DepthNineCase00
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

private theorem finalYes {m : Layers} (h : (CompletesAt 0) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 0 x = r) (hi : i < 9) (one : outputOne x i) : W m r 4 i := by
  subst r
  exact (h x hx i hi).mpr one

private theorem finalNo {m : Layers} (h : (CompletesAt 0) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 0 x = r) (hi : i < 9) (zero : ¬ outputOne x i) : ¬ W m r 4 i := by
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
private theorem f0 (h : (CompletesAt 0) m) : ¬ W m 498 4 2 :=
  finalNo h (x := 159) (by decide) (by decide) (by decide) (by decide)

private theorem f1 (h : (CompletesAt 0) m) : W m 498 4 3 :=
  finalYes h (x := 159) (by decide) (by decide) (by decide) (by decide)

private theorem f2 (h : (CompletesAt 0) m) : ¬ W m 460 4 3 :=
  finalNo h (x := 110) (by decide) (by decide) (by decide) (by decide)

private theorem f3 (h : (CompletesAt 0) m) : W m 460 4 4 :=
  finalYes h (x := 110) (by decide) (by decide) (by decide) (by decide)

private theorem f4 (h : (CompletesAt 0) m) : ¬ W m 490 4 2 :=
  finalNo h (x := 175) (by decide) (by decide) (by decide) (by decide)

private theorem f5 (h : (CompletesAt 0) m) : W m 467 4 3 :=
  finalYes h (x := 407) (by decide) (by decide) (by decide) (by decide)

private theorem f6 (h : (CompletesAt 0) m) : W m 495 4 1 :=
  finalYes h (x := 495) (by decide) (by decide) (by decide) (by decide)

private theorem f7 (h : (CompletesAt 0) m) : ¬ W m 198 4 3 :=
  finalNo h (x := 198) (by decide) (by decide) (by decide) (by decide)

private theorem f8 (h : (CompletesAt 0) m) : ¬ W m 198 4 4 :=
  finalNo h (x := 198) (by decide) (by decide) (by decide) (by decide)

private theorem f9 (h : (CompletesAt 0) m) : ¬ W m 385 4 4 :=
  finalNo h (x := 259) (by decide) (by decide) (by decide) (by decide)

private theorem f10 (h : (CompletesAt 0) m) : ¬ W m 385 4 5 :=
  finalNo h (x := 259) (by decide) (by decide) (by decide) (by decide)

private theorem f11 (h : (CompletesAt 0) m) : ¬ W m 500 4 2 :=
  finalNo h (x := 95) (by decide) (by decide) (by decide) (by decide)

private theorem f12 (h : (CompletesAt 0) m) : ¬ W m 452 4 4 :=
  finalNo h (x := 71) (by decide) (by decide) (by decide) (by decide)

private theorem f13 (h : (CompletesAt 0) m) : W m 452 4 5 :=
  finalYes h (x := 71) (by decide) (by decide) (by decide) (by decide)

private theorem f14 (h : (CompletesAt 0) m) : ¬ W m 210 4 3 :=
  finalNo h (x := 150) (by decide) (by decide) (by decide) (by decide)

private theorem f15 (h : (CompletesAt 0) m) : ¬ W m 210 4 4 :=
  finalNo h (x := 150) (by decide) (by decide) (by decide) (by decide)

private theorem f16 (h : (CompletesAt 0) m) : W m 497 4 3 :=
  finalYes h (x := 287) (by decide) (by decide) (by decide) (by decide)

private theorem f17 (h : (CompletesAt 0) m) : W m 492 4 3 :=
  finalYes h (x := 111) (by decide) (by decide) (by decide) (by decide)

private theorem f18 (h : (CompletesAt 0) m) : ¬ W m 489 4 2 :=
  finalNo h (x := 303) (by decide) (by decide) (by decide) (by decide)

private theorem f19 (h : (CompletesAt 0) m) : ¬ W m 506 4 1 :=
  finalNo h (x := 191) (by decide) (by decide) (by decide) (by decide)

private theorem f20 (h : (CompletesAt 0) m) : ¬ W m 146 4 4 :=
  finalNo h (x := 146) (by decide) (by decide) (by decide) (by decide)

private theorem f21 (h : (CompletesAt 0) m) : ¬ W m 146 4 5 :=
  finalNo h (x := 146) (by decide) (by decide) (by decide) (by decide)

private theorem f22 (h : (CompletesAt 0) m) : W m 501 4 2 :=
  finalYes h (x := 351) (by decide) (by decide) (by decide) (by decide)

private theorem f23 (h : (CompletesAt 0) m) : W m 483 4 3 :=
  finalYes h (x := 399) (by decide) (by decide) (by decide) (by decide)

private theorem f24 (h : (CompletesAt 0) m) : ¬ W m 484 4 3 :=
  finalNo h (x := 79) (by decide) (by decide) (by decide) (by decide)

private theorem f25 (h : (CompletesAt 0) m) : W m 484 4 4 :=
  finalYes h (x := 79) (by decide) (by decide) (by decide) (by decide)

private theorem f26 (h : (CompletesAt 0) m) : ¬ W m 502 4 1 :=
  finalNo h (x := 223) (by decide) (by decide) (by decide) (by decide)

private theorem f27 (h : (CompletesAt 0) m) : W m 502 4 2 :=
  finalYes h (x := 223) (by decide) (by decide) (by decide) (by decide)

private theorem f28 (h : (CompletesAt 0) m) : ¬ W m 68 4 5 :=
  finalNo h (x := 68) (by decide) (by decide) (by decide) (by decide)

private theorem f29 (h : (CompletesAt 0) m) : ¬ W m 68 4 6 :=
  finalNo h (x := 68) (by decide) (by decide) (by decide) (by decide)

private theorem f30 (h : (CompletesAt 0) m) : W m 499 4 2 :=
  finalYes h (x := 415) (by decide) (by decide) (by decide) (by decide)

private theorem f31 (h : (CompletesAt 0) m) : ¬ W m 499 4 1 :=
  finalNo h (x := 415) (by decide) (by decide) (by decide) (by decide)

private theorem f32 (h : (CompletesAt 0) m) : ¬ W m 486 4 2 :=
  finalNo h (x := 207) (by decide) (by decide) (by decide) (by decide)

private theorem f33 (h : (CompletesAt 0) m) : ¬ W m 212 4 4 :=
  finalNo h (x := 86) (by decide) (by decide) (by decide) (by decide)

private theorem f34 (h : (CompletesAt 0) m) : ¬ W m 466 4 3 :=
  finalNo h (x := 151) (by decide) (by decide) (by decide) (by decide)

private theorem f35 (h : (CompletesAt 0) m) : ¬ W m 472 4 3 :=
  finalNo h (x := 62) (by decide) (by decide) (by decide) (by decide)

private theorem f36 (h : (CompletesAt 0) m) : W m 472 4 4 :=
  finalYes h (x := 62) (by decide) (by decide) (by decide) (by decide)

private theorem f37 (h : (CompletesAt 0) m) : W m 472 4 5 :=
  finalYes h (x := 62) (by decide) (by decide) (by decide) (by decide)

private theorem f38 (h : (CompletesAt 0) m) : W m 485 4 3 :=
  finalYes h (x := 335) (by decide) (by decide) (by decide) (by decide)

private theorem f39 (h : (CompletesAt 0) m) : ¬ W m 474 4 2 :=
  finalNo h (x := 190) (by decide) (by decide) (by decide) (by decide)

private theorem f40 (h : (CompletesAt 0) m) : W m 474 4 4 :=
  finalYes h (x := 190) (by decide) (by decide) (by decide) (by decide)

private theorem f41 (h : (CompletesAt 0) m) : W m 474 4 3 :=
  finalYes h (x := 190) (by decide) (by decide) (by decide) (by decide)

private theorem f42 (h : (CompletesAt 0) m) : W m 470 4 4 :=
  finalYes h (x := 215) (by decide) (by decide) (by decide) (by decide)

private theorem f43 (h : (CompletesAt 0) m) : W m 470 4 3 :=
  finalYes h (x := 215) (by decide) (by decide) (by decide) (by decide)

private theorem f44 (h : (CompletesAt 0) m) : W m 494 4 2 :=
  finalYes h (x := 239) (by decide) (by decide) (by decide) (by decide)

private theorem f45 (h : (CompletesAt 0) m) : ¬ W m 482 4 3 :=
  finalNo h (x := 143) (by decide) (by decide) (by decide) (by decide)

private theorem f46 (h : (CompletesAt 0) m) : ¬ W m 386 4 5 :=
  finalNo h (x := 131) (by decide) (by decide) (by decide) (by decide)

private theorem f47 (h : (CompletesAt 0) m) : ¬ W m 364 4 3 :=
  finalNo h (x := 109) (by decide) (by decide) (by decide) (by decide)

private theorem f48 (h : (CompletesAt 0) m) : W m 487 4 2 :=
  finalYes h (x := 463) (by decide) (by decide) (by decide) (by decide)

private theorem f49 (h : (CompletesAt 0) m) : ¬ W m 387 4 4 :=
  finalNo h (x := 387) (by decide) (by decide) (by decide) (by decide)

private theorem f50 (h : (CompletesAt 0) m) : ¬ W m 488 4 3 :=
  finalNo h (x := 47) (by decide) (by decide) (by decide) (by decide)

private theorem f51 (h : (CompletesAt 0) m) : ¬ W m 325 4 4 :=
  finalNo h (x := 325) (by decide) (by decide) (by decide) (by decide)

private theorem f52 (h : (CompletesAt 0) m) : W m 491 4 2 :=
  finalYes h (x := 431) (by decide) (by decide) (by decide) (by decide)

private theorem f53 (h : (CompletesAt 0) m) : W m 493 4 2 :=
  finalYes h (x := 367) (by decide) (by decide) (by decide) (by decide)

private theorem f54 (h : (CompletesAt 0) m) : ¬ W m 456 4 4 :=
  finalNo h (x := 46) (by decide) (by decide) (by decide) (by decide)

private theorem f55 (h : (CompletesAt 0) m) : ¬ W m 450 4 4 :=
  finalNo h (x := 135) (by decide) (by decide) (by decide) (by decide)

private theorem f56 (h : (CompletesAt 0) m) : ¬ W m 130 4 6 :=
  finalNo h (x := 130) (by decide) (by decide) (by decide) (by decide)

private theorem f57 (h : (CompletesAt 0) m) : ¬ W m 257 4 6 :=
  finalNo h (x := 257) (by decide) (by decide) (by decide) (by decide)

private theorem b0 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 3) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b1 {t : Nat} (lim : 1 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a1 : ¬ E m t 1 2) : False := by
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b2 {t : Nat} (lim : 1 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b3 {t : Nat} (lim : 1 ≤ m.partner t 1 ∧ m.partner t 1 < 1) : False := by
  omega

private theorem b4 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 3) (a3 : ¬ E m t 2 3) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b5 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 3) : False := by
  omega

private theorem b6 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 5) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b7 {t : Nat} (lim : 2 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b8 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 5) (a5 : ¬ E m t 4 5) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b9 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 5) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b10 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 4) (a4 : ¬ E m t 3 4) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b11 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 4) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b12 {t : Nat} (lim : 0 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a0 : ¬ E m t 0 2) (a1 : ¬ E m t 1 2) : False := by
  have h0 : m.partner t 2 ≠ 0 := fun v => a0 ((show E m t 2 0 from (edge m (by decide : 2 < 9)).mpr v))
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b13 {t : Nat} (lim : 0 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a0 : ¬ E m t 0 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h0 : m.partner t 3 ≠ 0 := fun v => a0 ((show E m t 3 0 from (edge m (by decide : 3 < 9)).mpr v))
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b14 {t : Nat} (lim : 0 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a0 : ¬ E m t 0 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h0 : m.partner t 4 ≠ 0 := fun v => a0 ((show E m t 4 0 from (edge m (by decide : 4 < 9)).mpr v))
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b15 {t : Nat} (lim : 0 ≤ m.partner t 1 ∧ m.partner t 1 < 1) (a0 : ¬ E m t 0 1) : False := by
  have h0 : m.partner t 1 ≠ 0 := fun v => a0 ((show E m t 1 0 from (edge m (by decide : 1 < 9)).mpr v))
  omega

private theorem b16 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 8) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) (a5 : ¬ E m t 1 5) (a6 : ¬ E m t 1 6) (a7 : ¬ E m t 1 7) (a8 : ¬ E m t 1 8) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  have h5 : m.partner t 1 ≠ 5 := fun v => a5 ((edge m (by decide : 1 < 9)).mpr v)
  have h6 : m.partner t 1 ≠ 6 := fun v => a6 ((edge m (by decide : 1 < 9)).mpr v)
  have h7 : m.partner t 1 ≠ 7 := fun v => a7 ((edge m (by decide : 1 < 9)).mpr v)
  have h8 : m.partner t 1 ≠ 8 := fun v => a8 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b17 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 8) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) (a7 : ¬ E m t 3 7) (a8 : ¬ E m t 3 8) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  have h7 : m.partner t 3 ≠ 7 := fun v => a7 ((edge m (by decide : 3 < 9)).mpr v)
  have h8 : m.partner t 3 ≠ 8 := fun v => a8 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b18 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 6) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b19 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 6) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b20 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 6) (a6 : ¬ E m t 5 6) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b21 {t : Nat} (lim : 2 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b22 {t : Nat} (lim : 2 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a2 : ¬ E m t 2 3) : False := by
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b23 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 4) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) (a3 : ¬ E m t 0 3) (a4 : ¬ E m t 0 4) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  have h3 : m.partner t 0 ≠ 3 := fun v => a3 ((edge m (by decide : 0 < 9)).mpr v)
  have h4 : m.partner t 0 ≠ 4 := fun v => a4 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b24 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 2) (a2 : ¬ E m t 1 2) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b25 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 8) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) (a6 : ¬ E m t 2 6) (a7 : ¬ E m t 2 7) (a8 : ¬ E m t 2 8) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  have h6 : m.partner t 2 ≠ 6 := fun v => a6 ((edge m (by decide : 2 < 9)).mpr v)
  have h7 : m.partner t 2 ≠ 7 := fun v => a7 ((edge m (by decide : 2 < 9)).mpr v)
  have h8 : m.partner t 2 ≠ 8 := fun v => a8 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b26 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 3) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) (a3 : ¬ E m t 0 3) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  have h3 : m.partner t 0 ≠ 3 := fun v => a3 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b27 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 4) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b28 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 5) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) (a5 : ¬ E m t 1 5) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  have h5 : m.partner t 1 ≠ 5 := fun v => a5 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b29 {t : Nat} (lim : 3 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b30 {t : Nat} (lim : 3 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a3 : ¬ E m t 3 4) : False := by
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b31 {t : Nat} (lim : 1 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a1 : ¬ E m t 1 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h1 : m.partner t 5 ≠ 1 := fun v => a1 ((show E m t 5 1 from (edge m (by decide : 5 < 9)).mpr v))
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b32 {t : Nat} (lim : 1 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b33 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 4) : False := by
  omega

private theorem b34 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 7) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) (a6 : ¬ E m t 2 6) (a7 : ¬ E m t 2 7) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  have h6 : m.partner t 2 ≠ 6 := fun v => a6 ((edge m (by decide : 2 < 9)).mpr v)
  have h7 : m.partner t 2 ≠ 7 := fun v => a7 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b35 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 7) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) (a7 : ¬ E m t 3 7) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  have h7 : m.partner t 3 ≠ 7 := fun v => a7 ((edge m (by decide : 3 < 9)).mpr v)
  omega

variable (h : (CompletesAt 0) m)
include h

theorem c0 : E m 0 0 1 → E m 0 1 3 → False :=
  fun a0 a1 => X 1 0 3 0 lt19 (by decide) a0 a1

theorem c1 : E m 0 0 1 → E m 0 1 4 → False :=
  fun a0 a1 => X 1 0 4 0 lt19 (by decide) a0 a1

theorem c2 : E m 0 0 1 → E m 0 1 5 → False :=
  fun a0 a1 => X 1 0 5 0 lt19 (by decide) a0 a1

theorem c3 : E m 0 0 1 → E m 0 1 8 → False :=
  fun a0 a1 => X 1 0 8 0 lt19 (by decide) a0 a1

theorem c4 : E m 0 1 2 → E m 0 1 3 → False :=
  fun a0 a1 => X 1 2 3 0 lt19 (by decide) a0 a1

theorem c5 : E m 0 1 2 → E m 0 1 4 → False :=
  fun a0 a1 => X 1 2 4 0 lt19 (by decide) a0 a1

theorem c6 : E m 0 1 2 → E m 0 1 5 → False :=
  fun a0 a1 => X 1 2 5 0 lt19 (by decide) a0 a1

theorem c7 : E m 0 1 3 → E m 0 1 4 → False :=
  fun a0 a1 => X 1 3 4 0 lt19 (by decide) a0 a1

theorem c8 : E m 0 1 3 → E m 0 1 5 → False :=
  fun a0 a1 => X 1 3 5 0 lt19 (by decide) a0 a1

theorem c9 : E m 0 0 2 → E m 0 2 3 → False :=
  fun a0 a1 => X 2 0 3 0 lt29 (by decide) a0 a1

theorem c10 : E m 0 0 2 → E m 0 2 4 → False :=
  fun a0 a1 => X 2 0 4 0 lt29 (by decide) a0 a1

theorem c11 : E m 0 1 2 → E m 0 2 3 → False :=
  fun a0 a1 => X 2 1 3 0 lt29 (by decide) a0 a1

theorem c12 : E m 0 1 2 → E m 0 2 4 → False :=
  fun a0 a1 => X 2 1 4 0 lt29 (by decide) a0 a1

theorem c13 : E m 0 1 2 → E m 0 2 5 → False :=
  fun a0 a1 => X 2 1 5 0 lt29 (by decide) a0 a1

theorem c14 : E m 0 1 2 → E m 0 2 6 → False :=
  fun a0 a1 => X 2 1 6 0 lt29 (by decide) a0 a1

theorem c15 : E m 0 1 2 → E m 0 2 7 → False :=
  fun a0 a1 => X 2 1 7 0 lt29 (by decide) a0 a1

theorem c16 : E m 0 1 2 → E m 0 2 8 → False :=
  fun a0 a1 => X 2 1 8 0 lt29 (by decide) a0 a1

theorem c17 : E m 0 2 3 → E m 0 2 4 → False :=
  fun a0 a1 => X 2 3 4 0 lt29 (by decide) a0 a1

theorem c18 : E m 0 0 3 → E m 0 1 3 → False :=
  fun a0 a1 => X 3 0 1 0 lt39 (by decide) a0 a1

theorem c19 : E m 0 0 3 → E m 0 2 3 → False :=
  fun a0 a1 => X 3 0 2 0 lt39 (by decide) a0 a1

theorem c20 : E m 0 0 3 → E m 0 3 4 → False :=
  fun a0 a1 => X 3 0 4 0 lt39 (by decide) a0 a1

theorem c21 : E m 0 1 3 → E m 0 2 3 → False :=
  fun a0 a1 => X 3 1 2 0 lt39 (by decide) a0 a1

theorem c22 : E m 0 1 3 → E m 0 3 4 → False :=
  fun a0 a1 => X 3 1 4 0 lt39 (by decide) a0 a1

theorem c23 : E m 0 1 3 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 1 5 0 lt39 (by decide) a0 a1

theorem c24 : E m 0 2 3 → E m 0 3 4 → False :=
  fun a0 a1 => X 3 2 4 0 lt39 (by decide) a0 a1

theorem c25 : E m 0 2 3 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 2 5 0 lt39 (by decide) a0 a1

theorem c26 : E m 0 3 4 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 4 5 0 lt39 (by decide) a0 a1

theorem c27 : E m 0 0 4 → E m 0 1 4 → False :=
  fun a0 a1 => X 4 0 1 0 lt49 (by decide) a0 a1

theorem c28 : E m 0 0 4 → E m 0 2 4 → False :=
  fun a0 a1 => X 4 0 2 0 lt49 (by decide) a0 a1

theorem c29 : E m 0 1 4 → E m 0 2 4 → False :=
  fun a0 a1 => X 4 1 2 0 lt49 (by decide) a0 a1

theorem c30 : E m 0 1 4 → E m 0 3 4 → False :=
  fun a0 a1 => X 4 1 3 0 lt49 (by decide) a0 a1

theorem c31 : E m 0 2 4 → E m 0 3 4 → False :=
  fun a0 a1 => X 4 2 3 0 lt49 (by decide) a0 a1

theorem c32 : E m 0 1 5 → E m 0 2 5 → False :=
  fun a0 a1 => X 5 1 2 0 lt59 (by decide) a0 a1

theorem c33 : E m 0 1 5 → E m 0 3 5 → False :=
  fun a0 a1 => X 5 1 3 0 lt59 (by decide) a0 a1

theorem c34 : E m 0 2 5 → E m 0 3 5 → False :=
  fun a0 a1 => X 5 2 3 0 lt59 (by decide) a0 a1

theorem c35 : E m 1 0 1 → E m 1 1 5 → False :=
  fun a0 a1 => X 1 0 5 1 lt19 (by decide) a0 a1

theorem c36 : E m 1 0 1 → E m 1 1 6 → False :=
  fun a0 a1 => X 1 0 6 1 lt19 (by decide) a0 a1

theorem c37 : E m 1 0 1 → E m 1 1 7 → False :=
  fun a0 a1 => X 1 0 7 1 lt19 (by decide) a0 a1

theorem c38 : E m 1 0 1 → E m 1 1 8 → False :=
  fun a0 a1 => X 1 0 8 1 lt19 (by decide) a0 a1

theorem c39 : E m 1 1 2 → E m 1 1 3 → False :=
  fun a0 a1 => X 1 2 3 1 lt19 (by decide) a0 a1

theorem c40 : E m 1 1 2 → E m 1 1 4 → False :=
  fun a0 a1 => X 1 2 4 1 lt19 (by decide) a0 a1

theorem c41 : E m 1 1 2 → E m 1 1 5 → False :=
  fun a0 a1 => X 1 2 5 1 lt19 (by decide) a0 a1

theorem c42 : E m 1 1 2 → E m 1 2 3 → False :=
  fun a0 a1 => X 2 1 3 1 lt29 (by decide) a0 a1

theorem c43 : E m 1 1 2 → E m 1 2 4 → False :=
  fun a0 a1 => X 2 1 4 1 lt29 (by decide) a0 a1

theorem c44 : E m 1 1 2 → E m 1 2 5 → False :=
  fun a0 a1 => X 2 1 5 1 lt29 (by decide) a0 a1

theorem c45 : E m 1 1 2 → E m 1 2 6 → False :=
  fun a0 a1 => X 2 1 6 1 lt29 (by decide) a0 a1

theorem c46 : E m 1 1 2 → E m 1 2 7 → False :=
  fun a0 a1 => X 2 1 7 1 lt29 (by decide) a0 a1

theorem c47 : E m 1 1 2 → E m 1 2 8 → False :=
  fun a0 a1 => X 2 1 8 1 lt29 (by decide) a0 a1

theorem c48 : E m 1 2 3 → E m 1 2 4 → False :=
  fun a0 a1 => X 2 3 4 1 lt29 (by decide) a0 a1

theorem c49 : E m 1 0 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 0 4 1 lt39 (by decide) a0 a1

theorem c50 : E m 1 0 3 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 0 5 1 lt39 (by decide) a0 a1

theorem c51 : E m 1 0 3 → E m 1 3 6 → False :=
  fun a0 a1 => X 3 0 6 1 lt39 (by decide) a0 a1

theorem c52 : E m 1 0 3 → E m 1 3 7 → False :=
  fun a0 a1 => X 3 0 7 1 lt39 (by decide) a0 a1

theorem c53 : E m 1 0 3 → E m 1 3 8 → False :=
  fun a0 a1 => X 3 0 8 1 lt39 (by decide) a0 a1

theorem c54 : E m 1 1 3 → E m 1 2 3 → False :=
  fun a0 a1 => X 3 1 2 1 lt39 (by decide) a0 a1

theorem c55 : E m 1 1 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 1 4 1 lt39 (by decide) a0 a1

theorem c56 : E m 1 1 3 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 1 5 1 lt39 (by decide) a0 a1

theorem c57 : E m 1 1 3 → E m 1 3 6 → False :=
  fun a0 a1 => X 3 1 6 1 lt39 (by decide) a0 a1

theorem c58 : E m 1 1 3 → E m 1 3 7 → False :=
  fun a0 a1 => X 3 1 7 1 lt39 (by decide) a0 a1

theorem c59 : E m 1 1 3 → E m 1 3 8 → False :=
  fun a0 a1 => X 3 1 8 1 lt39 (by decide) a0 a1

theorem c60 : E m 1 2 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 2 4 1 lt39 (by decide) a0 a1

theorem c61 : E m 1 2 3 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 2 5 1 lt39 (by decide) a0 a1

theorem c62 : E m 1 3 4 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 4 5 1 lt39 (by decide) a0 a1

theorem c63 : E m 1 1 4 → E m 1 2 4 → False :=
  fun a0 a1 => X 4 1 2 1 lt49 (by decide) a0 a1

theorem c64 : E m 1 1 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 1 5 1 lt49 (by decide) a0 a1

theorem c65 : E m 1 1 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 1 6 1 lt49 (by decide) a0 a1

theorem c66 : E m 1 2 4 → E m 1 3 4 → False :=
  fun a0 a1 => X 4 2 3 1 lt49 (by decide) a0 a1

theorem c67 : E m 1 3 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 3 5 1 lt49 (by decide) a0 a1

theorem c68 : E m 1 1 5 → E m 1 3 5 → False :=
  fun a0 a1 => X 5 1 3 1 lt59 (by decide) a0 a1

theorem c69 : E m 1 2 5 → E m 1 3 5 → False :=
  fun a0 a1 => X 5 2 3 1 lt59 (by decide) a0 a1

theorem c70 : E m 2 1 2 → E m 2 1 3 → False :=
  fun a0 a1 => X 1 2 3 2 lt19 (by decide) a0 a1

theorem c71 : E m 2 1 3 → E m 2 1 5 → False :=
  fun a0 a1 => X 1 3 5 2 lt19 (by decide) a0 a1

theorem c72 : E m 2 0 2 → E m 2 2 5 → False :=
  fun a0 a1 => X 2 0 5 2 lt29 (by decide) a0 a1

theorem c73 : E m 2 1 2 → E m 2 2 3 → False :=
  fun a0 a1 => X 2 1 3 2 lt29 (by decide) a0 a1

theorem c74 : E m 2 1 2 → E m 2 2 4 → False :=
  fun a0 a1 => X 2 1 4 2 lt29 (by decide) a0 a1

theorem c75 : E m 2 1 2 → E m 2 2 5 → False :=
  fun a0 a1 => X 2 1 5 2 lt29 (by decide) a0 a1

theorem c76 : E m 2 1 2 → E m 2 2 6 → False :=
  fun a0 a1 => X 2 1 6 2 lt29 (by decide) a0 a1

theorem c77 : E m 2 1 2 → E m 2 2 7 → False :=
  fun a0 a1 => X 2 1 7 2 lt29 (by decide) a0 a1

theorem c78 : E m 2 2 3 → E m 2 2 4 → False :=
  fun a0 a1 => X 2 3 4 2 lt29 (by decide) a0 a1

theorem c79 : E m 2 2 4 → E m 2 2 5 → False :=
  fun a0 a1 => X 2 4 5 2 lt29 (by decide) a0 a1

theorem c80 : E m 2 0 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 0 4 2 lt39 (by decide) a0 a1

theorem c81 : E m 2 0 3 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 0 5 2 lt39 (by decide) a0 a1

theorem c82 : E m 2 0 3 → E m 2 3 6 → False :=
  fun a0 a1 => X 3 0 6 2 lt39 (by decide) a0 a1

theorem c83 : E m 2 0 3 → E m 2 3 7 → False :=
  fun a0 a1 => X 3 0 7 2 lt39 (by decide) a0 a1

theorem c84 : E m 2 0 3 → E m 2 3 8 → False :=
  fun a0 a1 => X 3 0 8 2 lt39 (by decide) a0 a1

theorem c85 : E m 2 1 3 → E m 2 2 3 → False :=
  fun a0 a1 => X 3 1 2 2 lt39 (by decide) a0 a1

theorem c86 : E m 2 1 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 1 4 2 lt39 (by decide) a0 a1

theorem c87 : E m 2 1 3 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 1 5 2 lt39 (by decide) a0 a1

theorem c88 : E m 2 1 3 → E m 2 3 6 → False :=
  fun a0 a1 => X 3 1 6 2 lt39 (by decide) a0 a1

theorem c89 : E m 2 1 3 → E m 2 3 7 → False :=
  fun a0 a1 => X 3 1 7 2 lt39 (by decide) a0 a1

theorem c90 : E m 2 1 3 → E m 2 3 8 → False :=
  fun a0 a1 => X 3 1 8 2 lt39 (by decide) a0 a1

theorem c91 : E m 2 2 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 2 4 2 lt39 (by decide) a0 a1

theorem c92 : E m 2 2 3 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 2 5 2 lt39 (by decide) a0 a1

theorem c93 : E m 2 2 4 → E m 2 3 4 → False :=
  fun a0 a1 => X 4 2 3 2 lt49 (by decide) a0 a1

theorem c94 : E m 2 2 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 2 5 2 lt49 (by decide) a0 a1

theorem c95 : E m 3 1 2 → E m 3 1 3 → False :=
  fun a0 a1 => X 1 2 3 3 lt19 (by decide) a0 a1

theorem c96 : E m 3 1 2 → E m 3 2 3 → False :=
  fun a0 a1 => X 2 1 3 3 lt29 (by decide) a0 a1

theorem c97 : E m 3 2 3 → E m 3 2 4 → False :=
  fun a0 a1 => X 2 3 4 3 lt29 (by decide) a0 a1

theorem c98 : E m 3 2 3 → E m 3 2 5 → False :=
  fun a0 a1 => X 2 3 5 3 lt29 (by decide) a0 a1

theorem c99 : E m 3 0 3 → E m 3 3 4 → False :=
  fun a0 a1 => X 3 0 4 3 lt39 (by decide) a0 a1

theorem c100 : E m 3 1 3 → E m 3 2 3 → False :=
  fun a0 a1 => X 3 1 2 3 lt39 (by decide) a0 a1

theorem c101 : E m 3 1 3 → E m 3 3 4 → False :=
  fun a0 a1 => X 3 1 4 3 lt39 (by decide) a0 a1

theorem c102 : E m 3 2 3 → E m 3 3 4 → False :=
  fun a0 a1 => X 3 2 4 3 lt39 (by decide) a0 a1

theorem c103 : E m 3 2 3 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 2 5 3 lt39 (by decide) a0 a1

theorem c104 : E m 3 2 4 → E m 3 3 4 → False :=
  fun a0 a1 => X 4 2 3 3 lt49 (by decide) a0 a1

theorem c105 : E m 0 1 2 → ¬ W m 498 1 2 → False :=
  fun a0 a1 => G3 498 0 1 2 lt12 lt29 a0 a1 rfl

theorem c106 : E m 0 1 3 → W m 498 1 1 → False :=
  fun a0 a1 => G1 498 0 1 3 lt13 lt39 a0 a1 bitZero

theorem c107 : E m 0 1 3 → ¬ W m 498 1 3 → False :=
  fun a0 a1 => G3 498 0 1 3 lt13 lt39 a0 a1 rfl

theorem c108 : E m 0 2 3 → W m 498 1 2 → False :=
  fun a0 a1 => G0 498 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c109 : E m 0 2 3 → W m 498 1 3 → False :=
  fun a0 a1 => G5 498 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c110 : ¬ W m 498 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → False :=
  fun a0 a1 a2 => b0 (t := 0) (drops (r := 498) (i := 1) (b := 3) (by decide) (by decide) rfl a0) a1 a2

theorem c111 : W m 498 1 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b1 (t := 0) (rises (r := 498) (i := 2) (b := 1) (by decide) (by decide) bitZero a0) a1

theorem c112 : W m 498 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b2 (t := 0) (rises (r := 498) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c113 : E m 1 1 2 → ¬ W m 498 2 2 → W m 498 1 1 → False :=
  fun a0 a1 a2 => G3 498 1 1 2 lt12 lt29 a0 a1 a2

theorem c114 : E m 1 1 2 → W m 498 2 2 → ¬ W m 498 1 1 → ¬ W m 498 1 2 → False :=
  fun a0 a1 a2 a3 => G5 498 1 1 2 lt12 lt29 a0 a1 a2 a3

theorem c115 : E m 1 2 3 → W m 498 2 2 → ¬ W m 498 1 3 → False :=
  fun a0 a1 a2 => G1 498 1 2 3 lt23 lt39 a0 a1 a2

theorem c116 : E m 1 2 3 → W m 498 2 3 → ¬ W m 498 1 2 → ¬ W m 498 1 3 → False :=
  fun a0 a1 a2 a3 => G5 498 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c117 : W m 498 1 1 → ¬ W m 498 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → False :=
  fun a0 a1 a2 a3 => b0 (t := 1) (drops (r := 498) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c118 : ¬ W m 498 1 1 → W m 498 2 1 → False :=
  fun a0 a1 => b3 (t := 1) (rises (r := 498) (i := 1) (b := 1) (by decide) (by decide) a0 a1)

theorem c119 : W m 498 1 2 → ¬ W m 498 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b4 (t := 1) (drops (r := 498) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c120 : ¬ W m 498 1 2 → W m 498 2 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b1 (t := 1) (rises (r := 498) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c121 : W m 498 1 3 → ¬ W m 498 2 3 → False :=
  fun a0 a1 => b5 (t := 1) (drops (r := 498) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c122 : ¬ W m 498 1 3 → W m 498 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b2 (t := 1) (rises (r := 498) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c123 : E m 2 1 2 → ¬ W m 498 3 2 → W m 498 2 1 → False :=
  fun a0 a1 a2 => G3 498 2 1 2 lt12 lt29 a0 a1 a2

theorem c124 : E m 2 1 3 → ¬ W m 498 3 3 → W m 498 2 1 → False :=
  fun a0 a1 a2 => G3 498 2 1 3 lt13 lt39 a0 a1 a2

theorem c125 : E m 2 2 3 → W m 498 3 2 → ¬ W m 498 2 2 → False :=
  fun a0 a1 a2 => G0 498 2 2 3 lt23 lt39 a0 a1 a2

theorem c126 : E m 2 2 3 → W m 498 3 2 → ¬ W m 498 2 3 → False :=
  fun a0 a1 a2 => G1 498 2 2 3 lt23 lt39 a0 a1 a2

theorem c127 : E m 2 2 3 → ¬ W m 498 3 2 → W m 498 2 2 → W m 498 2 3 → False :=
  fun a0 a1 a2 a3 => G2 498 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c128 : E m 2 2 3 → ¬ W m 498 3 3 → W m 498 2 2 → False :=
  fun a0 a1 a2 => G3 498 2 2 3 lt23 lt39 a0 a1 a2

theorem c129 : E m 2 2 3 → W m 498 3 3 → ¬ W m 498 2 2 → ¬ W m 498 2 3 → False :=
  fun a0 a1 a2 a3 => G5 498 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c130 : W m 498 2 1 → ¬ W m 498 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → False :=
  fun a0 a1 a2 a3 => b0 (t := 2) (drops (r := 498) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c131 : W m 498 2 2 → ¬ W m 498 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b4 (t := 2) (drops (r := 498) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c132 : ¬ W m 498 2 2 → W m 498 3 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b1 (t := 2) (rises (r := 498) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c133 : W m 498 2 3 → ¬ W m 498 3 3 → False :=
  fun a0 a1 => b5 (t := 2) (drops (r := 498) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c134 : ¬ W m 498 2 3 → W m 498 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b2 (t := 2) (rises (r := 498) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c135 : E m 3 1 2 → W m 498 3 1 → False :=
  fun a0 a1 => G3 498 3 1 2 lt12 lt29 a0 (f0 h) a1

theorem c136 : E m 3 1 2 → W m 498 3 2 → False :=
  fun a0 a1 => G4 498 3 1 2 lt12 lt29 a0 (f0 h) a1

theorem c137 : E m 3 2 3 → W m 498 3 2 → W m 498 3 3 → False :=
  fun a0 a1 a2 => G2 498 3 2 3 lt23 lt39 a0 (f0 h) a1 a2

theorem c138 : E m 3 2 3 → ¬ W m 498 3 2 → ¬ W m 498 3 3 → False :=
  fun a0 a1 a2 => G5 498 3 2 3 lt23 lt39 a0 (f1 h) a1 a2

theorem c139 : W m 498 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b4 (t := 3) (drops (r := 498) (i := 2) (b := 3) (by decide) (by decide) a0 (f0 h)) a1

theorem c140 : ¬ W m 498 3 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 => b2 (t := 3) (rises (r := 498) (i := 3) (b := 1) (by decide) (by decide) a0 (f1 h)) a1 a2

theorem c141 : E m 0 2 3 → ¬ W m 460 1 2 → False :=
  fun a0 a1 => G2 460 0 2 3 lt23 lt39 a0 a1 rfl rfl

theorem c142 : E m 0 2 3 → ¬ W m 460 1 3 → False :=
  fun a0 a1 => G3 460 0 2 3 lt23 lt39 a0 a1 rfl

theorem c143 : E m 0 3 4 → ¬ W m 460 1 4 → False :=
  fun a0 a1 => G3 460 0 3 4 lt34 lt49 a0 a1 rfl

theorem c144 : E m 0 4 5 → W m 460 1 5 → False :=
  fun a0 a1 => G5 460 0 4 5 lt45 lt59 a0 a1 bitZero bitZero

theorem c145 : ¬ W m 460 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → False :=
  fun a0 a1 a2 a3 => b6 (t := 0) (drops (r := 460) (i := 2) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c146 : W m 460 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 => b7 (t := 0) (rises (r := 460) (i := 5) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c147 : E m 1 2 4 → ¬ W m 460 2 2 → W m 460 1 2 → W m 460 1 4 → False :=
  fun a0 a1 a2 a3 => G2 460 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c148 : E m 1 3 4 → ¬ W m 460 2 4 → W m 460 1 3 → False :=
  fun a0 a1 a2 => G3 460 1 3 4 lt34 lt49 a0 a1 a2

theorem c149 : W m 460 1 2 → ¬ W m 460 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b6 (t := 1) (drops (r := 460) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c150 : W m 460 1 4 → ¬ W m 460 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b8 (t := 1) (drops (r := 460) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c151 : ¬ W m 460 1 5 → W m 460 2 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b7 (t := 1) (rises (r := 460) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c152 : E m 2 2 3 → ¬ W m 460 3 3 → W m 460 2 2 → False :=
  fun a0 a1 a2 => G3 460 2 2 3 lt23 lt39 a0 a1 a2

theorem c153 : E m 2 2 4 → ¬ W m 460 3 2 → W m 460 2 2 → W m 460 2 4 → False :=
  fun a0 a1 a2 a3 => G2 460 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c154 : W m 460 2 2 → ¬ W m 460 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b6 (t := 2) (drops (r := 460) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c155 : ¬ W m 460 2 5 → W m 460 3 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b7 (t := 2) (rises (r := 460) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c156 : E m 3 2 3 → W m 460 3 2 → False :=
  fun a0 a1 => G3 460 3 2 3 lt23 lt39 a0 (f2 h) a1

theorem c157 : E m 3 4 5 → ¬ W m 460 3 5 → False :=
  fun a0 a1 => G1 460 3 4 5 lt45 lt59 a0 (f3 h) a1

theorem c158 : W m 460 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b9 (t := 3) (drops (r := 460) (i := 3) (b := 5) (by decide) (by decide) a0 (f2 h)) a1 a2

theorem c159 : E m 0 1 3 → ¬ W m 490 1 1 → False :=
  fun a0 a1 => G2 490 0 1 3 lt13 lt39 a0 a1 rfl rfl

theorem c160 : ¬ W m 490 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b10 (t := 0) (drops (r := 490) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c161 : E m 1 1 2 → ¬ W m 490 2 2 → W m 490 1 1 → False :=
  fun a0 a1 a2 => G3 490 1 1 2 lt12 lt29 a0 a1 a2

theorem c162 : W m 490 1 3 → ¬ W m 490 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b10 (t := 1) (drops (r := 490) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c163 : E m 2 2 3 → ¬ W m 490 3 2 → W m 490 2 2 → W m 490 2 3 → False :=
  fun a0 a1 a2 a3 => G2 490 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c164 : W m 490 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → False :=
  fun a0 a1 a2 => b11 (t := 3) (drops (r := 490) (i := 2) (b := 4) (by decide) (by decide) a0 (f4 h)) a1 a2

theorem c165 : E m 0 2 5 → W m 467 1 5 → False :=
  fun a0 a1 => G5 467 0 2 5 lt25 lt59 a0 a1 bitZero bitZero

theorem c166 : W m 467 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b12 (t := 0) (rises (r := 467) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c167 : W m 467 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b13 (t := 0) (rises (r := 467) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c168 : E m 1 1 5 → W m 467 2 1 → ¬ W m 467 1 5 → False :=
  fun a0 a1 a2 => G1 467 1 1 5 lt15 lt59 a0 a1 a2

theorem c169 : E m 1 2 3 → W m 467 2 3 → ¬ W m 467 1 2 → ¬ W m 467 1 3 → False :=
  fun a0 a1 a2 a3 => G5 467 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c170 : E m 2 1 3 → W m 467 3 3 → ¬ W m 467 2 1 → ¬ W m 467 2 3 → False :=
  fun a0 a1 a2 a3 => G5 467 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c171 : E m 3 3 4 → ¬ W m 467 3 3 → False :=
  fun a0 a1 => G0 467 3 3 4 lt34 lt49 a0 (f5 h) a1

theorem c172 : E m 0 1 4 → W m 495 1 1 → False :=
  fun a0 a1 => G1 495 0 1 4 lt14 lt49 a0 a1 bitZero

theorem c173 : W m 495 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b14 (t := 0) (rises (r := 495) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c174 : E m 1 1 4 → W m 495 2 1 → ¬ W m 495 1 4 → False :=
  fun a0 a1 a2 => G1 495 1 1 4 lt14 lt49 a0 a1 a2

theorem c175 : ¬ W m 495 1 1 → W m 495 2 1 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b15 (t := 1) (rises (r := 495) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c176 : E m 2 1 3 → W m 495 3 1 → ¬ W m 495 2 1 → False :=
  fun a0 a1 a2 => G0 495 2 1 3 lt13 lt39 a0 a1 a2

theorem c177 : E m 3 1 2 → ¬ W m 495 3 1 → False :=
  fun a0 a1 => G0 495 3 1 2 lt12 lt29 a0 (f6 h) a1

theorem c178 : E m 0 1 2 → ¬ W m 198 1 1 → False :=
  fun a0 a1 => G2 198 0 1 2 lt12 lt29 a0 a1 rfl rfl

theorem c179 : E m 0 1 2 → ¬ W m 198 1 2 → False :=
  fun a0 a1 => G3 198 0 1 2 lt12 lt29 a0 a1 rfl

theorem c180 : E m 0 1 3 → ¬ W m 198 1 3 → False :=
  fun a0 a1 => G3 198 0 1 3 lt13 lt39 a0 a1 rfl

theorem c181 : E m 0 1 4 → W m 198 1 1 → False :=
  fun a0 a1 => G1 198 0 1 4 lt14 lt49 a0 a1 bitZero

theorem c182 : E m 0 1 5 → W m 198 1 1 → False :=
  fun a0 a1 => G1 198 0 1 5 lt15 lt59 a0 a1 bitZero

theorem c183 : E m 0 1 6 → ¬ W m 198 1 1 → False :=
  fun a0 a1 => G2 198 0 1 6 lt16 lt69 a0 a1 rfl rfl

theorem c184 : E m 0 1 7 → ¬ W m 198 1 1 → False :=
  fun a0 a1 => G2 198 0 1 7 lt17 lt79 a0 a1 rfl rfl

theorem c185 : E m 0 2 3 → ¬ W m 198 1 3 → False :=
  fun a0 a1 => G3 198 0 2 3 lt23 lt39 a0 a1 rfl

theorem c186 : E m 0 2 4 → W m 198 1 2 → False :=
  fun a0 a1 => G1 198 0 2 4 lt24 lt49 a0 a1 bitZero

theorem c187 : E m 0 2 4 → ¬ W m 198 1 4 → False :=
  fun a0 a1 => G3 198 0 2 4 lt24 lt49 a0 a1 rfl

theorem c188 : E m 0 2 5 → W m 198 1 2 → False :=
  fun a0 a1 => G1 198 0 2 5 lt25 lt59 a0 a1 bitZero

theorem c189 : E m 0 2 5 → ¬ W m 198 1 5 → False :=
  fun a0 a1 => G3 198 0 2 5 lt25 lt59 a0 a1 rfl

theorem c190 : E m 0 3 4 → W m 198 1 3 → False :=
  fun a0 a1 => G0 198 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c191 : E m 0 3 5 → W m 198 1 3 → False :=
  fun a0 a1 => G0 198 0 3 5 lt35 lt59 a0 a1 bitZero

theorem c192 : ¬ W m 198 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 5 → ¬ E m 0 1 6 → ¬ E m 0 1 7 → ¬ E m 0 1 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b16 (t := 0) (drops (r := 198) (i := 1) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5 a6 a7

theorem c193 : W m 198 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b2 (t := 0) (rises (r := 198) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c194 : E m 1 1 2 → ¬ W m 198 2 1 → W m 198 1 1 → W m 198 1 2 → False :=
  fun a0 a1 a2 a3 => G2 198 1 1 2 lt12 lt29 a0 a1 a2 a3

theorem c195 : E m 1 1 3 → ¬ W m 198 2 3 → W m 198 1 1 → False :=
  fun a0 a1 a2 => G3 198 1 1 3 lt13 lt39 a0 a1 a2

theorem c196 : E m 1 1 3 → ¬ W m 198 2 3 → W m 198 1 3 → False :=
  fun a0 a1 a2 => G4 198 1 1 3 lt13 lt39 a0 a1 a2

theorem c197 : E m 1 1 3 → W m 198 2 3 → ¬ W m 198 1 1 → ¬ W m 198 1 3 → False :=
  fun a0 a1 a2 a3 => G5 198 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c198 : E m 1 2 3 → ¬ W m 198 2 3 → W m 198 1 2 → False :=
  fun a0 a1 a2 => G3 198 1 2 3 lt23 lt39 a0 a1 a2

theorem c199 : E m 1 2 3 → ¬ W m 198 2 3 → W m 198 1 3 → False :=
  fun a0 a1 a2 => G4 198 1 2 3 lt23 lt39 a0 a1 a2

theorem c200 : E m 1 2 3 → W m 198 2 3 → ¬ W m 198 1 2 → ¬ W m 198 1 3 → False :=
  fun a0 a1 a2 a3 => G5 198 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c201 : E m 1 2 4 → ¬ W m 198 2 4 → W m 198 1 2 → False :=
  fun a0 a1 a2 => G3 198 1 2 4 lt24 lt49 a0 a1 a2

theorem c202 : E m 1 3 4 → W m 198 2 3 → ¬ W m 198 1 3 → False :=
  fun a0 a1 a2 => G0 198 1 3 4 lt34 lt49 a0 a1 a2

theorem c203 : E m 1 3 4 → ¬ W m 198 2 3 → W m 198 1 3 → W m 198 1 4 → False :=
  fun a0 a1 a2 a3 => G2 198 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c204 : E m 1 3 4 → ¬ W m 198 2 4 → W m 198 1 3 → False :=
  fun a0 a1 a2 => G3 198 1 3 4 lt34 lt49 a0 a1 a2

theorem c205 : E m 1 3 5 → W m 198 2 3 → ¬ W m 198 1 3 → False :=
  fun a0 a1 a2 => G0 198 1 3 5 lt35 lt59 a0 a1 a2

theorem c206 : E m 1 3 5 → ¬ W m 198 2 3 → W m 198 1 3 → W m 198 1 5 → False :=
  fun a0 a1 a2 a3 => G2 198 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c207 : E m 1 3 6 → W m 198 2 3 → ¬ W m 198 1 3 → False :=
  fun a0 a1 a2 => G0 198 1 3 6 lt36 lt69 a0 a1 a2

theorem c208 : W m 198 1 1 → ¬ W m 198 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → ¬ E m 1 1 5 → ¬ E m 1 1 6 → ¬ E m 1 1 7 → ¬ E m 1 1 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => b16 (t := 1) (drops (r := 198) (i := 1) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7 a8

theorem c209 : W m 198 1 3 → ¬ W m 198 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → ¬ E m 1 3 7 → ¬ E m 1 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b17 (t := 1) (drops (r := 198) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c210 : ¬ W m 198 1 3 → W m 198 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b2 (t := 1) (rises (r := 198) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c211 : E m 2 1 3 → ¬ W m 198 3 3 → W m 198 2 1 → False :=
  fun a0 a1 a2 => G3 198 2 1 3 lt13 lt39 a0 a1 a2

theorem c212 : E m 2 1 3 → ¬ W m 198 3 3 → W m 198 2 3 → False :=
  fun a0 a1 a2 => G4 198 2 1 3 lt13 lt39 a0 a1 a2

theorem c213 : E m 2 2 3 → ¬ W m 198 3 3 → W m 198 2 3 → False :=
  fun a0 a1 a2 => G4 198 2 2 3 lt23 lt39 a0 a1 a2

theorem c214 : E m 2 3 4 → ¬ W m 198 3 3 → W m 198 2 3 → W m 198 2 4 → False :=
  fun a0 a1 a2 a3 => G2 198 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c215 : E m 2 3 4 → ¬ W m 198 3 4 → W m 198 2 3 → False :=
  fun a0 a1 a2 => G3 198 2 3 4 lt34 lt49 a0 a1 a2

theorem c216 : W m 198 2 3 → ¬ W m 198 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → ¬ E m 2 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b17 (t := 2) (drops (r := 198) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c217 : E m 3 2 3 → W m 198 3 3 → False :=
  fun a0 a1 => G4 198 3 2 3 lt23 lt39 a0 (f7 h) a1

theorem c218 : E m 3 3 4 → W m 198 3 3 → False :=
  fun a0 a1 => G3 198 3 3 4 lt34 lt49 a0 (f8 h) a1

theorem c219 : E m 3 3 4 → W m 198 3 4 → False :=
  fun a0 a1 => G4 198 3 3 4 lt34 lt49 a0 (f8 h) a1

theorem c220 : E m 0 0 1 → ¬ W m 385 1 1 → False :=
  fun a0 a1 => G3 385 0 0 1 lt01 lt19 a0 a1 rfl

theorem c221 : E m 0 0 2 → ¬ W m 385 1 2 → False :=
  fun a0 a1 => G3 385 0 0 2 lt02 lt29 a0 a1 rfl

theorem c222 : E m 0 0 3 → ¬ W m 385 1 3 → False :=
  fun a0 a1 => G3 385 0 0 3 lt03 lt39 a0 a1 rfl

theorem c223 : E m 0 0 4 → ¬ W m 385 1 4 → False :=
  fun a0 a1 => G3 385 0 0 4 lt04 lt49 a0 a1 rfl

theorem c224 : W m 385 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b12 (t := 0) (rises (r := 385) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c225 : W m 385 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b13 (t := 0) (rises (r := 385) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c226 : E m 1 1 2 → ¬ W m 385 2 2 → W m 385 1 1 → False :=
  fun a0 a1 a2 => G3 385 1 1 2 lt12 lt29 a0 a1 a2

theorem c227 : E m 1 1 2 → ¬ W m 385 2 2 → W m 385 1 2 → False :=
  fun a0 a1 a2 => G4 385 1 1 2 lt12 lt29 a0 a1 a2

theorem c228 : E m 1 1 3 → ¬ W m 385 2 3 → W m 385 1 1 → False :=
  fun a0 a1 a2 => G3 385 1 1 3 lt13 lt39 a0 a1 a2

theorem c229 : E m 1 1 3 → ¬ W m 385 2 3 → W m 385 1 3 → False :=
  fun a0 a1 a2 => G4 385 1 1 3 lt13 lt39 a0 a1 a2

theorem c230 : E m 1 2 3 → ¬ W m 385 2 3 → W m 385 1 2 → False :=
  fun a0 a1 a2 => G3 385 1 2 3 lt23 lt39 a0 a1 a2

theorem c231 : E m 1 2 3 → ¬ W m 385 2 3 → W m 385 1 3 → False :=
  fun a0 a1 a2 => G4 385 1 2 3 lt23 lt39 a0 a1 a2

theorem c232 : E m 1 2 3 → W m 385 2 3 → ¬ W m 385 1 2 → ¬ W m 385 1 3 → False :=
  fun a0 a1 a2 a3 => G5 385 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c233 : E m 1 3 4 → ¬ W m 385 2 4 → W m 385 1 3 → False :=
  fun a0 a1 a2 => G3 385 1 3 4 lt34 lt49 a0 a1 a2

theorem c234 : E m 1 3 4 → ¬ W m 385 2 4 → W m 385 1 4 → False :=
  fun a0 a1 a2 => G4 385 1 3 4 lt34 lt49 a0 a1 a2

theorem c235 : W m 385 1 3 → ¬ W m 385 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b18 (t := 1) (drops (r := 385) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c236 : W m 385 1 4 → ¬ W m 385 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b19 (t := 1) (drops (r := 385) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c237 : E m 2 2 3 → ¬ W m 385 3 3 → W m 385 2 2 → False :=
  fun a0 a1 a2 => G3 385 2 2 3 lt23 lt39 a0 a1 a2

theorem c238 : E m 2 2 3 → ¬ W m 385 3 3 → W m 385 2 3 → False :=
  fun a0 a1 a2 => G4 385 2 2 3 lt23 lt39 a0 a1 a2

theorem c239 : E m 2 2 4 → ¬ W m 385 3 4 → W m 385 2 4 → False :=
  fun a0 a1 a2 => G4 385 2 2 4 lt24 lt49 a0 a1 a2

theorem c240 : E m 2 3 4 → ¬ W m 385 3 4 → W m 385 2 3 → False :=
  fun a0 a1 a2 => G3 385 2 3 4 lt34 lt49 a0 a1 a2

theorem c241 : E m 2 3 5 → ¬ W m 385 3 5 → W m 385 2 3 → False :=
  fun a0 a1 a2 => G3 385 2 3 5 lt35 lt59 a0 a1 a2

theorem c242 : E m 3 3 4 → W m 385 3 3 → False :=
  fun a0 a1 => G3 385 3 3 4 lt34 lt49 a0 (f9 h) a1

theorem c243 : E m 3 3 4 → W m 385 3 4 → False :=
  fun a0 a1 => G4 385 3 3 4 lt34 lt49 a0 (f9 h) a1

theorem c244 : E m 3 4 5 → W m 385 3 4 → False :=
  fun a0 a1 => G3 385 3 4 5 lt45 lt59 a0 (f10 h) a1

theorem c245 : W m 385 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b19 (t := 3) (drops (r := 385) (i := 4) (b := 6) (by decide) (by decide) a0 (f9 h)) a1 a2

theorem c246 : W m 385 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b20 (t := 3) (drops (r := 385) (i := 5) (b := 6) (by decide) (by decide) a0 (f10 h)) a1

theorem c247 : ¬ W m 500 1 2 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b4 (t := 0) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) rfl a0) a1

theorem c248 : W m 500 1 2 → ¬ W m 500 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b4 (t := 1) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c249 : W m 500 2 2 → ¬ W m 500 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b4 (t := 2) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c250 : W m 500 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b4 (t := 3) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 (f11 h)) a1

theorem c251 : E m 0 2 3 → ¬ W m 452 1 3 → False :=
  fun a0 a1 => G3 452 0 2 3 lt23 lt39 a0 a1 rfl

theorem c252 : E m 0 3 5 → W m 452 1 5 → False :=
  fun a0 a1 => G5 452 0 3 5 lt35 lt59 a0 a1 bitZero bitZero

theorem c253 : E m 0 4 5 → W m 452 1 5 → False :=
  fun a0 a1 => G5 452 0 4 5 lt45 lt59 a0 a1 bitZero bitZero

theorem c254 : ¬ W m 452 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → False :=
  fun a0 a1 a2 a3 => b6 (t := 0) (drops (r := 452) (i := 2) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c255 : E m 1 2 3 → ¬ W m 452 2 3 → W m 452 1 2 → False :=
  fun a0 a1 a2 => G3 452 1 2 3 lt23 lt39 a0 a1 a2

theorem c256 : W m 452 1 2 → ¬ W m 452 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b6 (t := 1) (drops (r := 452) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c257 : W m 452 1 3 → ¬ W m 452 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b9 (t := 1) (drops (r := 452) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c258 : ¬ W m 452 1 5 → W m 452 2 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b7 (t := 1) (rises (r := 452) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c259 : E m 2 2 3 → ¬ W m 452 3 3 → W m 452 2 2 → False :=
  fun a0 a1 a2 => G3 452 2 2 3 lt23 lt39 a0 a1 a2

theorem c260 : E m 2 3 4 → ¬ W m 452 3 4 → W m 452 2 3 → False :=
  fun a0 a1 a2 => G3 452 2 3 4 lt34 lt49 a0 a1 a2

theorem c261 : W m 452 2 3 → ¬ W m 452 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b9 (t := 2) (drops (r := 452) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c262 : ¬ W m 452 2 5 → W m 452 3 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b7 (t := 2) (rises (r := 452) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c263 : E m 3 3 4 → W m 452 3 3 → False :=
  fun a0 a1 => G3 452 3 3 4 lt34 lt49 a0 (f12 h) a1

theorem c264 : W m 452 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b8 (t := 3) (drops (r := 452) (i := 4) (b := 5) (by decide) (by decide) a0 (f12 h)) a1

theorem c265 : ¬ W m 452 3 5 → ¬ E m 3 2 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 a3 => b7 (t := 3) (rises (r := 452) (i := 5) (b := 2) (by decide) (by decide) a0 (f13 h)) a1 a2 a3

theorem c266 : E m 0 1 2 → ¬ W m 210 1 2 → False :=
  fun a0 a1 => G3 210 0 1 2 lt12 lt29 a0 a1 rfl

theorem c267 : E m 0 1 3 → ¬ W m 210 1 3 → False :=
  fun a0 a1 => G3 210 0 1 3 lt13 lt39 a0 a1 rfl

theorem c268 : E m 0 1 4 → ¬ W m 210 1 1 → False :=
  fun a0 a1 => G2 210 0 1 4 lt14 lt49 a0 a1 rfl rfl

theorem c269 : E m 0 4 5 → ¬ W m 210 1 5 → False :=
  fun a0 a1 => G3 210 0 4 5 lt45 lt59 a0 a1 rfl

theorem c270 : E m 1 1 2 → ¬ W m 210 2 2 → W m 210 1 1 → False :=
  fun a0 a1 a2 => G3 210 1 1 2 lt12 lt29 a0 a1 a2

theorem c271 : E m 1 1 2 → ¬ W m 210 2 2 → W m 210 1 2 → False :=
  fun a0 a1 a2 => G4 210 1 1 2 lt12 lt29 a0 a1 a2

theorem c272 : E m 1 1 3 → ¬ W m 210 2 3 → W m 210 1 1 → False :=
  fun a0 a1 a2 => G3 210 1 1 3 lt13 lt39 a0 a1 a2

theorem c273 : E m 1 2 5 → ¬ W m 210 2 2 → W m 210 1 2 → W m 210 1 5 → False :=
  fun a0 a1 a2 a3 => G2 210 1 2 5 lt25 lt59 a0 a1 a2 a3

theorem c274 : E m 1 3 5 → ¬ W m 210 2 3 → W m 210 1 3 → W m 210 1 5 → False :=
  fun a0 a1 a2 a3 => G2 210 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c275 : E m 2 1 2 → ¬ W m 210 3 2 → W m 210 2 2 → False :=
  fun a0 a1 a2 => G4 210 2 1 2 lt12 lt29 a0 a1 a2

theorem c276 : E m 2 2 3 → ¬ W m 210 3 3 → W m 210 2 2 → False :=
  fun a0 a1 a2 => G3 210 2 2 3 lt23 lt39 a0 a1 a2

theorem c277 : E m 2 2 3 → ¬ W m 210 3 3 → W m 210 2 3 → False :=
  fun a0 a1 a2 => G4 210 2 2 3 lt23 lt39 a0 a1 a2

theorem c278 : E m 3 2 3 → W m 210 3 2 → False :=
  fun a0 a1 => G3 210 3 2 3 lt23 lt39 a0 (f14 h) a1

theorem c279 : E m 3 3 4 → W m 210 3 3 → False :=
  fun a0 a1 => G3 210 3 3 4 lt34 lt49 a0 (f15 h) a1

theorem c280 : E m 0 1 3 → W m 497 1 3 → False :=
  fun a0 a1 => G5 497 0 1 3 lt13 lt39 a0 a1 bitZero bitZero

theorem c281 : E m 0 2 3 → W m 497 1 3 → False :=
  fun a0 a1 => G5 497 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c282 : W m 497 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b15 (t := 0) (rises (r := 497) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c283 : W m 497 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b12 (t := 0) (rises (r := 497) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c284 : E m 1 1 2 → W m 497 2 2 → ¬ W m 497 1 1 → ¬ W m 497 1 2 → False :=
  fun a0 a1 a2 a3 => G5 497 1 1 2 lt12 lt29 a0 a1 a2 a3

theorem c285 : E m 1 1 3 → W m 497 2 3 → ¬ W m 497 1 1 → ¬ W m 497 1 3 → False :=
  fun a0 a1 a2 a3 => G5 497 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c286 : ¬ W m 497 1 2 → W m 497 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b12 (t := 1) (rises (r := 497) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c287 : ¬ W m 497 1 3 → W m 497 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b13 (t := 1) (rises (r := 497) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c288 : E m 2 2 3 → W m 497 3 3 → ¬ W m 497 2 2 → ¬ W m 497 2 3 → False :=
  fun a0 a1 a2 a3 => G5 497 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c289 : ¬ W m 497 2 3 → W m 497 3 3 → ¬ E m 2 0 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b13 (t := 2) (rises (r := 497) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c290 : ¬ W m 497 3 3 → ¬ E m 3 0 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 a3 => b13 (t := 3) (rises (r := 497) (i := 3) (b := 0) (by decide) (by decide) a0 (f16 h)) a1 a2 a3

theorem c291 : W m 492 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b21 (t := 0) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c292 : E m 1 3 4 → W m 492 2 3 → ¬ W m 492 1 4 → False :=
  fun a0 a1 a2 => G1 492 1 3 4 lt34 lt49 a0 a1 a2

theorem c293 : ¬ W m 492 1 4 → W m 492 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b21 (t := 1) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c294 : ¬ W m 492 2 3 → W m 492 3 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b22 (t := 2) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c295 : ¬ W m 492 2 4 → W m 492 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b21 (t := 2) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c296 : E m 3 3 4 → ¬ W m 492 3 4 → False :=
  fun a0 a1 => G1 492 3 3 4 lt34 lt49 a0 (f17 h) a1

theorem c297 : ¬ W m 492 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b22 (t := 3) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 (f17 h)) a1

theorem c298 : E m 0 2 3 → ¬ W m 489 1 3 → False :=
  fun a0 a1 => G4 489 0 2 3 lt23 lt39 a0 a1 rfl

theorem c299 : ¬ W m 489 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → False :=
  fun a0 a1 a2 a3 a4 => b23 (t := 0) (drops (r := 489) (i := 0) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c300 : ¬ W m 489 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b10 (t := 0) (drops (r := 489) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c301 : E m 1 0 1 → ¬ W m 489 2 1 → W m 489 1 0 → False :=
  fun a0 a1 a2 => G3 489 1 0 1 lt01 lt19 a0 a1 a2

theorem c302 : E m 1 0 2 → ¬ W m 489 2 2 → W m 489 1 0 → False :=
  fun a0 a1 a2 => G3 489 1 0 2 lt02 lt29 a0 a1 a2

theorem c303 : W m 489 1 3 → ¬ W m 489 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b10 (t := 1) (drops (r := 489) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c304 : E m 2 1 3 → ¬ W m 489 3 1 → W m 489 2 1 → W m 489 2 3 → False :=
  fun a0 a1 a2 a3 => G2 489 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c305 : E m 2 2 3 → ¬ W m 489 3 2 → W m 489 2 2 → W m 489 2 3 → False :=
  fun a0 a1 a2 a3 => G2 489 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c306 : E m 3 1 2 → W m 489 3 1 → False :=
  fun a0 a1 => G3 489 3 1 2 lt12 lt29 a0 (f18 h) a1

theorem c307 : W m 489 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → False :=
  fun a0 a1 a2 => b11 (t := 3) (drops (r := 489) (i := 2) (b := 4) (by decide) (by decide) a0 (f18 h)) a1 a2

theorem c308 : ¬ W m 506 1 1 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b24 (t := 0) (drops (r := 506) (i := 1) (b := 2) (by decide) (by decide) rfl a0) a1

theorem c309 : W m 506 1 1 → ¬ W m 506 2 1 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b24 (t := 1) (drops (r := 506) (i := 1) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c310 : W m 506 2 1 → ¬ W m 506 3 1 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b24 (t := 2) (drops (r := 506) (i := 1) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c311 : W m 506 3 1 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b24 (t := 3) (drops (r := 506) (i := 1) (b := 2) (by decide) (by decide) a0 (f19 h)) a1

theorem c312 : E m 0 1 2 → ¬ W m 146 1 2 → False :=
  fun a0 a1 => G3 146 0 1 2 lt12 lt29 a0 a1 rfl

theorem c313 : E m 0 1 3 → ¬ W m 146 1 3 → False :=
  fun a0 a1 => G3 146 0 1 3 lt13 lt39 a0 a1 rfl

theorem c314 : E m 0 1 4 → ¬ W m 146 1 1 → False :=
  fun a0 a1 => G2 146 0 1 4 lt14 lt49 a0 a1 rfl rfl

theorem c315 : E m 0 2 4 → ¬ W m 146 1 4 → False :=
  fun a0 a1 => G4 146 0 2 4 lt24 lt49 a0 a1 rfl

theorem c316 : E m 0 3 4 → ¬ W m 146 1 4 → False :=
  fun a0 a1 => G4 146 0 3 4 lt34 lt49 a0 a1 rfl

theorem c317 : E m 1 1 2 → ¬ W m 146 2 2 → W m 146 1 1 → False :=
  fun a0 a1 a2 => G3 146 1 1 2 lt12 lt29 a0 a1 a2

theorem c318 : E m 1 2 3 → ¬ W m 146 2 3 → W m 146 1 2 → False :=
  fun a0 a1 a2 => G3 146 1 2 3 lt23 lt39 a0 a1 a2

theorem c319 : E m 1 2 3 → ¬ W m 146 2 3 → W m 146 1 3 → False :=
  fun a0 a1 a2 => G4 146 1 2 3 lt23 lt39 a0 a1 a2

theorem c320 : E m 1 2 4 → ¬ W m 146 2 2 → W m 146 1 2 → W m 146 1 4 → False :=
  fun a0 a1 a2 a3 => G2 146 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c321 : E m 1 3 4 → ¬ W m 146 2 3 → W m 146 1 3 → W m 146 1 4 → False :=
  fun a0 a1 a2 a3 => G2 146 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c322 : E m 1 3 4 → ¬ W m 146 2 4 → W m 146 1 3 → False :=
  fun a0 a1 a2 => G3 146 1 3 4 lt34 lt49 a0 a1 a2

theorem c323 : E m 1 3 4 → ¬ W m 146 2 4 → W m 146 1 4 → False :=
  fun a0 a1 a2 => G4 146 1 3 4 lt34 lt49 a0 a1 a2

theorem c324 : E m 2 2 3 → ¬ W m 146 3 3 → W m 146 2 2 → False :=
  fun a0 a1 a2 => G3 146 2 2 3 lt23 lt39 a0 a1 a2

theorem c325 : E m 2 2 3 → ¬ W m 146 3 3 → W m 146 2 3 → False :=
  fun a0 a1 a2 => G4 146 2 2 3 lt23 lt39 a0 a1 a2

theorem c326 : E m 2 2 4 → ¬ W m 146 3 4 → W m 146 2 4 → False :=
  fun a0 a1 a2 => G4 146 2 2 4 lt24 lt49 a0 a1 a2

theorem c327 : E m 2 3 4 → ¬ W m 146 3 4 → W m 146 2 3 → False :=
  fun a0 a1 a2 => G3 146 2 3 4 lt34 lt49 a0 a1 a2

theorem c328 : E m 3 3 4 → W m 146 3 3 → False :=
  fun a0 a1 => G3 146 3 3 4 lt34 lt49 a0 (f20 h) a1

theorem c329 : E m 3 3 5 → W m 146 3 3 → False :=
  fun a0 a1 => G3 146 3 3 5 lt35 lt59 a0 (f21 h) a1

theorem c330 : E m 3 4 5 → W m 146 3 4 → False :=
  fun a0 a1 => G3 146 3 4 5 lt45 lt59 a0 (f21 h) a1

theorem c331 : E m 0 1 2 → W m 501 1 1 → False :=
  fun a0 a1 => G0 501 0 1 2 lt12 lt29 a0 a1 bitZero

theorem c332 : E m 0 1 3 → W m 501 1 1 → False :=
  fun a0 a1 => G0 501 0 1 3 lt13 lt39 a0 a1 bitZero

theorem c333 : E m 0 1 3 → W m 501 1 3 → False :=
  fun a0 a1 => G5 501 0 1 3 lt13 lt39 a0 a1 bitZero bitZero

theorem c334 : W m 501 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b15 (t := 0) (rises (r := 501) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c335 : W m 501 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b13 (t := 0) (rises (r := 501) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c336 : E m 1 1 3 → W m 501 2 3 → ¬ W m 501 1 1 → ¬ W m 501 1 3 → False :=
  fun a0 a1 a2 a3 => G5 501 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c337 : ¬ W m 501 1 1 → W m 501 2 1 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b15 (t := 1) (rises (r := 501) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c338 : ¬ W m 501 1 3 → W m 501 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b13 (t := 1) (rises (r := 501) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c339 : E m 2 1 3 → W m 501 3 3 → ¬ W m 501 2 1 → ¬ W m 501 2 3 → False :=
  fun a0 a1 a2 a3 => G5 501 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c340 : ¬ W m 501 2 3 → W m 501 3 3 → ¬ E m 2 0 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b13 (t := 2) (rises (r := 501) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c341 : E m 3 2 3 → ¬ W m 501 3 3 → False :=
  fun a0 a1 => G1 501 3 2 3 lt23 lt39 a0 (f22 h) a1

theorem c342 : E m 0 1 4 → W m 483 1 1 → False :=
  fun a0 a1 => G1 483 0 1 4 lt14 lt49 a0 a1 bitZero

theorem c343 : E m 0 2 3 → W m 483 1 3 → False :=
  fun a0 a1 => G5 483 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c344 : E m 0 3 4 → W m 483 1 4 → False :=
  fun a0 a1 => G5 483 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c345 : W m 483 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b12 (t := 0) (rises (r := 483) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c346 : W m 483 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b13 (t := 0) (rises (r := 483) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c347 : E m 1 1 3 → W m 483 2 3 → ¬ W m 483 1 1 → ¬ W m 483 1 3 → False :=
  fun a0 a1 a2 a3 => G5 483 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c348 : E m 1 1 4 → W m 483 2 1 → ¬ W m 483 1 4 → False :=
  fun a0 a1 a2 => G1 483 1 1 4 lt14 lt49 a0 a1 a2

theorem c349 : E m 1 2 3 → W m 483 2 3 → ¬ W m 483 1 2 → ¬ W m 483 1 3 → False :=
  fun a0 a1 a2 a3 => G5 483 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c350 : E m 2 1 3 → W m 483 3 3 → ¬ W m 483 2 1 → ¬ W m 483 2 3 → False :=
  fun a0 a1 a2 a3 => G5 483 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c351 : ¬ W m 483 2 3 → W m 483 3 3 → ¬ E m 2 0 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b13 (t := 2) (rises (r := 483) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c352 : E m 3 3 4 → ¬ W m 483 3 3 → False :=
  fun a0 a1 => G0 483 3 3 4 lt34 lt49 a0 (f23 h) a1

theorem c353 : E m 0 2 3 → ¬ W m 484 1 3 → False :=
  fun a0 a1 => G3 484 0 2 3 lt23 lt39 a0 a1 rfl

theorem c354 : E m 0 3 4 → W m 484 1 4 → False :=
  fun a0 a1 => G5 484 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c355 : ¬ W m 484 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b11 (t := 0) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c356 : E m 1 2 3 → ¬ W m 484 2 3 → W m 484 1 2 → False :=
  fun a0 a1 a2 => G3 484 1 2 3 lt23 lt39 a0 a1 a2

theorem c357 : E m 1 2 3 → ¬ W m 484 2 3 → W m 484 1 3 → False :=
  fun a0 a1 a2 => G4 484 1 2 3 lt23 lt39 a0 a1 a2

theorem c358 : W m 484 1 2 → ¬ W m 484 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b11 (t := 1) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c359 : ¬ W m 484 1 4 → W m 484 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b21 (t := 1) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c360 : E m 2 2 3 → ¬ W m 484 3 3 → W m 484 2 2 → False :=
  fun a0 a1 a2 => G3 484 2 2 3 lt23 lt39 a0 a1 a2

theorem c361 : W m 484 2 2 → ¬ W m 484 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b11 (t := 2) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c362 : W m 484 2 3 → ¬ W m 484 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b10 (t := 2) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c363 : ¬ W m 484 2 4 → W m 484 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b21 (t := 2) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c364 : E m 3 2 3 → W m 484 3 2 → False :=
  fun a0 a1 => G3 484 3 2 3 lt23 lt39 a0 (f24 h) a1

theorem c365 : W m 484 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b10 (t := 3) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 (f24 h)) a1

theorem c366 : ¬ W m 484 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b21 (t := 3) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 (f25 h)) a1 a2

theorem c367 : E m 0 2 3 → W m 502 1 2 → False :=
  fun a0 a1 => G1 502 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c368 : E m 0 2 3 → ¬ W m 502 1 3 → False :=
  fun a0 a1 => G3 502 0 2 3 lt23 lt39 a0 a1 rfl

theorem c369 : ¬ W m 502 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → False :=
  fun a0 a1 a2 => b0 (t := 0) (drops (r := 502) (i := 1) (b := 3) (by decide) (by decide) rfl a0) a1 a2

theorem c370 : ¬ W m 502 1 2 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b4 (t := 0) (drops (r := 502) (i := 2) (b := 3) (by decide) (by decide) rfl a0) a1

theorem c371 : W m 502 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b2 (t := 0) (rises (r := 502) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c372 : E m 1 1 3 → ¬ W m 502 2 1 → W m 502 1 1 → W m 502 1 3 → False :=
  fun a0 a1 a2 a3 => G2 502 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c373 : E m 1 2 3 → ¬ W m 502 2 3 → W m 502 1 2 → False :=
  fun a0 a1 a2 => G3 502 1 2 3 lt23 lt39 a0 a1 a2

theorem c374 : W m 502 1 1 → ¬ W m 502 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → False :=
  fun a0 a1 a2 a3 => b0 (t := 1) (drops (r := 502) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c375 : ¬ W m 502 1 2 → W m 502 2 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b1 (t := 1) (rises (r := 502) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c376 : W m 502 1 3 → ¬ W m 502 2 3 → False :=
  fun a0 a1 => b5 (t := 1) (drops (r := 502) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c377 : ¬ W m 502 1 3 → W m 502 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b2 (t := 1) (rises (r := 502) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c378 : E m 2 1 3 → ¬ W m 502 3 1 → W m 502 2 1 → W m 502 2 3 → False :=
  fun a0 a1 a2 a3 => G2 502 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c379 : W m 502 2 1 → ¬ W m 502 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → False :=
  fun a0 a1 a2 a3 => b0 (t := 2) (drops (r := 502) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c380 : ¬ W m 502 2 2 → W m 502 3 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b1 (t := 2) (rises (r := 502) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c381 : W m 502 2 3 → ¬ W m 502 3 3 → False :=
  fun a0 a1 => b5 (t := 2) (drops (r := 502) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c382 : ¬ W m 502 2 3 → W m 502 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b2 (t := 2) (rises (r := 502) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c383 : E m 3 1 3 → W m 502 3 1 → W m 502 3 3 → False :=
  fun a0 a1 a2 => G2 502 3 1 3 lt13 lt39 a0 (f26 h) a1 a2

theorem c384 : E m 3 2 3 → ¬ W m 502 3 2 → False :=
  fun a0 a1 => G0 502 3 2 3 lt23 lt39 a0 (f27 h) a1

theorem c385 : E m 3 2 3 → ¬ W m 502 3 3 → False :=
  fun a0 a1 => G1 502 3 2 3 lt23 lt39 a0 (f27 h) a1

theorem c386 : W m 502 3 1 → ¬ E m 3 1 2 → ¬ E m 3 1 3 → False :=
  fun a0 a1 a2 => b0 (t := 3) (drops (r := 502) (i := 1) (b := 3) (by decide) (by decide) a0 (f26 h)) a1 a2

theorem c387 : E m 0 2 3 → ¬ W m 68 1 3 → False :=
  fun a0 a1 => G3 68 0 2 3 lt23 lt39 a0 a1 rfl

theorem c388 : ¬ W m 68 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → ¬ E m 0 2 7 → ¬ E m 0 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b25 (t := 0) (drops (r := 68) (i := 2) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5 a6

theorem c389 : E m 1 2 3 → ¬ W m 68 2 3 → W m 68 1 2 → False :=
  fun a0 a1 a2 => G3 68 1 2 3 lt23 lt39 a0 a1 a2

theorem c390 : E m 1 2 3 → ¬ W m 68 2 3 → W m 68 1 3 → False :=
  fun a0 a1 a2 => G4 68 1 2 3 lt23 lt39 a0 a1 a2

theorem c391 : W m 68 1 3 → ¬ W m 68 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → ¬ E m 1 3 7 → ¬ E m 1 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b17 (t := 1) (drops (r := 68) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c392 : E m 2 3 4 → ¬ W m 68 3 4 → W m 68 2 3 → False :=
  fun a0 a1 a2 => G3 68 2 3 4 lt34 lt49 a0 a1 a2

theorem c393 : E m 2 3 5 → ¬ W m 68 3 5 → W m 68 2 3 → False :=
  fun a0 a1 a2 => G3 68 2 3 5 lt35 lt59 a0 a1 a2

theorem c394 : E m 3 4 5 → W m 68 3 4 → False :=
  fun a0 a1 => G3 68 3 4 5 lt45 lt59 a0 (f28 h) a1

theorem c395 : E m 3 5 6 → W m 68 3 5 → False :=
  fun a0 a1 => G3 68 3 5 6 lt56 lt69 a0 (f29 h) a1

theorem c396 : ¬ W m 499 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → False :=
  fun a0 a1 a2 a3 => b26 (t := 0) (drops (r := 499) (i := 0) (b := 3) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c397 : ¬ W m 499 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → False :=
  fun a0 a1 a2 => b0 (t := 0) (drops (r := 499) (i := 1) (b := 3) (by decide) (by decide) rfl a0) a1 a2

theorem c398 : W m 499 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b12 (t := 0) (rises (r := 499) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c399 : W m 499 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b13 (t := 0) (rises (r := 499) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c400 : E m 1 0 2 → ¬ W m 499 2 2 → W m 499 1 0 → False :=
  fun a0 a1 a2 => G3 499 1 0 2 lt02 lt29 a0 a1 a2

theorem c401 : E m 1 2 3 → W m 499 2 3 → ¬ W m 499 1 2 → ¬ W m 499 1 3 → False :=
  fun a0 a1 a2 a3 => G5 499 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c402 : W m 499 1 1 → ¬ W m 499 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → False :=
  fun a0 a1 a2 a3 => b0 (t := 1) (drops (r := 499) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c403 : E m 2 1 2 → ¬ W m 499 3 1 → W m 499 2 1 → W m 499 2 2 → False :=
  fun a0 a1 a2 a3 => G2 499 2 1 2 lt12 lt29 a0 a1 a2 a3

theorem c404 : ¬ W m 499 2 3 → W m 499 3 3 → ¬ E m 2 0 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b13 (t := 2) (rises (r := 499) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c405 : E m 3 2 3 → ¬ W m 499 3 3 → False :=
  fun a0 a1 => G1 499 3 2 3 lt23 lt39 a0 (f30 h) a1

theorem c406 : W m 499 3 1 → ¬ E m 3 1 2 → ¬ E m 3 1 3 → False :=
  fun a0 a1 a2 => b0 (t := 3) (drops (r := 499) (i := 1) (b := 3) (by decide) (by decide) a0 (f31 h)) a1 a2

theorem c407 : E m 0 2 3 → ¬ W m 486 1 3 → False :=
  fun a0 a1 => G3 486 0 2 3 lt23 lt39 a0 a1 rfl

theorem c408 : ¬ W m 486 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → False :=
  fun a0 a1 a2 a3 => b27 (t := 0) (drops (r := 486) (i := 1) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c409 : ¬ W m 486 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b11 (t := 0) (drops (r := 486) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c410 : E m 1 1 3 → ¬ W m 486 2 3 → W m 486 1 1 → False :=
  fun a0 a1 a2 => G3 486 1 1 3 lt13 lt39 a0 a1 a2

theorem c411 : W m 486 1 1 → ¬ W m 486 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b27 (t := 1) (drops (r := 486) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c412 : W m 486 1 2 → ¬ W m 486 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b11 (t := 1) (drops (r := 486) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c413 : W m 486 1 3 → ¬ W m 486 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b10 (t := 1) (drops (r := 486) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c414 : E m 2 1 3 → ¬ W m 486 3 1 → W m 486 2 1 → W m 486 2 3 → False :=
  fun a0 a1 a2 a3 => G2 486 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c415 : E m 2 2 3 → ¬ W m 486 3 2 → W m 486 2 2 → W m 486 2 3 → False :=
  fun a0 a1 a2 a3 => G2 486 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c416 : E m 3 1 2 → W m 486 3 1 → False :=
  fun a0 a1 => G3 486 3 1 2 lt12 lt29 a0 (f32 h) a1

theorem c417 : E m 3 1 2 → W m 486 3 2 → False :=
  fun a0 a1 => G4 486 3 1 2 lt12 lt29 a0 (f32 h) a1

theorem c418 : E m 0 2 4 → ¬ W m 212 1 2 → False :=
  fun a0 a1 => G2 212 0 2 4 lt24 lt49 a0 a1 rfl rfl

theorem c419 : E m 1 2 3 → ¬ W m 212 2 3 → W m 212 1 2 → False :=
  fun a0 a1 a2 => G3 212 1 2 3 lt23 lt39 a0 a1 a2

theorem c420 : W m 212 1 2 → ¬ W m 212 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → ¬ E m 1 2 7 → ¬ E m 1 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b25 (t := 1) (drops (r := 212) (i := 2) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c421 : E m 2 2 3 → ¬ W m 212 3 3 → W m 212 2 2 → False :=
  fun a0 a1 a2 => G3 212 2 2 3 lt23 lt39 a0 a1 a2

theorem c422 : W m 212 2 3 → ¬ W m 212 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → ¬ E m 2 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b17 (t := 2) (drops (r := 212) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c423 : E m 3 3 4 → W m 212 3 3 → False :=
  fun a0 a1 => G3 212 3 3 4 lt34 lt49 a0 (f33 h) a1

theorem c424 : E m 0 1 3 → ¬ W m 466 1 3 → False :=
  fun a0 a1 => G3 466 0 1 3 lt13 lt39 a0 a1 rfl

theorem c425 : E m 0 1 4 → ¬ W m 466 1 1 → False :=
  fun a0 a1 => G2 466 0 1 4 lt14 lt49 a0 a1 rfl rfl

theorem c426 : E m 0 1 4 → ¬ W m 466 1 4 → False :=
  fun a0 a1 => G3 466 0 1 4 lt14 lt49 a0 a1 rfl

theorem c427 : E m 0 2 4 → ¬ W m 466 1 4 → False :=
  fun a0 a1 => G4 466 0 2 4 lt24 lt49 a0 a1 rfl

theorem c428 : E m 0 3 4 → ¬ W m 466 1 4 → False :=
  fun a0 a1 => G4 466 0 3 4 lt34 lt49 a0 a1 rfl

theorem c429 : ¬ W m 466 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 5 → False :=
  fun a0 a1 a2 a3 a4 => b28 (t := 0) (drops (r := 466) (i := 1) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c430 : E m 1 1 2 → ¬ W m 466 2 2 → W m 466 1 1 → False :=
  fun a0 a1 a2 => G3 466 1 1 2 lt12 lt29 a0 a1 a2

theorem c431 : E m 1 1 4 → ¬ W m 466 2 1 → W m 466 1 1 → W m 466 1 4 → False :=
  fun a0 a1 a2 a3 => G2 466 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c432 : E m 1 2 3 → ¬ W m 466 2 3 → W m 466 1 3 → False :=
  fun a0 a1 a2 => G4 466 1 2 3 lt23 lt39 a0 a1 a2

theorem c433 : E m 1 3 4 → ¬ W m 466 2 3 → W m 466 1 3 → W m 466 1 4 → False :=
  fun a0 a1 a2 a3 => G2 466 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c434 : W m 466 1 1 → ¬ W m 466 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → ¬ E m 1 1 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b28 (t := 1) (drops (r := 466) (i := 1) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c435 : W m 466 1 4 → ¬ W m 466 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b8 (t := 1) (drops (r := 466) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c436 : E m 2 1 2 → ¬ W m 466 3 2 → W m 466 2 1 → False :=
  fun a0 a1 a2 => G3 466 2 1 2 lt12 lt29 a0 a1 a2

theorem c437 : E m 2 2 3 → ¬ W m 466 3 3 → W m 466 2 2 → False :=
  fun a0 a1 a2 => G3 466 2 2 3 lt23 lt39 a0 a1 a2

theorem c438 : E m 2 2 3 → ¬ W m 466 3 3 → W m 466 2 3 → False :=
  fun a0 a1 a2 => G4 466 2 2 3 lt23 lt39 a0 a1 a2

theorem c439 : E m 2 2 4 → ¬ W m 466 3 2 → W m 466 2 2 → W m 466 2 4 → False :=
  fun a0 a1 a2 a3 => G2 466 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c440 : E m 3 2 3 → W m 466 3 2 → False :=
  fun a0 a1 => G3 466 3 2 3 lt23 lt39 a0 (f34 h) a1

theorem c441 : W m 466 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b9 (t := 3) (drops (r := 466) (i := 3) (b := 5) (by decide) (by decide) a0 (f34 h)) a1 a2

theorem c442 : E m 0 3 4 → ¬ W m 472 1 3 → False :=
  fun a0 a1 => G2 472 0 3 4 lt34 lt49 a0 a1 rfl rfl

theorem c443 : E m 0 4 5 → W m 472 1 4 → False :=
  fun a0 a1 => G1 472 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c444 : ¬ W m 472 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → False :=
  fun a0 a1 a2 => b9 (t := 0) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) rfl a0) a1 a2

theorem c445 : ¬ W m 472 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b8 (t := 0) (drops (r := 472) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c446 : W m 472 1 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 => b29 (t := 0) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) bitZero a0) a1 a2

theorem c447 : E m 1 4 5 → W m 472 2 4 → ¬ W m 472 1 5 → False :=
  fun a0 a1 a2 => G1 472 1 4 5 lt45 lt59 a0 a1 a2

theorem c448 : W m 472 1 3 → ¬ W m 472 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b9 (t := 1) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c449 : W m 472 1 4 → ¬ W m 472 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b8 (t := 1) (drops (r := 472) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c450 : ¬ W m 472 1 4 → W m 472 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b30 (t := 1) (rises (r := 472) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c451 : ¬ W m 472 1 5 → W m 472 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 => b29 (t := 1) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c452 : E m 2 3 4 → ¬ W m 472 3 3 → W m 472 2 3 → W m 472 2 4 → False :=
  fun a0 a1 a2 a3 => G2 472 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c453 : W m 472 2 3 → ¬ W m 472 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b9 (t := 2) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c454 : ¬ W m 472 2 4 → W m 472 3 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b30 (t := 2) (rises (r := 472) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c455 : ¬ W m 472 2 5 → W m 472 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b29 (t := 2) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c456 : W m 472 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b9 (t := 3) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) a0 (f35 h)) a1 a2

theorem c457 : ¬ W m 472 3 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b30 (t := 3) (rises (r := 472) (i := 4) (b := 3) (by decide) (by decide) a0 (f36 h)) a1

theorem c458 : ¬ W m 472 3 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 => b29 (t := 3) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) a0 (f37 h)) a1 a2

theorem c459 : E m 0 3 4 → W m 485 1 4 → False :=
  fun a0 a1 => G5 485 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c460 : W m 485 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b15 (t := 0) (rises (r := 485) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c461 : W m 485 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b13 (t := 0) (rises (r := 485) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c462 : E m 1 1 3 → W m 485 2 3 → ¬ W m 485 1 1 → ¬ W m 485 1 3 → False :=
  fun a0 a1 a2 a3 => G5 485 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c463 : E m 1 2 4 → W m 485 2 2 → ¬ W m 485 1 4 → False :=
  fun a0 a1 a2 => G1 485 1 2 4 lt24 lt49 a0 a1 a2

theorem c464 : E m 2 2 3 → W m 485 3 3 → ¬ W m 485 2 2 → ¬ W m 485 2 3 → False :=
  fun a0 a1 a2 a3 => G5 485 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c465 : E m 3 3 4 → ¬ W m 485 3 3 → False :=
  fun a0 a1 => G0 485 3 3 4 lt34 lt49 a0 (f38 h) a1

theorem c466 : E m 0 2 5 → W m 474 1 5 → False :=
  fun a0 a1 => G5 474 0 2 5 lt25 lt59 a0 a1 bitZero bitZero

theorem c467 : E m 0 3 4 → ¬ W m 474 1 3 → False :=
  fun a0 a1 => G2 474 0 3 4 lt34 lt49 a0 a1 rfl rfl

theorem c468 : ¬ W m 474 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 5 → False :=
  fun a0 a1 a2 a3 a4 => b28 (t := 0) (drops (r := 474) (i := 1) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c469 : W m 474 1 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b1 (t := 0) (rises (r := 474) (i := 2) (b := 1) (by decide) (by decide) bitZero a0) a1

theorem c470 : W m 474 1 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b31 (t := 0) (rises (r := 474) (i := 5) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c471 : E m 1 2 3 → ¬ W m 474 2 3 → W m 474 1 3 → False :=
  fun a0 a1 a2 => G4 474 1 2 3 lt23 lt39 a0 a1 a2

theorem c472 : E m 1 2 4 → W m 474 2 2 → ¬ W m 474 1 2 → False :=
  fun a0 a1 a2 => G0 474 1 2 4 lt24 lt49 a0 a1 a2

theorem c473 : E m 1 3 5 → W m 474 2 3 → ¬ W m 474 1 5 → False :=
  fun a0 a1 a2 => G1 474 1 3 5 lt35 lt59 a0 a1 a2

theorem c474 : W m 474 1 1 → ¬ W m 474 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → ¬ E m 1 1 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b28 (t := 1) (drops (r := 474) (i := 1) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c475 : ¬ W m 474 1 5 → W m 474 2 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b31 (t := 1) (rises (r := 474) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c476 : E m 2 1 3 → ¬ W m 474 3 1 → W m 474 2 1 → W m 474 2 3 → False :=
  fun a0 a1 a2 a3 => G2 474 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c477 : E m 2 2 3 → W m 474 3 3 → ¬ W m 474 2 2 → ¬ W m 474 2 3 → False :=
  fun a0 a1 a2 a3 => G5 474 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c478 : ¬ W m 474 2 5 → W m 474 3 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b31 (t := 2) (rises (r := 474) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c479 : E m 3 1 2 → W m 474 3 1 → False :=
  fun a0 a1 => G3 474 3 1 2 lt12 lt29 a0 (f39 h) a1

theorem c480 : E m 3 4 5 → ¬ W m 474 3 5 → False :=
  fun a0 a1 => G1 474 3 4 5 lt45 lt59 a0 (f40 h) a1

theorem c481 : ¬ W m 474 3 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 => b2 (t := 3) (rises (r := 474) (i := 3) (b := 1) (by decide) (by decide) a0 (f41 h)) a1 a2

theorem c482 : E m 0 3 5 → W m 470 1 5 → False :=
  fun a0 a1 => G5 470 0 3 5 lt35 lt59 a0 a1 bitZero bitZero

theorem c483 : W m 470 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b2 (t := 0) (rises (r := 470) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c484 : W m 470 1 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b31 (t := 0) (rises (r := 470) (i := 5) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c485 : E m 1 2 5 → W m 470 2 2 → ¬ W m 470 1 5 → False :=
  fun a0 a1 a2 => G1 470 1 2 5 lt25 lt59 a0 a1 a2

theorem c486 : ¬ W m 470 1 3 → W m 470 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b2 (t := 1) (rises (r := 470) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c487 : ¬ W m 470 1 5 → W m 470 2 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b31 (t := 1) (rises (r := 470) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c488 : E m 2 2 3 → W m 470 3 3 → ¬ W m 470 2 2 → ¬ W m 470 2 3 → False :=
  fun a0 a1 a2 a3 => G5 470 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c489 : ¬ W m 470 2 5 → W m 470 3 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b31 (t := 2) (rises (r := 470) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c490 : E m 3 4 5 → ¬ W m 470 3 5 → False :=
  fun a0 a1 => G1 470 3 4 5 lt45 lt59 a0 (f42 h) a1

theorem c491 : ¬ W m 470 3 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 => b2 (t := 3) (rises (r := 470) (i := 3) (b := 1) (by decide) (by decide) a0 (f43 h)) a1 a2

theorem c492 : W m 494 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b32 (t := 0) (rises (r := 494) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c493 : E m 1 3 4 → W m 494 2 3 → ¬ W m 494 1 4 → False :=
  fun a0 a1 a2 => G1 494 1 3 4 lt34 lt49 a0 a1 a2

theorem c494 : ¬ W m 494 1 4 → W m 494 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b32 (t := 1) (rises (r := 494) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c495 : E m 2 2 4 → W m 494 3 2 → ¬ W m 494 2 4 → False :=
  fun a0 a1 a2 => G1 494 2 2 4 lt24 lt49 a0 a1 a2

theorem c496 : ¬ W m 494 2 3 → W m 494 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b2 (t := 2) (rises (r := 494) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c497 : E m 3 2 3 → ¬ W m 494 3 3 → False :=
  fun a0 a1 => G1 494 3 2 3 lt23 lt39 a0 (f44 h) a1

theorem c498 : ¬ W m 494 3 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b1 (t := 3) (rises (r := 494) (i := 2) (b := 1) (by decide) (by decide) a0 (f44 h)) a1

theorem c499 : E m 0 1 2 → ¬ W m 482 1 2 → False :=
  fun a0 a1 => G3 482 0 1 2 lt12 lt29 a0 a1 rfl

theorem c500 : E m 0 1 3 → ¬ W m 482 1 3 → False :=
  fun a0 a1 => G3 482 0 1 3 lt13 lt39 a0 a1 rfl

theorem c501 : E m 0 1 4 → ¬ W m 482 1 4 → False :=
  fun a0 a1 => G3 482 0 1 4 lt14 lt49 a0 a1 rfl

theorem c502 : ¬ W m 482 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → False :=
  fun a0 a1 a2 a3 => b27 (t := 0) (drops (r := 482) (i := 1) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c503 : W m 482 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b32 (t := 0) (rises (r := 482) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c504 : E m 1 1 2 → ¬ W m 482 2 2 → W m 482 1 1 → False :=
  fun a0 a1 a2 => G3 482 1 1 2 lt12 lt29 a0 a1 a2

theorem c505 : E m 1 1 3 → ¬ W m 482 2 3 → W m 482 1 1 → False :=
  fun a0 a1 a2 => G3 482 1 1 3 lt13 lt39 a0 a1 a2

theorem c506 : E m 1 1 3 → ¬ W m 482 2 3 → W m 482 1 3 → False :=
  fun a0 a1 a2 => G4 482 1 1 3 lt13 lt39 a0 a1 a2

theorem c507 : E m 1 2 3 → ¬ W m 482 2 3 → W m 482 1 2 → False :=
  fun a0 a1 a2 => G3 482 1 2 3 lt23 lt39 a0 a1 a2

theorem c508 : E m 1 2 3 → ¬ W m 482 2 3 → W m 482 1 3 → False :=
  fun a0 a1 a2 => G4 482 1 2 3 lt23 lt39 a0 a1 a2

theorem c509 : E m 1 2 4 → ¬ W m 482 2 4 → W m 482 1 2 → False :=
  fun a0 a1 a2 => G3 482 1 2 4 lt24 lt49 a0 a1 a2

theorem c510 : E m 1 3 4 → W m 482 2 3 → ¬ W m 482 1 4 → False :=
  fun a0 a1 a2 => G1 482 1 3 4 lt34 lt49 a0 a1 a2

theorem c511 : W m 482 1 1 → ¬ W m 482 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b27 (t := 1) (drops (r := 482) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c512 : W m 482 1 2 → ¬ W m 482 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b11 (t := 1) (drops (r := 482) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c513 : W m 482 1 3 → ¬ W m 482 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b10 (t := 1) (drops (r := 482) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c514 : W m 482 1 4 → ¬ W m 482 2 4 → False :=
  fun a0 a1 => b33 (t := 1) (drops (r := 482) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c515 : E m 2 1 2 → ¬ W m 482 3 2 → W m 482 2 1 → False :=
  fun a0 a1 a2 => G3 482 2 1 2 lt12 lt29 a0 a1 a2

theorem c516 : E m 2 2 3 → ¬ W m 482 3 3 → W m 482 2 2 → False :=
  fun a0 a1 a2 => G3 482 2 2 3 lt23 lt39 a0 a1 a2

theorem c517 : E m 2 2 3 → ¬ W m 482 3 3 → W m 482 2 3 → False :=
  fun a0 a1 a2 => G4 482 2 2 3 lt23 lt39 a0 a1 a2

theorem c518 : W m 482 2 2 → ¬ W m 482 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b11 (t := 2) (drops (r := 482) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c519 : W m 482 2 3 → ¬ W m 482 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b10 (t := 2) (drops (r := 482) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c520 : W m 482 2 4 → ¬ W m 482 3 4 → False :=
  fun a0 a1 => b33 (t := 2) (drops (r := 482) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c521 : E m 3 1 3 → W m 482 3 3 → False :=
  fun a0 a1 => G4 482 3 1 3 lt13 lt39 a0 (f45 h) a1

theorem c522 : E m 3 2 3 → W m 482 3 2 → False :=
  fun a0 a1 => G3 482 3 2 3 lt23 lt39 a0 (f45 h) a1

theorem c523 : E m 3 2 3 → W m 482 3 3 → False :=
  fun a0 a1 => G4 482 3 2 3 lt23 lt39 a0 (f45 h) a1

theorem c524 : E m 3 3 4 → W m 482 3 3 → W m 482 3 4 → False :=
  fun a0 a1 a2 => G2 482 3 3 4 lt34 lt49 a0 (f45 h) a1 a2

theorem c525 : W m 482 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b10 (t := 3) (drops (r := 482) (i := 3) (b := 4) (by decide) (by decide) a0 (f45 h)) a1

theorem c526 : E m 0 1 2 → ¬ W m 386 1 2 → False :=
  fun a0 a1 => G3 386 0 1 2 lt12 lt29 a0 a1 rfl

theorem c527 : E m 0 1 3 → ¬ W m 386 1 3 → False :=
  fun a0 a1 => G3 386 0 1 3 lt13 lt39 a0 a1 rfl

theorem c528 : E m 1 2 3 → ¬ W m 386 2 3 → W m 386 1 2 → False :=
  fun a0 a1 a2 => G3 386 1 2 3 lt23 lt39 a0 a1 a2

theorem c529 : E m 1 2 3 → ¬ W m 386 2 3 → W m 386 1 3 → False :=
  fun a0 a1 a2 => G4 386 1 2 3 lt23 lt39 a0 a1 a2

theorem c530 : E m 1 2 4 → ¬ W m 386 2 4 → W m 386 1 2 → False :=
  fun a0 a1 a2 => G3 386 1 2 4 lt24 lt49 a0 a1 a2

theorem c531 : E m 1 3 4 → ¬ W m 386 2 4 → W m 386 1 3 → False :=
  fun a0 a1 a2 => G3 386 1 3 4 lt34 lt49 a0 a1 a2

theorem c532 : W m 386 1 3 → ¬ W m 386 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b18 (t := 1) (drops (r := 386) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c533 : E m 2 3 4 → ¬ W m 386 3 4 → W m 386 2 3 → False :=
  fun a0 a1 a2 => G3 386 2 3 4 lt34 lt49 a0 a1 a2

theorem c534 : E m 2 3 5 → ¬ W m 386 3 5 → W m 386 2 3 → False :=
  fun a0 a1 a2 => G3 386 2 3 5 lt35 lt59 a0 a1 a2

theorem c535 : E m 2 4 5 → ¬ W m 386 3 5 → W m 386 2 4 → False :=
  fun a0 a1 a2 => G3 386 2 4 5 lt45 lt59 a0 a1 a2

theorem c536 : E m 3 4 5 → W m 386 3 4 → False :=
  fun a0 a1 => G3 386 3 4 5 lt45 lt59 a0 (f46 h) a1

theorem c537 : W m 386 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b20 (t := 3) (drops (r := 386) (i := 5) (b := 6) (by decide) (by decide) a0 (f46 h)) a1

theorem c538 : E m 0 2 3 → ¬ W m 364 1 2 → False :=
  fun a0 a1 => G2 364 0 2 3 lt23 lt39 a0 a1 rfl rfl

theorem c539 : E m 0 3 5 → ¬ W m 364 1 3 → False :=
  fun a0 a1 => G2 364 0 3 5 lt35 lt59 a0 a1 rfl rfl

theorem c540 : E m 0 3 5 → ¬ W m 364 1 5 → False :=
  fun a0 a1 => G3 364 0 3 5 lt35 lt59 a0 a1 rfl

theorem c541 : E m 0 4 5 → ¬ W m 364 1 5 → False :=
  fun a0 a1 => G4 364 0 4 5 lt45 lt59 a0 a1 rfl

theorem c542 : ¬ W m 364 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → ¬ E m 0 2 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b34 (t := 0) (drops (r := 364) (i := 2) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c543 : E m 1 2 5 → ¬ W m 364 2 2 → W m 364 1 2 → W m 364 1 5 → False :=
  fun a0 a1 a2 a3 => G2 364 1 2 5 lt25 lt59 a0 a1 a2 a3

theorem c544 : E m 1 3 4 → ¬ W m 364 2 4 → W m 364 1 3 → False :=
  fun a0 a1 a2 => G3 364 1 3 4 lt34 lt49 a0 a1 a2

theorem c545 : E m 2 2 4 → ¬ W m 364 3 2 → W m 364 2 2 → W m 364 2 4 → False :=
  fun a0 a1 a2 a3 => G2 364 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c546 : W m 364 2 2 → ¬ W m 364 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → ¬ E m 2 2 7 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b34 (t := 2) (drops (r := 364) (i := 2) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c547 : E m 3 2 3 → W m 364 3 2 → False :=
  fun a0 a1 => G3 364 3 2 3 lt23 lt39 a0 (f47 h) a1

theorem c548 : E m 0 1 4 → W m 487 1 1 → False :=
  fun a0 a1 => G1 487 0 1 4 lt14 lt49 a0 a1 bitZero

theorem c549 : E m 0 2 3 → W m 487 1 2 → False :=
  fun a0 a1 => G1 487 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c550 : E m 0 3 4 → W m 487 1 3 → False :=
  fun a0 a1 => G0 487 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c551 : E m 0 3 4 → W m 487 1 4 → False :=
  fun a0 a1 => G5 487 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c552 : W m 487 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b13 (t := 0) (rises (r := 487) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c553 : W m 487 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b14 (t := 0) (rises (r := 487) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c554 : E m 1 1 2 → W m 487 2 2 → ¬ W m 487 1 1 → ¬ W m 487 1 2 → False :=
  fun a0 a1 a2 a3 => G5 487 1 1 2 lt12 lt29 a0 a1 a2 a3

theorem c555 : E m 1 1 3 → W m 487 2 3 → ¬ W m 487 1 1 → ¬ W m 487 1 3 → False :=
  fun a0 a1 a2 a3 => G5 487 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c556 : E m 1 1 4 → W m 487 2 1 → ¬ W m 487 1 4 → False :=
  fun a0 a1 a2 => G1 487 1 1 4 lt14 lt49 a0 a1 a2

theorem c557 : E m 1 3 4 → W m 487 2 4 → ¬ W m 487 1 3 → ¬ W m 487 1 4 → False :=
  fun a0 a1 a2 a3 => G5 487 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c558 : ¬ W m 487 1 3 → W m 487 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b13 (t := 1) (rises (r := 487) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c559 : E m 2 1 3 → W m 487 3 3 → ¬ W m 487 2 1 → ¬ W m 487 2 3 → False :=
  fun a0 a1 a2 a3 => G5 487 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c560 : E m 2 2 4 → W m 487 3 2 → ¬ W m 487 2 2 → False :=
  fun a0 a1 a2 => G0 487 2 2 4 lt24 lt49 a0 a1 a2

theorem c561 : E m 2 2 4 → W m 487 3 2 → ¬ W m 487 2 4 → False :=
  fun a0 a1 a2 => G1 487 2 2 4 lt24 lt49 a0 a1 a2

theorem c562 : E m 2 3 4 → W m 487 3 3 → ¬ W m 487 2 3 → False :=
  fun a0 a1 a2 => G0 487 2 3 4 lt34 lt49 a0 a1 a2

theorem c563 : ¬ W m 487 2 2 → W m 487 3 2 → ¬ E m 2 0 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 a3 => b12 (t := 2) (rises (r := 487) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c564 : E m 3 2 3 → ¬ W m 487 3 2 → False :=
  fun a0 a1 => G0 487 3 2 3 lt23 lt39 a0 (f48 h) a1

theorem c565 : E m 3 2 3 → ¬ W m 487 3 3 → False :=
  fun a0 a1 => G1 487 3 2 3 lt23 lt39 a0 (f48 h) a1

theorem c566 : E m 0 1 3 → ¬ W m 387 1 3 → False :=
  fun a0 a1 => G3 387 0 1 3 lt13 lt39 a0 a1 rfl

theorem c567 : E m 1 0 3 → ¬ W m 387 2 3 → W m 387 1 3 → False :=
  fun a0 a1 a2 => G4 387 1 0 3 lt03 lt39 a0 a1 a2

theorem c568 : E m 2 2 3 → ¬ W m 387 3 3 → W m 387 2 3 → False :=
  fun a0 a1 a2 => G4 387 2 2 3 lt23 lt39 a0 a1 a2

theorem c569 : E m 3 3 4 → W m 387 3 3 → False :=
  fun a0 a1 => G3 387 3 3 4 lt34 lt49 a0 (f49 h) a1

theorem c570 : ¬ W m 488 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b10 (t := 0) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c571 : W m 488 1 3 → ¬ W m 488 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b10 (t := 1) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c572 : W m 488 2 3 → ¬ W m 488 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b10 (t := 2) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c573 : W m 488 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b10 (t := 3) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 (f50 h)) a1

theorem c574 : E m 0 0 2 → ¬ W m 325 1 2 → False :=
  fun a0 a1 => G3 325 0 0 2 lt02 lt29 a0 a1 rfl

theorem c575 : E m 0 0 3 → ¬ W m 325 1 3 → False :=
  fun a0 a1 => G3 325 0 0 3 lt03 lt39 a0 a1 rfl

theorem c576 : E m 0 2 3 → ¬ W m 325 1 3 → False :=
  fun a0 a1 => G3 325 0 2 3 lt23 lt39 a0 a1 rfl

theorem c577 : E m 1 0 3 → ¬ W m 325 2 3 → W m 325 1 3 → False :=
  fun a0 a1 a2 => G4 325 1 0 3 lt03 lt39 a0 a1 a2

theorem c578 : E m 1 1 3 → ¬ W m 325 2 3 → W m 325 1 3 → False :=
  fun a0 a1 a2 => G4 325 1 1 3 lt13 lt39 a0 a1 a2

theorem c579 : E m 1 2 3 → ¬ W m 325 2 3 → W m 325 1 2 → False :=
  fun a0 a1 a2 => G3 325 1 2 3 lt23 lt39 a0 a1 a2

theorem c580 : E m 1 2 3 → ¬ W m 325 2 3 → W m 325 1 3 → False :=
  fun a0 a1 a2 => G4 325 1 2 3 lt23 lt39 a0 a1 a2

theorem c581 : E m 2 0 3 → ¬ W m 325 3 3 → W m 325 2 3 → False :=
  fun a0 a1 a2 => G4 325 2 0 3 lt03 lt39 a0 a1 a2

theorem c582 : E m 2 1 3 → ¬ W m 325 3 3 → W m 325 2 3 → False :=
  fun a0 a1 a2 => G4 325 2 1 3 lt13 lt39 a0 a1 a2

theorem c583 : E m 2 2 3 → ¬ W m 325 3 3 → W m 325 2 3 → False :=
  fun a0 a1 a2 => G4 325 2 2 3 lt23 lt39 a0 a1 a2

theorem c584 : E m 3 3 4 → W m 325 3 3 → False :=
  fun a0 a1 => G3 325 3 3 4 lt34 lt49 a0 (f51 h) a1

theorem c585 : E m 0 1 2 → W m 491 1 1 → False :=
  fun a0 a1 => G1 491 0 1 2 lt12 lt29 a0 a1 bitZero

theorem c586 : E m 0 1 4 → W m 491 1 1 → False :=
  fun a0 a1 => G1 491 0 1 4 lt14 lt49 a0 a1 bitZero

theorem c587 : E m 0 2 3 → W m 491 1 2 → False :=
  fun a0 a1 => G0 491 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c588 : E m 0 3 4 → W m 491 1 3 → False :=
  fun a0 a1 => G1 491 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c589 : E m 1 1 3 → W m 491 2 3 → ¬ W m 491 1 1 → ¬ W m 491 1 3 → False :=
  fun a0 a1 a2 a3 => G5 491 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c590 : ¬ W m 491 1 1 → W m 491 2 1 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b15 (t := 1) (rises (r := 491) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c591 : ¬ W m 491 1 2 → W m 491 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b12 (t := 1) (rises (r := 491) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c592 : E m 2 1 2 → W m 491 3 2 → ¬ W m 491 2 1 → ¬ W m 491 2 2 → False :=
  fun a0 a1 a2 a3 => G5 491 2 1 2 lt12 lt29 a0 a1 a2 a3

theorem c593 : ¬ W m 491 2 3 → W m 491 3 3 → ¬ E m 2 0 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b13 (t := 2) (rises (r := 491) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c594 : E m 3 2 3 → ¬ W m 491 3 2 → False :=
  fun a0 a1 => G0 491 3 2 3 lt23 lt39 a0 (f52 h) a1

theorem c595 : E m 3 2 3 → ¬ W m 491 3 3 → False :=
  fun a0 a1 => G1 491 3 2 3 lt23 lt39 a0 (f52 h) a1

theorem c596 : E m 0 1 4 → W m 493 1 1 → False :=
  fun a0 a1 => G0 493 0 1 4 lt14 lt49 a0 a1 bitZero

theorem c597 : E m 0 1 4 → W m 493 1 4 → False :=
  fun a0 a1 => G5 493 0 1 4 lt14 lt49 a0 a1 bitZero bitZero

theorem c598 : E m 1 1 2 → W m 493 2 1 → ¬ W m 493 1 1 → False :=
  fun a0 a1 a2 => G0 493 1 1 2 lt12 lt29 a0 a1 a2

theorem c599 : E m 1 3 4 → W m 493 2 3 → ¬ W m 493 1 4 → False :=
  fun a0 a1 a2 => G1 493 1 3 4 lt34 lt49 a0 a1 a2

theorem c600 : E m 2 1 3 → W m 493 3 3 → ¬ W m 493 2 1 → ¬ W m 493 2 3 → False :=
  fun a0 a1 a2 a3 => G5 493 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c601 : E m 3 2 3 → ¬ W m 493 3 3 → False :=
  fun a0 a1 => G1 493 3 2 3 lt23 lt39 a0 (f53 h) a1

theorem c602 : E m 0 3 4 → ¬ W m 456 1 4 → False :=
  fun a0 a1 => G3 456 0 3 4 lt34 lt49 a0 a1 rfl

theorem c603 : ¬ W m 456 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → False :=
  fun a0 a1 a2 => b9 (t := 0) (drops (r := 456) (i := 3) (b := 5) (by decide) (by decide) rfl a0) a1 a2

theorem c604 : E m 1 3 4 → ¬ W m 456 2 4 → W m 456 1 3 → False :=
  fun a0 a1 a2 => G3 456 1 3 4 lt34 lt49 a0 a1 a2

theorem c605 : W m 456 1 3 → ¬ W m 456 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b9 (t := 1) (drops (r := 456) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c606 : W m 456 1 4 → ¬ W m 456 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b8 (t := 1) (drops (r := 456) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c607 : E m 2 3 4 → ¬ W m 456 3 4 → W m 456 2 3 → False :=
  fun a0 a1 a2 => G3 456 2 3 4 lt34 lt49 a0 a1 a2

theorem c608 : W m 456 2 3 → ¬ W m 456 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b9 (t := 2) (drops (r := 456) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c609 : W m 456 2 4 → ¬ W m 456 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b8 (t := 2) (drops (r := 456) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c610 : E m 3 3 4 → W m 456 3 3 → False :=
  fun a0 a1 => G3 456 3 3 4 lt34 lt49 a0 (f54 h) a1

theorem c611 : E m 3 3 4 → W m 456 3 4 → False :=
  fun a0 a1 => G4 456 3 3 4 lt34 lt49 a0 (f54 h) a1

theorem c612 : W m 456 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b8 (t := 3) (drops (r := 456) (i := 4) (b := 5) (by decide) (by decide) a0 (f54 h)) a1

theorem c613 : E m 0 1 2 → ¬ W m 450 1 2 → False :=
  fun a0 a1 => G3 450 0 1 2 lt12 lt29 a0 a1 rfl

theorem c614 : E m 0 1 3 → ¬ W m 450 1 3 → False :=
  fun a0 a1 => G3 450 0 1 3 lt13 lt39 a0 a1 rfl

theorem c615 : ¬ W m 450 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 5 → False :=
  fun a0 a1 a2 a3 a4 => b28 (t := 0) (drops (r := 450) (i := 1) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c616 : E m 1 1 2 → ¬ W m 450 2 2 → W m 450 1 1 → False :=
  fun a0 a1 a2 => G3 450 1 1 2 lt12 lt29 a0 a1 a2

theorem c617 : E m 1 1 3 → ¬ W m 450 2 3 → W m 450 1 1 → False :=
  fun a0 a1 a2 => G3 450 1 1 3 lt13 lt39 a0 a1 a2

theorem c618 : E m 1 2 4 → ¬ W m 450 2 4 → W m 450 1 2 → False :=
  fun a0 a1 a2 => G3 450 1 2 4 lt24 lt49 a0 a1 a2

theorem c619 : E m 1 3 4 → ¬ W m 450 2 4 → W m 450 1 3 → False :=
  fun a0 a1 a2 => G3 450 1 3 4 lt34 lt49 a0 a1 a2

theorem c620 : W m 450 1 2 → ¬ W m 450 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b6 (t := 1) (drops (r := 450) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c621 : E m 2 2 3 → ¬ W m 450 3 3 → W m 450 2 2 → False :=
  fun a0 a1 a2 => G3 450 2 2 3 lt23 lt39 a0 a1 a2

theorem c622 : E m 2 2 3 → ¬ W m 450 3 3 → W m 450 2 3 → False :=
  fun a0 a1 a2 => G4 450 2 2 3 lt23 lt39 a0 a1 a2

theorem c623 : E m 2 2 4 → ¬ W m 450 3 4 → W m 450 2 2 → False :=
  fun a0 a1 a2 => G3 450 2 2 4 lt24 lt49 a0 a1 a2

theorem c624 : E m 2 2 4 → ¬ W m 450 3 4 → W m 450 2 4 → False :=
  fun a0 a1 a2 => G4 450 2 2 4 lt24 lt49 a0 a1 a2

theorem c625 : E m 2 3 4 → ¬ W m 450 3 4 → W m 450 2 3 → False :=
  fun a0 a1 a2 => G3 450 2 3 4 lt34 lt49 a0 a1 a2

theorem c626 : W m 450 2 4 → ¬ W m 450 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b8 (t := 2) (drops (r := 450) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c627 : E m 3 3 4 → W m 450 3 3 → False :=
  fun a0 a1 => G3 450 3 3 4 lt34 lt49 a0 (f55 h) a1

theorem c628 : E m 3 3 4 → W m 450 3 4 → False :=
  fun a0 a1 => G4 450 3 3 4 lt34 lt49 a0 (f55 h) a1

theorem c629 : W m 450 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b8 (t := 3) (drops (r := 450) (i := 4) (b := 5) (by decide) (by decide) a0 (f55 h)) a1

theorem c630 : E m 0 1 2 → ¬ W m 130 1 2 → False :=
  fun a0 a1 => G3 130 0 1 2 lt12 lt29 a0 a1 rfl

theorem c631 : E m 0 1 3 → ¬ W m 130 1 3 → False :=
  fun a0 a1 => G3 130 0 1 3 lt13 lt39 a0 a1 rfl

theorem c632 : E m 1 2 3 → ¬ W m 130 2 3 → W m 130 1 2 → False :=
  fun a0 a1 a2 => G3 130 1 2 3 lt23 lt39 a0 a1 a2

theorem c633 : E m 1 2 3 → ¬ W m 130 2 3 → W m 130 1 3 → False :=
  fun a0 a1 a2 => G4 130 1 2 3 lt23 lt39 a0 a1 a2

theorem c634 : E m 1 2 4 → ¬ W m 130 2 4 → W m 130 1 2 → False :=
  fun a0 a1 a2 => G3 130 1 2 4 lt24 lt49 a0 a1 a2

theorem c635 : E m 1 3 4 → ¬ W m 130 2 4 → W m 130 1 3 → False :=
  fun a0 a1 a2 => G3 130 1 3 4 lt34 lt49 a0 a1 a2

theorem c636 : E m 2 3 5 → ¬ W m 130 3 5 → W m 130 2 3 → False :=
  fun a0 a1 a2 => G3 130 2 3 5 lt35 lt59 a0 a1 a2

theorem c637 : E m 2 4 5 → ¬ W m 130 3 5 → W m 130 2 4 → False :=
  fun a0 a1 a2 => G3 130 2 4 5 lt45 lt59 a0 a1 a2

theorem c638 : E m 3 5 6 → W m 130 3 5 → False :=
  fun a0 a1 => G3 130 3 5 6 lt56 lt69 a0 (f56 h) a1

theorem c639 : E m 0 0 2 → ¬ W m 257 1 2 → False :=
  fun a0 a1 => G3 257 0 0 2 lt02 lt29 a0 a1 rfl

theorem c640 : E m 0 0 3 → ¬ W m 257 1 3 → False :=
  fun a0 a1 => G3 257 0 0 3 lt03 lt39 a0 a1 rfl

theorem c641 : E m 1 2 3 → ¬ W m 257 2 3 → W m 257 1 2 → False :=
  fun a0 a1 a2 => G3 257 1 2 3 lt23 lt39 a0 a1 a2

theorem c642 : E m 1 2 3 → ¬ W m 257 2 3 → W m 257 1 3 → False :=
  fun a0 a1 a2 => G4 257 1 2 3 lt23 lt39 a0 a1 a2

theorem c643 : W m 257 1 3 → ¬ W m 257 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → ¬ E m 1 3 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b35 (t := 1) (drops (r := 257) (i := 3) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c644 : E m 2 3 4 → ¬ W m 257 3 4 → W m 257 2 3 → False :=
  fun a0 a1 a2 => G3 257 2 3 4 lt34 lt49 a0 a1 a2

theorem c645 : E m 3 4 6 → W m 257 3 4 → False :=
  fun a0 a1 => G3 257 3 4 6 lt46 lt69 a0 (f57 h) a1

theorem c646 : E m 1 2 3 → W m 68 1 2 → W m 452 1 2 → W m 482 1 2 → ¬ W m 482 3 3 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c507 h a0 · a3)
    have u1 := yes (c255 h a0 · a2)
    have u2 := yes (c389 h a0 · a1)
    have u3 := yes (c519 h u0 a4 ·)
    have u4 := yes (c392 h u3 · u2)
    have u5 := yes (c260 h u3 · u1)
    have u6 := (c394 h · u4)
    exact c264 h u5 u6

theorem c647 : E m 0 1 2 → ¬ E m 0 2 3 → ¬ W m 498 3 2 → ¬ E m 3 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c573 h · a3)
    have u1 := (c525 h · a3)
    have u2 := (c365 h · a3)
    have u3 := (c12 h a0 ·)
    have u4 := (c13 h a0 ·)
    have u5 := (c14 h a0 ·)
    have u6 := (c15 h a0 ·)
    have u7 := (c16 h a0 ·)
    have u8 := yes (c105 h a0 ·)
    have u9 := yes (c312 h a0 ·)
    have u10 := yes (c499 h a0 ·)
    have u11 := yes (c355 h · a1 u3)
    have u12 := yes (c145 h · a1 u3 u4)
    have u13 := yes (c254 h · a1 u3 u4)
    have u14 := yes (c388 h · a1 u3 u4 u5 u6 u7)
    have u15 := (c646 h · u14 u13 u10 u1)
    have u16 := yes (c119 h u8 · u15)
    have u17 := yes (c131 h u16 a2 ·)
    have u18 := (c91 h u17 ·)
    have u19 := (c360 h u17 u2 ·)
    have u20 := (c572 h · u0 u18)
    have u21 := yes (c358 h u11 u19 u15 ·)
    have u22 := (c66 h u21 ·)
    have u23 := (c571 h · u20 u22)
    have u24 := yes (c570 h u23 ·)
    have u25 := yes (c143 h u24 ·)
    have u26 := yes (c316 h u24 ·)
    have u27 := yes (c147 h u21 · u12 u25)
    have u28 := yes (c320 h u21 · u9 u26)
    have u29 := yes (c152 h u17 · u27)
    have u30 := yes (c324 h u17 · u28)
    have u31 := yes (c158 h u29 a3 ·)
    exact c329 h u31 u30

theorem c648 : W m 498 2 2 → ¬ W m 146 2 2 → ¬ W m 482 2 2 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c111 h · a3)
    have u1 := yes (c120 h u0 a0 ·)
    have u2 := (c504 h u1 a2 ·)
    have u3 := yes (c114 h u1 a0 · u0)
    have u4 := (c317 h u1 a1 ·)
    have u5 := (c106 h · u3)
    have u6 := (c314 h · u4)
    exact c502 h u2 a3 u5 u6

theorem c649 : E m 1 1 2 → W m 498 2 3 → ¬ W m 484 2 2 → ¬ E m 0 2 4 → ¬ E m 1 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c39 h a0 ·)
    have u1 := (c43 h a0 ·)
    have u2 := yes (c122 h · a1 u0 a4)
    have u3 := (c358 h · a2 a4 u1)
    have u4 := (c109 h · u2)
    exact c355 h u3 u4 a3

theorem c650 : E m 0 2 3 → ¬ E m 0 1 4 → W m 498 2 3 → ¬ W m 482 2 3 → ¬ E m 1 2 3 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c21 h · a0)
    have u1 := (c109 h a0 ·)
    have u2 := yes (c502 h · a5 u0 a1)
    have u3 := yes (c122 h u1 a2 · a4)
    exact c505 h u3 a3 u2

theorem c651 : ¬ E m 0 1 4 → ¬ W m 498 2 1 → W m 498 2 3 → ¬ W m 482 2 3 → ¬ W m 484 2 2 → ¬ E m 0 2 4 → ¬ E m 1 2 3 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c649 h · a2 a4 a5 a6)
    have u1 := (c650 h · a0 a2 a3 a6 a7)
    have u2 := yes (c355 h · u1 a5)
    have u3 := yes (c358 h u2 a4 a6 ·)
    have u4 := (c66 h u3 ·)
    have u5 := (c513 h · a3 u4)
    have u6 := (c500 h · u5)
    have u7 := yes (c110 h · a7 u6)
    have u8 := yes (c502 h · a7 u6 a0)
    have u9 := yes (c117 h u7 a1 u0 ·)
    exact c505 h u9 a3 u8

theorem c652 : ¬ W m 482 2 3 → E m 0 1 3 → W m 498 2 3 → ¬ E m 0 2 4 → ¬ E m 0 1 2 → ¬ E m 1 2 3 → E m 2 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c106 h a1 ·)
    have u1 := (c118 h u0 ·)
    have u2 := (c22 h a1 ·)
    have u3 := (c23 h a1 ·)
    have u4 := yes (c603 h · u2 u3)
    have u5 := yes (c631 h a1 ·)
    have u6 := yes (c527 h a1 ·)
    have u7 := yes (c500 h a1 ·)
    have u8 := (c7 h a1 ·)
    have u9 := yes (c651 h u8 u1 a2 a0 · a3 a5 a4)
    have u10 := yes (c513 h u7 a0 ·)
    have u11 := yes (c360 h a6 · u9)
    have u12 := yes (c531 h u10 · u6)
    have u13 := yes (c604 h u10 · u4)
    have u14 := yes (c635 h u10 · u5)
    have u15 := yes (c365 h u11 ·)
    have u16 := (c611 h u15 ·)
    have u17 := yes (c609 h u13 u16 ·)
    have u18 := yes (c535 h u17 · u12)
    have u19 := yes (c637 h u17 · u14)
    have u20 := yes (c537 h u18 ·)
    exact c638 h u20 u19

theorem c653 : E m 0 1 3 → W m 498 2 3 → ¬ E m 0 2 4 → ¬ E m 0 1 2 → ¬ E m 1 2 3 → E m 2 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c469 h · a3)
    have u1 := (c92 h a5 ·)
    have u2 := (c91 h a5 ·)
    have u3 := (c78 h a5 ·)
    have u4 := (c7 h a0 ·)
    have u5 := (c8 h a0 ·)
    have u6 := (c22 h a0 ·)
    have u7 := (c23 h a0 ·)
    have u8 := yes (c180 h a0 ·)
    have u9 := yes (c267 h a0 ·)
    have u10 := (c291 h · a2 u6)
    have u11 := (c503 h · u4 a2 u6)
    have u12 := yes (c603 h · u6 u7)
    have u13 := yes (c652 h · a0 a1 a2 a3 a4 a5)
    have u14 := (c510 h · u13 u11)
    have u15 := yes (c519 h u13 · u2)
    have u16 := (c521 h · u15)
    have u17 := (c523 h · u15)
    have u18 := yes (c525 h u15 ·)
    have u19 := yes (c481 h · u16 u17)
    have u20 := (c218 h u18 ·)
    have u21 := (c279 h u18 ·)
    have u22 := yes (c296 h u18 ·)
    have u23 := (c610 h u18 ·)
    have u24 := (c213 h a5 u20 ·)
    have u25 := (c277 h a5 u21 ·)
    have u26 := yes (c295 h · u22 u3 u2)
    have u27 := (c608 h · u23 u2 u1)
    have u28 := yes (c293 h u10 u26 · u14)
    have u29 := yes (c605 h u12 u27 u14 ·)
    have u30 := (c472 h u28 · u0)
    have u31 := (c206 h u29 u24 u8 ·)
    have u32 := (c274 h u29 u25 u9 ·)
    have u33 := yes (c477 h a5 u19 u30 ·)
    have u34 := (c189 h · u31)
    have u35 := (c269 h · u32)
    have u36 := yes (c473 h u29 u33 ·)
    exact c470 h u36 u5 u34 u7 u35

theorem c654 : E m 3 3 4 → E m 1 1 3 → ¬ W m 486 3 2 → ¬ E m 0 1 3 → ¬ E m 0 2 4 → ¬ E m 0 1 2 → ¬ E m 1 2 3 → E m 2 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c56 h a1 ·)
    have u1 := (c55 h a1 ·)
    have u2 := (c92 h a7 ·)
    have u3 := (c91 h a7 ·)
    have u4 := (c218 h a0 ·)
    have u5 := (c242 h a0 ·)
    have u6 := (c279 h a0 ·)
    have u7 := yes (c465 h a0 ·)
    have u8 := (c610 h a0 ·)
    have u9 := (c627 h a0 ·)
    have u10 := (c213 h a7 u4 ·)
    have u11 := (c238 h a7 u5 ·)
    have u12 := (c277 h a7 u6 ·)
    have u13 := (c608 h · u8 u3 u2)
    have u14 := (c622 h a7 u9 ·)
    have u15 := (c196 h a1 u10 ·)
    have u16 := (c228 h a1 u11 ·)
    have u17 := (c229 h a1 u11 ·)
    have u18 := (c272 h a1 u12 ·)
    have u19 := (c605 h · u13 u1 u0)
    have u20 := (c617 h a1 u14 ·)
    have u21 := (c185 h · u15)
    have u22 := (c220 h · u16)
    have u23 := (c222 h · u17)
    have u24 := (c268 h · u18)
    have u25 := yes (c615 h u20 a5 a3 u24 ·)
    have u26 := yes (c409 h · u21 a4)
    have u27 := (c460 h · u22)
    have u28 := (c461 h · u23 a3 u21)
    have u29 := yes (c408 h · a5 a3 u24)
    have u30 := (c33 h u25 ·)
    have u31 := (c462 h a1 · u27 u28)
    have u32 := yes (c410 h a1 · u29)
    have u33 := yes (c603 h u19 · u30)
    have u34 := yes (c464 h a7 u7 · u31)
    have u35 := (c415 h a7 a2 · u32)
    have u36 := (c459 h u33 ·)
    have u37 := yes (c412 h u26 u35 a6 ·)
    exact c463 h u37 u34 u36

theorem c655 : W m 498 2 3 → ¬ E m 0 2 4 → ¬ E m 1 2 3 → ¬ W m 498 2 2 → E m 2 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c119 h · a3 a2)
    have u1 := (c105 h · u0)
    have u2 := yes (c308 h · u1)
    have u3 := (c91 h a4 ·)
    have u4 := (c85 h · a4)
    have u5 := (c73 h · a4)
    have u6 := (c653 h · a0 a1 u1 a2 a4)
    have u7 := yes (c110 h · u1 u6)
    have u8 := (c113 h · a3 u7)
    have u9 := yes (c309 h u2 · u8)
    have u10 := yes (c310 h u9 · u5)
    have u11 := yes (c311 h u10 ·)
    have u12 := (c135 h u11 ·)
    have u13 := (c417 h u11 ·)
    have u14 := (c130 h · u12 u5 u4)
    have u15 := yes (c117 h u7 u14 u8 ·)
    have u16 := (c55 h u15 ·)
    have u17 := (c654 h · u15 u13 u6 a1 u1 a2 a4)
    have u18 := (c365 h · u17)
    have u19 := (c525 h · u17)
    have u20 := (c573 h · u17)
    have u21 := (c360 h a4 u18 ·)
    have u22 := (c517 h a4 u19 ·)
    have u23 := (c572 h · u20 u3)
    have u24 := yes (c651 h · u14 a0 u22 u21 a1 a2 u1)
    have u25 := (c571 h · u23 u16)
    have u26 := (c30 h u24 ·)
    exact c570 h u25 u26

theorem c656 : ¬ W m 498 2 3 → ¬ E m 0 1 2 → ¬ W m 498 2 2 → E m 2 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c308 h · a1)
    have u1 := (c125 h a3 · a2)
    have u2 := (c73 h · a3)
    have u3 := (c121 h · a0)
    have u4 := (c129 h a3 · a2 a0)
    have u5 := (c107 h · u3)
    have u6 := (c138 h · u1 u4)
    have u7 := yes (c110 h · a1 u5)
    have u8 := yes (c140 h u4 · u6)
    have u9 := (c113 h · a2 u7)
    have u10 := (c95 h · u8)
    have u11 := yes (c309 h u0 · u9)
    have u12 := (c311 h · u10)
    exact c310 h u11 u12 u2

theorem c657 : ¬ E m 0 1 3 → W m 498 2 3 → E m 0 2 4 → ¬ E m 1 2 3 → E m 2 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c31 h a2 ·)
    have u1 := (c29 h · a2)
    have u2 := (c17 h · a2)
    have u3 := (c12 h · a2)
    have u4 := (c92 h a4 ·)
    have u5 := (c91 h a4 ·)
    have u6 := (c112 h · a0 u2)
    have u7 := yes (c502 h · u3 a0 u1)
    have u8 := yes (c122 h u6 a1 · a3)
    have u9 := yes (c505 h u8 · u7)
    have u10 := (c55 h u8 ·)
    have u11 := (c56 h u8 ·)
    have u12 := yes (c519 h u9 · u5)
    have u13 := yes (c525 h u12 ·)
    have u14 := (c610 h u13 ·)
    have u15 := (c627 h u13 ·)
    have u16 := (c608 h · u14 u5 u4)
    have u17 := (c622 h a4 u15 ·)
    have u18 := (c605 h · u16 u10 u11)
    have u19 := (c617 h u8 u17 ·)
    have u20 := yes (c603 h u18 u0 ·)
    have u21 := yes (c615 h u19 u3 a0 u1 ·)
    exact c33 h u21 u20

theorem c658 : W m 482 3 3 → E m 0 1 3 → E m 0 2 4 → ¬ E m 1 2 3 → E m 2 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c10 h · a2)
    have u1 := (c28 h · a2)
    have u2 := (c0 h · a1)
    have u3 := (c18 h · a1)
    have u4 := yes (c299 h · u2 u0 u3 u1)
    have u5 := yes (c566 h a1 ·)
    have u6 := (c280 h a1 ·)
    have u7 := yes (c180 h a1 ·)
    have u8 := yes (c159 h a1 ·)
    have u9 := (c31 h a2 ·)
    have u10 := yes (c300 h · u9)
    have u11 := yes (c160 h · u9)
    have u12 := (c12 h · a2)
    have u13 := (c283 h · u0 u12)
    have u14 := yes (c187 h a2 ·)
    have u15 := (c521 h · a0)
    have u16 := (c523 h · a0)
    have u17 := yes (c525 h a0 ·)
    have u18 := (c99 h · u17)
    have u19 := (c104 h · u17)
    have u20 := (c218 h u17 ·)
    have u21 := (c569 h u17 ·)
    have u22 := yes (c290 h · u18 u15 u16)
    have u23 := (c164 h · u16 u19)
    have u24 := (c307 h · u16 u19)
    have u25 := (c213 h a4 u20 ·)
    have u26 := (c568 h a4 u21 ·)
    have u27 := (c196 h · u25 u7)
    have u28 := (c203 h · u25 u7 u14)
    have u29 := (c567 h · u26 u5)
    have u30 := yes (c162 h u11 · u28)
    have u31 := yes (c303 h u10 · u28)
    have u32 := (c287 h u6 · u29 u27 a3)
    have u33 := (c163 h a4 u23 · u30)
    have u34 := (c305 h a4 u24 · u31)
    have u35 := yes (c288 h a4 u22 · u32)
    have u36 := (c161 h · u33 u8)
    have u37 := (c302 h · u34 u4)
    exact c286 h u13 u35 u37 u36

theorem c659 : E m 0 1 3 → E m 0 2 4 → ¬ E m 1 2 3 → E m 2 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c427 h a1 ·)
    have u1 := yes (c315 h a1 ·)
    have u2 := yes (c187 h a1 ·)
    have u3 := yes (c180 h a0 ·)
    have u4 := yes (c313 h a0 ·)
    have u5 := yes (c424 h a0 ·)
    have u6 := yes (c500 h a0 ·)
    have u7 := (c658 h · a0 a1 a2 a3)
    have u8 := (c517 h a3 u7 ·)
    have u9 := yes (c513 h u6 u8 ·)
    have u10 := yes (c203 h u9 · u3 u2)
    have u11 := yes (c321 h u9 · u4 u1)
    have u12 := yes (c433 h u9 · u5 u0)
    have u13 := yes (c213 h a3 · u10)
    have u14 := yes (c325 h a3 · u11)
    have u15 := yes (c438 h a3 · u12)
    have u16 := (c218 h · u13)
    have u17 := (c329 h · u14)
    exact c441 h u15 u16 u17

theorem c660 : E m 0 2 4 → ¬ E m 1 2 3 → E m 2 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c12 h · a0)
    have u1 := (c29 h · a0)
    have u2 := yes (c418 h a0 ·)
    have u3 := (c111 h · u0)
    have u4 := (c659 h · a0 a1 a2)
    have u5 := yes (c502 h · u0 u4 u1)
    have u6 := (c657 h u4 · a0 a1 a2)
    have u7 := yes (c656 h u6 u0 · a2)
    have u8 := yes (c120 h u3 u7 ·)
    have u9 := (c43 h u8 ·)
    have u10 := (c44 h u8 ·)
    have u11 := (c45 h u8 ·)
    have u12 := (c46 h u8 ·)
    have u13 := (c47 h u8 ·)
    have u14 := yes (c504 h u8 · u5)
    have u15 := yes (c420 h u2 · a1 u9 u10 u11 u12 u13)
    have u16 := yes (c516 h a2 · u14)
    have u17 := yes (c421 h a2 · u15)
    have u18 := yes (c525 h u16 ·)
    exact c423 h u18 u17

theorem c661 : E m 1 1 2 → W m 482 3 3 → ¬ E m 0 1 3 → ¬ E m 1 2 3 → E m 2 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c525 h a1 ·)
    have u1 := (c524 h u0 a1 ·)
    have u2 := (c520 h · u1)
    have u3 := (c514 h · u2)
    have u4 := (c501 h · u3)
    have u5 := (c627 h u0 ·)
    have u6 := (c621 h a4 u5 ·)
    have u7 := (c584 h u0 ·)
    have u8 := (c583 h a4 u7 ·)
    have u9 := (c279 h u0 ·)
    have u10 := (c276 h a4 u9 ·)
    have u11 := (c263 h u0 ·)
    have u12 := (c259 h a4 u11 ·)
    have u13 := (c242 h u0 ·)
    have u14 := (c237 h a4 u13 ·)
    have u15 := (c523 h · a1)
    have u16 := (c521 h · a1)
    have u17 := (c99 h · u0)
    have u18 := yes (c290 h · u17 u16 u15)
    have u19 := (c660 h · a3 a4)
    have u20 := (c39 h a0 ·)
    have u21 := (c43 h a0 ·)
    have u22 := (c44 h a0 ·)
    have u23 := (c227 h a0 u14 ·)
    have u24 := (c271 h a0 u10 ·)
    have u25 := (c226 h a0 u14 ·)
    have u26 := (c616 h a0 u6 ·)
    have u27 := (c256 h · u12 a3 u21 u22)
    have u28 := (c221 h · u23)
    have u29 := (c266 h · u24)
    have u30 := (c220 h · u25)
    have u31 := yes (c615 h u26 u29 a2 u4 ·)
    have u32 := (c283 h · u28 u29)
    have u33 := (c282 h · u30)
    have u34 := (c32 h u31 ·)
    have u35 := (c284 h a0 · u33 u32)
    have u36 := yes (c254 h u27 · u19 u34)
    have u37 := yes (c288 h a4 u18 u35 ·)
    have u38 := (c281 h u36 ·)
    have u39 := yes (c576 h u36 ·)
    have u40 := yes (c287 h u38 u37 · u20 a3)
    exact c577 h u40 u8 u39

theorem c662 : W m 482 3 3 → ¬ W m 498 2 3 → ¬ E m 1 2 3 → E m 2 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c121 h · a1)
    have u1 := (c107 h · u0)
    have u2 := (c660 h · a2 a3)
    have u3 := (c521 h · a0)
    have u4 := (c523 h · a0)
    have u5 := yes (c525 h a0 ·)
    have u6 := yes (c491 h · u3 u4)
    have u7 := yes (c140 h · u3 u4)
    have u8 := (c218 h u5 ·)
    have u9 := (c263 h u5 ·)
    have u10 := (c279 h u5 ·)
    have u11 := (c524 h u5 a0 ·)
    have u12 := yes (c129 h a3 u7 · a1)
    have u13 := (c213 h a3 u8 ·)
    have u14 := (c259 h a3 u9 ·)
    have u15 := (c276 h a3 u10 ·)
    have u16 := (c520 h · u11)
    have u17 := (c661 h · a0 u1 a2 a3)
    have u18 := yes (c120 h · u12 u17)
    have u19 := (c108 h · u18)
    have u20 := yes (c111 h u18 ·)
    have u21 := (c483 h · u1 u19)
    have u22 := (c6 h u20 ·)
    have u23 := (c13 h u20 ·)
    have u24 := yes (c178 h u20 ·)
    have u25 := yes (c266 h u20 ·)
    have u26 := yes (c499 h u20 ·)
    have u27 := yes (c254 h · u19 u2 u23)
    have u28 := (c195 h · u13 u24)
    have u29 := (c509 h · u16 u26)
    have u30 := yes (c256 h u27 u14 a2 u29 ·)
    have u31 := (c486 h u21 · u28 a2)
    have u32 := (c273 h u30 u15 u25 ·)
    have u33 := yes (c488 h a3 u6 · u31)
    have u34 := (c269 h · u32)
    have u35 := yes (c485 h u30 u33 ·)
    have u36 := (c482 h · u35)
    exact c484 h u35 u22 u23 u36 u34

theorem c663 : E m 0 1 2 → ¬ W m 482 2 2 → ¬ W m 498 3 2 → ¬ E m 1 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c11 h a0 ·)
    have u1 := yes (c499 h a0 ·)
    have u2 := yes (c526 h a0 ·)
    have u3 := yes (c613 h a0 ·)
    have u4 := yes (c630 h a0 ·)
    have u5 := yes (c647 h a0 u0 a2 ·)
    have u6 := yes (c512 h u1 a1 a3 ·)
    have u7 := (c628 h u5 ·)
    have u8 := yes (c530 h u6 · u2)
    have u9 := yes (c618 h u6 · u3)
    have u10 := yes (c634 h u6 · u4)
    have u11 := yes (c626 h u9 u7 ·)
    have u12 := yes (c535 h u11 · u8)
    have u13 := yes (c637 h u11 · u10)
    have u14 := yes (c537 h u12 ·)
    exact c638 h u14 u13

theorem c664 : ¬ W m 498 2 3 → ¬ E m 1 2 3 → E m 2 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c121 h · a0)
    have u1 := (c126 h a2 · a0)
    have u2 := (c107 h · u0)
    have u3 := (c662 h · a0 a1 a2)
    have u4 := (c516 h a2 u3 ·)
    have u5 := (c663 h · u4 u1 a1)
    have u6 := (c111 h · u5)
    have u7 := yes (c656 h a0 u5 · a2)
    have u8 := yes (c648 h u7 · u4 u5)
    have u9 := yes (c120 h u6 u7 ·)
    have u10 := yes (c324 h a2 · u8)
    have u11 := (c504 h u9 u4 ·)
    have u12 := (c328 h · u10)
    have u13 := (c329 h · u10)
    have u14 := yes (c502 h u11 u5 u2 ·)
    have u15 := (c441 h · u12 u13)
    have u16 := yes (c425 h u14 ·)
    have u17 := (c437 h a2 u15 ·)
    exact c430 h u9 u17 u16

theorem c665 : W m 498 3 2 → W m 498 3 3 → False :=
  by
    intro a0 a1
    have u0 := (c137 h · a0 a1)
    exact c139 h a0 u0

theorem c666 : ¬ E m 1 2 3 → E m 2 2 3 → False :=
  by
    intro a0 a1
    have u0 := (c660 h · a0 a1)
    have u1 := yes (c664 h · a0 a1)
    have u2 := yes (c133 h u1 ·)
    have u3 := yes (c655 h u1 u0 a0 · a1)
    have u4 := yes (c127 h a1 · u3 u1)
    exact c665 h u4 u2

theorem c667 : W m 498 3 2 → E m 2 2 3 → False :=
  by
    intro a0 a1
    have u0 := yes (c125 h a1 a0 ·)
    have u1 := (c665 h a0 ·)
    exact c128 h a1 u1 u0

theorem c668 : E m 0 1 2 → E m 2 2 3 → False :=
  by
    intro a0 a1
    have u0 := (c667 h · a1)
    have u1 := yes (c666 h · a1)
    have u2 := (c11 h a0 ·)
    have u3 := yes (c179 h a0 ·)
    have u4 := yes (c647 h a0 u2 u0 ·)
    have u5 := yes (c198 h u1 · u3)
    have u6 := (c218 h u4 ·)
    exact c213 h a1 u6 u5

theorem c669 : E m 0 1 3 → E m 2 2 3 → False :=
  by
    intro a0 a1
    have u0 := yes (c666 h · a1)
    have u1 := yes (c180 h a0 ·)
    have u2 := yes (c313 h a0 ·)
    have u3 := yes (c424 h a0 ·)
    have u4 := yes (c199 h u0 · u1)
    have u5 := yes (c319 h u0 · u2)
    have u6 := yes (c432 h u0 · u3)
    have u7 := yes (c213 h a1 · u4)
    have u8 := yes (c325 h a1 · u5)
    have u9 := yes (c438 h a1 · u6)
    have u10 := (c218 h · u7)
    have u11 := (c329 h · u8)
    exact c441 h u9 u10 u11

theorem c670 : E m 2 2 3 → False :=
  by
    intro a0
    have u0 := (c73 h · a0)
    have u1 := (c85 h · a0)
    have u2 := yes (c666 h · a0)
    have u3 := (c42 h · u2)
    have u4 := (c54 h · u2)
    have u5 := (c668 h · a0)
    have u6 := yes (c308 h · u5)
    have u7 := yes (c309 h u6 · u3)
    have u8 := yes (c310 h u7 · u0)
    have u9 := yes (c311 h u8 ·)
    have u10 := (c135 h u9 ·)
    have u11 := (c669 h · a0)
    have u12 := (c130 h · u10 u0 u1)
    have u13 := yes (c110 h · u5 u11)
    exact c117 h u13 u12 u3 u4

theorem c671 : ¬ E m 0 1 3 → W m 198 2 3 → ¬ W m 498 1 2 → W m 498 3 3 → ¬ E m 0 2 3 → ¬ W m 484 3 3 → E m 1 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c670 h ·)
    have u1 := (c193 h · a0 a4)
    have u2 := (c112 h · a0 a4)
    have u3 := yes (c200 h a6 a1 · u1)
    have u4 := (c116 h a6 · a2 u2)
    have u5 := (c186 h · u3)
    have u6 := yes (c134 h u4 a3 · u0)
    have u7 := yes (c355 h · a4 u5)
    have u8 := (c86 h u6 ·)
    have u9 := yes (c356 h a6 · u7)
    exact c362 h u9 a5 u8

theorem c672 : E m 0 1 3 → ¬ W m 482 3 3 → E m 1 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c61 h a2 ·)
    have u1 := (c60 h a2 ·)
    have u2 := (c22 h a0 ·)
    have u3 := (c23 h a0 ·)
    have u4 := yes (c500 h a0 ·)
    have u5 := yes (c527 h a0 ·)
    have u6 := yes (c603 h · u2 u3)
    have u7 := yes (c508 h a2 · u4)
    have u8 := yes (c529 h a2 · u5)
    have u9 := yes (c605 h u6 · u1 u0)
    have u10 := yes (c519 h u7 a1 ·)
    have u11 := yes (c607 h u10 · u9)
    have u12 := yes (c533 h u10 · u8)
    have u13 := yes (c612 h u11 ·)
    exact c536 h u13 u12

theorem c673 : W m 198 2 3 → ¬ E m 0 2 3 → ¬ E m 3 3 4 → E m 1 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c670 h ·)
    have u1 := (c525 h · a2)
    have u2 := (c672 h · u1 a3)
    have u3 := (c193 h · u2 a1)
    have u4 := yes (c370 h · a1)
    have u5 := yes (c373 h a3 · u4)
    have u6 := yes (c381 h u5 ·)
    have u7 := (c365 h · a2)
    have u8 := (c54 h · a3)
    have u9 := (c42 h · a3)
    have u10 := yes (c200 h a3 a0 · u3)
    have u11 := (c186 h · u10)
    have u12 := (c188 h · u10)
    have u13 := yes (c355 h · a1 u11)
    have u14 := yes (c254 h · a1 u11 u12)
    have u15 := yes (c356 h a3 · u13)
    have u16 := yes (c255 h a3 · u14)
    have u17 := yes (c362 h u15 u7 ·)
    have u18 := yes (c260 h u17 · u16)
    have u19 := (c80 h · u17)
    have u20 := (c86 h · u17)
    have u21 := yes (c264 h u18 ·)
    have u22 := (c244 h u21 ·)
    have u23 := (c330 h u21 ·)
    have u24 := (c240 h u17 u22 ·)
    have u25 := (c327 h u17 u23 ·)
    have u26 := (c231 h a3 u24 ·)
    have u27 := (c230 h a3 u24 ·)
    have u28 := (c318 h a3 u25 ·)
    have u29 := (c222 h · u26)
    have u30 := (c221 h · u27)
    have u31 := (c312 h · u28)
    have u32 := (c399 h · u29 u2 a1)
    have u33 := (c398 h · u30 u31)
    have u34 := (c111 h · u31)
    have u35 := yes (c110 h · u31 u2)
    have u36 := yes (c369 h · u31 u2)
    have u37 := (c401 h a3 · u33 u32)
    have u38 := (c671 h u2 a0 u34 · a1 u7 a3)
    have u39 := yes (c117 h u35 · u9 u8)
    have u40 := yes (c374 h u36 · u9 u8)
    have u41 := (c404 h u37 · u19 u20 u0)
    have u42 := (c405 h · u41)
    have u43 := (c139 h · u42)
    have u44 := yes (c140 h u38 · u42)
    have u45 := (c123 h · u43 u39)
    have u46 := (c383 h u44 · u6)
    exact c379 h u40 u46 u45 u20

theorem c674 : ¬ E m 3 2 3 → ¬ W m 498 3 3 → W m 502 2 1 → W m 498 2 1 → W m 502 3 3 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c124 h · a1 a3)
    have u1 := (c139 h · a0)
    have u2 := yes (c140 h a1 · a0)
    have u3 := (c123 h · u1 a3)
    have u4 := (c383 h u2 · a4)
    exact c379 h a2 u4 u3 u0

theorem c675 : ¬ W m 385 2 3 → W m 499 2 3 → ¬ E m 0 1 2 → ¬ E m 0 2 3 → ¬ E m 0 1 3 → E m 1 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c231 h a5 a0 ·)
    have u1 := (c230 h a5 a0 ·)
    have u2 := (c222 h · u0)
    have u3 := (c221 h · u1)
    have u4 := (c399 h · u2 a4 a3)
    have u5 := (c398 h · u3 a2)
    exact c401 h a5 a1 u5 u4

theorem c676 : E m 2 3 4 → ¬ W m 498 3 3 → ¬ E m 0 1 2 → ¬ E m 0 2 3 → ¬ E m 0 1 3 → E m 1 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c670 h ·)
    have u1 := yes (c370 h · a3)
    have u2 := yes (c373 h a5 · u1)
    have u3 := yes (c381 h u2 ·)
    have u4 := (c54 h · a5)
    have u5 := (c42 h · a5)
    have u6 := yes (c110 h · a2 a4)
    have u7 := yes (c117 h u6 · u5 u4)
    have u8 := yes (c369 h · a2 a4)
    have u9 := yes (c374 h u8 · u5 u4)
    have u10 := yes (c674 h · a1 u9 u7 u3)
    have u11 := yes (c405 h u10 ·)
    have u12 := (c124 h · a1 u7)
    have u13 := (c80 h · a0)
    have u14 := yes (c404 h · u11 u13 u12 u0)
    have u15 := yes (c675 h · u14 a2 a3 a4 a5)
    have u16 := yes (c240 h a0 · u15)
    have u17 := (c244 h · u16)
    have u18 := yes (c245 h u16 u17 ·)
    have u19 := (c645 h u18 ·)
    have u20 := (c644 h a0 u19 ·)
    have u21 := (c642 h a5 u20 ·)
    have u22 := (c641 h a5 u20 ·)
    have u23 := (c640 h · u21)
    have u24 := (c639 h · u22)
    have u25 := (c225 h · u23 a4 a3)
    have u26 := (c224 h · u24 a2)
    exact c232 h a5 u15 u26 u25

theorem c677 : ¬ W m 498 3 3 → ¬ E m 0 2 3 → ¬ E m 3 3 4 → E m 1 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c54 h · a3)
    have u1 := (c42 h · a3)
    have u2 := (c525 h · a2)
    have u3 := (c672 h · u2 a3)
    have u4 := (c673 h · a1 a2 a3)
    have u5 := (c198 h a3 u4 ·)
    have u6 := (c179 h · u5)
    have u7 := yes (c369 h · u6 u3)
    have u8 := yes (c374 h u7 · u1 u0)
    have u9 := yes (c110 h · u6 u3)
    have u10 := yes (c117 h u9 · u1 u0)
    have u11 := (c112 h · u3 a1)
    have u12 := (c115 h a3 · u11)
    have u13 := yes (c370 h · a1)
    have u14 := yes (c373 h a3 · u13)
    have u15 := yes (c381 h u14 ·)
    have u16 := (c573 h · a2)
    have u17 := (c60 h a3 ·)
    have u18 := (c48 h a3 ·)
    have u19 := yes (c674 h · a0 u8 u10 u15)
    have u20 := (c97 h u19 ·)
    have u21 := yes (c138 h u19 · a0)
    have u22 := yes (c366 h · u20 a2)
    have u23 := yes (c132 h u12 u21 ·)
    have u24 := (c676 h · a0 u6 a1 u3 a3)
    have u25 := (c74 h u23 ·)
    have u26 := (c572 h · u16 u24)
    have u27 := yes (c363 h · u22 u25 u24)
    have u28 := (c571 h · u26 u17)
    have u29 := yes (c359 h · u27 u18 u17)
    have u30 := yes (c570 h u28 ·)
    exact c354 h u30 u29

theorem c678 : ¬ E m 0 2 3 → ¬ E m 3 3 4 → E m 1 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c670 h ·)
    have u1 := (c525 h · a1)
    have u2 := (c672 h · u1 a2)
    have u3 := (c573 h · a1)
    have u4 := (c365 h · a1)
    have u5 := (c60 h a2 ·)
    have u6 := (c112 h · u2 a0)
    have u7 := (c673 h · a0 a1 a2)
    have u8 := (c198 h a2 u7 ·)
    have u9 := (c179 h · u8)
    have u10 := (c111 h · u9)
    have u11 := (c116 h a2 · u10 u6)
    have u12 := yes (c677 h · a0 a1 a2)
    have u13 := yes (c134 h u11 u12 · u0)
    have u14 := (c86 h u13 ·)
    have u15 := (c362 h · u4 u14)
    have u16 := (c572 h · u3 u14)
    have u17 := (c356 h a2 u15 ·)
    have u18 := (c571 h · u16 u5)
    have u19 := yes (c355 h u17 a0 ·)
    have u20 := yes (c570 h u18 ·)
    exact c31 h u19 u20

theorem c679 : ¬ E m 3 3 4 → E m 1 2 3 → False :=
  by
    intro a0 a1
    have u0 := (c61 h a1 ·)
    have u1 := (c60 h a1 ·)
    have u2 := (c365 h · a0)
    have u3 := yes (c678 h · a0 a1)
    have u4 := (c24 h u3 ·)
    have u5 := (c25 h u3 ·)
    have u6 := yes (c353 h u3 ·)
    have u7 := yes (c387 h u3 ·)
    have u8 := yes (c603 h · u4 u5)
    have u9 := yes (c357 h a1 · u6)
    have u10 := yes (c390 h a1 · u7)
    have u11 := yes (c605 h u8 · u1 u0)
    have u12 := yes (c362 h u9 u2 ·)
    have u13 := yes (c392 h u12 · u10)
    have u14 := yes (c607 h u12 · u11)
    have u15 := (c394 h · u13)
    exact c612 h u14 u15

theorem c680 : E m 0 2 3 → E m 1 2 3 → False :=
  by
    intro a0 a1
    have u0 := (c670 h ·)
    have u1 := yes (c679 h · a1)
    have u2 := (c101 h · u1)
    have u3 := (c102 h · u1)
    have u4 := yes (c140 h · u2 u3)
    have u5 := (c218 h u1 ·)
    have u6 := (c108 h a0 ·)
    have u7 := (c109 h a0 ·)
    have u8 := yes (c185 h a0 ·)
    have u9 := (c116 h a1 · u6 u7)
    have u10 := yes (c199 h a1 · u8)
    have u11 := yes (c134 h u9 u4 · u0)
    exact c212 h u11 u5 u10

theorem c681 : E m 2 1 3 → E m 1 2 3 → False :=
  by
    intro a0 a1
    have u0 := (c680 h · a1)
    have u1 := yes (c679 h · a1)
    have u2 := (c610 h u1 ·)
    have u3 := (c584 h u1 ·)
    have u4 := (c423 h u1 ·)
    have u5 := yes (c352 h u1 ·)
    have u6 := (c263 h u1 ·)
    have u7 := (c218 h u1 ·)
    have u8 := yes (c171 h u1 ·)
    have u9 := (c61 h a1 ·)
    have u10 := (c60 h a1 ·)
    have u11 := (c54 h · a1)
    have u12 := (c42 h · a1)
    have u13 := (c70 h · a0)
    have u14 := (c86 h a0 ·)
    have u15 := (c87 h a0 ·)
    have u16 := (c88 h a0 ·)
    have u17 := (c89 h a0 ·)
    have u18 := (c90 h a0 ·)
    have u19 := (c212 h a0 u7 ·)
    have u20 := (c582 h a0 u3 ·)
    have u21 := (c608 h · u2 u14 u15)
    have u22 := (c261 h · u6 u14 u15)
    have u23 := (c422 h · u4 u14 u15 u16 u17 u18)
    have u24 := (c198 h a1 u19 ·)
    have u25 := (c199 h a1 u19 ·)
    have u26 := (c579 h a1 u20 ·)
    have u27 := (c580 h a1 u20 ·)
    have u28 := (c605 h · u21 u10 u9)
    have u29 := (c255 h a1 u22 ·)
    have u30 := (c419 h a1 u23 ·)
    have u31 := (c179 h · u24)
    have u32 := (c180 h · u25)
    have u33 := (c574 h · u26)
    have u34 := (c575 h · u27)
    have u35 := (c418 h · u30)
    have u36 := yes (c308 h · u31)
    have u37 := (c166 h · u33 u31)
    have u38 := (c345 h · u33 u31)
    have u39 := (c167 h · u34 u32 u0)
    have u40 := (c346 h · u34 u32 u0)
    have u41 := yes (c254 h u29 u0 u35 ·)
    have u42 := yes (c309 h u36 · u12)
    have u43 := (c169 h a1 · u37 u39)
    have u44 := (c349 h a1 · u38 u40)
    have u45 := (c32 h · u41)
    have u46 := (c34 h u41 ·)
    have u47 := (c165 h u41 ·)
    have u48 := yes (c310 h u42 · u13)
    have u49 := yes (c170 h a0 u8 · u43)
    have u50 := yes (c350 h a0 u5 · u44)
    have u51 := yes (c603 h u28 · u46)
    have u52 := yes (c311 h u48 ·)
    have u53 := (c168 h · u49 u47)
    have u54 := (c30 h · u51)
    have u55 := (c344 h u51 ·)
    have u56 := yes (c467 h u51 ·)
    have u57 := (c479 h u52 ·)
    have u58 := yes (c468 h · u31 u32 u54 u45)
    have u59 := (c348 h · u50 u55)
    have u60 := yes (c471 h a1 · u56)
    have u61 := (c476 h a0 u57 · u60)
    exact c474 h u58 u61 u12 u11 u59 u53

theorem c682 : ¬ W m 198 2 3 → E m 1 2 3 → False :=
  by
    intro a0 a1
    have u0 := (c670 h ·)
    have u1 := yes (c679 h · a1)
    have u2 := (c101 h · u1)
    have u3 := (c102 h · u1)
    have u4 := yes (c140 h · u2 u3)
    have u5 := (c681 h · a1)
    have u6 := yes (c134 h · u4 u5 u0)
    have u7 := (c680 h · a1)
    have u8 := (c198 h a1 a0 ·)
    have u9 := (c199 h a1 a0 ·)
    have u10 := (c179 h · u8)
    have u11 := (c180 h · u9)
    have u12 := (c111 h · u10)
    have u13 := (c112 h · u11 u7)
    exact c116 h a1 u6 u12 u13

theorem c683 : ¬ W m 198 1 3 → E m 1 2 3 → False :=
  by
    intro a0 a1
    have u0 := (c670 h ·)
    have u1 := yes (c679 h · a1)
    have u2 := (c219 h u1 ·)
    have u3 := yes (c682 h · a1)
    have u4 := (c215 h · u2 u3)
    have u5 := (c101 h · u1)
    have u6 := (c102 h · u1)
    have u7 := yes (c140 h · u5 u6)
    have u8 := (c681 h · a1)
    have u9 := yes (c134 h · u7 u8 u0)
    have u10 := (c680 h · a1)
    have u11 := (c263 h u1 ·)
    have u12 := (c180 h · a0)
    have u13 := yes (c200 h a1 u3 · a0)
    have u14 := (c112 h · u12 u10)
    have u15 := (c186 h · u13)
    have u16 := (c188 h · u13)
    have u17 := yes (c116 h a1 u9 · u14)
    have u18 := yes (c254 h · u10 u15 u16)
    have u19 := yes (c111 h u17 ·)
    have u20 := yes (c255 h a1 · u18)
    have u21 := yes (c526 h u19 ·)
    have u22 := yes (c630 h u19 ·)
    have u23 := yes (c261 h u20 u11 u4 ·)
    have u24 := yes (c528 h a1 · u21)
    have u25 := yes (c632 h a1 · u22)
    have u26 := yes (c534 h u23 · u24)
    have u27 := yes (c636 h u23 · u25)
    have u28 := yes (c537 h u26 ·)
    exact c638 h u28 u27

theorem c684 : E m 1 2 3 → False :=
  by
    intro a0
    have u0 := (c60 h a0 ·)
    have u1 := (c61 h a0 ·)
    have u2 := yes (c679 h · a0)
    have u3 := (c219 h u2 ·)
    have u4 := (c610 h u2 ·)
    have u5 := (c680 h · a0)
    have u6 := yes (c682 h · a0)
    have u7 := (c215 h · u3 u6)
    have u8 := yes (c683 h · a0)
    have u9 := (c190 h · u8)
    have u10 := (c191 h · u8)
    have u11 := yes (c193 h u8 · u5)
    have u12 := yes (c603 h · u9 u10)
    have u13 := yes (c527 h u11 ·)
    have u14 := yes (c631 h u11 ·)
    have u15 := yes (c605 h u12 · u0 u1)
    have u16 := yes (c529 h a0 · u13)
    have u17 := yes (c633 h a0 · u14)
    have u18 := yes (c608 h u15 u4 u7 ·)
    have u19 := yes (c534 h u18 · u16)
    have u20 := yes (c636 h u18 · u17)
    have u21 := yes (c537 h u19 ·)
    exact c638 h u21 u20

theorem c685 : E m 2 3 4 → W m 386 1 3 → ¬ W m 501 1 3 → ¬ W m 501 1 1 → W m 198 1 3 → W m 198 2 3 → E m 3 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c670 h ·)
    have u1 := (c684 h ·)
    have u2 := (c190 h · a4)
    have u3 := (c191 h · a4)
    have u4 := yes (c603 h · u2 u3)
    have u5 := (c217 h a6 ·)
    have u6 := (c212 h · u5 a5)
    have u7 := yes (c341 h a6 ·)
    have u8 := (c80 h · a0)
    have u9 := (c214 h a0 u5 a5 ·)
    have u10 := yes (c340 h · u7 u8 u6 u0)
    have u11 := (c204 h · u9 a4)
    have u12 := (c336 h · u10 a3 a2)
    have u13 := yes (c338 h a2 u10 · u12 u1)
    have u14 := (c50 h u13 ·)
    have u15 := (c51 h u13 ·)
    have u16 := yes (c605 h u4 · u11 u14)
    have u17 := yes (c532 h a1 · u11 u14 u15)
    have u18 := yes (c607 h a0 · u16)
    have u19 := yes (c533 h a0 · u17)
    have u20 := yes (c612 h u18 ·)
    exact c536 h u20 u19

theorem c686 : W m 198 1 3 → W m 198 2 3 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c684 h ·)
    have u1 := (c670 h ·)
    have u2 := yes (c247 h · a2)
    have u3 := yes (c248 h u2 · u0)
    have u4 := yes (c249 h u3 · u1)
    have u5 := yes (c250 h u4 ·)
    have u6 := (c217 h u5 ·)
    have u7 := (c212 h · u6 a1)
    have u8 := (c523 h u5 ·)
    have u9 := yes (c341 h u5 ·)
    have u10 := yes (c193 h a0 · a2)
    have u11 := (c332 h u10 ·)
    have u12 := (c333 h u10 ·)
    have u13 := yes (c500 h u10 ·)
    have u14 := yes (c527 h u10 ·)
    have u15 := (c685 h · u14 u12 u11 a0 a1 u5)
    have u16 := (c519 h · u8 u15)
    have u17 := yes (c513 h u13 u16 ·)
    have u18 := (c506 h · u16 u13)
    have u19 := (c49 h · u17)
    have u20 := (c338 h u12 · u19 u18 u0)
    have u21 := yes (c340 h u20 u9 · u7 u1)
    have u22 := (c81 h u21 ·)
    have u23 := (c82 h u21 ·)
    have u24 := (c83 h u21 ·)
    have u25 := (c84 h u21 ·)
    exact c216 h a1 u6 u15 u22 u23 u24 u25

theorem c687 : ¬ E m 2 3 4 → ¬ E m 0 1 4 → ¬ E m 1 3 5 → ¬ E m 1 3 4 → E m 1 1 3 → ¬ E m 0 1 3 → ¬ E m 2 1 3 → E m 3 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c670 h ·)
    have u1 := (c102 h a7 ·)
    have u2 := (c103 h a7 ·)
    have u3 := (c456 h · u1 u2)
    have u4 := (c573 h · u1)
    have u5 := yes (c595 h a7 ·)
    have u6 := (c523 h a7 ·)
    have u7 := (c519 h · u6 a0)
    have u8 := (c572 h · u4 a0)
    have u9 := (c505 h a4 u7 ·)
    have u10 := (c571 h · u8 a3)
    have u11 := yes (c502 h u9 · a5 a1)
    have u12 := yes (c570 h u10 ·)
    have u13 := (c585 h u11 ·)
    have u14 := yes (c442 h u12 ·)
    have u15 := (c588 h u12 ·)
    have u16 := yes (c448 h u14 · a3 a2)
    have u17 := (c589 h a4 · u13 u15)
    have u18 := yes (c453 h u16 u3 a0 ·)
    have u19 := yes (c593 h u17 u5 · a6 u0)
    exact c81 h u19 u18

theorem c688 : E m 0 1 2 → ¬ W m 482 2 2 → ¬ W m 198 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c684 h ·)
    have u1 := yes (c179 h a0 ·)
    have u2 := yes (c499 h a0 ·)
    have u3 := (c201 h · a2 u1)
    exact c512 h u2 a1 u0 u3

theorem c689 : W m 198 2 3 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1
    have u0 := (c684 h ·)
    have u1 := (c670 h ·)
    have u2 := yes (c247 h · a1)
    have u3 := yes (c248 h u2 · u0)
    have u4 := yes (c249 h u3 · u1)
    have u5 := yes (c250 h u4 ·)
    have u6 := (c522 h u5 ·)
    have u7 := yes (c341 h u5 ·)
    have u8 := (c217 h u5 ·)
    have u9 := (c212 h · u8 a0)
    have u10 := (c686 h · a0 a1)
    have u11 := (c180 h · u10)
    have u12 := yes (c210 h u10 a0 · u0)
    have u13 := (c202 h · a0 u10)
    have u14 := (c205 h · a0 u10)
    have u15 := (c207 h · a0 u10)
    have u16 := yes (c197 h u12 a0 · u10)
    have u17 := (c181 h · u16)
    have u18 := (c182 h · u16)
    have u19 := yes (c687 h · u17 u14 u13 u12 u11 u9 u5)
    have u20 := (c80 h · u19)
    have u21 := (c93 h · u19)
    have u22 := (c214 h u19 u8 a0 ·)
    have u23 := yes (c340 h · u7 u20 u9 u1)
    have u24 := (c518 h · u6 u1 u21)
    have u25 := (c688 h · u24 u22)
    have u26 := yes (c615 h · u25 u11 u17 u18)
    have u27 := yes (c617 h u12 · u26)
    have u28 := yes (c625 h u19 · u27)
    have u29 := yes (c629 h u28 ·)
    have u30 := (c244 h u29 ·)
    have u31 := (c240 h u19 u30 ·)
    have u32 := (c235 h · u31 u13 u14 u15)
    have u33 := (c228 h u12 u31 ·)
    have u34 := (c222 h · u32)
    have u35 := (c220 h · u33)
    have u36 := (c335 h · u34 u11 a1)
    have u37 := (c334 h · u35)
    exact c336 h u12 u23 u37 u36

theorem c690 : E m 0 0 1 → ¬ E m 0 1 4 → ¬ W m 198 1 1 → ¬ E m 0 1 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c184 h · a2)
    have u1 := (c183 h · a2)
    have u2 := (c178 h · a2)
    have u3 := (c2 h a0 ·)
    have u4 := (c3 h a0 ·)
    exact c192 h a2 u2 a3 a1 u3 u1 u0 u4

theorem c691 : E m 0 0 3 → E m 1 1 3 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c58 h a1 ·)
    have u1 := (c57 h a1 ·)
    have u2 := (c56 h a1 ·)
    have u3 := (c55 h a1 ·)
    have u4 := yes (c222 h a0 ·)
    have u5 := yes (c640 h a0 ·)
    have u6 := yes (c235 h u4 · u3 u2 u1)
    have u7 := yes (c643 h u5 · u3 u2 u1 u0)
    have u8 := yes (c240 h a2 · u6)
    have u9 := yes (c644 h a2 · u7)
    have u10 := (c244 h · u8)
    have u11 := yes (c245 h u8 u10 ·)
    exact c645 h u11 u9

theorem c692 : ¬ E m 0 1 3 → E m 2 3 4 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c670 h ·)
    have u1 := (c684 h ·)
    have u2 := yes (c247 h · a2)
    have u3 := yes (c248 h u2 · u1)
    have u4 := yes (c249 h u3 · u0)
    have u5 := yes (c250 h u4 ·)
    have u6 := yes (c385 h u5 ·)
    have u7 := (c86 h · a1)
    have u8 := yes (c382 h · u6 u7 u0)
    have u9 := yes (c341 h u5 ·)
    have u10 := (c80 h · a1)
    have u11 := yes (c340 h · u9 u10 u7 u0)
    have u12 := yes (c565 h u5 ·)
    have u13 := yes (c562 h a1 u12 ·)
    have u14 := (c689 h · a2)
    have u15 := (c371 h · a0 a2)
    have u16 := yes (c377 h u15 u8 · u1)
    have u17 := (c195 h u16 u14 ·)
    have u18 := (c691 h · u16 a1)
    have u19 := (c335 h · u18 a0 a2)
    have u20 := (c552 h · u18 a0 a2)
    have u21 := yes (c336 h u16 u11 · u19)
    have u22 := yes (c555 h u16 u13 · u20)
    have u23 := yes (c334 h u21 ·)
    have u24 := (c548 h · u22)
    exact c690 h u23 u24 u17 a0

theorem c693 : E m 2 3 4 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1
    have u0 := (c670 h ·)
    have u1 := (c684 h ·)
    have u2 := (c689 h · a1)
    have u3 := yes (c247 h · a1)
    have u4 := yes (c248 h u3 · u1)
    have u5 := yes (c249 h u4 · u0)
    have u6 := yes (c250 h u5 ·)
    have u7 := yes (c341 h u6 ·)
    have u8 := (c80 h · a0)
    have u9 := (c86 h · a0)
    have u10 := yes (c340 h · u7 u8 u9 u0)
    have u11 := yes (c692 h · a0 a1)
    have u12 := yes (c180 h u11 ·)
    have u13 := (c333 h u11 ·)
    have u14 := (c196 h · u2 u12)
    have u15 := yes (c338 h u13 u10 · u14 u1)
    have u16 := (c49 h u15 ·)
    have u17 := (c50 h u15 ·)
    have u18 := (c51 h u15 ·)
    have u19 := (c52 h u15 ·)
    have u20 := (c53 h u15 ·)
    exact c209 h u12 u2 u16 u17 u18 u19 u20

theorem c694 : E m 0 1 3 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1
    have u0 := (c684 h ·)
    have u1 := (c670 h ·)
    have u2 := yes (c247 h · a1)
    have u3 := yes (c248 h u2 · u0)
    have u4 := yes (c249 h u3 · u1)
    have u5 := yes (c250 h u4 ·)
    have u6 := (c523 h u5 ·)
    have u7 := (c693 h · a1)
    have u8 := (c519 h · u6 u7)
    have u9 := (c689 h · a1)
    have u10 := (c364 h u5 ·)
    have u11 := (c4 h · a0)
    have u12 := (c7 h a0 ·)
    have u13 := (c106 h a0 ·)
    have u14 := yes (c107 h a0 ·)
    have u15 := yes (c180 h a0 ·)
    have u16 := yes (c313 h a0 ·)
    have u17 := yes (c500 h a0 ·)
    have u18 := yes (c614 h a0 ·)
    have u19 := (c118 h u13 ·)
    have u20 := yes (c121 h u14 ·)
    have u21 := yes (c513 h u17 u8 ·)
    have u22 := (c203 h u21 u9 u15 ·)
    have u23 := yes (c322 h u21 · u16)
    have u24 := yes (c619 h u21 · u18)
    have u25 := (c187 h · u22)
    have u26 := yes (c651 h u12 u19 u20 u8 · u25 u0 u11)
    have u27 := yes (c361 h u26 u10 u1 ·)
    have u28 := yes (c326 h u27 · u23)
    have u29 := yes (c624 h u27 · u24)
    have u30 := (c330 h · u28)
    exact c629 h u29 u30

theorem c695 : ¬ E m 0 1 2 → ¬ E m 3 4 5 → ¬ E m 0 1 4 → E m 1 3 4 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c684 h ·)
    have u1 := (c670 h ·)
    have u2 := yes (c247 h · a4)
    have u3 := yes (c248 h u2 · u0)
    have u4 := yes (c249 h u3 · u1)
    have u5 := yes (c250 h u4 ·)
    have u6 := (c103 h u5 ·)
    have u7 := (c98 h u5 ·)
    have u8 := yes (c265 h · u7 u6 a1)
    have u9 := yes (c458 h · u6 a1)
    have u10 := (c96 h · u5)
    have u11 := (c311 h · u10)
    have u12 := yes (c385 h u5 ·)
    have u13 := (c694 h · a4)
    have u14 := (c371 h · u13 a4)
    have u15 := (c55 h · a3)
    have u16 := (c377 h u14 · u15 u0)
    have u17 := yes (c382 h u16 u12 · u1)
    have u18 := (c70 h · u17)
    have u19 := (c310 h · u11 u18)
    have u20 := (c87 h u17 ·)
    have u21 := (c67 h a3 ·)
    have u22 := (c62 h a3 ·)
    have u23 := (c522 h u5 ·)
    have u24 := yes (c308 h · a0)
    have u25 := yes (c502 h · a0 u13 a2)
    have u26 := yes (c309 h u24 u19 ·)
    have u27 := (c44 h u26 ·)
    have u28 := yes (c504 h u26 · u25)
    have u29 := yes (c518 h u28 u23 u1 ·)
    have u30 := (c79 h u29 ·)
    have u31 := (c94 h u29 ·)
    have u32 := yes (c262 h · u8 u30 u20 u31)
    have u33 := yes (c455 h · u9 u20 u31)
    have u34 := yes (c258 h · u32 u27 u22 u21)
    have u35 := yes (c451 h · u33 u22 u21)
    have u36 := (c252 h · u34)
    have u37 := (c253 h · u34)
    exact c446 h u35 u36 u37

theorem c696 : ¬ E m 3 4 5 → ¬ E m 0 1 4 → E m 1 3 4 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c670 h ·)
    have u1 := (c684 h ·)
    have u2 := (c67 h a2 ·)
    have u3 := (c66 h · a2)
    have u4 := yes (c247 h · a3)
    have u5 := yes (c248 h u4 · u1)
    have u6 := yes (c249 h u5 · u0)
    have u7 := yes (c250 h u6 ·)
    have u8 := (c547 h u7 ·)
    have u9 := (c522 h u7 ·)
    have u10 := (c612 h · a0)
    have u11 := (c629 h · a0)
    have u12 := yes (c695 h · a0 a1 a2 a3)
    have u13 := (c12 h u12 ·)
    have u14 := (c13 h u12 ·)
    have u15 := (c14 h u12 ·)
    have u16 := (c15 h u12 ·)
    have u17 := yes (c499 h u12 ·)
    have u18 := yes (c613 h u12 ·)
    have u19 := yes (c542 h · a3 u13 u14 u15 u16)
    have u20 := yes (c512 h u17 · u1 u3)
    have u21 := yes (c518 h u20 u9 u0 ·)
    have u22 := (c94 h u21 ·)
    have u23 := (c623 h u21 u11 ·)
    have u24 := (c609 h · u10 u22)
    have u25 := yes (c620 h u18 u23 u1 u3 ·)
    have u26 := (c604 h a2 u24 ·)
    have u27 := (c606 h · u24 u2)
    have u28 := (c602 h · u27)
    have u29 := yes (c603 h u26 u28 ·)
    have u30 := yes (c539 h u29 ·)
    have u31 := yes (c540 h u29 ·)
    have u32 := yes (c544 h a2 · u30)
    have u33 := yes (c543 h u25 · u19 u31)
    exact c545 h u21 u8 u33 u32

theorem c697 : E m 0 1 2 → ¬ E m 0 1 4 → E m 1 3 4 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c684 h ·)
    have u1 := (c670 h ·)
    have u2 := yes (c696 h · a1 a2 a3)
    have u3 := (c330 h u2 ·)
    have u4 := (c244 h u2 ·)
    have u5 := (c66 h · a2)
    have u6 := (c694 h · a3)
    have u7 := yes (c247 h · a3)
    have u8 := yes (c248 h u7 · u0)
    have u9 := yes (c249 h u8 · u1)
    have u10 := yes (c250 h u9 ·)
    have u11 := yes (c564 h u10 ·)
    have u12 := (c522 h u10 ·)
    have u13 := (c12 h a0 ·)
    have u14 := yes (c499 h a0 ·)
    have u15 := yes (c512 h u14 · u0 u5)
    have u16 := yes (c518 h u15 u12 u1 ·)
    have u17 := yes (c561 h u16 u11 ·)
    have u18 := (c239 h u16 u4 ·)
    have u19 := (c326 h u16 u3 ·)
    have u20 := (c234 h a2 u18 ·)
    have u21 := (c233 h a2 u18 ·)
    have u22 := (c323 h a2 u19 ·)
    have u23 := (c223 h · u20)
    have u24 := (c222 h · u21)
    have u25 := (c316 h · u22)
    have u26 := (c553 h · u23 a1 u13 u25)
    have u27 := (c552 h · u24 u6 a3)
    exact c557 h a2 u17 u27 u26

theorem c698 : ¬ E m 0 1 4 → E m 1 3 4 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c684 h ·)
    have u1 := (c670 h ·)
    have u2 := yes (c247 h · a2)
    have u3 := yes (c248 h u2 · u0)
    have u4 := yes (c249 h u3 · u1)
    have u5 := yes (c250 h u4 ·)
    have u6 := (c96 h · u5)
    have u7 := (c311 h · u6)
    have u8 := yes (c385 h u5 ·)
    have u9 := (c694 h · a2)
    have u10 := (c371 h · u9 a2)
    have u11 := (c55 h · a1)
    have u12 := (c377 h u10 · u11 u0)
    have u13 := yes (c382 h u12 u8 · u1)
    have u14 := (c70 h · u13)
    have u15 := (c310 h · u7 u14)
    have u16 := (c87 h u13 ·)
    have u17 := (c71 h u13 ·)
    have u18 := (c67 h a1 ·)
    have u19 := (c62 h a1 ·)
    have u20 := (c522 h u5 ·)
    have u21 := yes (c696 h · a0 a1 a2)
    have u22 := yes (c157 h u21 ·)
    have u23 := yes (c480 h u21 ·)
    have u24 := yes (c490 h u21 ·)
    have u25 := (c697 h · a0 a1 a2)
    have u26 := yes (c308 h · u25)
    have u27 := yes (c502 h · u25 u9 a0)
    have u28 := yes (c309 h u26 u15 ·)
    have u29 := (c41 h u28 ·)
    have u30 := (c44 h u28 ·)
    have u31 := yes (c504 h u28 · u27)
    have u32 := yes (c518 h u31 u20 u1 ·)
    have u33 := (c79 h u32 ·)
    have u34 := (c94 h u32 ·)
    have u35 := yes (c478 h · u23 u17 u33 u16 u34)
    have u36 := yes (c489 h · u24 u17 u33 u16 u34)
    have u37 := yes (c155 h · u22 u33 u16 u34)
    have u38 := yes (c475 h · u35 u29 u30 u19 u18)
    have u39 := yes (c487 h · u36 u29 u30 u19 u18)
    have u40 := yes (c151 h · u37 u30 u19 u18)
    have u41 := (c466 h · u38)
    have u42 := (c482 h · u39)
    have u43 := (c144 h · u40)
    exact c146 h u40 u41 u42 u43

theorem c699 : E m 1 3 4 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1
    have u0 := (c684 h ·)
    have u1 := (c670 h ·)
    have u2 := (c694 h · a1)
    have u3 := (c371 h · u2 a1)
    have u4 := yes (c247 h · a1)
    have u5 := yes (c248 h u4 · u0)
    have u6 := yes (c249 h u5 · u1)
    have u7 := yes (c250 h u6 ·)
    have u8 := (c96 h · u7)
    have u9 := (c311 h · u8)
    have u10 := yes (c601 h u7 ·)
    have u11 := yes (c385 h u7 ·)
    have u12 := (c55 h · a0)
    have u13 := (c377 h u3 · u12 u0)
    have u14 := yes (c382 h u13 u11 · u1)
    have u15 := (c70 h · u14)
    have u16 := (c310 h · u9 u15)
    have u17 := yes (c698 h · a0 a1)
    have u18 := (c5 h · u17)
    have u19 := (c596 h u17 ·)
    have u20 := (c597 h u17 ·)
    have u21 := yes (c308 h · u18)
    have u22 := (c599 h a0 · u20)
    have u23 := yes (c309 h u21 u16 ·)
    have u24 := yes (c600 h u14 u10 · u22)
    exact c598 h u23 u24 u19

theorem c700 : ¬ E m 0 1 2 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1
    have u0 := (c670 h ·)
    have u1 := (c684 h ·)
    have u2 := yes (c247 h · a1)
    have u3 := yes (c248 h u2 · u1)
    have u4 := yes (c249 h u3 · u0)
    have u5 := yes (c250 h u4 ·)
    have u6 := (c102 h u5 ·)
    have u7 := (c573 h · u6)
    have u8 := (c693 h · a1)
    have u9 := (c572 h · u7 u8)
    have u10 := (c699 h · a1)
    have u11 := (c571 h · u9 u10)
    have u12 := yes (c570 h u11 ·)
    have u13 := yes (c428 h u12 ·)
    have u14 := yes (c457 h · u6)
    have u15 := yes (c454 h · u14 u8)
    have u16 := yes (c450 h · u15 u10)
    have u17 := (c443 h · u16)
    have u18 := (c26 h u12 ·)
    have u19 := (c446 h · u18 u17)
    have u20 := (c447 h · u15 u19)
    have u21 := yes (c435 h u13 · u20)
    have u22 := yes (c143 h u12 ·)
    have u23 := yes (c150 h u22 · u20)
    have u24 := (c31 h · u12)
    have u25 := (c30 h · u12)
    have u26 := (c694 h · a1)
    have u27 := (c371 h · u26 a1)
    have u28 := (c523 h u5 ·)
    have u29 := (c519 h · u28 u8)
    have u30 := (c96 h · u5)
    have u31 := (c311 h · u30)
    have u32 := (c522 h u5 ·)
    have u33 := (c440 h u5 ·)
    have u34 := yes (c385 h u5 ·)
    have u35 := (c156 h u5 ·)
    have u36 := yes (c308 h · a0)
    have u37 := yes (c502 h · a0 u26 u25)
    have u38 := (c505 h · u29 u37)
    have u39 := (c377 h u27 · u38 u1)
    have u40 := yes (c382 h u39 u34 · u0)
    have u41 := (c70 h · u40)
    have u42 := (c310 h · u31 u41)
    have u43 := yes (c309 h u36 u42 ·)
    have u44 := (c43 h u43 ·)
    have u45 := (c44 h u43 ·)
    have u46 := yes (c504 h u43 · u37)
    have u47 := yes (c518 h u46 u32 u0 ·)
    have u48 := (c439 h u47 u33 · u21)
    have u49 := (c153 h u47 u35 · u23)
    have u50 := (c430 h u43 u48 ·)
    have u51 := (c149 h · u49 u1 u44 u45)
    have u52 := yes (c429 h u50 a0 u26 u25 ·)
    have u53 := yes (c145 h u51 a1 u24 ·)
    exact c32 h u52 u53

theorem c701 : ¬ E m 0 2 3 → False :=
  by
    intro a0
    have u0 := (c670 h ·)
    have u1 := (c684 h ·)
    have u2 := yes (c247 h · a0)
    have u3 := yes (c248 h u2 · u1)
    have u4 := yes (c249 h u3 · u0)
    have u5 := yes (c250 h u4 ·)
    have u6 := (c102 h u5 ·)
    have u7 := (c103 h u5 ·)
    have u8 := (c217 h u5 ·)
    have u9 := yes (c341 h u5 ·)
    have u10 := yes (c385 h u5 ·)
    have u11 := yes (c565 h u5 ·)
    have u12 := (c573 h · u6)
    have u13 := (c456 h · u6 u7)
    have u14 := (c689 h · a0)
    have u15 := (c693 h · a0)
    have u16 := (c572 h · u12 u15)
    have u17 := (c694 h · a0)
    have u18 := (c371 h · u17 a0)
    have u19 := (c699 h · a0)
    have u20 := (c571 h · u16 u19)
    have u21 := yes (c570 h u20 ·)
    have u22 := (c20 h · u21)
    have u23 := yes (c442 h u21 ·)
    have u24 := (c550 h u21 ·)
    have u25 := (c551 h u21 ·)
    have u26 := (c335 h · u22 u17 a0)
    have u27 := yes (c700 h · a0)
    have u28 := yes (c178 h u27 ·)
    have u29 := yes (c179 h u27 ·)
    have u30 := (c331 h u27 ·)
    have u31 := (c195 h · u14 u28)
    have u32 := (c377 h u18 · u31 u1)
    have u33 := yes (c382 h u32 u10 · u0)
    have u34 := (c87 h u33 ·)
    have u35 := (c211 h u33 u8 ·)
    have u36 := (c453 h · u13 u15 u34)
    have u37 := (c194 h · u35 u28 u29)
    have u38 := yes (c448 h u23 u36 u19 ·)
    have u39 := (c50 h · u38)
    have u40 := (c68 h · u38)
    have u41 := (c338 h u26 · u39 u31 u1)
    have u42 := (c558 h u24 · u39 u31 u1)
    have u43 := yes (c339 h u33 u9 · u41)
    have u44 := yes (c559 h u33 u11 · u42)
    have u45 := yes (c337 h u30 u43 ·)
    have u46 := (c556 h · u44 u25)
    have u47 := (c36 h u45 ·)
    have u48 := (c37 h u45 ·)
    have u49 := (c38 h u45 ·)
    exact c208 h u28 u35 u37 u31 u46 u40 u47 u48 u49

theorem c702 : E m 0 0 2 → False :=
  by
    intro a0
    have u0 := yes (c701 h ·)
    exact c9 h a0 u0

theorem c703 : E m 0 1 2 → False :=
  by
    intro a0
    have u0 := yes (c701 h ·)
    exact c11 h a0 u0

theorem c704 : E m 0 2 4 → False :=
  by
    intro a0
    have u0 := yes (c701 h ·)
    exact c17 h u0 a0

theorem c705 : E m 0 0 3 → False :=
  by
    intro a0
    have u0 := yes (c701 h ·)
    exact c19 h a0 u0

theorem c706 : E m 0 1 3 → False :=
  by
    intro a0
    have u0 := yes (c701 h ·)
    exact c21 h a0 u0

theorem c707 : E m 0 3 4 → False :=
  by
    intro a0
    have u0 := yes (c701 h ·)
    exact c24 h u0 a0

theorem c708 : E m 0 3 5 → False :=
  by
    intro a0
    have u0 := yes (c701 h ·)
    exact c25 h u0 a0

theorem c709 : W m 498 1 2 → False :=
  by
    intro a0
    have u0 := yes (c701 h ·)
    exact c108 h u0 a0

theorem c710 : W m 498 1 3 → False :=
  by
    intro a0
    have u0 := yes (c701 h ·)
    exact c109 h u0 a0

theorem c711 : ¬ W m 460 1 2 → False :=
  by
    intro a0
    have u0 := yes (c701 h ·)
    exact c141 h u0 a0

theorem c712 : ¬ W m 460 1 3 → False :=
  by
    intro a0
    have u0 := yes (c701 h ·)
    exact c142 h u0 a0

theorem c713 : ¬ W m 198 1 3 → False :=
  by
    intro a0
    have u0 := yes (c701 h ·)
    exact c185 h u0 a0

theorem c714 : ¬ W m 452 1 3 → False :=
  by
    intro a0
    have u0 := yes (c701 h ·)
    exact c251 h u0 a0

theorem c715 : W m 497 1 3 → False :=
  by
    intro a0
    have u0 := yes (c701 h ·)
    exact c281 h u0 a0

theorem c716 : ¬ W m 489 1 3 → False :=
  by
    intro a0
    have u0 := yes (c701 h ·)
    exact c298 h u0 a0

theorem c717 : W m 483 1 3 → False :=
  by
    intro a0
    have u0 := yes (c701 h ·)
    exact c343 h u0 a0

theorem c718 : W m 502 1 2 → False :=
  by
    intro a0
    have u0 := yes (c701 h ·)
    exact c367 h u0 a0

theorem c719 : ¬ W m 502 1 3 → False :=
  by
    intro a0
    have u0 := yes (c701 h ·)
    exact c368 h u0 a0

theorem c720 : ¬ W m 68 1 3 → False :=
  by
    intro a0
    have u0 := yes (c701 h ·)
    exact c387 h u0 a0

theorem c721 : ¬ W m 486 1 3 → False :=
  by
    intro a0
    have u0 := yes (c701 h ·)
    exact c407 h u0 a0

theorem c722 : ¬ W m 364 1 2 → False :=
  by
    intro a0
    have u0 := yes (c701 h ·)
    exact c538 h u0 a0

theorem c723 : W m 487 1 2 → False :=
  by
    intro a0
    have u0 := yes (c701 h ·)
    exact c549 h u0 a0

theorem c724 : ¬ W m 325 1 3 → False :=
  by
    intro a0
    have u0 := yes (c701 h ·)
    exact c576 h u0 a0

theorem c725 : W m 491 1 2 → False :=
  by
    intro a0
    have u0 := yes (c701 h ·)
    exact c587 h u0 a0

theorem c726 : ¬ W m 498 1 1 → False :=
  by
    intro a0
    have u0 := (c703 h ·)
    have u1 := (c706 h ·)
    exact c110 h a0 u0 u1

theorem c727 : ¬ W m 502 1 1 → False :=
  by
    intro a0
    have u0 := (c703 h ·)
    have u1 := (c706 h ·)
    exact c369 h a0 u0 u1

theorem c728 : ¬ W m 499 1 1 → False :=
  by
    intro a0
    have u0 := (c703 h ·)
    have u1 := (c706 h ·)
    exact c397 h a0 u0 u1

theorem c729 : ¬ W m 488 1 3 → False :=
  by
    intro a0
    have u0 := (c707 h ·)
    exact c570 h a0 u0

theorem c730 : W m 492 1 4 → False :=
  by
    intro a0
    have u0 := (c707 h ·)
    have u1 := (c704 h ·)
    exact c291 h a0 u1 u0

theorem c731 : ¬ W m 456 1 3 → False :=
  by
    intro a0
    have u0 := (c708 h ·)
    have u1 := (c707 h ·)
    exact c603 h a0 u1 u0

theorem c732 : ¬ W m 472 1 3 → False :=
  by
    intro a0
    have u0 := (c708 h ·)
    have u1 := (c707 h ·)
    exact c444 h a0 u1 u0

theorem c733 : ¬ W m 502 2 3 → False :=
  by
    intro a0
    have u0 := yes (c719 h ·)
    exact c376 h u0 a0

theorem c734 : ¬ W m 502 3 3 → False :=
  by
    intro a0
    have u0 := yes (c733 h ·)
    exact c381 h u0 a0

theorem c735 : E m 2 1 3 → ¬ E m 1 1 3 → ¬ E m 1 1 2 → ¬ E m 0 1 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c703 h ·)
    have u1 := (c706 h ·)
    have u2 := (c718 h ·)
    have u3 := yes (c727 h ·)
    have u4 := yes (c733 h ·)
    have u5 := yes (c734 h ·)
    have u6 := (c670 h ·)
    have u7 := yes (c721 h ·)
    have u8 := yes (c729 h ·)
    have u9 := (c730 h ·)
    have u10 := (c707 h ·)
    have u11 := (c704 h ·)
    have u12 := yes (c374 h u3 · a2 a1)
    have u13 := (c375 h u2 · a2)
    have u14 := yes (c408 h · u0 u1 a3)
    have u15 := (c70 h · a0)
    have u16 := (c86 h a0 ·)
    have u17 := yes (c378 h a0 · u12 u4)
    have u18 := (c380 h u13 · u15)
    have u19 := (c383 h · u17 u5)
    have u20 := yes (c386 h u17 · u19)
    have u21 := (c384 h · u18)
    have u22 := yes (c177 h u20 ·)
    have u23 := (c416 h u20 ·)
    have u24 := yes (c297 h · u21)
    have u25 := yes (c176 h a0 u22 ·)
    have u26 := yes (c294 h · u24 u6)
    have u27 := (c292 h · u26 u9)
    have u28 := yes (c413 h u7 · u27)
    have u29 := yes (c571 h u8 · u27)
    have u30 := (c414 h a0 u23 · u28)
    have u31 := yes (c572 h u29 · u16)
    have u32 := yes (c411 h u14 u30 a2 a1 ·)
    have u33 := yes (c573 h u31 ·)
    have u34 := (c63 h u32 ·)
    have u35 := (c64 h u32 ·)
    have u36 := (c65 h u32 ·)
    have u37 := yes (c174 h u32 u25 ·)
    have u38 := (c243 h u33 ·)
    have u39 := yes (c296 h u33 ·)
    have u40 := (c293 h u9 · u34 u27)
    have u41 := yes (c173 h u37 · a3 u11 u10)
    have u42 := yes (c295 h u40 u39 · u16)
    have u43 := yes (c223 h u41 ·)
    have u44 := (c239 h u42 u38 ·)
    exact c236 h u43 u44 u35 u36

theorem c736 : ¬ E m 1 1 3 → ¬ E m 1 1 2 → ¬ E m 0 1 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c703 h ·)
    have u1 := (c706 h ·)
    have u2 := (c704 h ·)
    have u3 := (c707 h ·)
    have u4 := (c709 h ·)
    have u5 := (c710 h ·)
    have u6 := yes (c726 h ·)
    have u7 := yes (c727 h ·)
    have u8 := yes (c734 h ·)
    have u9 := (c670 h ·)
    have u10 := yes (c729 h ·)
    have u11 := yes (c711 h ·)
    have u12 := (c684 h ·)
    have u13 := yes (c722 h ·)
    have u14 := yes (c732 h ·)
    have u15 := (c120 h u4 · a1)
    have u16 := (c492 h · a2 u2 u3)
    have u17 := yes (c502 h · u0 u1 a2)
    have u18 := (c122 h u5 · a0 u12)
    have u19 := yes (c117 h u6 · a1 a0)
    have u20 := yes (c374 h u7 · a1 a0)
    have u21 := (c735 h · a0 a1 a2)
    have u22 := (c134 h u18 · u21 u9)
    have u23 := yes (c674 h · u22 u20 u19 u8)
    have u24 := yes (c138 h u23 · u22)
    have u25 := (c102 h u23 ·)
    have u26 := (c103 h u23 ·)
    have u27 := (c156 h u23 ·)
    have u28 := yes (c497 h u23 ·)
    have u29 := (c522 h u23 ·)
    have u30 := (c547 h u23 ·)
    have u31 := yes (c132 h u15 u24 ·)
    have u32 := (c573 h · u25)
    have u33 := (c456 h · u25 u26)
    have u34 := yes (c496 h · u28 u21 u9)
    have u35 := (c74 h u31 ·)
    have u36 := (c75 h u31 ·)
    have u37 := (c76 h u31 ·)
    have u38 := (c77 h u31 ·)
    have u39 := (c515 h u31 u29 ·)
    have u40 := (c493 h · u34 u16)
    have u41 := (c154 h · u27 u9 u35 u36)
    have u42 := (c546 h · u30 u9 u35 u36 u37 u38)
    have u43 := yes (c511 h u17 u39 a1 a0 ·)
    have u44 := yes (c571 h u10 · u40)
    have u45 := (c63 h u43 ·)
    have u46 := (c64 h u43 ·)
    have u47 := yes (c572 h u44 u32 ·)
    have u48 := yes (c149 h u11 u41 u12 u45 ·)
    have u49 := (c69 h u48 ·)
    have u50 := (c543 h u48 u42 u13 ·)
    have u51 := yes (c448 h u14 · u40 u49)
    have u52 := (c541 h · u50)
    have u53 := (c452 h u47 u33 u51 ·)
    have u54 := yes (c445 h · u52)
    exact c449 h u54 u53 u46

theorem c737 : E m 2 3 4 → E m 1 1 3 → False :=
  by
    intro a0 a1
    have u0 := yes (c731 h ·)
    have u1 := yes (c720 h ·)
    have u2 := (c59 h a1 ·)
    have u3 := (c57 h a1 ·)
    have u4 := (c56 h a1 ·)
    have u5 := (c55 h a1 ·)
    have u6 := (c58 h a1 ·)
    have u7 := yes (c391 h u1 · u5 u4 u3 u6 u2)
    have u8 := yes (c605 h u0 · u5 u4)
    have u9 := yes (c607 h a0 · u8)
    have u10 := yes (c392 h a0 · u7)
    have u11 := yes (c612 h u9 ·)
    exact c394 h u11 u10

theorem c738 : E m 1 1 3 → W m 482 1 1 → False :=
  by
    intro a0 a1
    have u0 := yes (c713 h ·)
    have u1 := yes (c724 h ·)
    have u2 := yes (c714 h ·)
    have u3 := yes (c720 h ·)
    have u4 := (c670 h ·)
    have u5 := (c715 h ·)
    have u6 := (c55 h a0 ·)
    have u7 := (c56 h a0 ·)
    have u8 := (c57 h a0 ·)
    have u9 := (c58 h a0 ·)
    have u10 := (c59 h a0 ·)
    have u11 := yes (c196 h a0 · u0)
    have u12 := yes (c505 h a0 · a1)
    have u13 := yes (c578 h a0 · u1)
    have u14 := yes (c257 h u2 · u6 u7)
    have u15 := yes (c391 h u3 · u6 u7 u8 u9 u10)
    have u16 := (c737 h · a0)
    have u17 := yes (c519 h u12 · u16)
    have u18 := (c521 h · u17)
    have u19 := yes (c525 h u17 ·)
    have u20 := (c99 h · u19)
    have u21 := (c218 h u19 ·)
    have u22 := (c263 h u19 ·)
    have u23 := (c584 h u19 ·)
    have u24 := yes (c261 h u14 u22 u16 ·)
    have u25 := (c581 h · u23 u13)
    have u26 := yes (c393 h u24 · u15)
    have u27 := (c395 h · u26)
    have u28 := (c246 h · u27)
    have u29 := (c241 h u24 u28 ·)
    have u30 := (c228 h a0 u29 ·)
    have u31 := (c523 h · u17)
    have u32 := yes (c290 h · u20 u18 u31)
    have u33 := (c212 h · u21 u11)
    have u34 := (c220 h · u30)
    have u35 := yes (c289 h · u32 u25 u33 u4)
    have u36 := (c282 h · u34)
    exact c285 h a0 u35 u36 u5

theorem c739 : ¬ E m 0 1 4 → False :=
  by
    intro a0
    have u0 := (c706 h ·)
    have u1 := (c703 h ·)
    have u2 := (c707 h ·)
    have u3 := (c704 h ·)
    have u4 := yes (c726 h ·)
    have u5 := yes (c711 h ·)
    have u6 := (c684 h ·)
    have u7 := (c670 h ·)
    have u8 := yes (c712 h ·)
    have u9 := yes (c502 h · u1 u0 a0)
    have u10 := (c492 h · a0 u3 u2)
    have u11 := (c738 h · u9)
    have u12 := yes (c736 h u11 · a0)
    have u13 := (c40 h u12 ·)
    have u14 := (c43 h u12 ·)
    have u15 := (c44 h u12 ·)
    have u16 := yes (c113 h u12 · u4)
    have u17 := yes (c504 h u12 · u9)
    have u18 := yes (c149 h u5 · u6 u14 u15)
    have u19 := yes (c131 h u16 · u7)
    have u20 := (c136 h · u19)
    have u21 := yes (c139 h u19 ·)
    have u22 := yes (c498 h · u20)
    have u23 := (c156 h u21 ·)
    have u24 := (c522 h u21 ·)
    have u25 := yes (c518 h u17 u24 u7 ·)
    have u26 := yes (c495 h u25 u22 ·)
    have u27 := (c153 h u25 u23 u18 ·)
    have u28 := yes (c494 h u10 u26 u13 u14 ·)
    exact c148 h u28 u27 u8

theorem c740 : E m 0 0 1 → False :=
  by
    intro a0
    have u0 := yes (c739 h ·)
    exact c1 h a0 u0

theorem c741 : E m 0 0 4 → False :=
  by
    intro a0
    have u0 := yes (c739 h ·)
    exact c27 h a0 u0

theorem c742 : W m 495 1 1 → False :=
  by
    intro a0
    have u0 := yes (c739 h ·)
    exact c172 h u0 a0

theorem c743 : ¬ W m 210 1 1 → False :=
  by
    intro a0
    have u0 := yes (c739 h ·)
    exact c268 h u0 a0

theorem c744 : W m 483 1 1 → False :=
  by
    intro a0
    have u0 := yes (c739 h ·)
    exact c342 h u0 a0

theorem c745 : ¬ W m 466 1 1 → False :=
  by
    intro a0
    have u0 := yes (c739 h ·)
    exact c425 h u0 a0

theorem c746 : ¬ W m 466 1 4 → False :=
  by
    intro a0
    have u0 := yes (c739 h ·)
    exact c426 h u0 a0

theorem c747 : W m 487 1 1 → False :=
  by
    intro a0
    have u0 := yes (c739 h ·)
    exact c548 h u0 a0

theorem c748 : W m 491 1 1 → False :=
  by
    intro a0
    have u0 := yes (c739 h ·)
    exact c586 h u0 a0

theorem c749 : ¬ W m 499 1 0 → False :=
  by
    intro a0
    have u0 := (c740 h ·)
    have u1 := (c705 h ·)
    have u2 := (c702 h ·)
    exact c396 h a0 u0 u2 u1

theorem c750 : ¬ W m 489 1 0 → False :=
  by
    intro a0
    have u0 := (c741 h ·)
    have u1 := (c702 h ·)
    have u2 := (c740 h ·)
    have u3 := (c705 h ·)
    exact c299 h a0 u2 u1 u3 u0

theorem c751 : E m 1 1 2 → False :=
  by
    intro a0
    have u0 := yes (c726 h ·)
    have u1 := (c723 h ·)
    have u2 := (c747 h ·)
    have u3 := yes (c743 h ·)
    have u4 := yes (c711 h ·)
    have u5 := (c684 h ·)
    have u6 := (c670 h ·)
    have u7 := (c43 h a0 ·)
    have u8 := (c44 h a0 ·)
    have u9 := yes (c113 h a0 · u0)
    have u10 := (c554 h a0 · u2 u1)
    have u11 := yes (c270 h a0 · u3)
    have u12 := yes (c149 h u4 · u5 u7 u8)
    have u13 := yes (c131 h u9 · u6)
    have u14 := yes (c139 h u13 ·)
    have u15 := (c156 h u14 ·)
    have u16 := (c278 h u14 ·)
    have u17 := yes (c564 h u14 ·)
    have u18 := (c275 h · u16 u11)
    have u19 := (c560 h · u17 u10)
    have u20 := yes (c563 h u10 u17 · u18)
    have u21 := yes (c154 h u12 u15 u6 u19 ·)
    exact c72 h u20 u21

theorem c752 : W m 498 2 2 → False :=
  by
    intro a0
    have u0 := (c751 h ·)
    have u1 := (c709 h ·)
    exact c120 h u1 a0 u0

theorem c753 : W m 502 2 2 → False :=
  by
    intro a0
    have u0 := (c751 h ·)
    have u1 := (c718 h ·)
    exact c375 h u1 a0 u0

theorem c754 : E m 2 1 3 → W m 502 2 1 → False :=
  by
    intro a0 a1
    have u0 := yes (c733 h ·)
    have u1 := (c753 h ·)
    have u2 := yes (c734 h ·)
    have u3 := (c670 h ·)
    have u4 := (c742 h ·)
    have u5 := (c730 h ·)
    have u6 := yes (c750 h ·)
    have u7 := yes (c716 h ·)
    have u8 := (c70 h · a0)
    have u9 := yes (c378 h a0 · a1 u0)
    have u10 := (c380 h u1 · u8)
    have u11 := (c383 h · u9 u2)
    have u12 := yes (c386 h u9 · u11)
    have u13 := (c384 h · u10)
    have u14 := yes (c177 h u12 ·)
    have u15 := (c306 h u12 ·)
    have u16 := yes (c297 h · u13)
    have u17 := yes (c176 h a0 u14 ·)
    have u18 := yes (c294 h · u16 u3)
    have u19 := yes (c175 h u4 u17 ·)
    have u20 := (c292 h · u18 u5)
    have u21 := yes (c301 h u19 · u6)
    have u22 := yes (c303 h u7 · u20)
    exact c304 h a0 u15 u21 u22

theorem c755 : ¬ E m 1 1 3 → False :=
  by
    intro a0
    have u0 := (c710 h ·)
    have u1 := (c684 h ·)
    have u2 := yes (c726 h ·)
    have u3 := yes (c728 h ·)
    have u4 := yes (c727 h ·)
    have u5 := (c670 h ·)
    have u6 := yes (c734 h ·)
    have u7 := (c752 h ·)
    have u8 := yes (c746 h ·)
    have u9 := yes (c745 h ·)
    have u10 := yes (c749 h ·)
    have u11 := (c725 h ·)
    have u12 := (c751 h ·)
    have u13 := (c748 h ·)
    have u14 := (c122 h u0 · a0 u1)
    have u15 := yes (c117 h u2 · u12 a0)
    have u16 := yes (c402 h u3 · u12 a0)
    have u17 := yes (c374 h u4 · u12 a0)
    have u18 := (c754 h · u17)
    have u19 := (c134 h u14 · u18 u5)
    have u20 := yes (c674 h · u19 u17 u15 u6)
    have u21 := yes (c138 h u20 · u19)
    have u22 := (c96 h · u20)
    have u23 := (c100 h · u20)
    have u24 := (c440 h u20 ·)
    have u25 := yes (c594 h u20 ·)
    have u26 := yes (c132 h u7 u21 ·)
    have u27 := (c406 h · u22 u23)
    have u28 := (c436 h u26 u24 ·)
    have u29 := (c403 h u26 u27 u16 ·)
    have u30 := (c431 h · u28 u9 u8)
    have u31 := yes (c434 h u9 u28 u12 a0 u30 ·)
    have u32 := (c400 h · u29 u10)
    have u33 := (c35 h · u31)
    have u34 := (c591 h u11 · u32 u12)
    have u35 := (c590 h u13 · u33)
    exact c592 h u26 u25 u35 u34

theorem c756 : E m 1 3 4 → False :=
  by
    intro a0
    have u0 := yes (c755 h ·)
    exact c55 h u0 a0

theorem c757 : ¬ W m 502 2 1 → False :=
  by
    intro a0
    have u0 := yes (c755 h ·)
    have u1 := yes (c727 h ·)
    have u2 := yes (c719 h ·)
    exact c372 h u0 a0 u1 u2

theorem c758 : ¬ W m 325 2 3 → False :=
  by
    intro a0
    have u0 := yes (c755 h ·)
    have u1 := yes (c724 h ·)
    exact c578 h u0 a0 u1

theorem c759 : E m 2 3 4 → False :=
  by
    intro a0
    have u0 := yes (c755 h ·)
    exact c737 h a0 u0

theorem c760 : W m 483 2 3 → False :=
  by
    intro a0
    have u0 := yes (c755 h ·)
    have u1 := (c717 h ·)
    have u2 := (c744 h ·)
    exact c347 h u0 a0 u2 u1

theorem c761 : ¬ W m 488 2 3 → False :=
  by
    intro a0
    have u0 := (c756 h ·)
    have u1 := yes (c729 h ·)
    exact c571 h u1 a0 u0

theorem c762 : E m 2 1 3 → False :=
  by
    intro a0
    have u0 := yes (c757 h ·)
    exact c754 h a0 u0

theorem c763 : ¬ W m 488 3 3 → False :=
  by
    intro a0
    have u0 := yes (c761 h ·)
    have u1 := (c759 h ·)
    exact c572 h u0 a0 u1

theorem c764 : ¬ E m 3 3 4 → False :=
  by
    intro a0
    have u0 := yes (c763 h ·)
    exact c573 h u0 a0

theorem c765 : ¬ W m 483 3 3 → False :=
  by
    intro a0
    have u0 := yes (c764 h ·)
    exact c352 h u0 a0

theorem c766 : W m 325 3 3 → False :=
  by
    intro a0
    have u0 := yes (c764 h ·)
    exact c584 h u0 a0

theorem c767 : ¬ E m 2 0 3 → False :=
  by
    intro a0
    have u0 := yes (c765 h ·)
    have u1 := (c670 h ·)
    have u2 := (c762 h ·)
    have u3 := (c760 h ·)
    exact c351 h u3 u0 a0 u2 u1

theorem c768 : False :=
  by
    have u0 := yes (c767 h ·)
    have u1 := (c766 h ·)
    have u2 := yes (c758 h ·)
    exact c581 h u0 u1 u2

end DepthNineCase00

theorem Bounds.d9_prefix_00 : Bounds.d9_prefix_00.Statement := fun _ => DepthNineCase00.c768
