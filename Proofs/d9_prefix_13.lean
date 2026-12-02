import Bounds.DepthNineStatements
open NinePrefix
namespace DepthNineCase13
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

private theorem finalYes {m : Layers} (h : (CompletesAt 13) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 13 x = r) (hi : i < 9) (one : outputOne x i) : W m r 4 i := by
  subst r
  exact (h x hx i hi).mpr one

private theorem finalNo {m : Layers} (h : (CompletesAt 13) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 13 x = r) (hi : i < 9) (zero : ¬ outputOne x i) : ¬ W m r 4 i := by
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
private theorem f0 (h : (CompletesAt 13) m) : ¬ W m 482 4 3 :=
  finalNo h (x := 143) (by decide) (by decide) (by decide) (by decide)

private theorem f1 (h : (CompletesAt 13) m) : W m 482 4 4 :=
  finalYes h (x := 143) (by decide) (by decide) (by decide) (by decide)

private theorem f2 (h : (CompletesAt 13) m) : ¬ W m 426 4 2 :=
  finalNo h (x := 171) (by decide) (by decide) (by decide) (by decide)

private theorem f3 (h : (CompletesAt 13) m) : ¬ W m 426 4 3 :=
  finalNo h (x := 171) (by decide) (by decide) (by decide) (by decide)

private theorem f4 (h : (CompletesAt 13) m) : ¬ W m 425 4 3 :=
  finalNo h (x := 299) (by decide) (by decide) (by decide) (by decide)

private theorem f5 (h : (CompletesAt 13) m) : W m 507 4 1 :=
  finalYes h (x := 447) (by decide) (by decide) (by decide) (by decide)

private theorem f6 (h : (CompletesAt 13) m) : ¬ W m 507 4 0 :=
  finalNo h (x := 447) (by decide) (by decide) (by decide) (by decide)

private theorem f7 (h : (CompletesAt 13) m) : ¬ W m 337 4 3 :=
  finalNo h (x := 277) (by decide) (by decide) (by decide) (by decide)

private theorem f8 (h : (CompletesAt 13) m) : ¬ W m 337 4 4 :=
  finalNo h (x := 277) (by decide) (by decide) (by decide) (by decide)

private theorem f9 (h : (CompletesAt 13) m) : ¬ W m 212 4 4 :=
  finalNo h (x := 86) (by decide) (by decide) (by decide) (by decide)

private theorem f10 (h : (CompletesAt 13) m) : ¬ W m 505 4 1 :=
  finalNo h (x := 319) (by decide) (by decide) (by decide) (by decide)

private theorem f11 (h : (CompletesAt 13) m) : ¬ W m 505 4 0 :=
  finalNo h (x := 319) (by decide) (by decide) (by decide) (by decide)

private theorem f12 (h : (CompletesAt 13) m) : W m 505 4 2 :=
  finalYes h (x := 319) (by decide) (by decide) (by decide) (by decide)

private theorem f13 (h : (CompletesAt 13) m) : W m 491 4 2 :=
  finalYes h (x := 431) (by decide) (by decide) (by decide) (by decide)

private theorem f14 (h : (CompletesAt 13) m) : ¬ W m 449 4 3 :=
  finalNo h (x := 263) (by decide) (by decide) (by decide) (by decide)

private theorem f15 (h : (CompletesAt 13) m) : ¬ W m 449 4 4 :=
  finalNo h (x := 263) (by decide) (by decide) (by decide) (by decide)

private theorem f16 (h : (CompletesAt 13) m) : ¬ W m 297 4 4 :=
  finalNo h (x := 297) (by decide) (by decide) (by decide) (by decide)

private theorem f17 (h : (CompletesAt 13) m) : W m 495 4 1 :=
  finalYes h (x := 495) (by decide) (by decide) (by decide) (by decide)

private theorem f18 (h : (CompletesAt 13) m) : W m 503 4 1 :=
  finalYes h (x := 479) (by decide) (by decide) (by decide) (by decide)

private theorem f19 (h : (CompletesAt 13) m) : ¬ W m 497 4 2 :=
  finalNo h (x := 287) (by decide) (by decide) (by decide) (by decide)

private theorem f20 (h : (CompletesAt 13) m) : W m 497 4 3 :=
  finalYes h (x := 287) (by decide) (by decide) (by decide) (by decide)

private theorem f21 (h : (CompletesAt 13) m) : ¬ W m 509 4 0 :=
  finalNo h (x := 383) (by decide) (by decide) (by decide) (by decide)

private theorem f22 (h : (CompletesAt 13) m) : ¬ W m 488 4 3 :=
  finalNo h (x := 47) (by decide) (by decide) (by decide) (by decide)

private theorem f23 (h : (CompletesAt 13) m) : ¬ W m 498 4 2 :=
  finalNo h (x := 159) (by decide) (by decide) (by decide) (by decide)

private theorem f24 (h : (CompletesAt 13) m) : W m 498 4 3 :=
  finalYes h (x := 159) (by decide) (by decide) (by decide) (by decide)

private theorem f25 (h : (CompletesAt 13) m) : ¬ W m 244 4 3 :=
  finalNo h (x := 94) (by decide) (by decide) (by decide) (by decide)

private theorem f26 (h : (CompletesAt 13) m) : ¬ W m 369 4 3 :=
  finalNo h (x := 285) (by decide) (by decide) (by decide) (by decide)

private theorem f27 (h : (CompletesAt 13) m) : ¬ W m 230 4 3 :=
  finalNo h (x := 206) (by decide) (by decide) (by decide) (by decide)

private theorem f28 (h : (CompletesAt 13) m) : ¬ W m 419 4 2 :=
  finalNo h (x := 395) (by decide) (by decide) (by decide) (by decide)

private theorem f29 (h : (CompletesAt 13) m) : ¬ W m 419 4 3 :=
  finalNo h (x := 395) (by decide) (by decide) (by decide) (by decide)

private theorem f30 (h : (CompletesAt 13) m) : ¬ W m 228 4 4 :=
  finalNo h (x := 78) (by decide) (by decide) (by decide) (by decide)

private theorem f31 (h : (CompletesAt 13) m) : W m 502 4 2 :=
  finalYes h (x := 223) (by decide) (by decide) (by decide) (by decide)

private theorem f32 (h : (CompletesAt 13) m) : ¬ W m 226 4 4 :=
  finalNo h (x := 142) (by decide) (by decide) (by decide) (by decide)

private theorem f33 (h : (CompletesAt 13) m) : ¬ W m 385 4 4 :=
  finalNo h (x := 259) (by decide) (by decide) (by decide) (by decide)

private theorem f34 (h : (CompletesAt 13) m) : ¬ W m 385 4 5 :=
  finalNo h (x := 259) (by decide) (by decide) (by decide) (by decide)

private theorem f35 (h : (CompletesAt 13) m) : ¬ W m 486 4 2 :=
  finalNo h (x := 207) (by decide) (by decide) (by decide) (by decide)

private theorem f36 (h : (CompletesAt 13) m) : ¬ W m 417 4 4 :=
  finalNo h (x := 267) (by decide) (by decide) (by decide) (by decide)

private theorem f37 (h : (CompletesAt 13) m) : ¬ W m 506 4 1 :=
  finalNo h (x := 191) (by decide) (by decide) (by decide) (by decide)

private theorem f38 (h : (CompletesAt 13) m) : W m 506 4 2 :=
  finalYes h (x := 191) (by decide) (by decide) (by decide) (by decide)

private theorem f39 (h : (CompletesAt 13) m) : ¬ W m 246 4 2 :=
  finalNo h (x := 222) (by decide) (by decide) (by decide) (by decide)

private theorem f40 (h : (CompletesAt 13) m) : ¬ W m 490 4 2 :=
  finalNo h (x := 175) (by decide) (by decide) (by decide) (by decide)

private theorem f41 (h : (CompletesAt 13) m) : W m 499 4 2 :=
  finalYes h (x := 415) (by decide) (by decide) (by decide) (by decide)

private theorem f42 (h : (CompletesAt 13) m) : ¬ W m 499 4 1 :=
  finalNo h (x := 415) (by decide) (by decide) (by decide) (by decide)

private theorem f43 (h : (CompletesAt 13) m) : ¬ W m 418 4 4 :=
  finalNo h (x := 139) (by decide) (by decide) (by decide) (by decide)

private theorem f44 (h : (CompletesAt 13) m) : ¬ W m 489 4 2 :=
  finalNo h (x := 303) (by decide) (by decide) (by decide) (by decide)

private theorem f45 (h : (CompletesAt 13) m) : W m 489 4 3 :=
  finalYes h (x := 303) (by decide) (by decide) (by decide) (by decide)

private theorem f46 (h : (CompletesAt 13) m) : ¬ W m 484 4 3 :=
  finalNo h (x := 79) (by decide) (by decide) (by decide) (by decide)

private theorem f47 (h : (CompletesAt 13) m) : ¬ W m 162 4 5 :=
  finalNo h (x := 138) (by decide) (by decide) (by decide) (by decide)

private theorem f48 (h : (CompletesAt 13) m) : ¬ W m 483 4 2 :=
  finalNo h (x := 399) (by decide) (by decide) (by decide) (by decide)

private theorem f49 (h : (CompletesAt 13) m) : ¬ W m 485 4 2 :=
  finalNo h (x := 335) (by decide) (by decide) (by decide) (by decide)

private theorem f50 (h : (CompletesAt 13) m) : W m 494 4 2 :=
  finalYes h (x := 239) (by decide) (by decide) (by decide) (by decide)

private theorem f51 (h : (CompletesAt 13) m) : ¬ W m 481 4 3 :=
  finalNo h (x := 271) (by decide) (by decide) (by decide) (by decide)

private theorem f52 (h : (CompletesAt 13) m) : ¬ W m 453 4 3 :=
  finalNo h (x := 327) (by decide) (by decide) (by decide) (by decide)

private theorem f53 (h : (CompletesAt 13) m) : W m 501 4 2 :=
  finalYes h (x := 351) (by decide) (by decide) (by decide) (by decide)

private theorem f54 (h : (CompletesAt 13) m) : ¬ W m 500 4 2 :=
  finalNo h (x := 95) (by decide) (by decide) (by decide) (by decide)

private theorem f55 (h : (CompletesAt 13) m) : ¬ W m 257 4 6 :=
  finalNo h (x := 257) (by decide) (by decide) (by decide) (by decide)

private theorem f56 (h : (CompletesAt 13) m) : ¬ W m 468 4 3 :=
  finalNo h (x := 87) (by decide) (by decide) (by decide) (by decide)

private theorem f57 (h : (CompletesAt 13) m) : W m 492 4 3 :=
  finalYes h (x := 111) (by decide) (by decide) (by decide) (by decide)

private theorem f58 (h : (CompletesAt 13) m) : ¬ W m 492 4 2 :=
  finalNo h (x := 111) (by decide) (by decide) (by decide) (by decide)

private theorem f59 (h : (CompletesAt 13) m) : ¬ W m 427 4 2 :=
  finalNo h (x := 427) (by decide) (by decide) (by decide) (by decide)

private theorem f60 (h : (CompletesAt 13) m) : ¬ W m 242 4 3 :=
  finalNo h (x := 158) (by decide) (by decide) (by decide) (by decide)

private theorem f61 (h : (CompletesAt 13) m) : ¬ W m 196 4 5 :=
  finalNo h (x := 70) (by decide) (by decide) (by decide) (by decide)

private theorem f62 (h : (CompletesAt 13) m) : ¬ W m 452 4 4 :=
  finalNo h (x := 71) (by decide) (by decide) (by decide) (by decide)

private theorem f63 (h : (CompletesAt 13) m) : ¬ W m 465 4 3 :=
  finalNo h (x := 279) (by decide) (by decide) (by decide) (by decide)

private theorem f64 (h : (CompletesAt 13) m) : ¬ W m 353 4 3 :=
  finalNo h (x := 269) (by decide) (by decide) (by decide) (by decide)

private theorem b0 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 4) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b1 {t : Nat} (lim : 1 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a1 : ¬ E m t 1 2) : False := by
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b2 {t : Nat} (lim : 1 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b3 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 4) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b4 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 4) (a4 : ¬ E m t 3 4) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b5 {t : Nat} (lim : 1 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b6 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 6) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) (a5 : ¬ E m t 1 5) (a6 : ¬ E m t 1 6) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  have h5 : m.partner t 1 ≠ 5 := fun v => a5 ((edge m (by decide : 1 < 9)).mpr v)
  have h6 : m.partner t 1 ≠ 6 := fun v => a6 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b7 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 6) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) (a6 : ¬ E m t 2 6) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  have h6 : m.partner t 2 ≠ 6 := fun v => a6 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b8 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 2) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b9 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 2) (a2 : ¬ E m t 1 2) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b10 {t : Nat} (lim : 0 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a0 : ¬ E m t 0 2) (a1 : ¬ E m t 1 2) : False := by
  have h0 : m.partner t 2 ≠ 0 := fun v => a0 ((show E m t 2 0 from (edge m (by decide : 2 < 9)).mpr v))
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b11 {t : Nat} (lim : 0 ≤ m.partner t 1 ∧ m.partner t 1 < 1) (a0 : ¬ E m t 0 1) : False := by
  have h0 : m.partner t 1 ≠ 0 := fun v => a0 ((show E m t 1 0 from (edge m (by decide : 1 < 9)).mpr v))
  omega

private theorem b12 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 8) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) (a6 : ¬ E m t 2 6) (a7 : ¬ E m t 2 7) (a8 : ¬ E m t 2 8) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  have h6 : m.partner t 2 ≠ 6 := fun v => a6 ((edge m (by decide : 2 < 9)).mpr v)
  have h7 : m.partner t 2 ≠ 7 := fun v => a7 ((edge m (by decide : 2 < 9)).mpr v)
  have h8 : m.partner t 2 ≠ 8 := fun v => a8 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b13 {t : Nat} (lim : 0 ≤ m.partner t 0 ∧ m.partner t 0 < 0) : False := by
  omega

private theorem b14 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 2) : False := by
  omega

private theorem b15 {t : Nat} (lim : 0 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a0 : ¬ E m t 0 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h0 : m.partner t 4 ≠ 0 := fun v => a0 ((show E m t 4 0 from (edge m (by decide : 4 < 9)).mpr v))
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b16 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 5) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) (a3 : ¬ E m t 0 3) (a4 : ¬ E m t 0 4) (a5 : ¬ E m t 0 5) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  have h3 : m.partner t 0 ≠ 3 := fun v => a3 ((edge m (by decide : 0 < 9)).mpr v)
  have h4 : m.partner t 0 ≠ 4 := fun v => a4 ((edge m (by decide : 0 < 9)).mpr v)
  have h5 : m.partner t 0 ≠ 5 := fun v => a5 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b17 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 5) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b18 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 5) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b19 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 5) (a5 : ¬ E m t 4 5) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b20 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 7) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) (a6 : ¬ E m t 2 6) (a7 : ¬ E m t 2 7) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  have h6 : m.partner t 2 ≠ 6 := fun v => a6 ((edge m (by decide : 2 < 9)).mpr v)
  have h7 : m.partner t 2 ≠ 7 := fun v => a7 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b21 {t : Nat} (lim : 0 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a0 : ¬ E m t 0 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h0 : m.partner t 3 ≠ 0 := fun v => a0 ((show E m t 3 0 from (edge m (by decide : 3 < 9)).mpr v))
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b22 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 3) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) (a3 : ¬ E m t 0 3) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  have h3 : m.partner t 0 ≠ 3 := fun v => a3 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b23 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 3) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b24 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 3) (a3 : ¬ E m t 2 3) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b25 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 3) : False := by
  omega

private theorem b26 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 1) (a1 : ¬ E m t 0 1) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b27 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 6) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) (a3 : ¬ E m t 0 3) (a4 : ¬ E m t 0 4) (a5 : ¬ E m t 0 5) (a6 : ¬ E m t 0 6) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  have h3 : m.partner t 0 ≠ 3 := fun v => a3 ((edge m (by decide : 0 < 9)).mpr v)
  have h4 : m.partner t 0 ≠ 4 := fun v => a4 ((edge m (by decide : 0 < 9)).mpr v)
  have h5 : m.partner t 0 ≠ 5 := fun v => a5 ((edge m (by decide : 0 < 9)).mpr v)
  have h6 : m.partner t 0 ≠ 6 := fun v => a6 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b28 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 6) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b29 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 6) (a6 : ¬ E m t 5 6) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b30 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 4) : False := by
  omega

private theorem b31 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 4) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) (a3 : ¬ E m t 0 3) (a4 : ¬ E m t 0 4) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  have h3 : m.partner t 0 ≠ 3 := fun v => a3 ((edge m (by decide : 0 < 9)).mpr v)
  have h4 : m.partner t 0 ≠ 4 := fun v => a4 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b32 {t : Nat} (lim : 2 ≤ m.partner t 2 ∧ m.partner t 2 < 2) : False := by
  omega

private theorem b33 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 7) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) (a7 : ¬ E m t 3 7) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  have h7 : m.partner t 3 ≠ 7 := fun v => a7 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b34 {t : Nat} (lim : 2 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b35 {t : Nat} (lim : 2 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a2 : ¬ E m t 2 3) : False := by
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

variable (h : (CompletesAt 13) m)
include h

theorem c0 : E m 0 0 1 → E m 0 0 2 → False :=
  fun a0 a1 => X 0 1 2 0 lt09 (by decide) a0 a1

theorem c1 : E m 0 0 1 → E m 0 0 3 → False :=
  fun a0 a1 => X 0 1 3 0 lt09 (by decide) a0 a1

theorem c2 : E m 0 0 1 → E m 0 0 4 → False :=
  fun a0 a1 => X 0 1 4 0 lt09 (by decide) a0 a1

theorem c3 : E m 0 0 2 → E m 0 0 3 → False :=
  fun a0 a1 => X 0 2 3 0 lt09 (by decide) a0 a1

theorem c4 : E m 0 0 2 → E m 0 0 4 → False :=
  fun a0 a1 => X 0 2 4 0 lt09 (by decide) a0 a1

theorem c5 : E m 0 0 3 → E m 0 0 4 → False :=
  fun a0 a1 => X 0 3 4 0 lt09 (by decide) a0 a1

theorem c6 : E m 0 0 1 → E m 0 1 2 → False :=
  fun a0 a1 => X 1 0 2 0 lt19 (by decide) a0 a1

theorem c7 : E m 0 0 1 → E m 0 1 3 → False :=
  fun a0 a1 => X 1 0 3 0 lt19 (by decide) a0 a1

theorem c8 : E m 0 0 1 → E m 0 1 4 → False :=
  fun a0 a1 => X 1 0 4 0 lt19 (by decide) a0 a1

theorem c9 : E m 0 0 1 → E m 0 1 5 → False :=
  fun a0 a1 => X 1 0 5 0 lt19 (by decide) a0 a1

theorem c10 : E m 0 0 1 → E m 0 1 6 → False :=
  fun a0 a1 => X 1 0 6 0 lt19 (by decide) a0 a1

theorem c11 : E m 0 1 2 → E m 0 1 3 → False :=
  fun a0 a1 => X 1 2 3 0 lt19 (by decide) a0 a1

theorem c12 : E m 0 1 2 → E m 0 1 4 → False :=
  fun a0 a1 => X 1 2 4 0 lt19 (by decide) a0 a1

theorem c13 : E m 0 0 2 → E m 0 1 2 → False :=
  fun a0 a1 => X 2 0 1 0 lt29 (by decide) a0 a1

theorem c14 : E m 0 0 2 → E m 0 2 3 → False :=
  fun a0 a1 => X 2 0 3 0 lt29 (by decide) a0 a1

theorem c15 : E m 0 0 2 → E m 0 2 4 → False :=
  fun a0 a1 => X 2 0 4 0 lt29 (by decide) a0 a1

theorem c16 : E m 0 0 2 → E m 0 2 5 → False :=
  fun a0 a1 => X 2 0 5 0 lt29 (by decide) a0 a1

theorem c17 : E m 0 0 2 → E m 0 2 6 → False :=
  fun a0 a1 => X 2 0 6 0 lt29 (by decide) a0 a1

theorem c18 : E m 0 0 2 → E m 0 2 7 → False :=
  fun a0 a1 => X 2 0 7 0 lt29 (by decide) a0 a1

theorem c19 : E m 0 0 2 → E m 0 2 8 → False :=
  fun a0 a1 => X 2 0 8 0 lt29 (by decide) a0 a1

theorem c20 : E m 0 1 2 → E m 0 2 3 → False :=
  fun a0 a1 => X 2 1 3 0 lt29 (by decide) a0 a1

theorem c21 : E m 0 1 2 → E m 0 2 4 → False :=
  fun a0 a1 => X 2 1 4 0 lt29 (by decide) a0 a1

theorem c22 : E m 0 1 2 → E m 0 2 5 → False :=
  fun a0 a1 => X 2 1 5 0 lt29 (by decide) a0 a1

theorem c23 : E m 0 1 2 → E m 0 2 6 → False :=
  fun a0 a1 => X 2 1 6 0 lt29 (by decide) a0 a1

theorem c24 : E m 0 1 2 → E m 0 2 7 → False :=
  fun a0 a1 => X 2 1 7 0 lt29 (by decide) a0 a1

theorem c25 : E m 0 1 2 → E m 0 2 8 → False :=
  fun a0 a1 => X 2 1 8 0 lt29 (by decide) a0 a1

theorem c26 : E m 0 2 3 → E m 0 2 4 → False :=
  fun a0 a1 => X 2 3 4 0 lt29 (by decide) a0 a1

theorem c27 : E m 0 0 3 → E m 0 1 3 → False :=
  fun a0 a1 => X 3 0 1 0 lt39 (by decide) a0 a1

theorem c28 : E m 0 0 3 → E m 0 2 3 → False :=
  fun a0 a1 => X 3 0 2 0 lt39 (by decide) a0 a1

theorem c29 : E m 0 0 3 → E m 0 3 4 → False :=
  fun a0 a1 => X 3 0 4 0 lt39 (by decide) a0 a1

theorem c30 : E m 0 1 3 → E m 0 2 3 → False :=
  fun a0 a1 => X 3 1 2 0 lt39 (by decide) a0 a1

theorem c31 : E m 0 2 3 → E m 0 3 4 → False :=
  fun a0 a1 => X 3 2 4 0 lt39 (by decide) a0 a1

theorem c32 : E m 0 0 4 → E m 0 3 4 → False :=
  fun a0 a1 => X 4 0 3 0 lt49 (by decide) a0 a1

theorem c33 : E m 0 1 4 → E m 0 2 4 → False :=
  fun a0 a1 => X 4 1 2 0 lt49 (by decide) a0 a1

theorem c34 : E m 0 1 4 → E m 0 3 4 → False :=
  fun a0 a1 => X 4 1 3 0 lt49 (by decide) a0 a1

theorem c35 : E m 0 2 4 → E m 0 3 4 → False :=
  fun a0 a1 => X 4 2 3 0 lt49 (by decide) a0 a1

theorem c36 : E m 1 0 1 → E m 1 0 2 → False :=
  fun a0 a1 => X 0 1 2 1 lt09 (by decide) a0 a1

theorem c37 : E m 1 0 1 → E m 1 1 2 → False :=
  fun a0 a1 => X 1 0 2 1 lt19 (by decide) a0 a1

theorem c38 : E m 1 0 1 → E m 1 1 3 → False :=
  fun a0 a1 => X 1 0 3 1 lt19 (by decide) a0 a1

theorem c39 : E m 1 0 1 → E m 1 1 4 → False :=
  fun a0 a1 => X 1 0 4 1 lt19 (by decide) a0 a1

theorem c40 : E m 1 1 2 → E m 1 1 3 → False :=
  fun a0 a1 => X 1 2 3 1 lt19 (by decide) a0 a1

theorem c41 : E m 1 1 2 → E m 1 1 4 → False :=
  fun a0 a1 => X 1 2 4 1 lt19 (by decide) a0 a1

theorem c42 : E m 1 0 2 → E m 1 1 2 → False :=
  fun a0 a1 => X 2 0 1 1 lt29 (by decide) a0 a1

theorem c43 : E m 1 0 2 → E m 1 2 3 → False :=
  fun a0 a1 => X 2 0 3 1 lt29 (by decide) a0 a1

theorem c44 : E m 1 0 2 → E m 1 2 4 → False :=
  fun a0 a1 => X 2 0 4 1 lt29 (by decide) a0 a1

theorem c45 : E m 1 0 2 → E m 1 2 5 → False :=
  fun a0 a1 => X 2 0 5 1 lt29 (by decide) a0 a1

theorem c46 : E m 1 0 2 → E m 1 2 6 → False :=
  fun a0 a1 => X 2 0 6 1 lt29 (by decide) a0 a1

theorem c47 : E m 1 0 2 → E m 1 2 7 → False :=
  fun a0 a1 => X 2 0 7 1 lt29 (by decide) a0 a1

theorem c48 : E m 1 0 2 → E m 1 2 8 → False :=
  fun a0 a1 => X 2 0 8 1 lt29 (by decide) a0 a1

theorem c49 : E m 1 1 2 → E m 1 2 3 → False :=
  fun a0 a1 => X 2 1 3 1 lt29 (by decide) a0 a1

theorem c50 : E m 1 1 2 → E m 1 2 4 → False :=
  fun a0 a1 => X 2 1 4 1 lt29 (by decide) a0 a1

theorem c51 : E m 1 1 2 → E m 1 2 5 → False :=
  fun a0 a1 => X 2 1 5 1 lt29 (by decide) a0 a1

theorem c52 : E m 1 1 2 → E m 1 2 6 → False :=
  fun a0 a1 => X 2 1 6 1 lt29 (by decide) a0 a1

theorem c53 : E m 1 1 2 → E m 1 2 7 → False :=
  fun a0 a1 => X 2 1 7 1 lt29 (by decide) a0 a1

theorem c54 : E m 1 1 2 → E m 1 2 8 → False :=
  fun a0 a1 => X 2 1 8 1 lt29 (by decide) a0 a1

theorem c55 : E m 1 0 3 → E m 1 1 3 → False :=
  fun a0 a1 => X 3 0 1 1 lt39 (by decide) a0 a1

theorem c56 : E m 1 0 3 → E m 1 2 3 → False :=
  fun a0 a1 => X 3 0 2 1 lt39 (by decide) a0 a1

theorem c57 : E m 1 0 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 0 4 1 lt39 (by decide) a0 a1

theorem c58 : E m 1 1 3 → E m 1 2 3 → False :=
  fun a0 a1 => X 3 1 2 1 lt39 (by decide) a0 a1

theorem c59 : E m 1 1 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 1 4 1 lt39 (by decide) a0 a1

theorem c60 : E m 1 2 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 2 4 1 lt39 (by decide) a0 a1

theorem c61 : E m 1 2 3 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 2 5 1 lt39 (by decide) a0 a1

theorem c62 : E m 1 2 3 → E m 1 3 6 → False :=
  fun a0 a1 => X 3 2 6 1 lt39 (by decide) a0 a1

theorem c63 : E m 1 2 3 → E m 1 3 7 → False :=
  fun a0 a1 => X 3 2 7 1 lt39 (by decide) a0 a1

theorem c64 : E m 1 0 4 → E m 1 1 4 → False :=
  fun a0 a1 => X 4 0 1 1 lt49 (by decide) a0 a1

theorem c65 : E m 1 1 4 → E m 1 2 4 → False :=
  fun a0 a1 => X 4 1 2 1 lt49 (by decide) a0 a1

theorem c66 : E m 1 1 4 → E m 1 3 4 → False :=
  fun a0 a1 => X 4 1 3 1 lt49 (by decide) a0 a1

theorem c67 : E m 1 2 4 → E m 1 3 4 → False :=
  fun a0 a1 => X 4 2 3 1 lt49 (by decide) a0 a1

theorem c68 : E m 2 0 1 → E m 2 0 2 → False :=
  fun a0 a1 => X 0 1 2 2 lt09 (by decide) a0 a1

theorem c69 : E m 2 0 1 → E m 2 1 2 → False :=
  fun a0 a1 => X 1 0 2 2 lt19 (by decide) a0 a1

theorem c70 : E m 2 0 1 → E m 2 1 3 → False :=
  fun a0 a1 => X 1 0 3 2 lt19 (by decide) a0 a1

theorem c71 : E m 2 0 1 → E m 2 1 4 → False :=
  fun a0 a1 => X 1 0 4 2 lt19 (by decide) a0 a1

theorem c72 : E m 2 1 2 → E m 2 1 3 → False :=
  fun a0 a1 => X 1 2 3 2 lt19 (by decide) a0 a1

theorem c73 : E m 2 0 2 → E m 2 1 2 → False :=
  fun a0 a1 => X 2 0 1 2 lt29 (by decide) a0 a1

theorem c74 : E m 2 0 2 → E m 2 2 3 → False :=
  fun a0 a1 => X 2 0 3 2 lt29 (by decide) a0 a1

theorem c75 : E m 2 0 2 → E m 2 2 4 → False :=
  fun a0 a1 => X 2 0 4 2 lt29 (by decide) a0 a1

theorem c76 : E m 2 0 2 → E m 2 2 5 → False :=
  fun a0 a1 => X 2 0 5 2 lt29 (by decide) a0 a1

theorem c77 : E m 2 0 2 → E m 2 2 6 → False :=
  fun a0 a1 => X 2 0 6 2 lt29 (by decide) a0 a1

theorem c78 : E m 2 0 2 → E m 2 2 7 → False :=
  fun a0 a1 => X 2 0 7 2 lt29 (by decide) a0 a1

theorem c79 : E m 2 0 2 → E m 2 2 8 → False :=
  fun a0 a1 => X 2 0 8 2 lt29 (by decide) a0 a1

theorem c80 : E m 2 1 2 → E m 2 2 3 → False :=
  fun a0 a1 => X 2 1 3 2 lt29 (by decide) a0 a1

theorem c81 : E m 2 1 2 → E m 2 2 4 → False :=
  fun a0 a1 => X 2 1 4 2 lt29 (by decide) a0 a1

theorem c82 : E m 2 1 2 → E m 2 2 5 → False :=
  fun a0 a1 => X 2 1 5 2 lt29 (by decide) a0 a1

theorem c83 : E m 2 1 2 → E m 2 2 6 → False :=
  fun a0 a1 => X 2 1 6 2 lt29 (by decide) a0 a1

theorem c84 : E m 2 1 2 → E m 2 2 7 → False :=
  fun a0 a1 => X 2 1 7 2 lt29 (by decide) a0 a1

theorem c85 : E m 2 2 3 → E m 2 2 4 → False :=
  fun a0 a1 => X 2 3 4 2 lt29 (by decide) a0 a1

theorem c86 : E m 2 0 3 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 0 5 2 lt39 (by decide) a0 a1

theorem c87 : E m 2 1 3 → E m 2 2 3 → False :=
  fun a0 a1 => X 3 1 2 2 lt39 (by decide) a0 a1

theorem c88 : E m 2 1 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 1 4 2 lt39 (by decide) a0 a1

theorem c89 : E m 2 2 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 2 4 2 lt39 (by decide) a0 a1

theorem c90 : E m 2 1 4 → E m 2 3 4 → False :=
  fun a0 a1 => X 4 1 3 2 lt49 (by decide) a0 a1

theorem c91 : E m 2 2 4 → E m 2 3 4 → False :=
  fun a0 a1 => X 4 2 3 2 lt49 (by decide) a0 a1

theorem c92 : E m 3 0 1 → E m 3 0 2 → False :=
  fun a0 a1 => X 0 1 2 3 lt09 (by decide) a0 a1

theorem c93 : E m 3 0 1 → E m 3 1 2 → False :=
  fun a0 a1 => X 1 0 2 3 lt19 (by decide) a0 a1

theorem c94 : E m 3 1 2 → E m 3 1 3 → False :=
  fun a0 a1 => X 1 2 3 3 lt19 (by decide) a0 a1

theorem c95 : E m 3 1 2 → E m 3 1 4 → False :=
  fun a0 a1 => X 1 2 4 3 lt19 (by decide) a0 a1

theorem c96 : E m 3 0 2 → E m 3 1 2 → False :=
  fun a0 a1 => X 2 0 1 3 lt29 (by decide) a0 a1

theorem c97 : E m 3 0 2 → E m 3 2 3 → False :=
  fun a0 a1 => X 2 0 3 3 lt29 (by decide) a0 a1

theorem c98 : E m 3 1 2 → E m 3 2 3 → False :=
  fun a0 a1 => X 2 1 3 3 lt29 (by decide) a0 a1

theorem c99 : E m 3 1 2 → E m 3 2 4 → False :=
  fun a0 a1 => X 2 1 4 3 lt29 (by decide) a0 a1

theorem c100 : E m 3 0 3 → E m 3 3 4 → False :=
  fun a0 a1 => X 3 0 4 3 lt39 (by decide) a0 a1

theorem c101 : E m 3 1 3 → E m 3 2 3 → False :=
  fun a0 a1 => X 3 1 2 3 lt39 (by decide) a0 a1

theorem c102 : E m 3 1 3 → E m 3 3 4 → False :=
  fun a0 a1 => X 3 1 4 3 lt39 (by decide) a0 a1

theorem c103 : E m 3 2 3 → E m 3 3 4 → False :=
  fun a0 a1 => X 3 2 4 3 lt39 (by decide) a0 a1

theorem c104 : E m 3 2 4 → E m 3 3 4 → False :=
  fun a0 a1 => X 4 2 3 3 lt49 (by decide) a0 a1

theorem c105 : E m 0 1 2 → ¬ W m 482 1 2 → False :=
  fun a0 a1 => G3 482 0 1 2 lt12 lt29 a0 a1 rfl

theorem c106 : E m 0 1 3 → ¬ W m 482 1 3 → False :=
  fun a0 a1 => G3 482 0 1 3 lt13 lt39 a0 a1 rfl

theorem c107 : E m 0 1 4 → W m 482 1 1 → False :=
  fun a0 a1 => G1 482 0 1 4 lt14 lt49 a0 a1 bitZero

theorem c108 : E m 0 2 3 → W m 482 1 3 → False :=
  fun a0 a1 => G5 482 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c109 : E m 0 2 4 → W m 482 1 4 → False :=
  fun a0 a1 => G5 482 0 2 4 lt24 lt49 a0 a1 bitZero bitZero

theorem c110 : E m 0 3 4 → W m 482 1 3 → False :=
  fun a0 a1 => G0 482 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c111 : E m 0 3 4 → W m 482 1 4 → False :=
  fun a0 a1 => G5 482 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c112 : ¬ W m 482 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → False :=
  fun a0 a1 a2 a3 => b0 (t := 0) (drops (r := 482) (i := 1) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c113 : W m 482 1 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b1 (t := 0) (rises (r := 482) (i := 2) (b := 1) (by decide) (by decide) bitZero a0) a1

theorem c114 : W m 482 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b2 (t := 0) (rises (r := 482) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c115 : E m 1 1 2 → ¬ W m 482 2 2 → W m 482 1 1 → False :=
  fun a0 a1 a2 => G3 482 1 1 2 lt12 lt29 a0 a1 a2

theorem c116 : E m 1 1 3 → ¬ W m 482 2 3 → W m 482 1 1 → False :=
  fun a0 a1 a2 => G3 482 1 1 3 lt13 lt39 a0 a1 a2

theorem c117 : E m 1 1 3 → W m 482 2 3 → ¬ W m 482 1 1 → ¬ W m 482 1 3 → False :=
  fun a0 a1 a2 a3 => G5 482 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c118 : E m 1 2 3 → ¬ W m 482 2 3 → W m 482 1 2 → False :=
  fun a0 a1 a2 => G3 482 1 2 3 lt23 lt39 a0 a1 a2

theorem c119 : E m 1 2 3 → ¬ W m 482 2 3 → W m 482 1 3 → False :=
  fun a0 a1 a2 => G4 482 1 2 3 lt23 lt39 a0 a1 a2

theorem c120 : E m 1 2 3 → W m 482 2 3 → ¬ W m 482 1 2 → ¬ W m 482 1 3 → False :=
  fun a0 a1 a2 a3 => G5 482 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c121 : E m 1 2 4 → W m 482 2 4 → ¬ W m 482 1 2 → ¬ W m 482 1 4 → False :=
  fun a0 a1 a2 a3 => G5 482 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c122 : W m 482 1 1 → ¬ W m 482 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b0 (t := 1) (drops (r := 482) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c123 : W m 482 1 2 → ¬ W m 482 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b3 (t := 1) (drops (r := 482) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c124 : W m 482 1 3 → ¬ W m 482 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b4 (t := 1) (drops (r := 482) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c125 : ¬ W m 482 1 3 → W m 482 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b2 (t := 1) (rises (r := 482) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c126 : ¬ W m 482 1 4 → W m 482 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b5 (t := 1) (rises (r := 482) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c127 : E m 2 1 2 → ¬ W m 482 3 2 → W m 482 2 1 → False :=
  fun a0 a1 a2 => G3 482 2 1 2 lt12 lt29 a0 a1 a2

theorem c128 : E m 2 1 2 → ¬ W m 482 3 2 → W m 482 2 2 → False :=
  fun a0 a1 a2 => G4 482 2 1 2 lt12 lt29 a0 a1 a2

theorem c129 : E m 2 1 3 → ¬ W m 482 3 3 → W m 482 2 1 → False :=
  fun a0 a1 a2 => G3 482 2 1 3 lt13 lt39 a0 a1 a2

theorem c130 : E m 2 2 3 → ¬ W m 482 3 3 → W m 482 2 2 → False :=
  fun a0 a1 a2 => G3 482 2 2 3 lt23 lt39 a0 a1 a2

theorem c131 : E m 2 2 3 → ¬ W m 482 3 3 → W m 482 2 3 → False :=
  fun a0 a1 a2 => G4 482 2 2 3 lt23 lt39 a0 a1 a2

theorem c132 : W m 482 2 2 → ¬ W m 482 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b3 (t := 2) (drops (r := 482) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c133 : W m 482 2 3 → ¬ W m 482 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b4 (t := 2) (drops (r := 482) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c134 : ¬ W m 482 2 4 → W m 482 3 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b5 (t := 2) (rises (r := 482) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c135 : E m 3 1 3 → W m 482 3 3 → False :=
  fun a0 a1 => G4 482 3 1 3 lt13 lt39 a0 (f0 h) a1

theorem c136 : E m 3 2 3 → W m 482 3 2 → False :=
  fun a0 a1 => G3 482 3 2 3 lt23 lt39 a0 (f0 h) a1

theorem c137 : E m 3 2 3 → W m 482 3 3 → False :=
  fun a0 a1 => G4 482 3 2 3 lt23 lt39 a0 (f0 h) a1

theorem c138 : W m 482 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b4 (t := 3) (drops (r := 482) (i := 3) (b := 4) (by decide) (by decide) a0 (f0 h)) a1

theorem c139 : ¬ W m 482 3 4 → ¬ E m 3 1 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 a3 => b5 (t := 3) (rises (r := 482) (i := 4) (b := 1) (by decide) (by decide) a0 (f1 h)) a1 a2 a3

theorem c140 : E m 0 1 3 → ¬ W m 426 1 1 → False :=
  fun a0 a1 => G2 426 0 1 3 lt13 lt39 a0 a1 rfl rfl

theorem c141 : E m 0 2 3 → ¬ W m 426 1 3 → False :=
  fun a0 a1 => G4 426 0 2 3 lt23 lt39 a0 a1 rfl

theorem c142 : ¬ W m 426 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 5 → ¬ E m 0 1 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b6 (t := 0) (drops (r := 426) (i := 1) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c143 : E m 1 1 2 → ¬ W m 426 2 2 → W m 426 1 1 → False :=
  fun a0 a1 a2 => G3 426 1 1 2 lt12 lt29 a0 a1 a2

theorem c144 : E m 1 1 3 → ¬ W m 426 2 1 → W m 426 1 1 → W m 426 1 3 → False :=
  fun a0 a1 a2 a3 => G2 426 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c145 : E m 1 1 3 → ¬ W m 426 2 3 → W m 426 1 1 → False :=
  fun a0 a1 a2 => G3 426 1 1 3 lt13 lt39 a0 a1 a2

theorem c146 : E m 2 1 3 → ¬ W m 426 3 1 → W m 426 2 1 → W m 426 2 3 → False :=
  fun a0 a1 a2 a3 => G2 426 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c147 : W m 426 2 2 → ¬ W m 426 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b7 (t := 2) (drops (r := 426) (i := 2) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c148 : E m 3 1 2 → W m 426 3 1 → False :=
  fun a0 a1 => G3 426 3 1 2 lt12 lt29 a0 (f2 h) a1

theorem c149 : E m 3 2 3 → W m 426 3 2 → False :=
  fun a0 a1 => G3 426 3 2 3 lt23 lt39 a0 (f3 h) a1

theorem c150 : E m 0 0 1 → ¬ W m 425 1 1 → False :=
  fun a0 a1 => G3 425 0 0 1 lt01 lt19 a0 a1 rfl

theorem c151 : E m 0 0 2 → ¬ W m 425 1 2 → False :=
  fun a0 a1 => G3 425 0 0 2 lt02 lt29 a0 a1 rfl

theorem c152 : E m 0 0 3 → ¬ W m 425 1 0 → False :=
  fun a0 a1 => G2 425 0 0 3 lt03 lt39 a0 a1 rfl rfl

theorem c153 : E m 0 0 5 → ¬ W m 425 1 0 → False :=
  fun a0 a1 => G2 425 0 0 5 lt05 lt59 a0 a1 rfl rfl

theorem c154 : E m 1 0 1 → ¬ W m 425 2 1 → W m 425 1 0 → False :=
  fun a0 a1 a2 => G3 425 1 0 1 lt01 lt19 a0 a1 a2

theorem c155 : E m 1 0 2 → ¬ W m 425 2 2 → W m 425 1 0 → False :=
  fun a0 a1 a2 => G3 425 1 0 2 lt02 lt29 a0 a1 a2

theorem c156 : E m 1 1 2 → ¬ W m 425 2 2 → W m 425 1 1 → False :=
  fun a0 a1 a2 => G3 425 1 1 2 lt12 lt29 a0 a1 a2

theorem c157 : E m 1 1 2 → ¬ W m 425 2 2 → W m 425 1 2 → False :=
  fun a0 a1 a2 => G4 425 1 1 2 lt12 lt29 a0 a1 a2

theorem c158 : E m 2 1 2 → ¬ W m 425 3 2 → W m 425 2 1 → False :=
  fun a0 a1 a2 => G3 425 2 1 2 lt12 lt29 a0 a1 a2

theorem c159 : E m 2 1 2 → ¬ W m 425 3 2 → W m 425 2 2 → False :=
  fun a0 a1 a2 => G4 425 2 1 2 lt12 lt29 a0 a1 a2

theorem c160 : E m 2 2 3 → ¬ W m 425 3 3 → W m 425 2 2 → False :=
  fun a0 a1 a2 => G3 425 2 2 3 lt23 lt39 a0 a1 a2

theorem c161 : E m 3 2 3 → W m 425 3 2 → False :=
  fun a0 a1 => G3 425 3 2 3 lt23 lt39 a0 (f4 h) a1

theorem c162 : E m 3 2 3 → W m 425 3 3 → False :=
  fun a0 a1 => G4 425 3 2 3 lt23 lt39 a0 (f4 h) a1

theorem c163 : ¬ W m 507 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → False :=
  fun a0 a1 a2 => b8 (t := 0) (drops (r := 507) (i := 0) (b := 2) (by decide) (by decide) rfl a0) a1 a2

theorem c164 : ¬ W m 507 1 1 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b9 (t := 0) (drops (r := 507) (i := 1) (b := 2) (by decide) (by decide) rfl a0) a1

theorem c165 : W m 507 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b10 (t := 0) (rises (r := 507) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c166 : E m 1 0 2 → W m 507 2 0 → ¬ W m 507 1 2 → False :=
  fun a0 a1 a2 => G1 507 1 0 2 lt02 lt29 a0 a1 a2

theorem c167 : E m 1 1 2 → W m 507 2 1 → ¬ W m 507 1 2 → False :=
  fun a0 a1 a2 => G1 507 1 1 2 lt12 lt29 a0 a1 a2

theorem c168 : W m 507 1 0 → ¬ W m 507 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → False :=
  fun a0 a1 a2 a3 => b8 (t := 1) (drops (r := 507) (i := 0) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c169 : W m 507 1 1 → ¬ W m 507 2 1 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b9 (t := 1) (drops (r := 507) (i := 1) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c170 : ¬ W m 507 1 2 → W m 507 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b10 (t := 1) (rises (r := 507) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c171 : E m 2 0 1 → ¬ W m 507 3 0 → W m 507 2 0 → W m 507 2 1 → False :=
  fun a0 a1 a2 a3 => G2 507 2 0 1 lt01 lt19 a0 a1 a2 a3

theorem c172 : E m 2 1 2 → W m 507 3 1 → ¬ W m 507 2 2 → False :=
  fun a0 a1 a2 => G1 507 2 1 2 lt12 lt29 a0 a1 a2

theorem c173 : ¬ W m 507 2 1 → W m 507 3 1 → ¬ E m 2 0 1 → False :=
  fun a0 a1 a2 => b11 (t := 2) (rises (r := 507) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c174 : ¬ W m 507 2 2 → W m 507 3 2 → ¬ E m 2 0 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 a3 => b10 (t := 2) (rises (r := 507) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c175 : E m 3 1 2 → ¬ W m 507 3 1 → False :=
  fun a0 a1 => G0 507 3 1 2 lt12 lt29 a0 (f5 h) a1

theorem c176 : E m 3 1 2 → ¬ W m 507 3 2 → False :=
  fun a0 a1 => G1 507 3 1 2 lt12 lt29 a0 (f5 h) a1

theorem c177 : W m 507 3 0 → ¬ E m 3 0 1 → ¬ E m 3 0 2 → False :=
  fun a0 a1 a2 => b8 (t := 3) (drops (r := 507) (i := 0) (b := 2) (by decide) (by decide) a0 (f6 h)) a1 a2

theorem c178 : E m 0 0 1 → ¬ W m 337 1 1 → False :=
  fun a0 a1 => G3 337 0 0 1 lt01 lt19 a0 a1 rfl

theorem c179 : E m 0 0 2 → ¬ W m 337 1 2 → False :=
  fun a0 a1 => G3 337 0 0 2 lt02 lt29 a0 a1 rfl

theorem c180 : E m 0 0 4 → ¬ W m 337 1 0 → False :=
  fun a0 a1 => G2 337 0 0 4 lt04 lt49 a0 a1 rfl rfl

theorem c181 : E m 0 0 6 → ¬ W m 337 1 0 → False :=
  fun a0 a1 => G2 337 0 0 6 lt06 lt69 a0 a1 rfl rfl

theorem c182 : E m 0 1 4 → ¬ W m 337 1 4 → False :=
  fun a0 a1 => G4 337 0 1 4 lt14 lt49 a0 a1 rfl

theorem c183 : E m 0 3 4 → ¬ W m 337 1 4 → False :=
  fun a0 a1 => G4 337 0 3 4 lt34 lt49 a0 a1 rfl

theorem c184 : E m 1 0 1 → ¬ W m 337 2 1 → W m 337 1 0 → False :=
  fun a0 a1 a2 => G3 337 1 0 1 lt01 lt19 a0 a1 a2

theorem c185 : E m 1 0 2 → ¬ W m 337 2 2 → W m 337 1 0 → False :=
  fun a0 a1 a2 => G3 337 1 0 2 lt02 lt29 a0 a1 a2

theorem c186 : E m 1 0 3 → ¬ W m 337 2 3 → W m 337 1 0 → False :=
  fun a0 a1 a2 => G3 337 1 0 3 lt03 lt39 a0 a1 a2

theorem c187 : E m 1 1 2 → ¬ W m 337 2 2 → W m 337 1 1 → False :=
  fun a0 a1 a2 => G3 337 1 1 2 lt12 lt29 a0 a1 a2

theorem c188 : E m 1 1 2 → ¬ W m 337 2 2 → W m 337 1 2 → False :=
  fun a0 a1 a2 => G4 337 1 1 2 lt12 lt29 a0 a1 a2

theorem c189 : E m 1 2 3 → ¬ W m 337 2 3 → W m 337 1 2 → False :=
  fun a0 a1 a2 => G3 337 1 2 3 lt23 lt39 a0 a1 a2

theorem c190 : E m 1 2 4 → ¬ W m 337 2 2 → W m 337 1 2 → W m 337 1 4 → False :=
  fun a0 a1 a2 a3 => G2 337 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c191 : E m 2 1 2 → ¬ W m 337 3 2 → W m 337 2 1 → False :=
  fun a0 a1 a2 => G3 337 2 1 2 lt12 lt29 a0 a1 a2

theorem c192 : E m 2 1 2 → ¬ W m 337 3 2 → W m 337 2 2 → False :=
  fun a0 a1 a2 => G4 337 2 1 2 lt12 lt29 a0 a1 a2

theorem c193 : E m 2 1 3 → ¬ W m 337 3 3 → W m 337 2 1 → False :=
  fun a0 a1 a2 => G3 337 2 1 3 lt13 lt39 a0 a1 a2

theorem c194 : E m 2 1 3 → ¬ W m 337 3 3 → W m 337 2 3 → False :=
  fun a0 a1 a2 => G4 337 2 1 3 lt13 lt39 a0 a1 a2

theorem c195 : E m 2 2 3 → ¬ W m 337 3 3 → W m 337 2 2 → False :=
  fun a0 a1 a2 => G3 337 2 2 3 lt23 lt39 a0 a1 a2

theorem c196 : E m 2 2 3 → ¬ W m 337 3 3 → W m 337 2 3 → False :=
  fun a0 a1 a2 => G4 337 2 2 3 lt23 lt39 a0 a1 a2

theorem c197 : E m 3 2 3 → W m 337 3 2 → False :=
  fun a0 a1 => G3 337 3 2 3 lt23 lt39 a0 (f7 h) a1

theorem c198 : E m 3 3 4 → W m 337 3 3 → False :=
  fun a0 a1 => G3 337 3 3 4 lt34 lt49 a0 (f8 h) a1

theorem c199 : E m 0 2 4 → ¬ W m 212 1 2 → False :=
  fun a0 a1 => G2 212 0 2 4 lt24 lt49 a0 a1 rfl rfl

theorem c200 : E m 0 3 4 → ¬ W m 212 1 4 → False :=
  fun a0 a1 => G4 212 0 3 4 lt34 lt49 a0 a1 rfl

theorem c201 : ¬ W m 212 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → ¬ E m 0 2 7 → ¬ E m 0 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b12 (t := 0) (drops (r := 212) (i := 2) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5 a6

theorem c202 : E m 1 2 3 → ¬ W m 212 2 3 → W m 212 1 2 → False :=
  fun a0 a1 a2 => G3 212 1 2 3 lt23 lt39 a0 a1 a2

theorem c203 : E m 1 2 4 → ¬ W m 212 2 2 → W m 212 1 2 → W m 212 1 4 → False :=
  fun a0 a1 a2 a3 => G2 212 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c204 : W m 212 1 2 → ¬ W m 212 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → ¬ E m 1 2 7 → ¬ E m 1 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b12 (t := 1) (drops (r := 212) (i := 2) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c205 : E m 2 2 3 → ¬ W m 212 3 3 → W m 212 2 2 → False :=
  fun a0 a1 a2 => G3 212 2 2 3 lt23 lt39 a0 a1 a2

theorem c206 : E m 2 2 3 → ¬ W m 212 3 3 → W m 212 2 3 → False :=
  fun a0 a1 a2 => G4 212 2 2 3 lt23 lt39 a0 a1 a2

theorem c207 : E m 3 3 4 → W m 212 3 3 → False :=
  fun a0 a1 => G3 212 3 3 4 lt34 lt49 a0 (f9 h) a1

theorem c208 : E m 0 0 1 → W m 505 1 0 → False :=
  fun a0 a1 => G1 505 0 0 1 lt01 lt19 a0 a1 bitZero

theorem c209 : E m 0 0 1 → ¬ W m 505 1 1 → False :=
  fun a0 a1 => G3 505 0 0 1 lt01 lt19 a0 a1 rfl

theorem c210 : E m 0 0 2 → W m 505 1 0 → False :=
  fun a0 a1 => G1 505 0 0 2 lt02 lt29 a0 a1 bitZero

theorem c211 : E m 0 0 2 → ¬ W m 505 1 2 → False :=
  fun a0 a1 => G3 505 0 0 2 lt02 lt29 a0 a1 rfl

theorem c212 : E m 0 1 2 → W m 505 1 1 → False :=
  fun a0 a1 => G0 505 0 1 2 lt12 lt29 a0 a1 bitZero

theorem c213 : E m 0 1 2 → W m 505 1 2 → False :=
  fun a0 a1 => G5 505 0 1 2 lt12 lt29 a0 a1 bitZero bitZero

theorem c214 : ¬ W m 505 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → False :=
  fun a0 a1 a2 => b8 (t := 0) (drops (r := 505) (i := 0) (b := 2) (by decide) (by decide) rfl a0) a1 a2

theorem c215 : W m 505 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b11 (t := 0) (rises (r := 505) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c216 : W m 505 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b10 (t := 0) (rises (r := 505) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c217 : E m 1 0 1 → W m 505 2 0 → ¬ W m 505 1 1 → False :=
  fun a0 a1 a2 => G1 505 1 0 1 lt01 lt19 a0 a1 a2

theorem c218 : E m 1 0 1 → ¬ W m 505 2 1 → W m 505 1 0 → False :=
  fun a0 a1 a2 => G3 505 1 0 1 lt01 lt19 a0 a1 a2

theorem c219 : E m 1 1 2 → W m 505 2 2 → ¬ W m 505 1 1 → ¬ W m 505 1 2 → False :=
  fun a0 a1 a2 a3 => G5 505 1 1 2 lt12 lt29 a0 a1 a2 a3

theorem c220 : W m 505 1 0 → ¬ W m 505 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → False :=
  fun a0 a1 a2 a3 => b8 (t := 1) (drops (r := 505) (i := 0) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c221 : ¬ W m 505 1 0 → W m 505 2 0 → False :=
  fun a0 a1 => b13 (t := 1) (rises (r := 505) (i := 0) (b := 0) (by decide) (by decide) a0 a1)

theorem c222 : W m 505 1 1 → ¬ W m 505 2 1 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b9 (t := 1) (drops (r := 505) (i := 1) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c223 : ¬ W m 505 1 1 → W m 505 2 1 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b11 (t := 1) (rises (r := 505) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c224 : W m 505 1 2 → ¬ W m 505 2 2 → False :=
  fun a0 a1 => b14 (t := 1) (drops (r := 505) (i := 2) (b := 2) (by decide) (by decide) a0 a1)

theorem c225 : ¬ W m 505 1 2 → W m 505 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b10 (t := 1) (rises (r := 505) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c226 : E m 2 0 1 → ¬ W m 505 3 1 → W m 505 2 0 → False :=
  fun a0 a1 a2 => G3 505 2 0 1 lt01 lt19 a0 a1 a2

theorem c227 : E m 2 1 2 → W m 505 3 1 → ¬ W m 505 2 2 → False :=
  fun a0 a1 a2 => G1 505 2 1 2 lt12 lt29 a0 a1 a2

theorem c228 : E m 2 1 2 → W m 505 3 2 → ¬ W m 505 2 1 → ¬ W m 505 2 2 → False :=
  fun a0 a1 a2 a3 => G5 505 2 1 2 lt12 lt29 a0 a1 a2 a3

theorem c229 : W m 505 2 0 → ¬ W m 505 3 0 → ¬ E m 2 0 1 → ¬ E m 2 0 2 → False :=
  fun a0 a1 a2 a3 => b8 (t := 2) (drops (r := 505) (i := 0) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c230 : ¬ W m 505 2 0 → W m 505 3 0 → False :=
  fun a0 a1 => b13 (t := 2) (rises (r := 505) (i := 0) (b := 0) (by decide) (by decide) a0 a1)

theorem c231 : W m 505 2 1 → ¬ W m 505 3 1 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b9 (t := 2) (drops (r := 505) (i := 1) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c232 : W m 505 2 2 → ¬ W m 505 3 2 → False :=
  fun a0 a1 => b14 (t := 2) (drops (r := 505) (i := 2) (b := 2) (by decide) (by decide) a0 a1)

theorem c233 : ¬ W m 505 2 2 → W m 505 3 2 → ¬ E m 2 0 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 a3 => b10 (t := 2) (rises (r := 505) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c234 : E m 3 0 1 → W m 505 3 0 → False :=
  fun a0 a1 => G3 505 3 0 1 lt01 lt19 a0 (f10 h) a1

theorem c235 : E m 3 0 2 → W m 505 3 0 → W m 505 3 2 → False :=
  fun a0 a1 a2 => G2 505 3 0 2 lt02 lt29 a0 (f11 h) a1 a2

theorem c236 : E m 3 0 2 → ¬ W m 505 3 0 → ¬ W m 505 3 2 → False :=
  fun a0 a1 a2 => G5 505 3 0 2 lt02 lt29 a0 (f12 h) a1 a2

theorem c237 : E m 3 1 2 → W m 505 3 1 → W m 505 3 2 → False :=
  fun a0 a1 a2 => G2 505 3 1 2 lt12 lt29 a0 (f10 h) a1 a2

theorem c238 : W m 505 3 0 → ¬ E m 3 0 1 → ¬ E m 3 0 2 → False :=
  fun a0 a1 a2 => b8 (t := 3) (drops (r := 505) (i := 0) (b := 2) (by decide) (by decide) a0 (f11 h)) a1 a2

theorem c239 : W m 505 3 1 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b9 (t := 3) (drops (r := 505) (i := 1) (b := 2) (by decide) (by decide) a0 (f10 h)) a1

theorem c240 : ¬ W m 505 3 2 → ¬ E m 3 0 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 a2 => b10 (t := 3) (rises (r := 505) (i := 2) (b := 0) (by decide) (by decide) a0 (f12 h)) a1 a2

theorem c241 : E m 0 1 2 → W m 491 1 1 → False :=
  fun a0 a1 => G1 491 0 1 2 lt12 lt29 a0 a1 bitZero

theorem c242 : W m 491 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b15 (t := 0) (rises (r := 491) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c243 : E m 1 3 4 → W m 491 2 3 → ¬ W m 491 1 4 → False :=
  fun a0 a1 a2 => G1 491 1 3 4 lt34 lt49 a0 a1 a2

theorem c244 : ¬ W m 491 1 1 → W m 491 2 1 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b11 (t := 1) (rises (r := 491) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c245 : E m 2 1 3 → W m 491 3 3 → ¬ W m 491 2 1 → ¬ W m 491 2 3 → False :=
  fun a0 a1 a2 a3 => G5 491 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c246 : E m 3 2 3 → ¬ W m 491 3 3 → False :=
  fun a0 a1 => G1 491 3 2 3 lt23 lt39 a0 (f13 h) a1

theorem c247 : E m 0 0 1 → ¬ W m 449 1 1 → False :=
  fun a0 a1 => G3 449 0 0 1 lt01 lt19 a0 a1 rfl

theorem c248 : E m 0 0 2 → ¬ W m 449 1 2 → False :=
  fun a0 a1 => G3 449 0 0 2 lt02 lt29 a0 a1 rfl

theorem c249 : ¬ W m 449 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → ¬ E m 0 0 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b16 (t := 0) (drops (r := 449) (i := 0) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c250 : E m 1 0 1 → ¬ W m 449 2 1 → W m 449 1 0 → False :=
  fun a0 a1 a2 => G3 449 1 0 1 lt01 lt19 a0 a1 a2

theorem c251 : E m 1 0 2 → ¬ W m 449 2 2 → W m 449 1 0 → False :=
  fun a0 a1 a2 => G3 449 1 0 2 lt02 lt29 a0 a1 a2

theorem c252 : E m 1 1 2 → ¬ W m 449 2 2 → W m 449 1 1 → False :=
  fun a0 a1 a2 => G3 449 1 1 2 lt12 lt29 a0 a1 a2

theorem c253 : E m 1 1 2 → ¬ W m 449 2 2 → W m 449 1 2 → False :=
  fun a0 a1 a2 => G4 449 1 1 2 lt12 lt29 a0 a1 a2

theorem c254 : E m 1 2 3 → ¬ W m 449 2 3 → W m 449 1 2 → False :=
  fun a0 a1 a2 => G3 449 1 2 3 lt23 lt39 a0 a1 a2

theorem c255 : W m 449 1 2 → ¬ W m 449 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b17 (t := 1) (drops (r := 449) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c256 : E m 2 1 2 → ¬ W m 449 3 2 → W m 449 2 1 → False :=
  fun a0 a1 a2 => G3 449 2 1 2 lt12 lt29 a0 a1 a2

theorem c257 : E m 2 1 2 → ¬ W m 449 3 2 → W m 449 2 2 → False :=
  fun a0 a1 a2 => G4 449 2 1 2 lt12 lt29 a0 a1 a2

theorem c258 : E m 2 2 3 → ¬ W m 449 3 3 → W m 449 2 2 → False :=
  fun a0 a1 a2 => G3 449 2 2 3 lt23 lt39 a0 a1 a2

theorem c259 : E m 2 2 4 → ¬ W m 449 3 4 → W m 449 2 2 → False :=
  fun a0 a1 a2 => G3 449 2 2 4 lt24 lt49 a0 a1 a2

theorem c260 : E m 2 3 4 → ¬ W m 449 3 4 → W m 449 2 3 → False :=
  fun a0 a1 a2 => G3 449 2 3 4 lt34 lt49 a0 a1 a2

theorem c261 : E m 3 2 3 → W m 449 3 2 → False :=
  fun a0 a1 => G3 449 3 2 3 lt23 lt39 a0 (f14 h) a1

theorem c262 : E m 3 3 4 → W m 449 3 3 → False :=
  fun a0 a1 => G3 449 3 3 4 lt34 lt49 a0 (f15 h) a1

theorem c263 : W m 449 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b18 (t := 3) (drops (r := 449) (i := 3) (b := 5) (by decide) (by decide) a0 (f14 h)) a1 a2

theorem c264 : W m 449 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b19 (t := 3) (drops (r := 449) (i := 4) (b := 5) (by decide) (by decide) a0 (f15 h)) a1

theorem c265 : E m 0 0 1 → ¬ W m 297 1 1 → False :=
  fun a0 a1 => G3 297 0 0 1 lt01 lt19 a0 a1 rfl

theorem c266 : E m 0 0 2 → ¬ W m 297 1 2 → False :=
  fun a0 a1 => G3 297 0 0 2 lt02 lt29 a0 a1 rfl

theorem c267 : E m 0 0 3 → ¬ W m 297 1 0 → False :=
  fun a0 a1 => G2 297 0 0 3 lt03 lt39 a0 a1 rfl rfl

theorem c268 : E m 0 0 5 → ¬ W m 297 1 0 → False :=
  fun a0 a1 => G2 297 0 0 5 lt05 lt59 a0 a1 rfl rfl

theorem c269 : E m 0 1 3 → ¬ W m 297 1 3 → False :=
  fun a0 a1 => G4 297 0 1 3 lt13 lt39 a0 a1 rfl

theorem c270 : E m 0 2 3 → ¬ W m 297 1 3 → False :=
  fun a0 a1 => G4 297 0 2 3 lt23 lt39 a0 a1 rfl

theorem c271 : E m 1 0 1 → ¬ W m 297 2 1 → W m 297 1 0 → False :=
  fun a0 a1 a2 => G3 297 1 0 1 lt01 lt19 a0 a1 a2

theorem c272 : E m 1 0 3 → ¬ W m 297 2 3 → W m 297 1 3 → False :=
  fun a0 a1 a2 => G4 297 1 0 3 lt03 lt39 a0 a1 a2

theorem c273 : E m 1 1 3 → ¬ W m 297 2 1 → W m 297 1 1 → W m 297 1 3 → False :=
  fun a0 a1 a2 a3 => G2 297 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c274 : E m 1 2 3 → ¬ W m 297 2 2 → W m 297 1 2 → W m 297 1 3 → False :=
  fun a0 a1 a2 a3 => G2 297 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c275 : E m 2 1 2 → ¬ W m 297 3 2 → W m 297 2 1 → False :=
  fun a0 a1 a2 => G3 297 2 1 2 lt12 lt29 a0 a1 a2

theorem c276 : E m 2 1 3 → ¬ W m 297 3 3 → W m 297 2 1 → False :=
  fun a0 a1 a2 => G3 297 2 1 3 lt13 lt39 a0 a1 a2

theorem c277 : E m 2 1 4 → ¬ W m 297 3 4 → W m 297 2 1 → False :=
  fun a0 a1 a2 => G3 297 2 1 4 lt14 lt49 a0 a1 a2

theorem c278 : E m 2 2 3 → ¬ W m 297 3 3 → W m 297 2 3 → False :=
  fun a0 a1 a2 => G4 297 2 2 3 lt23 lt39 a0 a1 a2

theorem c279 : E m 2 2 4 → ¬ W m 297 3 4 → W m 297 2 2 → False :=
  fun a0 a1 a2 => G3 297 2 2 4 lt24 lt49 a0 a1 a2

theorem c280 : W m 297 2 2 → ¬ W m 297 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → ¬ E m 2 2 7 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b20 (t := 2) (drops (r := 297) (i := 2) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c281 : E m 3 2 4 → W m 297 3 2 → False :=
  fun a0 a1 => G3 297 3 2 4 lt24 lt49 a0 (f16 h) a1

theorem c282 : E m 3 3 4 → W m 297 3 3 → False :=
  fun a0 a1 => G3 297 3 3 4 lt34 lt49 a0 (f16 h) a1

theorem c283 : E m 3 3 4 → W m 297 3 4 → False :=
  fun a0 a1 => G4 297 3 3 4 lt34 lt49 a0 (f16 h) a1

theorem c284 : W m 495 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b15 (t := 0) (rises (r := 495) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c285 : E m 1 1 4 → W m 495 2 1 → ¬ W m 495 1 4 → False :=
  fun a0 a1 a2 => G1 495 1 1 4 lt14 lt49 a0 a1 a2

theorem c286 : E m 1 2 4 → W m 495 2 2 → ¬ W m 495 1 4 → False :=
  fun a0 a1 a2 => G1 495 1 2 4 lt24 lt49 a0 a1 a2

theorem c287 : E m 2 2 3 → W m 495 3 2 → ¬ W m 495 2 2 → False :=
  fun a0 a1 a2 => G0 495 2 2 3 lt23 lt39 a0 a1 a2

theorem c288 : ¬ W m 495 2 1 → W m 495 3 1 → ¬ E m 2 0 1 → False :=
  fun a0 a1 a2 => b11 (t := 2) (rises (r := 495) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c289 : E m 3 1 2 → ¬ W m 495 3 1 → False :=
  fun a0 a1 => G0 495 3 1 2 lt12 lt29 a0 (f17 h) a1

theorem c290 : E m 3 1 2 → ¬ W m 495 3 2 → False :=
  fun a0 a1 => G1 495 3 1 2 lt12 lt29 a0 (f17 h) a1

theorem c291 : E m 0 2 3 → W m 503 1 2 → False :=
  fun a0 a1 => G1 503 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c292 : W m 503 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b21 (t := 0) (rises (r := 503) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c293 : E m 1 2 3 → W m 503 2 2 → ¬ W m 503 1 2 → False :=
  fun a0 a1 a2 => G0 503 1 2 3 lt23 lt39 a0 a1 a2

theorem c294 : E m 1 2 3 → W m 503 2 2 → ¬ W m 503 1 3 → False :=
  fun a0 a1 a2 => G1 503 1 2 3 lt23 lt39 a0 a1 a2

theorem c295 : ¬ W m 503 2 2 → W m 503 3 2 → ¬ E m 2 0 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 a3 => b10 (t := 2) (rises (r := 503) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c296 : E m 3 1 2 → ¬ W m 503 3 2 → False :=
  fun a0 a1 => G1 503 3 1 2 lt12 lt29 a0 (f18 h) a1

theorem c297 : E m 0 0 1 → W m 497 1 0 → False :=
  fun a0 a1 => G1 497 0 0 1 lt01 lt19 a0 a1 bitZero

theorem c298 : E m 0 0 1 → ¬ W m 497 1 1 → False :=
  fun a0 a1 => G3 497 0 0 1 lt01 lt19 a0 a1 rfl

theorem c299 : E m 0 0 2 → W m 497 1 0 → False :=
  fun a0 a1 => G1 497 0 0 2 lt02 lt29 a0 a1 bitZero

theorem c300 : E m 0 0 2 → ¬ W m 497 1 2 → False :=
  fun a0 a1 => G3 497 0 0 2 lt02 lt29 a0 a1 rfl

theorem c301 : E m 0 0 3 → W m 497 1 0 → False :=
  fun a0 a1 => G1 497 0 0 3 lt03 lt39 a0 a1 bitZero

theorem c302 : E m 0 1 2 → W m 497 1 1 → False :=
  fun a0 a1 => G0 497 0 1 2 lt12 lt29 a0 a1 bitZero

theorem c303 : E m 0 1 2 → W m 497 1 2 → False :=
  fun a0 a1 => G5 497 0 1 2 lt12 lt29 a0 a1 bitZero bitZero

theorem c304 : E m 0 2 3 → W m 497 1 3 → False :=
  fun a0 a1 => G5 497 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c305 : ¬ W m 497 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → False :=
  fun a0 a1 a2 a3 => b22 (t := 0) (drops (r := 497) (i := 0) (b := 3) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c306 : W m 497 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b11 (t := 0) (rises (r := 497) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c307 : W m 497 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b10 (t := 0) (rises (r := 497) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c308 : W m 497 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b21 (t := 0) (rises (r := 497) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c309 : E m 1 0 1 → W m 497 2 0 → ¬ W m 497 1 1 → False :=
  fun a0 a1 a2 => G1 497 1 0 1 lt01 lt19 a0 a1 a2

theorem c310 : E m 1 0 1 → ¬ W m 497 2 1 → W m 497 1 0 → False :=
  fun a0 a1 a2 => G3 497 1 0 1 lt01 lt19 a0 a1 a2

theorem c311 : E m 1 0 2 → ¬ W m 497 2 2 → W m 497 1 0 → False :=
  fun a0 a1 a2 => G3 497 1 0 2 lt02 lt29 a0 a1 a2

theorem c312 : E m 1 1 2 → ¬ W m 497 2 2 → W m 497 1 2 → False :=
  fun a0 a1 a2 => G4 497 1 1 2 lt12 lt29 a0 a1 a2

theorem c313 : E m 1 1 2 → W m 497 2 2 → ¬ W m 497 1 1 → ¬ W m 497 1 2 → False :=
  fun a0 a1 a2 a3 => G5 497 1 1 2 lt12 lt29 a0 a1 a2 a3

theorem c314 : E m 1 1 3 → ¬ W m 497 2 3 → W m 497 1 1 → False :=
  fun a0 a1 a2 => G3 497 1 1 3 lt13 lt39 a0 a1 a2

theorem c315 : E m 1 1 3 → W m 497 2 3 → ¬ W m 497 1 1 → ¬ W m 497 1 3 → False :=
  fun a0 a1 a2 a3 => G5 497 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c316 : E m 1 2 3 → W m 497 2 3 → ¬ W m 497 1 2 → ¬ W m 497 1 3 → False :=
  fun a0 a1 a2 a3 => G5 497 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c317 : W m 497 1 0 → ¬ W m 497 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → ¬ E m 1 0 3 → False :=
  fun a0 a1 a2 a3 a4 => b22 (t := 1) (drops (r := 497) (i := 0) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c318 : ¬ W m 497 1 0 → W m 497 2 0 → False :=
  fun a0 a1 => b13 (t := 1) (rises (r := 497) (i := 0) (b := 0) (by decide) (by decide) a0 a1)

theorem c319 : W m 497 1 1 → ¬ W m 497 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → False :=
  fun a0 a1 a2 a3 => b23 (t := 1) (drops (r := 497) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c320 : W m 497 1 2 → ¬ W m 497 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b24 (t := 1) (drops (r := 497) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c321 : ¬ W m 497 1 2 → W m 497 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b10 (t := 1) (rises (r := 497) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c322 : ¬ W m 497 1 3 → W m 497 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b21 (t := 1) (rises (r := 497) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c323 : E m 2 0 1 → ¬ W m 497 3 1 → W m 497 2 0 → False :=
  fun a0 a1 a2 => G3 497 2 0 1 lt01 lt19 a0 a1 a2

theorem c324 : E m 2 0 1 → ¬ W m 497 3 1 → W m 497 2 1 → False :=
  fun a0 a1 a2 => G4 497 2 0 1 lt01 lt19 a0 a1 a2

theorem c325 : E m 2 1 2 → ¬ W m 497 3 2 → W m 497 2 1 → False :=
  fun a0 a1 a2 => G3 497 2 1 2 lt12 lt29 a0 a1 a2

theorem c326 : E m 2 1 2 → ¬ W m 497 3 2 → W m 497 2 2 → False :=
  fun a0 a1 a2 => G4 497 2 1 2 lt12 lt29 a0 a1 a2

theorem c327 : E m 2 2 3 → W m 497 3 2 → ¬ W m 497 2 3 → False :=
  fun a0 a1 a2 => G1 497 2 2 3 lt23 lt39 a0 a1 a2

theorem c328 : E m 2 2 3 → W m 497 3 3 → ¬ W m 497 2 2 → ¬ W m 497 2 3 → False :=
  fun a0 a1 a2 a3 => G5 497 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c329 : W m 497 2 1 → ¬ W m 497 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → False :=
  fun a0 a1 a2 a3 => b23 (t := 2) (drops (r := 497) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c330 : W m 497 2 2 → ¬ W m 497 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b24 (t := 2) (drops (r := 497) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c331 : ¬ W m 497 2 2 → W m 497 3 2 → ¬ E m 2 0 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 a3 => b10 (t := 2) (rises (r := 497) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c332 : W m 497 2 3 → ¬ W m 497 3 3 → False :=
  fun a0 a1 => b25 (t := 2) (drops (r := 497) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c333 : ¬ W m 497 2 3 → W m 497 3 3 → ¬ E m 2 0 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b21 (t := 2) (rises (r := 497) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c334 : E m 3 1 2 → W m 497 3 1 → False :=
  fun a0 a1 => G3 497 3 1 2 lt12 lt29 a0 (f19 h) a1

theorem c335 : E m 3 2 3 → W m 497 3 2 → W m 497 3 3 → False :=
  fun a0 a1 a2 => G2 497 3 2 3 lt23 lt39 a0 (f19 h) a1 a2

theorem c336 : W m 497 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b24 (t := 3) (drops (r := 497) (i := 2) (b := 3) (by decide) (by decide) a0 (f19 h)) a1

theorem c337 : ¬ W m 497 3 3 → ¬ E m 3 0 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 a3 => b21 (t := 3) (rises (r := 497) (i := 3) (b := 0) (by decide) (by decide) a0 (f20 h)) a1 a2 a3

theorem c338 : ¬ W m 509 1 0 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b26 (t := 0) (drops (r := 509) (i := 0) (b := 1) (by decide) (by decide) rfl a0) a1

theorem c339 : W m 509 1 0 → ¬ W m 509 2 0 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b26 (t := 1) (drops (r := 509) (i := 0) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c340 : W m 509 2 0 → ¬ W m 509 3 0 → ¬ E m 2 0 1 → False :=
  fun a0 a1 a2 => b26 (t := 2) (drops (r := 509) (i := 0) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c341 : W m 509 3 0 → ¬ E m 3 0 1 → False :=
  fun a0 a1 => b26 (t := 3) (drops (r := 509) (i := 0) (b := 1) (by decide) (by decide) a0 (f21 h)) a1

theorem c342 : ¬ W m 488 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b4 (t := 0) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c343 : W m 488 1 3 → ¬ W m 488 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b4 (t := 1) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c344 : W m 488 2 3 → ¬ W m 488 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b4 (t := 2) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c345 : W m 488 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b4 (t := 3) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 (f22 h)) a1

theorem c346 : E m 0 1 2 → ¬ W m 498 1 2 → False :=
  fun a0 a1 => G3 498 0 1 2 lt12 lt29 a0 a1 rfl

theorem c347 : E m 0 2 3 → W m 498 1 3 → False :=
  fun a0 a1 => G5 498 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c348 : ¬ W m 498 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → False :=
  fun a0 a1 a2 => b23 (t := 0) (drops (r := 498) (i := 1) (b := 3) (by decide) (by decide) rfl a0) a1 a2

theorem c349 : W m 498 1 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b1 (t := 0) (rises (r := 498) (i := 2) (b := 1) (by decide) (by decide) bitZero a0) a1

theorem c350 : W m 498 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b2 (t := 0) (rises (r := 498) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c351 : E m 1 1 2 → ¬ W m 498 2 2 → W m 498 1 1 → False :=
  fun a0 a1 a2 => G3 498 1 1 2 lt12 lt29 a0 a1 a2

theorem c352 : E m 1 2 3 → W m 498 2 3 → ¬ W m 498 1 2 → ¬ W m 498 1 3 → False :=
  fun a0 a1 a2 a3 => G5 498 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c353 : W m 498 1 1 → ¬ W m 498 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → False :=
  fun a0 a1 a2 a3 => b23 (t := 1) (drops (r := 498) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c354 : W m 498 1 2 → ¬ W m 498 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b24 (t := 1) (drops (r := 498) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c355 : E m 2 1 2 → ¬ W m 498 3 2 → W m 498 2 1 → False :=
  fun a0 a1 a2 => G3 498 2 1 2 lt12 lt29 a0 a1 a2

theorem c356 : E m 2 1 2 → ¬ W m 498 3 2 → W m 498 2 2 → False :=
  fun a0 a1 a2 => G4 498 2 1 2 lt12 lt29 a0 a1 a2

theorem c357 : W m 498 2 1 → ¬ W m 498 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → False :=
  fun a0 a1 a2 a3 => b23 (t := 2) (drops (r := 498) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c358 : W m 498 2 2 → ¬ W m 498 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b24 (t := 2) (drops (r := 498) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c359 : ¬ W m 498 2 3 → W m 498 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b2 (t := 2) (rises (r := 498) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c360 : E m 3 1 2 → W m 498 3 1 → False :=
  fun a0 a1 => G3 498 3 1 2 lt12 lt29 a0 (f23 h) a1

theorem c361 : E m 3 1 2 → W m 498 3 2 → False :=
  fun a0 a1 => G4 498 3 1 2 lt12 lt29 a0 (f23 h) a1

theorem c362 : W m 498 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b24 (t := 3) (drops (r := 498) (i := 2) (b := 3) (by decide) (by decide) a0 (f23 h)) a1

theorem c363 : ¬ W m 498 3 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 => b2 (t := 3) (rises (r := 498) (i := 3) (b := 1) (by decide) (by decide) a0 (f24 h)) a1 a2

theorem c364 : E m 0 4 5 → ¬ W m 244 1 4 → False :=
  fun a0 a1 => G2 244 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c365 : ¬ W m 244 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → ¬ E m 0 2 7 → ¬ E m 0 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b12 (t := 0) (drops (r := 244) (i := 2) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5 a6

theorem c366 : E m 1 2 4 → ¬ W m 244 2 2 → W m 244 1 2 → W m 244 1 4 → False :=
  fun a0 a1 a2 a3 => G2 244 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c367 : W m 244 2 2 → ¬ W m 244 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → ¬ E m 2 2 7 → ¬ E m 2 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b12 (t := 2) (drops (r := 244) (i := 2) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c368 : E m 3 2 3 → W m 244 3 2 → False :=
  fun a0 a1 => G3 244 3 2 3 lt23 lt39 a0 (f25 h) a1

theorem c369 : E m 0 0 1 → ¬ W m 369 1 1 → False :=
  fun a0 a1 => G3 369 0 0 1 lt01 lt19 a0 a1 rfl

theorem c370 : E m 0 0 2 → ¬ W m 369 1 2 → False :=
  fun a0 a1 => G3 369 0 0 2 lt02 lt29 a0 a1 rfl

theorem c371 : E m 0 4 5 → ¬ W m 369 1 4 → False :=
  fun a0 a1 => G2 369 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c372 : E m 1 1 4 → ¬ W m 369 2 1 → W m 369 1 1 → W m 369 1 4 → False :=
  fun a0 a1 a2 a3 => G2 369 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c373 : E m 1 2 4 → ¬ W m 369 2 2 → W m 369 1 2 → W m 369 1 4 → False :=
  fun a0 a1 a2 a3 => G2 369 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c374 : E m 2 1 2 → ¬ W m 369 3 2 → W m 369 2 1 → False :=
  fun a0 a1 a2 => G3 369 2 1 2 lt12 lt29 a0 a1 a2

theorem c375 : E m 2 1 2 → ¬ W m 369 3 2 → W m 369 2 2 → False :=
  fun a0 a1 a2 => G4 369 2 1 2 lt12 lt29 a0 a1 a2

theorem c376 : E m 3 2 3 → W m 369 3 2 → False :=
  fun a0 a1 => G3 369 3 2 3 lt23 lt39 a0 (f26 h) a1

theorem c377 : E m 0 1 6 → ¬ W m 230 1 1 → False :=
  fun a0 a1 => G2 230 0 1 6 lt16 lt69 a0 a1 rfl rfl

theorem c378 : E m 1 1 2 → ¬ W m 230 2 2 → W m 230 1 1 → False :=
  fun a0 a1 a2 => G3 230 1 1 2 lt12 lt29 a0 a1 a2

theorem c379 : W m 230 2 2 → ¬ W m 230 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → ¬ E m 2 2 7 → ¬ E m 2 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b12 (t := 2) (drops (r := 230) (i := 2) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c380 : E m 3 2 3 → W m 230 3 2 → False :=
  fun a0 a1 => G3 230 3 2 3 lt23 lt39 a0 (f27 h) a1

theorem c381 : E m 0 0 1 → ¬ W m 419 1 0 → False :=
  fun a0 a1 => G2 419 0 0 1 lt01 lt19 a0 a1 rfl rfl

theorem c382 : E m 0 0 1 → ¬ W m 419 1 1 → False :=
  fun a0 a1 => G3 419 0 0 1 lt01 lt19 a0 a1 rfl

theorem c383 : E m 0 1 2 → ¬ W m 419 1 2 → False :=
  fun a0 a1 => G3 419 0 1 2 lt12 lt29 a0 a1 rfl

theorem c384 : E m 0 1 5 → ¬ W m 419 1 1 → False :=
  fun a0 a1 => G2 419 0 1 5 lt15 lt59 a0 a1 rfl rfl

theorem c385 : E m 1 0 1 → ¬ W m 419 2 0 → W m 419 1 0 → W m 419 1 1 → False :=
  fun a0 a1 a2 a3 => G2 419 1 0 1 lt01 lt19 a0 a1 a2 a3

theorem c386 : E m 1 0 2 → ¬ W m 419 2 2 → W m 419 1 0 → False :=
  fun a0 a1 a2 => G3 419 1 0 2 lt02 lt29 a0 a1 a2

theorem c387 : E m 1 0 2 → ¬ W m 419 2 2 → W m 419 1 2 → False :=
  fun a0 a1 a2 => G4 419 1 0 2 lt02 lt29 a0 a1 a2

theorem c388 : E m 1 1 2 → ¬ W m 419 2 2 → W m 419 1 1 → False :=
  fun a0 a1 a2 => G3 419 1 1 2 lt12 lt29 a0 a1 a2

theorem c389 : E m 1 1 2 → ¬ W m 419 2 2 → W m 419 1 2 → False :=
  fun a0 a1 a2 => G4 419 1 1 2 lt12 lt29 a0 a1 a2

theorem c390 : E m 1 1 3 → ¬ W m 419 2 3 → W m 419 1 1 → False :=
  fun a0 a1 a2 => G3 419 1 1 3 lt13 lt39 a0 a1 a2

theorem c391 : E m 2 0 2 → ¬ W m 419 3 2 → W m 419 2 0 → False :=
  fun a0 a1 a2 => G3 419 2 0 2 lt02 lt29 a0 a1 a2

theorem c392 : E m 2 0 2 → ¬ W m 419 3 2 → W m 419 2 2 → False :=
  fun a0 a1 a2 => G4 419 2 0 2 lt02 lt29 a0 a1 a2

theorem c393 : E m 2 1 2 → ¬ W m 419 3 2 → W m 419 2 2 → False :=
  fun a0 a1 a2 => G4 419 2 1 2 lt12 lt29 a0 a1 a2

theorem c394 : E m 2 2 3 → ¬ W m 419 3 2 → W m 419 2 2 → W m 419 2 3 → False :=
  fun a0 a1 a2 a3 => G2 419 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c395 : E m 2 2 3 → ¬ W m 419 3 3 → W m 419 2 2 → False :=
  fun a0 a1 a2 => G3 419 2 2 3 lt23 lt39 a0 a1 a2

theorem c396 : E m 3 1 2 → W m 419 3 2 → False :=
  fun a0 a1 => G4 419 3 1 2 lt12 lt29 a0 (f28 h) a1

theorem c397 : E m 3 2 3 → W m 419 3 2 → False :=
  fun a0 a1 => G3 419 3 2 3 lt23 lt39 a0 (f29 h) a1

theorem c398 : E m 3 2 3 → W m 419 3 3 → False :=
  fun a0 a1 => G4 419 3 2 3 lt23 lt39 a0 (f29 h) a1

theorem c399 : E m 0 2 5 → ¬ W m 228 1 2 → False :=
  fun a0 a1 => G2 228 0 2 5 lt25 lt59 a0 a1 rfl rfl

theorem c400 : E m 0 5 6 → ¬ W m 228 1 5 → False :=
  fun a0 a1 => G2 228 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c401 : ¬ W m 228 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → ¬ E m 0 2 7 → ¬ E m 0 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b12 (t := 0) (drops (r := 228) (i := 2) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5 a6

theorem c402 : E m 1 2 5 → ¬ W m 228 2 2 → W m 228 1 2 → W m 228 1 5 → False :=
  fun a0 a1 a2 a3 => G2 228 1 2 5 lt25 lt59 a0 a1 a2 a3

theorem c403 : W m 228 1 2 → ¬ W m 228 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → ¬ E m 1 2 7 → ¬ E m 1 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b12 (t := 1) (drops (r := 228) (i := 2) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c404 : E m 2 2 3 → ¬ W m 228 3 3 → W m 228 2 2 → False :=
  fun a0 a1 a2 => G3 228 2 2 3 lt23 lt39 a0 a1 a2

theorem c405 : E m 3 3 4 → W m 228 3 3 → False :=
  fun a0 a1 => G3 228 3 3 4 lt34 lt49 a0 (f30 h) a1

theorem c406 : W m 502 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b2 (t := 0) (rises (r := 502) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c407 : E m 1 2 3 → W m 502 2 2 → ¬ W m 502 1 3 → False :=
  fun a0 a1 a2 => G1 502 1 2 3 lt23 lt39 a0 a1 a2

theorem c408 : ¬ W m 502 2 2 → W m 502 3 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b1 (t := 2) (rises (r := 502) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c409 : E m 3 2 3 → ¬ W m 502 3 2 → False :=
  fun a0 a1 => G0 502 3 2 3 lt23 lt39 a0 (f31 h) a1

theorem c410 : E m 0 1 2 → ¬ W m 226 1 2 → False :=
  fun a0 a1 => G3 226 0 1 2 lt12 lt29 a0 a1 rfl

theorem c411 : E m 1 1 2 → ¬ W m 226 2 2 → W m 226 1 2 → False :=
  fun a0 a1 a2 => G4 226 1 1 2 lt12 lt29 a0 a1 a2

theorem c412 : E m 1 2 3 → ¬ W m 226 2 3 → W m 226 1 2 → False :=
  fun a0 a1 a2 => G3 226 1 2 3 lt23 lt39 a0 a1 a2

theorem c413 : E m 1 2 4 → ¬ W m 226 2 4 → W m 226 1 2 → False :=
  fun a0 a1 a2 => G3 226 1 2 4 lt24 lt49 a0 a1 a2

theorem c414 : E m 2 1 3 → ¬ W m 226 3 3 → W m 226 2 3 → False :=
  fun a0 a1 a2 => G4 226 2 1 3 lt13 lt39 a0 a1 a2

theorem c415 : E m 2 1 4 → ¬ W m 226 3 4 → W m 226 2 4 → False :=
  fun a0 a1 a2 => G4 226 2 1 4 lt14 lt49 a0 a1 a2

theorem c416 : E m 2 2 3 → ¬ W m 226 3 3 → W m 226 2 2 → False :=
  fun a0 a1 a2 => G3 226 2 2 3 lt23 lt39 a0 a1 a2

theorem c417 : E m 3 3 4 → W m 226 3 3 → False :=
  fun a0 a1 => G3 226 3 3 4 lt34 lt49 a0 (f32 h) a1

theorem c418 : E m 3 3 4 → W m 226 3 4 → False :=
  fun a0 a1 => G4 226 3 3 4 lt34 lt49 a0 (f32 h) a1

theorem c419 : E m 0 0 1 → ¬ W m 385 1 1 → False :=
  fun a0 a1 => G3 385 0 0 1 lt01 lt19 a0 a1 rfl

theorem c420 : E m 0 0 2 → ¬ W m 385 1 2 → False :=
  fun a0 a1 => G3 385 0 0 2 lt02 lt29 a0 a1 rfl

theorem c421 : E m 0 0 3 → ¬ W m 385 1 3 → False :=
  fun a0 a1 => G3 385 0 0 3 lt03 lt39 a0 a1 rfl

theorem c422 : ¬ W m 385 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → ¬ E m 0 0 5 → ¬ E m 0 0 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b27 (t := 0) (drops (r := 385) (i := 0) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5 a6

theorem c423 : E m 1 0 1 → ¬ W m 385 2 1 → W m 385 1 0 → False :=
  fun a0 a1 a2 => G3 385 1 0 1 lt01 lt19 a0 a1 a2

theorem c424 : E m 1 1 2 → ¬ W m 385 2 2 → W m 385 1 1 → False :=
  fun a0 a1 a2 => G3 385 1 1 2 lt12 lt29 a0 a1 a2

theorem c425 : E m 1 1 2 → ¬ W m 385 2 2 → W m 385 1 2 → False :=
  fun a0 a1 a2 => G4 385 1 1 2 lt12 lt29 a0 a1 a2

theorem c426 : E m 1 2 3 → ¬ W m 385 2 3 → W m 385 1 2 → False :=
  fun a0 a1 a2 => G3 385 1 2 3 lt23 lt39 a0 a1 a2

theorem c427 : W m 385 1 3 → ¬ W m 385 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b28 (t := 1) (drops (r := 385) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c428 : E m 2 1 3 → ¬ W m 385 3 3 → W m 385 2 1 → False :=
  fun a0 a1 a2 => G3 385 2 1 3 lt13 lt39 a0 a1 a2

theorem c429 : E m 2 2 3 → ¬ W m 385 3 3 → W m 385 2 2 → False :=
  fun a0 a1 a2 => G3 385 2 2 3 lt23 lt39 a0 a1 a2

theorem c430 : E m 2 2 4 → ¬ W m 385 3 4 → W m 385 2 2 → False :=
  fun a0 a1 a2 => G3 385 2 2 4 lt24 lt49 a0 a1 a2

theorem c431 : E m 2 3 4 → ¬ W m 385 3 4 → W m 385 2 3 → False :=
  fun a0 a1 a2 => G3 385 2 3 4 lt34 lt49 a0 a1 a2

theorem c432 : E m 2 3 5 → ¬ W m 385 3 5 → W m 385 2 3 → False :=
  fun a0 a1 a2 => G3 385 2 3 5 lt35 lt59 a0 a1 a2

theorem c433 : E m 3 3 4 → W m 385 3 3 → False :=
  fun a0 a1 => G3 385 3 3 4 lt34 lt49 a0 (f33 h) a1

theorem c434 : E m 3 3 5 → W m 385 3 3 → False :=
  fun a0 a1 => G3 385 3 3 5 lt35 lt59 a0 (f34 h) a1

theorem c435 : E m 3 4 5 → W m 385 3 4 → False :=
  fun a0 a1 => G3 385 3 4 5 lt45 lt59 a0 (f34 h) a1

theorem c436 : W m 385 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b29 (t := 3) (drops (r := 385) (i := 5) (b := 6) (by decide) (by decide) a0 (f34 h)) a1

theorem c437 : E m 0 1 2 → ¬ W m 486 1 1 → False :=
  fun a0 a1 => G2 486 0 1 2 lt12 lt29 a0 a1 rfl rfl

theorem c438 : E m 0 1 2 → ¬ W m 486 1 2 → False :=
  fun a0 a1 => G3 486 0 1 2 lt12 lt29 a0 a1 rfl

theorem c439 : E m 0 2 3 → ¬ W m 486 1 3 → False :=
  fun a0 a1 => G3 486 0 2 3 lt23 lt39 a0 a1 rfl

theorem c440 : ¬ W m 486 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → False :=
  fun a0 a1 a2 a3 => b0 (t := 0) (drops (r := 486) (i := 1) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c441 : E m 1 1 3 → ¬ W m 486 2 1 → W m 486 1 1 → W m 486 1 3 → False :=
  fun a0 a1 a2 a3 => G2 486 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c442 : E m 1 1 3 → ¬ W m 486 2 3 → W m 486 1 1 → False :=
  fun a0 a1 a2 => G3 486 1 1 3 lt13 lt39 a0 a1 a2

theorem c443 : W m 486 1 1 → ¬ W m 486 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b0 (t := 1) (drops (r := 486) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c444 : W m 486 1 2 → ¬ W m 486 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b3 (t := 1) (drops (r := 486) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c445 : W m 486 1 3 → ¬ W m 486 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b4 (t := 1) (drops (r := 486) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c446 : E m 2 1 2 → ¬ W m 486 3 2 → W m 486 2 1 → False :=
  fun a0 a1 a2 => G3 486 2 1 2 lt12 lt29 a0 a1 a2

theorem c447 : E m 2 1 3 → ¬ W m 486 3 1 → W m 486 2 1 → W m 486 2 3 → False :=
  fun a0 a1 a2 a3 => G2 486 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c448 : E m 2 2 3 → ¬ W m 486 3 2 → W m 486 2 2 → W m 486 2 3 → False :=
  fun a0 a1 a2 a3 => G2 486 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c449 : W m 486 2 1 → ¬ W m 486 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → ¬ E m 2 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b0 (t := 2) (drops (r := 486) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c450 : E m 3 1 2 → W m 486 3 1 → False :=
  fun a0 a1 => G3 486 3 1 2 lt12 lt29 a0 (f35 h) a1

theorem c451 : W m 486 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → False :=
  fun a0 a1 a2 => b3 (t := 3) (drops (r := 486) (i := 2) (b := 4) (by decide) (by decide) a0 (f35 h)) a1 a2

theorem c452 : E m 0 0 2 → ¬ W m 417 1 2 → False :=
  fun a0 a1 => G3 417 0 0 2 lt02 lt29 a0 a1 rfl

theorem c453 : ¬ W m 417 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b29 (t := 0) (drops (r := 417) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c454 : E m 1 2 5 → ¬ W m 417 2 2 → W m 417 1 2 → W m 417 1 5 → False :=
  fun a0 a1 a2 a3 => G2 417 1 2 5 lt25 lt59 a0 a1 a2 a3

theorem c455 : E m 2 2 3 → ¬ W m 417 3 3 → W m 417 2 2 → False :=
  fun a0 a1 a2 => G3 417 2 2 3 lt23 lt39 a0 a1 a2

theorem c456 : E m 3 3 4 → W m 417 3 3 → False :=
  fun a0 a1 => G3 417 3 3 4 lt34 lt49 a0 (f36 h) a1

theorem c457 : ¬ W m 506 1 1 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b9 (t := 0) (drops (r := 506) (i := 1) (b := 2) (by decide) (by decide) rfl a0) a1

theorem c458 : W m 506 1 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b1 (t := 0) (rises (r := 506) (i := 2) (b := 1) (by decide) (by decide) bitZero a0) a1

theorem c459 : W m 506 1 1 → ¬ W m 506 2 1 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b9 (t := 1) (drops (r := 506) (i := 1) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c460 : ¬ W m 506 1 2 → W m 506 2 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b1 (t := 1) (rises (r := 506) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c461 : W m 506 2 1 → ¬ W m 506 3 1 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b9 (t := 2) (drops (r := 506) (i := 1) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c462 : ¬ W m 506 2 2 → W m 506 3 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b1 (t := 2) (rises (r := 506) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c463 : W m 506 3 1 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b9 (t := 3) (drops (r := 506) (i := 1) (b := 2) (by decide) (by decide) a0 (f37 h)) a1

theorem c464 : ¬ W m 506 3 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b1 (t := 3) (rises (r := 506) (i := 2) (b := 1) (by decide) (by decide) a0 (f38 h)) a1

theorem c465 : E m 0 1 3 → ¬ W m 246 1 3 → False :=
  fun a0 a1 => G3 246 0 1 3 lt13 lt39 a0 a1 rfl

theorem c466 : E m 0 2 4 → ¬ W m 246 1 2 → False :=
  fun a0 a1 => G2 246 0 2 4 lt24 lt49 a0 a1 rfl rfl

theorem c467 : E m 0 2 4 → ¬ W m 246 1 4 → False :=
  fun a0 a1 => G3 246 0 2 4 lt24 lt49 a0 a1 rfl

theorem c468 : E m 1 1 2 → ¬ W m 246 2 2 → W m 246 1 2 → False :=
  fun a0 a1 a2 => G4 246 1 1 2 lt12 lt29 a0 a1 a2

theorem c469 : E m 1 3 4 → ¬ W m 246 2 3 → W m 246 1 3 → W m 246 1 4 → False :=
  fun a0 a1 a2 a3 => G2 246 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c470 : E m 2 2 3 → ¬ W m 246 3 2 → W m 246 2 2 → W m 246 2 3 → False :=
  fun a0 a1 a2 a3 => G2 246 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c471 : E m 3 1 2 → W m 246 3 2 → False :=
  fun a0 a1 => G4 246 3 1 2 lt12 lt29 a0 (f39 h) a1

theorem c472 : E m 0 1 3 → ¬ W m 490 1 1 → False :=
  fun a0 a1 => G2 490 0 1 3 lt13 lt39 a0 a1 rfl rfl

theorem c473 : E m 0 2 3 → ¬ W m 490 1 3 → False :=
  fun a0 a1 => G4 490 0 2 3 lt23 lt39 a0 a1 rfl

theorem c474 : E m 0 3 4 → ¬ W m 490 1 4 → False :=
  fun a0 a1 => G3 490 0 3 4 lt34 lt49 a0 a1 rfl

theorem c475 : ¬ W m 490 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → False :=
  fun a0 a1 a2 a3 => b0 (t := 0) (drops (r := 490) (i := 1) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c476 : ¬ W m 490 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b4 (t := 0) (drops (r := 490) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c477 : E m 1 1 3 → ¬ W m 490 2 1 → W m 490 1 1 → W m 490 1 3 → False :=
  fun a0 a1 a2 a3 => G2 490 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c478 : E m 1 2 3 → ¬ W m 490 2 3 → W m 490 1 3 → False :=
  fun a0 a1 a2 => G4 490 1 2 3 lt23 lt39 a0 a1 a2

theorem c479 : W m 490 1 1 → ¬ W m 490 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b0 (t := 1) (drops (r := 490) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c480 : W m 490 1 4 → ¬ W m 490 2 4 → False :=
  fun a0 a1 => b30 (t := 1) (drops (r := 490) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c481 : E m 2 1 2 → ¬ W m 490 3 2 → W m 490 2 1 → False :=
  fun a0 a1 a2 => G3 490 2 1 2 lt12 lt29 a0 a1 a2

theorem c482 : E m 2 1 3 → ¬ W m 490 3 1 → W m 490 2 1 → W m 490 2 3 → False :=
  fun a0 a1 a2 a3 => G2 490 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c483 : E m 2 1 4 → ¬ W m 490 3 1 → W m 490 2 1 → W m 490 2 4 → False :=
  fun a0 a1 a2 a3 => G2 490 2 1 4 lt14 lt49 a0 a1 a2 a3

theorem c484 : W m 490 2 1 → ¬ W m 490 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → ¬ E m 2 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b0 (t := 2) (drops (r := 490) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c485 : E m 3 1 2 → W m 490 3 1 → False :=
  fun a0 a1 => G3 490 3 1 2 lt12 lt29 a0 (f40 h) a1

theorem c486 : W m 490 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → False :=
  fun a0 a1 a2 => b3 (t := 3) (drops (r := 490) (i := 2) (b := 4) (by decide) (by decide) a0 (f40 h)) a1 a2

theorem c487 : E m 0 1 2 → ¬ W m 499 1 2 → False :=
  fun a0 a1 => G3 499 0 1 2 lt12 lt29 a0 a1 rfl

theorem c488 : E m 0 2 3 → W m 499 1 3 → False :=
  fun a0 a1 => G5 499 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c489 : ¬ W m 499 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → False :=
  fun a0 a1 a2 a3 => b22 (t := 0) (drops (r := 499) (i := 0) (b := 3) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c490 : W m 499 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b10 (t := 0) (rises (r := 499) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c491 : W m 499 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b21 (t := 0) (rises (r := 499) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c492 : E m 1 0 2 → ¬ W m 499 2 0 → W m 499 1 0 → W m 499 1 2 → False :=
  fun a0 a1 a2 a3 => G2 499 1 0 2 lt02 lt29 a0 a1 a2 a3

theorem c493 : E m 1 1 3 → W m 499 2 1 → ¬ W m 499 1 3 → False :=
  fun a0 a1 a2 => G1 499 1 1 3 lt13 lt39 a0 a1 a2

theorem c494 : ¬ W m 499 1 2 → W m 499 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b10 (t := 1) (rises (r := 499) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c495 : E m 2 0 1 → ¬ W m 499 3 1 → W m 499 2 0 → False :=
  fun a0 a1 a2 => G3 499 2 0 1 lt01 lt19 a0 a1 a2

theorem c496 : E m 2 1 2 → W m 499 3 2 → ¬ W m 499 2 1 → ¬ W m 499 2 2 → False :=
  fun a0 a1 a2 a3 => G5 499 2 1 2 lt12 lt29 a0 a1 a2 a3

theorem c497 : E m 3 2 3 → ¬ W m 499 3 2 → False :=
  fun a0 a1 => G0 499 3 2 3 lt23 lt39 a0 (f41 h) a1

theorem c498 : W m 499 3 1 → ¬ E m 3 1 2 → ¬ E m 3 1 3 → False :=
  fun a0 a1 a2 => b23 (t := 3) (drops (r := 499) (i := 1) (b := 3) (by decide) (by decide) a0 (f42 h)) a1 a2

theorem c499 : E m 0 1 2 → ¬ W m 418 1 2 → False :=
  fun a0 a1 => G3 418 0 1 2 lt12 lt29 a0 a1 rfl

theorem c500 : ¬ W m 418 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b29 (t := 0) (drops (r := 418) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c501 : E m 1 2 5 → ¬ W m 418 2 2 → W m 418 1 2 → W m 418 1 5 → False :=
  fun a0 a1 a2 a3 => G2 418 1 2 5 lt25 lt59 a0 a1 a2 a3

theorem c502 : E m 2 2 3 → ¬ W m 418 3 3 → W m 418 2 2 → False :=
  fun a0 a1 a2 => G3 418 2 2 3 lt23 lt39 a0 a1 a2

theorem c503 : E m 3 3 4 → W m 418 3 3 → False :=
  fun a0 a1 => G3 418 3 3 4 lt34 lt49 a0 (f43 h) a1

theorem c504 : E m 0 0 1 → ¬ W m 489 1 1 → False :=
  fun a0 a1 => G3 489 0 0 1 lt01 lt19 a0 a1 rfl

theorem c505 : E m 0 0 2 → ¬ W m 489 1 2 → False :=
  fun a0 a1 => G3 489 0 0 2 lt02 lt29 a0 a1 rfl

theorem c506 : E m 0 1 2 → W m 489 1 2 → False :=
  fun a0 a1 => G5 489 0 1 2 lt12 lt29 a0 a1 bitZero bitZero

theorem c507 : E m 0 1 3 → ¬ W m 489 1 3 → False :=
  fun a0 a1 => G4 489 0 1 3 lt13 lt39 a0 a1 rfl

theorem c508 : E m 0 2 3 → ¬ W m 489 1 3 → False :=
  fun a0 a1 => G4 489 0 2 3 lt23 lt39 a0 a1 rfl

theorem c509 : ¬ W m 489 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → False :=
  fun a0 a1 a2 a3 a4 => b31 (t := 0) (drops (r := 489) (i := 0) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c510 : ¬ W m 489 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b4 (t := 0) (drops (r := 489) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c511 : W m 489 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b15 (t := 0) (rises (r := 489) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c512 : E m 1 0 2 → ¬ W m 489 2 2 → W m 489 1 0 → False :=
  fun a0 a1 a2 => G3 489 1 0 2 lt02 lt29 a0 a1 a2

theorem c513 : E m 1 1 3 → ¬ W m 489 2 1 → W m 489 1 1 → W m 489 1 3 → False :=
  fun a0 a1 a2 a3 => G2 489 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c514 : E m 1 2 3 → ¬ W m 489 2 2 → W m 489 1 2 → W m 489 1 3 → False :=
  fun a0 a1 a2 a3 => G2 489 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c515 : E m 1 3 4 → W m 489 2 3 → ¬ W m 489 1 4 → False :=
  fun a0 a1 a2 => G1 489 1 3 4 lt34 lt49 a0 a1 a2

theorem c516 : ¬ W m 489 1 2 → W m 489 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b10 (t := 1) (rises (r := 489) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c517 : W m 489 1 3 → ¬ W m 489 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b4 (t := 1) (drops (r := 489) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c518 : E m 2 1 2 → ¬ W m 489 3 2 → W m 489 2 1 → False :=
  fun a0 a1 a2 => G3 489 2 1 2 lt12 lt29 a0 a1 a2

theorem c519 : E m 2 2 3 → ¬ W m 489 3 2 → W m 489 2 2 → W m 489 2 3 → False :=
  fun a0 a1 a2 a3 => G2 489 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c520 : E m 2 2 3 → W m 489 3 3 → ¬ W m 489 2 2 → ¬ W m 489 2 3 → False :=
  fun a0 a1 a2 a3 => G5 489 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c521 : W m 489 2 2 → ¬ W m 489 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b3 (t := 2) (drops (r := 489) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c522 : E m 3 1 2 → W m 489 3 2 → False :=
  fun a0 a1 => G4 489 3 1 2 lt12 lt29 a0 (f44 h) a1

theorem c523 : E m 3 3 4 → ¬ W m 489 3 3 → False :=
  fun a0 a1 => G0 489 3 3 4 lt34 lt49 a0 (f45 h) a1

theorem c524 : W m 489 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → False :=
  fun a0 a1 a2 => b3 (t := 3) (drops (r := 489) (i := 2) (b := 4) (by decide) (by decide) a0 (f44 h)) a1 a2

theorem c525 : E m 0 2 3 → ¬ W m 484 1 3 → False :=
  fun a0 a1 => G3 484 0 2 3 lt23 lt39 a0 a1 rfl

theorem c526 : ¬ W m 484 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b3 (t := 0) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c527 : E m 1 2 3 → ¬ W m 484 2 3 → W m 484 1 2 → False :=
  fun a0 a1 a2 => G3 484 1 2 3 lt23 lt39 a0 a1 a2

theorem c528 : W m 484 1 2 → ¬ W m 484 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b3 (t := 1) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c529 : W m 484 1 3 → ¬ W m 484 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b4 (t := 1) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c530 : E m 2 2 3 → ¬ W m 484 3 3 → W m 484 2 2 → False :=
  fun a0 a1 a2 => G3 484 2 2 3 lt23 lt39 a0 a1 a2

theorem c531 : W m 484 2 3 → ¬ W m 484 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b4 (t := 2) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c532 : W m 484 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b4 (t := 3) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 (f46 h)) a1

theorem c533 : E m 0 1 2 → ¬ W m 162 1 2 → False :=
  fun a0 a1 => G3 162 0 1 2 lt12 lt29 a0 a1 rfl

theorem c534 : W m 162 1 2 → ¬ W m 162 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → ¬ E m 1 2 7 → ¬ E m 1 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b12 (t := 1) (drops (r := 162) (i := 2) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c535 : E m 2 2 4 → ¬ W m 162 3 4 → W m 162 2 2 → False :=
  fun a0 a1 a2 => G3 162 2 2 4 lt24 lt49 a0 a1 a2

theorem c536 : E m 3 4 5 → W m 162 3 4 → False :=
  fun a0 a1 => G3 162 3 4 5 lt45 lt59 a0 (f47 h) a1

theorem c537 : E m 0 0 1 → ¬ W m 483 1 0 → False :=
  fun a0 a1 => G2 483 0 0 1 lt01 lt19 a0 a1 rfl rfl

theorem c538 : W m 483 1 0 → ¬ W m 483 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → ¬ E m 1 0 3 → ¬ E m 1 0 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b31 (t := 1) (drops (r := 483) (i := 0) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c539 : E m 2 0 2 → ¬ W m 483 3 2 → W m 483 2 0 → False :=
  fun a0 a1 a2 => G3 483 2 0 2 lt02 lt29 a0 a1 a2

theorem c540 : E m 3 1 2 → W m 483 3 2 → False :=
  fun a0 a1 => G4 483 3 1 2 lt12 lt29 a0 (f48 h) a1

theorem c541 : ¬ W m 485 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → False :=
  fun a0 a1 a2 a3 a4 => b31 (t := 0) (drops (r := 485) (i := 0) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c542 : ¬ W m 485 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b3 (t := 0) (drops (r := 485) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c543 : E m 1 0 2 → ¬ W m 485 2 0 → W m 485 1 0 → W m 485 1 2 → False :=
  fun a0 a1 a2 a3 => G2 485 1 0 2 lt02 lt29 a0 a1 a2 a3

theorem c544 : E m 2 0 1 → ¬ W m 485 3 1 → W m 485 2 0 → False :=
  fun a0 a1 a2 => G3 485 2 0 1 lt01 lt19 a0 a1 a2

theorem c545 : E m 3 1 2 → W m 485 3 1 → False :=
  fun a0 a1 => G3 485 3 1 2 lt12 lt29 a0 (f49 h) a1

theorem c546 : W m 494 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b5 (t := 0) (rises (r := 494) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c547 : E m 1 3 4 → W m 494 2 3 → ¬ W m 494 1 4 → False :=
  fun a0 a1 a2 => G1 494 1 3 4 lt34 lt49 a0 a1 a2

theorem c548 : ¬ W m 494 2 3 → W m 494 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b2 (t := 2) (rises (r := 494) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c549 : E m 3 2 3 → ¬ W m 494 3 3 → False :=
  fun a0 a1 => G1 494 3 2 3 lt23 lt39 a0 (f50 h) a1

theorem c550 : E m 0 0 1 → ¬ W m 481 1 1 → False :=
  fun a0 a1 => G3 481 0 0 1 lt01 lt19 a0 a1 rfl

theorem c551 : E m 0 0 2 → ¬ W m 481 1 2 → False :=
  fun a0 a1 => G3 481 0 0 2 lt02 lt29 a0 a1 rfl

theorem c552 : E m 0 0 3 → ¬ W m 481 1 3 → False :=
  fun a0 a1 => G3 481 0 0 3 lt03 lt39 a0 a1 rfl

theorem c553 : ¬ W m 481 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → False :=
  fun a0 a1 a2 a3 a4 => b31 (t := 0) (drops (r := 481) (i := 0) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c554 : E m 1 0 3 → ¬ W m 481 2 3 → W m 481 1 0 → False :=
  fun a0 a1 a2 => G3 481 1 0 3 lt03 lt39 a0 a1 a2

theorem c555 : E m 1 1 2 → ¬ W m 481 2 2 → W m 481 1 1 → False :=
  fun a0 a1 a2 => G3 481 1 1 2 lt12 lt29 a0 a1 a2

theorem c556 : E m 1 1 2 → ¬ W m 481 2 2 → W m 481 1 2 → False :=
  fun a0 a1 a2 => G4 481 1 1 2 lt12 lt29 a0 a1 a2

theorem c557 : W m 481 1 2 → ¬ W m 481 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b3 (t := 1) (drops (r := 481) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c558 : W m 481 1 3 → ¬ W m 481 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b4 (t := 1) (drops (r := 481) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c559 : E m 2 1 2 → ¬ W m 481 3 2 → W m 481 2 2 → False :=
  fun a0 a1 a2 => G4 481 2 1 2 lt12 lt29 a0 a1 a2

theorem c560 : E m 2 2 3 → ¬ W m 481 3 3 → W m 481 2 2 → False :=
  fun a0 a1 a2 => G3 481 2 2 3 lt23 lt39 a0 a1 a2

theorem c561 : E m 2 2 3 → ¬ W m 481 3 3 → W m 481 2 3 → False :=
  fun a0 a1 a2 => G4 481 2 2 3 lt23 lt39 a0 a1 a2

theorem c562 : W m 481 2 2 → ¬ W m 481 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b3 (t := 2) (drops (r := 481) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c563 : E m 3 2 3 → W m 481 3 2 → False :=
  fun a0 a1 => G3 481 3 2 3 lt23 lt39 a0 (f51 h) a1

theorem c564 : W m 481 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b4 (t := 3) (drops (r := 481) (i := 3) (b := 4) (by decide) (by decide) a0 (f51 h)) a1

theorem c565 : E m 0 0 2 → ¬ W m 453 1 0 → False :=
  fun a0 a1 => G2 453 0 0 2 lt02 lt29 a0 a1 rfl rfl

theorem c566 : E m 1 0 1 → ¬ W m 453 2 1 → W m 453 1 0 → False :=
  fun a0 a1 a2 => G3 453 1 0 1 lt01 lt19 a0 a1 a2

theorem c567 : E m 2 1 2 → ¬ W m 453 3 2 → W m 453 2 1 → False :=
  fun a0 a1 a2 => G3 453 2 1 2 lt12 lt29 a0 a1 a2

theorem c568 : E m 3 2 3 → W m 453 3 2 → False :=
  fun a0 a1 => G3 453 3 2 3 lt23 lt39 a0 (f52 h) a1

theorem c569 : E m 0 1 3 → W m 501 1 3 → False :=
  fun a0 a1 => G5 501 0 1 3 lt13 lt39 a0 a1 bitZero bitZero

theorem c570 : W m 501 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b11 (t := 0) (rises (r := 501) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c571 : W m 501 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b21 (t := 0) (rises (r := 501) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c572 : E m 1 2 3 → W m 501 2 2 → ¬ W m 501 1 3 → False :=
  fun a0 a1 a2 => G1 501 1 2 3 lt23 lt39 a0 a1 a2

theorem c573 : ¬ W m 501 1 1 → W m 501 2 1 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b11 (t := 1) (rises (r := 501) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c574 : E m 2 1 2 → W m 501 3 2 → ¬ W m 501 2 1 → ¬ W m 501 2 2 → False :=
  fun a0 a1 a2 a3 => G5 501 2 1 2 lt12 lt29 a0 a1 a2 a3

theorem c575 : E m 3 2 3 → ¬ W m 501 3 2 → False :=
  fun a0 a1 => G0 501 3 2 3 lt23 lt39 a0 (f53 h) a1

theorem c576 : E m 0 2 3 → W m 500 1 2 → False :=
  fun a0 a1 => G1 500 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c577 : ¬ W m 500 1 2 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b24 (t := 0) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) rfl a0) a1

theorem c578 : E m 1 2 3 → ¬ W m 500 2 3 → W m 500 1 2 → False :=
  fun a0 a1 a2 => G3 500 1 2 3 lt23 lt39 a0 a1 a2

theorem c579 : W m 500 1 2 → ¬ W m 500 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b24 (t := 1) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c580 : ¬ W m 500 1 2 → W m 500 2 2 → False :=
  fun a0 a1 => b32 (t := 1) (rises (r := 500) (i := 2) (b := 2) (by decide) (by decide) a0 a1)

theorem c581 : E m 2 2 3 → ¬ W m 500 3 2 → W m 500 2 2 → W m 500 2 3 → False :=
  fun a0 a1 a2 a3 => G2 500 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c582 : W m 500 2 2 → ¬ W m 500 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b24 (t := 2) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c583 : W m 500 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b24 (t := 3) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 (f54 h)) a1

theorem c584 : E m 0 0 3 → ¬ W m 257 1 3 → False :=
  fun a0 a1 => G3 257 0 0 3 lt03 lt39 a0 a1 rfl

theorem c585 : W m 257 1 3 → ¬ W m 257 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → ¬ E m 1 3 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b33 (t := 1) (drops (r := 257) (i := 3) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c586 : E m 2 3 5 → ¬ W m 257 3 5 → W m 257 2 3 → False :=
  fun a0 a1 a2 => G3 257 2 3 5 lt35 lt59 a0 a1 a2

theorem c587 : E m 3 5 6 → W m 257 3 5 → False :=
  fun a0 a1 => G3 257 3 5 6 lt56 lt69 a0 (f55 h) a1

theorem c588 : ¬ W m 468 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → False :=
  fun a0 a1 a2 a3 => b17 (t := 0) (drops (r := 468) (i := 2) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c589 : ¬ W m 468 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b19 (t := 0) (drops (r := 468) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c590 : E m 1 2 4 → ¬ W m 468 2 2 → W m 468 1 2 → W m 468 1 4 → False :=
  fun a0 a1 a2 a3 => G2 468 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c591 : W m 468 2 2 → ¬ W m 468 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b17 (t := 2) (drops (r := 468) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c592 : E m 3 2 3 → W m 468 3 2 → False :=
  fun a0 a1 => G3 468 3 2 3 lt23 lt39 a0 (f56 h) a1

theorem c593 : E m 0 2 3 → ¬ W m 492 1 2 → False :=
  fun a0 a1 => G2 492 0 2 3 lt23 lt39 a0 a1 rfl rfl

theorem c594 : E m 0 2 3 → ¬ W m 492 1 3 → False :=
  fun a0 a1 => G3 492 0 2 3 lt23 lt39 a0 a1 rfl

theorem c595 : E m 0 3 4 → W m 492 1 3 → False :=
  fun a0 a1 => G1 492 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c596 : ¬ W m 492 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b3 (t := 0) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c597 : ¬ W m 492 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b4 (t := 0) (drops (r := 492) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c598 : W m 492 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b34 (t := 0) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c599 : E m 1 3 4 → W m 492 2 3 → ¬ W m 492 1 4 → False :=
  fun a0 a1 a2 => G1 492 1 3 4 lt34 lt49 a0 a1 a2

theorem c600 : W m 492 1 2 → ¬ W m 492 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b3 (t := 1) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c601 : W m 492 1 3 → ¬ W m 492 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b4 (t := 1) (drops (r := 492) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c602 : ¬ W m 492 1 3 → W m 492 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b35 (t := 1) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c603 : ¬ W m 492 1 4 → W m 492 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b34 (t := 1) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c604 : E m 2 2 3 → ¬ W m 492 3 2 → W m 492 2 2 → W m 492 2 3 → False :=
  fun a0 a1 a2 a3 => G2 492 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c605 : ¬ W m 492 2 3 → W m 492 3 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b35 (t := 2) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c606 : ¬ W m 492 2 4 → W m 492 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b34 (t := 2) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c607 : E m 3 3 4 → ¬ W m 492 3 4 → False :=
  fun a0 a1 => G1 492 3 3 4 lt34 lt49 a0 (f57 h) a1

theorem c608 : W m 492 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → False :=
  fun a0 a1 a2 => b3 (t := 3) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 (f58 h)) a1 a2

theorem c609 : ¬ W m 492 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b35 (t := 3) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 (f57 h)) a1

theorem c610 : E m 0 0 1 → ¬ W m 427 1 0 → False :=
  fun a0 a1 => G2 427 0 0 1 lt01 lt19 a0 a1 rfl rfl

theorem c611 : E m 0 0 4 → ¬ W m 427 1 4 → False :=
  fun a0 a1 => G3 427 0 0 4 lt04 lt49 a0 a1 rfl

theorem c612 : E m 0 1 3 → ¬ W m 427 1 1 → False :=
  fun a0 a1 => G2 427 0 1 3 lt13 lt39 a0 a1 rfl rfl

theorem c613 : E m 0 1 3 → ¬ W m 427 1 3 → False :=
  fun a0 a1 => G3 427 0 1 3 lt13 lt39 a0 a1 rfl

theorem c614 : E m 0 3 4 → ¬ W m 427 1 4 → False :=
  fun a0 a1 => G3 427 0 3 4 lt34 lt49 a0 a1 rfl

theorem c615 : E m 1 0 1 → ¬ W m 427 2 1 → W m 427 1 1 → False :=
  fun a0 a1 a2 => G4 427 1 0 1 lt01 lt19 a0 a1 a2

theorem c616 : E m 1 0 4 → ¬ W m 427 2 0 → W m 427 1 0 → W m 427 1 4 → False :=
  fun a0 a1 a2 a3 => G2 427 1 0 4 lt04 lt49 a0 a1 a2 a3

theorem c617 : E m 1 1 4 → ¬ W m 427 2 1 → W m 427 1 1 → W m 427 1 4 → False :=
  fun a0 a1 a2 a3 => G2 427 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c618 : E m 1 2 3 → ¬ W m 427 2 3 → W m 427 1 3 → False :=
  fun a0 a1 a2 => G4 427 1 2 3 lt23 lt39 a0 a1 a2

theorem c619 : E m 2 0 1 → ¬ W m 427 3 1 → W m 427 2 1 → False :=
  fun a0 a1 a2 => G4 427 2 0 1 lt01 lt19 a0 a1 a2

theorem c620 : E m 2 0 2 → ¬ W m 427 3 2 → W m 427 2 0 → False :=
  fun a0 a1 a2 => G3 427 2 0 2 lt02 lt29 a0 a1 a2

theorem c621 : E m 2 1 3 → ¬ W m 427 3 1 → W m 427 2 1 → W m 427 2 3 → False :=
  fun a0 a1 a2 a3 => G2 427 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c622 : E m 3 1 2 → W m 427 3 1 → False :=
  fun a0 a1 => G3 427 3 1 2 lt12 lt29 a0 (f59 h) a1

theorem c623 : E m 3 1 2 → W m 427 3 2 → False :=
  fun a0 a1 => G4 427 3 1 2 lt12 lt29 a0 (f59 h) a1

theorem c624 : E m 0 1 4 → ¬ W m 242 1 1 → False :=
  fun a0 a1 => G2 242 0 1 4 lt14 lt49 a0 a1 rfl rfl

theorem c625 : E m 1 1 2 → ¬ W m 242 2 2 → W m 242 1 1 → False :=
  fun a0 a1 a2 => G3 242 1 1 2 lt12 lt29 a0 a1 a2

theorem c626 : W m 242 2 2 → ¬ W m 242 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → ¬ E m 2 2 7 → ¬ E m 2 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b12 (t := 2) (drops (r := 242) (i := 2) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c627 : E m 3 2 3 → W m 242 3 2 → False :=
  fun a0 a1 => G3 242 3 2 3 lt23 lt39 a0 (f60 h) a1

theorem c628 : ¬ W m 196 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → ¬ E m 0 2 7 → ¬ E m 0 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b12 (t := 0) (drops (r := 196) (i := 2) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5 a6

theorem c629 : E m 1 2 3 → ¬ W m 196 2 3 → W m 196 1 2 → False :=
  fun a0 a1 a2 => G3 196 1 2 3 lt23 lt39 a0 a1 a2

theorem c630 : E m 2 3 4 → ¬ W m 196 3 4 → W m 196 2 3 → False :=
  fun a0 a1 a2 => G3 196 2 3 4 lt34 lt49 a0 a1 a2

theorem c631 : E m 3 4 5 → W m 196 3 4 → False :=
  fun a0 a1 => G3 196 3 4 5 lt45 lt59 a0 (f61 h) a1

theorem c632 : ¬ W m 452 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → False :=
  fun a0 a1 a2 a3 => b17 (t := 0) (drops (r := 452) (i := 2) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c633 : E m 1 2 3 → ¬ W m 452 2 3 → W m 452 1 2 → False :=
  fun a0 a1 a2 => G3 452 1 2 3 lt23 lt39 a0 a1 a2

theorem c634 : W m 452 1 2 → ¬ W m 452 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b17 (t := 1) (drops (r := 452) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c635 : E m 2 2 3 → ¬ W m 452 3 3 → W m 452 2 2 → False :=
  fun a0 a1 a2 => G3 452 2 2 3 lt23 lt39 a0 a1 a2

theorem c636 : E m 2 2 4 → ¬ W m 452 3 4 → W m 452 2 2 → False :=
  fun a0 a1 a2 => G3 452 2 2 4 lt24 lt49 a0 a1 a2

theorem c637 : E m 2 3 4 → ¬ W m 452 3 4 → W m 452 2 3 → False :=
  fun a0 a1 a2 => G3 452 2 3 4 lt34 lt49 a0 a1 a2

theorem c638 : W m 452 2 3 → ¬ W m 452 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b18 (t := 2) (drops (r := 452) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c639 : E m 3 3 4 → W m 452 3 3 → False :=
  fun a0 a1 => G3 452 3 3 4 lt34 lt49 a0 (f62 h) a1

theorem c640 : W m 452 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b19 (t := 3) (drops (r := 452) (i := 4) (b := 5) (by decide) (by decide) a0 (f62 h)) a1

theorem c641 : E m 0 0 1 → ¬ W m 465 1 1 → False :=
  fun a0 a1 => G3 465 0 0 1 lt01 lt19 a0 a1 rfl

theorem c642 : ¬ W m 465 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b19 (t := 0) (drops (r := 465) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c643 : E m 1 1 4 → ¬ W m 465 2 1 → W m 465 1 1 → W m 465 1 4 → False :=
  fun a0 a1 a2 a3 => G2 465 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c644 : E m 2 1 2 → ¬ W m 465 3 2 → W m 465 2 1 → False :=
  fun a0 a1 a2 => G3 465 2 1 2 lt12 lt29 a0 a1 a2

theorem c645 : E m 3 2 3 → W m 465 3 2 → False :=
  fun a0 a1 => G3 465 3 2 3 lt23 lt39 a0 (f63 h) a1

theorem c646 : E m 0 0 1 → ¬ W m 353 1 1 → False :=
  fun a0 a1 => G3 353 0 0 1 lt01 lt19 a0 a1 rfl

theorem c647 : E m 0 0 2 → ¬ W m 353 1 2 → False :=
  fun a0 a1 => G3 353 0 0 2 lt02 lt29 a0 a1 rfl

theorem c648 : E m 1 1 2 → ¬ W m 353 2 2 → W m 353 1 1 → False :=
  fun a0 a1 a2 => G3 353 1 1 2 lt12 lt29 a0 a1 a2

theorem c649 : E m 1 1 2 → ¬ W m 353 2 2 → W m 353 1 2 → False :=
  fun a0 a1 a2 => G4 353 1 1 2 lt12 lt29 a0 a1 a2

theorem c650 : E m 2 1 2 → ¬ W m 353 3 2 → W m 353 2 2 → False :=
  fun a0 a1 a2 => G4 353 2 1 2 lt12 lt29 a0 a1 a2

theorem c651 : E m 3 2 3 → W m 353 3 2 → False :=
  fun a0 a1 => G3 353 3 2 3 lt23 lt39 a0 (f64 h) a1

theorem c652 : E m 0 0 1 → ¬ W m 505 2 1 → ¬ W m 425 2 2 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c150 h a0 ·)
    have u1 := yes (c209 h a0 ·)
    have u2 := (c156 h · a2 u0)
    exact c222 h u1 a1 u2

theorem c653 : E m 2 2 3 → ¬ E m 0 1 2 → W m 505 3 2 → ¬ E m 3 1 2 → ¬ W m 425 3 3 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c457 h · a1)
    have u1 := (c463 h · a3)
    have u2 := (c239 h · a3)
    have u3 := (c74 h · a0)
    have u4 := (c80 h · a0)
    have u5 := (c160 h a0 a4 ·)
    have u6 := yes (c233 h · a2 u3 u4)
    have u7 := (c231 h · u2 u4)
    have u8 := (c461 h · u1 u4)
    have u9 := (c652 h · u7 u5)
    have u10 := yes (c459 h u0 u8 ·)
    have u11 := (c215 h · u9)
    have u12 := (c157 h u10 u5 ·)
    have u13 := yes (c219 h u10 u6 u11 ·)
    have u14 := (c151 h · u12)
    exact c216 h u13 u14 a1

theorem c654 : E m 1 1 2 → ¬ W m 498 2 2 → ¬ W m 500 2 2 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c49 h a0 ·)
    have u1 := (c351 h a0 a1 ·)
    have u2 := (c579 h · a2 u0)
    have u3 := yes (c348 h u1 a3 ·)
    have u4 := yes (c577 h u2 ·)
    exact c30 h u3 u4

theorem c655 : E m 0 1 3 → ¬ W m 482 2 3 → ¬ W m 500 2 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c30 h a0 ·)
    have u1 := yes (c106 h a0 ·)
    have u2 := yes (c577 h · u0)
    have u3 := (c119 h · a1 u1)
    exact c579 h u2 a2 u3

theorem c656 : ¬ W m 482 2 3 → ¬ W m 505 2 0 → ¬ W m 498 2 1 → ¬ E m 1 1 2 → ¬ W m 497 2 2 → ¬ W m 500 2 2 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c655 h · a0 a5)
    have u1 := yes (c348 h · a6 u0)
    have u2 := yes (c353 h u1 a2 a3 ·)
    have u3 := (c38 h · u2)
    have u4 := (c58 h u2 ·)
    have u5 := (c116 h u2 a0 ·)
    have u6 := (c579 h · a5 u4)
    have u7 := (c320 h · a4 u4)
    have u8 := yes (c112 h u5 a6 u0 ·)
    have u9 := yes (c577 h u6 ·)
    have u10 := (c300 h · u7)
    have u11 := (c8 h · u8)
    have u12 := (c28 h · u9)
    have u13 := yes (c214 h · u11 u10)
    have u14 := yes (c305 h · u11 u10 u12)
    have u15 := yes (c220 h u13 a1 u3 ·)
    exact c311 h u15 a4 u14

theorem c657 : ¬ W m 505 3 2 → ¬ E m 3 1 2 → False :=
  by
    intro a0 a1
    have u0 := (c239 h · a1)
    have u1 := yes (c240 h a0 · a1)
    have u2 := (c92 h · u1)
    have u3 := yes (c236 h u1 · a0)
    have u4 := (c341 h · u2)
    have u5 := yes (c230 h · u3)
    have u6 := yes (c221 h · u5)
    have u7 := (c226 h · u0 u5)
    have u8 := (c208 h · u6)
    have u9 := (c340 h · u4 u7)
    have u10 := (c215 h · u8)
    have u11 := yes (c338 h · u8)
    have u12 := yes (c339 h u11 u9 ·)
    exact c217 h u12 u5 u10

theorem c658 : W m 497 2 0 → E m 3 1 2 → False :=
  by
    intro a0 a1
    have u0 := (c93 h · a1)
    have u1 := (c341 h · u0)
    have u2 := (c334 h a1 ·)
    have u3 := yes (c318 h · a0)
    have u4 := (c323 h · u2 a0)
    have u5 := (c297 h · u3)
    have u6 := (c340 h · u1 u4)
    have u7 := (c306 h · u5)
    have u8 := yes (c338 h · u5)
    have u9 := yes (c339 h u8 u6 ·)
    exact c309 h u9 a0 u7

theorem c659 : W m 497 1 0 → ¬ E m 0 0 1 → E m 1 0 1 → ¬ W m 505 3 1 → ¬ W m 497 3 2 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c299 h · a0)
    have u1 := yes (c310 h a2 · a0)
    have u2 := yes (c214 h · a1 u0)
    have u3 := (c325 h · a4 u1)
    have u4 := yes (c218 h a2 · u2)
    exact c231 h u4 a3 u3

theorem c660 : E m 1 1 2 → ¬ W m 505 1 1 → W m 505 2 2 → ¬ W m 497 3 2 → ¬ W m 425 3 3 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c219 h a0 a2 a1 ·)
    have u1 := (c213 h · u0)
    have u2 := yes (c216 h u0 · u1)
    have u3 := yes (c151 h u2 ·)
    have u4 := yes (c300 h u2 ·)
    have u5 := yes (c157 h a0 · u3)
    have u6 := yes (c312 h a0 · u4)
    have u7 := (c160 h · a4 u5)
    exact c330 h u6 a3 u7

theorem c661 : ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ W m 507 2 0 → ¬ W m 449 2 2 → ¬ W m 337 2 2 → ¬ W m 425 2 2 → ¬ E m 1 0 1 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := yes (c163 h · a7 a0)
    have u1 := yes (c168 h u0 a2 a6 ·)
    have u2 := (c155 h u1 a5 ·)
    have u3 := (c185 h u1 a4 ·)
    have u4 := (c251 h u1 a3 ·)
    have u5 := (c153 h · u2)
    have u6 := (c180 h · u3)
    exact c249 h u4 a7 a0 a1 u6 u5

theorem c662 : ¬ E m 0 0 1 → ¬ W m 449 2 1 → ¬ W m 337 2 1 → ¬ W m 425 2 1 → W m 505 2 1 → ¬ E m 0 0 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c215 h · a0)
    have u1 := yes (c223 h u0 a4 ·)
    have u2 := (c154 h u1 a3 ·)
    have u3 := (c184 h u1 a2 ·)
    have u4 := (c250 h u1 a1 ·)
    have u5 := (c152 h · u2)
    have u6 := (c153 h · u2)
    have u7 := (c180 h · u3)
    exact c249 h u4 a0 a5 u5 u7 u6

theorem c663 : E m 2 0 1 → ¬ E m 2 1 2 → W m 505 1 0 → W m 499 1 0 → ¬ E m 1 0 1 → ¬ W m 505 1 1 → ¬ W m 497 3 2 → E m 3 2 3 → ¬ W m 425 3 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c98 h · a7)
    have u1 := yes (c464 h · u0)
    have u2 := yes (c462 h · u1 a1)
    have u3 := (c101 h · a7)
    have u4 := (c498 h · u0 u3)
    have u5 := (c239 h · u0)
    have u6 := (c97 h · a7)
    have u7 := yes (c240 h · u6 u0)
    have u8 := (c68 h a0 ·)
    have u9 := (c226 h a0 u5 ·)
    have u10 := (c495 h a0 u4 ·)
    have u11 := yes (c233 h · u7 u8 a1)
    have u12 := yes (c220 h a2 u9 a4 ·)
    have u13 := (c492 h u12 u10 a3 ·)
    have u14 := (c660 h · a5 u11 a6 a8)
    have u15 := (c487 h · u13)
    have u16 := yes (c460 h · u2 u14)
    exact c458 h u16 u15

theorem c664 : ¬ E m 0 1 2 → ¬ E m 2 1 2 → ¬ E m 0 0 2 → ¬ W m 505 1 1 → E m 3 2 3 → ¬ W m 425 3 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c98 h · a4)
    have u1 := (c463 h · u0)
    have u2 := (c461 h · u1 a1)
    have u3 := (c97 h · a4)
    have u4 := yes (c240 h · u3 u0)
    have u5 := (c627 h a4 ·)
    have u6 := (c397 h a4 ·)
    have u7 := (c380 h a4 ·)
    have u8 := (c149 h a4 ·)
    have u9 := yes (c457 h · a0)
    have u10 := (c653 h · a0 u4 u0 a5)
    have u11 := (c216 h · a2 a0)
    have u12 := yes (c459 h u9 u2 ·)
    have u13 := (c219 h u12 · a3 u11)
    have u14 := yes (c233 h u13 u4 · a1)
    have u15 := (c75 h u14 ·)
    have u16 := (c76 h u14 ·)
    have u17 := (c77 h u14 ·)
    have u18 := (c78 h u14 ·)
    have u19 := (c79 h u14 ·)
    have u20 := (c392 h u14 u6 ·)
    have u21 := (c379 h · u7 u10 u15 u16 u17 u18 u19)
    have u22 := (c626 h · u5 u10 u15 u16 u17 u18 u19)
    have u23 := (c147 h · u8 u10 u15 u16 u17)
    have u24 := (c388 h u12 u20 ·)
    have u25 := (c378 h u12 u21 ·)
    have u26 := (c625 h u12 u22 ·)
    have u27 := (c143 h u12 u23 ·)
    have u28 := (c384 h · u24)
    have u29 := (c377 h · u25)
    have u30 := (c624 h · u26)
    have u31 := (c140 h · u27)
    exact c142 h u27 a0 u31 u30 u28 u29

theorem c665 : E m 1 1 2 → W m 419 1 2 → ¬ W m 505 1 2 → ¬ E m 2 1 2 → ¬ W m 505 1 1 → E m 3 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c98 h · a5)
    have u1 := (c97 h · a5)
    have u2 := yes (c240 h · u1 u0)
    have u3 := (c397 h a5 ·)
    have u4 := (c219 h a0 · a4 a2)
    have u5 := yes (c389 h a0 · a1)
    have u6 := yes (c233 h u4 u2 · a3)
    exact c392 h u6 u3 u5

theorem c666 : E m 2 0 2 → ¬ E m 1 2 3 → W m 244 1 2 → W m 468 1 2 → W m 482 1 2 → E m 3 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c592 h a5 ·)
    have u1 := (c368 h a5 ·)
    have u2 := (c136 h a5 ·)
    have u3 := (c74 h a0 ·)
    have u4 := (c75 h a0 ·)
    have u5 := (c76 h a0 ·)
    have u6 := (c77 h a0 ·)
    have u7 := (c78 h a0 ·)
    have u8 := (c79 h a0 ·)
    have u9 := (c132 h · u2 u3 u4)
    have u10 := (c367 h · u1 u3 u4 u5 u6 u7 u8)
    have u11 := (c591 h · u0 u3 u4 u5)
    have u12 := yes (c123 h a4 u9 a1 ·)
    have u13 := (c366 h u12 u10 a2 ·)
    have u14 := (c590 h u12 u11 a3 ·)
    have u15 := (c364 h · u13)
    exact c589 h u14 u15

theorem c667 : ¬ E m 2 1 2 → W m 505 1 0 → W m 499 1 0 → W m 497 1 0 → W m 509 2 0 → ¬ E m 1 0 1 → ¬ W m 505 1 1 → ¬ W m 497 3 2 → E m 3 2 3 → ¬ W m 419 3 3 → ¬ W m 425 3 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have u0 := (c299 h · a3)
    have u1 := yes (c409 h a8 ·)
    have u2 := yes (c408 h · u1 a0)
    have u3 := (c663 h · a0 a1 a2 a5 a6 a7 a8 a10)
    have u4 := yes (c340 h a4 · u3)
    have u5 := yes (c341 h u4 ·)
    have u6 := (c234 h u5 ·)
    have u7 := yes (c664 h · a0 u0 a6 a8 a10)
    have u8 := (c11 h u7 ·)
    have u9 := (c20 h u7 ·)
    have u10 := (c21 h u7 ·)
    have u11 := (c22 h u7 ·)
    have u12 := (c23 h u7 ·)
    have u13 := (c24 h u7 ·)
    have u14 := (c25 h u7 ·)
    have u15 := yes (c105 h u7 ·)
    have u16 := yes (c383 h u7 ·)
    have u17 := (c406 h · u8 u9)
    have u18 := yes (c588 h · u9 u10 u11)
    have u19 := yes (c365 h · u9 u10 u11 u12 u13 u14)
    have u20 := (c407 h · u2 u17)
    have u21 := (c666 h · u20 u19 u18 u15 a8)
    have u22 := (c229 h · u6 u3 u21)
    have u23 := yes (c220 h a1 u22 a5 ·)
    have u24 := yes (c311 h u23 · a3)
    have u25 := yes (c387 h u23 · u16)
    have u26 := yes (c330 h u24 a7 ·)
    exact c395 h u26 a9 u25

theorem c668 : W m 497 1 0 → ¬ E m 1 0 1 → ¬ E m 0 0 1 → ¬ W m 497 3 2 → E m 3 2 3 → ¬ W m 419 3 3 → ¬ W m 425 3 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c338 h · a2)
    have u1 := yes (c339 h u0 · a1)
    have u2 := (c215 h · a2)
    have u3 := (c223 h u2 · a1)
    have u4 := (c98 h · a4)
    have u5 := (c97 h · a4)
    have u6 := yes (c240 h · u5 u4)
    have u7 := (c299 h · a0)
    have u8 := (c301 h · a0)
    have u9 := yes (c489 h · a2 u7 u8)
    have u10 := yes (c214 h · a2 u7)
    have u11 := yes (c667 h · u10 u9 a0 u1 a1 u2 a3 a4 a5 a6)
    have u12 := (c326 h u11 a3 ·)
    have u13 := yes (c228 h u11 u6 u3 ·)
    have u14 := (c311 h · u12 a0)
    have u15 := (c660 h · u2 u13 a3 a6)
    have u16 := yes (c225 h · u13 u14 u15)
    have u17 := (c213 h · u16)
    exact c216 h u16 u7 u17

theorem c669 : ¬ E m 0 0 2 → ¬ W m 505 2 0 → ¬ W m 425 2 2 → ¬ W m 497 1 0 → ¬ E m 1 0 1 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c214 h · a5 a0)
    have u1 := yes (c305 h a3 a5 a0 ·)
    have u2 := yes (c220 h u0 a1 a4 ·)
    have u3 := yes (c152 h u1 ·)
    exact c155 h u2 a2 u3

theorem c670 : E m 0 0 1 → ¬ W m 465 2 1 → ¬ W m 369 2 1 → ¬ W m 425 2 2 → ¬ W m 482 2 1 → ¬ W m 497 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c6 h a0 ·)
    have u1 := (c7 h a0 ·)
    have u2 := (c8 h a0 ·)
    have u3 := yes (c150 h a0 ·)
    have u4 := yes (c298 h a0 ·)
    have u5 := yes (c369 h a0 ·)
    have u6 := yes (c641 h a0 ·)
    have u7 := yes (c112 h · u0 u1 u2)
    have u8 := (c156 h · a3 u3)
    have u9 := (c314 h · a5 u4)
    have u10 := yes (c122 h u7 a4 u8 u9 ·)
    have u11 := (c372 h u10 a2 u5 ·)
    have u12 := (c643 h u10 a1 u6 ·)
    have u13 := (c371 h · u11)
    exact c642 h u12 u13

theorem c671 : E m 0 1 2 → ¬ E m 2 1 2 → W m 497 3 2 → E m 3 2 3 → ¬ W m 452 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c409 h a3 ·)
    have u1 := yes (c408 h · u0 a1)
    have u2 := (c335 h a3 a2 ·)
    have u3 := (c332 h · u2)
    have u4 := (c327 h · a2 u3)
    have u5 := (c136 h a3 ·)
    have u6 := (c11 h a0 ·)
    have u7 := (c20 h a0 ·)
    have u8 := (c21 h a0 ·)
    have u9 := (c22 h a0 ·)
    have u10 := (c23 h a0 ·)
    have u11 := (c24 h a0 ·)
    have u12 := (c25 h a0 ·)
    have u13 := yes (c105 h a0 ·)
    have u14 := (c212 h a0 ·)
    have u15 := (c213 h a0 ·)
    have u16 := (c303 h a0 ·)
    have u17 := yes (c383 h a0 ·)
    have u18 := (c406 h · u6 u7)
    have u19 := yes (c588 h · u7 u8 u9)
    have u20 := yes (c632 h · u7 u8 u9)
    have u21 := yes (c365 h · u7 u8 u9 u10 u11 u12)
    have u22 := (c665 h · u17 u15 a1 u14 a3)
    have u23 := (c407 h · u1 u18)
    have u24 := (c666 h · u23 u21 u19 u13 a3)
    have u25 := yes (c331 h · a2 u24 a1)
    have u26 := yes (c321 h u16 u25 · u22)
    have u27 := (c44 h u26 ·)
    have u28 := (c45 h u26 ·)
    have u29 := yes (c123 h u13 · u23 u27)
    have u30 := yes (c634 h u20 · u23 u27 u28)
    have u31 := yes (c132 h u29 u5 u4 ·)
    exact c636 h u31 a4 u30

theorem c672 : W m 505 3 0 → ¬ E m 3 0 2 → False :=
  by
    intro a0 a1
    have u0 := (c234 h · a0)
    exact c238 h a0 u0 a1

theorem c673 : W m 505 3 0 → W m 505 3 2 → False :=
  by
    intro a0 a1
    have u0 := (c234 h · a0)
    have u1 := (c235 h · a0 a1)
    exact c238 h a0 u0 u1

theorem c674 : E m 2 2 4 → E m 1 2 3 → W m 503 3 2 → ¬ E m 1 1 2 → W m 505 3 2 → ¬ E m 0 1 2 → ¬ W m 297 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c43 h · a1)
    have u1 := (c75 h · a0)
    have u2 := (c81 h · a0)
    have u3 := (c279 h a0 a6 ·)
    have u4 := yes (c233 h · a4 u1 u2)
    have u5 := yes (c295 h · a2 u1 u2)
    have u6 := yes (c225 h · u4 u0 a3)
    have u7 := yes (c294 h a1 u5 ·)
    have u8 := yes (c293 h a1 u5 ·)
    have u9 := yes (c216 h u6 · a5)
    have u10 := (c291 h · u8)
    have u11 := (c3 h u9 ·)
    have u12 := yes (c266 h u9 ·)
    have u13 := yes (c292 h u7 u11 · u10)
    have u14 := (c274 h a1 u3 u12 ·)
    exact c269 h u13 u14

theorem c675 : E m 0 2 3 → ¬ E m 0 0 1 → ¬ W m 505 2 1 → ¬ W m 507 3 0 → ¬ W m 509 3 0 → W m 507 2 1 → ¬ W m 497 2 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c338 h · a1)
    have u1 := (c14 h · a0)
    have u2 := (c28 h · a0)
    have u3 := yes (c163 h · a1 u1)
    have u4 := yes (c214 h · a1 u1)
    have u5 := yes (c305 h · a1 u1 u2)
    have u6 := (c218 h · a2 u4)
    have u7 := (c311 h · a6 u5)
    have u8 := yes (c339 h u0 · u6)
    have u9 := yes (c168 h u3 · u6 u7)
    have u10 := yes (c340 h u8 a4 ·)
    exact c171 h u10 a3 u9 a5

theorem c676 : ¬ E m 0 0 2 → ¬ E m 1 0 2 → ¬ W m 505 2 1 → ¬ E m 2 1 2 → W m 507 3 2 → ¬ W m 509 3 0 → ¬ E m 1 1 2 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c222 h · a2 a6)
    have u1 := (c209 h · u0)
    have u2 := yes (c338 h · u1)
    have u3 := (c165 h · a0 a7)
    have u4 := yes (c214 h · u1 a0)
    have u5 := (c170 h u3 · a1 a6)
    have u6 := (c218 h · a2 u4)
    have u7 := yes (c174 h u5 a4 · a3)
    have u8 := yes (c339 h u2 · u6)
    have u9 := (c68 h · u7)
    exact c340 h u8 a5 u9

theorem c677 : ¬ E m 2 1 2 → E m 3 1 2 → W m 507 3 2 → ¬ W m 509 3 0 → ¬ W m 505 3 1 → ¬ E m 2 2 3 → W m 505 3 2 → ¬ E m 0 1 2 → E m 3 3 4 → ¬ W m 297 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c96 h · a1)
    have u1 := (c93 h · a1)
    have u2 := (c177 h · u1 u0)
    have u3 := (c360 h a1 ·)
    have u4 := yes (c296 h a1 ·)
    have u5 := yes (c164 h · a7)
    have u6 := (c103 h · a8)
    have u7 := (c362 h · u6)
    have u8 := (c358 h · u7 a5)
    have u9 := (c583 h · u6)
    have u10 := (c582 h · u9 a5)
    have u11 := (c654 h · u8 u10 a7)
    have u12 := yes (c169 h u5 · u11)
    have u13 := (c336 h · u6)
    have u14 := (c330 h · u13 a5)
    have u15 := (c104 h · a8)
    have u16 := (c524 h · u6 u15)
    have u17 := (c198 h a8 ·)
    have u18 := (c231 h · a4 a0)
    have u19 := (c222 h · u18 u11)
    have u20 := (c209 h · u19)
    have u21 := (c675 h · u20 u18 u2 a3 u12 u14)
    have u22 := yes (c577 h · u21)
    have u23 := yes (c579 h u22 u10 ·)
    have u24 := (c43 h · u23)
    have u25 := (c58 h · u23)
    have u26 := (c674 h · u23 u4 u11 a6 a7 a9)
    have u27 := (c521 h · u16 a5 u26)
    have u28 := yes (c676 h · u24 u18 a0 a2 a3 u11 a7)
    have u29 := yes (c179 h u28 ·)
    have u30 := yes (c505 h u28 ·)
    have u31 := yes (c189 h u23 · u29)
    have u32 := (c514 h u23 u27 u30 ·)
    have u33 := (c194 h · u17 u31)
    have u34 := (c507 h · u32)
    have u35 := (c357 h · u3 a0 u33)
    have u36 := yes (c348 h · a7 u34)
    exact c353 h u36 u35 u11 u25

theorem c678 : E m 1 2 3 → W m 498 2 3 → ¬ W m 509 2 0 → ¬ W m 490 2 1 → ¬ W m 497 2 1 → ¬ E m 1 1 2 → ¬ W m 498 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c58 h · a0)
    have u1 := yes (c352 h a0 a1 a6 ·)
    have u2 := (c319 h · a4 a5 u0)
    have u3 := (c347 h · u1)
    have u4 := yes (c350 h u1 · u3)
    have u5 := (c298 h · u2)
    have u6 := yes (c472 h u4 ·)
    have u7 := yes (c338 h · u5)
    have u8 := yes (c479 h u6 a3 a5 u0 ·)
    have u9 := yes (c339 h u7 a2 ·)
    exact c39 h u9 u8

theorem c679 : E m 2 1 2 → ¬ W m 509 3 0 → ¬ E m 2 2 3 → ¬ W m 505 3 0 → ¬ E m 0 1 2 → E m 3 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c103 h · a5)
    have u1 := (c362 h · u0)
    have u2 := (c358 h · u1 a2)
    have u3 := (c583 h · u0)
    have u4 := (c582 h · u3 a2)
    have u5 := (c654 h · u2 u4 a4)
    have u6 := (c336 h · u0)
    have u7 := (c330 h · u6 a2)
    have u8 := (c349 h · a4)
    have u9 := (c104 h · a5)
    have u10 := (c486 h · u0 u9)
    have u11 := (c451 h · u0 u9)
    have u12 := (c102 h · a5)
    have u13 := yes (c363 h · u12 u0)
    have u14 := (c69 h · a0)
    have u15 := (c72 h a0 ·)
    have u16 := (c73 h · a0)
    have u17 := (c325 h a0 u6 ·)
    have u18 := (c355 h a0 u1 ·)
    have u19 := (c446 h a0 u11 ·)
    have u20 := (c481 h a0 u10 ·)
    have u21 := (c340 h · a1 u14)
    have u22 := (c229 h · a3 u14 u16)
    have u23 := yes (c359 h · u13 u15 a2)
    have u24 := yes (c656 h · u22 u18 u5 u7 u4 a4)
    have u25 := (c678 h · u23 u21 u20 u17 u5 u8)
    have u26 := (c579 h · u4 u25)
    have u27 := yes (c577 h u26 ·)
    have u28 := (c30 h · u27)
    have u29 := (c108 h u27 ·)
    have u30 := yes (c439 h u27 ·)
    have u31 := yes (c125 h u29 u24 · u25)
    have u32 := (c441 h u31 u19 · u30)
    have u33 := yes (c117 h u31 u24 · u29)
    have u34 := yes (c440 h u32 a4 u28 ·)
    exact c107 h u34 u33

theorem c680 : ¬ W m 509 3 0 → ¬ W m 505 3 1 → ¬ E m 2 2 3 → W m 505 3 2 → ¬ E m 0 1 2 → E m 3 3 4 → ¬ W m 297 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c457 h · a4)
    have u1 := (c103 h · a5)
    have u2 := (c362 h · u1)
    have u3 := (c358 h · u2 a2)
    have u4 := (c583 h · u1)
    have u5 := (c582 h · u4 a2)
    have u6 := (c654 h · u3 u5 a4)
    have u7 := yes (c459 h u0 · u6)
    have u8 := (c673 h · a3)
    have u9 := (c679 h · a0 a2 u8 a4 a5)
    have u10 := yes (c461 h u7 · u9)
    have u11 := yes (c463 h u10 ·)
    have u12 := yes (c176 h u11 ·)
    exact c677 h u9 u11 u12 a0 a1 a2 a3 a4 a5 a6

theorem c681 : W m 505 3 1 → W m 505 3 2 → False :=
  by
    intro a0 a1
    have u0 := (c237 h · a0 a1)
    exact c239 h a0 u0

theorem c682 : ¬ W m 481 2 2 → E m 1 1 2 → ¬ E m 2 1 2 → E m 3 2 3 → ¬ W m 425 3 3 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c555 h a1 a0 ·)
    have u1 := (c556 h a1 a0 ·)
    have u2 := (c550 h · u0)
    have u3 := (c551 h · u1)
    have u4 := (c215 h · u2)
    exact c664 h a5 a2 u3 u4 a3 a4

theorem c683 : E m 0 0 2 → E m 2 2 4 → E m 1 1 2 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c248 h a0 ·)
    have u1 := yes (c420 h a0 ·)
    have u2 := yes (c253 h a2 · u0)
    have u3 := yes (c425 h a2 · u1)
    have u4 := yes (c259 h a1 · u2)
    have u5 := yes (c430 h a1 · u3)
    have u6 := yes (c264 h u4 ·)
    exact c435 h u6 u5

theorem c684 : ¬ E m 2 1 2 → E m 3 2 3 → ¬ E m 2 2 3 → ¬ W m 425 3 3 → ¬ E m 0 1 2 → ¬ W m 506 3 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c563 h a1 ·)
    have u1 := yes (c457 h · a4)
    have u2 := (c461 h · a5 a0)
    have u3 := yes (c459 h u1 u2 ·)
    have u4 := yes (c682 h · u3 a0 a1 a3 a4)
    have u5 := yes (c562 h u4 u0 a2 ·)
    have u6 := (c683 h · u5 u3)
    have u7 := yes (c664 h a4 a0 u6 · a1 a3)
    have u8 := yes (c215 h u7 ·)
    have u9 := yes (c247 h u8 ·)
    have u10 := yes (c419 h u8 ·)
    have u11 := yes (c252 h u3 · u9)
    have u12 := yes (c424 h u3 · u10)
    have u13 := yes (c259 h u5 · u11)
    have u14 := yes (c430 h u5 · u12)
    have u15 := yes (c264 h u13 ·)
    exact c435 h u15 u14

theorem c685 : E m 1 1 2 → ¬ W m 505 2 0 → ¬ W m 353 2 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c37 h · a0)
    have u1 := (c42 h · a0)
    have u2 := (c648 h a0 a2 ·)
    have u3 := (c649 h a0 a2 ·)
    have u4 := (c220 h · a1 u0 u1)
    have u5 := (c646 h · u2)
    have u6 := (c647 h · u3)
    exact c214 h u4 u5 u6

theorem c686 : ¬ E m 0 0 1 → ¬ W m 507 1 2 → ¬ E m 0 0 2 → ¬ W m 505 2 0 → ¬ W m 449 2 2 → ¬ W m 449 2 1 → ¬ W m 337 2 2 → ¬ W m 337 2 1 → ¬ W m 425 2 2 → ¬ W m 425 2 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := yes (c214 h · a0 a2)
    have u1 := (c662 h a0 a5 a7 a9 · a2)
    have u2 := (c218 h · u1 u0)
    have u3 := yes (c220 h u0 a3 u2 ·)
    have u4 := yes (c669 h a2 a3 a8 · u2 a0)
    have u5 := (c166 h u3 · a1)
    have u6 := (c301 h · u4)
    exact c661 h a2 u6 u5 a4 a6 a8 u2 a0

theorem c687 : ¬ E m 0 0 2 → E m 3 2 3 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c651 h a1 ·)
    have u1 := (c98 h · a1)
    have u2 := (c463 h · u1)
    have u3 := (c162 h a1 ·)
    have u4 := (c97 h · a1)
    have u5 := yes (c240 h · u4 u1)
    have u6 := (c653 h · a2 u5 u1 u3)
    have u7 := yes (c684 h · a1 u6 u3 a2 u2)
    have u8 := (c650 h u7 u0 ·)
    have u9 := (c672 h · u4)
    have u10 := (c73 h · u7)
    have u11 := (c69 h · u7)
    have u12 := (c229 h · u9 u11 u10)
    have u13 := (c685 h · u12 u8)
    have u14 := (c645 h a1 ·)
    have u15 := (c644 h u7 u14 ·)
    have u16 := (c397 h a1 ·)
    have u17 := (c393 h u7 u16 ·)
    have u18 := (c376 h a1 ·)
    have u19 := (c374 h u7 u18 ·)
    have u20 := (c261 h a1 ·)
    have u21 := (c257 h u7 u20 ·)
    have u22 := (c256 h u7 u20 ·)
    have u23 := (c197 h a1 ·)
    have u24 := (c192 h u7 u23 ·)
    have u25 := (c191 h u7 u23 ·)
    have u26 := (c161 h a1 ·)
    have u27 := (c159 h u7 u26 ·)
    have u28 := (c158 h u7 u26 ·)
    have u29 := (c136 h a1 ·)
    have u30 := (c127 h u7 u29 ·)
    have u31 := yes (c497 h a1 ·)
    have u32 := (c165 h · a0 a2)
    have u33 := (c490 h · a0 a2)
    have u34 := yes (c686 h · u32 a0 u12 u21 u22 u24 u25 u27 u28)
    have u35 := (c1 h u34 ·)
    have u36 := (c7 h u34 ·)
    have u37 := yes (c298 h u34 ·)
    have u38 := yes (c381 h u34 ·)
    have u39 := yes (c670 h u34 u15 u19 u27 u30 ·)
    have u40 := (c386 h · u17 u38)
    have u41 := yes (c332 h u39 ·)
    have u42 := (c494 h u33 · u40 u13)
    have u43 := (c335 h a1 · u41)
    have u44 := yes (c496 h u7 u31 · u42)
    have u45 := (c325 h u7 u43 ·)
    have u46 := yes (c319 h u37 u45 u13 ·)
    have u47 := yes (c493 h u46 u44 ·)
    have u48 := (c488 h · u47)
    exact c491 h u47 u35 u36 u48

theorem c688 : E m 1 2 4 → W m 468 1 2 → W m 369 1 2 → ¬ W m 468 2 2 → ¬ W m 369 2 2 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c373 h a0 a4 a2 ·)
    have u1 := (c590 h a0 a3 a1 ·)
    have u2 := (c371 h · u0)
    exact c589 h u1 u2

theorem c689 : E m 3 2 3 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1
    have u0 := (c97 h · a0)
    have u1 := (c98 h · a0)
    have u2 := (c162 h a0 ·)
    have u3 := (c376 h a0 ·)
    have u4 := (c563 h a0 ·)
    have u5 := (c568 h a0 ·)
    have u6 := yes (c575 h a0 ·)
    have u7 := (c592 h a0 ·)
    have u8 := yes (c240 h · u0 u1)
    have u9 := (c463 h · u1)
    have u10 := (c653 h · a1 u8 u1 u2)
    have u11 := yes (c684 h · a0 u10 u2 a1 u9)
    have u12 := (c81 h u11 ·)
    have u13 := (c82 h u11 ·)
    have u14 := (c559 h u11 u4 ·)
    have u15 := (c375 h u11 u3 ·)
    have u16 := (c567 h u11 u5 ·)
    have u17 := (c591 h · u7 u10 u12 u13)
    have u18 := yes (c687 h · a0 a1)
    have u19 := (c0 h · u18)
    have u20 := (c3 h u18 ·)
    have u21 := (c14 h u18 ·)
    have u22 := (c15 h u18 ·)
    have u23 := (c16 h u18 ·)
    have u24 := yes (c370 h u18 ·)
    have u25 := yes (c551 h u18 ·)
    have u26 := yes (c565 h u18 ·)
    have u27 := (c570 h · u19)
    have u28 := yes (c588 h · u21 u22 u23)
    have u29 := (c566 h · u16 u26)
    have u30 := (c573 h u27 · u29)
    have u31 := yes (c574 h u11 u6 u30 ·)
    have u32 := (c688 h · u28 u24 u17 u15)
    have u33 := yes (c557 h u25 u14 · u32)
    have u34 := yes (c572 h u33 u31 ·)
    have u35 := (c569 h · u34)
    exact c571 h u34 u20 u35 u21

theorem c690 : E m 0 0 2 → E m 2 1 2 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c689 h · a2)
    have u1 := (c362 h · u0)
    have u2 := (c356 h a1 u1 ·)
    have u3 := (c583 h · u0)
    have u4 := (c80 h a1 ·)
    have u5 := (c582 h · u3 u4)
    have u6 := (c654 h · u2 u5 a2)
    have u7 := (c355 h a1 u1 ·)
    have u8 := (c336 h · u0)
    have u9 := (c326 h a1 u8 ·)
    have u10 := (c84 h a1 ·)
    have u11 := (c83 h a1 ·)
    have u12 := (c82 h a1 ·)
    have u13 := (c81 h a1 ·)
    have u14 := (c113 h · a2)
    have u15 := (c14 h a0 ·)
    have u16 := (c210 h a0 ·)
    have u17 := yes (c266 h a0 ·)
    have u18 := yes (c300 h a0 ·)
    have u19 := yes (c505 h a0 ·)
    have u20 := (c221 h u16 ·)
    have u21 := yes (c320 h u18 u9 ·)
    have u22 := yes (c656 h · u20 u7 u6 u9 u5 a2)
    have u23 := yes (c120 h u21 u22 u14 ·)
    have u24 := (c110 h · u23)
    have u25 := yes (c114 h u23 · u15)
    have u26 := yes (c510 h · u24)
    have u27 := yes (c269 h u25 ·)
    have u28 := yes (c514 h u21 · u19 u26)
    have u29 := yes (c274 h u21 · u17 u27)
    have u30 := yes (c521 h u28 · u4 u13)
    have u31 := yes (c280 h u29 · u4 u13 u12 u11 u10)
    have u32 := yes (c524 h u30 u0 ·)
    exact c281 h u32 u31

theorem c691 : E m 1 2 3 → E m 2 1 2 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c690 h · a1 a2)
    have u1 := (c216 h · u0 a2)
    have u2 := (c165 h · u0 a2)
    have u3 := (c689 h · a2)
    have u4 := (c362 h · u3)
    have u5 := (c356 h a1 u4 ·)
    have u6 := (c583 h · u3)
    have u7 := (c80 h a1 ·)
    have u8 := (c582 h · u6 u7)
    have u9 := (c654 h · u5 u8 a2)
    have u10 := (c355 h a1 u4 ·)
    have u11 := (c336 h · u3)
    have u12 := (c325 h a1 u11 ·)
    have u13 := (c43 h · a0)
    have u14 := (c58 h · a0)
    have u15 := (c170 h u2 · u13 u9)
    have u16 := (c225 h u1 · u13 u9)
    have u17 := (c319 h · u12 u9 u14)
    have u18 := (c353 h · u10 u9 u14)
    have u19 := (c172 h a1 · u15)
    have u20 := (c227 h a1 · u16)
    have u21 := (c298 h · u17)
    have u22 := yes (c348 h u18 a2 ·)
    have u23 := (c175 h · u19)
    have u24 := (c215 h · u21)
    have u25 := (c27 h · u22)
    have u26 := yes (c657 h · u23)
    have u27 := yes (c305 h · u21 u0 u25)
    have u28 := yes (c228 h a1 u26 · u16)
    have u29 := (c659 h u27 u21 · u20 u11)
    exact c223 h u24 u28 u29

theorem c692 : ¬ E m 0 0 1 → ¬ E m 1 0 3 → ¬ E m 1 0 1 → ¬ E m 0 0 3 → ¬ W m 505 1 2 → ¬ E m 0 0 2 → ¬ E m 1 1 2 → ¬ W m 497 2 2 → E m 2 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c215 h · a0)
    have u1 := yes (c305 h · a0 a5 a3)
    have u2 := (c223 h u0 · a2)
    have u3 := (c311 h · a7 u1)
    have u4 := yes (c317 h u1 · a2 u3 a1)
    have u5 := (c225 h a4 · u3 a6)
    have u6 := (c658 h u4 ·)
    have u7 := (c228 h a8 · u2 u5)
    exact c657 h u7 u6

theorem c693 : E m 2 1 2 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1
    have u0 := (c689 h · a1)
    have u1 := (c583 h · u0)
    have u2 := (c362 h · u0)
    have u3 := (c336 h · u0)
    have u4 := (c80 h a0 ·)
    have u5 := (c326 h a0 u3 ·)
    have u6 := (c355 h a0 u2 ·)
    have u7 := (c356 h a0 u2 ·)
    have u8 := (c582 h · u1 u4)
    have u9 := (c654 h · u7 u8 a1)
    have u10 := (c690 h · a0 a1)
    have u11 := (c216 h · u10 a1)
    have u12 := (c691 h · a0 a1)
    have u13 := (c579 h · u8 u12)
    have u14 := yes (c577 h u13 ·)
    have u15 := (c28 h · u14)
    have u16 := (c30 h · u14)
    have u17 := yes (c270 h u14 ·)
    have u18 := yes (c508 h u14 ·)
    have u19 := yes (c348 h · a1 u16)
    have u20 := yes (c353 h u19 u6 u9 ·)
    have u21 := (c38 h · u20)
    have u22 := (c55 h · u20)
    have u23 := yes (c692 h · u22 u21 u15 u11 u10 u9 u5 a0)
    have u24 := yes (c265 h u23 ·)
    have u25 := yes (c504 h u23 ·)
    have u26 := yes (c273 h u20 · u24 u17)
    have u27 := yes (c513 h u20 · u25 u18)
    have u28 := yes (c275 h a0 · u26)
    have u29 := yes (c518 h a0 · u27)
    have u30 := (c281 h · u28)
    exact c524 h u29 u0 u30

theorem c694 : E m 1 1 3 → W m 426 1 1 → W m 490 1 1 → W m 482 1 1 → W m 297 1 1 → ¬ W m 500 2 2 → E m 3 1 2 → ¬ E m 2 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c485 h a6 ·)
    have u1 := (c148 h a6 ·)
    have u2 := (c58 h a0 ·)
    have u3 := yes (c116 h a0 · a3)
    have u4 := yes (c145 h a0 · a1)
    have u5 := (c579 h · a5 u2)
    have u6 := yes (c577 h u5 ·)
    have u7 := yes (c141 h u6 ·)
    have u8 := yes (c270 h u6 ·)
    have u9 := yes (c473 h u6 ·)
    have u10 := yes (c144 h a0 · a1 u7)
    have u11 := yes (c273 h a0 · a4 u8)
    have u12 := yes (c477 h a0 · a2 u9)
    have u13 := (c146 h · u1 u10 u4)
    have u14 := yes (c484 h u12 u0 a7 u13 ·)
    have u15 := (c90 h u14 ·)
    have u16 := yes (c277 h u14 · u11)
    have u17 := yes (c133 h u3 · u15)
    have u18 := (c283 h · u16)
    exact c138 h u17 u18

theorem c695 : E m 0 2 3 → W m 492 2 3 → W m 495 2 1 → E m 2 1 3 → ¬ E m 1 1 3 → W m 486 1 1 → ¬ E m 0 1 4 → ¬ E m 0 0 4 → ¬ W m 486 3 1 → ¬ E m 1 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c26 h a0 ·)
    have u1 := (c31 h a0 ·)
    have u2 := yes (c439 h a0 ·)
    have u3 := (c598 h · u0 u1)
    have u4 := (c284 h · a7 a6 u0 u1)
    have u5 := (c599 h · a1 u3)
    have u6 := (c285 h · a2 u4)
    have u7 := yes (c445 h u2 · u5)
    have u8 := yes (c443 h a5 · a9 a4 u6)
    exact c447 h a3 a8 u8 u7

theorem c696 : E m 1 0 4 → ¬ W m 427 2 0 → E m 1 2 3 → E m 2 1 3 → ¬ E m 1 1 3 → W m 490 1 1 → W m 427 1 0 → ¬ W m 490 3 1 → ¬ E m 1 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c64 h a0 ·)
    have u1 := (c616 h a0 a1 a6 ·)
    have u2 := yes (c479 h a5 · a8 a4 u0)
    have u3 := (c614 h · u1)
    have u4 := (c482 h a3 a7 u2 ·)
    have u5 := yes (c476 h · u3)
    exact c478 h a2 u4 u5

theorem c697 : E m 0 0 1 → ¬ W m 500 2 2 → ¬ E m 1 1 2 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c693 h · a3)
    have u1 := yes (c457 h · a3)
    have u2 := yes (c459 h u1 · a2)
    have u3 := yes (c461 h u2 · u0)
    have u4 := yes (c463 h u3 ·)
    have u5 := (c623 h u4 ·)
    have u6 := (c540 h u4 ·)
    have u7 := (c485 h u4 ·)
    have u8 := (c450 h u4 ·)
    have u9 := (c396 h u4 ·)
    have u10 := (c334 h u4 ·)
    have u11 := yes (c296 h u4 ·)
    have u12 := yes (c289 h u4 ·)
    have u13 := (c689 h · a3)
    have u14 := yes (c609 h · u13)
    have u15 := (c1 h a0 ·)
    have u16 := (c2 h a0 ·)
    have u17 := (c7 h a0 ·)
    have u18 := (c8 h a0 ·)
    have u19 := (c9 h a0 ·)
    have u20 := (c10 h a0 ·)
    have u21 := yes (c265 h a0 ·)
    have u22 := yes (c298 h a0 ·)
    have u23 := yes (c381 h a0 ·)
    have u24 := yes (c382 h a0 ·)
    have u25 := yes (c537 h a0 ·)
    have u26 := yes (c610 h a0 ·)
    have u27 := yes (c112 h · a3 u17 u18)
    have u28 := yes (c440 h · a3 u17 u18)
    have u29 := yes (c475 h · a3 u17 u18)
    have u30 := yes (c142 h · a3 u17 u18 u19 u20)
    have u31 := (c694 h · u30 u29 u27 u21 a1 u4 u0)
    have u32 := yes (c319 h u22 · a2 u31)
    have u33 := (c324 h · u10 u32)
    have u34 := yes (c329 h u32 u10 u0 ·)
    have u35 := yes (c288 h · u12 u33)
    have u36 := (c87 h u34 ·)
    have u37 := yes (c605 h · u14 u36)
    have u38 := (c695 h · u37 u35 u34 u31 u28 u18 u16 u8 a2)
    have u39 := yes (c577 h · u38)
    have u40 := (c292 h · u15 u17 u38)
    have u41 := yes (c579 h u39 a1 ·)
    have u42 := (c294 h u41 · u40)
    have u43 := (c43 h · u41)
    have u44 := (c56 h · u41)
    have u45 := yes (c295 h u42 u11 · u0)
    have u46 := (c391 h u45 u9 ·)
    have u47 := (c539 h u45 u6 ·)
    have u48 := (c620 h u45 u5 ·)
    have u49 := (c696 h · u48 u41 u34 u31 u29 u26 u7 a2)
    have u50 := (c385 h · u46 u23 u24)
    exact c538 h u25 u47 u50 u43 u44 u49

theorem c698 : E m 3 3 4 → E m 1 0 1 → E m 2 1 3 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c198 h a0 ·)
    have u1 := (c282 h a0 ·)
    have u2 := (c433 h a0 ·)
    have u3 := (c193 h a2 u0 ·)
    have u4 := (c276 h a2 u1 ·)
    have u5 := (c428 h a2 u2 ·)
    have u6 := (c184 h a1 u3 ·)
    have u7 := (c271 h a1 u4 ·)
    have u8 := (c423 h a1 u5 ·)
    have u9 := (c180 h · u6)
    have u10 := (c181 h · u6)
    have u11 := (c267 h · u7)
    have u12 := (c268 h · u7)
    exact c422 h u8 a3 a4 u11 u9 u12 u10

theorem c699 : ¬ E m 0 1 3 → ¬ E m 1 1 3 → ¬ E m 0 0 1 → ¬ E m 1 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c338 h · a2)
    have u1 := (c693 h · a5)
    have u2 := yes (c457 h · a5)
    have u3 := yes (c459 h u2 · a3)
    have u4 := yes (c461 h u3 · u1)
    have u5 := yes (c463 h u4 ·)
    have u6 := (c93 h · u5)
    have u7 := (c341 h · u6)
    have u8 := (c360 h u5 ·)
    have u9 := (c689 h · a5)
    have u10 := yes (c609 h · u9)
    have u11 := yes (c348 h · a5 a0)
    have u12 := yes (c353 h u11 · a3 a1)
    have u13 := yes (c357 h u12 u8 u1 ·)
    have u14 := (c70 h · u13)
    have u15 := (c87 h u13 ·)
    have u16 := (c88 h u13 ·)
    have u17 := (c340 h · u7 u14)
    have u18 := yes (c605 h · u10 u15)
    have u19 := yes (c339 h u0 u17 ·)
    have u20 := (c39 h u19 ·)
    have u21 := (c698 h · u19 u13 a2 a4)
    have u22 := (c138 h · u21)
    have u23 := (c345 h · u21)
    have u24 := (c129 h u13 u22 ·)
    have u25 := (c344 h · u23 u16)
    have u26 := (c122 h · u24 a3 a1 u20)
    have u27 := yes (c112 h u26 a5 a0 ·)
    have u28 := (c33 h u27 ·)
    have u29 := (c34 h u27 ·)
    have u30 := (c598 h · u28 u29)
    have u31 := yes (c342 h · u29)
    have u32 := (c599 h · u18 u30)
    exact c343 h u31 u25 u32

theorem c700 : E m 0 1 3 → ¬ E m 0 0 1 → ¬ W m 500 2 2 → E m 3 1 2 → ¬ E m 0 0 2 → ¬ E m 2 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c658 h · a3)
    have u1 := (c622 h a3 ·)
    have u2 := (c334 h a3 ·)
    have u3 := (c27 h · a0)
    have u4 := (c30 h a0 ·)
    have u5 := yes (c612 h a0 ·)
    have u6 := yes (c613 h a0 ·)
    have u7 := yes (c305 h · a1 a4 u3)
    have u8 := yes (c577 h · u4)
    have u9 := yes (c579 h u8 a2 ·)
    have u10 := (c43 h · u9)
    have u11 := (c56 h · u9)
    have u12 := yes (c618 h u9 · u6)
    have u13 := yes (c317 h u7 u0 · u10 u11)
    have u14 := yes (c615 h u13 · u5)
    have u15 := yes (c310 h u13 · u7)
    have u16 := (c621 h · u1 u14 u12)
    exact c329 h u15 u2 a5 u16

theorem c701 : ¬ W m 500 2 2 → ¬ E m 1 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c689 h · a3)
    have u1 := (c693 h · a3)
    have u2 := yes (c457 h · a3)
    have u3 := yes (c459 h u2 · a1)
    have u4 := yes (c461 h u3 · u1)
    have u5 := yes (c463 h u4 ·)
    have u6 := (c99 h u5 ·)
    have u7 := (c608 h · u0 u6)
    have u8 := (c96 h · u5)
    have u9 := (c93 h · u5)
    have u10 := (c177 h · u9 u8)
    have u11 := (c341 h · u9)
    have u12 := yes (c176 h u5 ·)
    have u13 := yes (c164 h · a3)
    have u14 := yes (c169 h u13 · a1)
    have u15 := (c336 h · u0)
    have u16 := (c697 h · a0 a1 a3)
    have u17 := (c215 h · u16)
    have u18 := (c700 h · u16 a0 u5 a2 u1)
    have u19 := yes (c699 h u18 · u16 a1 a2 a3)
    have u20 := (c38 h · u19)
    have u21 := (c58 h u19 ·)
    have u22 := (c59 h u19 ·)
    have u23 := (c223 h u17 · u20)
    have u24 := (c579 h · a0 u21)
    have u25 := yes (c676 h a2 · u23 u1 u12 u11 a1 a3)
    have u26 := yes (c577 h u24 ·)
    have u27 := (c44 h u25 ·)
    have u28 := yes (c593 h u26 ·)
    have u29 := yes (c594 h u26 ·)
    have u30 := yes (c675 h u26 u16 u23 u10 u11 u14 ·)
    have u31 := yes (c600 h u28 · u21 u27)
    have u32 := yes (c601 h u29 · u22)
    have u33 := yes (c330 h u30 u15 ·)
    exact c604 h u33 u7 u31 u32

theorem c702 : W m 492 2 3 → ¬ E m 0 1 3 → E m 1 1 3 → ¬ W m 490 2 1 → ¬ E m 1 2 4 → ¬ E m 1 2 3 → ¬ E m 0 2 3 → E m 2 2 3 → ¬ W m 492 3 2 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := yes (c602 h · a0 a5)
    have u1 := (c604 h a7 a8 · a0)
    have u2 := (c595 h · u0)
    have u3 := (c600 h · u1 a5 a4)
    have u4 := yes (c476 h · u2)
    have u5 := yes (c596 h u3 a6 ·)
    have u6 := (c477 h a2 a3 · u4)
    have u7 := (c33 h · u5)
    exact c475 h u6 a9 a1 u7

theorem c703 : E m 0 3 4 → ¬ W m 485 2 0 → ¬ E m 0 0 1 → E m 1 0 2 → ¬ E m 0 2 3 → ¬ E m 0 0 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c29 h · a0)
    have u1 := (c32 h · a0)
    have u2 := (c35 h · a0)
    have u3 := yes (c541 h · a2 a5 u0 u1)
    have u4 := yes (c542 h · a4 u2)
    exact c543 h a3 a1 u3 u4

theorem c704 : E m 1 1 3 → W m 492 1 3 → W m 490 1 3 → ¬ W m 490 2 1 → ¬ E m 1 2 4 → ¬ E m 1 2 3 → ¬ E m 0 2 3 → E m 2 2 3 → ¬ W m 492 3 2 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c59 h a0 ·)
    have u1 := (c477 h a0 a3 · a2)
    have u2 := yes (c601 h a1 · u0)
    have u3 := (c472 h · u1)
    exact c702 h u2 u3 a0 a3 a4 a5 a6 a7 a8 a9

theorem c705 : ¬ E m 0 0 1 → ¬ E m 1 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c165 h · a2 a3)
    have u1 := (c693 h · a3)
    have u2 := yes (c457 h · a3)
    have u3 := yes (c459 h u2 · a1)
    have u4 := yes (c461 h u3 · u1)
    have u5 := yes (c463 h u4 ·)
    have u6 := yes (c176 h u5 ·)
    have u7 := (c689 h · a3)
    have u8 := (c583 h · u7)
    have u9 := yes (c701 h · a1 a2 a3)
    have u10 := yes (c582 h u9 u8 ·)
    have u11 := (c74 h · u10)
    have u12 := yes (c174 h · u6 u11 u1)
    have u13 := yes (c170 h u0 u12 · a1)
    have u14 := (c44 h u13 ·)
    have u15 := (c36 h · u13)
    have u16 := yes (c580 h · u9)
    have u17 := (c581 h u10 u8 u9 ·)
    have u18 := (c578 h · u17 u16)
    have u19 := (c87 h · u10)
    have u20 := (c576 h · u16)
    have u21 := (c99 h u5 ·)
    have u22 := (c608 h · u7 u21)
    have u23 := (c93 h · u5)
    have u24 := (c341 h · u23)
    have u25 := (c622 h u5 ·)
    have u26 := (c545 h u5 ·)
    have u27 := (c522 h u5 ·)
    have u28 := (c485 h u5 ·)
    have u29 := yes (c338 h · a0)
    have u30 := yes (c339 h u29 · u15)
    have u31 := yes (c340 h u30 u24 ·)
    have u32 := (c71 h u31 ·)
    have u33 := (c544 h u31 u26 ·)
    have u34 := (c619 h u31 u25 ·)
    have u35 := (c484 h · u28 u1 u19 u32)
    have u36 := (c703 h · u33 a0 u13 u20 a2)
    have u37 := yes (c476 h · u36)
    have u38 := yes (c510 h · u36)
    have u39 := yes (c597 h · u36)
    have u40 := (c704 h · u39 u37 u35 u14 u18 u20 u10 u22 a3)
    have u41 := yes (c699 h · u40 a0 a1 a2 a3)
    have u42 := (c27 h · u41)
    have u43 := yes (c472 h u41 ·)
    have u44 := yes (c612 h u41 ·)
    have u45 := yes (c479 h u43 u35 a1 u40 ·)
    have u46 := (c66 h u45 ·)
    have u47 := (c617 h u45 u34 u44 ·)
    have u48 := yes (c517 h u38 · u46)
    have u49 := (c611 h · u47)
    have u50 := (c519 h u10 u27 · u48)
    have u51 := yes (c509 h · a0 a2 u42 u49)
    exact c512 h u13 u50 u51

theorem c706 : ¬ E m 1 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c165 h · a1 a2)
    have u1 := (c693 h · a2)
    have u2 := (c689 h · a2)
    have u3 := (c583 h · u2)
    have u4 := yes (c457 h · a2)
    have u5 := yes (c459 h u4 · a0)
    have u6 := yes (c461 h u5 · u1)
    have u7 := yes (c463 h u6 ·)
    have u8 := yes (c176 h u7 ·)
    have u9 := (c334 h u7 ·)
    have u10 := (c396 h u7 ·)
    have u11 := yes (c701 h · a0 a1 a2)
    have u12 := yes (c582 h u11 u3 ·)
    have u13 := (c74 h · u12)
    have u14 := (c87 h · u12)
    have u15 := yes (c174 h · u8 u13 u1)
    have u16 := (c329 h · u9 u1 u14)
    have u17 := yes (c170 h u0 u15 · a0)
    have u18 := yes (c705 h · a0 a1 a2)
    have u19 := yes (c298 h u18 ·)
    have u20 := yes (c381 h u18 ·)
    have u21 := yes (c382 h u18 ·)
    have u22 := yes (c319 h u19 u16 a0 ·)
    have u23 := yes (c386 h u17 · u20)
    have u24 := yes (c390 h u22 · u21)
    exact c394 h u12 u10 u23 u24

theorem c707 : E m 0 0 1 → E m 2 2 3 → E m 1 1 2 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c178 h a0 ·)
    have u1 := yes (c247 h a0 ·)
    have u2 := yes (c419 h a0 ·)
    have u3 := yes (c187 h a2 · u0)
    have u4 := yes (c252 h a2 · u1)
    have u5 := yes (c424 h a2 · u2)
    have u6 := yes (c195 h a1 · u3)
    have u7 := yes (c258 h a1 · u4)
    have u8 := yes (c429 h a1 · u5)
    have u9 := (c198 h · u6)
    have u10 := yes (c263 h u7 u9 ·)
    exact c434 h u10 u8

theorem c708 : E m 0 2 4 → ¬ W m 482 1 1 → W m 482 2 4 → ¬ W m 246 3 2 → E m 2 2 3 → E m 1 1 2 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c50 h a5 ·)
    have u1 := (c41 h a5 ·)
    have u2 := (c33 h · a0)
    have u3 := (c109 h a0 ·)
    have u4 := yes (c466 h a0 ·)
    have u5 := yes (c467 h a0 ·)
    have u6 := yes (c112 h a1 a6 · u2)
    have u7 := yes (c126 h u3 a2 u1 u0 ·)
    have u8 := yes (c468 h a5 · u4)
    have u9 := yes (c465 h u6 ·)
    have u10 := yes (c469 h u7 · u9 u5)
    exact c470 h a4 a3 u8 u10

theorem c709 : ¬ E m 3 3 4 → E m 2 2 3 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c165 h · a2 a3)
    have u1 := yes (c706 h · a2 a3)
    have u2 := (c167 h u1 · u0)
    have u3 := (c693 h · a3)
    have u4 := (c74 h · a1)
    have u5 := (c216 h · a2 a3)
    have u6 := (c707 h · a1 u1)
    have u7 := (c215 h · u6)
    have u8 := (c219 h u1 · u7 u5)
    have u9 := (c233 h u8 · u4 u3)
    have u10 := yes (c657 h u9 ·)
    have u11 := yes (c175 h u10 ·)
    have u12 := yes (c173 h u2 u11 ·)
    have u13 := (c71 h u12 ·)
    have u14 := (c658 h · u10)
    have u15 := (c471 h u10 ·)
    have u16 := (c99 h u10 ·)
    have u17 := (c95 h u10 ·)
    have u18 := (c89 h a1 ·)
    have u19 := (c85 h a1 ·)
    have u20 := (c50 h u1 ·)
    have u21 := (c49 h u1 ·)
    have u22 := (c42 h · u1)
    have u23 := (c37 h · u1)
    have u24 := (c138 h · a0)
    have u25 := (c532 h · a0)
    have u26 := yes (c139 h · u17 u16 a0)
    have u27 := (c130 h a1 u24 ·)
    have u28 := (c531 h · u25 u18)
    have u29 := (c530 h a1 u25 ·)
    have u30 := yes (c134 h · u26 u13 u19 u18)
    have u31 := (c115 h u1 u27 ·)
    have u32 := (c528 h · u29 u21 u20)
    have u33 := (c708 h · u31 u30 u15 a1 u1 a3)
    have u34 := yes (c526 h u32 · u33)
    have u35 := (c28 h · u34)
    have u36 := yes (c525 h u34 ·)
    have u37 := yes (c305 h · u6 a2 u35)
    have u38 := yes (c529 h u36 u28 ·)
    have u39 := yes (c317 h u37 u14 u23 u22 ·)
    exact c57 h u39 u38

theorem c710 : E m 2 2 3 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c706 h · a1 a2)
    have u1 := (c54 h u0 ·)
    have u2 := (c53 h u0 ·)
    have u3 := (c52 h u0 ·)
    have u4 := (c51 h u0 ·)
    have u5 := (c50 h u0 ·)
    have u6 := (c49 h u0 ·)
    have u7 := (c40 h u0 ·)
    have u8 := (c216 h · a1 a2)
    have u9 := (c307 h · a1 a2)
    have u10 := (c693 h · a2)
    have u11 := (c689 h · a2)
    have u12 := (c74 h · a0)
    have u13 := (c707 h · a0 u0)
    have u14 := (c215 h · u13)
    have u15 := (c306 h · u13)
    have u16 := (c219 h u0 · u14 u8)
    have u17 := (c313 h u0 · u15 u9)
    have u18 := (c233 h u16 · u12 u10)
    have u19 := yes (c657 h u18 ·)
    have u20 := (c94 h u19 ·)
    have u21 := yes (c709 h · a0 a1 a2)
    have u22 := (c100 h · u21)
    have u23 := (c207 h u21 ·)
    have u24 := (c282 h u21 ·)
    have u25 := (c405 h u21 ·)
    have u26 := (c639 h u21 ·)
    have u27 := yes (c337 h · u22 u20 u11)
    have u28 := (c205 h a0 u23 ·)
    have u29 := (c278 h a0 u24 ·)
    have u30 := (c404 h a0 u25 ·)
    have u31 := (c635 h a0 u26 ·)
    have u32 := yes (c328 h a0 u27 u17 ·)
    have u33 := (c204 h · u28 u6 u5 u4 u3 u2 u1)
    have u34 := (c403 h · u30 u6 u5 u4 u3 u2 u1)
    have u35 := (c634 h · u31 u6 u5 u4)
    have u36 := (c199 h · u33)
    have u37 := (c399 h · u34)
    have u38 := yes (c632 h u35 · u36 u37)
    have u39 := yes (c270 h u38 ·)
    have u40 := (c304 h u38 ·)
    have u41 := (c272 h · u29 u39)
    exact c322 h u40 u32 u41 u7 u6

theorem c711 : ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1
    have u0 := (c689 h · a1)
    have u1 := (c583 h · u0)
    have u2 := (c362 h · u0)
    have u3 := yes (c706 h · a0 a1)
    have u4 := (c710 h · a0 a1)
    have u5 := (c358 h · u2 u4)
    have u6 := (c582 h · u1 u4)
    exact c654 h u3 u5 u6 a1

theorem c712 : E m 3 3 4 → ¬ E m 2 2 3 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c693 h · a2)
    have u1 := yes (c457 h · a2)
    have u2 := yes (c711 h · a2)
    have u3 := yes (c300 h u2 ·)
    have u4 := (c689 h · a2)
    have u5 := (c336 h · u4)
    have u6 := (c330 h · u5 a1)
    have u7 := (c312 h · u6 u3)
    have u8 := yes (c459 h u1 · u7)
    have u9 := yes (c461 h u8 · u0)
    have u10 := yes (c463 h u9 ·)
    have u11 := (c93 h · u10)
    have u12 := (c341 h · u11)
    have u13 := yes (c211 h u2 ·)
    have u14 := yes (c224 h u13 ·)
    have u15 := yes (c232 h u14 ·)
    have u16 := (c681 h · u15)
    have u17 := (c283 h a0 ·)
    exact c680 h u12 u16 a1 u15 a2 a0 u17

theorem c713 : ¬ E m 2 2 3 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1
    have u0 := yes (c711 h · a1)
    have u1 := (c15 h u0 ·)
    have u2 := (c14 h u0 ·)
    have u3 := yes (c526 h · u2 u1)
    have u4 := yes (c420 h u0 ·)
    have u5 := yes (c300 h u0 ·)
    have u6 := yes (c248 h u0 ·)
    have u7 := (c689 h · a1)
    have u8 := (c336 h · u7)
    have u9 := (c330 h · u8 a0)
    have u10 := yes (c320 h u5 u9 ·)
    have u11 := yes (c254 h u10 · u6)
    have u12 := yes (c426 h u10 · u4)
    have u13 := yes (c527 h u10 · u3)
    have u14 := (c712 h · a0 a1)
    have u15 := (c532 h · u14)
    have u16 := yes (c531 h u13 u15 ·)
    have u17 := yes (c260 h u16 · u11)
    have u18 := yes (c431 h u16 · u12)
    have u19 := yes (c264 h u17 ·)
    exact c435 h u19 u18

theorem c714 : ¬ E m 3 3 4 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1
    have u0 := yes (c713 h · a1)
    have u1 := (c89 h u0 ·)
    have u2 := (c85 h u0 ·)
    have u3 := yes (c711 h · a1)
    have u4 := (c15 h u3 ·)
    have u5 := (c14 h u3 ·)
    have u6 := yes (c526 h · u5 u4)
    have u7 := yes (c551 h u3 ·)
    have u8 := (c693 h · a1)
    have u9 := yes (c457 h · a1)
    have u10 := (c113 h · a1)
    have u11 := (c138 h · a0)
    have u12 := (c345 h · a0)
    have u13 := (c532 h · a0)
    have u14 := (c564 h · a0)
    have u15 := (c131 h u0 u11 ·)
    have u16 := (c344 h · u12 u1)
    have u17 := (c531 h · u13 u1)
    have u18 := (c530 h u0 u13 ·)
    have u19 := (c560 h u0 u14 ·)
    have u20 := (c527 h · u17 u6)
    have u21 := yes (c528 h u6 u18 u20 ·)
    have u22 := (c556 h · u19 u7)
    have u23 := (c65 h · u21)
    have u24 := (c67 h u21 ·)
    have u25 := yes (c459 h u9 · u22)
    have u26 := (c124 h · u15 u24)
    have u27 := (c343 h · u16 u24)
    have u28 := yes (c461 h u25 · u8)
    have u29 := (c106 h · u26)
    have u30 := yes (c342 h u27 ·)
    have u31 := yes (c463 h u28 ·)
    have u32 := (c34 h · u30)
    have u33 := (c111 h u30 ·)
    have u34 := yes (c474 h u30 ·)
    have u35 := (c95 h u31 ·)
    have u36 := (c99 h u31 ·)
    have u37 := (c485 h u31 ·)
    have u38 := yes (c112 h · a1 u29 u32)
    have u39 := yes (c475 h · a1 u29 u32)
    have u40 := (c121 h u21 · u10 u33)
    have u41 := yes (c480 h u34 ·)
    have u42 := yes (c139 h · u35 u36 a0)
    have u43 := (c116 h · u15 u38)
    have u44 := yes (c479 h u39 · u22 u43 u23)
    have u45 := (c483 h · u37 u44 u41)
    exact c134 h u40 u42 u45 u2 u1

theorem c715 : E m 1 2 4 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1
    have u0 := yes (c713 h · a1)
    have u1 := (c693 h · a1)
    have u2 := yes (c457 h · a1)
    have u3 := yes (c711 h · a1)
    have u4 := yes (c179 h u3 ·)
    have u5 := yes (c714 h · a1)
    have u6 := (c198 h u5 ·)
    have u7 := (c195 h u0 u6 ·)
    have u8 := (c188 h · u7 u4)
    have u9 := yes (c459 h u2 · u8)
    have u10 := yes (c461 h u9 · u1)
    have u11 := yes (c463 h u10 ·)
    have u12 := yes (c290 h u11 ·)
    have u13 := yes (c287 h u0 u12 ·)
    have u14 := (c15 h u3 ·)
    have u15 := (c4 h u3 ·)
    have u16 := (c190 h a0 u7 u4 ·)
    have u17 := yes (c286 h a0 u13 ·)
    have u18 := (c182 h · u16)
    have u19 := (c183 h · u16)
    exact c284 h u17 u15 u18 u14 u19

theorem c716 : ¬ E m 0 1 2 → False :=
  by
    intro a0
    have u0 := yes (c711 h · a0)
    have u1 := (c14 h u0 ·)
    have u2 := (c15 h u0 ·)
    have u3 := (c16 h u0 ·)
    have u4 := (c17 h u0 ·)
    have u5 := (c18 h u0 ·)
    have u6 := (c19 h u0 ·)
    have u7 := yes (c179 h u0 ·)
    have u8 := yes (c248 h u0 ·)
    have u9 := yes (c452 h u0 ·)
    have u10 := yes (c401 h · u1 u2 u3 u4 u5 u6)
    have u11 := yes (c713 h · a0)
    have u12 := yes (c714 h · a0)
    have u13 := (c198 h u12 ·)
    have u14 := (c262 h u12 ·)
    have u15 := (c405 h u12 ·)
    have u16 := (c456 h u12 ·)
    have u17 := (c196 h u11 u13 ·)
    have u18 := (c258 h u11 u14 ·)
    have u19 := (c404 h u11 u15 ·)
    have u20 := (c455 h u11 u16 ·)
    have u21 := (c189 h · u17 u7)
    have u22 := (c715 h · a0)
    have u23 := yes (c255 h u8 u18 u21 u22 ·)
    have u24 := (c402 h u23 u19 u10 ·)
    have u25 := (c454 h u23 u20 u9 ·)
    have u26 := (c400 h · u24)
    exact c453 h u25 u26

theorem c717 : E m 0 0 1 → False :=
  by
    intro a0
    have u0 := yes (c716 h ·)
    exact c6 h a0 u0

theorem c718 : E m 0 1 3 → False :=
  by
    intro a0
    have u0 := yes (c716 h ·)
    exact c11 h u0 a0

theorem c719 : E m 0 1 4 → False :=
  by
    intro a0
    have u0 := yes (c716 h ·)
    exact c12 h u0 a0

theorem c720 : E m 0 0 2 → False :=
  by
    intro a0
    have u0 := yes (c716 h ·)
    exact c13 h a0 u0

theorem c721 : E m 0 2 3 → False :=
  by
    intro a0
    have u0 := yes (c716 h ·)
    exact c20 h u0 a0

theorem c722 : E m 0 2 4 → False :=
  by
    intro a0
    have u0 := yes (c716 h ·)
    exact c21 h u0 a0

theorem c723 : E m 0 2 5 → False :=
  by
    intro a0
    have u0 := yes (c716 h ·)
    exact c22 h u0 a0

theorem c724 : E m 0 2 6 → False :=
  by
    intro a0
    have u0 := yes (c716 h ·)
    exact c23 h u0 a0

theorem c725 : E m 0 2 7 → False :=
  by
    intro a0
    have u0 := yes (c716 h ·)
    exact c24 h u0 a0

theorem c726 : E m 0 2 8 → False :=
  by
    intro a0
    have u0 := yes (c716 h ·)
    exact c25 h u0 a0

theorem c727 : ¬ W m 482 1 2 → False :=
  by
    intro a0
    have u0 := yes (c716 h ·)
    exact c105 h u0 a0

theorem c728 : W m 505 1 1 → False :=
  by
    intro a0
    have u0 := yes (c716 h ·)
    exact c212 h u0 a0

theorem c729 : W m 505 1 2 → False :=
  by
    intro a0
    have u0 := yes (c716 h ·)
    exact c213 h u0 a0

theorem c730 : W m 491 1 1 → False :=
  by
    intro a0
    have u0 := yes (c716 h ·)
    exact c241 h u0 a0

theorem c731 : W m 497 1 1 → False :=
  by
    intro a0
    have u0 := yes (c716 h ·)
    exact c302 h u0 a0

theorem c732 : W m 497 1 2 → False :=
  by
    intro a0
    have u0 := yes (c716 h ·)
    exact c303 h u0 a0

theorem c733 : ¬ W m 498 1 2 → False :=
  by
    intro a0
    have u0 := yes (c716 h ·)
    exact c346 h u0 a0

theorem c734 : ¬ W m 419 1 2 → False :=
  by
    intro a0
    have u0 := yes (c716 h ·)
    exact c383 h u0 a0

theorem c735 : ¬ W m 226 1 2 → False :=
  by
    intro a0
    have u0 := yes (c716 h ·)
    exact c410 h u0 a0

theorem c736 : ¬ W m 486 1 1 → False :=
  by
    intro a0
    have u0 := yes (c716 h ·)
    exact c437 h u0 a0

theorem c737 : ¬ W m 486 1 2 → False :=
  by
    intro a0
    have u0 := yes (c716 h ·)
    exact c438 h u0 a0

theorem c738 : ¬ W m 418 1 2 → False :=
  by
    intro a0
    have u0 := yes (c716 h ·)
    exact c499 h u0 a0

theorem c739 : W m 489 1 2 → False :=
  by
    intro a0
    have u0 := yes (c716 h ·)
    exact c506 h u0 a0

theorem c740 : ¬ W m 162 1 2 → False :=
  by
    intro a0
    have u0 := yes (c716 h ·)
    exact c533 h u0 a0

theorem c741 : ¬ W m 505 1 0 → False :=
  by
    intro a0
    have u0 := (c717 h ·)
    have u1 := (c720 h ·)
    exact c214 h a0 u0 u1

theorem c742 : ¬ W m 468 1 2 → False :=
  by
    intro a0
    have u0 := (c721 h ·)
    have u1 := (c722 h ·)
    have u2 := (c723 h ·)
    exact c588 h a0 u0 u1 u2

theorem c743 : ¬ W m 452 1 2 → False :=
  by
    intro a0
    have u0 := (c723 h ·)
    have u1 := (c722 h ·)
    have u2 := (c721 h ·)
    exact c632 h a0 u2 u1 u0

theorem c744 : ¬ W m 212 1 2 → False :=
  by
    intro a0
    have u0 := (c726 h ·)
    have u1 := (c721 h ·)
    have u2 := (c722 h ·)
    have u3 := (c723 h ·)
    have u4 := (c724 h ·)
    have u5 := (c725 h ·)
    exact c201 h a0 u1 u2 u3 u4 u5 u0

theorem c745 : ¬ W m 244 1 2 → False :=
  by
    intro a0
    have u0 := (c726 h ·)
    have u1 := (c721 h ·)
    have u2 := (c722 h ·)
    have u3 := (c723 h ·)
    have u4 := (c724 h ·)
    have u5 := (c725 h ·)
    exact c365 h a0 u1 u2 u3 u4 u5 u0

theorem c746 : ¬ W m 228 1 2 → False :=
  by
    intro a0
    have u0 := (c726 h ·)
    have u1 := (c721 h ·)
    have u2 := (c722 h ·)
    have u3 := (c723 h ·)
    have u4 := (c724 h ·)
    have u5 := (c725 h ·)
    exact c401 h a0 u1 u2 u3 u4 u5 u0

theorem c747 : ¬ W m 196 1 2 → False :=
  by
    intro a0
    have u0 := (c726 h ·)
    have u1 := (c721 h ·)
    have u2 := (c722 h ·)
    have u3 := (c723 h ·)
    have u4 := (c724 h ·)
    have u5 := (c725 h ·)
    exact c628 h a0 u1 u2 u3 u4 u5 u0

theorem c748 : E m 2 2 3 → ¬ W m 489 1 4 → ¬ W m 492 1 4 → ¬ E m 1 2 4 → ¬ E m 1 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c727 h ·)
    have u1 := yes (c735 h ·)
    have u2 := yes (c743 h ·)
    have u3 := (c739 h ·)
    have u4 := yes (c123 h u0 · a4 a3)
    have u5 := (c85 h a0 ·)
    have u6 := (c89 h a0 ·)
    have u7 := yes (c130 h a0 · u4)
    have u8 := yes (c138 h u7 ·)
    have u9 := (c417 h u8 ·)
    have u10 := yes (c523 h u8 ·)
    have u11 := yes (c607 h u8 ·)
    have u12 := (c639 h u8 ·)
    have u13 := (c416 h a0 u9 ·)
    have u14 := yes (c606 h · u11 u5 u6)
    have u15 := (c635 h a0 u12 ·)
    have u16 := (c411 h · u13 u1)
    have u17 := yes (c603 h a2 u14 a3 ·)
    have u18 := yes (c634 h u2 u15 a4 a3 ·)
    have u19 := (c515 h u17 · a1)
    have u20 := (c45 h · u18)
    have u21 := yes (c520 h a0 u10 · u19)
    exact c516 h u3 u21 u20 u16

theorem c749 : ¬ E m 0 0 4 → ¬ E m 0 3 4 → ¬ E m 1 2 4 → ¬ E m 1 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c733 h ·)
    have u1 := yes (c727 h ·)
    have u2 := (c719 h ·)
    have u3 := (c722 h ·)
    have u4 := yes (c741 h ·)
    have u5 := (c730 h ·)
    have u6 := (c546 h · u2 u3 a1)
    have u7 := (c598 h · u3 a1)
    have u8 := yes (c342 h · a1)
    have u9 := yes (c123 h u1 · a3 a2)
    have u10 := yes (c354 h u0 · a3)
    have u11 := (c242 h · a0 u2 u3 a1)
    have u12 := (c511 h · a0 u2 u3 a1)
    have u13 := (c748 h · u12 u7 a2 a3)
    have u14 := yes (c358 h u10 · u13)
    have u15 := (c361 h · u14)
    have u16 := yes (c362 h u14 ·)
    have u17 := (c239 h · u15)
    have u18 := (c103 h u16 ·)
    have u19 := (c136 h u16 ·)
    have u20 := yes (c246 h u16 ·)
    have u21 := yes (c549 h u16 ·)
    have u22 := (c345 h · u18)
    have u23 := (c128 h · u19 u9)
    have u24 := yes (c132 h u9 u19 u13 ·)
    have u25 := (c231 h · u17 u23)
    have u26 := (c91 h u24 ·)
    have u27 := (c218 h · u25 u4)
    have u28 := (c344 h · u22 u26)
    have u29 := (c244 h u5 · u27)
    have u30 := yes (c343 h u8 u28 ·)
    have u31 := (c547 h u30 · u6)
    have u32 := (c243 h u30 · u11)
    have u33 := yes (c548 h u31 u21 · u13)
    exact c245 h u33 u20 u29 u32

theorem c750 : W m 498 3 2 → ¬ E m 1 0 2 → W m 482 2 2 → ¬ E m 1 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c745 h ·)
    have u1 := yes (c727 h ·)
    have u2 := yes (c742 h ·)
    have u3 := (c728 h ·)
    have u4 := yes (c734 h ·)
    have u5 := (c729 h ·)
    have u6 := (c361 h · a0)
    have u7 := yes (c362 h a0 ·)
    have u8 := yes (c657 h · u6)
    have u9 := (c136 h u7 ·)
    have u10 := (c666 h · a3 u0 u2 u1 u7)
    have u11 := (c128 h · u9 a2)
    have u12 := (c665 h · u4 u5 u11 u3 u7)
    have u13 := yes (c233 h · u8 u10 u11)
    exact c225 h u5 u13 a1 u12

theorem c751 : ¬ E m 1 0 2 → E m 0 0 4 → ¬ E m 1 2 4 → ¬ E m 1 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c733 h ·)
    have u1 := yes (c727 h ·)
    have u2 := yes (c737 h ·)
    have u3 := (c721 h ·)
    have u4 := (c718 h ·)
    have u5 := yes (c735 h ·)
    have u6 := yes (c736 h ·)
    have u7 := (c732 h ·)
    have u8 := (c5 h · a1)
    have u9 := (c308 h · u8 u4 u3)
    have u10 := yes (c180 h a1 ·)
    have u11 := yes (c444 h u2 · a3 a2)
    have u12 := yes (c123 h u1 · a3 a2)
    have u13 := yes (c354 h u0 · a3)
    have u14 := (c750 h · a0 u12 a3)
    have u15 := yes (c358 h u13 u14 ·)
    have u16 := yes (c130 h u15 · u12)
    have u17 := (c135 h · u16)
    have u18 := (c137 h · u16)
    have u19 := yes (c138 h u16 ·)
    have u20 := (c100 h · u19)
    have u21 := (c104 h · u19)
    have u22 := (c198 h u19 ·)
    have u23 := (c417 h u19 ·)
    have u24 := yes (c337 h · u20 u17 u18)
    have u25 := (c451 h · u18 u21)
    have u26 := (c196 h u15 u22 ·)
    have u27 := (c416 h u15 u23 ·)
    have u28 := (c448 h u15 u25 u11 ·)
    have u29 := (c186 h · u26 u10)
    have u30 := (c411 h · u27 u5)
    have u31 := (c442 h · u28 u6)
    have u32 := (c322 h u9 · u29 u31 a3)
    have u33 := (c321 h u7 · a0 u30)
    exact c328 h u15 u24 u33 u32

theorem c752 : E m 2 2 3 → W m 337 2 2 → W m 482 2 2 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c130 h a0 · a2)
    have u1 := yes (c195 h a0 · a1)
    have u2 := yes (c138 h u0 ·)
    exact c198 h u2 u1

theorem c753 : E m 0 0 4 → ¬ E m 1 2 4 → ¬ E m 1 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c733 h ·)
    have u1 := yes (c727 h ·)
    have u2 := (c720 h ·)
    have u3 := (c717 h ·)
    have u4 := yes (c740 h ·)
    have u5 := yes (c716 h ·)
    have u6 := yes (c123 h u1 · a2 a1)
    have u7 := yes (c354 h u0 · a2)
    have u8 := (c5 h · a0)
    have u9 := yes (c180 h a0 ·)
    have u10 := yes (c305 h · u3 u2 u8)
    have u11 := yes (c751 h · a0 a1 a2)
    have u12 := yes (c311 h u11 · u10)
    have u13 := (c45 h u11 ·)
    have u14 := (c46 h u11 ·)
    have u15 := (c47 h u11 ·)
    have u16 := (c48 h u11 ·)
    have u17 := yes (c185 h u11 · u9)
    have u18 := yes (c534 h u4 · a2 a1 u13 u14 u15 u16)
    have u19 := (c752 h · u17 u6)
    have u20 := yes (c358 h u7 · u19)
    have u21 := yes (c330 h u12 · u19)
    have u22 := yes (c362 h u20 ·)
    have u23 := (c136 h u22 ·)
    have u24 := (c128 h · u23 u6)
    have u25 := yes (c132 h u6 u23 u19 ·)
    have u26 := yes (c671 h u5 u24 u21 u22 ·)
    have u27 := yes (c535 h u25 · u18)
    have u28 := yes (c640 h u26 ·)
    exact c536 h u28 u27

theorem c754 : ¬ E m 2 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c733 h ·)
    have u1 := yes (c727 h ·)
    have u2 := (c720 h ·)
    have u3 := (c717 h ·)
    have u4 := yes (c740 h ·)
    have u5 := yes (c716 h ·)
    have u6 := (c753 h · a1 a2)
    have u7 := yes (c749 h u6 · a1 a2)
    have u8 := (c29 h · u7)
    have u9 := yes (c305 h · u3 u2 u8)
    have u10 := yes (c123 h u1 · a2 a1)
    have u11 := yes (c354 h u0 · a2)
    have u12 := yes (c358 h u11 · a0)
    have u13 := yes (c362 h u12 ·)
    have u14 := yes (c750 h u12 · u10 a2)
    have u15 := (c136 h u13 ·)
    have u16 := (c162 h u13 ·)
    have u17 := (c398 h u13 ·)
    have u18 := (c36 h · u14)
    have u19 := (c45 h u14 ·)
    have u20 := (c46 h u14 ·)
    have u21 := (c47 h u14 ·)
    have u22 := (c48 h u14 ·)
    have u23 := (c128 h · u15 u10)
    have u24 := yes (c132 h u10 u15 a0 ·)
    have u25 := yes (c668 h u9 u18 u3 · u13 u17 u16)
    have u26 := yes (c534 h u4 · a2 a1 u19 u20 u21 u22)
    have u27 := yes (c671 h u5 u23 u25 u13 ·)
    have u28 := yes (c535 h u24 · u26)
    have u29 := yes (c640 h u27 ·)
    exact c536 h u29 u28

theorem c755 : ¬ E m 1 2 4 → ¬ E m 1 2 3 → False :=
  by
    intro a0 a1
    have u0 := yes (c738 h ·)
    have u1 := yes (c746 h ·)
    have u2 := yes (c743 h ·)
    have u3 := yes (c727 h ·)
    have u4 := yes (c123 h u3 · a1 a0)
    have u5 := yes (c754 h · a0 a1)
    have u6 := yes (c130 h u5 · u4)
    have u7 := yes (c138 h u6 ·)
    have u8 := (c405 h u7 ·)
    have u9 := (c503 h u7 ·)
    have u10 := (c639 h u7 ·)
    have u11 := (c404 h u5 u8 ·)
    have u12 := (c502 h u5 u9 ·)
    have u13 := (c635 h u5 u10 ·)
    have u14 := yes (c634 h u2 u13 a1 a0 ·)
    have u15 := (c402 h u14 u11 u1 ·)
    have u16 := (c501 h u14 u12 u0 ·)
    have u17 := (c400 h · u15)
    exact c500 h u16 u17

theorem c756 : E m 3 3 4 → E m 2 2 3 → E m 1 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c735 h ·)
    have u1 := (c732 h ·)
    have u2 := (c729 h ·)
    have u3 := yes (c744 h ·)
    have u4 := yes (c736 h ·)
    have u5 := (c722 h ·)
    have u6 := (c719 h ·)
    have u7 := (c731 h ·)
    have u8 := (c718 h ·)
    have u9 := (c721 h ·)
    have u10 := (c50 h · a2)
    have u11 := (c44 h · a2)
    have u12 := (c225 h u2 · u11 u10)
    have u13 := (c74 h · a1)
    have u14 := (c80 h · a1)
    have u15 := (c233 h u12 · u13 u14)
    have u16 := yes (c657 h u15 ·)
    have u17 := yes (c290 h u16 ·)
    have u18 := yes (c287 h a1 u17 ·)
    have u19 := yes (c286 h a2 u18 ·)
    have u20 := (c450 h u16 ·)
    have u21 := (c98 h u16 ·)
    have u22 := (c94 h u16 ·)
    have u23 := (c87 h · a1)
    have u24 := (c321 h u1 · u11 u10)
    have u25 := yes (c413 h a2 · u0)
    have u26 := (c65 h · a2)
    have u27 := (c100 h · a0)
    have u28 := (c207 h a0 ·)
    have u29 := (c418 h a0 ·)
    have u30 := yes (c337 h · u27 u22 u21)
    have u31 := (c205 h a1 u28 ·)
    have u32 := (c415 h · u29 u25)
    have u33 := yes (c328 h a1 u30 u24 ·)
    have u34 := (c203 h a2 u31 u3 ·)
    have u35 := (c449 h · u20 u14 u23 u32)
    have u36 := (c200 h · u34)
    have u37 := yes (c443 h u4 u35 u10 · u26)
    have u38 := yes (c284 h u19 · u6 u5 u36)
    have u39 := yes (c315 h u37 u33 u7 ·)
    have u40 := (c5 h · u38)
    exact c308 h u39 u40 u8 u9

theorem c757 : E m 2 2 3 → E m 1 2 4 → False :=
  by
    intro a0 a1
    have u0 := (c729 h ·)
    have u1 := (c720 h ·)
    have u2 := (c717 h ·)
    have u3 := (c50 h · a1)
    have u4 := (c44 h · a1)
    have u5 := (c225 h u0 · u4 u3)
    have u6 := (c67 h a1 ·)
    have u7 := (c74 h · a0)
    have u8 := (c80 h · a0)
    have u9 := (c87 h · a0)
    have u10 := (c89 h a0 ·)
    have u11 := (c233 h u5 · u7 u8)
    have u12 := yes (c657 h u11 ·)
    have u13 := (c334 h u12 ·)
    have u14 := (c658 h · u12)
    have u15 := (c329 h · u13 u8 u9)
    have u16 := (c756 h · a0 a1)
    have u17 := (c345 h · u16)
    have u18 := (c564 h · u16)
    have u19 := (c344 h · u17 u10)
    have u20 := (c561 h a0 u18 ·)
    have u21 := (c343 h · u19 u6)
    have u22 := (c558 h · u20 u6)
    have u23 := yes (c342 h u21 ·)
    have u24 := (c552 h · u22)
    have u25 := (c32 h · u23)
    have u26 := yes (c305 h · u2 u1 u24)
    have u27 := yes (c553 h · u2 u1 u24 u25)
    have u28 := (c310 h · u15 u26)
    have u29 := (c554 h · u20 u27)
    exact c317 h u26 u14 u28 u4 u29

theorem c758 : ¬ E m 1 2 3 → False :=
  by
    intro a0
    have u0 := yes (c733 h ·)
    have u1 := (c729 h ·)
    have u2 := yes (c745 h ·)
    have u3 := yes (c727 h ·)
    have u4 := yes (c742 h ·)
    have u5 := (c717 h ·)
    have u6 := (c720 h ·)
    have u7 := yes (c354 h u0 · a0)
    have u8 := yes (c755 h · a0)
    have u9 := (c44 h · u8)
    have u10 := (c50 h · u8)
    have u11 := (c225 h u1 · u9 u10)
    have u12 := (c757 h · u8)
    have u13 := yes (c358 h u7 · u12)
    have u14 := (c361 h · u13)
    have u15 := yes (c362 h u13 ·)
    have u16 := yes (c657 h · u14)
    have u17 := (c161 h u15 ·)
    have u18 := (c197 h u15 ·)
    have u19 := (c261 h u15 ·)
    have u20 := (c666 h · a0 u2 u4 u3 u15)
    have u21 := yes (c233 h u11 u16 u20 ·)
    have u22 := yes (c228 h u21 u16 · u11)
    have u23 := (c158 h u21 u17 ·)
    have u24 := (c191 h u21 u18 ·)
    have u25 := (c256 h u21 u19 ·)
    exact c662 h u5 u25 u24 u23 u22 u6

theorem c759 : E m 1 3 4 → False :=
  by
    intro a0
    have u0 := yes (c758 h ·)
    exact c60 h u0 a0

theorem c760 : E m 1 3 5 → False :=
  by
    intro a0
    have u0 := yes (c758 h ·)
    exact c61 h u0 a0

theorem c761 : E m 1 3 6 → False :=
  by
    intro a0
    have u0 := yes (c758 h ·)
    exact c62 h u0 a0

theorem c762 : E m 1 3 7 → False :=
  by
    intro a0
    have u0 := yes (c758 h ·)
    exact c63 h u0 a0

theorem c763 : ¬ W m 482 2 3 → False :=
  by
    intro a0
    have u0 := yes (c758 h ·)
    have u1 := yes (c727 h ·)
    exact c118 h u0 a0 u1

theorem c764 : ¬ W m 226 2 3 → False :=
  by
    intro a0
    have u0 := yes (c758 h ·)
    have u1 := yes (c735 h ·)
    exact c412 h u0 a0 u1

theorem c765 : ¬ W m 452 2 3 → False :=
  by
    intro a0
    have u0 := yes (c758 h ·)
    have u1 := yes (c743 h ·)
    exact c633 h u0 a0 u1

theorem c766 : ¬ W m 212 2 3 → False :=
  by
    intro a0
    have u0 := yes (c758 h ·)
    have u1 := yes (c744 h ·)
    exact c202 h u0 a0 u1

theorem c767 : ¬ W m 196 2 3 → False :=
  by
    intro a0
    have u0 := yes (c758 h ·)
    have u1 := yes (c747 h ·)
    exact c629 h u0 a0 u1

theorem c768 : E m 2 3 4 → False :=
  by
    intro a0
    have u0 := yes (c765 h ·)
    have u1 := yes (c767 h ·)
    have u2 := yes (c637 h a0 · u0)
    have u3 := yes (c630 h a0 · u1)
    have u4 := yes (c640 h u2 ·)
    exact c631 h u4 u3

theorem c769 : ¬ W m 482 3 3 → False :=
  by
    intro a0
    have u0 := (c768 h ·)
    have u1 := yes (c763 h ·)
    exact c133 h u1 a0 u0

theorem c770 : E m 3 1 3 → False :=
  by
    intro a0
    have u0 := yes (c769 h ·)
    exact c135 h a0 u0

theorem c771 : E m 3 2 3 → False :=
  by
    intro a0
    have u0 := yes (c769 h ·)
    exact c137 h a0 u0

theorem c772 : ¬ E m 3 3 4 → False :=
  by
    intro a0
    have u0 := yes (c769 h ·)
    exact c138 h u0 a0

theorem c773 : E m 3 0 3 → False :=
  by
    intro a0
    have u0 := yes (c772 h ·)
    exact c100 h a0 u0

theorem c774 : W m 212 3 3 → False :=
  by
    intro a0
    have u0 := yes (c772 h ·)
    exact c207 h u0 a0

theorem c775 : W m 226 3 3 → False :=
  by
    intro a0
    have u0 := yes (c772 h ·)
    exact c417 h u0 a0

theorem c776 : W m 452 3 3 → False :=
  by
    intro a0
    have u0 := yes (c772 h ·)
    exact c639 h u0 a0

theorem c777 : ¬ W m 497 3 3 → False :=
  by
    intro a0
    have u0 := (c773 h ·)
    have u1 := (c770 h ·)
    have u2 := (c771 h ·)
    exact c337 h a0 u0 u1 u2

theorem c778 : E m 2 1 3 → False :=
  by
    intro a0
    have u0 := (c775 h ·)
    have u1 := yes (c764 h ·)
    exact c414 h a0 u0 u1

theorem c779 : ¬ E m 2 3 5 → False :=
  by
    intro a0
    have u0 := (c776 h ·)
    have u1 := (c768 h ·)
    have u2 := yes (c765 h ·)
    exact c638 h u2 u0 u1 a0

theorem c780 : E m 2 0 3 → False :=
  by
    intro a0
    have u0 := yes (c779 h ·)
    exact c86 h a0 u0

theorem c781 : E m 0 0 3 → False :=
  by
    intro a0
    have u0 := (c762 h ·)
    have u1 := (c761 h ·)
    have u2 := (c759 h ·)
    have u3 := (c760 h ·)
    have u4 := yes (c779 h ·)
    have u5 := yes (c421 h a0 ·)
    have u6 := yes (c584 h a0 ·)
    have u7 := yes (c427 h u5 · u2 u3 u1)
    have u8 := yes (c585 h u6 · u2 u3 u1 u0)
    have u9 := yes (c432 h u4 · u7)
    have u10 := yes (c586 h u4 · u8)
    have u11 := yes (c436 h u9 ·)
    exact c587 h u11 u10

theorem c782 : E m 2 2 3 → False :=
  by
    intro a0
    have u0 := (c774 h ·)
    have u1 := yes (c766 h ·)
    exact c206 h a0 u0 u1

theorem c783 : ¬ W m 497 2 3 → False :=
  by
    intro a0
    have u0 := (c780 h ·)
    have u1 := (c782 h ·)
    have u2 := yes (c777 h ·)
    have u3 := (c778 h ·)
    exact c333 h a0 u2 u0 u3 u1

theorem c784 : W m 497 1 3 → False :=
  by
    intro a0
    have u0 := (c781 h ·)
    have u1 := (c721 h ·)
    have u2 := (c718 h ·)
    exact c308 h a0 u0 u2 u1

theorem c785 : False :=
  by
    have u0 := yes (c783 h ·)
    have u1 := (c784 h ·)
    have u2 := yes (c758 h ·)
    have u3 := (c732 h ·)
    exact c316 h u2 u0 u3 u1

end DepthNineCase13

theorem Bounds.d9_prefix_13 : Bounds.d9_prefix_13.Statement := fun _ => DepthNineCase13.c785
