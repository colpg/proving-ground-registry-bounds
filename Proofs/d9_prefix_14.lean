import Bounds.DepthNineStatements
open NinePrefix
namespace DepthNineCase14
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

private theorem finalYes {m : Layers} (h : (CompletesAt 14) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 14 x = r) (hi : i < 9) (one : outputOne x i) : W m r 4 i := by
  subst r
  exact (h x hx i hi).mpr one

private theorem finalNo {m : Layers} (h : (CompletesAt 14) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 14 x = r) (hi : i < 9) (zero : ¬ outputOne x i) : ¬ W m r 4 i := by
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
private theorem f0 (h : (CompletesAt 14) m) : ¬ W m 250 4 2 :=
  finalNo h (x := 190) (by decide) (by decide) (by decide) (by decide)

private theorem f1 (h : (CompletesAt 14) m) : W m 502 4 2 :=
  finalYes h (x := 223) (by decide) (by decide) (by decide) (by decide)

private theorem f2 (h : (CompletesAt 14) m) : W m 494 4 2 :=
  finalYes h (x := 239) (by decide) (by decide) (by decide) (by decide)

private theorem f3 (h : (CompletesAt 14) m) : ¬ W m 257 4 4 :=
  finalNo h (x := 257) (by decide) (by decide) (by decide) (by decide)

private theorem f4 (h : (CompletesAt 14) m) : ¬ W m 257 4 5 :=
  finalNo h (x := 257) (by decide) (by decide) (by decide) (by decide)

private theorem f5 (h : (CompletesAt 14) m) : ¬ W m 257 4 6 :=
  finalNo h (x := 257) (by decide) (by decide) (by decide) (by decide)

private theorem f6 (h : (CompletesAt 14) m) : ¬ W m 340 4 4 :=
  finalNo h (x := 85) (by decide) (by decide) (by decide) (by decide)

private theorem f7 (h : (CompletesAt 14) m) : W m 501 4 2 :=
  finalYes h (x := 351) (by decide) (by decide) (by decide) (by decide)

private theorem f8 (h : (CompletesAt 14) m) : ¬ W m 337 4 3 :=
  finalNo h (x := 277) (by decide) (by decide) (by decide) (by decide)

private theorem f9 (h : (CompletesAt 14) m) : W m 492 4 3 :=
  finalYes h (x := 111) (by decide) (by decide) (by decide) (by decide)

private theorem f10 (h : (CompletesAt 14) m) : ¬ W m 492 4 2 :=
  finalNo h (x := 111) (by decide) (by decide) (by decide) (by decide)

private theorem f11 (h : (CompletesAt 14) m) : ¬ W m 325 4 3 :=
  finalNo h (x := 325) (by decide) (by decide) (by decide) (by decide)

private theorem f12 (h : (CompletesAt 14) m) : ¬ W m 325 4 4 :=
  finalNo h (x := 325) (by decide) (by decide) (by decide) (by decide)

private theorem f13 (h : (CompletesAt 14) m) : ¬ W m 482 4 2 :=
  finalNo h (x := 143) (by decide) (by decide) (by decide) (by decide)

private theorem f14 (h : (CompletesAt 14) m) : ¬ W m 482 4 3 :=
  finalNo h (x := 143) (by decide) (by decide) (by decide) (by decide)

private theorem f15 (h : (CompletesAt 14) m) : ¬ W m 419 4 3 :=
  finalNo h (x := 395) (by decide) (by decide) (by decide) (by decide)

private theorem f16 (h : (CompletesAt 14) m) : ¬ W m 500 4 2 :=
  finalNo h (x := 95) (by decide) (by decide) (by decide) (by decide)

private theorem f17 (h : (CompletesAt 14) m) : W m 503 4 1 :=
  finalYes h (x := 479) (by decide) (by decide) (by decide) (by decide)

private theorem f18 (h : (CompletesAt 14) m) : ¬ W m 503 4 0 :=
  finalNo h (x := 479) (by decide) (by decide) (by decide) (by decide)

private theorem f19 (h : (CompletesAt 14) m) : ¬ W m 498 4 2 :=
  finalNo h (x := 159) (by decide) (by decide) (by decide) (by decide)

private theorem f20 (h : (CompletesAt 14) m) : W m 498 4 3 :=
  finalYes h (x := 159) (by decide) (by decide) (by decide) (by decide)

private theorem f21 (h : (CompletesAt 14) m) : ¬ W m 170 4 3 :=
  finalNo h (x := 170) (by decide) (by decide) (by decide) (by decide)

private theorem f22 (h : (CompletesAt 14) m) : ¬ W m 170 4 4 :=
  finalNo h (x := 170) (by decide) (by decide) (by decide) (by decide)

private theorem f23 (h : (CompletesAt 14) m) : ¬ W m 234 4 3 :=
  finalNo h (x := 174) (by decide) (by decide) (by decide) (by decide)

private theorem f24 (h : (CompletesAt 14) m) : ¬ W m 452 4 4 :=
  finalNo h (x := 71) (by decide) (by decide) (by decide) (by decide)

private theorem f25 (h : (CompletesAt 14) m) : ¬ W m 497 4 2 :=
  finalNo h (x := 287) (by decide) (by decide) (by decide) (by decide)

private theorem f26 (h : (CompletesAt 14) m) : ¬ W m 162 4 5 :=
  finalNo h (x := 138) (by decide) (by decide) (by decide) (by decide)

private theorem f27 (h : (CompletesAt 14) m) : ¬ W m 489 4 2 :=
  finalNo h (x := 303) (by decide) (by decide) (by decide) (by decide)

private theorem f28 (h : (CompletesAt 14) m) : W m 489 4 3 :=
  finalYes h (x := 303) (by decide) (by decide) (by decide) (by decide)

private theorem f29 (h : (CompletesAt 14) m) : ¬ W m 488 4 3 :=
  finalNo h (x := 47) (by decide) (by decide) (by decide) (by decide)

private theorem f30 (h : (CompletesAt 14) m) : W m 488 4 4 :=
  finalYes h (x := 47) (by decide) (by decide) (by decide) (by decide)

private theorem f31 (h : (CompletesAt 14) m) : ¬ W m 465 4 3 :=
  finalNo h (x := 279) (by decide) (by decide) (by decide) (by decide)

private theorem f32 (h : (CompletesAt 14) m) : ¬ W m 486 4 2 :=
  finalNo h (x := 207) (by decide) (by decide) (by decide) (by decide)

private theorem f33 (h : (CompletesAt 14) m) : W m 486 4 3 :=
  finalYes h (x := 207) (by decide) (by decide) (by decide) (by decide)

private theorem f34 (h : (CompletesAt 14) m) : ¬ W m 505 4 1 :=
  finalNo h (x := 319) (by decide) (by decide) (by decide) (by decide)

private theorem f35 (h : (CompletesAt 14) m) : W m 505 4 2 :=
  finalYes h (x := 319) (by decide) (by decide) (by decide) (by decide)

private theorem f36 (h : (CompletesAt 14) m) : ¬ W m 385 4 4 :=
  finalNo h (x := 259) (by decide) (by decide) (by decide) (by decide)

private theorem f37 (h : (CompletesAt 14) m) : ¬ W m 481 4 3 :=
  finalNo h (x := 271) (by decide) (by decide) (by decide) (by decide)

private theorem f38 (h : (CompletesAt 14) m) : ¬ W m 226 4 4 :=
  finalNo h (x := 142) (by decide) (by decide) (by decide) (by decide)

private theorem f39 (h : (CompletesAt 14) m) : ¬ W m 484 4 3 :=
  finalNo h (x := 79) (by decide) (by decide) (by decide) (by decide)

private theorem f40 (h : (CompletesAt 14) m) : ¬ W m 242 4 3 :=
  finalNo h (x := 158) (by decide) (by decide) (by decide) (by decide)

private theorem f41 (h : (CompletesAt 14) m) : ¬ W m 418 4 3 :=
  finalNo h (x := 139) (by decide) (by decide) (by decide) (by decide)

private theorem f42 (h : (CompletesAt 14) m) : ¬ W m 418 4 4 :=
  finalNo h (x := 139) (by decide) (by decide) (by decide) (by decide)

private theorem f43 (h : (CompletesAt 14) m) : ¬ W m 485 4 2 :=
  finalNo h (x := 335) (by decide) (by decide) (by decide) (by decide)

private theorem f44 (h : (CompletesAt 14) m) : W m 485 4 3 :=
  finalYes h (x := 335) (by decide) (by decide) (by decide) (by decide)

private theorem f45 (h : (CompletesAt 14) m) : ¬ W m 453 4 3 :=
  finalNo h (x := 327) (by decide) (by decide) (by decide) (by decide)

private theorem f46 (h : (CompletesAt 14) m) : W m 507 4 1 :=
  finalYes h (x := 447) (by decide) (by decide) (by decide) (by decide)

private theorem f47 (h : (CompletesAt 14) m) : ¬ W m 507 4 0 :=
  finalNo h (x := 447) (by decide) (by decide) (by decide) (by decide)

private theorem f48 (h : (CompletesAt 14) m) : ¬ W m 490 4 2 :=
  finalNo h (x := 175) (by decide) (by decide) (by decide) (by decide)

private theorem f49 (h : (CompletesAt 14) m) : W m 495 4 1 :=
  finalYes h (x := 495) (by decide) (by decide) (by decide) (by decide)

private theorem f50 (h : (CompletesAt 14) m) : ¬ W m 509 4 0 :=
  finalNo h (x := 383) (by decide) (by decide) (by decide) (by decide)

private theorem f51 (h : (CompletesAt 14) m) : W m 509 4 1 :=
  finalYes h (x := 383) (by decide) (by decide) (by decide) (by decide)

private theorem f52 (h : (CompletesAt 14) m) : ¬ W m 369 4 3 :=
  finalNo h (x := 285) (by decide) (by decide) (by decide) (by decide)

private theorem f53 (h : (CompletesAt 14) m) : ¬ W m 483 4 2 :=
  finalNo h (x := 399) (by decide) (by decide) (by decide) (by decide)

private theorem f54 (h : (CompletesAt 14) m) : ¬ W m 425 4 3 :=
  finalNo h (x := 299) (by decide) (by decide) (by decide) (by decide)

private theorem f55 (h : (CompletesAt 14) m) : ¬ W m 506 4 1 :=
  finalNo h (x := 191) (by decide) (by decide) (by decide) (by decide)

private theorem b0 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 8) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) (a7 : ¬ E m t 3 7) (a8 : ¬ E m t 3 8) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  have h7 : m.partner t 3 ≠ 7 := fun v => a7 ((edge m (by decide : 3 < 9)).mpr v)
  have h8 : m.partner t 3 ≠ 8 := fun v => a8 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b1 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 8) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) (a5 : ¬ E m t 1 5) (a6 : ¬ E m t 1 6) (a7 : ¬ E m t 1 7) (a8 : ¬ E m t 1 8) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  have h5 : m.partner t 1 ≠ 5 := fun v => a5 ((edge m (by decide : 1 < 9)).mpr v)
  have h6 : m.partner t 1 ≠ 6 := fun v => a6 ((edge m (by decide : 1 < 9)).mpr v)
  have h7 : m.partner t 1 ≠ 7 := fun v => a7 ((edge m (by decide : 1 < 9)).mpr v)
  have h8 : m.partner t 1 ≠ 8 := fun v => a8 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b2 {t : Nat} (lim : 1 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b3 {t : Nat} (lim : 1 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a1 : ¬ E m t 1 2) : False := by
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b4 {t : Nat} (lim : 1 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b5 {t : Nat} (lim : 0 ≤ m.partner t 1 ∧ m.partner t 1 < 1) (a0 : ¬ E m t 0 1) : False := by
  have h0 : m.partner t 1 ≠ 0 := fun v => a0 ((show E m t 1 0 from (edge m (by decide : 1 < 9)).mpr v))
  omega

private theorem b6 {t : Nat} (lim : 0 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a0 : ¬ E m t 0 2) (a1 : ¬ E m t 1 2) : False := by
  have h0 : m.partner t 2 ≠ 0 := fun v => a0 ((show E m t 2 0 from (edge m (by decide : 2 < 9)).mpr v))
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b7 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 7) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) (a7 : ¬ E m t 3 7) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  have h7 : m.partner t 3 ≠ 7 := fun v => a7 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b8 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 7) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) (a6 : ¬ E m t 2 6) (a7 : ¬ E m t 2 7) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  have h6 : m.partner t 2 ≠ 6 := fun v => a6 ((edge m (by decide : 2 < 9)).mpr v)
  have h7 : m.partner t 2 ≠ 7 := fun v => a7 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b9 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 7) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b10 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 3) (a3 : ¬ E m t 2 3) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b11 {t : Nat} (lim : 0 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a0 : ¬ E m t 0 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h0 : m.partner t 3 ≠ 0 := fun v => a0 ((show E m t 3 0 from (edge m (by decide : 3 < 9)).mpr v))
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b12 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 4) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b13 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 4) (a4 : ¬ E m t 3 4) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b14 {t : Nat} (lim : 2 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b15 {t : Nat} (lim : 2 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a2 : ¬ E m t 2 3) : False := by
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b16 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 4) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b17 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 6) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) (a3 : ¬ E m t 0 3) (a4 : ¬ E m t 0 4) (a5 : ¬ E m t 0 5) (a6 : ¬ E m t 0 6) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  have h3 : m.partner t 0 ≠ 3 := fun v => a3 ((edge m (by decide : 0 < 9)).mpr v)
  have h4 : m.partner t 0 ≠ 4 := fun v => a4 ((edge m (by decide : 0 < 9)).mpr v)
  have h5 : m.partner t 0 ≠ 5 := fun v => a5 ((edge m (by decide : 0 < 9)).mpr v)
  have h6 : m.partner t 0 ≠ 6 := fun v => a6 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b18 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 6) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b19 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 6) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) (a6 : ¬ E m t 2 6) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  have h6 : m.partner t 2 ≠ 6 := fun v => a6 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b20 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 3) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) (a3 : ¬ E m t 0 3) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  have h3 : m.partner t 0 ≠ 3 := fun v => a3 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b21 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 3) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b22 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 8) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) (a6 : ¬ E m t 2 6) (a7 : ¬ E m t 2 7) (a8 : ¬ E m t 2 8) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  have h6 : m.partner t 2 ≠ 6 := fun v => a6 ((edge m (by decide : 2 < 9)).mpr v)
  have h7 : m.partner t 2 ≠ 7 := fun v => a7 ((edge m (by decide : 2 < 9)).mpr v)
  have h8 : m.partner t 2 ≠ 8 := fun v => a8 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b23 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 5) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b24 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 5) (a5 : ¬ E m t 4 5) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b25 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 4) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) (a3 : ¬ E m t 0 3) (a4 : ¬ E m t 0 4) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  have h3 : m.partner t 0 ≠ 3 := fun v => a3 ((edge m (by decide : 0 < 9)).mpr v)
  have h4 : m.partner t 0 ≠ 4 := fun v => a4 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b26 {t : Nat} (lim : 0 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a0 : ¬ E m t 0 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h0 : m.partner t 4 ≠ 0 := fun v => a0 ((show E m t 4 0 from (edge m (by decide : 4 < 9)).mpr v))
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b27 {t : Nat} (lim : 3 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a3 : ¬ E m t 3 4) : False := by
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b28 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 5) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b29 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 2) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b30 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 2) (a2 : ¬ E m t 1 2) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b31 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 6) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b32 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 6) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) (a5 : ¬ E m t 1 5) (a6 : ¬ E m t 1 6) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  have h5 : m.partner t 1 ≠ 5 := fun v => a5 ((edge m (by decide : 1 < 9)).mpr v)
  have h6 : m.partner t 1 ≠ 6 := fun v => a6 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b33 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 1) (a1 : ¬ E m t 0 1) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b34 {t : Nat} (lim : 0 ≤ m.partner t 0 ∧ m.partner t 0 < 0) : False := by
  omega

private theorem b35 {t : Nat} (lim : 1 ≤ m.partner t 1 ∧ m.partner t 1 < 1) : False := by
  omega

variable (h : (CompletesAt 14) m)
include h

theorem c0 : E m 0 0 1 → E m 0 0 3 → False :=
  fun a0 a1 => X 0 1 3 0 lt09 (by decide) a0 a1

theorem c1 : E m 0 0 1 → E m 0 0 4 → False :=
  fun a0 a1 => X 0 1 4 0 lt09 (by decide) a0 a1

theorem c2 : E m 0 0 2 → E m 0 0 3 → False :=
  fun a0 a1 => X 0 2 3 0 lt09 (by decide) a0 a1

theorem c3 : E m 0 0 3 → E m 0 0 4 → False :=
  fun a0 a1 => X 0 3 4 0 lt09 (by decide) a0 a1

theorem c4 : E m 0 0 1 → E m 0 1 2 → False :=
  fun a0 a1 => X 1 0 2 0 lt19 (by decide) a0 a1

theorem c5 : E m 0 0 1 → E m 0 1 3 → False :=
  fun a0 a1 => X 1 0 3 0 lt19 (by decide) a0 a1

theorem c6 : E m 0 0 1 → E m 0 1 4 → False :=
  fun a0 a1 => X 1 0 4 0 lt19 (by decide) a0 a1

theorem c7 : E m 0 0 1 → E m 0 1 5 → False :=
  fun a0 a1 => X 1 0 5 0 lt19 (by decide) a0 a1

theorem c8 : E m 0 0 1 → E m 0 1 6 → False :=
  fun a0 a1 => X 1 0 6 0 lt19 (by decide) a0 a1

theorem c9 : E m 0 0 1 → E m 0 1 7 → False :=
  fun a0 a1 => X 1 0 7 0 lt19 (by decide) a0 a1

theorem c10 : E m 0 0 1 → E m 0 1 8 → False :=
  fun a0 a1 => X 1 0 8 0 lt19 (by decide) a0 a1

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

theorem c16 : E m 0 1 2 → E m 0 2 3 → False :=
  fun a0 a1 => X 2 1 3 0 lt29 (by decide) a0 a1

theorem c17 : E m 0 1 2 → E m 0 2 4 → False :=
  fun a0 a1 => X 2 1 4 0 lt29 (by decide) a0 a1

theorem c18 : E m 0 1 2 → E m 0 2 5 → False :=
  fun a0 a1 => X 2 1 5 0 lt29 (by decide) a0 a1

theorem c19 : E m 0 1 2 → E m 0 2 6 → False :=
  fun a0 a1 => X 2 1 6 0 lt29 (by decide) a0 a1

theorem c20 : E m 0 1 2 → E m 0 2 7 → False :=
  fun a0 a1 => X 2 1 7 0 lt29 (by decide) a0 a1

theorem c21 : E m 0 2 3 → E m 0 2 4 → False :=
  fun a0 a1 => X 2 3 4 0 lt29 (by decide) a0 a1

theorem c22 : E m 0 0 3 → E m 0 1 3 → False :=
  fun a0 a1 => X 3 0 1 0 lt39 (by decide) a0 a1

theorem c23 : E m 0 0 3 → E m 0 2 3 → False :=
  fun a0 a1 => X 3 0 2 0 lt39 (by decide) a0 a1

theorem c24 : E m 0 0 3 → E m 0 3 4 → False :=
  fun a0 a1 => X 3 0 4 0 lt39 (by decide) a0 a1

theorem c25 : E m 0 0 3 → E m 0 3 8 → False :=
  fun a0 a1 => X 3 0 8 0 lt39 (by decide) a0 a1

theorem c26 : E m 0 1 3 → E m 0 2 3 → False :=
  fun a0 a1 => X 3 1 2 0 lt39 (by decide) a0 a1

theorem c27 : E m 0 1 3 → E m 0 3 4 → False :=
  fun a0 a1 => X 3 1 4 0 lt39 (by decide) a0 a1

theorem c28 : E m 0 0 4 → E m 0 1 4 → False :=
  fun a0 a1 => X 4 0 1 0 lt49 (by decide) a0 a1

theorem c29 : E m 0 0 4 → E m 0 3 4 → False :=
  fun a0 a1 => X 4 0 3 0 lt49 (by decide) a0 a1

theorem c30 : E m 0 1 4 → E m 0 2 4 → False :=
  fun a0 a1 => X 4 1 2 0 lt49 (by decide) a0 a1

theorem c31 : E m 0 1 4 → E m 0 3 4 → False :=
  fun a0 a1 => X 4 1 3 0 lt49 (by decide) a0 a1

theorem c32 : E m 0 2 4 → E m 0 3 4 → False :=
  fun a0 a1 => X 4 2 3 0 lt49 (by decide) a0 a1

theorem c33 : E m 1 0 1 → E m 1 0 4 → False :=
  fun a0 a1 => X 0 1 4 1 lt09 (by decide) a0 a1

theorem c34 : E m 1 0 1 → E m 1 1 2 → False :=
  fun a0 a1 => X 1 0 2 1 lt19 (by decide) a0 a1

theorem c35 : E m 1 0 1 → E m 1 1 3 → False :=
  fun a0 a1 => X 1 0 3 1 lt19 (by decide) a0 a1

theorem c36 : E m 1 0 1 → E m 1 1 4 → False :=
  fun a0 a1 => X 1 0 4 1 lt19 (by decide) a0 a1

theorem c37 : E m 1 0 1 → E m 1 1 5 → False :=
  fun a0 a1 => X 1 0 5 1 lt19 (by decide) a0 a1

theorem c38 : E m 1 0 1 → E m 1 1 6 → False :=
  fun a0 a1 => X 1 0 6 1 lt19 (by decide) a0 a1

theorem c39 : E m 1 0 1 → E m 1 1 7 → False :=
  fun a0 a1 => X 1 0 7 1 lt19 (by decide) a0 a1

theorem c40 : E m 1 0 1 → E m 1 1 8 → False :=
  fun a0 a1 => X 1 0 8 1 lt19 (by decide) a0 a1

theorem c41 : E m 1 1 2 → E m 1 1 3 → False :=
  fun a0 a1 => X 1 2 3 1 lt19 (by decide) a0 a1

theorem c42 : E m 1 1 3 → E m 1 1 4 → False :=
  fun a0 a1 => X 1 3 4 1 lt19 (by decide) a0 a1

theorem c43 : E m 1 0 2 → E m 1 1 2 → False :=
  fun a0 a1 => X 2 0 1 1 lt29 (by decide) a0 a1

theorem c44 : E m 1 0 2 → E m 1 2 3 → False :=
  fun a0 a1 => X 2 0 3 1 lt29 (by decide) a0 a1

theorem c45 : E m 1 0 2 → E m 1 2 4 → False :=
  fun a0 a1 => X 2 0 4 1 lt29 (by decide) a0 a1

theorem c46 : E m 1 0 2 → E m 1 2 5 → False :=
  fun a0 a1 => X 2 0 5 1 lt29 (by decide) a0 a1

theorem c47 : E m 1 0 2 → E m 1 2 6 → False :=
  fun a0 a1 => X 2 0 6 1 lt29 (by decide) a0 a1

theorem c48 : E m 1 0 2 → E m 1 2 7 → False :=
  fun a0 a1 => X 2 0 7 1 lt29 (by decide) a0 a1

theorem c49 : E m 1 0 2 → E m 1 2 8 → False :=
  fun a0 a1 => X 2 0 8 1 lt29 (by decide) a0 a1

theorem c50 : E m 1 1 2 → E m 1 2 3 → False :=
  fun a0 a1 => X 2 1 3 1 lt29 (by decide) a0 a1

theorem c51 : E m 1 1 2 → E m 1 2 4 → False :=
  fun a0 a1 => X 2 1 4 1 lt29 (by decide) a0 a1

theorem c52 : E m 1 1 2 → E m 1 2 5 → False :=
  fun a0 a1 => X 2 1 5 1 lt29 (by decide) a0 a1

theorem c53 : E m 1 1 2 → E m 1 2 6 → False :=
  fun a0 a1 => X 2 1 6 1 lt29 (by decide) a0 a1

theorem c54 : E m 1 1 2 → E m 1 2 7 → False :=
  fun a0 a1 => X 2 1 7 1 lt29 (by decide) a0 a1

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

theorem c60 : E m 1 1 3 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 1 5 1 lt39 (by decide) a0 a1

theorem c61 : E m 1 1 3 → E m 1 3 6 → False :=
  fun a0 a1 => X 3 1 6 1 lt39 (by decide) a0 a1

theorem c62 : E m 1 1 3 → E m 1 3 7 → False :=
  fun a0 a1 => X 3 1 7 1 lt39 (by decide) a0 a1

theorem c63 : E m 1 2 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 2 4 1 lt39 (by decide) a0 a1

theorem c64 : E m 1 0 4 → E m 1 1 4 → False :=
  fun a0 a1 => X 4 0 1 1 lt49 (by decide) a0 a1

theorem c65 : E m 1 0 4 → E m 1 2 4 → False :=
  fun a0 a1 => X 4 0 2 1 lt49 (by decide) a0 a1

theorem c66 : E m 1 1 4 → E m 1 2 4 → False :=
  fun a0 a1 => X 4 1 2 1 lt49 (by decide) a0 a1

theorem c67 : E m 1 1 4 → E m 1 3 4 → False :=
  fun a0 a1 => X 4 1 3 1 lt49 (by decide) a0 a1

theorem c68 : E m 1 1 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 1 5 1 lt49 (by decide) a0 a1

theorem c69 : E m 1 1 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 1 6 1 lt49 (by decide) a0 a1

theorem c70 : E m 1 1 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 1 7 1 lt49 (by decide) a0 a1

theorem c71 : E m 1 2 4 → E m 1 3 4 → False :=
  fun a0 a1 => X 4 2 3 1 lt49 (by decide) a0 a1

theorem c72 : E m 2 0 1 → E m 2 0 4 → False :=
  fun a0 a1 => X 0 1 4 2 lt09 (by decide) a0 a1

theorem c73 : E m 2 0 1 → E m 2 1 2 → False :=
  fun a0 a1 => X 1 0 2 2 lt19 (by decide) a0 a1

theorem c74 : E m 2 0 1 → E m 2 1 3 → False :=
  fun a0 a1 => X 1 0 3 2 lt19 (by decide) a0 a1

theorem c75 : E m 2 0 1 → E m 2 1 4 → False :=
  fun a0 a1 => X 1 0 4 2 lt19 (by decide) a0 a1

theorem c76 : E m 2 0 1 → E m 2 1 5 → False :=
  fun a0 a1 => X 1 0 5 2 lt19 (by decide) a0 a1

theorem c77 : E m 2 0 1 → E m 2 1 6 → False :=
  fun a0 a1 => X 1 0 6 2 lt19 (by decide) a0 a1

theorem c78 : E m 2 0 1 → E m 2 1 7 → False :=
  fun a0 a1 => X 1 0 7 2 lt19 (by decide) a0 a1

theorem c79 : E m 2 0 1 → E m 2 1 8 → False :=
  fun a0 a1 => X 1 0 8 2 lt19 (by decide) a0 a1

theorem c80 : E m 2 1 3 → E m 2 1 4 → False :=
  fun a0 a1 => X 1 3 4 2 lt19 (by decide) a0 a1

theorem c81 : E m 2 0 2 → E m 2 1 2 → False :=
  fun a0 a1 => X 2 0 1 2 lt29 (by decide) a0 a1

theorem c82 : E m 2 0 2 → E m 2 2 3 → False :=
  fun a0 a1 => X 2 0 3 2 lt29 (by decide) a0 a1

theorem c83 : E m 2 0 2 → E m 2 2 4 → False :=
  fun a0 a1 => X 2 0 4 2 lt29 (by decide) a0 a1

theorem c84 : E m 2 0 2 → E m 2 2 5 → False :=
  fun a0 a1 => X 2 0 5 2 lt29 (by decide) a0 a1

theorem c85 : E m 2 0 2 → E m 2 2 6 → False :=
  fun a0 a1 => X 2 0 6 2 lt29 (by decide) a0 a1

theorem c86 : E m 2 0 2 → E m 2 2 7 → False :=
  fun a0 a1 => X 2 0 7 2 lt29 (by decide) a0 a1

theorem c87 : E m 2 0 2 → E m 2 2 8 → False :=
  fun a0 a1 => X 2 0 8 2 lt29 (by decide) a0 a1

theorem c88 : E m 2 1 2 → E m 2 2 3 → False :=
  fun a0 a1 => X 2 1 3 2 lt29 (by decide) a0 a1

theorem c89 : E m 2 1 2 → E m 2 2 4 → False :=
  fun a0 a1 => X 2 1 4 2 lt29 (by decide) a0 a1

theorem c90 : E m 2 1 2 → E m 2 2 5 → False :=
  fun a0 a1 => X 2 1 5 2 lt29 (by decide) a0 a1

theorem c91 : E m 2 1 2 → E m 2 2 6 → False :=
  fun a0 a1 => X 2 1 6 2 lt29 (by decide) a0 a1

theorem c92 : E m 2 1 2 → E m 2 2 7 → False :=
  fun a0 a1 => X 2 1 7 2 lt29 (by decide) a0 a1

theorem c93 : E m 2 2 3 → E m 2 2 4 → False :=
  fun a0 a1 => X 2 3 4 2 lt29 (by decide) a0 a1

theorem c94 : E m 2 0 3 → E m 2 2 3 → False :=
  fun a0 a1 => X 3 0 2 2 lt39 (by decide) a0 a1

theorem c95 : E m 2 1 3 → E m 2 2 3 → False :=
  fun a0 a1 => X 3 1 2 2 lt39 (by decide) a0 a1

theorem c96 : E m 2 1 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 1 4 2 lt39 (by decide) a0 a1

theorem c97 : E m 2 1 3 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 1 5 2 lt39 (by decide) a0 a1

theorem c98 : E m 2 1 3 → E m 2 3 6 → False :=
  fun a0 a1 => X 3 1 6 2 lt39 (by decide) a0 a1

theorem c99 : E m 2 1 3 → E m 2 3 7 → False :=
  fun a0 a1 => X 3 1 7 2 lt39 (by decide) a0 a1

theorem c100 : E m 2 2 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 2 4 2 lt39 (by decide) a0 a1

theorem c101 : E m 2 2 3 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 2 5 2 lt39 (by decide) a0 a1

theorem c102 : E m 2 2 3 → E m 2 3 6 → False :=
  fun a0 a1 => X 3 2 6 2 lt39 (by decide) a0 a1

theorem c103 : E m 2 2 3 → E m 2 3 7 → False :=
  fun a0 a1 => X 3 2 7 2 lt39 (by decide) a0 a1

theorem c104 : E m 2 1 4 → E m 2 2 4 → False :=
  fun a0 a1 => X 4 1 2 2 lt49 (by decide) a0 a1

theorem c105 : E m 2 1 4 → E m 2 3 4 → False :=
  fun a0 a1 => X 4 1 3 2 lt49 (by decide) a0 a1

theorem c106 : E m 3 0 1 → E m 3 0 2 → False :=
  fun a0 a1 => X 0 1 2 3 lt09 (by decide) a0 a1

theorem c107 : E m 3 0 1 → E m 3 1 2 → False :=
  fun a0 a1 => X 1 0 2 3 lt19 (by decide) a0 a1

theorem c108 : E m 3 1 2 → E m 3 1 3 → False :=
  fun a0 a1 => X 1 2 3 3 lt19 (by decide) a0 a1

theorem c109 : E m 3 0 2 → E m 3 1 2 → False :=
  fun a0 a1 => X 2 0 1 3 lt29 (by decide) a0 a1

theorem c110 : E m 3 0 2 → E m 3 2 3 → False :=
  fun a0 a1 => X 2 0 3 3 lt29 (by decide) a0 a1

theorem c111 : E m 3 1 2 → E m 3 2 3 → False :=
  fun a0 a1 => X 2 1 3 3 lt29 (by decide) a0 a1

theorem c112 : E m 3 1 2 → E m 3 2 4 → False :=
  fun a0 a1 => X 2 1 4 3 lt29 (by decide) a0 a1

theorem c113 : E m 3 0 3 → E m 3 3 4 → False :=
  fun a0 a1 => X 3 0 4 3 lt39 (by decide) a0 a1

theorem c114 : E m 3 2 4 → E m 3 3 4 → False :=
  fun a0 a1 => X 4 2 3 3 lt49 (by decide) a0 a1

theorem c115 : E m 0 1 2 → ¬ W m 250 1 2 → False :=
  fun a0 a1 => G3 250 0 1 2 lt12 lt29 a0 a1 rfl

theorem c116 : E m 0 1 3 → ¬ W m 250 1 1 → False :=
  fun a0 a1 => G2 250 0 1 3 lt13 lt39 a0 a1 rfl rfl

theorem c117 : E m 0 1 4 → ¬ W m 250 1 1 → False :=
  fun a0 a1 => G2 250 0 1 4 lt14 lt49 a0 a1 rfl rfl

theorem c118 : E m 0 1 4 → ¬ W m 250 1 4 → False :=
  fun a0 a1 => G3 250 0 1 4 lt14 lt49 a0 a1 rfl

theorem c119 : E m 0 2 3 → ¬ W m 250 1 3 → False :=
  fun a0 a1 => G4 250 0 2 3 lt23 lt39 a0 a1 rfl

theorem c120 : E m 0 2 4 → ¬ W m 250 1 4 → False :=
  fun a0 a1 => G4 250 0 2 4 lt24 lt49 a0 a1 rfl

theorem c121 : E m 0 3 5 → ¬ W m 250 1 3 → False :=
  fun a0 a1 => G2 250 0 3 5 lt35 lt59 a0 a1 rfl rfl

theorem c122 : E m 0 3 6 → ¬ W m 250 1 3 → False :=
  fun a0 a1 => G2 250 0 3 6 lt36 lt69 a0 a1 rfl rfl

theorem c123 : E m 0 3 7 → ¬ W m 250 1 3 → False :=
  fun a0 a1 => G2 250 0 3 7 lt37 lt79 a0 a1 rfl rfl

theorem c124 : E m 0 4 5 → ¬ W m 250 1 4 → False :=
  fun a0 a1 => G2 250 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c125 : E m 0 4 6 → ¬ W m 250 1 4 → False :=
  fun a0 a1 => G2 250 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c126 : E m 0 4 7 → ¬ W m 250 1 4 → False :=
  fun a0 a1 => G2 250 0 4 7 lt47 lt79 a0 a1 rfl rfl

theorem c127 : ¬ W m 250 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → ¬ E m 0 3 7 → ¬ E m 0 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b0 (t := 0) (drops (r := 250) (i := 3) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c128 : E m 1 1 2 → ¬ W m 250 2 2 → W m 250 1 1 → False :=
  fun a0 a1 a2 => G3 250 1 1 2 lt12 lt29 a0 a1 a2

theorem c129 : E m 1 1 2 → ¬ W m 250 2 2 → W m 250 1 2 → False :=
  fun a0 a1 a2 => G4 250 1 1 2 lt12 lt29 a0 a1 a2

theorem c130 : E m 1 1 3 → ¬ W m 250 2 1 → W m 250 1 1 → W m 250 1 3 → False :=
  fun a0 a1 a2 a3 => G2 250 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c131 : E m 1 1 4 → ¬ W m 250 2 1 → W m 250 1 1 → W m 250 1 4 → False :=
  fun a0 a1 a2 a3 => G2 250 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c132 : E m 1 3 4 → ¬ W m 250 2 3 → W m 250 1 3 → W m 250 1 4 → False :=
  fun a0 a1 a2 a3 => G2 250 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c133 : E m 2 1 2 → ¬ W m 250 3 2 → W m 250 2 2 → False :=
  fun a0 a1 a2 => G4 250 2 1 2 lt12 lt29 a0 a1 a2

theorem c134 : E m 2 2 3 → ¬ W m 250 3 2 → W m 250 2 2 → W m 250 2 3 → False :=
  fun a0 a1 a2 a3 => G2 250 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c135 : W m 250 2 1 → ¬ W m 250 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → ¬ E m 2 1 4 → ¬ E m 2 1 5 → ¬ E m 2 1 6 → ¬ E m 2 1 7 → ¬ E m 2 1 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => b1 (t := 2) (drops (r := 250) (i := 1) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7 a8

theorem c136 : E m 3 1 2 → W m 250 3 1 → False :=
  fun a0 a1 => G3 250 3 1 2 lt12 lt29 a0 (f0 h) a1

theorem c137 : E m 3 1 2 → W m 250 3 2 → False :=
  fun a0 a1 => G4 250 3 1 2 lt12 lt29 a0 (f0 h) a1

theorem c138 : W m 502 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b2 (t := 0) (rises (r := 502) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c139 : E m 1 2 3 → W m 502 2 2 → ¬ W m 502 1 3 → False :=
  fun a0 a1 a2 => G1 502 1 2 3 lt23 lt39 a0 a1 a2

theorem c140 : ¬ W m 502 1 3 → W m 502 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b2 (t := 1) (rises (r := 502) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c141 : E m 2 2 3 → W m 502 3 2 → ¬ W m 502 2 3 → False :=
  fun a0 a1 a2 => G1 502 2 2 3 lt23 lt39 a0 a1 a2

theorem c142 : ¬ W m 502 2 2 → W m 502 3 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b3 (t := 2) (rises (r := 502) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c143 : ¬ W m 502 3 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b3 (t := 3) (rises (r := 502) (i := 2) (b := 1) (by decide) (by decide) a0 (f1 h)) a1

theorem c144 : E m 0 3 4 → W m 494 1 3 → False :=
  fun a0 a1 => G1 494 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c145 : W m 494 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b4 (t := 0) (rises (r := 494) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c146 : E m 1 2 4 → W m 494 2 2 → ¬ W m 494 1 4 → False :=
  fun a0 a1 a2 => G1 494 1 2 4 lt24 lt49 a0 a1 a2

theorem c147 : ¬ W m 494 1 3 → W m 494 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b2 (t := 1) (rises (r := 494) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c148 : E m 2 2 3 → W m 494 3 2 → ¬ W m 494 2 3 → False :=
  fun a0 a1 a2 => G1 494 2 2 3 lt23 lt39 a0 a1 a2

theorem c149 : ¬ W m 494 2 2 → W m 494 3 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b3 (t := 2) (rises (r := 494) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c150 : ¬ W m 494 3 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b3 (t := 3) (rises (r := 494) (i := 2) (b := 1) (by decide) (by decide) a0 (f2 h)) a1

theorem c151 : E m 0 0 1 → ¬ W m 257 1 1 → False :=
  fun a0 a1 => G3 257 0 0 1 lt01 lt19 a0 a1 rfl

theorem c152 : E m 0 0 2 → ¬ W m 257 1 2 → False :=
  fun a0 a1 => G3 257 0 0 2 lt02 lt29 a0 a1 rfl

theorem c153 : E m 0 0 3 → ¬ W m 257 1 3 → False :=
  fun a0 a1 => G3 257 0 0 3 lt03 lt39 a0 a1 rfl

theorem c154 : E m 0 2 3 → W m 257 1 2 → False :=
  fun a0 a1 => G0 257 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c155 : W m 257 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b5 (t := 0) (rises (r := 257) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c156 : W m 257 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b6 (t := 0) (rises (r := 257) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c157 : E m 1 1 2 → ¬ W m 257 2 2 → W m 257 1 1 → False :=
  fun a0 a1 a2 => G3 257 1 1 2 lt12 lt29 a0 a1 a2

theorem c158 : E m 1 1 2 → ¬ W m 257 2 2 → W m 257 1 2 → False :=
  fun a0 a1 a2 => G4 257 1 1 2 lt12 lt29 a0 a1 a2

theorem c159 : E m 1 1 2 → W m 257 2 2 → ¬ W m 257 1 1 → ¬ W m 257 1 2 → False :=
  fun a0 a1 a2 a3 => G5 257 1 1 2 lt12 lt29 a0 a1 a2 a3

theorem c160 : E m 1 1 3 → ¬ W m 257 2 3 → W m 257 1 1 → False :=
  fun a0 a1 a2 => G3 257 1 1 3 lt13 lt39 a0 a1 a2

theorem c161 : E m 1 2 3 → ¬ W m 257 2 3 → W m 257 1 2 → False :=
  fun a0 a1 a2 => G3 257 1 2 3 lt23 lt39 a0 a1 a2

theorem c162 : W m 257 1 3 → ¬ W m 257 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → ¬ E m 1 3 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b7 (t := 1) (drops (r := 257) (i := 3) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c163 : E m 2 2 3 → ¬ W m 257 3 3 → W m 257 2 2 → False :=
  fun a0 a1 a2 => G3 257 2 2 3 lt23 lt39 a0 a1 a2

theorem c164 : E m 2 2 4 → ¬ W m 257 3 4 → W m 257 2 2 → False :=
  fun a0 a1 a2 => G3 257 2 2 4 lt24 lt49 a0 a1 a2

theorem c165 : E m 2 3 4 → ¬ W m 257 3 4 → W m 257 2 3 → False :=
  fun a0 a1 a2 => G3 257 2 3 4 lt34 lt49 a0 a1 a2

theorem c166 : W m 257 2 3 → ¬ W m 257 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b7 (t := 2) (drops (r := 257) (i := 3) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c167 : E m 3 3 4 → W m 257 3 3 → False :=
  fun a0 a1 => G3 257 3 3 4 lt34 lt49 a0 (f3 h) a1

theorem c168 : E m 3 3 5 → W m 257 3 3 → False :=
  fun a0 a1 => G3 257 3 3 5 lt35 lt59 a0 (f4 h) a1

theorem c169 : E m 3 3 6 → W m 257 3 3 → False :=
  fun a0 a1 => G3 257 3 3 6 lt36 lt69 a0 (f5 h) a1

theorem c170 : E m 3 4 5 → W m 257 3 4 → False :=
  fun a0 a1 => G3 257 3 4 5 lt45 lt59 a0 (f4 h) a1

theorem c171 : E m 3 4 6 → W m 257 3 4 → False :=
  fun a0 a1 => G3 257 3 4 6 lt46 lt69 a0 (f5 h) a1

theorem c172 : E m 0 2 4 → ¬ W m 340 1 2 → False :=
  fun a0 a1 => G2 340 0 2 4 lt24 lt49 a0 a1 rfl rfl

theorem c173 : E m 0 3 4 → ¬ W m 340 1 4 → False :=
  fun a0 a1 => G4 340 0 3 4 lt34 lt49 a0 a1 rfl

theorem c174 : ¬ W m 340 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → ¬ E m 0 2 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b8 (t := 0) (drops (r := 340) (i := 2) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c175 : ¬ W m 340 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b9 (t := 0) (drops (r := 340) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c176 : E m 1 2 4 → ¬ W m 340 2 2 → W m 340 1 2 → W m 340 1 4 → False :=
  fun a0 a1 a2 a3 => G2 340 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c177 : W m 340 1 2 → ¬ W m 340 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → ¬ E m 1 2 7 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b8 (t := 1) (drops (r := 340) (i := 2) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c178 : W m 340 1 4 → ¬ W m 340 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b9 (t := 1) (drops (r := 340) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c179 : E m 2 2 3 → ¬ W m 340 3 3 → W m 340 2 2 → False :=
  fun a0 a1 a2 => G3 340 2 2 3 lt23 lt39 a0 a1 a2

theorem c180 : E m 2 2 4 → ¬ W m 340 3 4 → W m 340 2 4 → False :=
  fun a0 a1 a2 => G4 340 2 2 4 lt24 lt49 a0 a1 a2

theorem c181 : E m 3 3 4 → W m 340 3 3 → False :=
  fun a0 a1 => G3 340 3 3 4 lt34 lt49 a0 (f6 h) a1

theorem c182 : E m 3 3 4 → W m 340 3 4 → False :=
  fun a0 a1 => G4 340 3 3 4 lt34 lt49 a0 (f6 h) a1

theorem c183 : E m 0 1 2 → W m 501 1 1 → False :=
  fun a0 a1 => G0 501 0 1 2 lt12 lt29 a0 a1 bitZero

theorem c184 : E m 0 1 3 → W m 501 1 3 → False :=
  fun a0 a1 => G5 501 0 1 3 lt13 lt39 a0 a1 bitZero bitZero

theorem c185 : E m 0 2 3 → W m 501 1 2 → False :=
  fun a0 a1 => G1 501 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c186 : W m 501 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b5 (t := 0) (rises (r := 501) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c187 : ¬ W m 501 1 2 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b10 (t := 0) (drops (r := 501) (i := 2) (b := 3) (by decide) (by decide) rfl a0) a1

theorem c188 : W m 501 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b11 (t := 0) (rises (r := 501) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c189 : E m 1 1 2 → W m 501 2 1 → ¬ W m 501 1 1 → False :=
  fun a0 a1 a2 => G0 501 1 1 2 lt12 lt29 a0 a1 a2

theorem c190 : E m 1 1 2 → W m 501 2 2 → ¬ W m 501 1 1 → ¬ W m 501 1 2 → False :=
  fun a0 a1 a2 a3 => G5 501 1 1 2 lt12 lt29 a0 a1 a2 a3

theorem c191 : E m 1 1 3 → W m 501 2 3 → ¬ W m 501 1 1 → ¬ W m 501 1 3 → False :=
  fun a0 a1 a2 a3 => G5 501 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c192 : E m 1 2 3 → W m 501 2 2 → ¬ W m 501 1 3 → False :=
  fun a0 a1 a2 => G1 501 1 2 3 lt23 lt39 a0 a1 a2

theorem c193 : ¬ W m 501 1 1 → W m 501 2 1 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b5 (t := 1) (rises (r := 501) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c194 : W m 501 1 2 → ¬ W m 501 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b10 (t := 1) (drops (r := 501) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c195 : ¬ W m 501 1 2 → W m 501 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b6 (t := 1) (rises (r := 501) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c196 : ¬ W m 501 1 3 → W m 501 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b11 (t := 1) (rises (r := 501) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c197 : E m 2 0 1 → W m 501 3 0 → ¬ W m 501 2 1 → False :=
  fun a0 a1 a2 => G1 501 2 0 1 lt01 lt19 a0 a1 a2

theorem c198 : E m 2 1 2 → W m 501 3 2 → ¬ W m 501 2 1 → ¬ W m 501 2 2 → False :=
  fun a0 a1 a2 a3 => G5 501 2 1 2 lt12 lt29 a0 a1 a2 a3

theorem c199 : E m 2 2 3 → W m 501 3 2 → ¬ W m 501 2 2 → False :=
  fun a0 a1 a2 => G0 501 2 2 3 lt23 lt39 a0 a1 a2

theorem c200 : E m 2 2 3 → W m 501 3 2 → ¬ W m 501 2 3 → False :=
  fun a0 a1 a2 => G1 501 2 2 3 lt23 lt39 a0 a1 a2

theorem c201 : E m 3 0 2 → ¬ W m 501 3 0 → ¬ W m 501 3 2 → False :=
  fun a0 a1 a2 => G5 501 3 0 2 lt02 lt29 a0 (f7 h) a1 a2

theorem c202 : ¬ W m 501 3 2 → ¬ E m 3 0 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 a2 => b6 (t := 3) (rises (r := 501) (i := 2) (b := 0) (by decide) (by decide) a0 (f7 h)) a1 a2

theorem c203 : E m 0 0 4 → ¬ W m 337 1 0 → False :=
  fun a0 a1 => G2 337 0 0 4 lt04 lt49 a0 a1 rfl rfl

theorem c204 : E m 0 0 6 → ¬ W m 337 1 0 → False :=
  fun a0 a1 => G2 337 0 0 6 lt06 lt69 a0 a1 rfl rfl

theorem c205 : E m 1 0 1 → ¬ W m 337 2 1 → W m 337 1 0 → False :=
  fun a0 a1 a2 => G3 337 1 0 1 lt01 lt19 a0 a1 a2

theorem c206 : E m 1 0 2 → ¬ W m 337 2 2 → W m 337 1 0 → False :=
  fun a0 a1 a2 => G3 337 1 0 2 lt02 lt29 a0 a1 a2

theorem c207 : E m 2 1 2 → ¬ W m 337 3 2 → W m 337 2 1 → False :=
  fun a0 a1 a2 => G3 337 2 1 2 lt12 lt29 a0 a1 a2

theorem c208 : W m 337 2 2 → ¬ W m 337 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → ¬ E m 2 2 7 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b8 (t := 2) (drops (r := 337) (i := 2) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c209 : E m 3 2 3 → W m 337 3 2 → False :=
  fun a0 a1 => G3 337 3 2 3 lt23 lt39 a0 (f8 h) a1

theorem c210 : E m 0 3 4 → W m 492 1 3 → False :=
  fun a0 a1 => G1 492 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c211 : ¬ W m 492 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b12 (t := 0) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c212 : ¬ W m 492 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b13 (t := 0) (drops (r := 492) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c213 : W m 492 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b14 (t := 0) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c214 : E m 1 3 4 → W m 492 2 3 → ¬ W m 492 1 4 → False :=
  fun a0 a1 a2 => G1 492 1 3 4 lt34 lt49 a0 a1 a2

theorem c215 : W m 492 1 2 → ¬ W m 492 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b12 (t := 1) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c216 : W m 492 1 3 → ¬ W m 492 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b13 (t := 1) (drops (r := 492) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c217 : ¬ W m 492 1 3 → W m 492 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b15 (t := 1) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c218 : ¬ W m 492 1 4 → W m 492 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b14 (t := 1) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c219 : E m 2 2 3 → ¬ W m 492 3 2 → W m 492 2 2 → W m 492 2 3 → False :=
  fun a0 a1 a2 a3 => G2 492 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c220 : E m 2 3 4 → W m 492 3 3 → ¬ W m 492 2 4 → False :=
  fun a0 a1 a2 => G1 492 2 3 4 lt34 lt49 a0 a1 a2

theorem c221 : ¬ W m 492 2 3 → W m 492 3 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b15 (t := 2) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c222 : ¬ W m 492 2 4 → W m 492 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b14 (t := 2) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c223 : E m 3 3 4 → ¬ W m 492 3 4 → False :=
  fun a0 a1 => G1 492 3 3 4 lt34 lt49 a0 (f9 h) a1

theorem c224 : W m 492 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → False :=
  fun a0 a1 a2 => b12 (t := 3) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 (f10 h)) a1 a2

theorem c225 : ¬ W m 492 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b15 (t := 3) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 (f9 h)) a1

theorem c226 : E m 0 0 1 → ¬ W m 325 1 1 → False :=
  fun a0 a1 => G3 325 0 0 1 lt01 lt19 a0 a1 rfl

theorem c227 : E m 0 0 3 → ¬ W m 325 1 3 → False :=
  fun a0 a1 => G3 325 0 0 3 lt03 lt39 a0 a1 rfl

theorem c228 : E m 0 0 4 → ¬ W m 325 1 4 → False :=
  fun a0 a1 => G3 325 0 0 4 lt04 lt49 a0 a1 rfl

theorem c229 : E m 0 1 2 → ¬ W m 325 1 2 → False :=
  fun a0 a1 => G4 325 0 1 2 lt12 lt29 a0 a1 rfl

theorem c230 : E m 0 2 3 → ¬ W m 325 1 3 → False :=
  fun a0 a1 => G3 325 0 2 3 lt23 lt39 a0 a1 rfl

theorem c231 : E m 1 0 2 → ¬ W m 325 2 2 → W m 325 1 2 → False :=
  fun a0 a1 a2 => G4 325 1 0 2 lt02 lt29 a0 a1 a2

theorem c232 : E m 1 1 3 → ¬ W m 325 2 1 → W m 325 1 1 → W m 325 1 3 → False :=
  fun a0 a1 a2 a3 => G2 325 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c233 : E m 1 2 3 → ¬ W m 325 2 2 → W m 325 1 2 → W m 325 1 3 → False :=
  fun a0 a1 a2 a3 => G2 325 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c234 : E m 1 2 4 → ¬ W m 325 2 2 → W m 325 1 2 → W m 325 1 4 → False :=
  fun a0 a1 a2 a3 => G2 325 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c235 : E m 2 1 2 → ¬ W m 325 3 2 → W m 325 2 2 → False :=
  fun a0 a1 a2 => G4 325 2 1 2 lt12 lt29 a0 a1 a2

theorem c236 : E m 2 1 4 → ¬ W m 325 3 4 → W m 325 2 1 → False :=
  fun a0 a1 a2 => G3 325 2 1 4 lt14 lt49 a0 a1 a2

theorem c237 : E m 2 2 3 → ¬ W m 325 3 3 → W m 325 2 2 → False :=
  fun a0 a1 a2 => G3 325 2 2 3 lt23 lt39 a0 a1 a2

theorem c238 : W m 325 2 2 → ¬ W m 325 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → ¬ E m 2 2 7 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b8 (t := 2) (drops (r := 325) (i := 2) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c239 : E m 3 2 3 → W m 325 3 2 → False :=
  fun a0 a1 => G3 325 3 2 3 lt23 lt39 a0 (f11 h) a1

theorem c240 : E m 3 2 4 → W m 325 3 2 → False :=
  fun a0 a1 => G3 325 3 2 4 lt24 lt49 a0 (f12 h) a1

theorem c241 : E m 3 3 4 → W m 325 3 3 → False :=
  fun a0 a1 => G3 325 3 3 4 lt34 lt49 a0 (f12 h) a1

theorem c242 : E m 3 3 4 → W m 325 3 4 → False :=
  fun a0 a1 => G4 325 3 3 4 lt34 lt49 a0 (f12 h) a1

theorem c243 : E m 0 1 2 → ¬ W m 482 1 2 → False :=
  fun a0 a1 => G3 482 0 1 2 lt12 lt29 a0 a1 rfl

theorem c244 : E m 0 1 3 → ¬ W m 482 1 3 → False :=
  fun a0 a1 => G3 482 0 1 3 lt13 lt39 a0 a1 rfl

theorem c245 : ¬ W m 482 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → False :=
  fun a0 a1 a2 a3 => b16 (t := 0) (drops (r := 482) (i := 1) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c246 : E m 1 1 2 → ¬ W m 482 2 2 → W m 482 1 1 → False :=
  fun a0 a1 a2 => G3 482 1 1 2 lt12 lt29 a0 a1 a2

theorem c247 : E m 1 1 2 → ¬ W m 482 2 2 → W m 482 1 2 → False :=
  fun a0 a1 a2 => G4 482 1 1 2 lt12 lt29 a0 a1 a2

theorem c248 : E m 1 1 3 → ¬ W m 482 2 3 → W m 482 1 1 → False :=
  fun a0 a1 a2 => G3 482 1 1 3 lt13 lt39 a0 a1 a2

theorem c249 : E m 1 2 3 → ¬ W m 482 2 3 → W m 482 1 2 → False :=
  fun a0 a1 a2 => G3 482 1 2 3 lt23 lt39 a0 a1 a2

theorem c250 : W m 482 1 1 → ¬ W m 482 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b16 (t := 1) (drops (r := 482) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c251 : W m 482 1 2 → ¬ W m 482 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b12 (t := 1) (drops (r := 482) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c252 : W m 482 1 3 → ¬ W m 482 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b13 (t := 1) (drops (r := 482) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c253 : E m 2 1 2 → ¬ W m 482 3 2 → W m 482 2 1 → False :=
  fun a0 a1 a2 => G3 482 2 1 2 lt12 lt29 a0 a1 a2

theorem c254 : E m 2 1 2 → ¬ W m 482 3 2 → W m 482 2 2 → False :=
  fun a0 a1 a2 => G4 482 2 1 2 lt12 lt29 a0 a1 a2

theorem c255 : E m 2 2 3 → ¬ W m 482 3 3 → W m 482 2 2 → False :=
  fun a0 a1 a2 => G3 482 2 2 3 lt23 lt39 a0 a1 a2

theorem c256 : E m 2 2 3 → ¬ W m 482 3 3 → W m 482 2 3 → False :=
  fun a0 a1 a2 => G4 482 2 2 3 lt23 lt39 a0 a1 a2

theorem c257 : W m 482 2 2 → ¬ W m 482 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b12 (t := 2) (drops (r := 482) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c258 : W m 482 2 3 → ¬ W m 482 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b13 (t := 2) (drops (r := 482) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c259 : E m 3 1 2 → W m 482 3 2 → False :=
  fun a0 a1 => G4 482 3 1 2 lt12 lt29 a0 (f13 h) a1

theorem c260 : E m 3 2 3 → W m 482 3 2 → False :=
  fun a0 a1 => G3 482 3 2 3 lt23 lt39 a0 (f14 h) a1

theorem c261 : E m 3 2 3 → W m 482 3 3 → False :=
  fun a0 a1 => G4 482 3 2 3 lt23 lt39 a0 (f14 h) a1

theorem c262 : W m 482 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b13 (t := 3) (drops (r := 482) (i := 3) (b := 4) (by decide) (by decide) a0 (f14 h)) a1

theorem c263 : E m 0 0 3 → ¬ W m 419 1 3 → False :=
  fun a0 a1 => G3 419 0 0 3 lt03 lt39 a0 a1 rfl

theorem c264 : E m 0 0 5 → ¬ W m 419 1 0 → False :=
  fun a0 a1 => G2 419 0 0 5 lt05 lt59 a0 a1 rfl rfl

theorem c265 : E m 0 1 5 → ¬ W m 419 1 1 → False :=
  fun a0 a1 => G2 419 0 1 5 lt15 lt59 a0 a1 rfl rfl

theorem c266 : ¬ W m 419 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → ¬ E m 0 0 5 → ¬ E m 0 0 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b17 (t := 0) (drops (r := 419) (i := 0) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5 a6

theorem c267 : E m 1 0 1 → ¬ W m 419 2 1 → W m 419 1 0 → False :=
  fun a0 a1 a2 => G3 419 1 0 1 lt01 lt19 a0 a1 a2

theorem c268 : E m 1 0 1 → ¬ W m 419 2 1 → W m 419 1 1 → False :=
  fun a0 a1 a2 => G4 419 1 0 1 lt01 lt19 a0 a1 a2

theorem c269 : E m 1 0 2 → ¬ W m 419 2 2 → W m 419 1 0 → False :=
  fun a0 a1 a2 => G3 419 1 0 2 lt02 lt29 a0 a1 a2

theorem c270 : E m 1 1 2 → ¬ W m 419 2 2 → W m 419 1 1 → False :=
  fun a0 a1 a2 => G3 419 1 1 2 lt12 lt29 a0 a1 a2

theorem c271 : W m 419 1 3 → ¬ W m 419 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b18 (t := 1) (drops (r := 419) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c272 : E m 2 0 2 → ¬ W m 419 3 2 → W m 419 2 2 → False :=
  fun a0 a1 a2 => G4 419 2 0 2 lt02 lt29 a0 a1 a2

theorem c273 : E m 2 1 2 → ¬ W m 419 3 2 → W m 419 2 1 → False :=
  fun a0 a1 a2 => G3 419 2 1 2 lt12 lt29 a0 a1 a2

theorem c274 : W m 419 2 2 → ¬ W m 419 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b19 (t := 2) (drops (r := 419) (i := 2) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c275 : W m 419 2 3 → ¬ W m 419 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b18 (t := 2) (drops (r := 419) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c276 : E m 3 2 3 → W m 419 3 2 → False :=
  fun a0 a1 => G3 419 3 2 3 lt23 lt39 a0 (f15 h) a1

theorem c277 : W m 419 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → ¬ E m 3 3 6 → False :=
  fun a0 a1 a2 a3 => b18 (t := 3) (drops (r := 419) (i := 3) (b := 6) (by decide) (by decide) a0 (f15 h)) a1 a2 a3

theorem c278 : ¬ W m 500 1 2 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b10 (t := 0) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) rfl a0) a1

theorem c279 : W m 500 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b15 (t := 0) (rises (r := 500) (i := 3) (b := 2) (by decide) (by decide) bitZero a0) a1

theorem c280 : E m 1 2 3 → W m 500 2 2 → ¬ W m 500 1 3 → False :=
  fun a0 a1 a2 => G1 500 1 2 3 lt23 lt39 a0 a1 a2

theorem c281 : W m 500 1 2 → ¬ W m 500 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b10 (t := 1) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c282 : W m 500 2 2 → ¬ W m 500 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b10 (t := 2) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c283 : W m 500 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b10 (t := 3) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 (f16 h)) a1

theorem c284 : E m 0 1 2 → ¬ W m 503 1 1 → False :=
  fun a0 a1 => G2 503 0 1 2 lt12 lt29 a0 a1 rfl rfl

theorem c285 : E m 0 1 3 → W m 503 1 1 → False :=
  fun a0 a1 => G1 503 0 1 3 lt13 lt39 a0 a1 bitZero

theorem c286 : ¬ W m 503 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → False :=
  fun a0 a1 a2 a3 => b20 (t := 0) (drops (r := 503) (i := 0) (b := 3) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c287 : W m 503 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b11 (t := 0) (rises (r := 503) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c288 : E m 1 0 1 → ¬ W m 503 2 0 → W m 503 1 0 → W m 503 1 1 → False :=
  fun a0 a1 a2 a3 => G2 503 1 0 1 lt01 lt19 a0 a1 a2 a3

theorem c289 : E m 1 1 3 → W m 503 2 1 → ¬ W m 503 1 1 → False :=
  fun a0 a1 a2 => G0 503 1 1 3 lt13 lt39 a0 a1 a2

theorem c290 : E m 1 1 3 → W m 503 2 1 → ¬ W m 503 1 3 → False :=
  fun a0 a1 a2 => G1 503 1 1 3 lt13 lt39 a0 a1 a2

theorem c291 : ¬ W m 503 1 1 → W m 503 2 1 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b5 (t := 1) (rises (r := 503) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c292 : E m 2 1 3 → W m 503 3 1 → ¬ W m 503 2 1 → False :=
  fun a0 a1 a2 => G0 503 2 1 3 lt13 lt39 a0 a1 a2

theorem c293 : W m 503 2 0 → ¬ W m 503 3 0 → ¬ E m 2 0 1 → ¬ E m 2 0 2 → ¬ E m 2 0 3 → False :=
  fun a0 a1 a2 a3 a4 => b20 (t := 2) (drops (r := 503) (i := 0) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c294 : ¬ W m 503 2 1 → W m 503 3 1 → ¬ E m 2 0 1 → False :=
  fun a0 a1 a2 => b5 (t := 2) (rises (r := 503) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c295 : E m 3 1 2 → ¬ W m 503 3 1 → False :=
  fun a0 a1 => G0 503 3 1 2 lt12 lt29 a0 (f17 h) a1

theorem c296 : W m 503 3 0 → ¬ E m 3 0 1 → ¬ E m 3 0 2 → ¬ E m 3 0 3 → False :=
  fun a0 a1 a2 a3 => b20 (t := 3) (drops (r := 503) (i := 0) (b := 3) (by decide) (by decide) a0 (f18 h)) a1 a2 a3

theorem c297 : E m 0 1 2 → ¬ W m 498 1 2 → False :=
  fun a0 a1 => G3 498 0 1 2 lt12 lt29 a0 a1 rfl

theorem c298 : E m 0 2 3 → W m 498 1 3 → False :=
  fun a0 a1 => G5 498 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c299 : ¬ W m 498 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → False :=
  fun a0 a1 a2 => b21 (t := 0) (drops (r := 498) (i := 1) (b := 3) (by decide) (by decide) rfl a0) a1 a2

theorem c300 : E m 1 1 2 → ¬ W m 498 2 2 → W m 498 1 1 → False :=
  fun a0 a1 a2 => G3 498 1 1 2 lt12 lt29 a0 a1 a2

theorem c301 : E m 1 1 2 → ¬ W m 498 2 2 → W m 498 1 2 → False :=
  fun a0 a1 a2 => G4 498 1 1 2 lt12 lt29 a0 a1 a2

theorem c302 : W m 498 1 1 → ¬ W m 498 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → False :=
  fun a0 a1 a2 a3 => b21 (t := 1) (drops (r := 498) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c303 : W m 498 1 2 → ¬ W m 498 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b10 (t := 1) (drops (r := 498) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c304 : ¬ W m 498 1 3 → W m 498 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b2 (t := 1) (rises (r := 498) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c305 : E m 2 1 2 → ¬ W m 498 3 2 → W m 498 2 1 → False :=
  fun a0 a1 a2 => G3 498 2 1 2 lt12 lt29 a0 a1 a2

theorem c306 : E m 2 1 2 → ¬ W m 498 3 2 → W m 498 2 2 → False :=
  fun a0 a1 a2 => G4 498 2 1 2 lt12 lt29 a0 a1 a2

theorem c307 : W m 498 2 1 → ¬ W m 498 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → False :=
  fun a0 a1 a2 a3 => b21 (t := 2) (drops (r := 498) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c308 : W m 498 2 2 → ¬ W m 498 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b10 (t := 2) (drops (r := 498) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c309 : ¬ W m 498 2 3 → W m 498 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b2 (t := 2) (rises (r := 498) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c310 : E m 3 1 2 → W m 498 3 1 → False :=
  fun a0 a1 => G3 498 3 1 2 lt12 lt29 a0 (f19 h) a1

theorem c311 : E m 3 1 2 → W m 498 3 2 → False :=
  fun a0 a1 => G4 498 3 1 2 lt12 lt29 a0 (f19 h) a1

theorem c312 : W m 498 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b10 (t := 3) (drops (r := 498) (i := 2) (b := 3) (by decide) (by decide) a0 (f19 h)) a1

theorem c313 : ¬ W m 498 3 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 => b2 (t := 3) (rises (r := 498) (i := 3) (b := 1) (by decide) (by decide) a0 (f20 h)) a1 a2

theorem c314 : E m 0 1 2 → ¬ W m 170 1 2 → False :=
  fun a0 a1 => G3 170 0 1 2 lt12 lt29 a0 a1 rfl

theorem c315 : E m 0 1 3 → ¬ W m 170 1 1 → False :=
  fun a0 a1 => G2 170 0 1 3 lt13 lt39 a0 a1 rfl rfl

theorem c316 : E m 0 1 5 → ¬ W m 170 1 1 → False :=
  fun a0 a1 => G2 170 0 1 5 lt15 lt59 a0 a1 rfl rfl

theorem c317 : E m 0 3 4 → ¬ W m 170 1 4 → False :=
  fun a0 a1 => G3 170 0 3 4 lt34 lt49 a0 a1 rfl

theorem c318 : E m 1 1 2 → ¬ W m 170 2 2 → W m 170 1 1 → False :=
  fun a0 a1 a2 => G3 170 1 1 2 lt12 lt29 a0 a1 a2

theorem c319 : E m 1 1 2 → ¬ W m 170 2 2 → W m 170 1 2 → False :=
  fun a0 a1 a2 => G4 170 1 1 2 lt12 lt29 a0 a1 a2

theorem c320 : E m 1 2 4 → ¬ W m 170 2 2 → W m 170 1 2 → W m 170 1 4 → False :=
  fun a0 a1 a2 a3 => G2 170 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c321 : W m 170 1 1 → ¬ W m 170 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → ¬ E m 1 1 5 → ¬ E m 1 1 6 → ¬ E m 1 1 7 → ¬ E m 1 1 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => b1 (t := 1) (drops (r := 170) (i := 1) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7 a8

theorem c322 : E m 2 1 2 → ¬ W m 170 3 2 → W m 170 2 1 → False :=
  fun a0 a1 a2 => G3 170 2 1 2 lt12 lt29 a0 a1 a2

theorem c323 : E m 2 1 4 → ¬ W m 170 3 4 → W m 170 2 1 → False :=
  fun a0 a1 a2 => G3 170 2 1 4 lt14 lt49 a0 a1 a2

theorem c324 : E m 2 2 3 → ¬ W m 170 3 3 → W m 170 2 2 → False :=
  fun a0 a1 a2 => G3 170 2 2 3 lt23 lt39 a0 a1 a2

theorem c325 : W m 170 2 2 → ¬ W m 170 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → ¬ E m 2 2 7 → ¬ E m 2 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b22 (t := 2) (drops (r := 170) (i := 2) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c326 : E m 3 2 3 → W m 170 3 2 → False :=
  fun a0 a1 => G3 170 3 2 3 lt23 lt39 a0 (f21 h) a1

theorem c327 : E m 3 2 4 → W m 170 3 2 → False :=
  fun a0 a1 => G3 170 3 2 4 lt24 lt49 a0 (f22 h) a1

theorem c328 : E m 3 3 4 → W m 170 3 3 → False :=
  fun a0 a1 => G3 170 3 3 4 lt34 lt49 a0 (f22 h) a1

theorem c329 : E m 3 3 4 → W m 170 3 4 → False :=
  fun a0 a1 => G4 170 3 3 4 lt34 lt49 a0 (f22 h) a1

theorem c330 : E m 0 1 6 → ¬ W m 234 1 1 → False :=
  fun a0 a1 => G2 234 0 1 6 lt16 lt69 a0 a1 rfl rfl

theorem c331 : E m 1 1 2 → ¬ W m 234 2 2 → W m 234 1 1 → False :=
  fun a0 a1 a2 => G3 234 1 1 2 lt12 lt29 a0 a1 a2

theorem c332 : W m 234 1 1 → ¬ W m 234 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → ¬ E m 1 1 5 → ¬ E m 1 1 6 → ¬ E m 1 1 7 → ¬ E m 1 1 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => b1 (t := 1) (drops (r := 234) (i := 1) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7 a8

theorem c333 : E m 2 1 2 → ¬ W m 234 3 2 → W m 234 2 1 → False :=
  fun a0 a1 a2 => G3 234 2 1 2 lt12 lt29 a0 a1 a2

theorem c334 : W m 234 2 2 → ¬ W m 234 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → ¬ E m 2 2 7 → ¬ E m 2 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b22 (t := 2) (drops (r := 234) (i := 2) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c335 : E m 3 2 3 → W m 234 3 2 → False :=
  fun a0 a1 => G3 234 3 2 3 lt23 lt39 a0 (f23 h) a1

theorem c336 : ¬ W m 452 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → False :=
  fun a0 a1 a2 a3 => b23 (t := 0) (drops (r := 452) (i := 2) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c337 : W m 452 1 2 → ¬ W m 452 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b23 (t := 1) (drops (r := 452) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c338 : E m 2 2 4 → ¬ W m 452 3 4 → W m 452 2 2 → False :=
  fun a0 a1 a2 => G3 452 2 2 4 lt24 lt49 a0 a1 a2

theorem c339 : W m 452 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b24 (t := 3) (drops (r := 452) (i := 4) (b := 5) (by decide) (by decide) a0 (f24 h)) a1

theorem c340 : E m 0 0 1 → ¬ W m 497 1 1 → False :=
  fun a0 a1 => G3 497 0 0 1 lt01 lt19 a0 a1 rfl

theorem c341 : E m 0 0 2 → ¬ W m 497 1 2 → False :=
  fun a0 a1 => G3 497 0 0 2 lt02 lt29 a0 a1 rfl

theorem c342 : ¬ W m 497 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → False :=
  fun a0 a1 a2 a3 => b20 (t := 0) (drops (r := 497) (i := 0) (b := 3) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c343 : E m 1 0 1 → ¬ W m 497 2 1 → W m 497 1 0 → False :=
  fun a0 a1 a2 => G3 497 1 0 1 lt01 lt19 a0 a1 a2

theorem c344 : E m 1 0 2 → ¬ W m 497 2 2 → W m 497 1 0 → False :=
  fun a0 a1 a2 => G3 497 1 0 2 lt02 lt29 a0 a1 a2

theorem c345 : E m 1 1 2 → ¬ W m 497 2 2 → W m 497 1 1 → False :=
  fun a0 a1 a2 => G3 497 1 1 2 lt12 lt29 a0 a1 a2

theorem c346 : W m 497 1 0 → ¬ W m 497 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → ¬ E m 1 0 3 → False :=
  fun a0 a1 a2 a3 a4 => b20 (t := 1) (drops (r := 497) (i := 0) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c347 : W m 497 1 1 → ¬ W m 497 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → False :=
  fun a0 a1 a2 a3 => b21 (t := 1) (drops (r := 497) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c348 : W m 497 1 2 → ¬ W m 497 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b10 (t := 1) (drops (r := 497) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c349 : E m 2 0 1 → ¬ W m 497 3 1 → W m 497 2 0 → False :=
  fun a0 a1 a2 => G3 497 2 0 1 lt01 lt19 a0 a1 a2

theorem c350 : E m 2 1 2 → ¬ W m 497 3 2 → W m 497 2 1 → False :=
  fun a0 a1 a2 => G3 497 2 1 2 lt12 lt29 a0 a1 a2

theorem c351 : W m 497 2 1 → ¬ W m 497 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → False :=
  fun a0 a1 a2 a3 => b21 (t := 2) (drops (r := 497) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c352 : W m 497 2 2 → ¬ W m 497 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b10 (t := 2) (drops (r := 497) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c353 : E m 3 1 2 → W m 497 3 1 → False :=
  fun a0 a1 => G3 497 3 1 2 lt12 lt29 a0 (f25 h) a1

theorem c354 : E m 3 1 2 → W m 497 3 2 → False :=
  fun a0 a1 => G4 497 3 1 2 lt12 lt29 a0 (f25 h) a1

theorem c355 : W m 497 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b10 (t := 3) (drops (r := 497) (i := 2) (b := 3) (by decide) (by decide) a0 (f25 h)) a1

theorem c356 : E m 0 1 2 → ¬ W m 162 1 2 → False :=
  fun a0 a1 => G3 162 0 1 2 lt12 lt29 a0 a1 rfl

theorem c357 : ¬ W m 162 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 5 → ¬ E m 0 1 6 → ¬ E m 0 1 7 → ¬ E m 0 1 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b1 (t := 0) (drops (r := 162) (i := 1) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5 a6 a7

theorem c358 : E m 1 1 2 → ¬ W m 162 2 2 → W m 162 1 1 → False :=
  fun a0 a1 a2 => G3 162 1 1 2 lt12 lt29 a0 a1 a2

theorem c359 : E m 1 1 2 → ¬ W m 162 2 2 → W m 162 1 2 → False :=
  fun a0 a1 a2 => G4 162 1 1 2 lt12 lt29 a0 a1 a2

theorem c360 : W m 162 1 2 → ¬ W m 162 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → ¬ E m 1 2 7 → ¬ E m 1 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b22 (t := 1) (drops (r := 162) (i := 2) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c361 : E m 2 2 3 → ¬ W m 162 3 3 → W m 162 2 2 → False :=
  fun a0 a1 a2 => G3 162 2 2 3 lt23 lt39 a0 a1 a2

theorem c362 : E m 2 2 4 → ¬ W m 162 3 4 → W m 162 2 2 → False :=
  fun a0 a1 a2 => G3 162 2 2 4 lt24 lt49 a0 a1 a2

theorem c363 : E m 3 3 5 → W m 162 3 3 → False :=
  fun a0 a1 => G3 162 3 3 5 lt35 lt59 a0 (f26 h) a1

theorem c364 : E m 3 4 5 → W m 162 3 4 → False :=
  fun a0 a1 => G3 162 3 4 5 lt45 lt59 a0 (f26 h) a1

theorem c365 : E m 0 0 1 → ¬ W m 489 1 1 → False :=
  fun a0 a1 => G3 489 0 0 1 lt01 lt19 a0 a1 rfl

theorem c366 : E m 0 0 3 → ¬ W m 489 1 0 → False :=
  fun a0 a1 => G2 489 0 0 3 lt03 lt39 a0 a1 rfl rfl

theorem c367 : E m 0 1 2 → W m 489 1 2 → False :=
  fun a0 a1 => G5 489 0 1 2 lt12 lt29 a0 a1 bitZero bitZero

theorem c368 : E m 0 1 4 → W m 489 1 4 → False :=
  fun a0 a1 => G5 489 0 1 4 lt14 lt49 a0 a1 bitZero bitZero

theorem c369 : ¬ W m 489 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → False :=
  fun a0 a1 a2 a3 a4 => b25 (t := 0) (drops (r := 489) (i := 0) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c370 : W m 489 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b5 (t := 0) (rises (r := 489) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c371 : W m 489 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b6 (t := 0) (rises (r := 489) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c372 : ¬ W m 489 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b13 (t := 0) (drops (r := 489) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c373 : W m 489 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b26 (t := 0) (rises (r := 489) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c374 : E m 1 0 1 → ¬ W m 489 2 1 → W m 489 1 0 → False :=
  fun a0 a1 a2 => G3 489 1 0 1 lt01 lt19 a0 a1 a2

theorem c375 : E m 1 1 2 → W m 489 2 2 → ¬ W m 489 1 1 → ¬ W m 489 1 2 → False :=
  fun a0 a1 a2 a3 => G5 489 1 1 2 lt12 lt29 a0 a1 a2 a3

theorem c376 : E m 1 2 3 → ¬ W m 489 2 3 → W m 489 1 3 → False :=
  fun a0 a1 a2 => G4 489 1 2 3 lt23 lt39 a0 a1 a2

theorem c377 : E m 1 3 4 → W m 489 2 3 → ¬ W m 489 1 4 → False :=
  fun a0 a1 a2 => G1 489 1 3 4 lt34 lt49 a0 a1 a2

theorem c378 : W m 489 1 0 → ¬ W m 489 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → ¬ E m 1 0 3 → ¬ E m 1 0 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b25 (t := 1) (drops (r := 489) (i := 0) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c379 : W m 489 1 1 → ¬ W m 489 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b16 (t := 1) (drops (r := 489) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c380 : ¬ W m 489 1 2 → W m 489 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b6 (t := 1) (rises (r := 489) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c381 : W m 489 1 3 → ¬ W m 489 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b13 (t := 1) (drops (r := 489) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c382 : E m 2 0 1 → ¬ W m 489 3 1 → W m 489 2 0 → False :=
  fun a0 a1 a2 => G3 489 2 0 1 lt01 lt19 a0 a1 a2

theorem c383 : E m 2 1 3 → ¬ W m 489 3 1 → W m 489 2 1 → W m 489 2 3 → False :=
  fun a0 a1 a2 a3 => G2 489 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c384 : E m 2 2 3 → W m 489 3 3 → ¬ W m 489 2 2 → ¬ W m 489 2 3 → False :=
  fun a0 a1 a2 a3 => G5 489 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c385 : E m 3 1 2 → W m 489 3 1 → False :=
  fun a0 a1 => G3 489 3 1 2 lt12 lt29 a0 (f27 h) a1

theorem c386 : E m 3 3 4 → ¬ W m 489 3 3 → False :=
  fun a0 a1 => G0 489 3 3 4 lt34 lt49 a0 (f28 h) a1

theorem c387 : ¬ W m 488 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b13 (t := 0) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c388 : W m 488 1 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b27 (t := 0) (rises (r := 488) (i := 4) (b := 3) (by decide) (by decide) bitZero a0) a1

theorem c389 : W m 488 1 3 → ¬ W m 488 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b13 (t := 1) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c390 : ¬ W m 488 1 4 → W m 488 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b27 (t := 1) (rises (r := 488) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c391 : W m 488 2 3 → ¬ W m 488 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b13 (t := 2) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c392 : ¬ W m 488 2 4 → W m 488 3 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b27 (t := 2) (rises (r := 488) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c393 : W m 488 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b13 (t := 3) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 (f29 h)) a1

theorem c394 : ¬ W m 488 3 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b27 (t := 3) (rises (r := 488) (i := 4) (b := 3) (by decide) (by decide) a0 (f30 h)) a1

theorem c395 : E m 0 0 1 → ¬ W m 465 1 1 → False :=
  fun a0 a1 => G3 465 0 0 1 lt01 lt19 a0 a1 rfl

theorem c396 : E m 0 0 2 → ¬ W m 465 1 2 → False :=
  fun a0 a1 => G3 465 0 0 2 lt02 lt29 a0 a1 rfl

theorem c397 : ¬ W m 465 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b24 (t := 0) (drops (r := 465) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c398 : E m 1 1 2 → ¬ W m 465 2 2 → W m 465 1 1 → False :=
  fun a0 a1 a2 => G3 465 1 1 2 lt12 lt29 a0 a1 a2

theorem c399 : E m 1 1 4 → ¬ W m 465 2 1 → W m 465 1 1 → W m 465 1 4 → False :=
  fun a0 a1 a2 a3 => G2 465 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c400 : E m 1 2 4 → ¬ W m 465 2 2 → W m 465 1 2 → W m 465 1 4 → False :=
  fun a0 a1 a2 a3 => G2 465 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c401 : E m 2 1 2 → ¬ W m 465 3 2 → W m 465 2 1 → False :=
  fun a0 a1 a2 => G3 465 2 1 2 lt12 lt29 a0 a1 a2

theorem c402 : E m 2 2 3 → ¬ W m 465 3 3 → W m 465 2 2 → False :=
  fun a0 a1 a2 => G3 465 2 2 3 lt23 lt39 a0 a1 a2

theorem c403 : W m 465 2 2 → ¬ W m 465 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b23 (t := 2) (drops (r := 465) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c404 : E m 3 2 3 → W m 465 3 2 → False :=
  fun a0 a1 => G3 465 3 2 3 lt23 lt39 a0 (f31 h) a1

theorem c405 : W m 465 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b28 (t := 3) (drops (r := 465) (i := 3) (b := 5) (by decide) (by decide) a0 (f31 h)) a1 a2

theorem c406 : E m 0 1 2 → ¬ W m 486 1 1 → False :=
  fun a0 a1 => G2 486 0 1 2 lt12 lt29 a0 a1 rfl rfl

theorem c407 : E m 0 1 2 → ¬ W m 486 1 2 → False :=
  fun a0 a1 => G3 486 0 1 2 lt12 lt29 a0 a1 rfl

theorem c408 : E m 0 2 3 → ¬ W m 486 1 3 → False :=
  fun a0 a1 => G3 486 0 2 3 lt23 lt39 a0 a1 rfl

theorem c409 : E m 0 3 4 → W m 486 1 4 → False :=
  fun a0 a1 => G5 486 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c410 : ¬ W m 486 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → False :=
  fun a0 a1 a2 a3 => b16 (t := 0) (drops (r := 486) (i := 1) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c411 : ¬ W m 486 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b12 (t := 0) (drops (r := 486) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c412 : E m 1 1 3 → ¬ W m 486 2 1 → W m 486 1 1 → W m 486 1 3 → False :=
  fun a0 a1 a2 a3 => G2 486 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c413 : E m 1 1 3 → ¬ W m 486 2 3 → W m 486 1 1 → False :=
  fun a0 a1 a2 => G3 486 1 1 3 lt13 lt39 a0 a1 a2

theorem c414 : E m 1 2 3 → ¬ W m 486 2 3 → W m 486 1 2 → False :=
  fun a0 a1 a2 => G3 486 1 2 3 lt23 lt39 a0 a1 a2

theorem c415 : E m 1 2 3 → ¬ W m 486 2 3 → W m 486 1 3 → False :=
  fun a0 a1 a2 => G4 486 1 2 3 lt23 lt39 a0 a1 a2

theorem c416 : W m 486 1 1 → ¬ W m 486 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b16 (t := 1) (drops (r := 486) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c417 : W m 486 1 2 → ¬ W m 486 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b12 (t := 1) (drops (r := 486) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c418 : ¬ W m 486 1 4 → W m 486 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 1) (rises (r := 486) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c419 : E m 2 1 2 → ¬ W m 486 3 2 → W m 486 2 1 → False :=
  fun a0 a1 a2 => G3 486 2 1 2 lt12 lt29 a0 a1 a2

theorem c420 : E m 2 1 3 → ¬ W m 486 3 1 → W m 486 2 1 → W m 486 2 3 → False :=
  fun a0 a1 a2 a3 => G2 486 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c421 : E m 2 2 3 → ¬ W m 486 3 2 → W m 486 2 2 → W m 486 2 3 → False :=
  fun a0 a1 a2 a3 => G2 486 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c422 : W m 486 2 1 → ¬ W m 486 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → ¬ E m 2 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b16 (t := 2) (drops (r := 486) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c423 : ¬ W m 486 2 4 → W m 486 3 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 2) (rises (r := 486) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c424 : E m 3 1 2 → W m 486 3 1 → False :=
  fun a0 a1 => G3 486 3 1 2 lt12 lt29 a0 (f32 h) a1

theorem c425 : E m 3 1 2 → W m 486 3 2 → False :=
  fun a0 a1 => G4 486 3 1 2 lt12 lt29 a0 (f32 h) a1

theorem c426 : E m 3 3 4 → ¬ W m 486 3 4 → False :=
  fun a0 a1 => G1 486 3 3 4 lt34 lt49 a0 (f33 h) a1

theorem c427 : W m 486 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → False :=
  fun a0 a1 a2 => b12 (t := 3) (drops (r := 486) (i := 2) (b := 4) (by decide) (by decide) a0 (f32 h)) a1 a2

theorem c428 : E m 0 1 2 → W m 505 1 1 → False :=
  fun a0 a1 => G0 505 0 1 2 lt12 lt29 a0 a1 bitZero

theorem c429 : E m 0 1 2 → W m 505 1 2 → False :=
  fun a0 a1 => G5 505 0 1 2 lt12 lt29 a0 a1 bitZero bitZero

theorem c430 : ¬ W m 505 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → False :=
  fun a0 a1 a2 => b29 (t := 0) (drops (r := 505) (i := 0) (b := 2) (by decide) (by decide) rfl a0) a1 a2

theorem c431 : W m 505 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b5 (t := 0) (rises (r := 505) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c432 : E m 1 0 1 → W m 505 2 0 → ¬ W m 505 1 1 → False :=
  fun a0 a1 a2 => G1 505 1 0 1 lt01 lt19 a0 a1 a2

theorem c433 : E m 1 0 1 → ¬ W m 505 2 1 → W m 505 1 0 → False :=
  fun a0 a1 a2 => G3 505 1 0 1 lt01 lt19 a0 a1 a2

theorem c434 : E m 1 1 2 → W m 505 2 2 → ¬ W m 505 1 1 → ¬ W m 505 1 2 → False :=
  fun a0 a1 a2 a3 => G5 505 1 1 2 lt12 lt29 a0 a1 a2 a3

theorem c435 : W m 505 1 0 → ¬ W m 505 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → False :=
  fun a0 a1 a2 a3 => b29 (t := 1) (drops (r := 505) (i := 0) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c436 : ¬ W m 505 1 1 → W m 505 2 1 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b5 (t := 1) (rises (r := 505) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c437 : ¬ W m 505 1 2 → W m 505 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b6 (t := 1) (rises (r := 505) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c438 : E m 2 0 1 → ¬ W m 505 3 1 → W m 505 2 0 → False :=
  fun a0 a1 a2 => G3 505 2 0 1 lt01 lt19 a0 a1 a2

theorem c439 : W m 505 2 0 → ¬ W m 505 3 0 → ¬ E m 2 0 1 → ¬ E m 2 0 2 → False :=
  fun a0 a1 a2 a3 => b29 (t := 2) (drops (r := 505) (i := 0) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c440 : W m 505 2 1 → ¬ W m 505 3 1 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b30 (t := 2) (drops (r := 505) (i := 1) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c441 : ¬ W m 505 2 1 → W m 505 3 1 → ¬ E m 2 0 1 → False :=
  fun a0 a1 a2 => b5 (t := 2) (rises (r := 505) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c442 : ¬ W m 505 2 2 → W m 505 3 2 → ¬ E m 2 0 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 a3 => b6 (t := 2) (rises (r := 505) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c443 : E m 3 0 1 → W m 505 3 0 → False :=
  fun a0 a1 => G3 505 3 0 1 lt01 lt19 a0 (f34 h) a1

theorem c444 : E m 3 1 2 → ¬ W m 505 3 1 → ¬ W m 505 3 2 → False :=
  fun a0 a1 a2 => G5 505 3 1 2 lt12 lt29 a0 (f35 h) a1 a2

theorem c445 : W m 505 3 1 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b30 (t := 3) (drops (r := 505) (i := 1) (b := 2) (by decide) (by decide) a0 (f34 h)) a1

theorem c446 : ¬ W m 505 3 2 → ¬ E m 3 0 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 a2 => b6 (t := 3) (rises (r := 505) (i := 2) (b := 0) (by decide) (by decide) a0 (f35 h)) a1 a2

theorem c447 : E m 0 0 1 → ¬ W m 385 1 1 → False :=
  fun a0 a1 => G3 385 0 0 1 lt01 lt19 a0 a1 rfl

theorem c448 : E m 0 0 2 → ¬ W m 385 1 2 → False :=
  fun a0 a1 => G3 385 0 0 2 lt02 lt29 a0 a1 rfl

theorem c449 : E m 1 1 2 → ¬ W m 385 2 2 → W m 385 1 1 → False :=
  fun a0 a1 a2 => G3 385 1 1 2 lt12 lt29 a0 a1 a2

theorem c450 : E m 1 1 3 → ¬ W m 385 2 3 → W m 385 1 1 → False :=
  fun a0 a1 a2 => G3 385 1 1 3 lt13 lt39 a0 a1 a2

theorem c451 : W m 385 1 2 → ¬ W m 385 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b19 (t := 1) (drops (r := 385) (i := 2) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c452 : E m 2 2 4 → ¬ W m 385 3 4 → W m 385 2 2 → False :=
  fun a0 a1 a2 => G3 385 2 2 4 lt24 lt49 a0 a1 a2

theorem c453 : E m 2 3 4 → ¬ W m 385 3 4 → W m 385 2 3 → False :=
  fun a0 a1 a2 => G3 385 2 3 4 lt34 lt49 a0 a1 a2

theorem c454 : W m 385 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b31 (t := 3) (drops (r := 385) (i := 4) (b := 6) (by decide) (by decide) a0 (f36 h)) a1 a2

theorem c455 : E m 0 0 2 → ¬ W m 481 1 2 → False :=
  fun a0 a1 => G3 481 0 0 2 lt02 lt29 a0 a1 rfl

theorem c456 : E m 0 0 3 → ¬ W m 481 1 3 → False :=
  fun a0 a1 => G3 481 0 0 3 lt03 lt39 a0 a1 rfl

theorem c457 : ¬ W m 481 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → False :=
  fun a0 a1 a2 a3 a4 => b25 (t := 0) (drops (r := 481) (i := 0) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c458 : E m 1 0 3 → ¬ W m 481 2 3 → W m 481 1 0 → False :=
  fun a0 a1 a2 => G3 481 1 0 3 lt03 lt39 a0 a1 a2

theorem c459 : E m 1 1 2 → ¬ W m 481 2 2 → W m 481 1 2 → False :=
  fun a0 a1 a2 => G4 481 1 1 2 lt12 lt29 a0 a1 a2

theorem c460 : W m 481 1 2 → ¬ W m 481 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b12 (t := 1) (drops (r := 481) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c461 : W m 481 1 3 → ¬ W m 481 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b13 (t := 1) (drops (r := 481) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c462 : E m 2 2 3 → ¬ W m 481 3 3 → W m 481 2 2 → False :=
  fun a0 a1 a2 => G3 481 2 2 3 lt23 lt39 a0 a1 a2

theorem c463 : E m 2 2 3 → ¬ W m 481 3 3 → W m 481 2 3 → False :=
  fun a0 a1 a2 => G4 481 2 2 3 lt23 lt39 a0 a1 a2

theorem c464 : W m 481 2 2 → ¬ W m 481 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b12 (t := 2) (drops (r := 481) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c465 : E m 3 2 3 → W m 481 3 2 → False :=
  fun a0 a1 => G3 481 3 2 3 lt23 lt39 a0 (f37 h) a1

theorem c466 : W m 481 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b13 (t := 3) (drops (r := 481) (i := 3) (b := 4) (by decide) (by decide) a0 (f37 h)) a1

theorem c467 : E m 0 1 6 → ¬ W m 226 1 1 → False :=
  fun a0 a1 => G2 226 0 1 6 lt16 lt69 a0 a1 rfl rfl

theorem c468 : E m 1 1 2 → ¬ W m 226 2 2 → W m 226 1 1 → False :=
  fun a0 a1 a2 => G3 226 1 1 2 lt12 lt29 a0 a1 a2

theorem c469 : E m 2 2 3 → ¬ W m 226 3 3 → W m 226 2 2 → False :=
  fun a0 a1 a2 => G3 226 2 2 3 lt23 lt39 a0 a1 a2

theorem c470 : E m 3 3 4 → W m 226 3 3 → False :=
  fun a0 a1 => G3 226 3 3 4 lt34 lt49 a0 (f38 h) a1

theorem c471 : ¬ W m 484 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b12 (t := 0) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c472 : W m 484 1 2 → ¬ W m 484 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b12 (t := 1) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c473 : E m 2 2 3 → ¬ W m 484 3 3 → W m 484 2 2 → False :=
  fun a0 a1 a2 => G3 484 2 2 3 lt23 lt39 a0 a1 a2

theorem c474 : W m 484 2 2 → ¬ W m 484 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b12 (t := 2) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c475 : E m 3 2 3 → W m 484 3 2 → False :=
  fun a0 a1 => G3 484 3 2 3 lt23 lt39 a0 (f39 h) a1

theorem c476 : W m 484 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b13 (t := 3) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 (f39 h)) a1

theorem c477 : E m 0 1 4 → ¬ W m 242 1 1 → False :=
  fun a0 a1 => G2 242 0 1 4 lt14 lt49 a0 a1 rfl rfl

theorem c478 : E m 0 4 5 → ¬ W m 242 1 4 → False :=
  fun a0 a1 => G2 242 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c479 : ¬ W m 242 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 5 → ¬ E m 0 1 6 → ¬ E m 0 1 7 → ¬ E m 0 1 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b1 (t := 0) (drops (r := 242) (i := 1) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5 a6 a7

theorem c480 : E m 1 1 2 → ¬ W m 242 2 2 → W m 242 1 1 → False :=
  fun a0 a1 a2 => G3 242 1 1 2 lt12 lt29 a0 a1 a2

theorem c481 : E m 1 1 4 → ¬ W m 242 2 1 → W m 242 1 1 → W m 242 1 4 → False :=
  fun a0 a1 a2 a3 => G2 242 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c482 : W m 242 1 1 → ¬ W m 242 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → ¬ E m 1 1 5 → ¬ E m 1 1 6 → ¬ E m 1 1 7 → ¬ E m 1 1 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => b1 (t := 1) (drops (r := 242) (i := 1) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7 a8

theorem c483 : E m 2 1 2 → ¬ W m 242 3 2 → W m 242 2 1 → False :=
  fun a0 a1 a2 => G3 242 2 1 2 lt12 lt29 a0 a1 a2

theorem c484 : W m 242 2 2 → ¬ W m 242 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → ¬ E m 2 2 7 → ¬ E m 2 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b22 (t := 2) (drops (r := 242) (i := 2) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c485 : E m 3 2 3 → W m 242 3 2 → False :=
  fun a0 a1 => G3 242 3 2 3 lt23 lt39 a0 (f40 h) a1

theorem c486 : ¬ W m 418 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 5 → ¬ E m 0 1 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b32 (t := 0) (drops (r := 418) (i := 1) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c487 : E m 1 1 2 → ¬ W m 418 2 2 → W m 418 1 1 → False :=
  fun a0 a1 a2 => G3 418 1 1 2 lt12 lt29 a0 a1 a2

theorem c488 : W m 418 1 1 → ¬ W m 418 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → ¬ E m 1 1 5 → ¬ E m 1 1 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b32 (t := 1) (drops (r := 418) (i := 1) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c489 : E m 2 1 2 → ¬ W m 418 3 2 → W m 418 2 1 → False :=
  fun a0 a1 a2 => G3 418 2 1 2 lt12 lt29 a0 a1 a2

theorem c490 : E m 2 2 3 → ¬ W m 418 3 3 → W m 418 2 2 → False :=
  fun a0 a1 a2 => G3 418 2 2 3 lt23 lt39 a0 a1 a2

theorem c491 : W m 418 2 2 → ¬ W m 418 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b19 (t := 2) (drops (r := 418) (i := 2) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c492 : E m 3 2 3 → W m 418 3 2 → False :=
  fun a0 a1 => G3 418 3 2 3 lt23 lt39 a0 (f41 h) a1

theorem c493 : E m 3 3 4 → W m 418 3 3 → False :=
  fun a0 a1 => G3 418 3 3 4 lt34 lt49 a0 (f42 h) a1

theorem c494 : E m 0 0 2 → ¬ W m 485 1 0 → False :=
  fun a0 a1 => G2 485 0 0 2 lt02 lt29 a0 a1 rfl rfl

theorem c495 : E m 0 0 3 → W m 485 1 0 → False :=
  fun a0 a1 => G1 485 0 0 3 lt03 lt39 a0 a1 bitZero

theorem c496 : E m 0 0 3 → ¬ W m 485 1 3 → False :=
  fun a0 a1 => G3 485 0 0 3 lt03 lt39 a0 a1 rfl

theorem c497 : E m 0 1 2 → W m 485 1 1 → False :=
  fun a0 a1 => G0 485 0 1 2 lt12 lt29 a0 a1 bitZero

theorem c498 : E m 0 1 2 → ¬ W m 485 1 2 → False :=
  fun a0 a1 => G4 485 0 1 2 lt12 lt29 a0 a1 rfl

theorem c499 : E m 0 1 4 → W m 485 1 1 → False :=
  fun a0 a1 => G0 485 0 1 4 lt14 lt49 a0 a1 bitZero

theorem c500 : E m 0 1 4 → W m 485 1 4 → False :=
  fun a0 a1 => G5 485 0 1 4 lt14 lt49 a0 a1 bitZero bitZero

theorem c501 : E m 0 2 3 → ¬ W m 485 1 3 → False :=
  fun a0 a1 => G3 485 0 2 3 lt23 lt39 a0 a1 rfl

theorem c502 : E m 0 3 4 → W m 485 1 4 → False :=
  fun a0 a1 => G5 485 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c503 : ¬ W m 485 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → False :=
  fun a0 a1 a2 a3 a4 => b25 (t := 0) (drops (r := 485) (i := 0) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c504 : W m 485 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b11 (t := 0) (rises (r := 485) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c505 : W m 485 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b26 (t := 0) (rises (r := 485) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c506 : E m 1 0 1 → ¬ W m 485 2 1 → W m 485 1 0 → False :=
  fun a0 a1 a2 => G3 485 1 0 1 lt01 lt19 a0 a1 a2

theorem c507 : E m 1 0 1 → W m 485 2 1 → ¬ W m 485 1 0 → ¬ W m 485 1 1 → False :=
  fun a0 a1 a2 a3 => G5 485 1 0 1 lt01 lt19 a0 a1 a2 a3

theorem c508 : E m 1 1 3 → W m 485 2 3 → ¬ W m 485 1 1 → ¬ W m 485 1 3 → False :=
  fun a0 a1 a2 a3 => G5 485 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c509 : E m 1 1 4 → W m 485 2 4 → ¬ W m 485 1 1 → ¬ W m 485 1 4 → False :=
  fun a0 a1 a2 a3 => G5 485 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c510 : E m 1 2 3 → ¬ W m 485 2 2 → W m 485 1 2 → W m 485 1 3 → False :=
  fun a0 a1 a2 a3 => G2 485 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c511 : E m 1 2 4 → W m 485 2 2 → ¬ W m 485 1 4 → False :=
  fun a0 a1 a2 => G1 485 1 2 4 lt24 lt49 a0 a1 a2

theorem c512 : W m 485 1 0 → ¬ W m 485 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → ¬ E m 1 0 3 → ¬ E m 1 0 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b25 (t := 1) (drops (r := 485) (i := 0) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c513 : W m 485 1 3 → ¬ W m 485 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b13 (t := 1) (drops (r := 485) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c514 : ¬ W m 485 1 4 → W m 485 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b26 (t := 1) (rises (r := 485) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c515 : E m 2 0 1 → ¬ W m 485 3 1 → W m 485 2 0 → False :=
  fun a0 a1 a2 => G3 485 2 0 1 lt01 lt19 a0 a1 a2

theorem c516 : E m 2 1 3 → ¬ W m 485 3 1 → W m 485 2 1 → W m 485 2 3 → False :=
  fun a0 a1 a2 a3 => G2 485 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c517 : E m 2 1 4 → W m 485 3 4 → ¬ W m 485 2 1 → ¬ W m 485 2 4 → False :=
  fun a0 a1 a2 a3 => G5 485 2 1 4 lt14 lt49 a0 a1 a2 a3

theorem c518 : E m 2 2 3 → W m 485 3 3 → ¬ W m 485 2 2 → ¬ W m 485 2 3 → False :=
  fun a0 a1 a2 a3 => G5 485 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c519 : W m 485 2 2 → ¬ W m 485 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b12 (t := 2) (drops (r := 485) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c520 : ¬ W m 485 2 4 → W m 485 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b26 (t := 2) (rises (r := 485) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c521 : E m 3 1 2 → W m 485 3 1 → False :=
  fun a0 a1 => G3 485 3 1 2 lt12 lt29 a0 (f43 h) a1

theorem c522 : E m 3 1 2 → W m 485 3 2 → False :=
  fun a0 a1 => G4 485 3 1 2 lt12 lt29 a0 (f43 h) a1

theorem c523 : E m 3 3 4 → ¬ W m 485 3 4 → False :=
  fun a0 a1 => G1 485 3 3 4 lt34 lt49 a0 (f44 h) a1

theorem c524 : ¬ W m 485 3 3 → ¬ E m 3 0 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 a3 => b11 (t := 3) (rises (r := 485) (i := 3) (b := 0) (by decide) (by decide) a0 (f44 h)) a1 a2 a3

theorem c525 : E m 0 1 2 → ¬ W m 453 1 2 → False :=
  fun a0 a1 => G4 453 0 1 2 lt12 lt29 a0 a1 rfl

theorem c526 : E m 1 1 2 → ¬ W m 453 2 2 → W m 453 1 2 → False :=
  fun a0 a1 a2 => G4 453 1 1 2 lt12 lt29 a0 a1 a2

theorem c527 : E m 2 2 3 → ¬ W m 453 3 3 → W m 453 2 2 → False :=
  fun a0 a1 a2 => G3 453 2 2 3 lt23 lt39 a0 a1 a2

theorem c528 : W m 453 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b28 (t := 3) (drops (r := 453) (i := 3) (b := 5) (by decide) (by decide) a0 (f45 h)) a1 a2

theorem c529 : E m 0 0 1 → ¬ W m 507 1 0 → False :=
  fun a0 a1 => G2 507 0 0 1 lt01 lt19 a0 a1 rfl rfl

theorem c530 : E m 0 1 2 → W m 507 1 1 → False :=
  fun a0 a1 => G1 507 0 1 2 lt12 lt29 a0 a1 bitZero

theorem c531 : ¬ W m 507 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → False :=
  fun a0 a1 a2 => b29 (t := 0) (drops (r := 507) (i := 0) (b := 2) (by decide) (by decide) rfl a0) a1 a2

theorem c532 : ¬ W m 507 1 1 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b30 (t := 0) (drops (r := 507) (i := 1) (b := 2) (by decide) (by decide) rfl a0) a1

theorem c533 : W m 507 1 0 → ¬ W m 507 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → False :=
  fun a0 a1 a2 a3 => b29 (t := 1) (drops (r := 507) (i := 0) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c534 : W m 507 1 1 → ¬ W m 507 2 1 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b30 (t := 1) (drops (r := 507) (i := 1) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c535 : ¬ W m 507 1 1 → W m 507 2 1 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b5 (t := 1) (rises (r := 507) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c536 : E m 2 0 1 → ¬ W m 507 3 0 → W m 507 2 0 → W m 507 2 1 → False :=
  fun a0 a1 a2 a3 => G2 507 2 0 1 lt01 lt19 a0 a1 a2 a3

theorem c537 : E m 2 1 2 → W m 507 3 1 → ¬ W m 507 2 1 → False :=
  fun a0 a1 a2 => G0 507 2 1 2 lt12 lt29 a0 a1 a2

theorem c538 : W m 507 2 0 → ¬ W m 507 3 0 → ¬ E m 2 0 1 → ¬ E m 2 0 2 → False :=
  fun a0 a1 a2 a3 => b29 (t := 2) (drops (r := 507) (i := 0) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c539 : ¬ W m 507 2 1 → W m 507 3 1 → ¬ E m 2 0 1 → False :=
  fun a0 a1 a2 => b5 (t := 2) (rises (r := 507) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c540 : E m 3 1 2 → ¬ W m 507 3 1 → False :=
  fun a0 a1 => G0 507 3 1 2 lt12 lt29 a0 (f46 h) a1

theorem c541 : W m 507 3 0 → ¬ E m 3 0 1 → ¬ E m 3 0 2 → False :=
  fun a0 a1 a2 => b29 (t := 3) (drops (r := 507) (i := 0) (b := 2) (by decide) (by decide) a0 (f47 h)) a1 a2

theorem c542 : E m 0 1 3 → ¬ W m 490 1 1 → False :=
  fun a0 a1 => G2 490 0 1 3 lt13 lt39 a0 a1 rfl rfl

theorem c543 : E m 0 1 3 → ¬ W m 490 1 3 → False :=
  fun a0 a1 => G3 490 0 1 3 lt13 lt39 a0 a1 rfl

theorem c544 : E m 0 1 4 → W m 490 1 1 → False :=
  fun a0 a1 => G1 490 0 1 4 lt14 lt49 a0 a1 bitZero

theorem c545 : E m 0 2 3 → ¬ W m 490 1 3 → False :=
  fun a0 a1 => G4 490 0 2 3 lt23 lt39 a0 a1 rfl

theorem c546 : ¬ W m 490 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → False :=
  fun a0 a1 a2 a3 => b16 (t := 0) (drops (r := 490) (i := 1) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c547 : ¬ W m 490 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b13 (t := 0) (drops (r := 490) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c548 : E m 1 1 3 → ¬ W m 490 2 1 → W m 490 1 1 → W m 490 1 3 → False :=
  fun a0 a1 a2 a3 => G2 490 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c549 : E m 1 2 3 → ¬ W m 490 2 3 → W m 490 1 3 → False :=
  fun a0 a1 a2 => G4 490 1 2 3 lt23 lt39 a0 a1 a2

theorem c550 : E m 1 3 4 → ¬ W m 490 2 4 → W m 490 1 3 → False :=
  fun a0 a1 a2 => G3 490 1 3 4 lt34 lt49 a0 a1 a2

theorem c551 : W m 490 1 1 → ¬ W m 490 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b16 (t := 1) (drops (r := 490) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c552 : W m 490 1 3 → ¬ W m 490 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b13 (t := 1) (drops (r := 490) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c553 : E m 2 1 2 → ¬ W m 490 3 2 → W m 490 2 1 → False :=
  fun a0 a1 a2 => G3 490 2 1 2 lt12 lt29 a0 a1 a2

theorem c554 : E m 2 1 3 → ¬ W m 490 3 1 → W m 490 2 1 → W m 490 2 3 → False :=
  fun a0 a1 a2 a3 => G2 490 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c555 : E m 2 1 4 → ¬ W m 490 3 1 → W m 490 2 1 → W m 490 2 4 → False :=
  fun a0 a1 a2 a3 => G2 490 2 1 4 lt14 lt49 a0 a1 a2 a3

theorem c556 : W m 490 2 1 → ¬ W m 490 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → ¬ E m 2 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b16 (t := 2) (drops (r := 490) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c557 : E m 3 1 2 → W m 490 3 1 → False :=
  fun a0 a1 => G3 490 3 1 2 lt12 lt29 a0 (f48 h) a1

theorem c558 : W m 490 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → False :=
  fun a0 a1 a2 => b12 (t := 3) (drops (r := 490) (i := 2) (b := 4) (by decide) (by decide) a0 (f48 h)) a1 a2

theorem c559 : E m 0 1 4 → W m 495 1 1 → False :=
  fun a0 a1 => G1 495 0 1 4 lt14 lt49 a0 a1 bitZero

theorem c560 : E m 0 3 4 → W m 495 1 3 → False :=
  fun a0 a1 => G1 495 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c561 : W m 495 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b26 (t := 0) (rises (r := 495) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c562 : E m 1 1 3 → W m 495 2 1 → ¬ W m 495 1 1 → False :=
  fun a0 a1 a2 => G0 495 1 1 3 lt13 lt39 a0 a1 a2

theorem c563 : E m 1 1 3 → W m 495 2 1 → ¬ W m 495 1 3 → False :=
  fun a0 a1 a2 => G1 495 1 1 3 lt13 lt39 a0 a1 a2

theorem c564 : E m 1 1 4 → W m 495 2 1 → ¬ W m 495 1 1 → False :=
  fun a0 a1 a2 => G0 495 1 1 4 lt14 lt49 a0 a1 a2

theorem c565 : E m 1 1 4 → W m 495 2 1 → ¬ W m 495 1 4 → False :=
  fun a0 a1 a2 => G1 495 1 1 4 lt14 lt49 a0 a1 a2

theorem c566 : E m 1 2 4 → W m 495 2 2 → ¬ W m 495 1 4 → False :=
  fun a0 a1 a2 => G1 495 1 2 4 lt24 lt49 a0 a1 a2

theorem c567 : ¬ W m 495 1 1 → W m 495 2 1 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b5 (t := 1) (rises (r := 495) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c568 : E m 2 1 3 → W m 495 3 1 → ¬ W m 495 2 1 → False :=
  fun a0 a1 a2 => G0 495 2 1 3 lt13 lt39 a0 a1 a2

theorem c569 : E m 2 1 4 → W m 495 3 1 → ¬ W m 495 2 1 → False :=
  fun a0 a1 a2 => G0 495 2 1 4 lt14 lt49 a0 a1 a2

theorem c570 : E m 2 2 3 → W m 495 3 2 → ¬ W m 495 2 2 → False :=
  fun a0 a1 a2 => G0 495 2 2 3 lt23 lt39 a0 a1 a2

theorem c571 : ¬ W m 495 2 1 → W m 495 3 1 → ¬ E m 2 0 1 → False :=
  fun a0 a1 a2 => b5 (t := 2) (rises (r := 495) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c572 : E m 3 1 2 → ¬ W m 495 3 1 → False :=
  fun a0 a1 => G0 495 3 1 2 lt12 lt29 a0 (f49 h) a1

theorem c573 : E m 3 1 2 → ¬ W m 495 3 2 → False :=
  fun a0 a1 => G1 495 3 1 2 lt12 lt29 a0 (f49 h) a1

theorem c574 : E m 0 0 1 → W m 509 1 0 → False :=
  fun a0 a1 => G1 509 0 0 1 lt01 lt19 a0 a1 bitZero

theorem c575 : ¬ W m 509 1 0 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b33 (t := 0) (drops (r := 509) (i := 0) (b := 1) (by decide) (by decide) rfl a0) a1

theorem c576 : W m 509 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b5 (t := 0) (rises (r := 509) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c577 : W m 509 1 0 → ¬ W m 509 2 0 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b33 (t := 1) (drops (r := 509) (i := 0) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c578 : ¬ W m 509 1 0 → W m 509 2 0 → False :=
  fun a0 a1 => b34 (t := 1) (rises (r := 509) (i := 0) (b := 0) (by decide) (by decide) a0 a1)

theorem c579 : ¬ W m 509 1 1 → W m 509 2 1 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b5 (t := 1) (rises (r := 509) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c580 : W m 509 2 0 → ¬ W m 509 3 0 → ¬ E m 2 0 1 → False :=
  fun a0 a1 a2 => b33 (t := 2) (drops (r := 509) (i := 0) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c581 : ¬ W m 509 2 1 → W m 509 3 1 → ¬ E m 2 0 1 → False :=
  fun a0 a1 a2 => b5 (t := 2) (rises (r := 509) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c582 : W m 509 3 0 → ¬ E m 3 0 1 → False :=
  fun a0 a1 => b33 (t := 3) (drops (r := 509) (i := 0) (b := 1) (by decide) (by decide) a0 (f50 h)) a1

theorem c583 : ¬ W m 509 3 1 → ¬ E m 3 0 1 → False :=
  fun a0 a1 => b5 (t := 3) (rises (r := 509) (i := 1) (b := 0) (by decide) (by decide) a0 (f51 h)) a1

theorem c584 : E m 0 0 2 → ¬ W m 369 1 2 → False :=
  fun a0 a1 => G3 369 0 0 2 lt02 lt29 a0 a1 rfl

theorem c585 : E m 0 4 5 → ¬ W m 369 1 4 → False :=
  fun a0 a1 => G2 369 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c586 : E m 1 2 4 → ¬ W m 369 2 2 → W m 369 1 2 → W m 369 1 4 → False :=
  fun a0 a1 a2 a3 => G2 369 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c587 : W m 369 2 2 → ¬ W m 369 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → ¬ E m 2 2 7 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b8 (t := 2) (drops (r := 369) (i := 2) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c588 : E m 3 2 3 → W m 369 3 2 → False :=
  fun a0 a1 => G3 369 3 2 3 lt23 lt39 a0 (f52 h) a1

theorem c589 : E m 0 0 1 → ¬ W m 483 1 0 → False :=
  fun a0 a1 => G2 483 0 0 1 lt01 lt19 a0 a1 rfl rfl

theorem c590 : ¬ W m 483 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → False :=
  fun a0 a1 a2 a3 a4 => b25 (t := 0) (drops (r := 483) (i := 0) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c591 : W m 483 1 0 → ¬ W m 483 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → ¬ E m 1 0 3 → ¬ E m 1 0 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b25 (t := 1) (drops (r := 483) (i := 0) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c592 : E m 2 0 1 → ¬ W m 483 3 1 → W m 483 2 0 → False :=
  fun a0 a1 a2 => G3 483 2 0 1 lt01 lt19 a0 a1 a2

theorem c593 : E m 2 0 2 → ¬ W m 483 3 2 → W m 483 2 0 → False :=
  fun a0 a1 a2 => G3 483 2 0 2 lt02 lt29 a0 a1 a2

theorem c594 : E m 3 1 2 → W m 483 3 1 → False :=
  fun a0 a1 => G3 483 3 1 2 lt12 lt29 a0 (f53 h) a1

theorem c595 : E m 3 1 2 → W m 483 3 2 → False :=
  fun a0 a1 => G4 483 3 1 2 lt12 lt29 a0 (f53 h) a1

theorem c596 : E m 0 0 3 → ¬ W m 425 1 0 → False :=
  fun a0 a1 => G2 425 0 0 3 lt03 lt39 a0 a1 rfl rfl

theorem c597 : E m 0 0 5 → ¬ W m 425 1 0 → False :=
  fun a0 a1 => G2 425 0 0 5 lt05 lt59 a0 a1 rfl rfl

theorem c598 : ¬ W m 425 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → ¬ E m 0 0 5 → ¬ E m 0 0 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b17 (t := 0) (drops (r := 425) (i := 0) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5 a6

theorem c599 : ¬ W m 425 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → False :=
  fun a0 a1 a2 a3 => b18 (t := 0) (drops (r := 425) (i := 3) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c600 : E m 1 0 1 → ¬ W m 425 2 1 → W m 425 1 0 → False :=
  fun a0 a1 a2 => G3 425 1 0 1 lt01 lt19 a0 a1 a2

theorem c601 : E m 1 0 2 → ¬ W m 425 2 2 → W m 425 1 0 → False :=
  fun a0 a1 a2 => G3 425 1 0 2 lt02 lt29 a0 a1 a2

theorem c602 : E m 1 1 3 → ¬ W m 425 2 3 → W m 425 1 3 → False :=
  fun a0 a1 a2 => G4 425 1 1 3 lt13 lt39 a0 a1 a2

theorem c603 : E m 2 1 2 → ¬ W m 425 3 2 → W m 425 2 1 → False :=
  fun a0 a1 a2 => G3 425 2 1 2 lt12 lt29 a0 a1 a2

theorem c604 : E m 2 1 2 → ¬ W m 425 3 2 → W m 425 2 2 → False :=
  fun a0 a1 a2 => G4 425 2 1 2 lt12 lt29 a0 a1 a2

theorem c605 : E m 2 2 3 → ¬ W m 425 3 3 → W m 425 2 3 → False :=
  fun a0 a1 a2 => G4 425 2 2 3 lt23 lt39 a0 a1 a2

theorem c606 : E m 3 0 3 → W m 425 3 3 → False :=
  fun a0 a1 => G4 425 3 0 3 lt03 lt39 a0 (f54 h) a1

theorem c607 : E m 3 2 3 → W m 425 3 2 → False :=
  fun a0 a1 => G3 425 3 2 3 lt23 lt39 a0 (f54 h) a1

theorem c608 : E m 0 1 2 → W m 506 1 1 → False :=
  fun a0 a1 => G1 506 0 1 2 lt12 lt29 a0 a1 bitZero

theorem c609 : ¬ W m 506 1 1 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b30 (t := 0) (drops (r := 506) (i := 1) (b := 2) (by decide) (by decide) rfl a0) a1

theorem c610 : W m 506 1 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b3 (t := 0) (rises (r := 506) (i := 2) (b := 1) (by decide) (by decide) bitZero a0) a1

theorem c611 : E m 1 1 2 → W m 506 2 1 → ¬ W m 506 1 2 → False :=
  fun a0 a1 a2 => G1 506 1 1 2 lt12 lt29 a0 a1 a2

theorem c612 : W m 506 1 1 → ¬ W m 506 2 1 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b30 (t := 1) (drops (r := 506) (i := 1) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c613 : ¬ W m 506 1 1 → W m 506 2 1 → False :=
  fun a0 a1 => b35 (t := 1) (rises (r := 506) (i := 1) (b := 1) (by decide) (by decide) a0 a1)

theorem c614 : E m 2 1 2 → ¬ W m 506 3 2 → W m 506 2 1 → False :=
  fun a0 a1 a2 => G3 506 2 1 2 lt12 lt29 a0 a1 a2

theorem c615 : W m 506 2 1 → ¬ W m 506 3 1 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b30 (t := 2) (drops (r := 506) (i := 1) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c616 : ¬ W m 506 2 1 → W m 506 3 1 → False :=
  fun a0 a1 => b35 (t := 2) (rises (r := 506) (i := 1) (b := 1) (by decide) (by decide) a0 a1)

theorem c617 : E m 3 1 2 → W m 506 3 1 → W m 506 3 2 → False :=
  fun a0 a1 a2 => G2 506 3 1 2 lt12 lt29 a0 (f55 h) a1 a2

theorem c618 : W m 506 3 1 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b30 (t := 3) (drops (r := 506) (i := 1) (b := 2) (by decide) (by decide) a0 (f55 h)) a1

theorem c619 : W m 506 3 1 → W m 506 3 2 → False :=
  by
    intro a0 a1
    have u0 := (c617 h · a0 a1)
    exact c618 h a0 u0

theorem c620 : E m 2 0 2 → ¬ W m 170 3 2 → ¬ W m 482 3 2 → ¬ E m 2 2 3 → ¬ E m 1 2 3 → W m 170 1 2 → W m 482 1 2 → ¬ E m 0 2 4 → ¬ E m 0 1 4 → W m 494 2 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c83 h a0 ·)
    have u1 := (c84 h a0 ·)
    have u2 := (c85 h a0 ·)
    have u3 := (c86 h a0 ·)
    have u4 := (c87 h a0 ·)
    have u5 := (c257 h · a2 a3 u0)
    have u6 := (c325 h · a1 a3 u0 u1 u2 u3 u4)
    have u7 := yes (c251 h a6 u5 a4 ·)
    have u8 := (c320 h u7 u6 a5 ·)
    have u9 := yes (c146 h u7 a9 ·)
    have u10 := (c317 h · u8)
    exact c145 h u9 a8 a7 u10

theorem c621 : ¬ E m 2 2 3 → E m 0 1 2 → ¬ E m 2 1 2 → ¬ E m 3 1 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c16 h a1 ·)
    have u1 := yes (c278 h · u0)
    have u2 := yes (c143 h · a3)
    have u3 := yes (c142 h · u2 a2)
    have u4 := (c11 h a1 ·)
    have u5 := (c138 h · u4 u0)
    have u6 := (c139 h · u3 u5)
    have u7 := yes (c281 h u1 · u6)
    have u8 := (c17 h a1 ·)
    have u9 := (c18 h a1 ·)
    have u10 := yes (c336 h · u0 u8 u9)
    have u11 := yes (c471 h · u0 u8)
    have u12 := (c429 h a1 ·)
    have u13 := (c428 h a1 ·)
    have u14 := yes (c356 h a1 ·)
    have u15 := yes (c314 h a1 ·)
    have u16 := yes (c243 h a1 ·)
    have u17 := (c12 h a1 ·)
    have u18 := yes (c150 h · a3)
    have u19 := yes (c149 h · u18 a2)
    have u20 := yes (c282 h u7 · a0)
    have u21 := yes (c283 h u20 ·)
    have u22 := (c110 h · u21)
    have u23 := (c260 h u21 ·)
    have u24 := (c326 h u21 ·)
    have u25 := (c475 h u21 ·)
    have u26 := yes (c446 h · u22 a3)
    have u27 := (c620 h · u24 u23 a0 u6 u15 u16 u8 u17 u19)
    have u28 := yes (c442 h · u26 u27 a2)
    have u29 := (c434 h · u28 u13 u12)
    have u30 := yes (c437 h u12 u28 · u29)
    have u31 := (c45 h u30 ·)
    have u32 := (c46 h u30 ·)
    have u33 := (c47 h u30 ·)
    have u34 := (c48 h u30 ·)
    have u35 := (c49 h u30 ·)
    have u36 := yes (c472 h u11 · u6 u31)
    have u37 := yes (c360 h u14 · u6 u31 u32 u33 u34 u35)
    have u38 := yes (c337 h u10 · u6 u31 u32)
    have u39 := yes (c474 h u36 u25 a0 ·)
    have u40 := yes (c338 h u39 · u38)
    have u41 := yes (c362 h u39 · u37)
    have u42 := yes (c339 h u40 ·)
    exact c364 h u42 u41

theorem c622 : ¬ W m 501 3 2 → W m 509 2 0 → ¬ W m 501 2 1 → ¬ E m 3 1 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c202 h a0 · a3)
    have u1 := yes (c201 h u0 · a0)
    have u2 := (c106 h · u0)
    have u3 := (c197 h · u1 a2)
    have u4 := (c582 h · u2)
    exact c580 h a1 u4 u3

theorem c623 : E m 0 1 2 → ¬ E m 2 1 2 → ¬ E m 3 1 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c445 h · a2)
    have u1 := (c440 h · u0 a1)
    have u2 := yes (c143 h · a2)
    have u3 := yes (c142 h · u2 a1)
    have u4 := (c4 h · a0)
    have u5 := (c11 h a0 ·)
    have u6 := (c13 h · a0)
    have u7 := (c16 h a0 ·)
    have u8 := (c183 h a0 ·)
    have u9 := yes (c575 h · u4)
    have u10 := yes (c430 h · u4 u6)
    have u11 := (c138 h · u5 u7)
    have u12 := (c433 h · u1 u10)
    have u13 := (c139 h · u3 u11)
    have u14 := (c193 h u8 · u12)
    have u15 := yes (c577 h u9 · u12)
    have u16 := yes (c621 h · a0 a1 a2)
    have u17 := (c100 h u16 ·)
    have u18 := (c101 h u16 ·)
    have u19 := (c102 h u16 ·)
    have u20 := (c103 h u16 ·)
    have u21 := yes (c141 h u16 u2 ·)
    have u22 := yes (c140 h u11 u21 · u13)
    have u23 := (c59 h u22 ·)
    have u24 := (c60 h u22 ·)
    have u25 := (c61 h u22 ·)
    have u26 := (c62 h u22 ·)
    have u27 := yes (c622 h · u15 u14 a2)
    have u28 := yes (c200 h u16 u27 ·)
    have u29 := yes (c191 h u22 u28 u8 ·)
    have u30 := yes (c188 h u29 · u5 u7)
    have u31 := yes (c153 h u30 ·)
    have u32 := yes (c263 h u30 ·)
    have u33 := yes (c162 h u31 · u23 u24 u25 u26)
    have u34 := yes (c271 h u32 · u23 u24 u25)
    have u35 := yes (c166 h u33 · u17 u18 u19 u20)
    have u36 := yes (c275 h u34 · u17 u18 u19)
    have u37 := (c167 h · u35)
    have u38 := (c168 h · u35)
    have u39 := (c169 h · u35)
    exact c277 h u36 u37 u38 u39

theorem c624 : W m 509 2 0 → E m 2 2 3 → E m 1 1 2 → ¬ E m 3 1 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c50 h a2 ·)
    have u1 := (c41 h a2 ·)
    have u2 := yes (c150 h · a3)
    have u3 := yes (c148 h a1 u2 ·)
    have u4 := yes (c147 h · u3 u1 u0)
    have u5 := (c144 h · u4)
    have u6 := (c388 h · u5)
    have u7 := yes (c143 h · a3)
    have u8 := yes (c141 h a1 u7 ·)
    have u9 := yes (c140 h · u8 u1 u0)
    have u10 := (c100 h a1 ·)
    have u11 := yes (c578 h · a0)
    have u12 := (c574 h · u11)
    have u13 := (c186 h · u12)
    have u14 := (c189 h a2 · u13)
    have u15 := yes (c622 h · a0 u14 a3)
    have u16 := yes (c199 h a1 u15 ·)
    have u17 := yes (c200 h a1 u15 ·)
    have u18 := yes (c190 h a2 u16 u13 ·)
    have u19 := (c185 h · u18)
    have u20 := yes (c138 h u9 · u19)
    have u21 := (c184 h u20 ·)
    have u22 := yes (c315 h u20 ·)
    have u23 := yes (c196 h u21 u17 · u1 u0)
    have u24 := yes (c318 h a2 · u22)
    have u25 := (c57 h u23 ·)
    have u26 := yes (c324 h a1 · u24)
    have u27 := (c390 h u6 · u25)
    have u28 := (c328 h · u26)
    have u29 := (c392 h u27 · u10)
    exact c394 h u29 u28

theorem c625 : E m 2 2 3 → E m 1 1 2 → ¬ E m 3 1 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c34 h · a1)
    have u1 := (c624 h · a0 a1 a2)
    have u2 := (c577 h · u1 u0)
    have u3 := yes (c575 h u2 ·)
    have u4 := yes (c151 h u3 ·)
    have u5 := yes (c395 h u3 ·)
    have u6 := yes (c157 h a1 · u4)
    have u7 := yes (c398 h a1 · u5)
    have u8 := yes (c163 h a0 · u6)
    have u9 := yes (c402 h a0 · u7)
    have u10 := (c167 h · u8)
    have u11 := (c168 h · u8)
    exact c405 h u9 u10 u11

theorem c626 : E m 0 0 1 → ¬ E m 2 2 3 → E m 1 1 2 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c5 h a0 ·)
    have u1 := (c6 h a0 ·)
    have u2 := (c7 h a0 ·)
    have u3 := (c8 h a0 ·)
    have u4 := (c9 h a0 ·)
    have u5 := (c10 h a0 ·)
    have u6 := yes (c151 h a0 ·)
    have u7 := yes (c340 h a0 ·)
    have u8 := yes (c447 h a0 ·)
    have u9 := yes (c245 h · a3 u0 u1)
    have u10 := yes (c357 h · a3 u0 u1 u2 u3 u4 u5)
    have u11 := yes (c157 h a2 · u6)
    have u12 := yes (c345 h a2 · u7)
    have u13 := yes (c449 h a2 · u8)
    have u14 := yes (c246 h a2 · u9)
    have u15 := yes (c358 h a2 · u10)
    have u16 := yes (c352 h u12 · a1)
    have u17 := yes (c355 h u16 ·)
    have u18 := (c260 h u17 ·)
    have u19 := yes (c257 h u14 u18 a1 ·)
    have u20 := yes (c362 h u19 · u15)
    have u21 := yes (c164 h u19 · u11)
    have u22 := yes (c452 h u19 · u13)
    have u23 := (c364 h · u20)
    have u24 := (c171 h · u21)
    exact c454 h u22 u23 u24

theorem c627 : W m 257 2 2 → ¬ E m 2 2 3 → E m 1 1 2 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c626 h · a1 a2 a3)
    have u1 := (c155 h · u0)
    have u2 := (c53 h a2 ·)
    have u3 := (c52 h a2 ·)
    have u4 := (c51 h a2 ·)
    have u5 := (c50 h a2 ·)
    have u6 := yes (c159 h a2 a0 u1 ·)
    have u7 := (c154 h · u6)
    have u8 := yes (c156 h u6 · a3)
    have u9 := yes (c278 h · u7)
    have u10 := yes (c448 h u8 ·)
    have u11 := yes (c455 h u8 ·)
    have u12 := yes (c281 h u9 · u5)
    have u13 := yes (c451 h u10 · u5 u4 u3 u2)
    have u14 := yes (c460 h u11 · u5 u4)
    have u15 := yes (c282 h u12 · a1)
    have u16 := yes (c283 h u15 ·)
    have u17 := (c465 h u16 ·)
    have u18 := yes (c464 h u14 u17 a1 ·)
    have u19 := yes (c164 h u18 · a0)
    have u20 := yes (c452 h u18 · u13)
    have u21 := (c170 h · u19)
    have u22 := (c171 h · u19)
    exact c454 h u20 u21 u22

theorem c628 : E m 3 2 3 → E m 2 0 2 → ¬ E m 2 2 3 → E m 1 1 2 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c87 h a1 ·)
    have u1 := (c86 h a1 ·)
    have u2 := (c85 h a1 ·)
    have u3 := (c84 h a1 ·)
    have u4 := (c83 h a1 ·)
    have u5 := (c276 h a0 ·)
    have u6 := (c326 h a0 ·)
    have u7 := (c335 h a0 ·)
    have u8 := (c485 h a0 ·)
    have u9 := (c492 h a0 ·)
    have u10 := (c272 h a1 u5 ·)
    have u11 := (c325 h · u6 a2 u4 u3 u2 u1 u0)
    have u12 := (c334 h · u7 a2 u4 u3 u2 u1 u0)
    have u13 := (c484 h · u8 a2 u4 u3 u2 u1 u0)
    have u14 := (c491 h · u9 a2 u4 u3 u2)
    have u15 := (c270 h a3 u10 ·)
    have u16 := (c318 h a3 u11 ·)
    have u17 := (c331 h a3 u12 ·)
    have u18 := (c480 h a3 u13 ·)
    have u19 := (c487 h a3 u14 ·)
    have u20 := (c265 h · u15)
    have u21 := (c315 h · u16)
    have u22 := (c330 h · u17)
    have u23 := (c477 h · u18)
    exact c486 h u19 a4 u21 u23 u20 u22

theorem c629 : ¬ E m 0 1 2 → ¬ W m 506 2 1 → ¬ E m 3 1 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c445 h · a2)
    have u1 := yes (c609 h · a0)
    have u2 := yes (c612 h u1 a1 ·)
    have u3 := (c34 h · u2)
    have u4 := (c43 h · u2)
    have u5 := (c50 h u2 ·)
    have u6 := (c625 h · u2 a2)
    have u7 := (c626 h · u6 u2 a0)
    have u8 := yes (c575 h · u7)
    have u9 := yes (c577 h u8 · u3)
    have u10 := (c627 h · u6 u2 a0)
    have u11 := (c158 h u2 u10 ·)
    have u12 := (c152 h · u11)
    have u13 := yes (c430 h · u7 u12)
    have u14 := yes (c435 h u13 · u3 u4)
    have u15 := (c438 h · u0 u14)
    have u16 := yes (c580 h u9 · u15)
    have u17 := yes (c582 h u16 ·)
    have u18 := (c443 h u17 ·)
    have u19 := yes (c439 h u14 u18 u15 ·)
    have u20 := (c628 h · u19 u6 u2 a0)
    have u21 := (c283 h · u20)
    have u22 := (c312 h · u20)
    have u23 := (c282 h · u21 u6)
    have u24 := (c308 h · u22 u6)
    have u25 := (c281 h · u23 u5)
    have u26 := (c300 h u2 u24 ·)
    have u27 := yes (c278 h u25 ·)
    have u28 := yes (c299 h u26 a0 ·)
    exact c26 h u28 u27

theorem c630 : E m 1 1 2 → E m 2 1 2 → W m 498 1 2 → W m 482 1 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c247 h a0 · a3)
    have u1 := yes (c301 h a0 · a2)
    have u2 := yes (c254 h a1 · u0)
    have u3 := yes (c306 h a1 · u1)
    have u4 := (c260 h · u2)
    exact c312 h u3 u4

theorem c631 : W m 505 2 0 → ¬ E m 2 0 2 → ¬ E m 2 0 1 → ¬ W m 509 1 1 → ¬ W m 505 1 1 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c432 h · a0 a4)
    have u1 := yes (c439 h a0 · a2 a1)
    have u2 := (c579 h a3 · u0)
    have u3 := (c443 h · u1)
    have u4 := (c581 h u2 · a2)
    exact c583 h u4 u3

theorem c632 : ¬ E m 3 2 3 → ¬ W m 505 2 0 → ¬ E m 1 1 2 → W m 500 1 2 → E m 2 1 2 → W m 486 1 1 → W m 325 1 2 → ¬ E m 0 0 2 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c92 h a4 ·)
    have u1 := (c91 h a4 ·)
    have u2 := (c90 h a4 ·)
    have u3 := (c89 h a4 ·)
    have u4 := (c88 h a4 ·)
    have u5 := yes (c430 h · a8 a7)
    have u6 := (c283 h · a0)
    have u7 := (c355 h · a0)
    have u8 := (c282 h · u6 u4)
    have u9 := (c350 h a4 u7 ·)
    have u10 := yes (c281 h a3 u8 ·)
    have u11 := (c44 h · u10)
    have u12 := (c58 h · u10)
    have u13 := yes (c435 h u5 a1 · u11)
    have u14 := (c36 h u13 ·)
    have u15 := (c343 h u13 u9 ·)
    have u16 := yes (c416 h a5 · a2 u12 u14)
    have u17 := yes (c342 h u15 a8 a7 ·)
    have u18 := yes (c419 h a4 · u16)
    have u19 := yes (c227 h u17 ·)
    have u20 := yes (c427 h u18 a0 ·)
    have u21 := yes (c233 h u10 · a6 u19)
    have u22 := (c240 h u20 ·)
    exact c238 h u21 u22 u4 u3 u2 u1 u0

theorem c633 : E m 0 1 2 → ¬ E m 3 1 2 → False :=
  by
    intro a0 a1
    have u0 := (c4 h · a0)
    have u1 := (c13 h · a0)
    have u2 := (c16 h a0 ·)
    have u3 := yes (c229 h a0 ·)
    have u4 := yes (c243 h a0 ·)
    have u5 := yes (c297 h a0 ·)
    have u6 := yes (c406 h a0 ·)
    have u7 := (c428 h a0 ·)
    have u8 := yes (c623 h a0 · a1)
    have u9 := (c576 h · u0)
    have u10 := yes (c430 h · u0 u1)
    have u11 := yes (c278 h · u2)
    have u12 := (c73 h · u8)
    have u13 := (c81 h · u8)
    have u14 := (c630 h · u8 u5 u4)
    have u15 := (c631 h · u13 u12 u9 u7)
    have u16 := yes (c632 h · u15 u14 u11 u8 u6 u3 u1 u0)
    have u17 := (c209 h u16 ·)
    have u18 := (c239 h u16 ·)
    have u19 := (c276 h u16 ·)
    have u20 := (c607 h u16 ·)
    have u21 := (c207 h u8 u17 ·)
    have u22 := (c235 h u8 u18 ·)
    have u23 := (c273 h u8 u19 ·)
    have u24 := (c603 h u8 u20 ·)
    have u25 := (c231 h · u22 u3)
    have u26 := yes (c435 h u10 u15 · u25)
    have u27 := (c205 h u26 u21 ·)
    have u28 := (c267 h u26 u23 ·)
    have u29 := (c600 h u26 u24 ·)
    have u30 := (c203 h · u27)
    have u31 := (c204 h · u27)
    have u32 := (c264 h · u28)
    have u33 := (c596 h · u29)
    exact c598 h u29 u0 u1 u33 u30 u32 u31

theorem c634 : E m 3 2 3 → E m 1 0 1 → E m 2 1 2 → ¬ E m 1 1 2 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c40 h a1 ·)
    have u1 := (c39 h a1 ·)
    have u2 := (c38 h a1 ·)
    have u3 := (c37 h a1 ·)
    have u4 := (c36 h a1 ·)
    have u5 := (c35 h a1 ·)
    have u6 := (c276 h a0 ·)
    have u7 := (c326 h a0 ·)
    have u8 := (c335 h a0 ·)
    have u9 := (c485 h a0 ·)
    have u10 := (c492 h a0 ·)
    have u11 := (c273 h a2 u6 ·)
    have u12 := (c322 h a2 u7 ·)
    have u13 := (c333 h a2 u8 ·)
    have u14 := (c483 h a2 u9 ·)
    have u15 := (c489 h a2 u10 ·)
    have u16 := (c268 h a1 u11 ·)
    have u17 := (c321 h · u12 a3 u5 u4 u3 u2 u1 u0)
    have u18 := (c332 h · u13 a3 u5 u4 u3 u2 u1 u0)
    have u19 := (c482 h · u14 a3 u5 u4 u3 u2 u1 u0)
    have u20 := (c488 h · u15 a3 u5 u4 u3 u2)
    have u21 := (c265 h · u16)
    have u22 := (c315 h · u17)
    have u23 := (c330 h · u18)
    have u24 := (c477 h · u19)
    exact c486 h u20 a4 u22 u24 u21 u23

theorem c635 : E m 1 0 1 → E m 2 1 2 → ¬ E m 1 1 2 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c35 h a0 ·)
    have u1 := (c36 h a0 ·)
    have u2 := (c37 h a0 ·)
    have u3 := (c38 h a0 ·)
    have u4 := (c39 h a0 ·)
    have u5 := (c40 h a0 ·)
    have u6 := (c634 h · a0 a1 a2 a3)
    have u7 := (c312 h · u6)
    have u8 := (c305 h a1 u7 ·)
    have u9 := (c302 h · u8 a2 u0)
    have u10 := yes (c299 h u9 a3 ·)
    have u11 := yes (c315 h u10 ·)
    have u12 := yes (c542 h u10 ·)
    have u13 := yes (c321 h u11 · a2 u0 u1 u2 u3 u4 u5)
    have u14 := yes (c551 h u12 · a2 u0 u1)
    have u15 := yes (c322 h a1 · u13)
    have u16 := yes (c553 h a1 · u14)
    have u17 := (c327 h · u15)
    exact c558 h u16 u6 u17

theorem c636 : E m 0 1 3 → ¬ W m 500 2 2 → W m 501 2 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c26 h a0 ·)
    have u1 := (c184 h a0 ·)
    have u2 := yes (c278 h · u0)
    have u3 := (c192 h · a2 u1)
    exact c281 h u2 a1 u3

theorem c637 : ¬ E m 3 2 3 → W m 501 2 2 → ¬ E m 0 0 1 → E m 2 1 2 → ¬ E m 1 1 2 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c88 h a3 ·)
    have u1 := (c283 h · a0)
    have u2 := (c312 h · a0)
    have u3 := (c355 h · a0)
    have u4 := (c282 h · u1 u0)
    have u5 := (c305 h a3 u2 ·)
    have u6 := (c352 h · u3 u0)
    have u7 := (c636 h · u4 a1)
    have u8 := yes (c299 h · a5 u7)
    have u9 := yes (c302 h u8 u5 a4 ·)
    have u10 := (c58 h u9 ·)
    have u11 := (c281 h · u4 u10)
    have u12 := (c348 h · u6 u10)
    have u13 := yes (c278 h u11 ·)
    have u14 := (c341 h · u12)
    have u15 := (c23 h · u13)
    have u16 := (c185 h u13 ·)
    have u17 := yes (c342 h · a2 u14 u15)
    have u18 := yes (c195 h u16 a1 · a4)
    exact c344 h u18 u6 u17

theorem c638 : E m 0 2 3 → ¬ W m 425 2 2 → ¬ W m 419 2 2 → ¬ W m 337 2 2 → W m 501 2 2 → ¬ E m 0 0 1 → ¬ E m 1 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c14 h · a0)
    have u1 := (c23 h · a0)
    have u2 := (c185 h a0 ·)
    have u3 := yes (c195 h u2 a4 · a6)
    have u4 := (c601 h u3 a1 ·)
    have u5 := (c206 h u3 a3 ·)
    have u6 := (c269 h u3 a2 ·)
    have u7 := (c597 h · u4)
    have u8 := (c203 h · u5)
    have u9 := (c204 h · u5)
    exact c266 h u6 a5 u0 u1 u8 u7 u9

theorem c639 : ¬ E m 0 0 2 → ¬ W m 425 2 2 → ¬ W m 419 2 2 → ¬ W m 337 2 2 → ¬ E m 0 0 1 → ¬ W m 505 2 0 → ¬ E m 1 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c430 h · a4 a0)
    have u1 := yes (c435 h u0 a5 a6 ·)
    have u2 := (c601 h u1 a1 ·)
    have u3 := (c206 h u1 a3 ·)
    have u4 := (c269 h u1 a2 ·)
    have u5 := (c596 h · u2)
    have u6 := (c597 h · u2)
    have u7 := (c203 h · u3)
    have u8 := (c204 h · u3)
    exact c266 h u4 a4 a0 u5 u7 u6 u8

theorem c640 : E m 1 2 4 → W m 369 1 2 → W m 465 1 2 → ¬ W m 369 2 2 → ¬ W m 465 2 2 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c400 h a0 a4 a2 ·)
    have u1 := (c586 h a0 a3 a1 ·)
    have u2 := yes (c397 h u0 ·)
    exact c585 h u2 u1

theorem c641 : ¬ E m 0 0 1 → ¬ W m 505 2 0 → E m 2 1 2 → ¬ E m 3 1 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c633 h · a3)
    have u1 := yes (c629 h u0 · a3)
    have u2 := (c610 h · u0)
    have u3 := (c611 h · u1 u2)
    have u4 := (c635 h · a2 u3 u0)
    have u5 := (c92 h a2 ·)
    have u6 := (c91 h a2 ·)
    have u7 := (c90 h a2 ·)
    have u8 := (c89 h a2 ·)
    have u9 := (c88 h a2 ·)
    have u10 := (c186 h · a0)
    have u11 := yes (c575 h · a0)
    have u12 := (c193 h u10 · u4)
    have u13 := yes (c577 h u11 · u4)
    have u14 := yes (c622 h · u13 u12 a3)
    have u15 := yes (c198 h a2 u14 u12 ·)
    have u16 := yes (c637 h · u15 a0 a2 u3 u0)
    have u17 := (c209 h u16 ·)
    have u18 := (c276 h u16 ·)
    have u19 := (c404 h u16 ·)
    have u20 := (c475 h u16 ·)
    have u21 := (c588 h u16 ·)
    have u22 := (c607 h u16 ·)
    have u23 := (c208 h · u17 u9 u8 u7 u6 u5)
    have u24 := (c274 h · u18 u9 u8 u7 u6)
    have u25 := (c403 h · u19 u9 u8 u7)
    have u26 := (c474 h · u20 u9 u8)
    have u27 := (c587 h · u21 u9 u8 u7 u6 u5)
    have u28 := (c604 h a2 u22 ·)
    have u29 := (c638 h · u28 u24 u23 u15 a0 u3)
    have u30 := (c279 h · u29)
    have u31 := yes (c639 h · u28 u24 u23 a0 a1 u4)
    have u32 := (c2 h u31 ·)
    have u33 := (c15 h u31 ·)
    have u34 := yes (c396 h u31 ·)
    have u35 := yes (c584 h u31 ·)
    have u36 := yes (c471 h · u29 u33)
    have u37 := (c640 h · u35 u34 u27 u25)
    have u38 := yes (c472 h u36 u26 · u37)
    have u39 := (c280 h u38 · u30)
    have u40 := yes (c192 h u38 u15 ·)
    have u41 := (c636 h · u39 u15)
    exact c188 h u40 u32 u41 u29

theorem c642 : ¬ E m 1 1 3 → W m 242 1 1 → W m 482 1 1 → W m 465 1 1 → W m 497 1 1 → E m 2 1 2 → ¬ E m 1 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c347 h a4 · a6 a0)
    have u1 := yes (c350 h a5 · u0)
    have u2 := yes (c355 h u1 ·)
    have u3 := (c260 h u2 ·)
    have u4 := (c404 h u2 ·)
    have u5 := (c485 h u2 ·)
    have u6 := (c253 h a5 u3 ·)
    have u7 := (c401 h a5 u4 ·)
    have u8 := (c483 h a5 u5 ·)
    have u9 := yes (c250 h a2 u6 a6 a0 ·)
    have u10 := (c399 h u9 u7 a3 ·)
    have u11 := (c481 h u9 u8 a1 ·)
    have u12 := yes (c397 h u10 ·)
    exact c478 h u12 u11

theorem c643 : E m 2 3 4 → W m 385 2 3 → W m 257 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c165 h a0 · a2)
    have u1 := yes (c453 h a0 · a1)
    have u2 := (c170 h · u0)
    have u3 := (c171 h · u0)
    exact c454 h u1 u2 u3

theorem c644 : E m 0 0 1 → E m 2 1 2 → ¬ E m 1 1 2 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c88 h a1 ·)
    have u1 := (c5 h a0 ·)
    have u2 := (c6 h a0 ·)
    have u3 := (c7 h a0 ·)
    have u4 := (c8 h a0 ·)
    have u5 := (c9 h a0 ·)
    have u6 := (c10 h a0 ·)
    have u7 := yes (c151 h a0 ·)
    have u8 := yes (c340 h a0 ·)
    have u9 := yes (c395 h a0 ·)
    have u10 := yes (c447 h a0 ·)
    have u11 := yes (c245 h · a3 u1 u2)
    have u12 := yes (c546 h · a3 u1 u2)
    have u13 := yes (c479 h · a3 u1 u2 u3 u4 u5 u6)
    have u14 := yes (c642 h · u13 u11 u9 u8 a1 a2)
    have u15 := (c58 h u14 ·)
    have u16 := yes (c160 h u14 · u7)
    have u17 := yes (c450 h u14 · u10)
    have u18 := yes (c248 h u14 · u11)
    have u19 := (c643 h · u17 u16)
    have u20 := yes (c258 h u18 · u19)
    have u21 := (c261 h · u20)
    have u22 := yes (c262 h u20 ·)
    have u23 := yes (c225 h · u21)
    have u24 := (c114 h · u22)
    have u25 := yes (c221 h · u23 u0)
    have u26 := (c558 h · u21 u24)
    have u27 := yes (c217 h · u25 u15)
    have u28 := (c553 h a1 u26 ·)
    have u29 := (c210 h · u27)
    have u30 := (c548 h u14 u28 u12 ·)
    exact c547 h u30 u29

theorem c645 : ¬ E m 3 1 2 → ¬ W m 506 3 1 → False :=
  by
    intro a0 a1
    have u0 := (c633 h · a0)
    have u1 := (c610 h · u0)
    have u2 := yes (c629 h u0 · a0)
    have u3 := (c611 h · u2 u1)
    have u4 := yes (c615 h u2 a1 ·)
    have u5 := (c73 h · u4)
    have u6 := (c81 h · u4)
    have u7 := (c644 h · u4 u3 u0)
    have u8 := (c431 h · u7)
    have u9 := (c576 h · u7)
    have u10 := yes (c641 h u7 · u4 a0)
    exact c631 h u10 u6 u5 u9 u8

theorem c646 : E m 1 0 1 → ¬ E m 1 1 2 → ¬ W m 486 2 1 → E m 2 1 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c35 h a0 ·)
    have u1 := (c36 h a0 ·)
    have u2 := yes (c635 h a0 a3 a1 ·)
    have u3 := (c416 h · a2 a1 u0 u1)
    exact c406 h u2 u3

theorem c647 : ¬ E m 1 1 2 → ¬ W m 509 2 0 → W m 507 2 1 → ¬ W m 486 2 1 → E m 2 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c646 h · a0 a3 a4)
    have u1 := yes (c535 h · a2 u0)
    have u2 := (c577 h · a1 u0)
    have u3 := (c530 h · u1)
    have u4 := yes (c575 h u2 ·)
    exact c644 h u4 a4 a0 u3

theorem c648 : E m 2 1 2 → E m 3 1 2 → False :=
  by
    intro a0 a1
    have u0 := (c107 h · a1)
    have u1 := (c582 h · u0)
    have u2 := yes (c540 h a1 ·)
    have u3 := (c425 h a1 ·)
    have u4 := (c259 h a1 ·)
    have u5 := (c137 h a1 ·)
    have u6 := (c73 h · a0)
    have u7 := (c133 h a0 u5 ·)
    have u8 := (c254 h a0 u4 ·)
    have u9 := (c419 h a0 u3 ·)
    have u10 := yes (c537 h a0 u2 ·)
    have u11 := (c580 h · u1 u6)
    have u12 := yes (c647 h · u11 u10 u9 a0)
    have u13 := (c129 h u12 u7 ·)
    have u14 := (c128 h u12 u7 ·)
    have u15 := (c246 h u12 u8 ·)
    have u16 := (c115 h · u13)
    have u17 := (c116 h · u14)
    have u18 := (c117 h · u14)
    exact c245 h u15 u16 u17 u18

theorem c649 : E m 0 0 1 → ¬ E m 0 1 2 → E m 1 1 2 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c151 h a0 ·)
    have u1 := yes (c395 h a0 ·)
    have u2 := yes (c626 h a0 · a2 a1)
    have u3 := yes (c157 h a2 · u0)
    have u4 := yes (c398 h a2 · u1)
    have u5 := yes (c163 h u2 · u3)
    have u6 := yes (c402 h u2 · u4)
    have u7 := (c167 h · u5)
    have u8 := (c168 h · u5)
    exact c405 h u6 u7 u8

theorem c650 : E m 0 1 3 → ¬ E m 0 0 2 → ¬ W m 482 2 3 → ¬ W m 497 2 0 → ¬ E m 0 0 1 → E m 1 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c43 h · a5)
    have u1 := (c34 h · a5)
    have u2 := (c22 h · a0)
    have u3 := yes (c244 h a0 ·)
    have u4 := yes (c342 h · a4 a1 u2)
    have u5 := yes (c252 h u3 a2 ·)
    have u6 := yes (c346 h u4 a3 u1 u0 ·)
    exact c57 h u6 u5

theorem c651 : ¬ E m 3 3 4 → E m 2 2 3 → ¬ W m 497 2 0 → ¬ E m 0 1 2 → E m 1 1 2 → ¬ W m 250 3 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c100 h a1 ·)
    have u1 := (c649 h · a3 a4)
    have u2 := (c51 h a4 ·)
    have u3 := (c50 h a4 ·)
    have u4 := (c262 h · a0)
    have u5 := (c393 h · a0)
    have u6 := (c466 h · a0)
    have u7 := (c476 h · a0)
    have u8 := (c255 h a1 u4 ·)
    have u9 := (c256 h a1 u4 ·)
    have u10 := (c391 h · u5 u0)
    have u11 := (c462 h a1 u6 ·)
    have u12 := (c473 h a1 u7 ·)
    have u13 := (c246 h a4 u8 ·)
    have u14 := (c459 h a4 u11 ·)
    have u15 := (c472 h · u12 u3 u2)
    have u16 := (c455 h · u14)
    have u17 := (c650 h · u16 u9 a2 u1 a4)
    have u18 := yes (c245 h u13 a3 u17 ·)
    have u19 := (c30 h u18 ·)
    have u20 := (c31 h u18 ·)
    have u21 := yes (c117 h u18 ·)
    have u22 := yes (c118 h u18 ·)
    have u23 := yes (c471 h u15 · u19)
    have u24 := yes (c387 h · u20)
    have u25 := yes (c128 h a4 · u21)
    have u26 := yes (c119 h u23 ·)
    have u27 := yes (c389 h u24 u10 ·)
    have u28 := (c134 h a1 a5 u25 ·)
    exact c132 h u27 u28 u26 u22

theorem c652 : E m 2 2 3 → ¬ W m 497 2 0 → ¬ E m 0 1 2 → E m 1 1 2 → ¬ W m 250 3 2 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c649 h · a2 a3)
    have u1 := (c370 h · u0)
    have u2 := (c54 h a3 ·)
    have u3 := (c53 h a3 ·)
    have u4 := (c52 h a3 ·)
    have u5 := (c51 h a3 ·)
    have u6 := (c50 h a3 ·)
    have u7 := (c93 h a0 ·)
    have u8 := (c100 h a0 ·)
    have u9 := yes (c651 h · a0 a1 a2 a3 a4)
    have u10 := (c167 h u9 ·)
    have u11 := (c181 h u9 ·)
    have u12 := yes (c223 h u9 ·)
    have u13 := (c328 h u9 ·)
    have u14 := yes (c386 h u9 ·)
    have u15 := (c470 h u9 ·)
    have u16 := (c493 h u9 ·)
    have u17 := (c163 h a0 u10 ·)
    have u18 := (c179 h a0 u11 ·)
    have u19 := yes (c222 h · u12 u7 u8)
    have u20 := (c324 h a0 u13 ·)
    have u21 := (c469 h a0 u15 ·)
    have u22 := (c490 h a0 u16 ·)
    have u23 := (c158 h a3 u17 ·)
    have u24 := (c177 h · u18 u6 u5 u4 u3 u2)
    have u25 := (c318 h a3 u20 ·)
    have u26 := (c468 h a3 u21 ·)
    have u27 := (c487 h a3 u22 ·)
    have u28 := (c152 h · u23)
    have u29 := (c172 h · u24)
    have u30 := (c315 h · u25)
    have u31 := (c316 h · u25)
    have u32 := (c467 h · u26)
    have u33 := (c371 h · u28 a2)
    have u34 := yes (c486 h u27 a2 u30 · u31 u32)
    have u35 := (c375 h a3 · u1 u33)
    have u36 := (c31 h u34 ·)
    have u37 := (c368 h u34 ·)
    have u38 := yes (c384 h a0 u14 u35 ·)
    have u39 := (c213 h · u29 u36)
    have u40 := (c377 h · u38 u37)
    exact c218 h u39 u19 u5 u40

theorem c653 : ¬ E m 0 1 2 → E m 1 1 2 → E m 3 1 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c50 h a1 ·)
    have u1 := (c41 h a1 ·)
    have u2 := (c34 h · a1)
    have u3 := (c108 h a2 ·)
    have u4 := (c111 h a2 ·)
    have u5 := yes (c313 h · u3 u4)
    have u6 := (c283 h · u4)
    have u7 := (c107 h · a2)
    have u8 := (c582 h · u7)
    have u9 := (c353 h a2 ·)
    have u10 := (c137 h a2 ·)
    have u11 := (c649 h · a0 a1)
    have u12 := yes (c575 h · u11)
    have u13 := yes (c577 h u12 · u2)
    have u14 := yes (c580 h u13 u8 ·)
    have u15 := (c74 h u14 ·)
    have u16 := (c349 h u14 u9 ·)
    have u17 := (c652 h · u16 a0 a1 u10)
    have u18 := (c282 h · u6 u17)
    have u19 := yes (c309 h · u5 u15 u17)
    have u20 := (c281 h · u18 u0)
    have u21 := yes (c304 h · u19 u1 u0)
    have u22 := yes (c278 h u20 ·)
    exact c298 h u22 u21

theorem c654 : E m 1 1 2 → E m 3 1 2 → False :=
  by
    intro a0 a1
    have u0 := (c311 h a1 ·)
    have u1 := yes (c653 h · a0 a1)
    have u2 := yes (c297 h u1 ·)
    have u3 := yes (c314 h u1 ·)
    have u4 := yes (c356 h u1 ·)
    have u5 := yes (c525 h u1 ·)
    have u6 := yes (c301 h a0 · u2)
    have u7 := yes (c319 h a0 · u3)
    have u8 := yes (c359 h a0 · u4)
    have u9 := yes (c526 h a0 · u5)
    have u10 := yes (c308 h u6 u0 ·)
    have u11 := yes (c324 h u10 · u7)
    have u12 := yes (c361 h u10 · u8)
    have u13 := yes (c527 h u10 · u9)
    have u14 := (c328 h · u11)
    have u15 := (c363 h · u12)
    exact c528 h u13 u14 u15

theorem c655 : ¬ E m 3 3 4 → E m 2 2 3 → ¬ W m 506 3 1 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c645 h · a2)
    have u1 := (c353 h u0 ·)
    have u2 := (c648 h · u0)
    have u3 := (c95 h · a1)
    have u4 := (c351 h · u1 u2 u3)
    have u5 := (c100 h a1 ·)
    have u6 := (c82 h · a1)
    have u7 := (c615 h · a2 u2)
    have u8 := (c654 h · u0)
    have u9 := (c612 h · u7 u8)
    have u10 := yes (c609 h u9 ·)
    have u11 := (c17 h u10 ·)
    have u12 := (c16 h u10 ·)
    have u13 := yes (c471 h · u12 u11)
    have u14 := (c429 h u10 ·)
    have u15 := (c428 h u10 ·)
    have u16 := yes (c243 h u10 ·)
    have u17 := (c13 h · u10)
    have u18 := (c4 h · u10)
    have u19 := (c594 h u0 ·)
    have u20 := (c262 h · a0)
    have u21 := (c393 h · a0)
    have u22 := (c466 h · a0)
    have u23 := (c476 h · a0)
    have u24 := (c256 h a1 u20 ·)
    have u25 := (c391 h · u21 u5)
    have u26 := (c463 h a1 u22 ·)
    have u27 := (c473 h a1 u23 ·)
    have u28 := (c249 h · u24 u16)
    have u29 := yes (c472 h u13 u27 u28 ·)
    have u30 := (c45 h · u29)
    have u31 := (c65 h · u29)
    have u32 := (c71 h u29 ·)
    have u33 := (c437 h u14 · u30 u8)
    have u34 := (c461 h · u26 u32)
    have u35 := (c389 h · u25 u32)
    have u36 := (c442 h u33 · u6 u2)
    have u37 := (c456 h · u34)
    have u38 := yes (c387 h u35 ·)
    have u39 := yes (c444 h u0 · u36)
    have u40 := yes (c342 h · u18 u17 u37)
    have u41 := (c29 h · u38)
    have u42 := (c343 h · u4 u40)
    have u43 := yes (c457 h · u18 u17 u37 u41)
    have u44 := yes (c590 h · u18 u17 u37 u41)
    have u45 := (c436 h u15 · u42)
    have u46 := (c458 h · u26 u43)
    have u47 := yes (c591 h u44 · u42 u30 u46 u31)
    have u48 := yes (c441 h u45 u39 ·)
    exact c592 h u48 u19 u47

theorem c656 : E m 0 3 4 → ¬ E m 1 3 4 → W m 486 2 4 → W m 485 2 4 → ¬ W m 340 2 2 → E m 0 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c19 h a5 ·)
    have u1 := (c18 h a5 ·)
    have u2 := (c17 h a5 ·)
    have u3 := (c16 h a5 ·)
    have u4 := (c20 h a5 ·)
    have u5 := yes (c174 h · u3 u2 u1 u0 u4)
    have u6 := (c497 h a5 ·)
    have u7 := yes (c173 h a0 ·)
    have u8 := (c409 h a0 ·)
    have u9 := (c502 h a0 ·)
    have u10 := (c176 h · a4 u5 u7)
    have u11 := (c509 h · a3 u6 u9)
    exact c418 h u8 a2 u11 u10 a1

theorem c657 : ¬ E m 1 3 4 → W m 486 2 4 → W m 485 2 4 → ¬ W m 325 2 2 → W m 492 2 4 → ¬ W m 340 2 2 → W m 495 2 2 → E m 0 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := yes (c229 h a7 ·)
    have u1 := (c17 h a7 ·)
    have u2 := (c12 h a7 ·)
    have u3 := (c656 h · a0 a1 a2 a5 a7)
    have u4 := (c213 h · u1 u3)
    have u5 := yes (c218 h u4 a4 · a0)
    have u6 := yes (c566 h u5 a6 ·)
    have u7 := (c234 h u5 a3 u0 ·)
    have u8 := yes (c561 h u6 · u2 u1 u3)
    exact c228 h u8 u7

theorem c658 : E m 2 0 1 → E m 2 2 3 → ¬ W m 506 3 1 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c655 h · a1 a2)
    have u1 := (c241 h u0 ·)
    have u2 := (c237 h a1 u1 ·)
    have u3 := (c93 h a1 ·)
    have u4 := (c100 h a1 ·)
    have u5 := yes (c223 h u0 ·)
    have u6 := yes (c222 h · u5 u3 u4)
    have u7 := (c181 h u0 ·)
    have u8 := (c179 h a1 u7 ·)
    have u9 := yes (c523 h u0 ·)
    have u10 := yes (c426 h u0 ·)
    have u11 := yes (c645 h · a2)
    have u12 := yes (c573 h u11 ·)
    have u13 := yes (c570 h a1 u12 ·)
    have u14 := (c95 h · a1)
    have u15 := (c648 h · u11)
    have u16 := (c615 h · a2 u15)
    have u17 := (c654 h · u11)
    have u18 := (c612 h · u16 u17)
    have u19 := yes (c609 h u18 ·)
    have u20 := yes (c406 h u19 ·)
    have u21 := (c424 h u11 ·)
    have u22 := (c72 h a0 ·)
    have u23 := (c75 h a0 ·)
    have u24 := yes (c520 h · u9 u22 u23 u3 u4)
    have u25 := (c422 h · u21 u15 u14 u23)
    have u26 := yes (c423 h · u10 u23 u3 u4)
    have u27 := yes (c657 h · u26 u24 u2 u6 u8 u13 u19)
    have u28 := (c59 h · u27)
    have u29 := (c67 h · u27)
    exact c416 h u20 u25 u17 u28 u29

theorem c659 : E m 2 2 3 → ¬ W m 506 3 1 → False :=
  by
    intro a0 a1
    have u0 := yes (c645 h · a1)
    have u1 := (c648 h · u0)
    have u2 := (c615 h · a1 u1)
    have u3 := (c654 h · u0)
    have u4 := (c612 h · u2 u3)
    have u5 := yes (c609 h u4 ·)
    have u6 := (c530 h u5 ·)
    have u7 := (c497 h u5 ·)
    have u8 := yes (c406 h u5 ·)
    have u9 := (c367 h u5 ·)
    have u10 := yes (c284 h u5 ·)
    have u11 := yes (c229 h u5 ·)
    have u12 := (c17 h u5 ·)
    have u13 := (c13 h · u5)
    have u14 := (c12 h u5 ·)
    have u15 := (c4 h · u5)
    have u16 := yes (c573 h u0 ·)
    have u17 := yes (c540 h u0 ·)
    have u18 := (c424 h u0 ·)
    have u19 := (c109 h · u0)
    have u20 := (c107 h · u0)
    have u21 := (c82 h · a0)
    have u22 := (c94 h · a0)
    have u23 := (c95 h · a0)
    have u24 := yes (c570 h a0 u16 ·)
    have u25 := yes (c655 h · a0 a1)
    have u26 := (c113 h · u25)
    have u27 := (c241 h u25 ·)
    have u28 := yes (c386 h u25 ·)
    have u29 := yes (c523 h u25 ·)
    have u30 := (c296 h · u20 u19 u26)
    have u31 := (c237 h a0 u27 ·)
    have u32 := (c231 h · u31 u11)
    have u33 := (c380 h u9 · u32 u3)
    have u34 := yes (c384 h a0 u28 u33 ·)
    have u35 := (c658 h · a0 a1)
    have u36 := yes (c539 h · u17 u35)
    have u37 := (c293 h · u30 u35 u21 u22)
    have u38 := yes (c535 h u6 u36 ·)
    have u39 := (c288 h u38 u37 · u10)
    have u40 := (c33 h u38 ·)
    have u41 := (c35 h u38 ·)
    have u42 := (c36 h u38 ·)
    have u43 := yes (c286 h u39 u15 u13 ·)
    have u44 := yes (c416 h u8 · u3 u41 u42)
    have u45 := (c3 h u43 ·)
    have u46 := (c24 h u43 ·)
    have u47 := (c495 h u43 ·)
    have u48 := yes (c422 h u44 u18 u1 u23 ·)
    have u49 := (c373 h · u45 u14 u12 u46)
    have u50 := (c505 h · u45 u14 u12 u46)
    have u51 := (c561 h · u45 u14 u12 u46)
    have u52 := (c507 h u38 · u47 u7)
    have u53 := yes (c517 h u48 u29 u52 ·)
    have u54 := (c377 h · u34 u49)
    have u55 := yes (c514 h u50 u53 u40 u42 · u54)
    exact c566 h u55 u24 u51

theorem c660 : E m 2 1 4 → ¬ W m 506 3 1 → False :=
  by
    intro a0 a1
    have u0 := yes (c645 h · a1)
    have u1 := (c648 h · u0)
    have u2 := (c615 h · a1 u1)
    have u3 := (c654 h · u0)
    have u4 := (c612 h · u2 u3)
    have u5 := yes (c609 h u4 ·)
    have u6 := yes (c297 h u5 ·)
    have u7 := (c311 h u0 ·)
    have u8 := (c659 h · a1)
    have u9 := (c308 h · u7 u8)
    have u10 := yes (c303 h u6 u9 ·)
    have u11 := (c530 h u5 ·)
    have u12 := yes (c498 h u5 ·)
    have u13 := (c13 h · u5)
    have u14 := (c4 h · u5)
    have u15 := yes (c540 h u0 ·)
    have u16 := (c522 h u0 ·)
    have u17 := (c353 h u0 ·)
    have u18 := (c75 h · a0)
    have u19 := (c80 h · a0)
    have u20 := (c104 h a0 ·)
    have u21 := yes (c539 h · u15 u18)
    have u22 := (c351 h · u17 u1 u19)
    have u23 := (c519 h · u16 u8 u20)
    have u24 := yes (c535 h u11 u21 ·)
    have u25 := (c510 h u10 u23 u12 ·)
    have u26 := (c343 h u24 u22 ·)
    have u27 := (c496 h · u25)
    exact c342 h u26 u14 u13 u27

theorem c661 : W m 486 2 1 → ¬ W m 506 3 1 → False :=
  by
    intro a0 a1
    have u0 := (c660 h · a1)
    have u1 := yes (c645 h · a1)
    have u2 := (c648 h · u1)
    have u3 := (c615 h · a1 u2)
    have u4 := (c654 h · u1)
    have u5 := (c612 h · u3 u4)
    have u6 := yes (c609 h u5 ·)
    have u7 := yes (c407 h u6 ·)
    have u8 := yes (c297 h u6 ·)
    have u9 := (c311 h u1 ·)
    have u10 := (c659 h · a1)
    have u11 := (c308 h · u9 u10)
    have u12 := yes (c303 h u8 u11 ·)
    have u13 := yes (c414 h u12 · u7)
    have u14 := (c424 h u1 ·)
    have u15 := (c420 h · u14 a0 u13)
    exact c422 h a0 u14 u2 u15 u0

theorem c662 : ¬ W m 506 3 1 → False :=
  by
    intro a0
    have u0 := yes (c645 h · a0)
    have u1 := (c311 h u0 ·)
    have u2 := (c353 h u0 ·)
    have u3 := (c385 h u0 ·)
    have u4 := yes (c540 h u0 ·)
    have u5 := (c648 h · u0)
    have u6 := (c615 h · a0 u5)
    have u7 := (c654 h · u0)
    have u8 := (c612 h · u6 u7)
    have u9 := yes (c609 h u8 ·)
    have u10 := (c4 h · u9)
    have u11 := (c13 h · u9)
    have u12 := yes (c297 h u9 ·)
    have u13 := yes (c406 h u9 ·)
    have u14 := (c530 h u9 ·)
    have u15 := (c659 h · a0)
    have u16 := (c308 h · u1 u15)
    have u17 := yes (c303 h u12 u16 ·)
    have u18 := (c44 h · u17)
    have u19 := (c56 h · u17)
    have u20 := (c58 h · u17)
    have u21 := (c661 h · a0)
    have u22 := yes (c416 h u13 u21 u7 u20 ·)
    have u23 := (c36 h · u22)
    have u24 := (c64 h · u22)
    have u25 := (c535 h u14 · u23)
    have u26 := yes (c539 h u25 u4 ·)
    have u27 := (c349 h u26 u2 ·)
    have u28 := (c382 h u26 u3 ·)
    have u29 := (c346 h · u27 u23 u18 u19)
    have u30 := (c378 h · u28 u23 u18 u19 u24)
    have u31 := yes (c342 h u29 u10 u11 ·)
    exact c366 h u31 u30

theorem c663 : ¬ W m 506 2 1 → False :=
  by
    intro a0
    have u0 := yes (c662 h ·)
    exact c616 h a0 u0

theorem c664 : W m 506 3 2 → False :=
  by
    intro a0
    have u0 := yes (c662 h ·)
    exact c619 h u0 a0

theorem c665 : ¬ E m 3 1 2 → False :=
  by
    intro a0
    have u0 := yes (c662 h ·)
    exact c618 h u0 a0

theorem c666 : ¬ W m 506 1 1 → False :=
  by
    intro a0
    have u0 := yes (c663 h ·)
    exact c613 h a0 u0

theorem c667 : E m 2 1 2 → False :=
  by
    intro a0
    have u0 := (c664 h ·)
    have u1 := yes (c663 h ·)
    exact c614 h a0 u0 u1

theorem c668 : E m 3 0 1 → False :=
  by
    intro a0
    have u0 := yes (c665 h ·)
    exact c107 h a0 u0

theorem c669 : E m 3 1 3 → False :=
  by
    intro a0
    have u0 := yes (c665 h ·)
    exact c108 h u0 a0

theorem c670 : E m 3 0 2 → False :=
  by
    intro a0
    have u0 := yes (c665 h ·)
    exact c109 h a0 u0

theorem c671 : E m 3 2 3 → False :=
  by
    intro a0
    have u0 := yes (c665 h ·)
    exact c111 h u0 a0

theorem c672 : E m 3 2 4 → False :=
  by
    intro a0
    have u0 := yes (c665 h ·)
    exact c112 h u0 a0

theorem c673 : W m 250 3 1 → False :=
  by
    intro a0
    have u0 := yes (c665 h ·)
    exact c136 h u0 a0

theorem c674 : ¬ W m 503 3 1 → False :=
  by
    intro a0
    have u0 := yes (c665 h ·)
    exact c295 h u0 a0

theorem c675 : W m 498 3 1 → False :=
  by
    intro a0
    have u0 := yes (c665 h ·)
    exact c310 h u0 a0

theorem c676 : W m 497 3 2 → False :=
  by
    intro a0
    have u0 := yes (c665 h ·)
    exact c354 h u0 a0

theorem c677 : W m 489 3 1 → False :=
  by
    intro a0
    have u0 := yes (c665 h ·)
    exact c385 h u0 a0

theorem c678 : W m 486 3 1 → False :=
  by
    intro a0
    have u0 := yes (c665 h ·)
    exact c424 h u0 a0

theorem c679 : W m 486 3 2 → False :=
  by
    intro a0
    have u0 := yes (c665 h ·)
    exact c425 h u0 a0

theorem c680 : W m 485 3 1 → False :=
  by
    intro a0
    have u0 := yes (c665 h ·)
    exact c521 h u0 a0

theorem c681 : W m 490 3 1 → False :=
  by
    intro a0
    have u0 := yes (c665 h ·)
    exact c557 h u0 a0

theorem c682 : ¬ W m 495 3 1 → False :=
  by
    intro a0
    have u0 := yes (c665 h ·)
    exact c572 h u0 a0

theorem c683 : W m 483 3 2 → False :=
  by
    intro a0
    have u0 := yes (c665 h ·)
    exact c595 h u0 a0

theorem c684 : E m 1 1 2 → False :=
  by
    intro a0
    have u0 := yes (c665 h ·)
    exact c654 h a0 u0

theorem c685 : E m 0 1 2 → False :=
  by
    intro a0
    have u0 := yes (c666 h ·)
    exact c608 h a0 u0

theorem c686 : W m 507 3 0 → False :=
  by
    intro a0
    have u0 := (c668 h ·)
    have u1 := (c670 h ·)
    exact c541 h a0 u0 u1

theorem c687 : W m 509 3 0 → False :=
  by
    intro a0
    have u0 := (c668 h ·)
    exact c582 h a0 u0

theorem c688 : ¬ W m 492 3 3 → False :=
  by
    intro a0
    have u0 := (c671 h ·)
    exact c225 h a0 u0

theorem c689 : W m 500 3 2 → False :=
  by
    intro a0
    have u0 := (c671 h ·)
    exact c283 h a0 u0

theorem c690 : W m 492 3 2 → False :=
  by
    intro a0
    have u0 := (c672 h ·)
    have u1 := (c671 h ·)
    exact c224 h a0 u1 u0

theorem c691 : ¬ W m 507 1 1 → False :=
  by
    intro a0
    have u0 := (c685 h ·)
    exact c532 h a0 u0

theorem c692 : ¬ W m 507 2 1 → False :=
  by
    intro a0
    have u0 := yes (c691 h ·)
    have u1 := (c684 h ·)
    exact c534 h u0 a0 u1

theorem c693 : E m 1 1 4 → ¬ E m 2 1 3 → ¬ E m 2 1 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c675 h ·)
    have u1 := (c684 h ·)
    have u2 := (c685 h ·)
    have u3 := yes (c674 h ·)
    have u4 := (c667 h ·)
    have u5 := (c673 h ·)
    have u6 := yes (c688 h ·)
    have u7 := (c307 h · u0 u4 a1)
    have u8 := (c36 h · a0)
    have u9 := (c42 h · a0)
    have u10 := (c66 h a0 ·)
    have u11 := (c67 h a0 ·)
    have u12 := (c68 h a0 ·)
    have u13 := (c69 h a0 ·)
    have u14 := (c70 h a0 ·)
    have u15 := (c302 h · u7 u1 u9)
    have u16 := yes (c299 h u15 u2 ·)
    have u17 := (c27 h u16 ·)
    have u18 := yes (c116 h u16 ·)
    have u19 := yes (c244 h u16 ·)
    have u20 := (c285 h u16 ·)
    have u21 := yes (c252 h u19 · u11)
    have u22 := (c291 h u20 · u8)
    have u23 := yes (c294 h u22 u3 ·)
    have u24 := (c76 h u23 ·)
    have u25 := (c77 h u23 ·)
    have u26 := (c78 h u23 ·)
    have u27 := (c79 h u23 ·)
    have u28 := (c135 h · u5 u4 a1 a2 u24 u25 u26 u27)
    have u29 := (c131 h a0 u28 u18 ·)
    have u30 := (c120 h · u29)
    have u31 := (c124 h · u29)
    have u32 := (c125 h · u29)
    have u33 := (c126 h · u29)
    have u34 := (c213 h · u30 u17)
    have u35 := yes (c175 h · u31 u32 u33)
    have u36 := (c218 h u34 · u10 u11)
    have u37 := yes (c178 h u35 · u12 u13 u14)
    have u38 := (c220 h · u6 u36)
    have u39 := yes (c258 h u21 · u38)
    have u40 := yes (c262 h u39 ·)
    have u41 := (c182 h u40 ·)
    have u42 := yes (c223 h u40 ·)
    have u43 := (c180 h · u41 u37)
    exact c222 h u36 u42 u43 u38

theorem c694 : ¬ E m 1 1 3 → ¬ E m 1 1 4 → ¬ W m 490 2 1 → ¬ W m 498 2 1 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c684 h ·)
    have u1 := (c685 h ·)
    have u2 := (c302 h · a3 u0 a0)
    have u3 := (c551 h · a2 u0 a0 a1)
    have u4 := yes (c299 h u2 u1 ·)
    exact c542 h u4 u3

theorem c695 : E m 0 1 3 → E m 1 1 3 → ¬ W m 490 2 1 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c542 h a0 ·)
    have u1 := yes (c543 h a0 ·)
    exact c548 h a1 a2 u0 u1

theorem c696 : W m 490 1 1 → E m 1 1 3 → ¬ W m 490 2 1 → False :=
  by
    intro a0 a1 a2
    have u0 := (c685 h ·)
    have u1 := (c689 h ·)
    have u2 := yes (c682 h ·)
    have u3 := (c679 h ·)
    have u4 := (c680 h ·)
    have u5 := yes (c692 h ·)
    have u6 := (c686 h ·)
    have u7 := (c695 h · a1 a2)
    have u8 := (c58 h a1 ·)
    have u9 := (c55 h · a1)
    have u10 := (c35 h · a1)
    have u11 := (c544 h · a0)
    have u12 := (c548 h a1 a2 a0 ·)
    have u13 := yes (c410 h · u0 u7 u11)
    have u14 := (c545 h · u12)
    have u15 := yes (c547 h u12 ·)
    have u16 := yes (c413 h a1 · u13)
    have u17 := yes (c278 h · u14)
    have u18 := (c32 h · u15)
    have u19 := (c560 h u15 ·)
    have u20 := yes (c281 h u17 · u8)
    have u21 := yes (c411 h · u14 u18)
    have u22 := (c563 h a1 · u19)
    have u23 := yes (c282 h u20 u1 ·)
    have u24 := yes (c571 h u22 u2 ·)
    have u25 := (c421 h u23 u3 · u16)
    have u26 := (c515 h u24 u4 ·)
    have u27 := (c536 h u24 u6 · u5)
    have u28 := yes (c417 h u21 u25 u8 ·)
    have u29 := (c45 h · u28)
    have u30 := (c65 h · u28)
    have u31 := (c533 h · u27 u10 u29)
    have u32 := (c512 h · u26 u10 u29 u9 u30)
    have u33 := (c529 h · u31)
    have u34 := yes (c531 h u31 u33 ·)
    exact c494 h u34 u32

theorem c697 : ¬ E m 2 1 3 → ¬ E m 2 1 4 → False :=
  by
    intro a0 a1
    have u0 := (c675 h ·)
    have u1 := (c681 h ·)
    have u2 := (c685 h ·)
    have u3 := yes (c682 h ·)
    have u4 := (c667 h ·)
    have u5 := (c673 h ·)
    have u6 := (c689 h ·)
    have u7 := (c690 h ·)
    have u8 := (c669 h ·)
    have u9 := (c671 h ·)
    have u10 := (c307 h · u0 u4 a0)
    have u11 := (c556 h · u1 u4 a0 a1)
    have u12 := (c693 h · a0 a1)
    have u13 := yes (c694 h · u12 u11 u10)
    have u14 := (c35 h · u13)
    have u15 := (c58 h u13 ·)
    have u16 := (c59 h u13 ·)
    have u17 := (c695 h · u13 u11)
    have u18 := (c696 h · u13 u11)
    have u19 := yes (c546 h u18 u2 u17 ·)
    have u20 := (c30 h u19 ·)
    have u21 := (c31 h u19 ·)
    have u22 := yes (c117 h u19 ·)
    have u23 := (c499 h u19 ·)
    have u24 := (c500 h u19 ·)
    have u25 := (c559 h u19 ·)
    have u26 := yes (c212 h · u21)
    have u27 := (c567 h u25 · u14)
    have u28 := yes (c216 h u26 · u16)
    have u29 := yes (c571 h u27 u3 ·)
    have u30 := (c76 h u29 ·)
    have u31 := (c77 h u29 ·)
    have u32 := (c78 h u29 ·)
    have u33 := (c79 h u29 ·)
    have u34 := (c135 h · u5 u4 a0 a1 u30 u31 u32 u33)
    have u35 := (c130 h u13 u34 u22 ·)
    have u36 := (c119 h · u35)
    have u37 := (c121 h · u35)
    have u38 := (c122 h · u35)
    have u39 := (c123 h · u35)
    have u40 := yes (c127 h u35 u21 u37 u38 u39 ·)
    have u41 := yes (c278 h · u36)
    have u42 := yes (c211 h · u36 u20)
    have u43 := yes (c599 h · u21 u37 u38)
    have u44 := (c25 h · u40)
    have u45 := yes (c281 h u41 · u15)
    have u46 := yes (c602 h u13 · u43)
    have u47 := (c504 h · u44 u17 u36)
    have u48 := yes (c282 h u45 u6 ·)
    have u49 := yes (c605 h u48 · u46)
    have u50 := (c508 h u13 · u23 u47)
    have u51 := (c219 h u48 u7 · u28)
    have u52 := (c606 h · u49)
    have u53 := yes (c215 h u42 u51 u15 ·)
    have u54 := yes (c524 h · u52 u8 u9)
    have u55 := (c511 h u53 · u24)
    exact c518 h u48 u54 u55 u50

theorem c698 : E m 1 1 3 → E m 2 1 3 → False :=
  by
    intro a0 a1
    have u0 := yes (c674 h ·)
    have u1 := yes (c682 h ·)
    have u2 := (c689 h ·)
    have u3 := (c685 h ·)
    have u4 := (c678 h ·)
    have u5 := (c95 h a1 ·)
    have u6 := (c282 h · u2 u5)
    have u7 := yes (c568 h a1 u1 ·)
    have u8 := yes (c292 h a1 u0 ·)
    have u9 := (c58 h a0 ·)
    have u10 := yes (c289 h a0 u8 ·)
    have u11 := yes (c562 h a0 u7 ·)
    have u12 := (c281 h · u6 u9)
    have u13 := (c285 h · u10)
    have u14 := (c559 h · u11)
    have u15 := yes (c278 h u12 ·)
    have u16 := yes (c410 h · u3 u13 u14)
    have u17 := yes (c408 h u15 ·)
    have u18 := yes (c413 h a0 · u16)
    have u19 := yes (c412 h a0 · u16 u17)
    exact c420 h a1 u4 u19 u18

theorem c699 : ¬ E m 1 2 3 → ¬ E m 0 1 3 → ¬ E m 1 1 4 → E m 2 1 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c687 h ·)
    have u1 := (c676 h ·)
    have u2 := yes (c688 h ·)
    have u3 := (c689 h ·)
    have u4 := (c677 h ·)
    have u5 := (c681 h ·)
    have u6 := (c680 h ·)
    have u7 := (c684 h ·)
    have u8 := (c685 h ·)
    have u9 := (c698 h · a3)
    have u10 := (c95 h a3 ·)
    have u11 := (c282 h · u3 u10)
    have u12 := yes (c221 h · u2 u10)
    have u13 := (c352 h · u1 u10)
    have u14 := (c74 h · a3)
    have u15 := (c580 h · u0 u14)
    have u16 := (c348 h · u13 a0)
    have u17 := yes (c217 h · u12 a0)
    have u18 := (c281 h · u11 a0)
    have u19 := (c341 h · u16)
    have u20 := (c210 h · u17)
    have u21 := yes (c278 h u18 ·)
    have u22 := yes (c372 h · u20)
    have u23 := yes (c547 h · u20)
    have u24 := (c21 h u21 ·)
    have u25 := (c23 h · u21)
    have u26 := yes (c501 h u21 ·)
    have u27 := (c213 h · u24 u20)
    have u28 := (c214 h · u12 u27)
    have u29 := yes (c381 h u22 · u28)
    have u30 := yes (c552 h u23 · u28)
    have u31 := yes (c513 h u26 · u28)
    have u32 := (c383 h a3 u4 · u29)
    have u33 := (c554 h a3 u5 · u30)
    have u34 := (c516 h a3 u6 · u31)
    have u35 := (c379 h · u32 u7 u9 a2)
    have u36 := (c551 h · u33 u7 u9 a2)
    have u37 := (c365 h · u35)
    have u38 := yes (c546 h u36 u8 a1 ·)
    have u39 := yes (c575 h · u37)
    have u40 := (c28 h · u38)
    have u41 := yes (c577 h u39 u15 ·)
    have u42 := yes (c503 h · u37 u19 u25 u40)
    exact c506 h u41 u34 u42

theorem c700 : E m 0 1 4 → E m 1 2 3 → E m 2 1 3 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c682 h ·)
    have u1 := (c677 h ·)
    have u2 := (c63 h a1 ·)
    have u3 := yes (c568 h a2 u0 ·)
    have u4 := (c99 h a2 ·)
    have u5 := (c98 h a2 ·)
    have u6 := (c97 h a2 ·)
    have u7 := (c96 h a2 ·)
    have u8 := (c6 h · a0)
    have u9 := (c28 h · a0)
    have u10 := (c31 h a0 ·)
    have u11 := (c559 h a0 ·)
    have u12 := yes (c372 h · u10)
    have u13 := yes (c387 h · u10)
    have u14 := yes (c567 h u11 u3 ·)
    have u15 := yes (c376 h a1 · u12)
    have u16 := yes (c389 h u13 · u2)
    have u17 := (c383 h a2 u1 · u15)
    have u18 := yes (c391 h u16 · u7)
    have u19 := (c374 h u14 u17 ·)
    have u20 := yes (c393 h u18 ·)
    have u21 := (c366 h · u19)
    have u22 := (c167 h u20 ·)
    have u23 := yes (c369 h u19 u8 · u21 u9)
    have u24 := (c166 h · u22 u7 u6 u5 u4)
    have u25 := yes (c152 h u23 ·)
    exact c161 h a1 u24 u25

theorem c701 : ¬ E m 0 1 3 → ¬ E m 1 1 4 → E m 2 1 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c685 h ·)
    have u1 := (c684 h ·)
    have u2 := (c678 h ·)
    have u3 := (c681 h ·)
    have u4 := (c698 h · a2)
    have u5 := yes (c699 h · a0 a1 a2)
    have u6 := (c700 h · u5 a2)
    have u7 := yes (c410 h · u0 a0 u6)
    have u8 := yes (c546 h · u0 a0 u6)
    have u9 := yes (c416 h u7 · u1 u4 a1)
    have u10 := yes (c551 h u8 · u1 u4 a1)
    have u11 := (c420 h a2 u2 u9 ·)
    have u12 := (c554 h a2 u3 u10 ·)
    have u13 := (c414 h u5 u11 ·)
    have u14 := (c415 h u5 u11 ·)
    have u15 := (c549 h u5 u12 ·)
    have u16 := (c408 h · u14)
    have u17 := yes (c547 h u15 ·)
    have u18 := yes (c411 h u13 u16 ·)
    exact c32 h u18 u17

theorem c702 : ¬ E m 1 1 4 → E m 2 1 3 → False :=
  by
    intro a0 a1
    have u0 := (c689 h ·)
    have u1 := (c684 h ·)
    have u2 := (c681 h ·)
    have u3 := (c698 h · a1)
    have u4 := (c95 h a1 ·)
    have u5 := (c282 h · u0 u4)
    have u6 := yes (c701 h · a0 a1)
    have u7 := (c26 h u6 ·)
    have u8 := yes (c542 h u6 ·)
    have u9 := yes (c543 h u6 ·)
    have u10 := (c636 h u6 u5 ·)
    have u11 := yes (c187 h · u7)
    have u12 := yes (c551 h u8 · u1 u3 a0)
    have u13 := yes (c194 h u11 u10 ·)
    have u14 := (c554 h a1 u2 u12 ·)
    exact c549 h u13 u14 u9

theorem c703 : E m 1 2 3 → E m 2 1 3 → False :=
  by
    intro a0 a1
    have u0 := (c687 h ·)
    have u1 := (c686 h ·)
    have u2 := (c683 h ·)
    have u3 := (c74 h · a1)
    have u4 := (c580 h · u0 u3)
    have u5 := yes (c702 h · a1)
    have u6 := (c36 h · u5)
    have u7 := (c577 h · u4 u6)
    have u8 := yes (c575 h u7 ·)
    have u9 := yes (c589 h u8 ·)
    have u10 := yes (c529 h u8 ·)
    have u11 := (c64 h · u5)
    have u12 := (c44 h · a0)
    have u13 := (c56 h · a0)
    have u14 := yes (c533 h u10 · u6 u12)
    have u15 := yes (c591 h u9 · u6 u12 u13 u11)
    have u16 := yes (c538 h u14 u1 u3 ·)
    exact c593 h u16 u2 u15

theorem c704 : E m 2 1 3 → False :=
  by
    intro a0
    have u0 := yes (c682 h ·)
    have u1 := (c687 h ·)
    have u2 := yes (c688 h ·)
    have u3 := (c689 h ·)
    have u4 := (c74 h · a0)
    have u5 := (c95 h a0 ·)
    have u6 := yes (c568 h a0 u0 ·)
    have u7 := (c580 h · u1 u4)
    have u8 := yes (c221 h · u2 u5)
    have u9 := (c282 h · u3 u5)
    have u10 := yes (c702 h · a0)
    have u11 := (c36 h · u10)
    have u12 := yes (c565 h u10 u6 ·)
    have u13 := yes (c564 h u10 u6 ·)
    have u14 := (c577 h · u7 u11)
    have u15 := (c559 h · u13)
    have u16 := yes (c575 h u14 ·)
    have u17 := (c1 h u16 ·)
    have u18 := (c703 h · a0)
    have u19 := yes (c217 h · u8 u18)
    have u20 := (c281 h · u9 u18)
    have u21 := (c210 h · u19)
    have u22 := yes (c278 h u20 ·)
    have u23 := yes (c561 h u12 u17 u15 · u21)
    exact c21 h u22 u23

theorem c705 : W m 498 2 1 → False :=
  by
    intro a0
    have u0 := (c704 h ·)
    have u1 := (c675 h ·)
    have u2 := (c667 h ·)
    exact c307 h a0 u1 u2 u0

theorem c706 : ¬ E m 2 1 4 → False :=
  by
    intro a0
    have u0 := (c704 h ·)
    exact c697 h u0 a0

theorem c707 : E m 2 0 1 → False :=
  by
    intro a0
    have u0 := yes (c706 h ·)
    exact c75 h a0 u0

theorem c708 : E m 2 3 4 → False :=
  by
    intro a0
    have u0 := yes (c706 h ·)
    exact c105 h u0 a0

theorem c709 : ¬ W m 495 2 1 → False :=
  by
    intro a0
    have u0 := yes (c706 h ·)
    have u1 := yes (c682 h ·)
    exact c569 h u0 u1 a0

theorem c710 : ¬ W m 503 2 1 → False :=
  by
    intro a0
    have u0 := (c707 h ·)
    have u1 := yes (c674 h ·)
    exact c294 h a0 u1 u0

theorem c711 : W m 509 2 0 → False :=
  by
    intro a0
    have u0 := (c707 h ·)
    have u1 := (c687 h ·)
    exact c580 h a0 u1 u0

theorem c712 : ¬ E m 1 0 1 → False :=
  by
    intro a0
    have u0 := yes (c709 h ·)
    have u1 := (c711 h ·)
    have u2 := (c685 h ·)
    have u3 := (c705 h ·)
    have u4 := (c684 h ·)
    have u5 := yes (c710 h ·)
    have u6 := (c708 h ·)
    have u7 := yes (c706 h ·)
    have u8 := yes (c291 h · u5 a0)
    have u9 := yes (c567 h · u0 a0)
    have u10 := (c577 h · u1 a0)
    have u11 := (c285 h · u8)
    have u12 := (c559 h · u9)
    have u13 := yes (c575 h u10 ·)
    have u14 := yes (c299 h · u2 u11)
    have u15 := yes (c245 h · u2 u11 u12)
    have u16 := (c0 h u13 ·)
    have u17 := yes (c226 h u13 ·)
    have u18 := yes (c302 h u14 u3 u4 ·)
    have u19 := yes (c248 h u18 · u15)
    have u20 := yes (c290 h u18 u5 ·)
    have u21 := yes (c258 h u19 · u6)
    have u22 := yes (c287 h u20 u16 u11 ·)
    have u23 := yes (c262 h u21 ·)
    have u24 := yes (c230 h u22 ·)
    have u25 := (c242 h u23 ·)
    have u26 := yes (c232 h u18 · u17 u24)
    exact c236 h u7 u25 u26

theorem c713 : E m 1 1 3 → False :=
  by
    intro a0
    have u0 := yes (c712 h ·)
    exact c35 h u0 a0

theorem c714 : E m 1 1 4 → False :=
  by
    intro a0
    have u0 := yes (c712 h ·)
    exact c36 h u0 a0

theorem c715 : E m 1 1 5 → False :=
  by
    intro a0
    have u0 := yes (c712 h ·)
    exact c37 h u0 a0

theorem c716 : E m 1 1 6 → False :=
  by
    intro a0
    have u0 := yes (c712 h ·)
    exact c38 h u0 a0

theorem c717 : E m 1 1 7 → False :=
  by
    intro a0
    have u0 := yes (c712 h ·)
    exact c39 h u0 a0

theorem c718 : E m 1 1 8 → False :=
  by
    intro a0
    have u0 := yes (c712 h ·)
    exact c40 h u0 a0

theorem c719 : W m 498 1 1 → False :=
  by
    intro a0
    have u0 := (c713 h ·)
    have u1 := (c684 h ·)
    have u2 := (c705 h ·)
    exact c302 h a0 u2 u1 u0

theorem c720 : ¬ W m 490 2 1 → False :=
  by
    intro a0
    have u0 := (c713 h ·)
    have u1 := (c714 h ·)
    have u2 := (c705 h ·)
    exact c694 h u0 u1 a0 u2

theorem c721 : ¬ E m 0 1 3 → False :=
  by
    intro a0
    have u0 := (c719 h ·)
    have u1 := (c685 h ·)
    exact c299 h u0 u1 a0

theorem c722 : W m 490 2 4 → False :=
  by
    intro a0
    have u0 := yes (c720 h ·)
    have u1 := (c681 h ·)
    have u2 := yes (c706 h ·)
    exact c555 h u2 u1 u0 a0

theorem c723 : ¬ W m 482 1 3 → False :=
  by
    intro a0
    have u0 := yes (c721 h ·)
    exact c244 h u0 a0

theorem c724 : ¬ W m 170 1 1 → False :=
  by
    intro a0
    have u0 := yes (c721 h ·)
    exact c315 h u0 a0

theorem c725 : ¬ W m 490 1 3 → False :=
  by
    intro a0
    have u0 := yes (c721 h ·)
    exact c543 h u0 a0

theorem c726 : E m 1 3 4 → False :=
  by
    intro a0
    have u0 := (c722 h ·)
    have u1 := yes (c725 h ·)
    exact c550 h a0 u0 u1

theorem c727 : ¬ W m 482 2 3 → False :=
  by
    intro a0
    have u0 := yes (c723 h ·)
    have u1 := (c726 h ·)
    exact c252 h u0 a0 u1

theorem c728 : ¬ W m 170 2 1 → False :=
  by
    intro a0
    have u0 := yes (c724 h ·)
    have u1 := (c718 h ·)
    have u2 := (c684 h ·)
    have u3 := (c713 h ·)
    have u4 := (c714 h ·)
    have u5 := (c715 h ·)
    have u6 := (c716 h ·)
    have u7 := (c717 h ·)
    exact c321 h u0 a0 u2 u3 u4 u5 u6 u7 u1

theorem c729 : ¬ W m 482 3 3 → False :=
  by
    intro a0
    have u0 := yes (c727 h ·)
    have u1 := (c708 h ·)
    exact c258 h u0 a0 u1

theorem c730 : ¬ W m 170 3 4 → False :=
  by
    intro a0
    have u0 := yes (c728 h ·)
    have u1 := yes (c706 h ·)
    exact c323 h u1 a0 u0

theorem c731 : ¬ E m 3 3 4 → False :=
  by
    intro a0
    have u0 := yes (c729 h ·)
    exact c262 h u0 a0

theorem c732 : False :=
  by
    have u0 := yes (c731 h ·)
    have u1 := yes (c730 h ·)
    exact c329 h u0 u1

end DepthNineCase14

theorem Bounds.d9_prefix_14 : Bounds.d9_prefix_14.Statement := fun _ => DepthNineCase14.c732
