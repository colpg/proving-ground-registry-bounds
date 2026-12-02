import Bounds.DepthNineStatements
open NinePrefix
namespace DepthNineCase08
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

private theorem finalYes {m : Layers} (h : (CompletesAt 8) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 8 x = r) (hi : i < 9) (one : outputOne x i) : W m r 4 i := by
  subst r
  exact (h x hx i hi).mpr one

private theorem finalNo {m : Layers} (h : (CompletesAt 8) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 8 x = r) (hi : i < 9) (zero : ¬ outputOne x i) : ¬ W m r 4 i := by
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
private theorem f0 (h : (CompletesAt 8) m) : ¬ W m 304 4 5 :=
  finalNo h (x := 25) (by decide) (by decide) (by decide) (by decide)

private theorem f1 (h : (CompletesAt 8) m) : W m 304 4 6 :=
  finalYes h (x := 25) (by decide) (by decide) (by decide) (by decide)

private theorem f2 (h : (CompletesAt 8) m) : ¬ W m 288 4 6 :=
  finalNo h (x := 9) (by decide) (by decide) (by decide) (by decide)

private theorem f3 (h : (CompletesAt 8) m) : W m 108 4 5 :=
  finalYes h (x := 108) (by decide) (by decide) (by decide) (by decide)

private theorem f4 (h : (CompletesAt 8) m) : ¬ W m 48 4 6 :=
  finalNo h (x := 24) (by decide) (by decide) (by decide) (by decide)

private theorem f5 (h : (CompletesAt 8) m) : W m 364 4 4 :=
  finalYes h (x := 109) (by decide) (by decide) (by decide) (by decide)

private theorem f6 (h : (CompletesAt 8) m) : ¬ W m 337 4 4 :=
  finalNo h (x := 277) (by decide) (by decide) (by decide) (by decide)

private theorem f7 (h : (CompletesAt 8) m) : W m 337 4 5 :=
  finalYes h (x := 277) (by decide) (by decide) (by decide) (by decide)

private theorem f8 (h : (CompletesAt 8) m) : ¬ W m 416 4 5 :=
  finalNo h (x := 11) (by decide) (by decide) (by decide) (by decide)

private theorem f9 (h : (CompletesAt 8) m) : ¬ W m 385 4 5 :=
  finalNo h (x := 259) (by decide) (by decide) (by decide) (by decide)

private theorem f10 (h : (CompletesAt 8) m) : W m 374 4 3 :=
  finalYes h (x := 222) (by decide) (by decide) (by decide) (by decide)

private theorem f11 (h : (CompletesAt 8) m) : W m 374 4 4 :=
  finalYes h (x := 222) (by decide) (by decide) (by decide) (by decide)

private theorem f12 (h : (CompletesAt 8) m) : ¬ W m 272 4 6 :=
  finalNo h (x := 17) (by decide) (by decide) (by decide) (by decide)

private theorem f13 (h : (CompletesAt 8) m) : ¬ W m 464 4 4 :=
  finalNo h (x := 23) (by decide) (by decide) (by decide) (by decide)

private theorem f14 (h : (CompletesAt 8) m) : W m 382 4 2 :=
  finalYes h (x := 254) (by decide) (by decide) (by decide) (by decide)

private theorem f15 (h : (CompletesAt 8) m) : ¬ W m 320 4 6 :=
  finalNo h (x := 5) (by decide) (by decide) (by decide) (by decide)

private theorem f16 (h : (CompletesAt 8) m) : ¬ W m 360 4 4 :=
  finalNo h (x := 45) (by decide) (by decide) (by decide) (by decide)

private theorem f17 (h : (CompletesAt 8) m) : W m 360 4 5 :=
  finalYes h (x := 45) (by decide) (by decide) (by decide) (by decide)

private theorem f18 (h : (CompletesAt 8) m) : W m 360 4 6 :=
  finalYes h (x := 45) (by decide) (by decide) (by decide) (by decide)

private theorem f19 (h : (CompletesAt 8) m) : ¬ W m 488 4 3 :=
  finalNo h (x := 47) (by decide) (by decide) (by decide) (by decide)

private theorem f20 (h : (CompletesAt 8) m) : W m 403 4 4 :=
  finalYes h (x := 403) (by decide) (by decide) (by decide) (by decide)

private theorem f21 (h : (CompletesAt 8) m) : W m 361 4 4 :=
  finalYes h (x := 301) (by decide) (by decide) (by decide) (by decide)

private theorem f22 (h : (CompletesAt 8) m) : ¬ W m 432 4 4 :=
  finalNo h (x := 27) (by decide) (by decide) (by decide) (by decide)

private theorem f23 (h : (CompletesAt 8) m) : W m 432 4 5 :=
  finalYes h (x := 27) (by decide) (by decide) (by decide) (by decide)

private theorem f24 (h : (CompletesAt 8) m) : W m 353 4 5 :=
  finalYes h (x := 269) (by decide) (by decide) (by decide) (by decide)

private theorem f25 (h : (CompletesAt 8) m) : ¬ W m 400 4 5 :=
  finalNo h (x := 19) (by decide) (by decide) (by decide) (by decide)

private theorem f26 (h : (CompletesAt 8) m) : W m 481 4 4 :=
  finalYes h (x := 271) (by decide) (by decide) (by decide) (by decide)

private theorem f27 (h : (CompletesAt 8) m) : ¬ W m 481 4 3 :=
  finalNo h (x := 271) (by decide) (by decide) (by decide) (by decide)

private theorem f28 (h : (CompletesAt 8) m) : ¬ W m 484 4 3 :=
  finalNo h (x := 79) (by decide) (by decide) (by decide) (by decide)

private theorem f29 (h : (CompletesAt 8) m) : W m 484 4 4 :=
  finalYes h (x := 79) (by decide) (by decide) (by decide) (by decide)

private theorem f30 (h : (CompletesAt 8) m) : W m 376 4 4 :=
  finalYes h (x := 61) (by decide) (by decide) (by decide) (by decide)

private theorem f31 (h : (CompletesAt 8) m) : W m 365 4 3 :=
  finalYes h (x := 365) (by decide) (by decide) (by decide) (by decide)

private theorem f32 (h : (CompletesAt 8) m) : W m 365 4 4 :=
  finalYes h (x := 365) (by decide) (by decide) (by decide) (by decide)

private theorem f33 (h : (CompletesAt 8) m) : W m 373 4 4 :=
  finalYes h (x := 349) (by decide) (by decide) (by decide) (by decide)

private theorem f34 (h : (CompletesAt 8) m) : W m 380 4 3 :=
  finalYes h (x := 125) (by decide) (by decide) (by decide) (by decide)

private theorem f35 (h : (CompletesAt 8) m) : W m 493 4 2 :=
  finalYes h (x := 367) (by decide) (by decide) (by decide) (by decide)

private theorem f36 (h : (CompletesAt 8) m) : W m 338 4 5 :=
  finalYes h (x := 150) (by decide) (by decide) (by decide) (by decide)

private theorem f37 (h : (CompletesAt 8) m) : W m 356 4 5 :=
  finalYes h (x := 77) (by decide) (by decide) (by decide) (by decide)

private theorem f38 (h : (CompletesAt 8) m) : W m 336 4 6 :=
  finalYes h (x := 21) (by decide) (by decide) (by decide) (by decide)

private theorem f39 (h : (CompletesAt 8) m) : ¬ W m 402 4 4 :=
  finalNo h (x := 147) (by decide) (by decide) (by decide) (by decide)

private theorem f40 (h : (CompletesAt 8) m) : W m 357 4 4 :=
  finalYes h (x := 333) (by decide) (by decide) (by decide) (by decide)

private theorem f41 (h : (CompletesAt 8) m) : W m 370 4 4 :=
  finalYes h (x := 158) (by decide) (by decide) (by decide) (by decide)

private theorem f42 (h : (CompletesAt 8) m) : W m 372 4 4 :=
  finalYes h (x := 93) (by decide) (by decide) (by decide) (by decide)

private theorem f43 (h : (CompletesAt 8) m) : W m 466 4 4 :=
  finalYes h (x := 151) (by decide) (by decide) (by decide) (by decide)

private theorem f44 (h : (CompletesAt 8) m) : W m 435 4 3 :=
  finalYes h (x := 411) (by decide) (by decide) (by decide) (by decide)

private theorem f45 (h : (CompletesAt 8) m) : ¬ W m 492 4 2 :=
  finalNo h (x := 111) (by decide) (by decide) (by decide) (by decide)

private theorem f46 (h : (CompletesAt 8) m) : W m 492 4 3 :=
  finalYes h (x := 111) (by decide) (by decide) (by decide) (by decide)

private theorem f47 (h : (CompletesAt 8) m) : ¬ W m 96 4 6 :=
  finalNo h (x := 12) (by decide) (by decide) (by decide) (by decide)

private theorem f48 (h : (CompletesAt 8) m) : W m 485 4 3 :=
  finalYes h (x := 335) (by decide) (by decide) (by decide) (by decide)

private theorem f49 (h : (CompletesAt 8) m) : W m 465 4 4 :=
  finalYes h (x := 279) (by decide) (by decide) (by decide) (by decide)

private theorem f50 (h : (CompletesAt 8) m) : ¬ W m 16 4 7 :=
  finalNo h (x := 16) (by decide) (by decide) (by decide) (by decide)

private theorem f51 (h : (CompletesAt 8) m) : W m 352 4 6 :=
  finalYes h (x := 13) (by decide) (by decide) (by decide) (by decide)

private theorem f52 (h : (CompletesAt 8) m) : W m 489 4 3 :=
  finalYes h (x := 303) (by decide) (by decide) (by decide) (by decide)

private theorem f53 (h : (CompletesAt 8) m) : ¬ W m 80 4 6 :=
  finalNo h (x := 20) (by decide) (by decide) (by decide) (by decide)

private theorem f54 (h : (CompletesAt 8) m) : ¬ W m 368 4 4 :=
  finalNo h (x := 29) (by decide) (by decide) (by decide) (by decide)

private theorem f55 (h : (CompletesAt 8) m) : W m 368 4 5 :=
  finalYes h (x := 29) (by decide) (by decide) (by decide) (by decide)

private theorem f56 (h : (CompletesAt 8) m) : W m 368 4 6 :=
  finalYes h (x := 29) (by decide) (by decide) (by decide) (by decide)

private theorem b0 {t : Nat} (lim : 4 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b1 {t : Nat} (lim : 4 ≤ m.partner t 7 ∧ m.partner t 7 < 7) (a4 : ¬ E m t 4 7) (a5 : ¬ E m t 5 7) (a6 : ¬ E m t 6 7) : False := by
  have h4 : m.partner t 7 ≠ 4 := fun v => a4 ((show E m t 7 4 from (edge m (by decide : 7 < 9)).mpr v))
  have h5 : m.partner t 7 ≠ 5 := fun v => a5 ((show E m t 7 5 from (edge m (by decide : 7 < 9)).mpr v))
  have h6 : m.partner t 7 ≠ 6 := fun v => a6 ((show E m t 7 6 from (edge m (by decide : 7 < 9)).mpr v))
  omega

private theorem b2 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 7) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b3 {t : Nat} (lim : 4 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a4 : ¬ E m t 4 5) : False := by
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b4 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 7) (a6 : ¬ E m t 5 6) (a7 : ¬ E m t 5 7) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  have h7 : m.partner t 5 ≠ 7 := fun v => a7 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b5 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 7) (a7 : ¬ E m t 6 7) : False := by
  have h7 : m.partner t 6 ≠ 7 := fun v => a7 ((edge m (by decide : 6 < 9)).mpr v)
  omega

private theorem b6 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 8) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) (a8 : ¬ E m t 4 8) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  have h8 : m.partner t 4 ≠ 8 := fun v => a8 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b7 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 7) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) (a7 : ¬ E m t 3 7) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  have h7 : m.partner t 3 ≠ 7 := fun v => a7 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b8 {t : Nat} (lim : 0 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a0 : ¬ E m t 0 5) (a1 : ¬ E m t 1 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h0 : m.partner t 5 ≠ 0 := fun v => a0 ((show E m t 5 0 from (edge m (by decide : 5 < 9)).mpr v))
  have h1 : m.partner t 5 ≠ 1 := fun v => a1 ((show E m t 5 1 from (edge m (by decide : 5 < 9)).mpr v))
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b9 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 6) (a6 : ¬ E m t 5 6) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b10 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 6) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b11 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 5) (a5 : ¬ E m t 4 5) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b12 {t : Nat} (lim : 1 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a1 : ¬ E m t 1 2) : False := by
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b13 {t : Nat} (lim : 3 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a3 : ¬ E m t 3 4) : False := by
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b14 {t : Nat} (lim : 3 ≤ m.partner t 7 ∧ m.partner t 7 < 7) (a3 : ¬ E m t 3 7) (a4 : ¬ E m t 4 7) (a5 : ¬ E m t 5 7) (a6 : ¬ E m t 6 7) : False := by
  have h3 : m.partner t 7 ≠ 3 := fun v => a3 ((show E m t 7 3 from (edge m (by decide : 7 < 9)).mpr v))
  have h4 : m.partner t 7 ≠ 4 := fun v => a4 ((show E m t 7 4 from (edge m (by decide : 7 < 9)).mpr v))
  have h5 : m.partner t 7 ≠ 5 := fun v => a5 ((show E m t 7 5 from (edge m (by decide : 7 < 9)).mpr v))
  have h6 : m.partner t 7 ≠ 6 := fun v => a6 ((show E m t 7 6 from (edge m (by decide : 7 < 9)).mpr v))
  omega

private theorem b15 {t : Nat} (lim : 3 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b16 {t : Nat} (lim : 3 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a3 : ¬ E m t 3 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h3 : m.partner t 6 ≠ 3 := fun v => a3 ((show E m t 6 3 from (edge m (by decide : 6 < 9)).mpr v))
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b17 {t : Nat} (lim : 7 < m.partner t 7 ∧ m.partner t 7 ≤ 7) : False := by
  omega

private theorem b18 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 4) (a4 : ¬ E m t 3 4) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b19 {t : Nat} (lim : 3 ≤ m.partner t 3 ∧ m.partner t 3 < 3) : False := by
  omega

private theorem b20 {t : Nat} (lim : 0 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a0 : ¬ E m t 0 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h0 : m.partner t 4 ≠ 0 := fun v => a0 ((show E m t 4 0 from (edge m (by decide : 4 < 9)).mpr v))
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b21 {t : Nat} (lim : 0 ≤ m.partner t 7 ∧ m.partner t 7 < 7) (a0 : ¬ E m t 0 7) (a1 : ¬ E m t 1 7) (a2 : ¬ E m t 2 7) (a3 : ¬ E m t 3 7) (a4 : ¬ E m t 4 7) (a5 : ¬ E m t 5 7) (a6 : ¬ E m t 6 7) : False := by
  have h0 : m.partner t 7 ≠ 0 := fun v => a0 ((show E m t 7 0 from (edge m (by decide : 7 < 9)).mpr v))
  have h1 : m.partner t 7 ≠ 1 := fun v => a1 ((show E m t 7 1 from (edge m (by decide : 7 < 9)).mpr v))
  have h2 : m.partner t 7 ≠ 2 := fun v => a2 ((show E m t 7 2 from (edge m (by decide : 7 < 9)).mpr v))
  have h3 : m.partner t 7 ≠ 3 := fun v => a3 ((show E m t 7 3 from (edge m (by decide : 7 < 9)).mpr v))
  have h4 : m.partner t 7 ≠ 4 := fun v => a4 ((show E m t 7 4 from (edge m (by decide : 7 < 9)).mpr v))
  have h5 : m.partner t 7 ≠ 5 := fun v => a5 ((show E m t 7 5 from (edge m (by decide : 7 < 9)).mpr v))
  have h6 : m.partner t 7 ≠ 6 := fun v => a6 ((show E m t 7 6 from (edge m (by decide : 7 < 9)).mpr v))
  omega

private theorem b22 {t : Nat} (lim : 4 ≤ m.partner t 4 ∧ m.partner t 4 < 4) : False := by
  omega

private theorem b23 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 6) : False := by
  omega

private theorem b24 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 4) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b25 {t : Nat} (lim : 2 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b26 {t : Nat} (lim : 2 ≤ m.partner t 2 ∧ m.partner t 2 < 2) : False := by
  omega

private theorem b27 {t : Nat} (lim : 2 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b28 {t : Nat} (lim : 2 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a2 : ¬ E m t 2 3) : False := by
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b29 {t : Nat} (lim : 1 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a1 : ¬ E m t 1 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h1 : m.partner t 5 ≠ 1 := fun v => a1 ((show E m t 5 1 from (edge m (by decide : 5 < 9)).mpr v))
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b30 {t : Nat} (lim : 1 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b31 {t : Nat} (lim : 0 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a0 : ¬ E m t 0 2) (a1 : ¬ E m t 1 2) : False := by
  have h0 : m.partner t 2 ≠ 0 := fun v => a0 ((show E m t 2 0 from (edge m (by decide : 2 < 9)).mpr v))
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b32 {t : Nat} (lim : 0 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a0 : ¬ E m t 0 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h0 : m.partner t 3 ≠ 0 := fun v => a0 ((show E m t 3 0 from (edge m (by decide : 3 < 9)).mpr v))
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b33 {t : Nat} (lim : 0 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a0 : ¬ E m t 0 6) (a1 : ¬ E m t 1 6) (a2 : ¬ E m t 2 6) (a3 : ¬ E m t 3 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h0 : m.partner t 6 ≠ 0 := fun v => a0 ((show E m t 6 0 from (edge m (by decide : 6 < 9)).mpr v))
  have h1 : m.partner t 6 ≠ 1 := fun v => a1 ((show E m t 6 1 from (edge m (by decide : 6 < 9)).mpr v))
  have h2 : m.partner t 6 ≠ 2 := fun v => a2 ((show E m t 6 2 from (edge m (by decide : 6 < 9)).mpr v))
  have h3 : m.partner t 6 ≠ 3 := fun v => a3 ((show E m t 6 3 from (edge m (by decide : 6 < 9)).mpr v))
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b34 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 4) : False := by
  omega

private theorem b35 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 8) (a6 : ¬ E m t 5 6) (a7 : ¬ E m t 5 7) (a8 : ¬ E m t 5 8) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  have h7 : m.partner t 5 ≠ 7 := fun v => a7 ((edge m (by decide : 5 < 9)).mpr v)
  have h8 : m.partner t 5 ≠ 8 := fun v => a8 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b36 {t : Nat} (lim : 7 < m.partner t 7 ∧ m.partner t 7 ≤ 8) (a8 : ¬ E m t 7 8) : False := by
  have h8 : m.partner t 7 ≠ 8 := fun v => a8 ((edge m (by decide : 7 < 9)).mpr v)
  omega

private theorem b37 {t : Nat} (lim : 5 ≤ m.partner t 7 ∧ m.partner t 7 < 7) (a5 : ¬ E m t 5 7) (a6 : ¬ E m t 6 7) : False := by
  have h5 : m.partner t 7 ≠ 5 := fun v => a5 ((show E m t 7 5 from (edge m (by decide : 7 < 9)).mpr v))
  have h6 : m.partner t 7 ≠ 6 := fun v => a6 ((show E m t 7 6 from (edge m (by decide : 7 < 9)).mpr v))
  omega

private theorem b38 {t : Nat} (lim : 5 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a5 : ¬ E m t 5 6) : False := by
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b39 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 8) (a7 : ¬ E m t 6 7) (a8 : ¬ E m t 6 8) : False := by
  have h7 : m.partner t 6 ≠ 7 := fun v => a7 ((edge m (by decide : 6 < 9)).mpr v)
  have h8 : m.partner t 6 ≠ 8 := fun v => a8 ((edge m (by decide : 6 < 9)).mpr v)
  omega

variable (h : (CompletesAt 8) m)
include h

theorem c0 : E m 0 2 3 → E m 0 3 4 → False :=
  fun a0 a1 => X 3 2 4 0 lt39 (by decide) a0 a1

theorem c1 : E m 0 3 4 → E m 0 3 7 → False :=
  fun a0 a1 => X 3 4 7 0 lt39 (by decide) a0 a1

theorem c2 : E m 0 0 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 0 5 0 lt49 (by decide) a0 a1

theorem c3 : E m 0 0 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 0 6 0 lt49 (by decide) a0 a1

theorem c4 : E m 0 1 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 1 5 0 lt49 (by decide) a0 a1

theorem c5 : E m 0 1 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 1 6 0 lt49 (by decide) a0 a1

theorem c6 : E m 0 2 4 → E m 0 3 4 → False :=
  fun a0 a1 => X 4 2 3 0 lt49 (by decide) a0 a1

theorem c7 : E m 0 2 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 2 5 0 lt49 (by decide) a0 a1

theorem c8 : E m 0 2 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 2 6 0 lt49 (by decide) a0 a1

theorem c9 : E m 0 3 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 3 5 0 lt49 (by decide) a0 a1

theorem c10 : E m 0 3 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 3 6 0 lt49 (by decide) a0 a1

theorem c11 : E m 0 3 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 3 7 0 lt49 (by decide) a0 a1

theorem c12 : E m 0 3 4 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 3 8 0 lt49 (by decide) a0 a1

theorem c13 : E m 0 4 5 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 5 6 0 lt49 (by decide) a0 a1

theorem c14 : E m 0 4 5 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 5 7 0 lt49 (by decide) a0 a1

theorem c15 : E m 0 4 6 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 6 7 0 lt49 (by decide) a0 a1

theorem c16 : E m 0 0 5 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 0 7 0 lt59 (by decide) a0 a1

theorem c17 : E m 0 1 5 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 1 7 0 lt59 (by decide) a0 a1

theorem c18 : E m 0 2 5 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 2 7 0 lt59 (by decide) a0 a1

theorem c19 : E m 0 3 5 → E m 0 4 5 → False :=
  fun a0 a1 => X 5 3 4 0 lt59 (by decide) a0 a1

theorem c20 : E m 0 3 5 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 3 7 0 lt59 (by decide) a0 a1

theorem c21 : E m 0 4 5 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 4 7 0 lt59 (by decide) a0 a1

theorem c22 : E m 0 5 6 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 6 7 0 lt59 (by decide) a0 a1

theorem c23 : E m 0 0 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 0 7 0 lt69 (by decide) a0 a1

theorem c24 : E m 0 1 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 1 7 0 lt69 (by decide) a0 a1

theorem c25 : E m 0 2 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 2 7 0 lt69 (by decide) a0 a1

theorem c26 : E m 0 3 6 → E m 0 4 6 → False :=
  fun a0 a1 => X 6 3 4 0 lt69 (by decide) a0 a1

theorem c27 : E m 0 3 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 3 7 0 lt69 (by decide) a0 a1

theorem c28 : E m 0 4 6 → E m 0 5 6 → False :=
  fun a0 a1 => X 6 4 5 0 lt69 (by decide) a0 a1

theorem c29 : E m 0 4 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 4 7 0 lt69 (by decide) a0 a1

theorem c30 : E m 0 5 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 5 7 0 lt69 (by decide) a0 a1

theorem c31 : E m 0 3 7 → E m 0 5 7 → False :=
  fun a0 a1 => X 7 3 5 0 lt79 (by decide) a0 a1

theorem c32 : E m 0 3 7 → E m 0 6 7 → False :=
  fun a0 a1 => X 7 3 6 0 lt79 (by decide) a0 a1

theorem c33 : E m 0 5 7 → E m 0 6 7 → False :=
  fun a0 a1 => X 7 5 6 0 lt79 (by decide) a0 a1

theorem c34 : E m 1 3 4 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 4 5 1 lt39 (by decide) a0 a1

theorem c35 : E m 1 0 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 0 5 1 lt49 (by decide) a0 a1

theorem c36 : E m 1 0 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 0 6 1 lt49 (by decide) a0 a1

theorem c37 : E m 1 0 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 0 7 1 lt49 (by decide) a0 a1

theorem c38 : E m 1 1 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 1 5 1 lt49 (by decide) a0 a1

theorem c39 : E m 1 1 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 1 6 1 lt49 (by decide) a0 a1

theorem c40 : E m 1 1 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 1 7 1 lt49 (by decide) a0 a1

theorem c41 : E m 1 2 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 2 5 1 lt49 (by decide) a0 a1

theorem c42 : E m 1 2 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 2 6 1 lt49 (by decide) a0 a1

theorem c43 : E m 1 2 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 2 7 1 lt49 (by decide) a0 a1

theorem c44 : E m 1 2 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 2 8 1 lt49 (by decide) a0 a1

theorem c45 : E m 1 3 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 3 5 1 lt49 (by decide) a0 a1

theorem c46 : E m 1 3 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 3 6 1 lt49 (by decide) a0 a1

theorem c47 : E m 1 3 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 3 7 1 lt49 (by decide) a0 a1

theorem c48 : E m 1 3 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 3 8 1 lt49 (by decide) a0 a1

theorem c49 : E m 1 4 5 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 5 6 1 lt49 (by decide) a0 a1

theorem c50 : E m 1 4 5 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 5 7 1 lt49 (by decide) a0 a1

theorem c51 : E m 1 4 6 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 6 7 1 lt49 (by decide) a0 a1

theorem c52 : E m 1 0 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 0 6 1 lt59 (by decide) a0 a1

theorem c53 : E m 1 1 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 1 6 1 lt59 (by decide) a0 a1

theorem c54 : E m 1 2 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 2 6 1 lt59 (by decide) a0 a1

theorem c55 : E m 1 3 5 → E m 1 4 5 → False :=
  fun a0 a1 => X 5 3 4 1 lt59 (by decide) a0 a1

theorem c56 : E m 1 3 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 3 6 1 lt59 (by decide) a0 a1

theorem c57 : E m 1 4 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 4 6 1 lt59 (by decide) a0 a1

theorem c58 : E m 1 4 5 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 4 7 1 lt59 (by decide) a0 a1

theorem c59 : E m 1 4 5 → E m 1 5 8 → False :=
  fun a0 a1 => X 5 4 8 1 lt59 (by decide) a0 a1

theorem c60 : E m 1 5 6 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 6 7 1 lt59 (by decide) a0 a1

theorem c61 : E m 1 3 6 → E m 1 4 6 → False :=
  fun a0 a1 => X 6 3 4 1 lt69 (by decide) a0 a1

theorem c62 : E m 1 5 6 → E m 1 6 7 → False :=
  fun a0 a1 => X 6 5 7 1 lt69 (by decide) a0 a1

theorem c63 : E m 1 0 7 → E m 1 7 8 → False :=
  fun a0 a1 => X 7 0 8 1 lt79 (by decide) a0 a1

theorem c64 : E m 1 1 7 → E m 1 7 8 → False :=
  fun a0 a1 => X 7 1 8 1 lt79 (by decide) a0 a1

theorem c65 : E m 1 2 7 → E m 1 7 8 → False :=
  fun a0 a1 => X 7 2 8 1 lt79 (by decide) a0 a1

theorem c66 : E m 1 3 7 → E m 1 7 8 → False :=
  fun a0 a1 => X 7 3 8 1 lt79 (by decide) a0 a1

theorem c67 : E m 1 5 7 → E m 1 6 7 → False :=
  fun a0 a1 => X 7 5 6 1 lt79 (by decide) a0 a1

theorem c68 : E m 2 2 4 → E m 2 2 5 → False :=
  fun a0 a1 => X 2 4 5 2 lt29 (by decide) a0 a1

theorem c69 : E m 2 0 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 0 5 2 lt49 (by decide) a0 a1

theorem c70 : E m 2 0 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 0 6 2 lt49 (by decide) a0 a1

theorem c71 : E m 2 0 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 0 7 2 lt49 (by decide) a0 a1

theorem c72 : E m 2 1 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 1 5 2 lt49 (by decide) a0 a1

theorem c73 : E m 2 1 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 1 6 2 lt49 (by decide) a0 a1

theorem c74 : E m 2 1 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 1 7 2 lt49 (by decide) a0 a1

theorem c75 : E m 2 2 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 2 5 2 lt49 (by decide) a0 a1

theorem c76 : E m 2 2 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 2 6 2 lt49 (by decide) a0 a1

theorem c77 : E m 2 2 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 2 7 2 lt49 (by decide) a0 a1

theorem c78 : E m 2 3 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 3 5 2 lt49 (by decide) a0 a1

theorem c79 : E m 2 3 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 3 6 2 lt49 (by decide) a0 a1

theorem c80 : E m 2 3 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 3 7 2 lt49 (by decide) a0 a1

theorem c81 : E m 2 4 5 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 5 6 2 lt49 (by decide) a0 a1

theorem c82 : E m 2 4 6 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 6 7 2 lt49 (by decide) a0 a1

theorem c83 : E m 2 0 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 0 7 2 lt59 (by decide) a0 a1

theorem c84 : E m 2 0 5 → E m 2 5 8 → False :=
  fun a0 a1 => X 5 0 8 2 lt59 (by decide) a0 a1

theorem c85 : E m 2 1 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 1 7 2 lt59 (by decide) a0 a1

theorem c86 : E m 2 1 5 → E m 2 5 8 → False :=
  fun a0 a1 => X 5 1 8 2 lt59 (by decide) a0 a1

theorem c87 : E m 2 2 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 2 7 2 lt59 (by decide) a0 a1

theorem c88 : E m 2 3 5 → E m 2 4 5 → False :=
  fun a0 a1 => X 5 3 4 2 lt59 (by decide) a0 a1

theorem c89 : E m 2 3 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 3 7 2 lt59 (by decide) a0 a1

theorem c90 : E m 2 3 5 → E m 2 5 8 → False :=
  fun a0 a1 => X 5 3 8 2 lt59 (by decide) a0 a1

theorem c91 : E m 2 5 6 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 6 7 2 lt59 (by decide) a0 a1

theorem c92 : E m 2 4 6 → E m 2 6 7 → False :=
  fun a0 a1 => X 6 4 7 2 lt69 (by decide) a0 a1

theorem c93 : E m 2 5 6 → E m 2 6 7 → False :=
  fun a0 a1 => X 6 5 7 2 lt69 (by decide) a0 a1

theorem c94 : E m 2 5 7 → E m 2 6 7 → False :=
  fun a0 a1 => X 7 5 6 2 lt79 (by decide) a0 a1

theorem c95 : E m 3 1 2 → E m 3 1 5 → False :=
  fun a0 a1 => X 1 2 5 3 lt19 (by decide) a0 a1

theorem c96 : E m 3 2 3 → E m 3 2 4 → False :=
  fun a0 a1 => X 2 3 4 3 lt29 (by decide) a0 a1

theorem c97 : E m 3 3 4 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 4 5 3 lt39 (by decide) a0 a1

theorem c98 : E m 3 3 4 → E m 3 3 6 → False :=
  fun a0 a1 => X 3 4 6 3 lt39 (by decide) a0 a1

theorem c99 : E m 3 3 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 3 5 3 lt49 (by decide) a0 a1

theorem c100 : E m 3 3 4 → E m 3 4 6 → False :=
  fun a0 a1 => X 4 3 6 3 lt49 (by decide) a0 a1

theorem c101 : E m 3 4 5 → E m 3 4 6 → False :=
  fun a0 a1 => X 4 5 6 3 lt49 (by decide) a0 a1

theorem c102 : E m 3 4 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 4 6 3 lt59 (by decide) a0 a1

theorem c103 : E m 3 4 6 → E m 3 5 6 → False :=
  fun a0 a1 => X 6 4 5 3 lt69 (by decide) a0 a1

theorem c104 : E m 3 4 6 → E m 3 6 7 → False :=
  fun a0 a1 => X 6 4 7 3 lt69 (by decide) a0 a1

theorem c105 : E m 3 5 6 → E m 3 6 7 → False :=
  fun a0 a1 => X 6 5 7 3 lt69 (by decide) a0 a1

theorem c106 : E m 3 4 7 → E m 3 6 7 → False :=
  fun a0 a1 => X 7 4 6 3 lt79 (by decide) a0 a1

theorem c107 : E m 0 4 5 → ¬ W m 304 1 4 → False :=
  fun a0 a1 => G2 304 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c108 : E m 0 5 6 → W m 304 1 5 → False :=
  fun a0 a1 => G1 304 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c109 : W m 304 1 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 => b0 (t := 0) (rises (r := 304) (i := 6) (b := 4) (by decide) (by decide) bitZero a0) a1 a2

theorem c110 : W m 304 1 7 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 a3 => b1 (t := 0) (rises (r := 304) (i := 7) (b := 4) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c111 : E m 1 4 7 → W m 304 2 4 → ¬ W m 304 1 7 → False :=
  fun a0 a1 a2 => G1 304 1 4 7 lt47 lt79 a0 a1 a2

theorem c112 : E m 1 5 6 → W m 304 2 5 → ¬ W m 304 1 6 → False :=
  fun a0 a1 a2 => G1 304 1 5 6 lt56 lt69 a0 a1 a2

theorem c113 : E m 1 5 7 → W m 304 2 7 → ¬ W m 304 1 5 → ¬ W m 304 1 7 → False :=
  fun a0 a1 a2 a3 => G5 304 1 5 7 lt57 lt79 a0 a1 a2 a3

theorem c114 : W m 304 1 4 → ¬ W m 304 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b2 (t := 1) (drops (r := 304) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c115 : ¬ W m 304 1 5 → W m 304 2 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b3 (t := 1) (rises (r := 304) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c116 : ¬ W m 304 1 6 → W m 304 2 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 => b0 (t := 1) (rises (r := 304) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c117 : ¬ W m 304 1 7 → W m 304 2 7 → ¬ E m 1 4 7 → ¬ E m 1 5 7 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 a3 a4 => b1 (t := 1) (rises (r := 304) (i := 7) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c118 : E m 2 4 6 → W m 304 3 6 → ¬ W m 304 2 4 → ¬ W m 304 2 6 → False :=
  fun a0 a1 a2 a3 => G5 304 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c119 : E m 2 5 7 → W m 304 3 7 → ¬ W m 304 2 5 → ¬ W m 304 2 7 → False :=
  fun a0 a1 a2 a3 => G5 304 2 5 7 lt57 lt79 a0 a1 a2 a3

theorem c120 : W m 304 2 4 → ¬ W m 304 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b2 (t := 2) (drops (r := 304) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c121 : ¬ W m 304 2 7 → W m 304 3 7 → ¬ E m 2 4 7 → ¬ E m 2 5 7 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 a3 a4 => b1 (t := 2) (rises (r := 304) (i := 7) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c122 : E m 3 4 5 → W m 304 3 4 → False :=
  fun a0 a1 => G3 304 3 4 5 lt45 lt59 a0 (f0 h) a1

theorem c123 : E m 3 6 7 → ¬ W m 304 3 6 → False :=
  fun a0 a1 => G0 304 3 6 7 lt67 lt79 a0 (f1 h) a1

theorem c124 : E m 3 6 7 → ¬ W m 304 3 7 → False :=
  fun a0 a1 => G1 304 3 6 7 lt67 lt79 a0 (f1 h) a1

theorem c125 : E m 0 5 6 → ¬ W m 288 1 6 → False :=
  fun a0 a1 => G3 288 0 5 6 lt56 lt69 a0 a1 rfl

theorem c126 : ¬ W m 288 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b4 (t := 0) (drops (r := 288) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c127 : W m 288 1 5 → ¬ W m 288 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → False :=
  fun a0 a1 a2 a3 => b4 (t := 1) (drops (r := 288) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c128 : W m 288 1 6 → ¬ W m 288 2 6 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 => b5 (t := 1) (drops (r := 288) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c129 : E m 2 5 6 → ¬ W m 288 3 6 → W m 288 2 5 → False :=
  fun a0 a1 a2 => G3 288 2 5 6 lt56 lt69 a0 a1 a2

theorem c130 : W m 288 2 6 → ¬ W m 288 3 6 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 => b5 (t := 2) (drops (r := 288) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c131 : W m 288 3 6 → ¬ E m 3 6 7 → False :=
  fun a0 a1 => b5 (t := 3) (drops (r := 288) (i := 6) (b := 7) (by decide) (by decide) a0 (f2 h)) a1

theorem c132 : E m 0 4 7 → W m 108 1 4 → False :=
  fun a0 a1 => G0 108 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c133 : E m 0 4 7 → W m 108 1 7 → False :=
  fun a0 a1 => G5 108 0 4 7 lt47 lt79 a0 a1 bitZero bitZero

theorem c134 : E m 1 4 7 → W m 108 2 7 → ¬ W m 108 1 4 → ¬ W m 108 1 7 → False :=
  fun a0 a1 a2 a3 => G5 108 1 4 7 lt47 lt79 a0 a1 a2 a3

theorem c135 : E m 1 6 7 → W m 108 2 6 → ¬ W m 108 1 7 → False :=
  fun a0 a1 a2 => G1 108 1 6 7 lt67 lt79 a0 a1 a2

theorem c136 : E m 2 6 7 → W m 108 3 6 → ¬ W m 108 2 6 → False :=
  fun a0 a1 a2 => G0 108 2 6 7 lt67 lt79 a0 a1 a2

theorem c137 : E m 2 6 7 → W m 108 3 6 → ¬ W m 108 2 7 → False :=
  fun a0 a1 a2 => G1 108 2 6 7 lt67 lt79 a0 a1 a2

theorem c138 : E m 2 6 8 → W m 108 3 6 → ¬ W m 108 2 6 → False :=
  fun a0 a1 a2 => G0 108 2 6 8 lt68 lt89 a0 a1 a2

theorem c139 : E m 3 5 6 → ¬ W m 108 3 6 → False :=
  fun a0 a1 => G1 108 3 5 6 lt56 lt69 a0 (f3 h) a1

theorem c140 : E m 0 4 5 → ¬ W m 48 1 4 → False :=
  fun a0 a1 => G2 48 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c141 : E m 0 4 7 → ¬ W m 48 1 7 → False :=
  fun a0 a1 => G3 48 0 4 7 lt47 lt79 a0 a1 rfl

theorem c142 : E m 0 5 6 → ¬ W m 48 1 6 → False :=
  fun a0 a1 => G3 48 0 5 6 lt56 lt69 a0 a1 rfl

theorem c143 : E m 0 5 7 → ¬ W m 48 1 7 → False :=
  fun a0 a1 => G3 48 0 5 7 lt57 lt79 a0 a1 rfl

theorem c144 : ¬ W m 48 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → ¬ E m 0 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b6 (t := 0) (drops (r := 48) (i := 4) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c145 : E m 1 4 7 → ¬ W m 48 2 4 → W m 48 1 4 → W m 48 1 7 → False :=
  fun a0 a1 a2 a3 => G2 48 1 4 7 lt47 lt79 a0 a1 a2 a3

theorem c146 : E m 1 6 7 → ¬ W m 48 2 6 → W m 48 1 6 → W m 48 1 7 → False :=
  fun a0 a1 a2 a3 => G2 48 1 6 7 lt67 lt79 a0 a1 a2 a3

theorem c147 : W m 48 1 4 → ¬ W m 48 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b6 (t := 1) (drops (r := 48) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c148 : E m 2 4 5 → ¬ W m 48 3 5 → W m 48 2 4 → False :=
  fun a0 a1 a2 => G3 48 2 4 5 lt45 lt59 a0 a1 a2

theorem c149 : E m 2 4 6 → ¬ W m 48 3 6 → W m 48 2 4 → False :=
  fun a0 a1 a2 => G3 48 2 4 6 lt46 lt69 a0 a1 a2

theorem c150 : E m 2 5 6 → ¬ W m 48 3 6 → W m 48 2 6 → False :=
  fun a0 a1 a2 => G4 48 2 5 6 lt56 lt69 a0 a1 a2

theorem c151 : E m 3 4 6 → W m 48 3 6 → False :=
  fun a0 a1 => G4 48 3 4 6 lt46 lt69 a0 (f4 h) a1

theorem c152 : E m 3 5 6 → W m 48 3 5 → False :=
  fun a0 a1 => G3 48 3 5 6 lt56 lt69 a0 (f4 h) a1

theorem c153 : E m 3 5 6 → W m 48 3 6 → False :=
  fun a0 a1 => G4 48 3 5 6 lt56 lt69 a0 (f4 h) a1

theorem c154 : E m 0 4 7 → W m 364 1 4 → False :=
  fun a0 a1 => G0 364 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c155 : E m 0 4 7 → W m 364 1 7 → False :=
  fun a0 a1 => G5 364 0 4 7 lt47 lt79 a0 a1 bitZero bitZero

theorem c156 : E m 0 6 7 → W m 364 1 6 → False :=
  fun a0 a1 => G1 364 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c157 : E m 1 4 7 → W m 364 2 7 → ¬ W m 364 1 4 → ¬ W m 364 1 7 → False :=
  fun a0 a1 a2 a3 => G5 364 1 4 7 lt47 lt79 a0 a1 a2 a3

theorem c158 : E m 1 5 6 → W m 364 2 5 → ¬ W m 364 1 6 → False :=
  fun a0 a1 a2 => G1 364 1 5 6 lt56 lt69 a0 a1 a2

theorem c159 : E m 1 5 7 → W m 364 2 5 → ¬ W m 364 1 7 → False :=
  fun a0 a1 a2 => G1 364 1 5 7 lt57 lt79 a0 a1 a2

theorem c160 : E m 1 6 7 → W m 364 2 6 → ¬ W m 364 1 7 → False :=
  fun a0 a1 a2 => G1 364 1 6 7 lt67 lt79 a0 a1 a2

theorem c161 : E m 2 4 5 → W m 364 3 4 → ¬ W m 364 2 5 → False :=
  fun a0 a1 a2 => G1 364 2 4 5 lt45 lt59 a0 a1 a2

theorem c162 : E m 2 5 6 → W m 364 3 5 → ¬ W m 364 2 5 → False :=
  fun a0 a1 a2 => G0 364 2 5 6 lt56 lt69 a0 a1 a2

theorem c163 : E m 2 5 6 → W m 364 3 5 → ¬ W m 364 2 6 → False :=
  fun a0 a1 a2 => G1 364 2 5 6 lt56 lt69 a0 a1 a2

theorem c164 : E m 2 5 7 → W m 364 3 5 → ¬ W m 364 2 7 → False :=
  fun a0 a1 a2 => G1 364 2 5 7 lt57 lt79 a0 a1 a2

theorem c165 : E m 3 4 5 → ¬ W m 364 3 5 → False :=
  fun a0 a1 => G1 364 3 4 5 lt45 lt59 a0 (f5 h) a1

theorem c166 : E m 3 4 6 → ¬ W m 364 3 4 → False :=
  fun a0 a1 => G0 364 3 4 6 lt46 lt69 a0 (f5 h) a1

theorem c167 : E m 0 0 3 → ¬ W m 337 1 3 → False :=
  fun a0 a1 => G3 337 0 0 3 lt03 lt39 a0 a1 rfl

theorem c168 : E m 0 4 6 → ¬ W m 337 1 4 → False :=
  fun a0 a1 => G2 337 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c169 : E m 0 4 7 → W m 337 1 4 → False :=
  fun a0 a1 => G1 337 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c170 : E m 0 5 6 → W m 337 1 5 → False :=
  fun a0 a1 => G0 337 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c171 : E m 1 3 4 → ¬ W m 337 2 3 → W m 337 1 3 → W m 337 1 4 → False :=
  fun a0 a1 a2 a3 => G2 337 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c172 : E m 1 4 5 → W m 337 2 5 → ¬ W m 337 1 4 → ¬ W m 337 1 5 → False :=
  fun a0 a1 a2 a3 => G5 337 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c173 : W m 337 2 3 → ¬ W m 337 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b7 (t := 2) (drops (r := 337) (i := 3) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c174 : ¬ W m 337 2 5 → W m 337 3 5 → ¬ E m 2 0 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b8 (t := 2) (rises (r := 337) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c175 : E m 3 3 4 → W m 337 3 3 → False :=
  fun a0 a1 => G3 337 3 3 4 lt34 lt49 a0 (f6 h) a1

theorem c176 : E m 3 5 6 → ¬ W m 337 3 5 → False :=
  fun a0 a1 => G0 337 3 5 6 lt56 lt69 a0 (f7 h) a1

theorem c177 : ¬ W m 416 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b9 (t := 0) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c178 : W m 416 1 5 → ¬ W m 416 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b9 (t := 1) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c179 : W m 416 2 5 → ¬ W m 416 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b9 (t := 2) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c180 : W m 416 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b9 (t := 3) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 (f8 h)) a1

theorem c181 : E m 0 0 2 → ¬ W m 385 1 2 → False :=
  fun a0 a1 => G3 385 0 0 2 lt02 lt29 a0 a1 rfl

theorem c182 : E m 0 0 4 → ¬ W m 385 1 4 → False :=
  fun a0 a1 => G3 385 0 0 4 lt04 lt49 a0 a1 rfl

theorem c183 : E m 1 2 4 → ¬ W m 385 2 4 → W m 385 1 2 → False :=
  fun a0 a1 a2 => G3 385 1 2 4 lt24 lt49 a0 a1 a2

theorem c184 : W m 385 1 4 → ¬ W m 385 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b10 (t := 1) (drops (r := 385) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c185 : E m 2 3 4 → ¬ W m 385 3 4 → W m 385 2 4 → False :=
  fun a0 a1 a2 => G4 385 2 3 4 lt34 lt49 a0 a1 a2

theorem c186 : E m 2 4 5 → ¬ W m 385 3 5 → W m 385 2 4 → False :=
  fun a0 a1 a2 => G3 385 2 4 5 lt45 lt59 a0 a1 a2

theorem c187 : E m 3 4 5 → W m 385 3 4 → False :=
  fun a0 a1 => G3 385 3 4 5 lt45 lt59 a0 (f9 h) a1

theorem c188 : W m 385 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b9 (t := 3) (drops (r := 385) (i := 5) (b := 6) (by decide) (by decide) a0 (f9 h)) a1

theorem c189 : E m 0 3 7 → W m 374 1 7 → False :=
  fun a0 a1 => G5 374 0 3 7 lt37 lt79 a0 a1 bitZero bitZero

theorem c190 : E m 0 4 7 → W m 374 1 4 → False :=
  fun a0 a1 => G1 374 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c191 : E m 0 5 7 → W m 374 1 5 → False :=
  fun a0 a1 => G1 374 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c192 : E m 0 6 7 → W m 374 1 6 → False :=
  fun a0 a1 => G1 374 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c193 : E m 1 4 5 → W m 374 2 4 → ¬ W m 374 1 4 → False :=
  fun a0 a1 a2 => G0 374 1 4 5 lt45 lt59 a0 a1 a2

theorem c194 : E m 1 4 5 → W m 374 2 4 → ¬ W m 374 1 5 → False :=
  fun a0 a1 a2 => G1 374 1 4 5 lt45 lt59 a0 a1 a2

theorem c195 : E m 1 4 6 → W m 374 2 4 → ¬ W m 374 1 4 → False :=
  fun a0 a1 a2 => G0 374 1 4 6 lt46 lt69 a0 a1 a2

theorem c196 : E m 1 4 6 → W m 374 2 4 → ¬ W m 374 1 6 → False :=
  fun a0 a1 a2 => G1 374 1 4 6 lt46 lt69 a0 a1 a2

theorem c197 : E m 1 5 6 → W m 374 2 5 → ¬ W m 374 1 6 → False :=
  fun a0 a1 a2 => G1 374 1 5 6 lt56 lt69 a0 a1 a2

theorem c198 : E m 1 5 7 → W m 374 2 5 → ¬ W m 374 1 7 → False :=
  fun a0 a1 a2 => G1 374 1 5 7 lt57 lt79 a0 a1 a2

theorem c199 : E m 1 6 7 → W m 374 2 6 → ¬ W m 374 1 7 → False :=
  fun a0 a1 a2 => G1 374 1 6 7 lt67 lt79 a0 a1 a2

theorem c200 : E m 2 4 5 → W m 374 3 4 → ¬ W m 374 2 4 → False :=
  fun a0 a1 a2 => G0 374 2 4 5 lt45 lt59 a0 a1 a2

theorem c201 : E m 2 4 5 → W m 374 3 4 → ¬ W m 374 2 5 → False :=
  fun a0 a1 a2 => G1 374 2 4 5 lt45 lt59 a0 a1 a2

theorem c202 : E m 2 4 6 → W m 374 3 4 → ¬ W m 374 2 4 → False :=
  fun a0 a1 a2 => G0 374 2 4 6 lt46 lt69 a0 a1 a2

theorem c203 : E m 2 5 6 → W m 374 3 5 → ¬ W m 374 2 5 → False :=
  fun a0 a1 a2 => G0 374 2 5 6 lt56 lt69 a0 a1 a2

theorem c204 : E m 2 5 6 → W m 374 3 5 → ¬ W m 374 2 6 → False :=
  fun a0 a1 a2 => G1 374 2 5 6 lt56 lt69 a0 a1 a2

theorem c205 : E m 3 3 4 → ¬ W m 374 3 4 → False :=
  fun a0 a1 => G1 374 3 3 4 lt34 lt49 a0 (f10 h) a1

theorem c206 : E m 3 4 5 → ¬ W m 374 3 5 → False :=
  fun a0 a1 => G1 374 3 4 5 lt45 lt59 a0 (f11 h) a1

theorem c207 : ¬ W m 272 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b2 (t := 0) (drops (r := 272) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c208 : W m 272 1 4 → ¬ W m 272 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b2 (t := 1) (drops (r := 272) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c209 : E m 2 4 5 → ¬ W m 272 3 5 → W m 272 2 4 → False :=
  fun a0 a1 a2 => G3 272 2 4 5 lt45 lt59 a0 a1 a2

theorem c210 : E m 3 5 6 → W m 272 3 5 → False :=
  fun a0 a1 => G3 272 3 5 6 lt56 lt69 a0 (f12 h) a1

theorem c211 : ¬ W m 464 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b11 (t := 0) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c212 : W m 464 1 4 → ¬ W m 464 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b11 (t := 1) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c213 : W m 464 2 4 → ¬ W m 464 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b11 (t := 2) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c214 : W m 464 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b11 (t := 3) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 (f13 h)) a1

theorem c215 : E m 0 4 7 → W m 382 1 4 → False :=
  fun a0 a1 => G1 382 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c216 : E m 0 5 7 → W m 382 1 5 → False :=
  fun a0 a1 => G1 382 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c217 : E m 0 6 7 → W m 382 1 6 → False :=
  fun a0 a1 => G1 382 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c218 : E m 1 4 5 → W m 382 2 4 → ¬ W m 382 1 4 → False :=
  fun a0 a1 a2 => G0 382 1 4 5 lt45 lt59 a0 a1 a2

theorem c219 : E m 1 4 5 → W m 382 2 4 → ¬ W m 382 1 5 → False :=
  fun a0 a1 a2 => G1 382 1 4 5 lt45 lt59 a0 a1 a2

theorem c220 : E m 1 4 6 → W m 382 2 4 → ¬ W m 382 1 4 → False :=
  fun a0 a1 a2 => G0 382 1 4 6 lt46 lt69 a0 a1 a2

theorem c221 : E m 1 4 6 → W m 382 2 4 → ¬ W m 382 1 6 → False :=
  fun a0 a1 a2 => G1 382 1 4 6 lt46 lt69 a0 a1 a2

theorem c222 : E m 1 5 6 → W m 382 2 5 → ¬ W m 382 1 5 → False :=
  fun a0 a1 a2 => G0 382 1 5 6 lt56 lt69 a0 a1 a2

theorem c223 : E m 1 5 6 → W m 382 2 5 → ¬ W m 382 1 6 → False :=
  fun a0 a1 a2 => G1 382 1 5 6 lt56 lt69 a0 a1 a2

theorem c224 : E m 2 2 4 → W m 382 3 2 → ¬ W m 382 2 4 → False :=
  fun a0 a1 a2 => G1 382 2 2 4 lt24 lt49 a0 a1 a2

theorem c225 : E m 2 3 4 → W m 382 3 3 → ¬ W m 382 2 4 → False :=
  fun a0 a1 a2 => G1 382 2 3 4 lt34 lt49 a0 a1 a2

theorem c226 : E m 2 3 5 → W m 382 3 3 → ¬ W m 382 2 5 → False :=
  fun a0 a1 a2 => G1 382 2 3 5 lt35 lt59 a0 a1 a2

theorem c227 : E m 3 2 3 → ¬ W m 382 3 3 → False :=
  fun a0 a1 => G1 382 3 2 3 lt23 lt39 a0 (f14 h) a1

theorem c228 : E m 3 2 5 → ¬ W m 382 3 2 → False :=
  fun a0 a1 => G0 382 3 2 5 lt25 lt59 a0 (f14 h) a1

theorem c229 : ¬ W m 382 3 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b12 (t := 3) (rises (r := 382) (i := 2) (b := 1) (by decide) (by decide) a0 (f14 h)) a1

theorem c230 : ¬ W m 320 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b5 (t := 0) (drops (r := 320) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c231 : W m 320 1 6 → ¬ W m 320 2 6 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 => b5 (t := 1) (drops (r := 320) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c232 : W m 320 2 6 → ¬ W m 320 3 6 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 => b5 (t := 2) (drops (r := 320) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c233 : W m 320 3 6 → ¬ E m 3 6 7 → False :=
  fun a0 a1 => b5 (t := 3) (drops (r := 320) (i := 6) (b := 7) (by decide) (by decide) a0 (f15 h)) a1

theorem c234 : E m 0 4 5 → W m 360 1 4 → False :=
  fun a0 a1 => G0 360 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c235 : E m 0 4 6 → W m 360 1 4 → False :=
  fun a0 a1 => G0 360 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c236 : E m 0 4 7 → W m 360 1 4 → False :=
  fun a0 a1 => G0 360 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c237 : E m 0 4 7 → W m 360 1 7 → False :=
  fun a0 a1 => G5 360 0 4 7 lt47 lt79 a0 a1 bitZero bitZero

theorem c238 : E m 0 5 7 → W m 360 1 5 → False :=
  fun a0 a1 => G1 360 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c239 : E m 0 5 7 → ¬ W m 360 1 7 → False :=
  fun a0 a1 => G3 360 0 5 7 lt57 lt79 a0 a1 rfl

theorem c240 : E m 0 6 7 → W m 360 1 6 → False :=
  fun a0 a1 => G1 360 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c241 : E m 0 6 7 → ¬ W m 360 1 7 → False :=
  fun a0 a1 => G3 360 0 6 7 lt67 lt79 a0 a1 rfl

theorem c242 : ¬ W m 360 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → ¬ E m 0 3 7 → False :=
  fun a0 a1 a2 a3 a4 => b7 (t := 0) (drops (r := 360) (i := 3) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c243 : ¬ W m 360 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b4 (t := 0) (drops (r := 360) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c244 : ¬ W m 360 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b5 (t := 0) (drops (r := 360) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c245 : E m 1 3 5 → ¬ W m 360 2 3 → W m 360 1 3 → W m 360 1 5 → False :=
  fun a0 a1 a2 a3 => G2 360 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c246 : E m 1 3 6 → ¬ W m 360 2 3 → W m 360 1 3 → W m 360 1 6 → False :=
  fun a0 a1 a2 a3 => G2 360 1 3 6 lt36 lt69 a0 a1 a2 a3

theorem c247 : E m 1 3 7 → ¬ W m 360 2 3 → W m 360 1 3 → W m 360 1 7 → False :=
  fun a0 a1 a2 a3 => G2 360 1 3 7 lt37 lt79 a0 a1 a2 a3

theorem c248 : E m 1 4 5 → W m 360 2 5 → ¬ W m 360 1 4 → ¬ W m 360 1 5 → False :=
  fun a0 a1 a2 a3 => G5 360 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c249 : E m 1 4 6 → W m 360 2 6 → ¬ W m 360 1 4 → ¬ W m 360 1 6 → False :=
  fun a0 a1 a2 a3 => G5 360 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c250 : E m 1 5 7 → W m 360 2 5 → ¬ W m 360 1 7 → False :=
  fun a0 a1 a2 => G1 360 1 5 7 lt57 lt79 a0 a1 a2

theorem c251 : E m 1 6 7 → ¬ W m 360 2 7 → W m 360 1 6 → False :=
  fun a0 a1 a2 => G3 360 1 6 7 lt67 lt79 a0 a1 a2

theorem c252 : W m 360 1 3 → ¬ W m 360 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → ¬ E m 1 3 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b7 (t := 1) (drops (r := 360) (i := 3) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c253 : ¬ W m 360 1 4 → W m 360 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b13 (t := 1) (rises (r := 360) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c254 : W m 360 1 6 → ¬ W m 360 2 6 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 => b5 (t := 1) (drops (r := 360) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c255 : ¬ W m 360 1 7 → W m 360 2 7 → ¬ E m 1 3 7 → ¬ E m 1 4 7 → ¬ E m 1 5 7 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b14 (t := 1) (rises (r := 360) (i := 7) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c256 : E m 2 3 4 → ¬ W m 360 3 4 → W m 360 2 3 → False :=
  fun a0 a1 a2 => G3 360 2 3 4 lt34 lt49 a0 a1 a2

theorem c257 : E m 2 4 5 → W m 360 3 5 → ¬ W m 360 2 4 → ¬ W m 360 2 5 → False :=
  fun a0 a1 a2 a3 => G5 360 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c258 : E m 2 5 6 → W m 360 3 5 → ¬ W m 360 2 6 → False :=
  fun a0 a1 a2 => G1 360 2 5 6 lt56 lt69 a0 a1 a2

theorem c259 : E m 2 6 7 → W m 360 3 6 → ¬ W m 360 2 7 → False :=
  fun a0 a1 a2 => G1 360 2 6 7 lt67 lt79 a0 a1 a2

theorem c260 : E m 2 6 7 → ¬ W m 360 3 7 → W m 360 2 6 → False :=
  fun a0 a1 a2 => G3 360 2 6 7 lt67 lt79 a0 a1 a2

theorem c261 : ¬ W m 360 2 5 → W m 360 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b15 (t := 2) (rises (r := 360) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c262 : ¬ W m 360 2 6 → W m 360 3 6 → ¬ E m 2 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b16 (t := 2) (rises (r := 360) (i := 6) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c263 : W m 360 2 7 → ¬ W m 360 3 7 → False :=
  fun a0 a1 => b17 (t := 2) (drops (r := 360) (i := 7) (b := 7) (by decide) (by decide) a0 a1)

theorem c264 : E m 3 4 7 → W m 360 3 4 → W m 360 3 7 → False :=
  fun a0 a1 a2 => G2 360 3 4 7 lt47 lt79 a0 (f16 h) a1 a2

theorem c265 : E m 3 5 6 → ¬ W m 360 3 5 → False :=
  fun a0 a1 => G0 360 3 5 6 lt56 lt69 a0 (f17 h) a1

theorem c266 : E m 3 5 6 → ¬ W m 360 3 6 → False :=
  fun a0 a1 => G1 360 3 5 6 lt56 lt69 a0 (f17 h) a1

theorem c267 : W m 360 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → ¬ E m 3 4 7 → False :=
  fun a0 a1 a2 a3 => b2 (t := 3) (drops (r := 360) (i := 4) (b := 7) (by decide) (by decide) a0 (f16 h)) a1 a2 a3

theorem c268 : ¬ W m 360 3 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 => b15 (t := 3) (rises (r := 360) (i := 5) (b := 3) (by decide) (by decide) a0 (f17 h)) a1 a2

theorem c269 : ¬ W m 360 3 6 → ¬ E m 3 3 6 → ¬ E m 3 4 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 a2 a3 => b16 (t := 3) (rises (r := 360) (i := 6) (b := 3) (by decide) (by decide) a0 (f18 h)) a1 a2 a3

theorem c270 : E m 0 3 4 → W m 488 1 3 → False :=
  fun a0 a1 => G1 488 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c271 : ¬ W m 488 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b18 (t := 0) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c272 : W m 488 1 3 → ¬ W m 488 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b18 (t := 1) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c273 : ¬ W m 488 1 3 → W m 488 2 3 → False :=
  fun a0 a1 => b19 (t := 1) (rises (r := 488) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c274 : W m 488 2 3 → ¬ W m 488 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b18 (t := 2) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c275 : ¬ W m 488 2 3 → W m 488 3 3 → False :=
  fun a0 a1 => b19 (t := 2) (rises (r := 488) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c276 : W m 488 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b18 (t := 3) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 (f19 h)) a1

theorem c277 : E m 0 2 3 → W m 403 1 3 → False :=
  fun a0 a1 => G5 403 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c278 : E m 0 2 5 → W m 403 1 5 → False :=
  fun a0 a1 => G5 403 0 2 5 lt25 lt59 a0 a1 bitZero bitZero

theorem c279 : E m 0 3 5 → W m 403 1 5 → False :=
  fun a0 a1 => G5 403 0 3 5 lt35 lt59 a0 a1 bitZero bitZero

theorem c280 : E m 0 5 6 → W m 403 1 6 → False :=
  fun a0 a1 => G5 403 0 5 6 lt56 lt69 a0 a1 bitZero bitZero

theorem c281 : W m 403 1 5 → ¬ E m 0 0 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b8 (t := 0) (rises (r := 403) (i := 5) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c282 : E m 1 3 5 → W m 403 2 5 → ¬ W m 403 1 3 → ¬ W m 403 1 5 → False :=
  fun a0 a1 a2 a3 => G5 403 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c283 : E m 1 4 6 → W m 403 2 4 → ¬ W m 403 1 6 → False :=
  fun a0 a1 a2 => G1 403 1 4 6 lt46 lt69 a0 a1 a2

theorem c284 : E m 1 5 6 → W m 403 2 5 → ¬ W m 403 1 5 → False :=
  fun a0 a1 a2 => G0 403 1 5 6 lt56 lt69 a0 a1 a2

theorem c285 : E m 2 5 6 → W m 403 3 5 → ¬ W m 403 2 5 → False :=
  fun a0 a1 a2 => G0 403 2 5 6 lt56 lt69 a0 a1 a2

theorem c286 : ¬ W m 403 2 4 → W m 403 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b20 (t := 2) (rises (r := 403) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c287 : ¬ W m 403 2 5 → W m 403 3 5 → ¬ E m 2 0 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b8 (t := 2) (rises (r := 403) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c288 : E m 3 4 5 → ¬ W m 403 3 4 → False :=
  fun a0 a1 => G0 403 3 4 5 lt45 lt59 a0 (f20 h) a1

theorem c289 : E m 3 4 5 → ¬ W m 403 3 5 → False :=
  fun a0 a1 => G1 403 3 4 5 lt45 lt59 a0 (f20 h) a1

theorem c290 : E m 0 4 7 → W m 361 1 7 → False :=
  fun a0 a1 => G5 361 0 4 7 lt47 lt79 a0 a1 bitZero bitZero

theorem c291 : ¬ W m 361 1 7 → W m 361 2 7 → ¬ E m 1 0 7 → ¬ E m 1 1 7 → ¬ E m 1 2 7 → ¬ E m 1 3 7 → ¬ E m 1 4 7 → ¬ E m 1 5 7 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => b21 (t := 1) (rises (r := 361) (i := 7) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7 a8

theorem c292 : E m 2 5 7 → W m 361 3 5 → ¬ W m 361 2 7 → False :=
  fun a0 a1 a2 => G1 361 2 5 7 lt57 lt79 a0 a1 a2

theorem c293 : E m 3 4 5 → ¬ W m 361 3 5 → False :=
  fun a0 a1 => G1 361 3 4 5 lt45 lt59 a0 (f21 h) a1

theorem c294 : E m 0 4 5 → ¬ W m 432 1 4 → False :=
  fun a0 a1 => G2 432 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c295 : E m 0 4 5 → ¬ W m 432 1 5 → False :=
  fun a0 a1 => G3 432 0 4 5 lt45 lt59 a0 a1 rfl

theorem c296 : E m 0 4 6 → W m 432 1 4 → False :=
  fun a0 a1 => G1 432 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c297 : E m 0 5 6 → W m 432 1 5 → False :=
  fun a0 a1 => G1 432 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c298 : ¬ W m 432 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b10 (t := 0) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c299 : ¬ W m 432 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b9 (t := 0) (drops (r := 432) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c300 : W m 432 1 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 => b0 (t := 0) (rises (r := 432) (i := 6) (b := 4) (by decide) (by decide) bitZero a0) a1 a2

theorem c301 : E m 1 4 5 → ¬ W m 432 2 4 → W m 432 1 4 → W m 432 1 5 → False :=
  fun a0 a1 a2 a3 => G2 432 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c302 : E m 1 5 6 → W m 432 2 5 → ¬ W m 432 1 6 → False :=
  fun a0 a1 a2 => G1 432 1 5 6 lt56 lt69 a0 a1 a2

theorem c303 : E m 1 5 6 → ¬ W m 432 2 6 → W m 432 1 5 → False :=
  fun a0 a1 a2 => G3 432 1 5 6 lt56 lt69 a0 a1 a2

theorem c304 : W m 432 1 4 → ¬ W m 432 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b10 (t := 1) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c305 : ¬ W m 432 1 4 → W m 432 2 4 → False :=
  fun a0 a1 => b22 (t := 1) (rises (r := 432) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c306 : W m 432 1 5 → ¬ W m 432 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b9 (t := 1) (drops (r := 432) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c307 : ¬ W m 432 1 5 → W m 432 2 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b3 (t := 1) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c308 : E m 2 4 5 → W m 432 3 4 → ¬ W m 432 2 4 → False :=
  fun a0 a1 a2 => G0 432 2 4 5 lt45 lt59 a0 a1 a2

theorem c309 : E m 2 4 5 → ¬ W m 432 3 4 → W m 432 2 4 → W m 432 2 5 → False :=
  fun a0 a1 a2 a3 => G2 432 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c310 : E m 2 4 5 → ¬ W m 432 3 5 → W m 432 2 4 → False :=
  fun a0 a1 a2 => G3 432 2 4 5 lt45 lt59 a0 a1 a2

theorem c311 : W m 432 2 4 → ¬ W m 432 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b10 (t := 2) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c312 : ¬ W m 432 2 4 → W m 432 3 4 → False :=
  fun a0 a1 => b22 (t := 2) (rises (r := 432) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c313 : ¬ W m 432 2 5 → W m 432 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b3 (t := 2) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c314 : W m 432 2 6 → ¬ W m 432 3 6 → False :=
  fun a0 a1 => b23 (t := 2) (drops (r := 432) (i := 6) (b := 6) (by decide) (by decide) a0 a1)

theorem c315 : E m 3 4 5 → W m 432 3 4 → W m 432 3 5 → False :=
  fun a0 a1 a2 => G2 432 3 4 5 lt45 lt59 a0 (f22 h) a1 a2

theorem c316 : E m 3 4 5 → ¬ W m 432 3 4 → ¬ W m 432 3 5 → False :=
  fun a0 a1 a2 => G5 432 3 4 5 lt45 lt59 a0 (f23 h) a1 a2

theorem c317 : E m 3 4 6 → W m 432 3 4 → W m 432 3 6 → False :=
  fun a0 a1 a2 => G2 432 3 4 6 lt46 lt69 a0 (f22 h) a1 a2

theorem c318 : W m 432 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b10 (t := 3) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 (f22 h)) a1 a2

theorem c319 : ¬ W m 432 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b3 (t := 3) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 (f23 h)) a1

theorem c320 : E m 0 2 3 → W m 353 1 3 → False :=
  fun a0 a1 => G5 353 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c321 : E m 0 4 7 → W m 353 1 4 → False :=
  fun a0 a1 => G0 353 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c322 : E m 0 4 7 → W m 353 1 7 → False :=
  fun a0 a1 => G5 353 0 4 7 lt47 lt79 a0 a1 bitZero bitZero

theorem c323 : E m 1 3 4 → W m 353 2 4 → ¬ W m 353 1 3 → ¬ W m 353 1 4 → False :=
  fun a0 a1 a2 a3 => G5 353 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c324 : E m 1 3 7 → W m 353 2 7 → ¬ W m 353 1 3 → ¬ W m 353 1 7 → False :=
  fun a0 a1 a2 a3 => G5 353 1 3 7 lt37 lt79 a0 a1 a2 a3

theorem c325 : E m 1 5 7 → W m 353 2 5 → ¬ W m 353 1 7 → False :=
  fun a0 a1 a2 => G1 353 1 5 7 lt57 lt79 a0 a1 a2

theorem c326 : E m 2 4 5 → W m 353 3 5 → ¬ W m 353 2 4 → ¬ W m 353 2 5 → False :=
  fun a0 a1 a2 a3 => G5 353 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c327 : E m 2 6 7 → W m 353 3 6 → ¬ W m 353 2 7 → False :=
  fun a0 a1 a2 => G1 353 2 6 7 lt67 lt79 a0 a1 a2

theorem c328 : E m 3 5 6 → ¬ W m 353 3 5 → False :=
  fun a0 a1 => G0 353 3 5 6 lt56 lt69 a0 (f24 h) a1

theorem c329 : E m 3 5 6 → ¬ W m 353 3 6 → False :=
  fun a0 a1 => G1 353 3 5 6 lt56 lt69 a0 (f24 h) a1

theorem c330 : E m 0 4 5 → ¬ W m 400 1 5 → False :=
  fun a0 a1 => G3 400 0 4 5 lt45 lt59 a0 a1 rfl

theorem c331 : ¬ W m 400 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b10 (t := 0) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c332 : E m 1 4 5 → ¬ W m 400 2 5 → W m 400 1 4 → False :=
  fun a0 a1 a2 => G3 400 1 4 5 lt45 lt59 a0 a1 a2

theorem c333 : E m 1 4 5 → ¬ W m 400 2 5 → W m 400 1 5 → False :=
  fun a0 a1 a2 => G4 400 1 4 5 lt45 lt59 a0 a1 a2

theorem c334 : E m 1 4 6 → ¬ W m 400 2 6 → W m 400 1 4 → False :=
  fun a0 a1 a2 => G3 400 1 4 6 lt46 lt69 a0 a1 a2

theorem c335 : W m 400 1 4 → ¬ W m 400 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b10 (t := 1) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c336 : W m 400 1 5 → ¬ W m 400 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b9 (t := 1) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c337 : E m 2 4 5 → ¬ W m 400 3 5 → W m 400 2 4 → False :=
  fun a0 a1 a2 => G3 400 2 4 5 lt45 lt59 a0 a1 a2

theorem c338 : E m 2 4 5 → ¬ W m 400 3 5 → W m 400 2 5 → False :=
  fun a0 a1 a2 => G4 400 2 4 5 lt45 lt59 a0 a1 a2

theorem c339 : E m 2 4 6 → ¬ W m 400 3 4 → W m 400 2 4 → W m 400 2 6 → False :=
  fun a0 a1 a2 a3 => G2 400 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c340 : W m 400 2 4 → ¬ W m 400 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b10 (t := 2) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c341 : W m 400 2 5 → ¬ W m 400 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b9 (t := 2) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c342 : E m 3 4 5 → W m 400 3 4 → False :=
  fun a0 a1 => G3 400 3 4 5 lt45 lt59 a0 (f25 h) a1

theorem c343 : W m 400 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b9 (t := 3) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 (f25 h)) a1

theorem c344 : E m 0 3 4 → W m 481 1 4 → False :=
  fun a0 a1 => G5 481 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c345 : ¬ W m 481 1 4 → W m 481 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b20 (t := 1) (rises (r := 481) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c346 : E m 2 2 3 → W m 481 3 2 → ¬ W m 481 2 3 → False :=
  fun a0 a1 a2 => G1 481 2 2 3 lt23 lt39 a0 a1 a2

theorem c347 : W m 481 2 3 → ¬ W m 481 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b18 (t := 2) (drops (r := 481) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c348 : ¬ W m 481 2 4 → W m 481 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b20 (t := 2) (rises (r := 481) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c349 : E m 3 2 4 → ¬ W m 481 3 2 → ¬ W m 481 3 4 → False :=
  fun a0 a1 a2 => G5 481 3 2 4 lt24 lt49 a0 (f26 h) a1 a2

theorem c350 : W m 481 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b18 (t := 3) (drops (r := 481) (i := 3) (b := 4) (by decide) (by decide) a0 (f27 h)) a1

theorem c351 : E m 0 2 3 → ¬ W m 484 1 3 → False :=
  fun a0 a1 => G3 484 0 2 3 lt23 lt39 a0 a1 rfl

theorem c352 : E m 0 3 4 → W m 484 1 4 → False :=
  fun a0 a1 => G5 484 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c353 : ¬ W m 484 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b24 (t := 0) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c354 : W m 484 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b25 (t := 0) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c355 : E m 1 2 3 → ¬ W m 484 2 3 → W m 484 1 2 → False :=
  fun a0 a1 a2 => G3 484 1 2 3 lt23 lt39 a0 a1 a2

theorem c356 : W m 484 1 2 → ¬ W m 484 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b24 (t := 1) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c357 : W m 484 1 3 → ¬ W m 484 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b18 (t := 1) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c358 : ¬ W m 484 1 4 → W m 484 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b25 (t := 1) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c359 : E m 2 2 3 → ¬ W m 484 3 3 → W m 484 2 2 → False :=
  fun a0 a1 a2 => G3 484 2 2 3 lt23 lt39 a0 a1 a2

theorem c360 : W m 484 2 3 → ¬ W m 484 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b18 (t := 2) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c361 : ¬ W m 484 2 4 → W m 484 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b25 (t := 2) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c362 : W m 484 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b18 (t := 3) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 (f28 h)) a1

theorem c363 : ¬ W m 484 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b25 (t := 3) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 (f29 h)) a1 a2

theorem c364 : E m 0 4 7 → W m 376 1 4 → False :=
  fun a0 a1 => G1 376 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c365 : E m 0 5 7 → W m 376 1 5 → False :=
  fun a0 a1 => G1 376 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c366 : E m 0 6 7 → W m 376 1 6 → False :=
  fun a0 a1 => G1 376 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c367 : W m 376 1 7 → ¬ E m 0 3 7 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 a3 a4 => b14 (t := 0) (rises (r := 376) (i := 7) (b := 3) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c368 : E m 1 4 5 → W m 376 2 4 → ¬ W m 376 1 4 → False :=
  fun a0 a1 a2 => G0 376 1 4 5 lt45 lt59 a0 a1 a2

theorem c369 : E m 1 4 5 → W m 376 2 4 → ¬ W m 376 1 5 → False :=
  fun a0 a1 a2 => G1 376 1 4 5 lt45 lt59 a0 a1 a2

theorem c370 : E m 1 4 6 → W m 376 2 4 → ¬ W m 376 1 4 → False :=
  fun a0 a1 a2 => G0 376 1 4 6 lt46 lt69 a0 a1 a2

theorem c371 : E m 1 4 6 → W m 376 2 4 → ¬ W m 376 1 6 → False :=
  fun a0 a1 a2 => G1 376 1 4 6 lt46 lt69 a0 a1 a2

theorem c372 : E m 1 4 7 → W m 376 2 4 → ¬ W m 376 1 7 → False :=
  fun a0 a1 a2 => G1 376 1 4 7 lt47 lt79 a0 a1 a2

theorem c373 : E m 1 5 6 → W m 376 2 5 → ¬ W m 376 1 5 → False :=
  fun a0 a1 a2 => G0 376 1 5 6 lt56 lt69 a0 a1 a2

theorem c374 : E m 1 5 6 → W m 376 2 5 → ¬ W m 376 1 6 → False :=
  fun a0 a1 a2 => G1 376 1 5 6 lt56 lt69 a0 a1 a2

theorem c375 : E m 1 5 7 → W m 376 2 5 → ¬ W m 376 1 7 → False :=
  fun a0 a1 a2 => G1 376 1 5 7 lt57 lt79 a0 a1 a2

theorem c376 : E m 1 6 7 → W m 376 2 6 → ¬ W m 376 1 7 → False :=
  fun a0 a1 a2 => G1 376 1 6 7 lt67 lt79 a0 a1 a2

theorem c377 : ¬ W m 376 1 4 → W m 376 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b13 (t := 1) (rises (r := 376) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c378 : ¬ W m 376 1 5 → W m 376 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 => b15 (t := 1) (rises (r := 376) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c379 : ¬ W m 376 1 6 → W m 376 2 6 → ¬ E m 1 3 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b16 (t := 1) (rises (r := 376) (i := 6) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c380 : E m 2 4 5 → W m 376 3 4 → ¬ W m 376 2 4 → False :=
  fun a0 a1 a2 => G0 376 2 4 5 lt45 lt59 a0 a1 a2

theorem c381 : E m 2 4 5 → W m 376 3 4 → ¬ W m 376 2 5 → False :=
  fun a0 a1 a2 => G1 376 2 4 5 lt45 lt59 a0 a1 a2

theorem c382 : E m 2 4 6 → W m 376 3 4 → ¬ W m 376 2 4 → False :=
  fun a0 a1 a2 => G0 376 2 4 6 lt46 lt69 a0 a1 a2

theorem c383 : E m 2 5 6 → W m 376 3 5 → ¬ W m 376 2 5 → False :=
  fun a0 a1 a2 => G0 376 2 5 6 lt56 lt69 a0 a1 a2

theorem c384 : E m 2 5 6 → W m 376 3 5 → ¬ W m 376 2 6 → False :=
  fun a0 a1 a2 => G1 376 2 5 6 lt56 lt69 a0 a1 a2

theorem c385 : ¬ W m 376 2 4 → W m 376 3 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b13 (t := 2) (rises (r := 376) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c386 : ¬ W m 376 2 5 → W m 376 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b15 (t := 2) (rises (r := 376) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c387 : E m 3 4 5 → ¬ W m 376 3 4 → False :=
  fun a0 a1 => G0 376 3 4 5 lt45 lt59 a0 (f30 h) a1

theorem c388 : E m 3 4 5 → ¬ W m 376 3 5 → False :=
  fun a0 a1 => G1 376 3 4 5 lt45 lt59 a0 (f30 h) a1

theorem c389 : E m 3 4 6 → ¬ W m 376 3 4 → False :=
  fun a0 a1 => G0 376 3 4 6 lt46 lt69 a0 (f30 h) a1

theorem c390 : E m 3 4 7 → ¬ W m 376 3 4 → False :=
  fun a0 a1 => G0 376 3 4 7 lt47 lt79 a0 (f30 h) a1

theorem c391 : ¬ W m 376 3 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b13 (t := 3) (rises (r := 376) (i := 4) (b := 3) (by decide) (by decide) a0 (f30 h)) a1

theorem c392 : E m 0 4 5 → W m 365 1 4 → False :=
  fun a0 a1 => G0 365 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c393 : E m 0 4 6 → W m 365 1 4 → False :=
  fun a0 a1 => G0 365 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c394 : E m 0 4 7 → W m 365 1 7 → False :=
  fun a0 a1 => G5 365 0 4 7 lt47 lt79 a0 a1 bitZero bitZero

theorem c395 : E m 0 5 7 → W m 365 1 5 → False :=
  fun a0 a1 => G1 365 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c396 : E m 0 6 7 → W m 365 1 6 → False :=
  fun a0 a1 => G1 365 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c397 : E m 1 3 4 → W m 365 2 3 → ¬ W m 365 1 4 → False :=
  fun a0 a1 a2 => G1 365 1 3 4 lt34 lt49 a0 a1 a2

theorem c398 : E m 1 4 5 → W m 365 2 5 → ¬ W m 365 1 4 → ¬ W m 365 1 5 → False :=
  fun a0 a1 a2 a3 => G5 365 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c399 : E m 1 4 6 → W m 365 2 4 → ¬ W m 365 1 4 → False :=
  fun a0 a1 a2 => G0 365 1 4 6 lt46 lt69 a0 a1 a2

theorem c400 : E m 1 4 6 → W m 365 2 6 → ¬ W m 365 1 4 → ¬ W m 365 1 6 → False :=
  fun a0 a1 a2 a3 => G5 365 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c401 : E m 1 4 7 → W m 365 2 4 → ¬ W m 365 1 4 → False :=
  fun a0 a1 a2 => G0 365 1 4 7 lt47 lt79 a0 a1 a2

theorem c402 : E m 1 5 7 → W m 365 2 5 → ¬ W m 365 1 7 → False :=
  fun a0 a1 a2 => G1 365 1 5 7 lt57 lt79 a0 a1 a2

theorem c403 : E m 2 3 5 → W m 365 3 3 → ¬ W m 365 2 5 → False :=
  fun a0 a1 a2 => G1 365 2 3 5 lt35 lt59 a0 a1 a2

theorem c404 : E m 2 3 6 → W m 365 3 3 → ¬ W m 365 2 3 → False :=
  fun a0 a1 a2 => G0 365 2 3 6 lt36 lt69 a0 a1 a2

theorem c405 : E m 2 3 6 → W m 365 3 3 → ¬ W m 365 2 6 → False :=
  fun a0 a1 a2 => G1 365 2 3 6 lt36 lt69 a0 a1 a2

theorem c406 : E m 2 3 7 → W m 365 3 3 → ¬ W m 365 2 3 → False :=
  fun a0 a1 a2 => G0 365 2 3 7 lt37 lt79 a0 a1 a2

theorem c407 : E m 2 4 5 → W m 365 3 4 → ¬ W m 365 2 4 → False :=
  fun a0 a1 a2 => G0 365 2 4 5 lt45 lt59 a0 a1 a2

theorem c408 : E m 2 5 6 → W m 365 3 5 → ¬ W m 365 2 5 → False :=
  fun a0 a1 a2 => G0 365 2 5 6 lt56 lt69 a0 a1 a2

theorem c409 : E m 3 3 4 → ¬ W m 365 3 3 → False :=
  fun a0 a1 => G0 365 3 3 4 lt34 lt49 a0 (f31 h) a1

theorem c410 : E m 3 3 4 → ¬ W m 365 3 4 → False :=
  fun a0 a1 => G1 365 3 3 4 lt34 lt49 a0 (f31 h) a1

theorem c411 : E m 3 4 5 → ¬ W m 365 3 5 → False :=
  fun a0 a1 => G1 365 3 4 5 lt45 lt59 a0 (f32 h) a1

theorem c412 : E m 0 1 3 → W m 373 1 3 → False :=
  fun a0 a1 => G5 373 0 1 3 lt13 lt39 a0 a1 bitZero bitZero

theorem c413 : E m 0 4 7 → W m 373 1 4 → False :=
  fun a0 a1 => G1 373 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c414 : E m 0 6 7 → W m 373 1 6 → False :=
  fun a0 a1 => G1 373 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c415 : E m 1 3 4 → W m 373 2 4 → ¬ W m 373 1 3 → ¬ W m 373 1 4 → False :=
  fun a0 a1 a2 a3 => G5 373 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c416 : E m 1 3 6 → W m 373 2 6 → ¬ W m 373 1 3 → ¬ W m 373 1 6 → False :=
  fun a0 a1 a2 a3 => G5 373 1 3 6 lt36 lt69 a0 a1 a2 a3

theorem c417 : E m 2 4 6 → W m 373 3 4 → ¬ W m 373 2 4 → False :=
  fun a0 a1 a2 => G0 373 2 4 6 lt46 lt69 a0 a1 a2

theorem c418 : E m 2 5 6 → W m 373 3 5 → ¬ W m 373 2 6 → False :=
  fun a0 a1 a2 => G1 373 2 5 6 lt56 lt69 a0 a1 a2

theorem c419 : E m 3 4 5 → ¬ W m 373 3 4 → False :=
  fun a0 a1 => G0 373 3 4 5 lt45 lt59 a0 (f33 h) a1

theorem c420 : E m 3 4 5 → ¬ W m 373 3 5 → False :=
  fun a0 a1 => G1 373 3 4 5 lt45 lt59 a0 (f33 h) a1

theorem c421 : E m 0 4 5 → ¬ W m 380 1 4 → False :=
  fun a0 a1 => G2 380 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c422 : E m 0 4 7 → W m 380 1 4 → False :=
  fun a0 a1 => G1 380 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c423 : E m 0 5 7 → W m 380 1 5 → False :=
  fun a0 a1 => G1 380 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c424 : E m 0 6 7 → W m 380 1 6 → False :=
  fun a0 a1 => G1 380 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c425 : ¬ W m 380 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b5 (t := 0) (drops (r := 380) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c426 : E m 1 2 4 → ¬ W m 380 2 4 → W m 380 1 2 → False :=
  fun a0 a1 a2 => G3 380 1 2 4 lt24 lt49 a0 a1 a2

theorem c427 : E m 1 4 5 → W m 380 2 4 → ¬ W m 380 1 4 → False :=
  fun a0 a1 a2 => G0 380 1 4 5 lt45 lt59 a0 a1 a2

theorem c428 : E m 1 4 5 → W m 380 2 4 → ¬ W m 380 1 5 → False :=
  fun a0 a1 a2 => G1 380 1 4 5 lt45 lt59 a0 a1 a2

theorem c429 : E m 1 4 6 → W m 380 2 4 → ¬ W m 380 1 4 → False :=
  fun a0 a1 a2 => G0 380 1 4 6 lt46 lt69 a0 a1 a2

theorem c430 : E m 1 4 6 → W m 380 2 4 → ¬ W m 380 1 6 → False :=
  fun a0 a1 a2 => G1 380 1 4 6 lt46 lt69 a0 a1 a2

theorem c431 : E m 1 4 6 → ¬ W m 380 2 4 → W m 380 1 4 → W m 380 1 6 → False :=
  fun a0 a1 a2 a3 => G2 380 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c432 : E m 1 5 6 → W m 380 2 5 → ¬ W m 380 1 6 → False :=
  fun a0 a1 a2 => G1 380 1 5 6 lt56 lt69 a0 a1 a2

theorem c433 : ¬ W m 380 1 2 → W m 380 2 2 → False :=
  fun a0 a1 => b26 (t := 1) (rises (r := 380) (i := 2) (b := 2) (by decide) (by decide) a0 a1)

theorem c434 : ¬ W m 380 1 5 → W m 380 2 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b27 (t := 1) (rises (r := 380) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c435 : E m 2 3 4 → W m 380 3 3 → ¬ W m 380 2 4 → False :=
  fun a0 a1 a2 => G1 380 2 3 4 lt34 lt49 a0 a1 a2

theorem c436 : E m 2 3 5 → W m 380 3 3 → ¬ W m 380 2 5 → False :=
  fun a0 a1 a2 => G1 380 2 3 5 lt35 lt59 a0 a1 a2

theorem c437 : ¬ W m 380 2 2 → W m 380 3 2 → False :=
  fun a0 a1 => b26 (t := 2) (rises (r := 380) (i := 2) (b := 2) (by decide) (by decide) a0 a1)

theorem c438 : ¬ W m 380 2 4 → W m 380 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b25 (t := 2) (rises (r := 380) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c439 : E m 3 2 3 → ¬ W m 380 3 2 → ¬ W m 380 3 3 → False :=
  fun a0 a1 a2 => G5 380 3 2 3 lt23 lt39 a0 (f34 h) a1 a2

theorem c440 : E m 3 3 4 → ¬ W m 380 3 4 → False :=
  fun a0 a1 => G1 380 3 3 4 lt34 lt49 a0 (f34 h) a1

theorem c441 : ¬ W m 380 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b28 (t := 3) (rises (r := 380) (i := 3) (b := 2) (by decide) (by decide) a0 (f34 h)) a1

theorem c442 : E m 0 1 4 → W m 493 1 4 → False :=
  fun a0 a1 => G5 493 0 1 4 lt14 lt49 a0 a1 bitZero bitZero

theorem c443 : W m 493 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b20 (t := 0) (rises (r := 493) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c444 : ¬ W m 493 1 4 → W m 493 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b20 (t := 1) (rises (r := 493) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c445 : E m 2 3 4 → W m 493 3 3 → ¬ W m 493 2 4 → False :=
  fun a0 a1 a2 => G1 493 2 3 4 lt34 lt49 a0 a1 a2

theorem c446 : ¬ W m 493 2 4 → W m 493 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b20 (t := 2) (rises (r := 493) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c447 : E m 3 2 3 → ¬ W m 493 3 3 → False :=
  fun a0 a1 => G1 493 3 2 3 lt23 lt39 a0 (f35 h) a1

theorem c448 : E m 3 2 4 → ¬ W m 493 3 4 → False :=
  fun a0 a1 => G1 493 3 2 4 lt24 lt49 a0 (f35 h) a1

theorem c449 : E m 0 4 7 → W m 338 1 4 → False :=
  fun a0 a1 => G1 338 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c450 : E m 0 5 6 → W m 338 1 5 → False :=
  fun a0 a1 => G0 338 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c451 : E m 1 4 5 → W m 338 2 5 → ¬ W m 338 1 4 → ¬ W m 338 1 5 → False :=
  fun a0 a1 a2 a3 => G5 338 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c452 : E m 2 5 6 → W m 338 3 5 → ¬ W m 338 2 5 → False :=
  fun a0 a1 a2 => G0 338 2 5 6 lt56 lt69 a0 a1 a2

theorem c453 : E m 2 5 7 → W m 338 3 5 → ¬ W m 338 2 5 → False :=
  fun a0 a1 a2 => G0 338 2 5 7 lt57 lt79 a0 a1 a2

theorem c454 : ¬ W m 338 3 5 → ¬ E m 3 1 5 → ¬ E m 3 2 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b29 (t := 3) (rises (r := 338) (i := 5) (b := 1) (by decide) (by decide) a0 (f36 h)) a1 a2 a3 a4

theorem c455 : E m 0 4 7 → W m 356 1 4 → False :=
  fun a0 a1 => G0 356 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c456 : E m 0 4 7 → W m 356 1 7 → False :=
  fun a0 a1 => G5 356 0 4 7 lt47 lt79 a0 a1 bitZero bitZero

theorem c457 : W m 356 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b28 (t := 0) (rises (r := 356) (i := 3) (b := 2) (by decide) (by decide) bitZero a0) a1

theorem c458 : E m 1 3 4 → W m 356 2 4 → ¬ W m 356 1 3 → ¬ W m 356 1 4 → False :=
  fun a0 a1 a2 a3 => G5 356 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c459 : E m 1 3 7 → W m 356 2 7 → ¬ W m 356 1 3 → ¬ W m 356 1 7 → False :=
  fun a0 a1 a2 a3 => G5 356 1 3 7 lt37 lt79 a0 a1 a2 a3

theorem c460 : E m 1 5 7 → W m 356 2 5 → ¬ W m 356 1 7 → False :=
  fun a0 a1 a2 => G1 356 1 5 7 lt57 lt79 a0 a1 a2

theorem c461 : E m 2 4 5 → W m 356 3 5 → ¬ W m 356 2 4 → ¬ W m 356 2 5 → False :=
  fun a0 a1 a2 a3 => G5 356 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c462 : E m 2 6 7 → W m 356 3 6 → ¬ W m 356 2 7 → False :=
  fun a0 a1 a2 => G1 356 2 6 7 lt67 lt79 a0 a1 a2

theorem c463 : E m 3 5 6 → ¬ W m 356 3 5 → False :=
  fun a0 a1 => G0 356 3 5 6 lt56 lt69 a0 (f37 h) a1

theorem c464 : E m 3 5 6 → ¬ W m 356 3 6 → False :=
  fun a0 a1 => G1 356 3 5 6 lt56 lt69 a0 (f37 h) a1

theorem c465 : W m 336 1 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b3 (t := 0) (rises (r := 336) (i := 5) (b := 4) (by decide) (by decide) bitZero a0) a1

theorem c466 : W m 336 1 7 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 a3 => b1 (t := 0) (rises (r := 336) (i := 7) (b := 4) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c467 : E m 1 5 7 → W m 336 2 7 → ¬ W m 336 1 5 → ¬ W m 336 1 7 → False :=
  fun a0 a1 a2 a3 => G5 336 1 5 7 lt57 lt79 a0 a1 a2 a3

theorem c468 : ¬ W m 336 1 5 → W m 336 2 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b3 (t := 1) (rises (r := 336) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c469 : ¬ W m 336 1 7 → W m 336 2 7 → ¬ E m 1 4 7 → ¬ E m 1 5 7 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 a3 a4 => b1 (t := 1) (rises (r := 336) (i := 7) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c470 : E m 2 5 7 → W m 336 3 7 → ¬ W m 336 2 5 → ¬ W m 336 2 7 → False :=
  fun a0 a1 a2 a3 => G5 336 2 5 7 lt57 lt79 a0 a1 a2 a3

theorem c471 : E m 2 6 7 → W m 336 3 6 → ¬ W m 336 2 7 → False :=
  fun a0 a1 a2 => G1 336 2 6 7 lt67 lt79 a0 a1 a2

theorem c472 : E m 3 6 7 → ¬ W m 336 3 7 → False :=
  fun a0 a1 => G1 336 3 6 7 lt67 lt79 a0 (f38 h) a1

theorem c473 : ¬ W m 336 3 6 → ¬ E m 3 4 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 a2 => b0 (t := 3) (rises (r := 336) (i := 6) (b := 4) (by decide) (by decide) a0 (f38 h)) a1 a2

theorem c474 : ¬ W m 402 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b10 (t := 0) (drops (r := 402) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c475 : E m 1 3 4 → ¬ W m 402 2 4 → W m 402 1 4 → False :=
  fun a0 a1 a2 => G4 402 1 3 4 lt34 lt49 a0 a1 a2

theorem c476 : W m 402 2 4 → ¬ W m 402 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b10 (t := 2) (drops (r := 402) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c477 : W m 402 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b10 (t := 3) (drops (r := 402) (i := 4) (b := 6) (by decide) (by decide) a0 (f39 h)) a1 a2

theorem c478 : E m 0 3 4 → W m 357 1 4 → False :=
  fun a0 a1 => G5 357 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c479 : E m 1 4 7 → W m 357 2 4 → ¬ W m 357 1 4 → False :=
  fun a0 a1 a2 => G0 357 1 4 7 lt47 lt79 a0 a1 a2

theorem c480 : E m 2 4 6 → W m 357 3 4 → ¬ W m 357 2 4 → False :=
  fun a0 a1 a2 => G0 357 2 4 6 lt46 lt69 a0 a1 a2

theorem c481 : E m 3 4 5 → ¬ W m 357 3 4 → False :=
  fun a0 a1 => G0 357 3 4 5 lt45 lt59 a0 (f40 h) a1

theorem c482 : E m 0 2 3 → W m 370 1 3 → False :=
  fun a0 a1 => G5 370 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c483 : E m 0 4 7 → W m 370 1 4 → False :=
  fun a0 a1 => G1 370 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c484 : E m 0 6 7 → W m 370 1 6 → False :=
  fun a0 a1 => G1 370 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c485 : W m 370 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b30 (t := 0) (rises (r := 370) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c486 : E m 1 3 4 → W m 370 2 4 → ¬ W m 370 1 3 → ¬ W m 370 1 4 → False :=
  fun a0 a1 a2 a3 => G5 370 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c487 : E m 1 3 6 → W m 370 2 6 → ¬ W m 370 1 3 → ¬ W m 370 1 6 → False :=
  fun a0 a1 a2 a3 => G5 370 1 3 6 lt36 lt69 a0 a1 a2 a3

theorem c488 : E m 2 4 6 → W m 370 3 4 → ¬ W m 370 2 4 → False :=
  fun a0 a1 a2 => G0 370 2 4 6 lt46 lt69 a0 a1 a2

theorem c489 : E m 2 5 6 → W m 370 3 5 → ¬ W m 370 2 6 → False :=
  fun a0 a1 a2 => G1 370 2 5 6 lt56 lt69 a0 a1 a2

theorem c490 : E m 3 4 5 → ¬ W m 370 3 4 → False :=
  fun a0 a1 => G0 370 3 4 5 lt45 lt59 a0 (f41 h) a1

theorem c491 : E m 3 4 5 → ¬ W m 370 3 5 → False :=
  fun a0 a1 => G1 370 3 4 5 lt45 lt59 a0 (f41 h) a1

theorem c492 : E m 0 5 7 → W m 372 1 5 → False :=
  fun a0 a1 => G1 372 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c493 : W m 372 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b28 (t := 0) (rises (r := 372) (i := 3) (b := 2) (by decide) (by decide) bitZero a0) a1

theorem c494 : E m 1 3 5 → W m 372 2 5 → ¬ W m 372 1 3 → ¬ W m 372 1 5 → False :=
  fun a0 a1 a2 a3 => G5 372 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c495 : E m 2 5 6 → W m 372 3 5 → ¬ W m 372 2 5 → False :=
  fun a0 a1 a2 => G0 372 2 5 6 lt56 lt69 a0 a1 a2

theorem c496 : E m 3 4 5 → ¬ W m 372 3 5 → False :=
  fun a0 a1 => G1 372 3 4 5 lt45 lt59 a0 (f42 h) a1

theorem c497 : W m 466 1 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b29 (t := 0) (rises (r := 466) (i := 5) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c498 : ¬ W m 466 1 5 → W m 466 2 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b29 (t := 1) (rises (r := 466) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c499 : ¬ W m 466 2 5 → W m 466 3 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b29 (t := 2) (rises (r := 466) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c500 : E m 3 4 5 → ¬ W m 466 3 5 → False :=
  fun a0 a1 => G1 466 3 4 5 lt45 lt59 a0 (f43 h) a1

theorem c501 : E m 0 2 3 → W m 435 1 3 → False :=
  fun a0 a1 => G5 435 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c502 : E m 0 4 6 → W m 435 1 4 → False :=
  fun a0 a1 => G1 435 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c503 : W m 435 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b31 (t := 0) (rises (r := 435) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c504 : W m 435 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b32 (t := 0) (rises (r := 435) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c505 : W m 435 1 6 → ¬ E m 0 0 6 → ¬ E m 0 1 6 → ¬ E m 0 2 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b33 (t := 0) (rises (r := 435) (i := 6) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5 a6

theorem c506 : E m 1 2 4 → W m 435 2 4 → ¬ W m 435 1 2 → ¬ W m 435 1 4 → False :=
  fun a0 a1 a2 a3 => G5 435 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c507 : E m 1 3 4 → W m 435 2 4 → ¬ W m 435 1 3 → ¬ W m 435 1 4 → False :=
  fun a0 a1 a2 a3 => G5 435 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c508 : E m 1 4 6 → W m 435 2 4 → ¬ W m 435 1 6 → False :=
  fun a0 a1 a2 => G1 435 1 4 6 lt46 lt69 a0 a1 a2

theorem c509 : E m 2 4 5 → W m 435 3 4 → ¬ W m 435 2 4 → False :=
  fun a0 a1 a2 => G0 435 2 4 5 lt45 lt59 a0 a1 a2

theorem c510 : E m 2 4 6 → W m 435 3 4 → ¬ W m 435 2 4 → False :=
  fun a0 a1 a2 => G0 435 2 4 6 lt46 lt69 a0 a1 a2

theorem c511 : E m 3 3 4 → ¬ W m 435 3 4 → False :=
  fun a0 a1 => G1 435 3 3 4 lt34 lt49 a0 (f44 h) a1

theorem c512 : E m 0 3 4 → W m 492 1 3 → False :=
  fun a0 a1 => G1 492 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c513 : E m 0 3 4 → ¬ W m 492 1 4 → False :=
  fun a0 a1 => G3 492 0 3 4 lt34 lt49 a0 a1 rfl

theorem c514 : ¬ W m 492 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b24 (t := 0) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c515 : ¬ W m 492 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b18 (t := 0) (drops (r := 492) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c516 : W m 492 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b25 (t := 0) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c517 : E m 1 3 4 → ¬ W m 492 2 4 → W m 492 1 3 → False :=
  fun a0 a1 a2 => G3 492 1 3 4 lt34 lt49 a0 a1 a2

theorem c518 : W m 492 1 2 → ¬ W m 492 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b24 (t := 1) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c519 : ¬ W m 492 1 3 → W m 492 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b28 (t := 1) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c520 : W m 492 1 4 → ¬ W m 492 2 4 → False :=
  fun a0 a1 => b34 (t := 1) (drops (r := 492) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c521 : ¬ W m 492 1 4 → W m 492 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b25 (t := 1) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c522 : E m 2 3 4 → W m 492 3 3 → ¬ W m 492 2 4 → False :=
  fun a0 a1 a2 => G1 492 2 3 4 lt34 lt49 a0 a1 a2

theorem c523 : W m 492 2 2 → ¬ W m 492 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b24 (t := 2) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c524 : ¬ W m 492 2 3 → W m 492 3 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b28 (t := 2) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c525 : W m 492 2 4 → ¬ W m 492 3 4 → False :=
  fun a0 a1 => b34 (t := 2) (drops (r := 492) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c526 : ¬ W m 492 2 4 → W m 492 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b25 (t := 2) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c527 : E m 3 2 4 → W m 492 3 2 → W m 492 3 4 → False :=
  fun a0 a1 a2 => G2 492 3 2 4 lt24 lt49 a0 (f45 h) a1 a2

theorem c528 : E m 3 3 4 → ¬ W m 492 3 4 → False :=
  fun a0 a1 => G1 492 3 3 4 lt34 lt49 a0 (f46 h) a1

theorem c529 : ¬ W m 492 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b28 (t := 3) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 (f46 h)) a1

theorem c530 : E m 0 5 6 → ¬ W m 96 1 5 → False :=
  fun a0 a1 => G2 96 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c531 : W m 96 1 5 → ¬ W m 96 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → ¬ E m 1 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b35 (t := 1) (drops (r := 96) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c532 : W m 96 2 5 → ¬ W m 96 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → ¬ E m 2 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b35 (t := 2) (drops (r := 96) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c533 : E m 3 5 6 → W m 96 3 5 → False :=
  fun a0 a1 => G3 96 3 5 6 lt56 lt69 a0 (f47 h) a1

theorem c534 : E m 0 1 3 → W m 485 1 3 → False :=
  fun a0 a1 => G5 485 0 1 3 lt13 lt39 a0 a1 bitZero bitZero

theorem c535 : E m 0 3 4 → W m 485 1 4 → False :=
  fun a0 a1 => G5 485 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c536 : W m 485 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b20 (t := 0) (rises (r := 485) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c537 : E m 1 3 4 → W m 485 2 4 → ¬ W m 485 1 3 → ¬ W m 485 1 4 → False :=
  fun a0 a1 a2 a3 => G5 485 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c538 : ¬ W m 485 1 4 → W m 485 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b20 (t := 1) (rises (r := 485) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c539 : ¬ W m 485 2 4 → W m 485 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b20 (t := 2) (rises (r := 485) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c540 : E m 3 3 4 → ¬ W m 485 3 4 → False :=
  fun a0 a1 => G1 485 3 3 4 lt34 lt49 a0 (f48 h) a1

theorem c541 : E m 0 1 5 → W m 465 1 5 → False :=
  fun a0 a1 => G5 465 0 1 5 lt15 lt59 a0 a1 bitZero bitZero

theorem c542 : ¬ W m 465 1 5 → W m 465 2 5 → ¬ E m 1 0 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b8 (t := 1) (rises (r := 465) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c543 : ¬ W m 465 2 5 → W m 465 3 5 → ¬ E m 2 0 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b8 (t := 2) (rises (r := 465) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c544 : E m 3 4 5 → ¬ W m 465 3 5 → False :=
  fun a0 a1 => G1 465 3 4 5 lt45 lt59 a0 (f49 h) a1

theorem c545 : E m 0 4 7 → ¬ W m 16 1 7 → False :=
  fun a0 a1 => G3 16 0 4 7 lt47 lt79 a0 a1 rfl

theorem c546 : W m 16 1 7 → ¬ W m 16 2 7 → ¬ E m 1 7 8 → False :=
  fun a0 a1 a2 => b36 (t := 1) (drops (r := 16) (i := 7) (b := 8) (by decide) (by decide) a0 a1) a2

theorem c547 : E m 2 5 7 → ¬ W m 16 3 7 → W m 16 2 7 → False :=
  fun a0 a1 a2 => G4 16 2 5 7 lt57 lt79 a0 a1 a2

theorem c548 : E m 3 6 7 → W m 16 3 7 → False :=
  fun a0 a1 => G4 16 3 6 7 lt67 lt79 a0 (f50 h) a1

theorem c549 : E m 0 6 7 → W m 352 1 6 → False :=
  fun a0 a1 => G1 352 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c550 : W m 352 1 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 => b37 (t := 0) (rises (r := 352) (i := 7) (b := 5) (by decide) (by decide) bitZero a0) a1 a2

theorem c551 : E m 1 6 7 → W m 352 2 6 → ¬ W m 352 1 7 → False :=
  fun a0 a1 a2 => G1 352 1 6 7 lt67 lt79 a0 a1 a2

theorem c552 : ¬ W m 352 1 6 → W m 352 2 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b38 (t := 1) (rises (r := 352) (i := 6) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c553 : ¬ W m 352 1 7 → W m 352 2 7 → ¬ E m 1 5 7 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 a3 => b37 (t := 1) (rises (r := 352) (i := 7) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c554 : E m 2 6 7 → W m 352 3 6 → ¬ W m 352 2 7 → False :=
  fun a0 a1 a2 => G1 352 2 6 7 lt67 lt79 a0 a1 a2

theorem c555 : ¬ W m 352 2 6 → W m 352 3 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b38 (t := 2) (rises (r := 352) (i := 6) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c556 : ¬ W m 352 2 7 → W m 352 3 7 → ¬ E m 2 5 7 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 a3 => b37 (t := 2) (rises (r := 352) (i := 7) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c557 : E m 3 6 7 → ¬ W m 352 3 7 → False :=
  fun a0 a1 => G1 352 3 6 7 lt67 lt79 a0 (f51 h) a1

theorem c558 : ¬ W m 352 3 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b38 (t := 3) (rises (r := 352) (i := 6) (b := 5) (by decide) (by decide) a0 (f51 h)) a1

theorem c559 : E m 0 1 2 → W m 489 1 2 → False :=
  fun a0 a1 => G5 489 0 1 2 lt12 lt29 a0 a1 bitZero bitZero

theorem c560 : E m 0 2 4 → W m 489 1 4 → False :=
  fun a0 a1 => G5 489 0 2 4 lt24 lt49 a0 a1 bitZero bitZero

theorem c561 : W m 489 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b20 (t := 0) (rises (r := 489) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c562 : E m 1 2 4 → W m 489 2 4 → ¬ W m 489 1 2 → ¬ W m 489 1 4 → False :=
  fun a0 a1 a2 a3 => G5 489 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c563 : ¬ W m 489 1 4 → W m 489 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b20 (t := 1) (rises (r := 489) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c564 : ¬ W m 489 2 4 → W m 489 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b20 (t := 2) (rises (r := 489) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c565 : E m 3 3 4 → ¬ W m 489 3 4 → False :=
  fun a0 a1 => G1 489 3 3 4 lt34 lt49 a0 (f52 h) a1

theorem c566 : E m 0 4 6 → ¬ W m 80 1 4 → False :=
  fun a0 a1 => G2 80 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c567 : E m 0 4 7 → ¬ W m 80 1 7 → False :=
  fun a0 a1 => G3 80 0 4 7 lt47 lt79 a0 a1 rfl

theorem c568 : E m 0 5 6 → ¬ W m 80 1 6 → False :=
  fun a0 a1 => G4 80 0 5 6 lt56 lt69 a0 a1 rfl

theorem c569 : E m 0 6 7 → ¬ W m 80 1 7 → False :=
  fun a0 a1 => G3 80 0 6 7 lt67 lt79 a0 a1 rfl

theorem c570 : ¬ W m 80 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → ¬ E m 0 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b6 (t := 0) (drops (r := 80) (i := 4) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c571 : E m 1 4 7 → ¬ W m 80 2 4 → W m 80 1 4 → W m 80 1 7 → False :=
  fun a0 a1 a2 a3 => G2 80 1 4 7 lt47 lt79 a0 a1 a2 a3

theorem c572 : E m 1 6 7 → ¬ W m 80 2 6 → W m 80 1 6 → W m 80 1 7 → False :=
  fun a0 a1 a2 a3 => G2 80 1 6 7 lt67 lt79 a0 a1 a2 a3

theorem c573 : W m 80 1 4 → ¬ W m 80 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b6 (t := 1) (drops (r := 80) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c574 : E m 2 4 5 → ¬ W m 80 3 5 → W m 80 2 4 → False :=
  fun a0 a1 a2 => G3 80 2 4 5 lt45 lt59 a0 a1 a2

theorem c575 : W m 80 2 6 → ¬ W m 80 3 6 → ¬ E m 2 6 7 → ¬ E m 2 6 8 → False :=
  fun a0 a1 a2 a3 => b39 (t := 2) (drops (r := 80) (i := 6) (b := 8) (by decide) (by decide) a0 a1) a2 a3

theorem c576 : E m 3 5 6 → W m 80 3 5 → False :=
  fun a0 a1 => G3 80 3 5 6 lt56 lt69 a0 (f53 h) a1

theorem c577 : E m 3 5 6 → W m 80 3 6 → False :=
  fun a0 a1 => G4 80 3 5 6 lt56 lt69 a0 (f53 h) a1

theorem c578 : E m 0 4 5 → ¬ W m 368 1 4 → False :=
  fun a0 a1 => G2 368 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c579 : E m 0 4 5 → ¬ W m 368 1 5 → False :=
  fun a0 a1 => G3 368 0 4 5 lt45 lt59 a0 a1 rfl

theorem c580 : E m 0 4 6 → ¬ W m 368 1 4 → False :=
  fun a0 a1 => G2 368 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c581 : E m 0 4 6 → ¬ W m 368 1 6 → False :=
  fun a0 a1 => G3 368 0 4 6 lt46 lt69 a0 a1 rfl

theorem c582 : E m 0 4 7 → W m 368 1 4 → False :=
  fun a0 a1 => G1 368 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c583 : E m 0 4 7 → ¬ W m 368 1 7 → False :=
  fun a0 a1 => G3 368 0 4 7 lt47 lt79 a0 a1 rfl

theorem c584 : E m 0 5 6 → ¬ W m 368 1 5 → False :=
  fun a0 a1 => G2 368 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c585 : E m 0 5 6 → ¬ W m 368 1 6 → False :=
  fun a0 a1 => G3 368 0 5 6 lt56 lt69 a0 a1 rfl

theorem c586 : E m 0 5 7 → W m 368 1 5 → False :=
  fun a0 a1 => G1 368 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c587 : E m 0 5 7 → ¬ W m 368 1 7 → False :=
  fun a0 a1 => G3 368 0 5 7 lt57 lt79 a0 a1 rfl

theorem c588 : E m 0 6 7 → W m 368 1 6 → False :=
  fun a0 a1 => G1 368 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c589 : E m 0 6 7 → ¬ W m 368 1 7 → False :=
  fun a0 a1 => G3 368 0 6 7 lt67 lt79 a0 a1 rfl

theorem c590 : ¬ W m 368 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b2 (t := 0) (drops (r := 368) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c591 : ¬ W m 368 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b4 (t := 0) (drops (r := 368) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c592 : ¬ W m 368 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b5 (t := 0) (drops (r := 368) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c593 : W m 368 1 7 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 a3 => b1 (t := 0) (rises (r := 368) (i := 7) (b := 4) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c594 : E m 1 4 5 → ¬ W m 368 2 4 → W m 368 1 4 → W m 368 1 5 → False :=
  fun a0 a1 a2 a3 => G2 368 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c595 : E m 1 4 5 → ¬ W m 368 2 5 → W m 368 1 4 → False :=
  fun a0 a1 a2 => G3 368 1 4 5 lt45 lt59 a0 a1 a2

theorem c596 : E m 1 4 6 → W m 368 2 4 → ¬ W m 368 1 6 → False :=
  fun a0 a1 a2 => G1 368 1 4 6 lt46 lt69 a0 a1 a2

theorem c597 : E m 1 4 6 → ¬ W m 368 2 4 → W m 368 1 4 → W m 368 1 6 → False :=
  fun a0 a1 a2 a3 => G2 368 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c598 : E m 1 4 6 → ¬ W m 368 2 6 → W m 368 1 4 → False :=
  fun a0 a1 a2 => G3 368 1 4 6 lt46 lt69 a0 a1 a2

theorem c599 : E m 1 4 7 → W m 368 2 4 → ¬ W m 368 1 7 → False :=
  fun a0 a1 a2 => G1 368 1 4 7 lt47 lt79 a0 a1 a2

theorem c600 : E m 1 5 6 → W m 368 2 5 → ¬ W m 368 1 6 → False :=
  fun a0 a1 a2 => G1 368 1 5 6 lt56 lt69 a0 a1 a2

theorem c601 : E m 1 5 6 → ¬ W m 368 2 5 → W m 368 1 5 → W m 368 1 6 → False :=
  fun a0 a1 a2 a3 => G2 368 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c602 : E m 1 5 6 → ¬ W m 368 2 6 → W m 368 1 5 → False :=
  fun a0 a1 a2 => G3 368 1 5 6 lt56 lt69 a0 a1 a2

theorem c603 : E m 1 5 7 → W m 368 2 5 → ¬ W m 368 1 7 → False :=
  fun a0 a1 a2 => G1 368 1 5 7 lt57 lt79 a0 a1 a2

theorem c604 : E m 1 6 7 → W m 368 2 6 → ¬ W m 368 1 7 → False :=
  fun a0 a1 a2 => G1 368 1 6 7 lt67 lt79 a0 a1 a2

theorem c605 : E m 1 6 7 → ¬ W m 368 2 7 → W m 368 1 6 → False :=
  fun a0 a1 a2 => G3 368 1 6 7 lt67 lt79 a0 a1 a2

theorem c606 : W m 368 1 4 → ¬ W m 368 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b2 (t := 1) (drops (r := 368) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c607 : ¬ W m 368 1 4 → W m 368 2 4 → False :=
  fun a0 a1 => b22 (t := 1) (rises (r := 368) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c608 : W m 368 1 5 → ¬ W m 368 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → False :=
  fun a0 a1 a2 a3 => b4 (t := 1) (drops (r := 368) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c609 : ¬ W m 368 1 5 → W m 368 2 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b3 (t := 1) (rises (r := 368) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c610 : W m 368 1 6 → ¬ W m 368 2 6 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 => b5 (t := 1) (drops (r := 368) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c611 : ¬ W m 368 1 6 → W m 368 2 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 => b0 (t := 1) (rises (r := 368) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c612 : W m 368 1 7 → ¬ W m 368 2 7 → False :=
  fun a0 a1 => b17 (t := 1) (drops (r := 368) (i := 7) (b := 7) (by decide) (by decide) a0 a1)

theorem c613 : ¬ W m 368 1 7 → W m 368 2 7 → ¬ E m 1 4 7 → ¬ E m 1 5 7 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 a3 a4 => b1 (t := 1) (rises (r := 368) (i := 7) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c614 : E m 2 4 5 → ¬ W m 368 3 4 → W m 368 2 4 → W m 368 2 5 → False :=
  fun a0 a1 a2 a3 => G2 368 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c615 : E m 2 4 5 → ¬ W m 368 3 5 → W m 368 2 4 → False :=
  fun a0 a1 a2 => G3 368 2 4 5 lt45 lt59 a0 a1 a2

theorem c616 : E m 2 4 5 → W m 368 3 5 → ¬ W m 368 2 4 → ¬ W m 368 2 5 → False :=
  fun a0 a1 a2 a3 => G5 368 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c617 : E m 2 4 6 → W m 368 3 4 → ¬ W m 368 2 6 → False :=
  fun a0 a1 a2 => G1 368 2 4 6 lt46 lt69 a0 a1 a2

theorem c618 : E m 2 4 6 → ¬ W m 368 3 4 → W m 368 2 4 → W m 368 2 6 → False :=
  fun a0 a1 a2 a3 => G2 368 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c619 : E m 2 4 6 → W m 368 3 6 → ¬ W m 368 2 4 → ¬ W m 368 2 6 → False :=
  fun a0 a1 a2 a3 => G5 368 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c620 : E m 2 4 7 → ¬ W m 368 3 4 → W m 368 2 4 → W m 368 2 7 → False :=
  fun a0 a1 a2 a3 => G2 368 2 4 7 lt47 lt79 a0 a1 a2 a3

theorem c621 : E m 2 5 6 → W m 368 3 5 → ¬ W m 368 2 5 → False :=
  fun a0 a1 a2 => G0 368 2 5 6 lt56 lt69 a0 a1 a2

theorem c622 : E m 2 5 6 → W m 368 3 5 → ¬ W m 368 2 6 → False :=
  fun a0 a1 a2 => G1 368 2 5 6 lt56 lt69 a0 a1 a2

theorem c623 : E m 2 5 6 → ¬ W m 368 3 5 → W m 368 2 5 → W m 368 2 6 → False :=
  fun a0 a1 a2 a3 => G2 368 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c624 : E m 2 5 6 → W m 368 3 6 → ¬ W m 368 2 5 → ¬ W m 368 2 6 → False :=
  fun a0 a1 a2 a3 => G5 368 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c625 : E m 2 5 7 → W m 368 3 5 → ¬ W m 368 2 7 → False :=
  fun a0 a1 a2 => G1 368 2 5 7 lt57 lt79 a0 a1 a2

theorem c626 : E m 2 6 7 → W m 368 3 6 → ¬ W m 368 2 7 → False :=
  fun a0 a1 a2 => G1 368 2 6 7 lt67 lt79 a0 a1 a2

theorem c627 : W m 368 2 4 → ¬ W m 368 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b2 (t := 2) (drops (r := 368) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c628 : ¬ W m 368 2 4 → W m 368 3 4 → False :=
  fun a0 a1 => b22 (t := 2) (rises (r := 368) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c629 : W m 368 2 5 → ¬ W m 368 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → False :=
  fun a0 a1 a2 a3 => b4 (t := 2) (drops (r := 368) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c630 : ¬ W m 368 2 5 → W m 368 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b3 (t := 2) (rises (r := 368) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c631 : ¬ W m 368 2 6 → W m 368 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 => b0 (t := 2) (rises (r := 368) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c632 : W m 368 2 7 → ¬ W m 368 3 7 → False :=
  fun a0 a1 => b17 (t := 2) (drops (r := 368) (i := 7) (b := 7) (by decide) (by decide) a0 a1)

theorem c633 : E m 3 4 5 → W m 368 3 4 → W m 368 3 5 → False :=
  fun a0 a1 a2 => G2 368 3 4 5 lt45 lt59 a0 (f54 h) a1 a2

theorem c634 : E m 3 4 5 → ¬ W m 368 3 4 → ¬ W m 368 3 5 → False :=
  fun a0 a1 a2 => G5 368 3 4 5 lt45 lt59 a0 (f55 h) a1 a2

theorem c635 : E m 3 4 6 → W m 368 3 4 → W m 368 3 6 → False :=
  fun a0 a1 a2 => G2 368 3 4 6 lt46 lt69 a0 (f54 h) a1 a2

theorem c636 : E m 3 4 7 → W m 368 3 4 → W m 368 3 7 → False :=
  fun a0 a1 a2 => G2 368 3 4 7 lt47 lt79 a0 (f54 h) a1 a2

theorem c637 : E m 3 5 6 → ¬ W m 368 3 5 → False :=
  fun a0 a1 => G0 368 3 5 6 lt56 lt69 a0 (f55 h) a1

theorem c638 : E m 3 5 6 → ¬ W m 368 3 6 → False :=
  fun a0 a1 => G1 368 3 5 6 lt56 lt69 a0 (f55 h) a1

theorem c639 : E m 3 6 7 → ¬ W m 368 3 6 → False :=
  fun a0 a1 => G0 368 3 6 7 lt67 lt79 a0 (f56 h) a1

theorem c640 : E m 3 6 7 → ¬ W m 368 3 7 → False :=
  fun a0 a1 => G1 368 3 6 7 lt67 lt79 a0 (f56 h) a1

theorem c641 : W m 368 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → ¬ E m 3 4 7 → False :=
  fun a0 a1 a2 a3 => b2 (t := 3) (drops (r := 368) (i := 4) (b := 7) (by decide) (by decide) a0 (f54 h)) a1 a2 a3

theorem c642 : ¬ W m 368 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b3 (t := 3) (rises (r := 368) (i := 5) (b := 4) (by decide) (by decide) a0 (f55 h)) a1

theorem c643 : ¬ W m 368 3 6 → ¬ E m 3 4 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 a2 => b0 (t := 3) (rises (r := 368) (i := 6) (b := 4) (by decide) (by decide) a0 (f56 h)) a1 a2

theorem c644 : W m 368 3 4 → W m 368 3 5 → W m 368 3 6 → W m 368 3 7 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c633 h · a0 a1)
    have u1 := (c635 h · a0 a2)
    have u2 := (c636 h · a0 a3)
    exact c641 h a0 u0 u1 u2

theorem c645 : W m 368 2 4 → W m 368 2 5 → W m 368 2 6 → W m 368 2 7 → ¬ W m 368 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c614 h · a4 a0 a1)
    have u1 := (c618 h · a4 a0 a2)
    have u2 := (c620 h · a4 a0 a3)
    exact c627 h a0 a4 u0 u1 u2

theorem c646 : ¬ E m 2 3 4 → W m 96 2 5 → ¬ W m 338 2 5 → ¬ W m 337 2 5 → W m 488 2 3 → ¬ W m 380 2 4 → W m 400 2 5 → ¬ W m 382 2 4 → ¬ E m 2 4 5 → ¬ E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := yes (c274 h a4 · a0)
    have u1 := yes (c276 h u0 ·)
    have u2 := (c97 h u1 ·)
    have u3 := yes (c440 h u1 ·)
    have u4 := yes (c438 h a5 u3 · a0)
    have u5 := (c68 h u4 ·)
    have u6 := (c224 h u4 · a7)
    have u7 := (c228 h · u6)
    have u8 := yes (c229 h u6 ·)
    have u9 := (c95 h u8 ·)
    have u10 := yes (c454 h · u9 u7 u2 a9)
    have u11 := (c452 h · u10 a2)
    have u12 := (c453 h · u10 a2)
    have u13 := yes (c341 h a6 · u11)
    have u14 := yes (c343 h u13 ·)
    have u15 := yes (c176 h u14 ·)
    have u16 := (c533 h u14 ·)
    have u17 := yes (c532 h a1 u16 u11 u12 ·)
    have u18 := (c84 h · u17)
    have u19 := (c86 h · u17)
    have u20 := (c90 h · u17)
    exact c174 h a3 u15 u18 u19 u5 u20 a8

theorem c647 : W m 96 2 5 → ¬ W m 338 2 5 → ¬ E m 3 4 5 → ¬ W m 337 2 5 → W m 488 2 3 → ¬ W m 380 2 4 → W m 400 2 5 → ¬ W m 382 2 4 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := yes (c646 h · a0 a1 a3 a4 a5 a6 a7 a8 a2)
    have u1 := (c225 h u0 · a7)
    have u2 := (c435 h u0 · a5)
    have u3 := (c227 h · u1)
    exact c441 h u2 u3

theorem c648 : E m 0 4 7 → ¬ W m 402 2 4 → ¬ W m 432 2 4 → ¬ E m 2 4 5 → ¬ E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c214 h · a4)
    have u1 := (c213 h · u0 a3)
    have u2 := (c11 h · a0)
    have u3 := (c14 h · a0)
    have u4 := (c15 h · a0)
    have u5 := (c169 h a0 ·)
    have u6 := (c215 h a0 ·)
    have u7 := (c422 h a0 ·)
    have u8 := (c449 h a0 ·)
    have u9 := yes (c271 h · u2)
    have u10 := yes (c211 h · u3)
    have u11 := yes (c298 h · u3 u4)
    have u12 := yes (c331 h · u3 u4)
    have u13 := yes (c474 h · u3 u4)
    have u14 := yes (c212 h u10 u1 ·)
    have u15 := (c475 h · a1 u13)
    have u16 := (c57 h u14 ·)
    have u17 := (c58 h u14 ·)
    have u18 := (c59 h u14 ·)
    have u19 := (c218 h u14 · u6)
    have u20 := (c301 h u14 a2 u11 ·)
    have u21 := yes (c332 h u14 · u12)
    have u22 := (c427 h u14 · u7)
    have u23 := yes (c272 h u9 · u15)
    have u24 := yes (c299 h u20 ·)
    have u25 := (c170 h u24 ·)
    have u26 := (c450 h u24 ·)
    have u27 := yes (c530 h u24 ·)
    have u28 := (c172 h u14 · u5 u25)
    have u29 := (c451 h u14 · u8 u26)
    have u30 := yes (c531 h u27 · u16 u17 u18)
    exact c647 h u30 u29 a4 u28 u23 u22 u21 u19 a3

theorem c649 : ¬ W m 360 2 3 → W m 360 1 3 → ¬ E m 1 3 5 → ¬ E m 1 3 4 → W m 360 1 7 → W m 360 1 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c246 h · a0 a1 a5)
    have u1 := (c247 h · a0 a1 a4)
    exact c252 h a1 a0 a3 a2 u0 u1

theorem c650 : ¬ E m 0 6 7 → W m 368 1 7 → ¬ E m 0 4 7 → ¬ W m 432 2 4 → ¬ E m 2 4 5 → W m 368 2 5 → ¬ W m 360 3 4 → ¬ E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := yes (c244 h · a0)
    have u1 := yes (c593 h a1 a2 · a0)
    have u2 := (c20 h · u1)
    have u3 := (c21 h · u1)
    have u4 := (c22 h · u1)
    have u5 := (c31 h · u1)
    have u6 := (c238 h u1 ·)
    have u7 := yes (c239 h u1 ·)
    have u8 := (c395 h u1 ·)
    have u9 := (c586 h u1 ·)
    have u10 := yes (c299 h · u4)
    have u11 := yes (c609 h u9 a5 ·)
    have u12 := (c45 h · u11)
    have u13 := (c55 h · u11)
    have u14 := (c301 h u11 a3 · u10)
    have u15 := yes (c298 h u14 u3 ·)
    have u16 := (c10 h · u15)
    have u17 := (c26 h · u15)
    have u18 := (c235 h u15 ·)
    have u19 := (c393 h u15 ·)
    have u20 := yes (c271 h · u16)
    have u21 := yes (c242 h · u16 u2 u17 u5)
    have u22 := (c248 h u11 · u18 u6)
    have u23 := (c398 h u11 · u19 u8)
    have u24 := yes (c272 h u20 · u12)
    have u25 := yes (c649 h · u21 u13 u12 u7 u0)
    have u26 := (c256 h · a6 u25)
    have u27 := yes (c274 h u24 · u26)
    have u28 := yes (c276 h u27 ·)
    have u29 := (c97 h u28 ·)
    have u30 := yes (c409 h u28 ·)
    have u31 := yes (c268 h · u29 a7)
    have u32 := (c403 h · u30 u23)
    exact c261 h u22 u31 u32 a4

theorem c651 : E m 3 3 4 → ¬ W m 365 2 6 → ¬ W m 360 2 6 → ¬ E m 2 4 6 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c97 h a0 ·)
    have u1 := (c98 h a0 ·)
    have u2 := yes (c409 h a0 ·)
    have u3 := yes (c268 h · u0 a4)
    have u4 := (c405 h · u2 a1)
    have u5 := (c258 h · u3 a2)
    have u6 := (c262 h a2 · u4 a3 u5)
    have u7 := (c266 h · u6)
    exact c269 h u6 u1 a5 u7

theorem c652 : E m 0 6 7 → ¬ W m 464 2 4 → ¬ E m 2 4 6 → W m 368 2 5 → W m 368 2 6 → ¬ W m 360 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c27 h · a0)
    have u1 := (c30 h · a0)
    have u2 := (c32 h · a0)
    have u3 := (c33 h · a0)
    have u4 := (c240 h a0 ·)
    have u5 := yes (c241 h a0 ·)
    have u6 := (c396 h a0 ·)
    have u7 := (c588 h a0 ·)
    have u8 := yes (c243 h · u1 u3)
    have u9 := (c600 h · a3 u7)
    have u10 := yes (c611 h u7 a4 · u9)
    have u11 := (c46 h · u10)
    have u12 := (c49 h · u10)
    have u13 := (c61 h · u10)
    have u14 := (c212 h · a1 u12)
    have u15 := yes (c211 h u14 ·)
    have u16 := (c9 h · u15)
    have u17 := (c19 h · u15)
    have u18 := (c234 h u15 ·)
    have u19 := (c392 h u15 ·)
    have u20 := yes (c271 h · u16)
    have u21 := yes (c242 h · u16 u17 u0 u2)
    have u22 := (c249 h u10 · u18 u4)
    have u23 := (c400 h u10 · u19 u6)
    have u24 := yes (c272 h u20 · u11)
    have u25 := (c651 h · u23 u22 a2 a6 a7)
    have u26 := (c276 h · u25)
    have u27 := yes (c274 h u24 u26 ·)
    have u28 := (c256 h u27 a5 ·)
    have u29 := (c245 h · u28 u21 u8)
    have u30 := (c247 h · u28 u21 u5)
    exact c252 h u21 u28 u11 u29 u13 u30

theorem c653 : ¬ E m 2 4 5 → ¬ E m 2 4 6 → W m 368 2 5 → W m 368 2 6 → W m 368 2 7 → ¬ W m 360 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c477 h · a6 a7)
    have u1 := (c318 h · a6 a7)
    have u2 := (c214 h · a6)
    have u3 := (c311 h · u1 a0 a1)
    have u4 := (c213 h · u2 a0)
    have u5 := (c476 h · u0 a0 a1)
    have u6 := (c648 h · u5 u3 a0 a6)
    have u7 := (c652 h · u4 a1 a2 a3 a5 a6 a7)
    have u8 := (c650 h u7 · u6 u3 a0 a2 a5 a6)
    have u9 := (c604 h · a3 u8)
    have u10 := (c603 h · a2 u8)
    have u11 := yes (c613 h u8 a4 · u10 u9)
    have u12 := (c50 h · u11)
    have u13 := (c51 h · u11)
    have u14 := (c212 h · u4 u12)
    have u15 := (c304 h · u3 u12 u13)
    have u16 := yes (c211 h u14 ·)
    exact c294 h u16 u15

theorem c654 : E m 0 4 6 → E m 1 4 7 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c47 h · a1)
    have u1 := (c78 h · a2)
    have u2 := (c10 h · a0)
    have u3 := (c393 h a0 ·)
    have u4 := yes (c271 h · u2)
    have u5 := (c401 h a1 · u3)
    have u6 := yes (c272 h u4 · u0)
    have u7 := (c407 h a2 · u5)
    have u8 := yes (c274 h u6 · u1)
    have u9 := (c410 h · u7)
    exact c276 h u8 u9

theorem c655 : W m 488 3 3 → E m 1 4 7 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c47 h · a1)
    have u1 := (c43 h · a1)
    have u2 := (c40 h · a1)
    have u3 := (c37 h · a1)
    have u4 := (c78 h · a2)
    have u5 := (c75 h · a2)
    have u6 := (c72 h · a2)
    have u7 := (c69 h · a2)
    have u8 := yes (c275 h · a0)
    have u9 := yes (c276 h a0 ·)
    have u10 := yes (c273 h · u8)
    have u11 := yes (c528 h u9 ·)
    have u12 := yes (c565 h u9 ·)
    have u13 := (c270 h · u10)
    have u14 := yes (c526 h · u11 u5 u4)
    have u15 := yes (c564 h · u12 u7 u6 u5 u4)
    have u16 := yes (c521 h · u14 u1 u0)
    have u17 := yes (c563 h · u15 u3 u2 u1 u0)
    have u18 := yes (c516 h u16 · u13)
    exact c560 h u18 u17

theorem c656 : ¬ W m 368 1 7 → ¬ E m 0 6 7 → ¬ E m 0 5 7 → E m 2 4 5 → W m 368 2 5 → W m 368 2 6 → W m 368 2 7 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c78 h · a3)
    have u1 := (c75 h · a3)
    have u2 := (c72 h · a3)
    have u3 := (c69 h · a3)
    have u4 := (c583 h · a0)
    have u5 := (c604 h · a5 a0)
    have u6 := (c603 h · a4 a0)
    have u7 := yes (c613 h a0 a6 · u6 u5)
    have u8 := (c37 h · u7)
    have u9 := (c40 h · u7)
    have u10 := (c43 h · u7)
    have u11 := (c47 h · u7)
    have u12 := (c655 h · u7 a3)
    have u13 := (c274 h · u12 u0)
    have u14 := (c272 h · u13 u11)
    have u15 := yes (c271 h u14 ·)
    have u16 := (c1 h u15 ·)
    have u17 := (c535 h u15 ·)
    have u18 := (c367 h · u16 u4 a2 a1)
    have u19 := (c538 h u17 · u8 u9 u10 u11)
    have u20 := (c372 h u7 · u18)
    have u21 := (c539 h u19 · u3 u2 u1 u0)
    have u22 := (c380 h a3 · u20)
    have u23 := (c540 h · u21)
    exact c391 h u22 u23

theorem c657 : ¬ E m 1 6 7 → ¬ E m 1 5 7 → ¬ W m 320 3 6 → W m 356 3 6 → W m 353 3 6 → W m 360 3 6 → W m 108 3 6 → ¬ W m 356 1 7 → ¬ W m 353 1 7 → ¬ W m 360 1 7 → ¬ W m 108 1 7 → ¬ W m 108 1 4 → W m 320 1 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    have u0 := yes (c231 h a12 · a0)
    have u1 := yes (c232 h u0 a2 ·)
    have u2 := yes (c137 h u1 a6 ·)
    have u3 := yes (c259 h u1 a5 ·)
    have u4 := yes (c327 h u1 a4 ·)
    have u5 := yes (c462 h u1 a3 ·)
    have u6 := (c134 h · u2 a11 a10)
    have u7 := yes (c255 h a9 u3 · u6 a1 a0)
    have u8 := yes (c324 h u7 u4 · a8)
    have u9 := yes (c459 h u7 u5 · a7)
    have u10 := (c320 h · u8)
    exact c457 h u9 u10

theorem c658 : E m 1 6 7 → ¬ W m 80 3 6 → W m 108 3 6 → ¬ W m 432 2 5 → W m 80 1 7 → ¬ W m 108 1 7 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c62 h · a0)
    have u1 := (c135 h a0 · a5)
    have u2 := (c306 h · a3 u0)
    have u3 := (c136 h · a2 u1)
    have u4 := (c138 h · a2 u1)
    have u5 := yes (c299 h u2 ·)
    have u6 := (c575 h · a1 u3 u4)
    have u7 := yes (c568 h u5 ·)
    exact c572 h a0 u6 u7 a4

theorem c659 : ¬ E m 0 6 7 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → E m 2 4 5 → W m 368 2 5 → W m 368 2 6 → W m 368 2 7 → ¬ W m 432 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := yes (c609 h · a4 a1)
    have u1 := (c586 h · u0)
    have u2 := yes (c230 h · a0)
    have u3 := yes (c656 h · a0 u1 a3 a4 a5 a6)
    have u4 := yes (c593 h u3 · u1 a0)
    have u5 := (c14 h · u4)
    have u6 := (c15 h · u4)
    have u7 := (c132 h u4 ·)
    have u8 := (c133 h u4 ·)
    have u9 := (c236 h u4 ·)
    have u10 := (c237 h u4 ·)
    have u11 := (c321 h u4 ·)
    have u12 := (c322 h u4 ·)
    have u13 := (c455 h u4 ·)
    have u14 := (c456 h u4 ·)
    have u15 := yes (c567 h u4 ·)
    have u16 := yes (c298 h · u5 u6)
    have u17 := yes (c331 h · u5 u6)
    have u18 := yes (c304 h u16 · a1 a2)
    have u19 := yes (c335 h u17 · a1 a2)
    have u20 := (c309 h a3 a7 u18 ·)
    have u21 := yes (c337 h a3 · u19)
    have u22 := yes (c343 h u21 ·)
    have u23 := (c105 h u22 ·)
    have u24 := yes (c139 h u22 ·)
    have u25 := yes (c265 h u22 ·)
    have u26 := yes (c266 h u22 ·)
    have u27 := yes (c328 h u22 ·)
    have u28 := yes (c329 h u22 ·)
    have u29 := yes (c463 h u22 ·)
    have u30 := yes (c464 h u22 ·)
    have u31 := (c577 h u22 ·)
    have u32 := (c233 h · u23)
    have u33 := (c658 h · u31 u24 u20 u15 u8)
    have u34 := yes (c657 h u33 · u32 u30 u28 u26 u24 u14 u12 u10 u8 u7 u2)
    have u35 := (c250 h u34 · u10)
    have u36 := (c325 h u34 · u12)
    have u37 := (c460 h u34 · u14)
    have u38 := yes (c257 h a3 u25 · u35)
    have u39 := yes (c326 h a3 u27 · u36)
    have u40 := yes (c461 h a3 u29 · u37)
    have u41 := yes (c253 h u9 u38 ·)
    have u42 := yes (c323 h u41 u39 · u11)
    have u43 := yes (c458 h u41 u40 · u13)
    have u44 := (c320 h · u42)
    exact c457 h u43 u44

theorem c660 : ¬ W m 368 1 6 → ¬ E m 1 4 6 → W m 368 2 5 → W m 368 2 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c600 h · a2 a0)
    exact c611 h a0 a3 a1 u0

theorem c661 : E m 0 5 7 → E m 1 4 5 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c191 h a0 ·)
    have u1 := (c365 h a0 ·)
    have u2 := (c194 h a1 · u0)
    have u3 := (c369 h a1 · u1)
    have u4 := (c200 h a2 · u2)
    have u5 := (c380 h a2 · u3)
    have u6 := (c205 h · u4)
    exact c391 h u5 u6

theorem c662 : E m 0 4 7 → E m 1 4 5 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c190 h a0 ·)
    have u1 := (c364 h a0 ·)
    have u2 := (c193 h a1 · u0)
    have u3 := (c368 h a1 · u1)
    have u4 := (c200 h a2 · u2)
    have u5 := (c380 h a2 · u3)
    have u6 := (c205 h · u4)
    exact c391 h u5 u6

theorem c663 : ¬ E m 0 6 7 → ¬ E m 1 4 6 → ¬ W m 432 3 4 → E m 2 4 5 → W m 368 2 5 → W m 368 2 6 → W m 368 2 7 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c659 h a0 · a1 a3 a4 a5 a6 a2)
    have u1 := (c661 h · u0 a3)
    have u2 := (c662 h · u0 a3)
    have u3 := yes (c656 h · a0 u1 a3 a4 a5 a6)
    exact c593 h u3 u2 u1 a0

theorem c664 : ¬ E m 1 4 6 → E m 2 4 5 → W m 368 2 5 → W m 368 2 6 → W m 368 2 7 → ¬ W m 432 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c660 h · a0 a2 a3)
    have u1 := (c588 h · u0)
    exact c663 h u1 a0 a5 a1 a2 a3 a4

theorem c665 : E m 0 4 7 → E m 1 4 6 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c190 h a0 ·)
    have u1 := (c364 h a0 ·)
    have u2 := (c195 h a1 · u0)
    have u3 := (c370 h a1 · u1)
    have u4 := (c200 h a2 · u2)
    have u5 := (c380 h a2 · u3)
    have u6 := (c205 h · u4)
    exact c391 h u5 u6

theorem c666 : ¬ E m 0 6 7 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → E m 2 4 5 → W m 368 2 5 → W m 368 2 6 → W m 368 2 7 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c656 h · a0 a2 a3 a4 a5 a6)
    exact c593 h u0 a1 a2 a0

theorem c667 : E m 2 4 5 → W m 368 2 5 → ¬ W m 432 3 4 → W m 368 2 6 → W m 368 2 7 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c664 h · a0 a1 a3 a4 a2)
    have u1 := (c49 h · u0)
    have u2 := yes (c609 h · a1 u1)
    have u3 := (c586 h · u2)
    have u4 := (c665 h · u0 a0)
    have u5 := yes (c666 h · u4 u3 a0 a1 a3 a4)
    have u6 := (c192 h u5 ·)
    have u7 := (c366 h u5 ·)
    have u8 := (c196 h u0 · u6)
    have u9 := (c371 h u0 · u7)
    have u10 := (c200 h a0 · u8)
    have u11 := (c380 h a0 · u9)
    have u12 := (c205 h · u10)
    exact c391 h u11 u12

theorem c668 : E m 0 6 7 → E m 2 4 6 → W m 368 2 5 → W m 368 2 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c23 h · a0)
    have u1 := (c24 h · a0)
    have u2 := (c25 h · a0)
    have u3 := (c27 h · a0)
    have u4 := (c29 h · a0)
    have u5 := (c30 h · a0)
    have u6 := (c366 h a0 ·)
    have u7 := (c588 h a0 ·)
    have u8 := (c505 h · u0 u1 u2 u3 u4 u5)
    have u9 := yes (c660 h u7 · a2 a3)
    have u10 := (c508 h u9 · u8)
    have u11 := (c371 h u9 · u6)
    have u12 := (c510 h a1 · u10)
    have u13 := (c382 h a1 · u11)
    have u14 := (c511 h · u12)
    exact c391 h u13 u14

theorem c669 : E m 1 4 6 → W m 368 1 6 → ¬ W m 464 2 4 → ¬ W m 368 2 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c49 h · a0)
    have u1 := (c597 h a0 a3 · a1)
    have u2 := (c212 h · a2 u0)
    have u3 := (c578 h · u1)
    exact c211 h u2 u3

theorem c670 : ¬ E m 1 4 5 → E m 2 4 6 → W m 432 2 5 → ¬ W m 464 2 4 → ¬ W m 368 2 4 → W m 368 2 5 → W m 368 2 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c668 h · a1 a5 a6)
    have u1 := yes (c592 h · u0)
    have u2 := (c669 h · u1 a3 a4)
    have u3 := yes (c230 h · u0)
    have u4 := (c92 h a1 ·)
    have u5 := yes (c609 h · a5 a0)
    have u6 := (c212 h · a3 a0)
    have u7 := yes (c307 h · a2 a0)
    have u8 := (c586 h · u5)
    have u9 := yes (c211 h u6 ·)
    have u10 := (c297 h · u7)
    have u11 := (c13 h u9 ·)
    have u12 := (c14 h u9 ·)
    have u13 := yes (c578 h u9 ·)
    have u14 := (c109 h · u11 u10)
    have u15 := (c300 h · u11 u10)
    have u16 := (c593 h · u12 u8 u0)
    have u17 := (c110 h · u12 u8 u0)
    have u18 := yes (c606 h u13 a4 a0 u2 ·)
    have u19 := (c302 h · a2 u15)
    have u20 := (c604 h · a6 u16)
    have u21 := (c111 h u18 · u17)
    have u22 := (c116 h u14 · u2 u19)
    have u23 := yes (c231 h u3 · u20)
    have u24 := (c118 h a1 · u21 u22)
    have u25 := yes (c232 h u23 · u4)
    have u26 := (c123 h · u24)
    exact c233 h u25 u26

theorem c671 : E m 0 4 5 → E m 1 4 5 → ¬ W m 368 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c578 h a0 ·)
    have u1 := yes (c579 h a0 ·)
    exact c594 h a1 a2 u0 u1

theorem c672 : E m 0 5 7 → E m 1 4 5 → E m 2 4 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c191 h a0 ·)
    have u1 := (c365 h a0 ·)
    have u2 := (c194 h a1 · u0)
    have u3 := (c369 h a1 · u1)
    have u4 := (c202 h a2 · u2)
    have u5 := (c382 h a2 · u3)
    have u6 := (c205 h · u4)
    exact c391 h u5 u6

theorem c673 : ¬ W m 368 1 5 → ¬ E m 0 5 7 → False :=
  by
    intro a0 a1
    have u0 := (c584 h · a0)
    exact c591 h a0 u0 a1

theorem c674 : E m 2 4 6 → W m 432 2 5 → W m 368 2 6 → ¬ W m 464 2 4 → ¬ W m 368 2 4 → W m 368 2 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c670 h · a0 a1 a3 a4 a5 a2)
    have u1 := (c671 h · u0 a4)
    have u2 := (c672 h · u0 a0)
    have u3 := yes (c673 h · u2)
    have u4 := (c594 h u0 a4 · u3)
    have u5 := (c580 h · u4)
    have u6 := yes (c590 h u4 u1 u5 ·)
    have u7 := (c190 h u6 ·)
    have u8 := (c364 h u6 ·)
    have u9 := (c193 h u0 · u7)
    have u10 := (c368 h u0 · u8)
    have u11 := (c202 h a0 · u9)
    have u12 := (c382 h a0 · u10)
    have u13 := (c205 h · u11)
    exact c391 h u12 u13

theorem c675 : W m 368 2 5 → W m 368 2 6 → W m 368 2 7 → ¬ W m 360 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → ¬ W m 368 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c319 h · a4)
    have u1 := (c318 h · a4 a5)
    have u2 := (c214 h · a4)
    have u3 := (c645 h · a0 a1 a2 a6)
    have u4 := (c667 h · a0 u1 a1 a2)
    have u5 := (c213 h · u2 u4)
    have u6 := yes (c313 h · u0 u4)
    have u7 := yes (c653 h u4 · a0 a1 a2 a3 a4 a5)
    exact c674 h u7 u6 a1 u5 u3 a0

theorem c676 : E m 1 4 6 → E m 0 4 5 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c9 h · a1)
    have u1 := (c2 h · a1)
    have u2 := (c4 h · a1)
    have u3 := (c7 h · a1)
    have u4 := (c443 h · u1 u2 u3 u0)
    have u5 := (c354 h · u3 u0)
    have u6 := (c392 h a1 ·)
    have u7 := (c78 h · a2)
    have u8 := (c75 h · a2)
    have u9 := (c72 h · a2)
    have u10 := (c69 h · a2)
    have u11 := (c36 h · a0)
    have u12 := (c39 h · a0)
    have u13 := (c42 h · a0)
    have u14 := (c46 h · a0)
    have u15 := (c399 h a0 · u6)
    have u16 := (c444 h u4 · u11 u12 u13 u14)
    have u17 := (c358 h u5 · u13 u14)
    have u18 := (c407 h a2 · u15)
    have u19 := (c446 h u16 · u10 u9 u8 u7)
    have u20 := (c361 h u17 · u8 u7)
    have u21 := (c410 h · u18)
    have u22 := (c448 h · u19)
    exact c363 h u20 u22 u21

theorem c677 : E m 0 4 5 → ¬ E m 1 4 5 → E m 2 4 5 → ¬ W m 368 2 5 → ¬ W m 432 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c294 h a0 ·)
    have u1 := yes (c295 h a0 ·)
    have u2 := yes (c579 h a0 ·)
    have u3 := (c676 h · a0 a2)
    have u4 := yes (c304 h u0 · a1 u3)
    have u5 := (c309 h a2 a4 u4 ·)
    have u6 := yes (c306 h u1 u5 ·)
    have u7 := (c601 h u6 a3 u2 ·)
    have u8 := yes (c592 h u7 ·)
    have u9 := (c192 h u8 ·)
    have u10 := (c366 h u8 ·)
    have u11 := (c197 h u6 · u9)
    have u12 := (c374 h u6 · u10)
    have u13 := (c201 h a2 · u11)
    have u14 := (c381 h a2 · u12)
    have u15 := (c205 h · u13)
    exact c391 h u14 u15

theorem c678 : ¬ E m 0 4 6 → ¬ E m 1 4 6 → ¬ W m 488 2 3 → ¬ E m 0 4 5 → ¬ E m 1 4 5 → W m 368 2 4 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c607 h · a5)
    have u1 := (c582 h · u0)
    have u2 := yes (c331 h · a3 a0)
    have u3 := yes (c207 h · a3 a0 u1)
    have u4 := yes (c335 h u2 · a4 a1)
    have u5 := yes (c337 h a6 · u4)
    have u6 := yes (c343 h u5 ·)
    have u7 := (c152 h u6 ·)
    have u8 := (c210 h u6 ·)
    have u9 := (c576 h u6 ·)
    have u10 := (c148 h a6 u7 ·)
    have u11 := (c209 h a6 u8 ·)
    have u12 := (c574 h a6 u9 ·)
    have u13 := yes (c208 h u3 u11 a4 a1 ·)
    have u14 := (c47 h · u13)
    have u15 := yes (c599 h u13 a5 ·)
    have u16 := (c272 h · a2 u14)
    have u17 := yes (c271 h u16 ·)
    have u18 := (c12 h u17 ·)
    have u19 := yes (c144 h · a3 a0 u1 u18)
    have u20 := yes (c570 h · a3 a0 u1 u18)
    have u21 := (c145 h u13 u10 u19 ·)
    have u22 := (c571 h u13 u12 u20 ·)
    have u23 := (c143 h · u21)
    have u24 := (c569 h · u22)
    exact c593 h u15 u1 u23 u24

theorem c679 : ¬ E m 1 4 6 → ¬ E m 3 3 4 → ¬ E m 0 4 5 → W m 368 2 4 → ¬ E m 2 5 6 → E m 2 4 5 → ¬ W m 368 2 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c391 h · a1)
    have u1 := yes (c381 h a5 u0 ·)
    have u2 := (c78 h · a5)
    have u3 := (c276 h · a1)
    have u4 := (c274 h · u3 u2)
    have u5 := yes (c607 h · a3)
    have u6 := (c595 h · a6 u5)
    have u7 := yes (c678 h · a0 u4 a2 u6 a3 a5)
    have u8 := (c10 h · u7)
    have u9 := (c28 h u7 ·)
    have u10 := yes (c566 h u7 ·)
    have u11 := yes (c581 h u7 ·)
    have u12 := (c654 h u7 · a5)
    have u13 := yes (c271 h · u8)
    have u14 := yes (c177 h · u9)
    have u15 := yes (c272 h u13 u4 ·)
    have u16 := (c34 h u15 ·)
    have u17 := (c48 h u15 ·)
    have u18 := yes (c378 h · u1 u16 u6)
    have u19 := yes (c573 h u10 · u6 a0 u12 u17)
    have u20 := (c365 h · u18)
    have u21 := yes (c574 h a5 · u19)
    have u22 := yes (c673 h · u20)
    have u23 := (c576 h · u21)
    have u24 := (c601 h · a6 u22 u11)
    have u25 := (c180 h · u23)
    have u26 := yes (c178 h u14 · u24)
    exact c179 h u26 u25 a4

theorem c680 : ¬ E m 3 3 4 → ¬ E m 0 4 5 → W m 368 2 4 → ¬ E m 2 5 6 → E m 2 4 5 → ¬ W m 368 2 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c78 h · a4)
    have u1 := (c75 h · a4)
    have u2 := (c276 h · a0)
    have u3 := (c362 h · a0)
    have u4 := (c274 h · u2 u0)
    have u5 := (c360 h · u3 u0)
    have u6 := yes (c679 h · a0 a1 a2 a3 a4 a5)
    have u7 := (c42 h · u6)
    have u8 := (c46 h · u6)
    have u9 := (c272 h · u4 u8)
    have u10 := (c357 h · u5 u8)
    have u11 := yes (c271 h u9 ·)
    have u12 := (c351 h · u10)
    have u13 := (c6 h · u11)
    have u14 := (c352 h u11 ·)
    have u15 := yes (c513 h u11 ·)
    have u16 := yes (c353 h · u12 u13)
    have u17 := yes (c514 h · u12 u13)
    have u18 := (c358 h u14 · u7 u8)
    have u19 := yes (c520 h u15 ·)
    have u20 := (c355 h · u5 u16)
    have u21 := yes (c356 h u16 · u20 u7)
    have u22 := yes (c518 h u17 · u20 u7)
    have u23 := (c361 h u18 · u1 u0)
    have u24 := yes (c525 h u19 ·)
    have u25 := (c359 h · u3 u21)
    have u26 := yes (c363 h u23 · a0)
    have u27 := yes (c523 h u22 · u25 u1)
    exact c527 h u26 u27 u24

theorem c681 : E m 1 4 6 → W m 489 2 4 → W m 485 2 4 → W m 492 2 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c36 h · a0)
    have u1 := (c39 h · a0)
    have u2 := (c42 h · a0)
    have u3 := (c46 h · a0)
    have u4 := yes (c538 h · a2 u0 u1 u2 u3)
    have u5 := yes (c563 h · a1 u0 u1 u2 u3)
    have u6 := yes (c521 h · a3 u2 u3)
    have u7 := (c535 h · u4)
    have u8 := (c560 h · u5)
    exact c516 h u6 u8 u7

theorem c682 : ¬ E m 0 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 6 → ¬ E m 0 4 5 → ¬ E m 1 4 5 → ¬ E m 0 4 7 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c331 h · a3 a0)
    have u1 := yes (c207 h · a3 a0 a5)
    have u2 := yes (c335 h u0 · a4 a2)
    have u3 := yes (c208 h u1 · a4 a2 a1)
    have u4 := yes (c337 h a6 · u2)
    have u5 := yes (c209 h a6 · u3)
    have u6 := yes (c343 h u4 ·)
    exact c210 h u6 u5

theorem c683 : ¬ E m 0 3 4 → ¬ E m 1 3 4 → ¬ E m 1 4 6 → W m 489 2 4 → W m 492 2 4 → W m 435 2 4 → ¬ E m 0 4 5 → ¬ E m 1 4 5 → ¬ E m 0 4 7 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c78 h · a9)
    have u1 := yes (c271 h · a0)
    have u2 := yes (c272 h u1 · a1)
    have u3 := yes (c274 h u2 · u0)
    have u4 := (c655 h u3 · a9)
    have u5 := yes (c682 h · u4 a2 a6 a7 a8 a9)
    have u6 := (c3 h · u5)
    have u7 := (c5 h · u5)
    have u8 := (c8 h · u5)
    have u9 := (c502 h u5 ·)
    have u10 := yes (c566 h u5 ·)
    have u11 := (c516 h · u8 a0)
    have u12 := (c561 h · u6 u7 u8 a0)
    have u13 := yes (c521 h u11 a4 · a1)
    have u14 := (c44 h u13 ·)
    have u15 := yes (c506 h u13 a5 · u9)
    have u16 := yes (c562 h u13 a3 · u12)
    have u17 := yes (c573 h u10 · a7 a2 u4 u14)
    have u18 := (c559 h · u16)
    have u19 := yes (c574 h a9 · u17)
    have u20 := yes (c503 h u15 · u18)
    have u21 := (c576 h · u19)
    have u22 := yes (c181 h u20 ·)
    have u23 := (c188 h · u21)
    have u24 := yes (c183 h u13 · u22)
    exact c186 h a9 u23 u24

theorem c684 : E m 0 3 4 → ¬ E m 1 4 6 → ¬ E m 0 4 5 → ¬ E m 1 4 5 → W m 368 2 4 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c10 h a0 ·)
    have u1 := (c270 h a0 ·)
    have u2 := yes (c678 h u0 a1 · a2 a3 a4 a5)
    exact c273 h u1 u2

theorem c685 : ¬ W m 368 2 5 → ¬ W m 432 3 4 → W m 368 3 5 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c630 h a0 a2 ·)
    have u1 := (c621 h · a2 a0)
    have u2 := (c69 h · u0)
    have u3 := (c72 h · u0)
    have u4 := (c75 h · u0)
    have u5 := (c78 h · u0)
    have u6 := (c88 h · u0)
    have u7 := yes (c616 h u0 a2 · a0)
    have u8 := yes (c607 h · u7)
    have u9 := (c582 h · u8)
    have u10 := (c595 h · a0 u8)
    have u11 := (c677 h · u10 u0 a0 a1)
    have u12 := yes (c680 h · u11 u7 u1 u0 a0)
    have u13 := (c175 h u12 ·)
    have u14 := yes (c409 h u12 ·)
    have u15 := yes (c511 h u12 ·)
    have u16 := yes (c528 h u12 ·)
    have u17 := yes (c540 h u12 ·)
    have u18 := yes (c565 h u12 ·)
    have u19 := yes (c509 h u0 u15 ·)
    have u20 := yes (c526 h · u16 u4 u5)
    have u21 := yes (c539 h · u17 u2 u3 u4 u5)
    have u22 := yes (c564 h · u18 u2 u3 u4 u5)
    have u23 := (c681 h · u22 u21 u20)
    have u24 := (c684 h · u23 u11 u10 u7 u0)
    have u25 := yes (c683 h u24 · u23 u22 u20 u19 u11 u10 u9 u0)
    have u26 := (c47 h u25 ·)
    have u27 := yes (c682 h · u26 u23 u11 u10 u9 u0)
    have u28 := (c3 h · u27)
    have u29 := (c5 h · u27)
    have u30 := (c8 h · u27)
    have u31 := yes (c168 h u27 ·)
    have u32 := (c393 h u27 ·)
    have u33 := (c502 h u27 ·)
    have u34 := (c536 h · u28 u29 u30 u24)
    have u35 := (c397 h u25 · u32)
    have u36 := yes (c507 h u25 u19 · u33)
    have u37 := yes (c537 h u25 u21 · u34)
    have u38 := (c404 h · u14 u35)
    have u39 := (c406 h · u14 u35)
    have u40 := (c501 h · u36)
    have u41 := (c534 h · u37)
    have u42 := (c173 h · u13 u5 u6 u38 u39)
    have u43 := yes (c504 h u36 · u41 u40)
    have u44 := (c171 h u25 u42 · u31)
    exact c167 h u43 u44

theorem c686 : E m 1 3 4 → ¬ W m 48 2 4 → W m 48 1 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c47 h a0 ·)
    have u1 := (c48 h a0 ·)
    exact c147 h a2 a1 a3 a4 u0 u1

theorem c687 : ¬ E m 1 4 5 → W m 492 2 4 → ¬ E m 1 4 6 → ¬ W m 464 2 4 → E m 2 4 6 → ¬ E m 2 5 6 → ¬ W m 368 2 6 → W m 368 2 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := yes (c609 h · a7 a0)
    have u1 := (c212 h · a3 a0)
    have u2 := (c602 h · a6 u0)
    have u3 := yes (c211 h u1 ·)
    have u4 := (c7 h · u3)
    have u5 := (c9 h · u3)
    have u6 := yes (c140 h u3 ·)
    have u7 := yes (c330 h u3 ·)
    have u8 := (c516 h · u4 u5)
    have u9 := yes (c336 h u7 · u2)
    have u10 := yes (c341 h u9 · a5)
    have u11 := yes (c343 h u10 ·)
    have u12 := (c153 h u11 ·)
    have u13 := (c149 h a4 u12 ·)
    have u14 := (c686 h · u13 u6 a0 a2)
    have u15 := yes (c521 h u8 a1 · u14)
    have u16 := (c43 h u15 ·)
    have u17 := (c44 h u15 ·)
    exact c147 h u6 u13 a0 a2 u16 u17

theorem c688 : ¬ E m 0 3 4 → W m 492 1 4 → ¬ E m 1 3 4 → ¬ E m 1 2 4 → ¬ E m 1 1 4 → ¬ E m 1 0 4 → E m 2 4 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c79 h · a6)
    have u1 := (c76 h · a6)
    have u2 := (c73 h · a6)
    have u3 := (c70 h · a6)
    have u4 := yes (c516 h a1 · a0)
    have u5 := yes (c271 h · a0)
    have u6 := (c560 h u4 ·)
    have u7 := yes (c272 h u5 · a2)
    have u8 := (c563 h u6 · a5 a4 a3 a2)
    have u9 := yes (c274 h u7 · u0)
    have u10 := (c564 h u8 · u3 u2 u1 u0)
    have u11 := yes (c276 h u9 ·)
    exact c565 h u11 u10

theorem c689 : W m 492 2 4 → ¬ E m 1 4 6 → ¬ W m 464 2 4 → E m 2 4 6 → ¬ E m 2 5 6 → ¬ W m 368 2 6 → W m 368 2 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c79 h · a3)
    have u1 := (c76 h · a3)
    have u2 := (c73 h · a3)
    have u3 := (c70 h · a3)
    have u4 := yes (c687 h · a0 a1 a2 a3 a4 a5 a6)
    have u5 := (c35 h · u4)
    have u6 := (c38 h · u4)
    have u7 := (c41 h · u4)
    have u8 := (c45 h · u4)
    have u9 := yes (c521 h · a0 u7 u8)
    have u10 := yes (c688 h · u9 u8 u7 u6 u5 a3)
    have u11 := (c0 h · u10)
    have u12 := (c6 h · u10)
    have u13 := (c344 h u10 ·)
    have u14 := (c352 h u10 ·)
    have u15 := (c512 h u10 ·)
    have u16 := (c535 h u10 ·)
    have u17 := yes (c353 h · u11 u12)
    have u18 := (c345 h u13 · u5 u6 u7 u8)
    have u19 := (c358 h u14 · u7 u8)
    have u20 := (c538 h u16 · u5 u6 u7 u8)
    have u21 := (c348 h u18 · u3 u2 u1 u0)
    have u22 := (c361 h u19 · u1 u0)
    have u23 := (c539 h u20 · u3 u2 u1 u0)
    have u24 := (c540 h · u23)
    have u25 := (c350 h · u24)
    have u26 := (c362 h · u24)
    have u27 := yes (c363 h u22 · u24)
    have u28 := (c347 h · u25 u0)
    have u29 := (c360 h · u26 u0)
    have u30 := (c96 h · u27)
    have u31 := yes (c349 h u27 · u21)
    have u32 := (c355 h · u29 u17)
    have u33 := yes (c529 h · u30)
    have u34 := (c346 h · u31 u28)
    have u35 := (c519 h u15 · u32)
    exact c524 h u35 u33 u34

theorem c690 : ¬ W m 368 2 6 → W m 368 2 5 → ¬ W m 464 3 4 → W m 368 3 5 → W m 368 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c622 h · a3 a0)
    have u1 := yes (c631 h a0 a4 · u0)
    have u2 := (c76 h · u1)
    have u3 := (c79 h · u1)
    have u4 := (c81 h · u1)
    have u5 := yes (c619 h u1 a4 · a0)
    have u6 := (c213 h · a2 u4)
    have u7 := yes (c607 h · u5)
    have u8 := (c598 h · a0 u7)
    have u9 := (c689 h · u8 u6 u1 u0 a0 a1)
    have u10 := (c520 h · u9)
    have u11 := (c526 h u9 · u2 u3)
    have u12 := (c513 h · u10)
    have u13 := (c528 h · u11)
    have u14 := yes (c271 h · u12)
    have u15 := yes (c515 h · u12)
    have u16 := (c276 h · u13)
    have u17 := (c517 h · u9 u15)
    have u18 := (c274 h · u16 u3)
    exact c272 h u14 u18 u17

theorem c691 : ¬ E m 3 4 5 → ¬ E m 3 4 6 → ¬ E m 3 4 7 → ¬ W m 368 3 4 → W m 368 3 5 → W m 368 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c214 h · a0)
    have u1 := (c267 h · a0 a1 a2)
    have u2 := (c318 h · a0 a1)
    have u3 := yes (c685 h · u2 a4)
    have u4 := yes (c690 h · u3 u0 a4 a5)
    have u5 := (c675 h u3 u4 · u1 a0 a1 a3)
    have u6 := (c612 h · u5)
    have u7 := (c626 h · a5 u5)
    have u8 := (c625 h · a4 u5)
    have u9 := (c587 h · u6)
    have u10 := (c589 h · u6)
    have u11 := (c604 h · u4 u6)
    have u12 := (c603 h · u3 u6)
    have u13 := yes (c230 h · u10)
    have u14 := (c550 h · u9 u10)
    have u15 := yes (c231 h u13 · u11)
    have u16 := (c553 h u14 · u12 u11)
    have u17 := yes (c232 h u15 · u7)
    have u18 := (c556 h u16 · u8 u7)
    have u19 := yes (c233 h u17 ·)
    exact c557 h u19 u18

theorem c692 : ¬ W m 368 2 7 → W m 368 2 5 → W m 368 2 6 → W m 368 3 5 → W m 368 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c612 h · a0)
    have u1 := (c626 h · a4 a0)
    have u2 := (c625 h · a3 a0)
    have u3 := (c587 h · u0)
    have u4 := (c589 h · u0)
    have u5 := (c604 h · a2 u0)
    have u6 := (c603 h · a1 u0)
    have u7 := yes (c230 h · u4)
    have u8 := (c550 h · u3 u4)
    have u9 := yes (c231 h u7 · u5)
    have u10 := (c553 h u8 · u6 u5)
    have u11 := yes (c232 h u9 · u1)
    have u12 := (c556 h u10 · u2 u1)
    have u13 := yes (c233 h u11 ·)
    exact c557 h u13 u12

theorem c693 : ¬ W m 368 1 7 → ¬ W m 352 1 7 → W m 320 1 6 → ¬ W m 432 3 4 → W m 368 2 7 → W m 368 2 5 → W m 368 2 6 → E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := yes (c316 h a7 a3 ·)
    have u1 := (c667 h · a5 a3 a6 a4)
    have u2 := yes (c313 h · u0 u1)
    have u3 := (c102 h a7 ·)
    have u4 := yes (c558 h · u3)
    have u5 := (c180 h · u3)
    have u6 := yes (c544 h a7 ·)
    have u7 := yes (c500 h a7 ·)
    have u8 := yes (c289 h a7 ·)
    have u9 := (c604 h · a6 a0)
    have u10 := (c603 h · a5 a0)
    have u11 := yes (c613 h a0 a4 · u10 u9)
    have u12 := yes (c231 h a2 · u9)
    have u13 := (c553 h a1 · u10 u9)
    have u14 := (c50 h · u11)
    have u15 := (c554 h · u4 u13)
    have u16 := yes (c307 h · u2 u14)
    have u17 := yes (c232 h u12 · u15)
    have u18 := (c297 h · u16)
    have u19 := yes (c233 h u17 ·)
    have u20 := yes (c177 h · u18)
    have u21 := yes (c557 h u19 ·)
    have u22 := yes (c556 h u13 u21 · u15)
    have u23 := (c83 h · u22)
    have u24 := (c85 h · u22)
    have u25 := (c87 h · u22)
    have u26 := (c89 h · u22)
    have u27 := (c91 h · u22)
    have u28 := yes (c287 h · u8 u23 u24 u25 u26 u1)
    have u29 := yes (c543 h · u6 u23 u24 u25 u26 u1)
    have u30 := yes (c499 h · u7 u24 u25 u26 u1)
    have u31 := (c179 h · u5 u27)
    have u32 := yes (c178 h u20 u31 ·)
    have u33 := (c52 h · u32)
    have u34 := (c53 h · u32)
    have u35 := (c54 h · u32)
    have u36 := (c56 h · u32)
    have u37 := yes (c284 h u32 u28 ·)
    have u38 := yes (c302 h u32 u2 ·)
    have u39 := yes (c542 h · u29 u33 u34 u35 u36 u14)
    have u40 := yes (c498 h · u30 u34 u35 u36 u14)
    have u41 := (c278 h · u37)
    have u42 := (c279 h · u37)
    have u43 := yes (c300 h u38 · u18)
    have u44 := (c541 h · u39)
    have u45 := (c13 h · u43)
    exact c497 h u40 u44 u41 u42 u45

theorem c694 : ¬ E m 1 5 7 → W m 352 3 7 → ¬ W m 16 3 7 → ¬ E m 2 6 7 → ¬ E m 1 6 7 → W m 16 1 7 → ¬ W m 361 1 7 → ¬ W m 364 1 7 → ¬ W m 364 1 4 → ¬ W m 352 1 7 → E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have u0 := yes (c293 h a10 ·)
    have u1 := yes (c165 h a10 ·)
    have u2 := (c553 h a9 · a0 a4)
    have u3 := yes (c556 h u2 a1 · a3)
    have u4 := yes (c164 h u3 u1 ·)
    have u5 := yes (c292 h u3 u0 ·)
    have u6 := (c547 h u3 a2 ·)
    have u7 := (c157 h · u4 a8 a7)
    have u8 := yes (c546 h a5 u6 ·)
    have u9 := (c63 h · u8)
    have u10 := (c64 h · u8)
    have u11 := (c65 h · u8)
    have u12 := (c66 h · u8)
    exact c291 h a6 u5 u9 u10 u11 u12 u7 a0 a4

theorem c695 : E m 1 5 7 → ¬ W m 365 1 7 → W m 432 2 5 → E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c102 h a3 ·)
    have u1 := (c180 h · u0)
    have u2 := yes (c411 h a3 ·)
    have u3 := (c58 h · a0)
    have u4 := (c60 h · a0)
    have u5 := (c402 h a0 · a1)
    have u6 := yes (c307 h · a2 u3)
    have u7 := (c408 h · u2 u5)
    have u8 := (c297 h · u6)
    have u9 := (c179 h · u1 u7)
    have u10 := yes (c177 h · u8)
    exact c178 h u10 u9 u4

theorem c696 : ¬ E m 1 6 7 → ¬ E m 1 5 7 → W m 16 1 7 → ¬ W m 361 1 7 → ¬ W m 364 1 7 → ¬ W m 364 1 4 → ¬ W m 352 1 7 → W m 320 1 6 → E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c102 h a8 ·)
    have u1 := yes (c558 h · u0)
    have u2 := yes (c231 h a7 · a0)
    have u3 := (c553 h a6 · a1 a0)
    have u4 := (c554 h · u1 u3)
    have u5 := yes (c232 h u2 · u4)
    have u6 := yes (c233 h u5 ·)
    have u7 := (c548 h u6 ·)
    have u8 := yes (c557 h u6 ·)
    exact c694 h a1 u8 u7 u4 a0 a2 a3 a4 a5 a6 a8

theorem c697 : ¬ E m 0 6 7 → ¬ E m 0 5 7 → ¬ W m 432 3 4 → W m 368 2 7 → W m 368 2 5 → W m 368 2 6 → E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c316 h a6 a2 ·)
    have u1 := (c667 h · a4 a2 a5 a3)
    have u2 := yes (c313 h · u0 u1)
    have u3 := (c102 h a6 ·)
    have u4 := yes (c558 h · u3)
    have u5 := yes (c165 h a6 ·)
    have u6 := yes (c230 h · a0)
    have u7 := (c550 h · a1 a0)
    have u8 := yes (c693 h · u7 u6 a2 a3 a4 a5 a6)
    have u9 := yes (c593 h u8 · a1 a0)
    have u10 := (c154 h u9 ·)
    have u11 := (c155 h u9 ·)
    have u12 := (c290 h u9 ·)
    have u13 := (c394 h u9 ·)
    have u14 := yes (c545 h u9 ·)
    have u15 := (c695 h · u13 u2 a6)
    have u16 := yes (c696 h · u15 u14 u12 u11 u10 u7 u6 a6)
    have u17 := (c160 h u16 · u11)
    have u18 := (c551 h u16 · u7)
    have u19 := (c163 h · u5 u17)
    exact c555 h u18 u4 u19

theorem c698 : E m 0 6 7 → W m 368 2 5 → W m 368 2 6 → W m 376 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c217 h a0 ·)
    have u1 := (c366 h a0 ·)
    have u2 := (c424 h a0 ·)
    have u3 := (c588 h a0 ·)
    have u4 := yes (c660 h u3 · a1 a2)
    have u5 := (c221 h u4 · u0)
    have u6 := (c430 h u4 · u2)
    have u7 := (c371 h u4 · u1)
    have u8 := yes (c385 h u7 a3 ·)
    have u9 := (c225 h u8 · u5)
    have u10 := (c435 h u8 · u6)
    have u11 := (c227 h · u9)
    exact c441 h u10 u11

theorem c699 : E m 0 5 7 → W m 368 2 5 → W m 376 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c216 h a0 ·)
    have u1 := (c365 h a0 ·)
    have u2 := (c423 h a0 ·)
    have u3 := (c586 h a0 ·)
    have u4 := yes (c609 h u3 a1 ·)
    have u5 := (c219 h u4 · u0)
    have u6 := (c369 h u4 · u1)
    have u7 := (c428 h u4 · u2)
    have u8 := yes (c385 h u6 a2 ·)
    have u9 := (c225 h u8 · u5)
    have u10 := (c435 h u8 · u7)
    have u11 := (c227 h · u9)
    exact c441 h u10 u11

theorem c700 : E m 1 4 5 → W m 380 2 4 → ¬ E m 0 4 6 → W m 368 1 5 → ¬ W m 368 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c671 h · a0 a4)
    have u1 := (c594 h a0 a4 · a3)
    have u2 := yes (c427 h a0 a1 ·)
    have u3 := yes (c590 h u1 u0 a2 ·)
    exact c422 h u3 u2

theorem c701 : E m 0 4 7 → ¬ E m 1 4 5 → W m 380 2 4 → ¬ W m 400 2 4 → ¬ E m 0 4 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c14 h · a0)
    have u1 := (c422 h a0 ·)
    have u2 := yes (c331 h · u0 a4)
    have u3 := (c429 h · a2 u1)
    exact c335 h u2 a3 a1 u3

theorem c702 : ¬ E m 3 2 3 → ¬ W m 400 2 4 → E m 2 3 4 → ¬ E m 0 4 6 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → ¬ W m 368 2 4 → W m 368 2 7 → W m 368 2 5 → W m 368 2 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := yes (c673 h · a4)
    have u1 := yes (c441 h · a0)
    have u2 := yes (c529 h · a0)
    have u3 := yes (c435 h a2 u1 ·)
    have u4 := yes (c522 h a2 u2 ·)
    have u5 := (c700 h · u3 a3 u0 a6)
    have u6 := (c701 h · u5 u3 a1 a3)
    have u7 := (c593 h · u6 a4 a5)
    have u8 := (c604 h · a9 u7)
    have u9 := (c603 h · a8 u7)
    have u10 := yes (c613 h u7 a7 · u9 u8)
    have u11 := (c43 h · u10)
    have u12 := (c51 h · u10)
    have u13 := (c335 h · a1 u5 u12)
    have u14 := yes (c331 h u13 · a3)
    have u15 := (c9 h · u14)
    have u16 := (c47 h · u10)
    have u17 := yes (c521 h · u4 u11 u16)
    have u18 := (c7 h · u14)
    exact c516 h u17 u18 u15

theorem c703 : W m 380 2 4 → W m 493 2 4 → ¬ W m 400 2 4 → ¬ W m 385 2 4 → ¬ E m 0 4 6 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → ¬ W m 368 2 4 → W m 368 2 7 → W m 368 2 5 → W m 368 2 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have u0 := yes (c673 h · a5)
    have u1 := (c700 h · a0 a4 u0 a7)
    have u2 := (c701 h · u1 a0 a2 a4)
    have u3 := (c593 h · u2 a5 a6)
    have u4 := (c604 h · a10 u3)
    have u5 := (c603 h · a9 u3)
    have u6 := yes (c613 h u3 a8 · u5 u4)
    have u7 := (c37 h · u6)
    have u8 := (c40 h · u6)
    have u9 := (c43 h · u6)
    have u10 := (c47 h · u6)
    have u11 := (c51 h · u6)
    have u12 := yes (c444 h · a1 u7 u8 u9 u10)
    have u13 := (c335 h · a2 u1 u11)
    have u14 := (c184 h · a3 u1 u11)
    have u15 := (c442 h · u12)
    have u16 := yes (c331 h u13 · a4)
    have u17 := (c182 h · u14)
    have u18 := (c7 h · u16)
    have u19 := (c9 h · u16)
    exact c443 h u12 u17 u15 u18 u19

theorem c704 : E m 1 4 7 → ¬ E m 1 4 5 → ¬ E m 1 2 4 → W m 493 2 4 → ¬ W m 400 2 4 → ¬ W m 385 2 4 → ¬ E m 0 4 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c37 h · a0)
    have u1 := (c40 h · a0)
    have u2 := (c47 h · a0)
    have u3 := (c51 h · a0)
    have u4 := yes (c444 h · a3 u0 u1 a2 u2)
    have u5 := (c335 h · a4 a1 u3)
    have u6 := (c184 h · a5 a1 u3)
    have u7 := (c442 h · u4)
    have u8 := yes (c331 h u5 · a6)
    have u9 := (c182 h · u6)
    have u10 := (c7 h · u8)
    have u11 := (c9 h · u8)
    exact c443 h u4 u9 u7 u10 u11

theorem c705 : E m 0 4 5 → ¬ E m 1 4 7 → ¬ E m 1 4 5 → ¬ W m 380 2 4 → ¬ W m 304 2 4 → W m 380 1 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c107 h a0 ·)
    have u1 := yes (c421 h a0 ·)
    have u2 := yes (c114 h u0 a4 a2 · a1)
    exact c431 h u2 a3 u1 a5

theorem c706 : ¬ E m 1 4 5 → ¬ E m 1 2 4 → ¬ W m 380 2 4 → W m 493 2 4 → W m 382 2 4 → ¬ W m 304 2 4 → ¬ W m 400 2 4 → ¬ W m 385 2 4 → ¬ E m 0 4 6 → W m 368 1 6 → W m 380 1 6 → ¬ W m 368 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    have u0 := (c704 h · a0 a1 a3 a6 a7 a8)
    have u1 := (c705 h · u0 a0 a2 a5 a10)
    have u2 := yes (c331 h · u1 a8)
    have u3 := yes (c335 h u2 a6 a0 ·)
    have u4 := (c597 h u3 a11 · a9)
    have u5 := yes (c220 h u3 a4 ·)
    have u6 := yes (c590 h u4 u1 a8 ·)
    exact c215 h u6 u5

theorem c707 : E m 2 3 4 → ¬ W m 368 2 4 → W m 368 2 7 → W m 368 2 5 → W m 368 2 6 → E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c387 h a5 ·)
    have u1 := (c698 h · a3 a4 u0)
    have u2 := (c699 h · a3 u0)
    have u3 := yes (c697 h u1 u2 · a2 a3 a4 a5)
    have u4 := yes (c312 h · u3)
    have u5 := yes (c305 h · u4)
    have u6 := (c296 h · u5)
    have u7 := (c315 h a5 u3 ·)
    have u8 := (c310 h · u7 u4)
    have u9 := yes (c673 h · u2)
    have u10 := yes (c592 h · u1)
    have u11 := yes (c425 h · u1)
    have u12 := (c342 h a5 ·)
    have u13 := (c187 h a5 ·)
    have u14 := (c122 h a5 ·)
    have u15 := (c79 h a0 ·)
    have u16 := (c80 h a0 ·)
    have u17 := (c185 h a0 u13 ·)
    have u18 := (c340 h · u12 u8 u15)
    have u19 := (c120 h · u14 u8 u15 u16)
    have u20 := yes (c702 h · u18 a0 u6 u2 u1 a1 a2 a3 a4)
    have u21 := yes (c227 h u20 ·)
    have u22 := yes (c447 h u20 ·)
    have u23 := yes (c225 h a0 u21 ·)
    have u24 := yes (c445 h a0 u22 ·)
    have u25 := (c703 h · u24 u18 u17 u6 u2 u1 a1 a2 a3 a4)
    have u26 := (c435 h a0 · u25)
    have u27 := yes (c439 h u20 · u26)
    have u28 := yes (c437 h · u27)
    have u29 := yes (c433 h · u28)
    have u30 := (c426 h · u25 u29)
    have u31 := yes (c706 h · u30 u25 u24 u23 u19 u18 u17 u6 u10 u11 a1)
    have u32 := (c671 h · u31 a1)
    have u33 := (c594 h u31 a1 · u9)
    have u34 := yes (c218 h u31 u23 ·)
    have u35 := yes (c590 h u33 u32 u6 ·)
    exact c215 h u35 u34

theorem c708 : E m 1 4 5 → W m 376 2 4 → ¬ E m 0 4 6 → W m 368 1 5 → ¬ W m 368 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c671 h · a0 a4)
    have u1 := (c594 h a0 a4 · a3)
    have u2 := yes (c368 h a0 a1 ·)
    have u3 := yes (c590 h u1 u0 a2 ·)
    exact c364 h u3 u2

theorem c709 : ¬ E m 0 4 5 → ¬ W m 400 2 4 → ¬ E m 1 4 5 → W m 376 2 4 → ¬ E m 0 4 6 → W m 368 1 6 → ¬ W m 368 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c331 h · a0 a4)
    have u1 := yes (c335 h u0 a1 a2 ·)
    have u2 := (c597 h u1 a6 · a5)
    have u3 := yes (c370 h u1 a3 ·)
    have u4 := yes (c590 h u2 a0 a4 ·)
    exact c364 h u4 u3

theorem c710 : E m 0 4 5 → ¬ E m 1 4 5 → ¬ W m 488 2 3 → W m 368 1 6 → ¬ W m 368 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c9 h · a0)
    have u1 := yes (c578 h a0 ·)
    have u2 := yes (c271 h · u0)
    have u3 := (c597 h · a4 u1 a3)
    have u4 := yes (c272 h u2 a2 ·)
    have u5 := yes (c606 h u1 a4 a1 u3 ·)
    exact c47 h u4 u5

theorem c711 : E m 1 3 4 → ¬ E m 1 4 6 → W m 370 2 4 → W m 373 2 4 → ¬ E m 0 4 5 → ¬ E m 1 4 5 → ¬ E m 0 4 6 → ¬ W m 368 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c47 h a0 ·)
    have u1 := (c606 h · a7 a5 a1 u0)
    have u2 := yes (c590 h u1 a4 a6 ·)
    have u3 := (c413 h u2 ·)
    have u4 := (c483 h u2 ·)
    have u5 := yes (c415 h a0 a3 · u3)
    have u6 := yes (c486 h a0 a2 · u4)
    have u7 := (c412 h · u5)
    have u8 := (c482 h · u6)
    exact c485 h u6 u7 u8

theorem c712 : W m 368 2 5 → W m 368 2 6 → E m 3 4 5 → ¬ W m 368 3 4 → W m 368 3 5 → W m 368 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c99 h · a2)
    have u1 := (c276 h · u0)
    have u2 := yes (c490 h a2 ·)
    have u3 := yes (c481 h a2 ·)
    have u4 := yes (c419 h a2 ·)
    have u5 := yes (c387 h a2 ·)
    have u6 := (c342 h a2 ·)
    have u7 := yes (c692 h · a0 a1 a4 a5)
    have u8 := (c645 h · a0 a1 u7 a3)
    have u9 := (c698 h · a0 a1 u5)
    have u10 := yes (c592 h · u9)
    have u11 := (c699 h · a0 u5)
    have u12 := yes (c673 h · u11)
    have u13 := yes (c697 h u9 u11 · u7 a0 a1 a2)
    have u14 := yes (c312 h · u13)
    have u15 := (c315 h a2 u13 ·)
    have u16 := yes (c305 h · u14)
    have u17 := (c310 h · u15 u14)
    have u18 := (c296 h · u16)
    have u19 := (c707 h · u8 u7 a0 a1 a2)
    have u20 := yes (c385 h · u5 u19)
    have u21 := (c274 h · u1 u19)
    have u22 := (c708 h · u20 u18 u12 u8)
    have u23 := (c710 h · u22 u21 u10 u8)
    have u24 := yes (c331 h · u23 u18)
    have u25 := yes (c709 h u23 · u22 u20 u18 u10 u8)
    have u26 := yes (c340 h u25 u6 u17 ·)
    have u27 := yes (c417 h u26 u4 ·)
    have u28 := yes (c480 h u26 u3 ·)
    have u29 := yes (c488 h u26 u2 ·)
    have u30 := (c339 h u26 u6 u25 ·)
    have u31 := (c334 h · u30 u24)
    have u32 := (c711 h · u31 u29 u27 u23 u22 u18 u8)
    have u33 := yes (c377 h · u20 u32)
    have u34 := (c272 h · u21 u32)
    have u35 := (c364 h · u33)
    have u36 := yes (c271 h u34 ·)
    have u37 := yes (c590 h · u23 u18 u35)
    have u38 := (c478 h u36 ·)
    have u39 := yes (c606 h u37 u8 u22 u31 ·)
    exact c479 h u39 u28 u38

theorem c713 : ¬ W m 368 2 5 → E m 3 4 5 → W m 368 3 5 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c630 h a0 a2 ·)
    have u1 := yes (c685 h a0 · a2)
    have u2 := yes (c308 h u0 u1 ·)
    have u3 := yes (c310 h u0 · u2)
    exact c315 h a1 u1 u3

theorem c714 : E m 3 4 5 → ¬ W m 368 3 4 → W m 368 3 5 → W m 368 3 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c102 h a0 ·)
    have u1 := yes (c387 h a0 ·)
    have u2 := (c180 h · u0)
    have u3 := yes (c558 h · u0)
    have u4 := yes (c713 h · a0 a2)
    have u5 := (c699 h · u4 u1)
    have u6 := (c712 h u4 · a0 a1 a2 a3)
    have u7 := yes (c673 h · u5)
    have u8 := (c622 h · a2 u6)
    have u9 := (c602 h · u6 u7)
    have u10 := (c179 h · u2 u8)
    have u11 := yes (c555 h · u3 u8)
    have u12 := (c178 h · u10 u9)
    have u13 := yes (c552 h · u11 u9)
    have u14 := yes (c177 h u12 ·)
    have u15 := (c549 h · u13)
    have u16 := yes (c585 h u14 ·)
    have u17 := (c550 h · u5 u15)
    have u18 := yes (c610 h u16 u6 ·)
    exact c551 h u18 u11 u17

theorem c715 : ¬ W m 368 2 6 → ¬ W m 464 3 4 → W m 368 3 5 → W m 368 3 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c622 h · a2 a0)
    have u1 := yes (c631 h a0 a3 · u0)
    have u2 := (c690 h a0 · a1 a2 a3)
    have u3 := (c81 h · u1)
    exact c630 h u2 a2 u3

theorem c716 : ¬ W m 368 2 5 → E m 3 4 6 → W m 368 3 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c103 h a1 ·)
    have u1 := (c343 h · u0)
    have u2 := (c100 h · a1)
    have u3 := yes (c630 h a0 a2 ·)
    have u4 := (c621 h · a2 a0)
    have u5 := yes (c685 h a0 · a2)
    have u6 := yes (c616 h u3 a2 · a0)
    have u7 := yes (c680 h u2 · u6 u4 u3 a0)
    have u8 := (c338 h u3 u1 ·)
    have u9 := (c317 h a1 u5 ·)
    have u10 := yes (c295 h u7 ·)
    have u11 := yes (c330 h u7 ·)
    have u12 := (c314 h · u9)
    have u13 := yes (c336 h u11 u8 ·)
    exact c303 h u13 u12 u10

theorem c717 : ¬ E m 2 5 6 → ¬ E m 0 6 7 → ¬ E m 0 5 7 → W m 368 2 5 → ¬ W m 320 3 6 → W m 352 3 6 → ¬ W m 416 3 5 → W m 364 3 4 → W m 432 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c550 h · a2 a1)
    have u1 := yes (c230 h · a1)
    have u2 := (c179 h · a6 a0)
    have u3 := yes (c555 h · a5 a0)
    have u4 := (c551 h · u3 u0)
    have u5 := yes (c231 h u1 · u4)
    have u6 := yes (c232 h u5 a4 ·)
    have u7 := yes (c554 h u6 a5 ·)
    have u8 := yes (c553 h u0 u7 · u4)
    have u9 := (c58 h · u8)
    have u10 := (c60 h · u8)
    have u11 := yes (c603 h u8 a3 ·)
    have u12 := (c178 h · u2 u10)
    have u13 := yes (c593 h u11 · a2 a1)
    have u14 := yes (c177 h u12 ·)
    have u15 := (c155 h u13 ·)
    have u16 := (c297 h u14 ·)
    have u17 := (c159 h u8 · u15)
    have u18 := (c307 h u16 · u9)
    have u19 := (c161 h · a7 u17)
    exact c313 h u18 a8 u19

theorem c718 : E m 3 4 6 → W m 368 2 6 → W m 432 3 5 → W m 368 3 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c103 h a0 ·)
    have u1 := (c104 h a0 ·)
    have u2 := (c151 h a0 ·)
    have u3 := yes (c166 h a0 ·)
    have u4 := yes (c389 h a0 ·)
    have u5 := (c180 h · u0)
    have u6 := yes (c558 h · u0)
    have u7 := (c131 h · u1)
    have u8 := (c233 h · u1)
    have u9 := yes (c716 h · a0 a3)
    have u10 := (c699 h · u9 u4)
    have u11 := (c698 h · u9 a1 u4)
    have u12 := yes (c230 h · u11)
    have u13 := yes (c717 h · u11 u10 u9 u8 u6 u5 u3 a2)
    have u14 := (c93 h u13 ·)
    have u15 := (c150 h u13 u2 ·)
    have u16 := (c129 h u13 u7 ·)
    have u17 := (c232 h · u8 u14)
    have u18 := yes (c231 h u12 u17 ·)
    have u19 := (c62 h · u18)
    have u20 := (c67 h · u18)
    have u21 := yes (c604 h u18 a1 ·)
    have u22 := (c127 h · u16 u19 u20)
    have u23 := yes (c593 h u21 · u10 u11)
    have u24 := yes (c126 h u22 · u10)
    have u25 := yes (c141 h u23 ·)
    have u26 := yes (c142 h u24 ·)
    exact c146 h u18 u15 u26 u25

theorem c719 : ¬ W m 368 3 4 → W m 368 3 5 → W m 368 3 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c714 h · a0 a1 a2)
    have u1 := (c214 h · u0)
    have u2 := yes (c319 h · u0)
    have u3 := yes (c715 h · u1 a1 a2)
    have u4 := (c718 h · u3 u2 a1)
    have u5 := yes (c691 h u0 u4 · a0 a1 a2)
    have u6 := (c318 h · u0 u4)
    have u7 := (c106 h u5 ·)
    have u8 := yes (c390 h u5 ·)
    have u9 := yes (c685 h · u6 a1)
    have u10 := (c233 h · u7)
    have u11 := yes (c692 h · u9 u3 a1 a2)
    have u12 := (c698 h · u9 u3 u8)
    have u13 := yes (c675 h u9 u3 u11 · u0 u4 a0)
    have u14 := yes (c230 h · u12)
    have u15 := yes (c244 h · u12)
    have u16 := (c264 h u5 u13 ·)
    have u17 := (c263 h · u16)
    have u18 := (c251 h · u17 u15)
    have u19 := yes (c254 h u15 · u18)
    have u20 := yes (c231 h u14 · u18)
    have u21 := (c260 h · u16 u19)
    exact c232 h u20 u10 u21

theorem c720 : W m 368 3 5 → W m 368 3 6 → W m 368 3 7 → False :=
  by
    intro a0 a1 a2
    have u0 := (c644 h · a0 a1 a2)
    exact c719 h u0 a0 a1

theorem c721 : E m 1 4 5 → ¬ W m 416 2 5 → ¬ W m 400 2 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c57 h a0 ·)
    have u1 := (c332 h a0 a2 ·)
    have u2 := (c333 h a0 a2 ·)
    have u3 := (c178 h · a1 u0)
    have u4 := (c330 h · u2)
    have u5 := yes (c177 h u3 ·)
    have u6 := yes (c331 h u1 u4 ·)
    exact c28 h u6 u5

theorem c722 : W m 368 2 6 → W m 368 2 5 → ¬ W m 368 3 5 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c642 h a2 ·)
    have u1 := yes (c387 h u0 ·)
    have u2 := (c699 h · a1 u1)
    have u3 := yes (c634 h u0 · a2)
    have u4 := yes (c628 h · u3)
    have u5 := yes (c607 h · u4)
    have u6 := (c582 h · u5)
    have u7 := (c637 h · a2)
    have u8 := (c343 h · u7)
    have u9 := (c180 h · u7)
    have u10 := (c698 h · a1 a0 u1)
    have u11 := (c623 h · a2 a1 a0)
    have u12 := yes (c230 h · u10)
    have u13 := (c593 h · u6 u2 u10)
    have u14 := (c110 h · u6 u2 u10)
    have u15 := (c466 h · u6 u2 u10)
    have u16 := yes (c629 h a1 a2 u11 ·)
    have u17 := (c341 h · u8 u11)
    have u18 := (c179 h · u9 u11)
    have u19 := (c604 h · a0 u13)
    have u20 := (c603 h · a1 u13)
    have u21 := (c599 h · u4 u13)
    have u22 := (c94 h u16 ·)
    have u23 := yes (c231 h u12 · u19)
    have u24 := (c117 h u14 · u21 u20 u19)
    have u25 := (c469 h u15 · u21 u20 u19)
    have u26 := yes (c232 h u23 · u22)
    have u27 := yes (c233 h u26 ·)
    have u28 := yes (c124 h u27 ·)
    have u29 := yes (c472 h u27 ·)
    have u30 := yes (c119 h u16 u28 · u24)
    have u31 := yes (c470 h u16 u29 · u25)
    have u32 := (c721 h · u18 u17)
    have u33 := yes (c115 h · u30 u32)
    have u34 := yes (c468 h · u31 u32)
    have u35 := yes (c465 h u34 ·)
    have u36 := yes (c330 h u35 ·)
    have u37 := (c13 h u35 ·)
    have u38 := (c108 h · u33)
    have u39 := yes (c336 h u36 u17 ·)
    have u40 := (c109 h · u37 u38)
    exact c112 h u39 u30 u40

theorem c723 : ¬ E m 0 6 7 → W m 376 2 6 → W m 374 2 6 → ¬ W m 368 2 6 → ¬ E m 0 5 7 → ¬ E m 0 4 7 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c592 h · a0)
    have u1 := yes (c610 h u0 a3 ·)
    have u2 := yes (c199 h u1 a2 ·)
    have u3 := yes (c376 h u1 a1 ·)
    have u4 := (c189 h · u2)
    exact c367 h u3 u4 a5 a4 a0

theorem c724 : W m 368 2 5 → ¬ W m 368 3 5 → W m 368 3 6 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c642 h a1 ·)
    have u1 := yes (c634 h u0 · a1)
    have u2 := yes (c628 h · u1)
    have u3 := yes (c607 h · u2)
    have u4 := (c582 h · u3)
    have u5 := yes (c491 h u0 ·)
    have u6 := yes (c420 h u0 ·)
    have u7 := yes (c388 h u0 ·)
    have u8 := yes (c387 h u0 ·)
    have u9 := yes (c206 h u0 ·)
    have u10 := (c699 h · a0 u8)
    have u11 := yes (c673 h · u10)
    have u12 := (c722 h · a0 a1)
    have u13 := (c617 h · u1 u12)
    have u14 := (c598 h · u12 u3)
    have u15 := (c602 h · u12 u11)
    have u16 := yes (c631 h u12 a2 u13 ·)
    have u17 := yes (c204 h u16 u9 ·)
    have u18 := yes (c384 h u16 u7 ·)
    have u19 := yes (c418 h u16 u6 ·)
    have u20 := yes (c489 h u16 u5 ·)
    have u21 := yes (c723 h · u18 u17 u12 u10 u4)
    have u22 := (c366 h u21 ·)
    have u23 := (c414 h u21 ·)
    have u24 := (c484 h u21 ·)
    have u25 := yes (c379 h u22 u18 · u14 u15)
    have u26 := yes (c416 h u25 u19 · u23)
    have u27 := yes (c487 h u25 u20 · u24)
    have u28 := (c412 h · u26)
    have u29 := (c482 h · u27)
    exact c485 h u27 u28 u29

theorem c725 : E m 0 6 7 → W m 364 2 5 → W m 368 2 6 → W m 368 2 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c156 h a0 ·)
    have u1 := (c588 h a0 ·)
    have u2 := (c158 h · a1 u0)
    have u3 := (c596 h · a3 u1)
    exact c611 h u1 a2 u3 u2

theorem c726 : ¬ E m 0 5 7 → ¬ E m 1 5 6 → ¬ E m 0 6 7 → W m 376 2 5 → W m 374 2 5 → ¬ W m 368 2 5 → ¬ E m 0 4 7 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c673 h · a0)
    have u1 := yes (c608 h u0 a5 a1 ·)
    have u2 := yes (c198 h u1 a4 ·)
    have u3 := yes (c375 h u1 a3 ·)
    have u4 := (c189 h · u2)
    exact c367 h u3 u4 a6 a0 a2

theorem c727 : E m 0 5 7 → W m 372 2 5 → W m 376 2 5 → W m 403 2 5 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c16 h · a0)
    have u1 := (c17 h · a0)
    have u2 := (c18 h · a0)
    have u3 := (c20 h · a0)
    have u4 := (c21 h · a0)
    have u5 := (c365 h a0 ·)
    have u6 := (c492 h a0 ·)
    have u7 := (c281 h · u0 u1 u2 u3 u4)
    have u8 := yes (c378 h u5 a2 · a4)
    have u9 := yes (c494 h u8 a1 · u6)
    have u10 := yes (c282 h u8 a3 · u7)
    have u11 := yes (c493 h u9 ·)
    exact c277 h u11 u10

theorem c728 : E m 2 5 6 → ¬ W m 368 2 5 → W m 368 2 4 → W m 372 3 5 → W m 376 3 5 → W m 403 3 5 → W m 374 3 5 → W m 364 3 5 → W m 368 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := yes (c607 h · a2)
    have u1 := (c595 h · a1 u0)
    have u2 := (c582 h · u0)
    have u3 := yes (c624 h a0 a8 a1 ·)
    have u4 := yes (c162 h a0 a7 ·)
    have u5 := yes (c203 h a0 a6 ·)
    have u6 := yes (c285 h a0 a5 ·)
    have u7 := yes (c383 h a0 a4 ·)
    have u8 := yes (c495 h a0 a3 ·)
    have u9 := (c725 h · u4 u3 a2)
    have u10 := yes (c592 h · u9)
    have u11 := (c727 h · u8 u7 u6 u1)
    have u12 := yes (c673 h · u11)
    have u13 := yes (c726 h u11 · u9 u7 u5 a1 u2)
    exact c601 h u13 a1 u12 u10

theorem c729 : E m 1 5 6 → W m 368 1 6 → ¬ E m 1 4 5 → ¬ W m 368 2 5 → ¬ E m 2 4 5 → W m 376 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c54 h · a0)
    have u1 := (c56 h · a0)
    have u2 := (c601 h a0 a3 · a1)
    have u3 := (c584 h · u2)
    have u4 := yes (c591 h u2 u3 ·)
    have u5 := (c216 h u4 ·)
    have u6 := (c365 h u4 ·)
    have u7 := (c423 h u4 ·)
    have u8 := (c222 h a0 · u5)
    have u9 := (c373 h a0 · u6)
    have u10 := (c434 h u7 · u0 u1 a2)
    have u11 := yes (c386 h u9 a5 · a4)
    have u12 := (c226 h u11 · u8)
    have u13 := (c436 h u11 · u10)
    have u14 := (c227 h · u12)
    exact c441 h u13 u14

theorem c730 : ¬ E m 0 6 7 → W m 352 2 6 → ¬ W m 416 2 5 → ¬ W m 400 2 5 → ¬ E m 1 4 5 → ¬ W m 368 2 5 → ¬ E m 0 4 7 → ¬ E m 2 4 5 → W m 336 3 6 → W m 376 3 5 → ¬ W m 400 3 4 → W m 403 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    have u0 := yes (c592 h · a0)
    have u1 := (c729 h · u0 a4 a5 a7 a9)
    have u2 := (c336 h · a3 u1)
    have u3 := (c178 h · a2 u1)
    have u4 := (c330 h · u2)
    have u5 := yes (c177 h u3 ·)
    have u6 := (c465 h · u4)
    have u7 := (c22 h u5 ·)
    have u8 := (c28 h · u5)
    have u9 := (c108 h u5 ·)
    have u10 := yes (c125 h u5 ·)
    have u11 := (c280 h u5 ·)
    have u12 := yes (c584 h u5 ·)
    have u13 := (c550 h · u7 a0)
    have u14 := (c110 h · a6 u7 a0)
    have u15 := (c466 h · a6 u7 a0)
    have u16 := yes (c331 h · u4 u8)
    have u17 := (c115 h u9 · a4)
    have u18 := yes (c608 h u12 a5 u1 ·)
    have u19 := (c551 h · a1 u13)
    have u20 := (c467 h u18 · u6 u15)
    have u21 := (c113 h u18 · u9 u14)
    have u22 := yes (c128 h u10 · u19)
    have u23 := (c471 h · a8 u20)
    have u24 := yes (c130 h u22 · u23)
    have u25 := yes (c131 h u24 ·)
    have u26 := yes (c124 h u25 ·)
    have u27 := (c119 h · u26 u17 u21)
    have u28 := yes (c121 h u21 u26 · u27 u23)
    have u29 := (c71 h · u28)
    have u30 := (c74 h · u28)
    have u31 := (c77 h · u28)
    have u32 := (c80 h · u28)
    have u33 := (c82 h · u28)
    have u34 := yes (c286 h · a11 u29 u30 u31 u32)
    have u35 := (c340 h · a10 a7 u33)
    have u36 := (c283 h · u34 u11)
    exact c335 h u16 u35 a4 u36

theorem c731 : W m 352 2 6 → W m 403 3 4 → ¬ W m 416 2 5 → ¬ W m 400 2 5 → ¬ E m 1 4 5 → ¬ W m 368 2 5 → ¬ E m 0 4 7 → ¬ E m 2 4 5 → W m 336 3 6 → W m 376 3 5 → ¬ W m 400 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have u0 := yes (c730 h · a0 a2 a3 a4 a5 a6 a7 a8 a9 a10 a1)
    have u1 := (c217 h u0 ·)
    have u2 := (c366 h u0 ·)
    have u3 := (c424 h u0 ·)
    have u4 := (c549 h u0 ·)
    have u5 := yes (c552 h u4 a0 ·)
    have u6 := (c374 h u5 · u2)
    have u7 := (c223 h u5 · u1)
    have u8 := (c432 h u5 · u3)
    have u9 := yes (c386 h u6 a9 · a7)
    have u10 := (c226 h u9 · u7)
    have u11 := (c436 h u9 · u8)
    have u12 := (c227 h · u10)
    exact c441 h u11 u12

theorem c732 : W m 368 3 6 → W m 368 3 7 → False :=
  by
    intro a0 a1
    have u0 := (c720 h · a0 a1)
    have u1 := (c637 h · u0)
    have u2 := yes (c642 h u0 ·)
    have u3 := (c180 h · u1)
    have u4 := (c343 h · u1)
    have u5 := yes (c558 h · u1)
    have u6 := (c101 h u2 ·)
    have u7 := yes (c165 h u2 ·)
    have u8 := yes (c206 h u2 ·)
    have u9 := yes (c288 h u2 ·)
    have u10 := yes (c289 h u2 ·)
    have u11 := (c342 h u2 ·)
    have u12 := yes (c388 h u2 ·)
    have u13 := yes (c496 h u2 ·)
    have u14 := yes (c634 h u2 · u0)
    have u15 := yes (c473 h · u6 u1)
    have u16 := yes (c628 h · u14)
    have u17 := yes (c607 h · u16)
    have u18 := (c615 h · u0 u16)
    have u19 := (c582 h · u17)
    have u20 := (c724 h · u0 a0)
    have u21 := (c595 h · u20 u17)
    have u22 := (c728 h · u20 u16 u13 u12 u10 u8 u7 a0)
    have u23 := (c341 h · u4 u22)
    have u24 := (c179 h · u3 u22)
    have u25 := yes (c555 h · u5 u22)
    exact c731 h u25 u9 u24 u23 u21 u20 u19 u18 u15 u12 u11

theorem c733 : ¬ W m 368 3 6 → False :=
  by
    intro a0
    have u0 := (c638 h · a0)
    have u1 := (c639 h · a0)
    have u2 := (c180 h · u0)
    have u3 := yes (c558 h · u0)
    have u4 := yes (c643 h a0 · u0)
    have u5 := (c233 h · u1)
    have u6 := (c101 h · u4)
    have u7 := yes (c166 h u4 ·)
    have u8 := yes (c389 h u4 ·)
    have u9 := yes (c319 h · u6)
    have u10 := yes (c642 h · u6)
    have u11 := (c718 h u4 · u9 u10)
    have u12 := yes (c716 h · u4 u10)
    have u13 := (c622 h · u10 u11)
    have u14 := (c699 h · u12 u8)
    have u15 := yes (c555 h · u3 u13)
    have u16 := yes (c717 h u13 · u14 u12 u5 u3 u2 u7 u9)
    have u17 := yes (c673 h · u14)
    have u18 := (c549 h u16 ·)
    have u19 := (c602 h · u11 u17)
    exact c552 h u18 u15 u19

theorem c734 : W m 368 3 7 → False :=
  by
    intro a0
    have u0 := yes (c733 h ·)
    exact c732 h u0 a0

theorem c735 : W m 368 2 7 → False :=
  by
    intro a0
    have u0 := (c734 h ·)
    exact c632 h a0 u0

theorem c736 : E m 3 6 7 → False :=
  by
    intro a0
    have u0 := (c734 h ·)
    exact c640 h a0 u0

theorem c737 : W m 368 1 7 → False :=
  by
    intro a0
    have u0 := (c735 h ·)
    exact c612 h a0 u0

theorem c738 : E m 2 6 7 → False :=
  by
    intro a0
    have u0 := (c735 h ·)
    have u1 := yes (c733 h ·)
    exact c626 h a0 u1 u0

theorem c739 : W m 320 3 6 → False :=
  by
    intro a0
    have u0 := (c736 h ·)
    exact c233 h a0 u0

theorem c740 : E m 0 6 7 → False :=
  by
    intro a0
    have u0 := (c737 h ·)
    exact c589 h a0 u0

theorem c741 : W m 320 2 6 → False :=
  by
    intro a0
    have u0 := (c738 h ·)
    have u1 := (c739 h ·)
    exact c232 h a0 u1 u0

theorem c742 : ¬ W m 320 1 6 → False :=
  by
    intro a0
    have u0 := (c740 h ·)
    exact c230 h a0 u0

theorem c743 : ¬ W m 368 1 6 → False :=
  by
    intro a0
    have u0 := (c740 h ·)
    exact c592 h a0 u0

theorem c744 : ¬ E m 1 6 7 → False :=
  by
    intro a0
    have u0 := (c741 h ·)
    have u1 := yes (c742 h ·)
    exact c231 h u1 u0 a0

theorem c745 : False :=
  by
    have u0 := yes (c744 h ·)
    have u1 := yes (c743 h ·)
    have u2 := (c735 h ·)
    exact c605 h u0 u2 u1

end DepthNineCase08

theorem Bounds.d9_prefix_08 : Bounds.d9_prefix_08.Statement := fun _ => DepthNineCase08.c745
