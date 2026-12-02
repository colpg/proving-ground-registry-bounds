import Bounds.DepthNineStatements
open NinePrefix
namespace DepthNineCase06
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

private theorem finalYes {m : Layers} (h : (CompletesAt 6) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 6 x = r) (hi : i < 9) (one : outputOne x i) : W m r 4 i := by
  subst r
  exact (h x hx i hi).mpr one

private theorem finalNo {m : Layers} (h : (CompletesAt 6) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 6 x = r) (hi : i < 9) (zero : ¬ outputOne x i) : ¬ W m r 4 i := by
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
private theorem f0 (h : (CompletesAt 6) m) : ¬ W m 484 4 3 :=
  finalNo h (x := 79) (by decide) (by decide) (by decide) (by decide)

private theorem f1 (h : (CompletesAt 6) m) : W m 484 4 4 :=
  finalYes h (x := 79) (by decide) (by decide) (by decide) (by decide)

private theorem f2 (h : (CompletesAt 6) m) : ¬ W m 313 4 3 :=
  finalNo h (x := 313) (by decide) (by decide) (by decide) (by decide)

private theorem f3 (h : (CompletesAt 6) m) : ¬ W m 313 4 2 :=
  finalNo h (x := 313) (by decide) (by decide) (by decide) (by decide)

private theorem f4 (h : (CompletesAt 6) m) : ¬ W m 500 4 2 :=
  finalNo h (x := 95) (by decide) (by decide) (by decide) (by decide)

private theorem f5 (h : (CompletesAt 6) m) : ¬ W m 424 4 4 :=
  finalNo h (x := 43) (by decide) (by decide) (by decide) (by decide)

private theorem f6 (h : (CompletesAt 6) m) : W m 424 4 5 :=
  finalYes h (x := 43) (by decide) (by decide) (by decide) (by decide)

private theorem f7 (h : (CompletesAt 6) m) : ¬ W m 509 4 0 :=
  finalNo h (x := 383) (by decide) (by decide) (by decide) (by decide)

private theorem f8 (h : (CompletesAt 6) m) : ¬ W m 501 4 1 :=
  finalNo h (x := 351) (by decide) (by decide) (by decide) (by decide)

private theorem f9 (h : (CompletesAt 6) m) : W m 501 4 2 :=
  finalYes h (x := 351) (by decide) (by decide) (by decide) (by decide)

private theorem f10 (h : (CompletesAt 6) m) : ¬ W m 501 4 0 :=
  finalNo h (x := 351) (by decide) (by decide) (by decide) (by decide)

private theorem f11 (h : (CompletesAt 6) m) : W m 503 4 1 :=
  finalYes h (x := 479) (by decide) (by decide) (by decide) (by decide)

private theorem f12 (h : (CompletesAt 6) m) : ¬ W m 425 4 3 :=
  finalNo h (x := 299) (by decide) (by decide) (by decide) (by decide)

private theorem f13 (h : (CompletesAt 6) m) : ¬ W m 437 4 2 :=
  finalNo h (x := 349) (by decide) (by decide) (by decide) (by decide)

private theorem f14 (h : (CompletesAt 6) m) : ¬ W m 485 4 2 :=
  finalNo h (x := 335) (by decide) (by decide) (by decide) (by decide)

private theorem f15 (h : (CompletesAt 6) m) : W m 485 4 3 :=
  finalYes h (x := 335) (by decide) (by decide) (by decide) (by decide)

private theorem f16 (h : (CompletesAt 6) m) : ¬ W m 489 4 2 :=
  finalNo h (x := 303) (by decide) (by decide) (by decide) (by decide)

private theorem f17 (h : (CompletesAt 6) m) : ¬ W m 180 4 4 :=
  finalNo h (x := 92) (by decide) (by decide) (by decide) (by decide)

private theorem f18 (h : (CompletesAt 6) m) : W m 180 4 5 :=
  finalYes h (x := 92) (by decide) (by decide) (by decide) (by decide)

private theorem f19 (h : (CompletesAt 6) m) : ¬ W m 487 4 1 :=
  finalNo h (x := 463) (by decide) (by decide) (by decide) (by decide)

private theorem f20 (h : (CompletesAt 6) m) : W m 487 4 2 :=
  finalYes h (x := 463) (by decide) (by decide) (by decide) (by decide)

private theorem f21 (h : (CompletesAt 6) m) : ¬ W m 257 4 4 :=
  finalNo h (x := 257) (by decide) (by decide) (by decide) (by decide)

private theorem f22 (h : (CompletesAt 6) m) : ¬ W m 257 4 5 :=
  finalNo h (x := 257) (by decide) (by decide) (by decide) (by decide)

private theorem f23 (h : (CompletesAt 6) m) : ¬ W m 257 4 6 :=
  finalNo h (x := 257) (by decide) (by decide) (by decide) (by decide)

private theorem f24 (h : (CompletesAt 6) m) : W m 502 4 2 :=
  finalYes h (x := 223) (by decide) (by decide) (by decide) (by decide)

private theorem f25 (h : (CompletesAt 6) m) : ¬ W m 388 4 5 :=
  finalNo h (x := 69) (by decide) (by decide) (by decide) (by decide)

private theorem f26 (h : (CompletesAt 6) m) : ¬ W m 388 4 4 :=
  finalNo h (x := 69) (by decide) (by decide) (by decide) (by decide)

private theorem f27 (h : (CompletesAt 6) m) : ¬ W m 505 4 1 :=
  finalNo h (x := 319) (by decide) (by decide) (by decide) (by decide)

private theorem f28 (h : (CompletesAt 6) m) : ¬ W m 493 4 1 :=
  finalNo h (x := 367) (by decide) (by decide) (by decide) (by decide)

private theorem f29 (h : (CompletesAt 6) m) : W m 493 4 2 :=
  finalYes h (x := 367) (by decide) (by decide) (by decide) (by decide)

private theorem f30 (h : (CompletesAt 6) m) : W m 492 4 3 :=
  finalYes h (x := 111) (by decide) (by decide) (by decide) (by decide)

private theorem f31 (h : (CompletesAt 6) m) : ¬ W m 492 4 2 :=
  finalNo h (x := 111) (by decide) (by decide) (by decide) (by decide)

private theorem f32 (h : (CompletesAt 6) m) : ¬ W m 488 4 3 :=
  finalNo h (x := 47) (by decide) (by decide) (by decide) (by decide)

private theorem f33 (h : (CompletesAt 6) m) : W m 488 4 4 :=
  finalYes h (x := 47) (by decide) (by decide) (by decide) (by decide)

private theorem f34 (h : (CompletesAt 6) m) : ¬ W m 305 4 3 :=
  finalNo h (x := 281) (by decide) (by decide) (by decide) (by decide)

private theorem f35 (h : (CompletesAt 6) m) : ¬ W m 305 4 4 :=
  finalNo h (x := 281) (by decide) (by decide) (by decide) (by decide)

private theorem f36 (h : (CompletesAt 6) m) : ¬ W m 444 4 2 :=
  finalNo h (x := 125) (by decide) (by decide) (by decide) (by decide)

private theorem f37 (h : (CompletesAt 6) m) : W m 494 4 2 :=
  finalYes h (x := 239) (by decide) (by decide) (by decide) (by decide)

private theorem f38 (h : (CompletesAt 6) m) : ¬ W m 481 4 3 :=
  finalNo h (x := 271) (by decide) (by decide) (by decide) (by decide)

private theorem f39 (h : (CompletesAt 6) m) : ¬ W m 297 4 4 :=
  finalNo h (x := 297) (by decide) (by decide) (by decide) (by decide)

private theorem f40 (h : (CompletesAt 6) m) : ¬ W m 312 4 4 :=
  finalNo h (x := 57) (by decide) (by decide) (by decide) (by decide)

private theorem f41 (h : (CompletesAt 6) m) : W m 312 4 5 :=
  finalYes h (x := 57) (by decide) (by decide) (by decide) (by decide)

private theorem f42 (h : (CompletesAt 6) m) : ¬ W m 429 4 2 :=
  finalNo h (x := 365) (by decide) (by decide) (by decide) (by decide)

private theorem f43 (h : (CompletesAt 6) m) : ¬ W m 453 4 3 :=
  finalNo h (x := 327) (by decide) (by decide) (by decide) (by decide)

private theorem f44 (h : (CompletesAt 6) m) : ¬ W m 132 4 6 :=
  finalNo h (x := 68) (by decide) (by decide) (by decide) (by decide)

private theorem f45 (h : (CompletesAt 6) m) : ¬ W m 385 4 4 :=
  finalNo h (x := 259) (by decide) (by decide) (by decide) (by decide)

private theorem f46 (h : (CompletesAt 6) m) : ¬ W m 385 4 5 :=
  finalNo h (x := 259) (by decide) (by decide) (by decide) (by decide)

private theorem f47 (h : (CompletesAt 6) m) : ¬ W m 296 4 5 :=
  finalNo h (x := 41) (by decide) (by decide) (by decide) (by decide)

private theorem f48 (h : (CompletesAt 6) m) : ¬ W m 486 4 2 :=
  finalNo h (x := 207) (by decide) (by decide) (by decide) (by decide)

private theorem f49 (h : (CompletesAt 6) m) : W m 486 4 3 :=
  finalYes h (x := 207) (by decide) (by decide) (by decide) (by decide)

private theorem f50 (h : (CompletesAt 6) m) : ¬ W m 449 4 4 :=
  finalNo h (x := 263) (by decide) (by decide) (by decide) (by decide)

private theorem f51 (h : (CompletesAt 6) m) : ¬ W m 389 4 3 :=
  finalNo h (x := 325) (by decide) (by decide) (by decide) (by decide)

private theorem f52 (h : (CompletesAt 6) m) : ¬ W m 389 4 4 :=
  finalNo h (x := 325) (by decide) (by decide) (by decide) (by decide)

private theorem f53 (h : (CompletesAt 6) m) : ¬ W m 455 4 2 :=
  finalNo h (x := 455) (by decide) (by decide) (by decide) (by decide)

private theorem f54 (h : (CompletesAt 6) m) : ¬ W m 230 4 3 :=
  finalNo h (x := 206) (by decide) (by decide) (by decide) (by decide)

private theorem f55 (h : (CompletesAt 6) m) : W m 495 4 1 :=
  finalYes h (x := 495) (by decide) (by decide) (by decide) (by decide)

private theorem f56 (h : (CompletesAt 6) m) : ¬ W m 198 4 4 :=
  finalNo h (x := 198) (by decide) (by decide) (by decide) (by decide)

private theorem f57 (h : (CompletesAt 6) m) : ¬ W m 428 4 3 :=
  finalNo h (x := 109) (by decide) (by decide) (by decide) (by decide)

private theorem f58 (h : (CompletesAt 6) m) : ¬ W m 416 4 5 :=
  finalNo h (x := 11) (by decide) (by decide) (by decide) (by decide)

private theorem f59 (h : (CompletesAt 6) m) : ¬ W m 497 4 2 :=
  finalNo h (x := 287) (by decide) (by decide) (by decide) (by decide)

private theorem f60 (h : (CompletesAt 6) m) : W m 497 4 3 :=
  finalYes h (x := 287) (by decide) (by decide) (by decide) (by decide)

private theorem b0 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 4) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b1 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 4) (a4 : ¬ E m t 3 4) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b2 {t : Nat} (lim : 2 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b3 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 3) (a3 : ¬ E m t 2 3) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b4 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 6) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b5 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 6) (a6 : ¬ E m t 5 6) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b6 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 6) : False := by
  omega

private theorem b7 {t : Nat} (lim : 3 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b8 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 6) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b9 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 1) (a1 : ¬ E m t 0 1) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b10 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 3) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) (a3 : ¬ E m t 0 3) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  have h3 : m.partner t 0 ≠ 3 := fun v => a3 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b11 {t : Nat} (lim : 0 ≤ m.partner t 1 ∧ m.partner t 1 < 1) (a0 : ¬ E m t 0 1) : False := by
  have h0 : m.partner t 1 ≠ 0 := fun v => a0 ((show E m t 1 0 from (edge m (by decide : 1 < 9)).mpr v))
  omega

private theorem b12 {t : Nat} (lim : 0 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a0 : ¬ E m t 0 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h0 : m.partner t 3 ≠ 0 := fun v => a0 ((show E m t 3 0 from (edge m (by decide : 3 < 9)).mpr v))
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b13 {t : Nat} (lim : 0 ≤ m.partner t 0 ∧ m.partner t 0 < 0) : False := by
  omega

private theorem b14 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 3) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b15 {t : Nat} (lim : 0 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a0 : ¬ E m t 0 2) (a1 : ¬ E m t 1 2) : False := by
  have h0 : m.partner t 2 ≠ 0 := fun v => a0 ((show E m t 2 0 from (edge m (by decide : 2 < 9)).mpr v))
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b16 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 3) : False := by
  omega

private theorem b17 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 4) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) (a3 : ¬ E m t 0 3) (a4 : ¬ E m t 0 4) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  have h3 : m.partner t 0 ≠ 3 := fun v => a3 ((edge m (by decide : 0 < 9)).mpr v)
  have h4 : m.partner t 0 ≠ 4 := fun v => a4 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b18 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 4) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b19 {t : Nat} (lim : 2 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a2 : ¬ E m t 2 3) : False := by
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b20 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 8) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) (a7 : ¬ E m t 3 7) (a8 : ¬ E m t 3 8) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  have h7 : m.partner t 3 ≠ 7 := fun v => a7 ((edge m (by decide : 3 < 9)).mpr v)
  have h8 : m.partner t 3 ≠ 8 := fun v => a8 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b21 {t : Nat} (lim : 2 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b22 {t : Nat} (lim : 0 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a0 : ¬ E m t 0 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h0 : m.partner t 4 ≠ 0 := fun v => a0 ((show E m t 4 0 from (edge m (by decide : 4 < 9)).mpr v))
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b23 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 7) (a6 : ¬ E m t 5 6) (a7 : ¬ E m t 5 7) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  have h7 : m.partner t 5 ≠ 7 := fun v => a7 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b24 {t : Nat} (lim : 1 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b25 {t : Nat} (lim : 1 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a1 : ¬ E m t 1 2) : False := by
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b26 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 6) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) (a6 : ¬ E m t 2 6) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  have h6 : m.partner t 2 ≠ 6 := fun v => a6 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b27 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 2) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b28 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 2) (a2 : ¬ E m t 1 2) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b29 {t : Nat} (lim : 3 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a3 : ¬ E m t 3 4) : False := by
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b30 {t : Nat} (lim : 1 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b31 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 4) : False := by
  omega

private theorem b32 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 7) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) (a7 : ¬ E m t 3 7) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  have h7 : m.partner t 3 ≠ 7 := fun v => a7 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b33 {t : Nat} (lim : 3 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a3 : ¬ E m t 3 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h3 : m.partner t 6 ≠ 3 := fun v => a3 ((show E m t 6 3 from (edge m (by decide : 6 < 9)).mpr v))
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b34 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 5) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b35 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 5) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) (a3 : ¬ E m t 0 3) (a4 : ¬ E m t 0 4) (a5 : ¬ E m t 0 5) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  have h3 : m.partner t 0 ≠ 3 := fun v => a3 ((edge m (by decide : 0 < 9)).mpr v)
  have h4 : m.partner t 0 ≠ 4 := fun v => a4 ((edge m (by decide : 0 < 9)).mpr v)
  have h5 : m.partner t 0 ≠ 5 := fun v => a5 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b36 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 5) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b37 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 5) (a5 : ¬ E m t 4 5) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b38 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 8) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) (a5 : ¬ E m t 1 5) (a6 : ¬ E m t 1 6) (a7 : ¬ E m t 1 7) (a8 : ¬ E m t 1 8) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  have h5 : m.partner t 1 ≠ 5 := fun v => a5 ((edge m (by decide : 1 < 9)).mpr v)
  have h6 : m.partner t 1 ≠ 6 := fun v => a6 ((edge m (by decide : 1 < 9)).mpr v)
  have h7 : m.partner t 1 ≠ 7 := fun v => a7 ((edge m (by decide : 1 < 9)).mpr v)
  have h8 : m.partner t 1 ≠ 8 := fun v => a8 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b39 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 8) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) (a6 : ¬ E m t 2 6) (a7 : ¬ E m t 2 7) (a8 : ¬ E m t 2 8) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  have h6 : m.partner t 2 ≠ 6 := fun v => a6 ((edge m (by decide : 2 < 9)).mpr v)
  have h7 : m.partner t 2 ≠ 7 := fun v => a7 ((edge m (by decide : 2 < 9)).mpr v)
  have h8 : m.partner t 2 ≠ 8 := fun v => a8 ((edge m (by decide : 2 < 9)).mpr v)
  omega

variable (h : (CompletesAt 6) m)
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

theorem c11 : E m 0 0 1 → E m 0 1 7 → False :=
  fun a0 a1 => X 1 0 7 0 lt19 (by decide) a0 a1

theorem c12 : E m 0 0 1 → E m 0 1 8 → False :=
  fun a0 a1 => X 1 0 8 0 lt19 (by decide) a0 a1

theorem c13 : E m 0 1 3 → E m 0 1 4 → False :=
  fun a0 a1 => X 1 3 4 0 lt19 (by decide) a0 a1

theorem c14 : E m 0 0 2 → E m 0 2 3 → False :=
  fun a0 a1 => X 2 0 3 0 lt29 (by decide) a0 a1

theorem c15 : E m 0 0 2 → E m 0 2 4 → False :=
  fun a0 a1 => X 2 0 4 0 lt29 (by decide) a0 a1

theorem c16 : E m 0 0 2 → E m 0 2 5 → False :=
  fun a0 a1 => X 2 0 5 0 lt29 (by decide) a0 a1

theorem c17 : E m 0 0 2 → E m 0 2 6 → False :=
  fun a0 a1 => X 2 0 6 0 lt29 (by decide) a0 a1

theorem c18 : E m 0 2 3 → E m 0 2 4 → False :=
  fun a0 a1 => X 2 3 4 0 lt29 (by decide) a0 a1

theorem c19 : E m 0 0 3 → E m 0 1 3 → False :=
  fun a0 a1 => X 3 0 1 0 lt39 (by decide) a0 a1

theorem c20 : E m 0 0 3 → E m 0 2 3 → False :=
  fun a0 a1 => X 3 0 2 0 lt39 (by decide) a0 a1

theorem c21 : E m 0 0 3 → E m 0 3 4 → False :=
  fun a0 a1 => X 3 0 4 0 lt39 (by decide) a0 a1

theorem c22 : E m 0 0 3 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 0 5 0 lt39 (by decide) a0 a1

theorem c23 : E m 0 0 3 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 0 6 0 lt39 (by decide) a0 a1

theorem c24 : E m 0 1 3 → E m 0 3 4 → False :=
  fun a0 a1 => X 3 1 4 0 lt39 (by decide) a0 a1

theorem c25 : E m 0 1 3 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 1 5 0 lt39 (by decide) a0 a1

theorem c26 : E m 0 1 3 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 1 6 0 lt39 (by decide) a0 a1

theorem c27 : E m 0 1 3 → E m 0 3 7 → False :=
  fun a0 a1 => X 3 1 7 0 lt39 (by decide) a0 a1

theorem c28 : E m 0 2 3 → E m 0 3 4 → False :=
  fun a0 a1 => X 3 2 4 0 lt39 (by decide) a0 a1

theorem c29 : E m 0 0 4 → E m 0 1 4 → False :=
  fun a0 a1 => X 4 0 1 0 lt49 (by decide) a0 a1

theorem c30 : E m 0 0 4 → E m 0 2 4 → False :=
  fun a0 a1 => X 4 0 2 0 lt49 (by decide) a0 a1

theorem c31 : E m 0 0 4 → E m 0 3 4 → False :=
  fun a0 a1 => X 4 0 3 0 lt49 (by decide) a0 a1

theorem c32 : E m 0 1 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 1 6 0 lt49 (by decide) a0 a1

theorem c33 : E m 0 2 4 → E m 0 3 4 → False :=
  fun a0 a1 => X 4 2 3 0 lt49 (by decide) a0 a1

theorem c34 : E m 1 0 2 → E m 1 0 3 → False :=
  fun a0 a1 => X 0 2 3 1 lt09 (by decide) a0 a1

theorem c35 : E m 1 0 1 → E m 1 1 2 → False :=
  fun a0 a1 => X 1 0 2 1 lt19 (by decide) a0 a1

theorem c36 : E m 1 0 1 → E m 1 1 4 → False :=
  fun a0 a1 => X 1 0 4 1 lt19 (by decide) a0 a1

theorem c37 : E m 1 1 2 → E m 1 1 3 → False :=
  fun a0 a1 => X 1 2 3 1 lt19 (by decide) a0 a1

theorem c38 : E m 1 0 2 → E m 1 1 2 → False :=
  fun a0 a1 => X 2 0 1 1 lt29 (by decide) a0 a1

theorem c39 : E m 1 0 2 → E m 1 2 4 → False :=
  fun a0 a1 => X 2 0 4 1 lt29 (by decide) a0 a1

theorem c40 : E m 1 0 2 → E m 1 2 5 → False :=
  fun a0 a1 => X 2 0 5 1 lt29 (by decide) a0 a1

theorem c41 : E m 1 0 2 → E m 1 2 6 → False :=
  fun a0 a1 => X 2 0 6 1 lt29 (by decide) a0 a1

theorem c42 : E m 1 1 2 → E m 1 2 3 → False :=
  fun a0 a1 => X 2 1 3 1 lt29 (by decide) a0 a1

theorem c43 : E m 1 1 2 → E m 1 2 4 → False :=
  fun a0 a1 => X 2 1 4 1 lt29 (by decide) a0 a1

theorem c44 : E m 1 1 2 → E m 1 2 5 → False :=
  fun a0 a1 => X 2 1 5 1 lt29 (by decide) a0 a1

theorem c45 : E m 1 1 2 → E m 1 2 6 → False :=
  fun a0 a1 => X 2 1 6 1 lt29 (by decide) a0 a1

theorem c46 : E m 1 2 3 → E m 1 2 4 → False :=
  fun a0 a1 => X 2 3 4 1 lt29 (by decide) a0 a1

theorem c47 : E m 1 0 3 → E m 1 1 3 → False :=
  fun a0 a1 => X 3 0 1 1 lt39 (by decide) a0 a1

theorem c48 : E m 1 0 3 → E m 1 2 3 → False :=
  fun a0 a1 => X 3 0 2 1 lt39 (by decide) a0 a1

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

theorem c59 : E m 1 2 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 2 4 1 lt39 (by decide) a0 a1

theorem c60 : E m 1 2 3 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 2 5 1 lt39 (by decide) a0 a1

theorem c61 : E m 1 2 3 → E m 1 3 6 → False :=
  fun a0 a1 => X 3 2 6 1 lt39 (by decide) a0 a1

theorem c62 : E m 1 2 3 → E m 1 3 7 → False :=
  fun a0 a1 => X 3 2 7 1 lt39 (by decide) a0 a1

theorem c63 : E m 1 2 3 → E m 1 3 8 → False :=
  fun a0 a1 => X 3 2 8 1 lt39 (by decide) a0 a1

theorem c64 : E m 1 0 4 → E m 1 3 4 → False :=
  fun a0 a1 => X 4 0 3 1 lt49 (by decide) a0 a1

theorem c65 : E m 1 1 4 → E m 1 3 4 → False :=
  fun a0 a1 => X 4 1 3 1 lt49 (by decide) a0 a1

theorem c66 : E m 1 2 4 → E m 1 3 4 → False :=
  fun a0 a1 => X 4 2 3 1 lt49 (by decide) a0 a1

theorem c67 : E m 2 0 1 → E m 2 0 3 → False :=
  fun a0 a1 => X 0 1 3 2 lt09 (by decide) a0 a1

theorem c68 : E m 2 0 2 → E m 2 0 3 → False :=
  fun a0 a1 => X 0 2 3 2 lt09 (by decide) a0 a1

theorem c69 : E m 2 0 1 → E m 2 1 2 → False :=
  fun a0 a1 => X 1 0 2 2 lt19 (by decide) a0 a1

theorem c70 : E m 2 0 1 → E m 2 1 3 → False :=
  fun a0 a1 => X 1 0 3 2 lt19 (by decide) a0 a1

theorem c71 : E m 2 1 2 → E m 2 1 3 → False :=
  fun a0 a1 => X 1 2 3 2 lt19 (by decide) a0 a1

theorem c72 : E m 2 0 2 → E m 2 1 2 → False :=
  fun a0 a1 => X 2 0 1 2 lt29 (by decide) a0 a1

theorem c73 : E m 2 0 2 → E m 2 2 4 → False :=
  fun a0 a1 => X 2 0 4 2 lt29 (by decide) a0 a1

theorem c74 : E m 2 0 2 → E m 2 2 5 → False :=
  fun a0 a1 => X 2 0 5 2 lt29 (by decide) a0 a1

theorem c75 : E m 2 0 2 → E m 2 2 6 → False :=
  fun a0 a1 => X 2 0 6 2 lt29 (by decide) a0 a1

theorem c76 : E m 2 0 2 → E m 2 2 7 → False :=
  fun a0 a1 => X 2 0 7 2 lt29 (by decide) a0 a1

theorem c77 : E m 2 0 2 → E m 2 2 8 → False :=
  fun a0 a1 => X 2 0 8 2 lt29 (by decide) a0 a1

theorem c78 : E m 2 1 2 → E m 2 2 3 → False :=
  fun a0 a1 => X 2 1 3 2 lt29 (by decide) a0 a1

theorem c79 : E m 2 1 2 → E m 2 2 4 → False :=
  fun a0 a1 => X 2 1 4 2 lt29 (by decide) a0 a1

theorem c80 : E m 2 1 2 → E m 2 2 5 → False :=
  fun a0 a1 => X 2 1 5 2 lt29 (by decide) a0 a1

theorem c81 : E m 2 1 2 → E m 2 2 6 → False :=
  fun a0 a1 => X 2 1 6 2 lt29 (by decide) a0 a1

theorem c82 : E m 2 0 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 0 4 2 lt39 (by decide) a0 a1

theorem c83 : E m 2 0 3 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 0 5 2 lt39 (by decide) a0 a1

theorem c84 : E m 2 0 3 → E m 2 3 6 → False :=
  fun a0 a1 => X 3 0 6 2 lt39 (by decide) a0 a1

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

theorem c90 : E m 2 2 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 2 4 2 lt39 (by decide) a0 a1

theorem c91 : E m 2 2 3 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 2 5 2 lt39 (by decide) a0 a1

theorem c92 : E m 2 2 3 → E m 2 3 6 → False :=
  fun a0 a1 => X 3 2 6 2 lt39 (by decide) a0 a1

theorem c93 : E m 2 2 3 → E m 2 3 7 → False :=
  fun a0 a1 => X 3 2 7 2 lt39 (by decide) a0 a1

theorem c94 : E m 2 3 4 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 4 5 2 lt39 (by decide) a0 a1

theorem c95 : E m 2 0 4 → E m 2 2 4 → False :=
  fun a0 a1 => X 4 0 2 2 lt49 (by decide) a0 a1

theorem c96 : E m 2 0 4 → E m 2 3 4 → False :=
  fun a0 a1 => X 4 0 3 2 lt49 (by decide) a0 a1

theorem c97 : E m 2 1 4 → E m 2 3 4 → False :=
  fun a0 a1 => X 4 1 3 2 lt49 (by decide) a0 a1

theorem c98 : E m 2 2 4 → E m 2 3 4 → False :=
  fun a0 a1 => X 4 2 3 2 lt49 (by decide) a0 a1

theorem c99 : E m 2 3 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 3 5 2 lt49 (by decide) a0 a1

theorem c100 : E m 3 0 1 → E m 3 0 2 → False :=
  fun a0 a1 => X 0 1 2 3 lt09 (by decide) a0 a1

theorem c101 : E m 3 0 1 → E m 3 1 2 → False :=
  fun a0 a1 => X 1 0 2 3 lt19 (by decide) a0 a1

theorem c102 : E m 3 0 1 → E m 3 1 3 → False :=
  fun a0 a1 => X 1 0 3 3 lt19 (by decide) a0 a1

theorem c103 : E m 3 1 2 → E m 3 1 3 → False :=
  fun a0 a1 => X 1 2 3 3 lt19 (by decide) a0 a1

theorem c104 : E m 3 1 2 → E m 3 2 3 → False :=
  fun a0 a1 => X 2 1 3 3 lt29 (by decide) a0 a1

theorem c105 : E m 3 1 2 → E m 3 2 4 → False :=
  fun a0 a1 => X 2 1 4 3 lt29 (by decide) a0 a1

theorem c106 : E m 3 1 2 → E m 3 2 5 → False :=
  fun a0 a1 => X 2 1 5 3 lt29 (by decide) a0 a1

theorem c107 : E m 3 1 2 → E m 3 2 6 → False :=
  fun a0 a1 => X 2 1 6 3 lt29 (by decide) a0 a1

theorem c108 : E m 3 2 3 → E m 3 2 5 → False :=
  fun a0 a1 => X 2 3 5 3 lt29 (by decide) a0 a1

theorem c109 : E m 3 0 3 → E m 3 3 4 → False :=
  fun a0 a1 => X 3 0 4 3 lt39 (by decide) a0 a1

theorem c110 : E m 3 1 3 → E m 3 2 3 → False :=
  fun a0 a1 => X 3 1 2 3 lt39 (by decide) a0 a1

theorem c111 : E m 3 1 3 → E m 3 3 4 → False :=
  fun a0 a1 => X 3 1 4 3 lt39 (by decide) a0 a1

theorem c112 : E m 3 2 3 → E m 3 3 4 → False :=
  fun a0 a1 => X 3 2 4 3 lt39 (by decide) a0 a1

theorem c113 : E m 3 2 3 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 2 5 3 lt39 (by decide) a0 a1

theorem c114 : E m 3 3 4 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 4 5 3 lt39 (by decide) a0 a1

theorem c115 : E m 3 3 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 3 5 3 lt49 (by decide) a0 a1

theorem c116 : E m 3 4 6 → E m 3 5 6 → False :=
  fun a0 a1 => X 6 4 5 3 lt69 (by decide) a0 a1

theorem c117 : E m 0 2 3 → ¬ W m 484 1 3 → False :=
  fun a0 a1 => G3 484 0 2 3 lt23 lt39 a0 a1 rfl

theorem c118 : E m 0 3 4 → W m 484 1 4 → False :=
  fun a0 a1 => G5 484 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c119 : ¬ W m 484 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b0 (t := 0) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c120 : E m 1 2 3 → ¬ W m 484 2 3 → W m 484 1 2 → False :=
  fun a0 a1 a2 => G3 484 1 2 3 lt23 lt39 a0 a1 a2

theorem c121 : E m 1 2 3 → ¬ W m 484 2 3 → W m 484 1 3 → False :=
  fun a0 a1 a2 => G4 484 1 2 3 lt23 lt39 a0 a1 a2

theorem c122 : W m 484 1 2 → ¬ W m 484 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b0 (t := 1) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c123 : W m 484 1 3 → ¬ W m 484 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b1 (t := 1) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c124 : ¬ W m 484 1 4 → W m 484 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b2 (t := 1) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c125 : E m 2 2 3 → ¬ W m 484 3 3 → W m 484 2 2 → False :=
  fun a0 a1 a2 => G3 484 2 2 3 lt23 lt39 a0 a1 a2

theorem c126 : W m 484 2 2 → ¬ W m 484 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b0 (t := 2) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c127 : W m 484 2 3 → ¬ W m 484 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b1 (t := 2) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c128 : ¬ W m 484 2 4 → W m 484 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b2 (t := 2) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c129 : E m 3 2 3 → W m 484 3 2 → False :=
  fun a0 a1 => G3 484 3 2 3 lt23 lt39 a0 (f0 h) a1

theorem c130 : E m 3 2 3 → W m 484 3 3 → False :=
  fun a0 a1 => G4 484 3 2 3 lt23 lt39 a0 (f0 h) a1

theorem c131 : W m 484 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b1 (t := 3) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 (f0 h)) a1

theorem c132 : ¬ W m 484 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b2 (t := 3) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 (f1 h)) a1 a2

theorem c133 : E m 0 0 1 → ¬ W m 313 1 1 → False :=
  fun a0 a1 => G3 313 0 0 1 lt01 lt19 a0 a1 rfl

theorem c134 : E m 0 0 4 → ¬ W m 313 1 0 → False :=
  fun a0 a1 => G2 313 0 0 4 lt04 lt49 a0 a1 rfl rfl

theorem c135 : E m 0 1 3 → ¬ W m 313 1 3 → False :=
  fun a0 a1 => G4 313 0 1 3 lt13 lt39 a0 a1 rfl

theorem c136 : E m 0 2 3 → ¬ W m 313 1 3 → False :=
  fun a0 a1 => G4 313 0 2 3 lt23 lt39 a0 a1 rfl

theorem c137 : E m 0 3 4 → ¬ W m 313 1 3 → False :=
  fun a0 a1 => G2 313 0 3 4 lt34 lt49 a0 a1 rfl rfl

theorem c138 : E m 1 0 1 → ¬ W m 313 2 1 → W m 313 1 0 → False :=
  fun a0 a1 a2 => G3 313 1 0 1 lt01 lt19 a0 a1 a2

theorem c139 : E m 1 0 2 → ¬ W m 313 2 2 → W m 313 1 0 → False :=
  fun a0 a1 a2 => G3 313 1 0 2 lt02 lt29 a0 a1 a2

theorem c140 : E m 1 0 3 → ¬ W m 313 2 0 → W m 313 1 0 → W m 313 1 3 → False :=
  fun a0 a1 a2 a3 => G2 313 1 0 3 lt03 lt39 a0 a1 a2 a3

theorem c141 : E m 1 0 3 → ¬ W m 313 2 3 → W m 313 1 3 → False :=
  fun a0 a1 a2 => G4 313 1 0 3 lt03 lt39 a0 a1 a2

theorem c142 : E m 1 1 2 → ¬ W m 313 2 2 → W m 313 1 1 → False :=
  fun a0 a1 a2 => G3 313 1 1 2 lt12 lt29 a0 a1 a2

theorem c143 : E m 1 1 3 → ¬ W m 313 2 1 → W m 313 1 1 → W m 313 1 3 → False :=
  fun a0 a1 a2 a3 => G2 313 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c144 : E m 1 1 3 → ¬ W m 313 2 3 → W m 313 1 1 → False :=
  fun a0 a1 a2 => G3 313 1 1 3 lt13 lt39 a0 a1 a2

theorem c145 : E m 1 1 3 → ¬ W m 313 2 3 → W m 313 1 3 → False :=
  fun a0 a1 a2 => G4 313 1 1 3 lt13 lt39 a0 a1 a2

theorem c146 : E m 2 0 1 → ¬ W m 313 3 1 → W m 313 2 0 → False :=
  fun a0 a1 a2 => G3 313 2 0 1 lt01 lt19 a0 a1 a2

theorem c147 : E m 2 0 2 → ¬ W m 313 3 2 → W m 313 2 2 → False :=
  fun a0 a1 a2 => G4 313 2 0 2 lt02 lt29 a0 a1 a2

theorem c148 : E m 2 0 3 → ¬ W m 313 3 3 → W m 313 2 3 → False :=
  fun a0 a1 a2 => G4 313 2 0 3 lt03 lt39 a0 a1 a2

theorem c149 : E m 2 1 2 → ¬ W m 313 3 2 → W m 313 2 1 → False :=
  fun a0 a1 a2 => G3 313 2 1 2 lt12 lt29 a0 a1 a2

theorem c150 : E m 2 1 3 → ¬ W m 313 3 1 → W m 313 2 1 → W m 313 2 3 → False :=
  fun a0 a1 a2 a3 => G2 313 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c151 : E m 2 2 3 → ¬ W m 313 3 3 → W m 313 2 2 → False :=
  fun a0 a1 a2 => G3 313 2 2 3 lt23 lt39 a0 a1 a2

theorem c152 : E m 2 2 3 → ¬ W m 313 3 3 → W m 313 2 3 → False :=
  fun a0 a1 a2 => G4 313 2 2 3 lt23 lt39 a0 a1 a2

theorem c153 : E m 3 0 3 → W m 313 3 3 → False :=
  fun a0 a1 => G4 313 3 0 3 lt03 lt39 a0 (f2 h) a1

theorem c154 : E m 3 1 2 → W m 313 3 1 → False :=
  fun a0 a1 => G3 313 3 1 2 lt12 lt29 a0 (f3 h) a1

theorem c155 : E m 3 1 3 → W m 313 3 3 → False :=
  fun a0 a1 => G4 313 3 1 3 lt13 lt39 a0 (f2 h) a1

theorem c156 : E m 3 2 3 → W m 313 3 2 → False :=
  fun a0 a1 => G3 313 3 2 3 lt23 lt39 a0 (f2 h) a1

theorem c157 : E m 3 2 3 → W m 313 3 3 → False :=
  fun a0 a1 => G4 313 3 2 3 lt23 lt39 a0 (f2 h) a1

theorem c158 : ¬ W m 500 1 2 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b3 (t := 0) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) rfl a0) a1

theorem c159 : W m 500 1 2 → ¬ W m 500 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b3 (t := 1) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c160 : W m 500 2 2 → ¬ W m 500 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b3 (t := 2) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c161 : W m 500 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b3 (t := 3) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 (f4 h)) a1

theorem c162 : E m 0 4 6 → W m 424 1 6 → False :=
  fun a0 a1 => G5 424 0 4 6 lt46 lt69 a0 a1 bitZero bitZero

theorem c163 : E m 0 5 6 → ¬ W m 424 1 6 → False :=
  fun a0 a1 => G3 424 0 5 6 lt56 lt69 a0 a1 rfl

theorem c164 : ¬ W m 424 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → False :=
  fun a0 a1 a2 a3 => b4 (t := 0) (drops (r := 424) (i := 3) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c165 : ¬ W m 424 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b5 (t := 0) (drops (r := 424) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c166 : E m 1 3 5 → ¬ W m 424 2 3 → W m 424 1 3 → W m 424 1 5 → False :=
  fun a0 a1 a2 a3 => G2 424 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c167 : E m 1 5 6 → W m 424 2 5 → ¬ W m 424 1 6 → False :=
  fun a0 a1 a2 => G1 424 1 5 6 lt56 lt69 a0 a1 a2

theorem c168 : W m 424 1 3 → ¬ W m 424 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 1) (drops (r := 424) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c169 : W m 424 1 6 → ¬ W m 424 2 6 → False :=
  fun a0 a1 => b6 (t := 1) (drops (r := 424) (i := 6) (b := 6) (by decide) (by decide) a0 a1)

theorem c170 : E m 2 3 4 → ¬ W m 424 3 4 → W m 424 2 3 → False :=
  fun a0 a1 a2 => G3 424 2 3 4 lt34 lt49 a0 a1 a2

theorem c171 : E m 2 5 6 → ¬ W m 424 3 6 → W m 424 2 5 → False :=
  fun a0 a1 a2 => G3 424 2 5 6 lt56 lt69 a0 a1 a2

theorem c172 : W m 424 2 3 → ¬ W m 424 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 2) (drops (r := 424) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c173 : ¬ W m 424 2 5 → W m 424 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b7 (t := 2) (rises (r := 424) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c174 : W m 424 2 6 → ¬ W m 424 3 6 → False :=
  fun a0 a1 => b6 (t := 2) (drops (r := 424) (i := 6) (b := 6) (by decide) (by decide) a0 a1)

theorem c175 : E m 3 3 4 → W m 424 3 3 → False :=
  fun a0 a1 => G3 424 3 3 4 lt34 lt49 a0 (f5 h) a1

theorem c176 : E m 3 4 6 → W m 424 3 4 → W m 424 3 6 → False :=
  fun a0 a1 a2 => G2 424 3 4 6 lt46 lt69 a0 (f5 h) a1 a2

theorem c177 : W m 424 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b8 (t := 3) (drops (r := 424) (i := 4) (b := 6) (by decide) (by decide) a0 (f5 h)) a1 a2

theorem c178 : ¬ W m 424 3 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 => b7 (t := 3) (rises (r := 424) (i := 5) (b := 3) (by decide) (by decide) a0 (f6 h)) a1 a2

theorem c179 : ¬ W m 509 1 0 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b9 (t := 0) (drops (r := 509) (i := 0) (b := 1) (by decide) (by decide) rfl a0) a1

theorem c180 : W m 509 1 0 → ¬ W m 509 2 0 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b9 (t := 1) (drops (r := 509) (i := 0) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c181 : W m 509 2 0 → ¬ W m 509 3 0 → ¬ E m 2 0 1 → False :=
  fun a0 a1 a2 => b9 (t := 2) (drops (r := 509) (i := 0) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c182 : W m 509 3 0 → ¬ E m 3 0 1 → False :=
  fun a0 a1 => b9 (t := 3) (drops (r := 509) (i := 0) (b := 1) (by decide) (by decide) a0 (f7 h)) a1

theorem c183 : E m 0 0 1 → W m 501 1 0 → False :=
  fun a0 a1 => G1 501 0 0 1 lt01 lt19 a0 a1 bitZero

theorem c184 : E m 0 0 1 → ¬ W m 501 1 1 → False :=
  fun a0 a1 => G3 501 0 0 1 lt01 lt19 a0 a1 rfl

theorem c185 : E m 0 0 2 → ¬ W m 501 1 0 → False :=
  fun a0 a1 => G2 501 0 0 2 lt02 lt29 a0 a1 rfl rfl

theorem c186 : E m 0 0 2 → ¬ W m 501 1 2 → False :=
  fun a0 a1 => G3 501 0 0 2 lt02 lt29 a0 a1 rfl

theorem c187 : E m 0 0 3 → ¬ W m 501 1 3 → False :=
  fun a0 a1 => G3 501 0 0 3 lt03 lt39 a0 a1 rfl

theorem c188 : E m 0 1 2 → ¬ W m 501 1 2 → False :=
  fun a0 a1 => G4 501 0 1 2 lt12 lt29 a0 a1 rfl

theorem c189 : E m 0 1 3 → W m 501 1 3 → False :=
  fun a0 a1 => G5 501 0 1 3 lt13 lt39 a0 a1 bitZero bitZero

theorem c190 : E m 0 2 3 → W m 501 1 2 → False :=
  fun a0 a1 => G1 501 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c191 : E m 0 2 3 → ¬ W m 501 1 3 → False :=
  fun a0 a1 => G3 501 0 2 3 lt23 lt39 a0 a1 rfl

theorem c192 : ¬ W m 501 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → False :=
  fun a0 a1 a2 a3 => b10 (t := 0) (drops (r := 501) (i := 0) (b := 3) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c193 : W m 501 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b11 (t := 0) (rises (r := 501) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c194 : ¬ W m 501 1 2 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b3 (t := 0) (drops (r := 501) (i := 2) (b := 3) (by decide) (by decide) rfl a0) a1

theorem c195 : W m 501 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b12 (t := 0) (rises (r := 501) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c196 : E m 1 0 1 → W m 501 2 0 → ¬ W m 501 1 1 → False :=
  fun a0 a1 a2 => G1 501 1 0 1 lt01 lt19 a0 a1 a2

theorem c197 : E m 1 0 1 → ¬ W m 501 2 1 → W m 501 1 0 → False :=
  fun a0 a1 a2 => G3 501 1 0 1 lt01 lt19 a0 a1 a2

theorem c198 : E m 1 0 2 → ¬ W m 501 2 2 → W m 501 1 0 → False :=
  fun a0 a1 a2 => G3 501 1 0 2 lt02 lt29 a0 a1 a2

theorem c199 : E m 1 0 2 → W m 501 2 2 → ¬ W m 501 1 0 → ¬ W m 501 1 2 → False :=
  fun a0 a1 a2 a3 => G5 501 1 0 2 lt02 lt29 a0 a1 a2 a3

theorem c200 : E m 1 0 3 → ¬ W m 501 2 3 → W m 501 1 0 → False :=
  fun a0 a1 a2 => G3 501 1 0 3 lt03 lt39 a0 a1 a2

theorem c201 : E m 1 0 3 → W m 501 2 3 → ¬ W m 501 1 0 → ¬ W m 501 1 3 → False :=
  fun a0 a1 a2 a3 => G5 501 1 0 3 lt03 lt39 a0 a1 a2 a3

theorem c202 : E m 1 1 2 → W m 501 2 1 → ¬ W m 501 1 1 → False :=
  fun a0 a1 a2 => G0 501 1 1 2 lt12 lt29 a0 a1 a2

theorem c203 : E m 1 1 2 → ¬ W m 501 2 2 → W m 501 1 1 → False :=
  fun a0 a1 a2 => G3 501 1 1 2 lt12 lt29 a0 a1 a2

theorem c204 : E m 1 1 2 → ¬ W m 501 2 2 → W m 501 1 2 → False :=
  fun a0 a1 a2 => G4 501 1 1 2 lt12 lt29 a0 a1 a2

theorem c205 : E m 1 1 2 → W m 501 2 2 → ¬ W m 501 1 1 → ¬ W m 501 1 2 → False :=
  fun a0 a1 a2 a3 => G5 501 1 1 2 lt12 lt29 a0 a1 a2 a3

theorem c206 : E m 1 1 3 → ¬ W m 501 2 3 → W m 501 1 1 → False :=
  fun a0 a1 a2 => G3 501 1 1 3 lt13 lt39 a0 a1 a2

theorem c207 : E m 1 1 3 → W m 501 2 3 → ¬ W m 501 1 1 → ¬ W m 501 1 3 → False :=
  fun a0 a1 a2 a3 => G5 501 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c208 : E m 1 2 3 → W m 501 2 2 → ¬ W m 501 1 2 → False :=
  fun a0 a1 a2 => G0 501 1 2 3 lt23 lt39 a0 a1 a2

theorem c209 : E m 1 2 3 → W m 501 2 2 → ¬ W m 501 1 3 → False :=
  fun a0 a1 a2 => G1 501 1 2 3 lt23 lt39 a0 a1 a2

theorem c210 : E m 1 2 3 → ¬ W m 501 2 2 → W m 501 1 2 → W m 501 1 3 → False :=
  fun a0 a1 a2 a3 => G2 501 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c211 : E m 1 2 3 → ¬ W m 501 2 3 → W m 501 1 2 → False :=
  fun a0 a1 a2 => G3 501 1 2 3 lt23 lt39 a0 a1 a2

theorem c212 : W m 501 1 0 → ¬ W m 501 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → ¬ E m 1 0 3 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 1) (drops (r := 501) (i := 0) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c213 : ¬ W m 501 1 0 → W m 501 2 0 → False :=
  fun a0 a1 => b13 (t := 1) (rises (r := 501) (i := 0) (b := 0) (by decide) (by decide) a0 a1)

theorem c214 : W m 501 1 1 → ¬ W m 501 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → False :=
  fun a0 a1 a2 a3 => b14 (t := 1) (drops (r := 501) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c215 : ¬ W m 501 1 1 → W m 501 2 1 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b11 (t := 1) (rises (r := 501) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c216 : W m 501 1 2 → ¬ W m 501 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b3 (t := 1) (drops (r := 501) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c217 : ¬ W m 501 1 2 → W m 501 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b15 (t := 1) (rises (r := 501) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c218 : W m 501 1 3 → ¬ W m 501 2 3 → False :=
  fun a0 a1 => b16 (t := 1) (drops (r := 501) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c219 : ¬ W m 501 1 3 → W m 501 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b12 (t := 1) (rises (r := 501) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c220 : E m 2 0 1 → ¬ W m 501 3 1 → W m 501 2 0 → False :=
  fun a0 a1 a2 => G3 501 2 0 1 lt01 lt19 a0 a1 a2

theorem c221 : E m 2 0 2 → ¬ W m 501 3 2 → W m 501 2 2 → False :=
  fun a0 a1 a2 => G4 501 2 0 2 lt02 lt29 a0 a1 a2

theorem c222 : E m 2 0 2 → W m 501 3 2 → ¬ W m 501 2 0 → ¬ W m 501 2 2 → False :=
  fun a0 a1 a2 a3 => G5 501 2 0 2 lt02 lt29 a0 a1 a2 a3

theorem c223 : E m 2 0 3 → ¬ W m 501 3 0 → W m 501 2 0 → W m 501 2 3 → False :=
  fun a0 a1 a2 a3 => G2 501 2 0 3 lt03 lt39 a0 a1 a2 a3

theorem c224 : E m 2 0 3 → W m 501 3 3 → ¬ W m 501 2 0 → ¬ W m 501 2 3 → False :=
  fun a0 a1 a2 a3 => G5 501 2 0 3 lt03 lt39 a0 a1 a2 a3

theorem c225 : E m 2 1 2 → W m 501 3 1 → ¬ W m 501 2 2 → False :=
  fun a0 a1 a2 => G1 501 2 1 2 lt12 lt29 a0 a1 a2

theorem c226 : E m 2 1 2 → ¬ W m 501 3 1 → W m 501 2 1 → W m 501 2 2 → False :=
  fun a0 a1 a2 a3 => G2 501 2 1 2 lt12 lt29 a0 a1 a2 a3

theorem c227 : E m 2 1 2 → ¬ W m 501 3 2 → W m 501 2 2 → False :=
  fun a0 a1 a2 => G4 501 2 1 2 lt12 lt29 a0 a1 a2

theorem c228 : E m 2 1 2 → W m 501 3 2 → ¬ W m 501 2 1 → ¬ W m 501 2 2 → False :=
  fun a0 a1 a2 a3 => G5 501 2 1 2 lt12 lt29 a0 a1 a2 a3

theorem c229 : E m 2 1 3 → ¬ W m 501 3 1 → W m 501 2 1 → W m 501 2 3 → False :=
  fun a0 a1 a2 a3 => G2 501 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c230 : E m 2 1 3 → W m 501 3 3 → ¬ W m 501 2 1 → ¬ W m 501 2 3 → False :=
  fun a0 a1 a2 a3 => G5 501 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c231 : E m 2 2 3 → W m 501 3 2 → ¬ W m 501 2 2 → False :=
  fun a0 a1 a2 => G0 501 2 2 3 lt23 lt39 a0 a1 a2

theorem c232 : E m 2 2 3 → W m 501 3 2 → ¬ W m 501 2 3 → False :=
  fun a0 a1 a2 => G1 501 2 2 3 lt23 lt39 a0 a1 a2

theorem c233 : E m 2 2 3 → ¬ W m 501 3 2 → W m 501 2 2 → W m 501 2 3 → False :=
  fun a0 a1 a2 a3 => G2 501 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c234 : E m 2 2 3 → ¬ W m 501 3 3 → W m 501 2 2 → False :=
  fun a0 a1 a2 => G3 501 2 2 3 lt23 lt39 a0 a1 a2

theorem c235 : W m 501 2 0 → ¬ W m 501 3 0 → ¬ E m 2 0 1 → ¬ E m 2 0 2 → ¬ E m 2 0 3 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 2) (drops (r := 501) (i := 0) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c236 : ¬ W m 501 2 0 → W m 501 3 0 → False :=
  fun a0 a1 => b13 (t := 2) (rises (r := 501) (i := 0) (b := 0) (by decide) (by decide) a0 a1)

theorem c237 : W m 501 2 1 → ¬ W m 501 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → False :=
  fun a0 a1 a2 a3 => b14 (t := 2) (drops (r := 501) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c238 : ¬ W m 501 2 1 → W m 501 3 1 → ¬ E m 2 0 1 → False :=
  fun a0 a1 a2 => b11 (t := 2) (rises (r := 501) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c239 : W m 501 2 2 → ¬ W m 501 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b3 (t := 2) (drops (r := 501) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c240 : ¬ W m 501 2 2 → W m 501 3 2 → ¬ E m 2 0 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 a3 => b15 (t := 2) (rises (r := 501) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c241 : W m 501 2 3 → ¬ W m 501 3 3 → False :=
  fun a0 a1 => b16 (t := 2) (drops (r := 501) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c242 : ¬ W m 501 2 3 → W m 501 3 3 → ¬ E m 2 0 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b12 (t := 2) (rises (r := 501) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c243 : E m 3 0 1 → W m 501 3 0 → False :=
  fun a0 a1 => G3 501 3 0 1 lt01 lt19 a0 (f8 h) a1

theorem c244 : E m 3 0 2 → ¬ W m 501 3 0 → ¬ W m 501 3 2 → False :=
  fun a0 a1 a2 => G5 501 3 0 2 lt02 lt29 a0 (f9 h) a1 a2

theorem c245 : E m 3 0 3 → W m 501 3 0 → W m 501 3 3 → False :=
  fun a0 a1 a2 => G2 501 3 0 3 lt03 lt39 a0 (f10 h) a1 a2

theorem c246 : E m 3 1 2 → W m 501 3 1 → W m 501 3 2 → False :=
  fun a0 a1 a2 => G2 501 3 1 2 lt12 lt29 a0 (f8 h) a1 a2

theorem c247 : E m 3 1 2 → ¬ W m 501 3 1 → ¬ W m 501 3 2 → False :=
  fun a0 a1 a2 => G5 501 3 1 2 lt12 lt29 a0 (f9 h) a1 a2

theorem c248 : E m 3 1 3 → W m 501 3 1 → W m 501 3 3 → False :=
  fun a0 a1 a2 => G2 501 3 1 3 lt13 lt39 a0 (f8 h) a1 a2

theorem c249 : E m 3 2 3 → ¬ W m 501 3 2 → False :=
  fun a0 a1 => G0 501 3 2 3 lt23 lt39 a0 (f9 h) a1

theorem c250 : E m 3 2 3 → ¬ W m 501 3 3 → False :=
  fun a0 a1 => G1 501 3 2 3 lt23 lt39 a0 (f9 h) a1

theorem c251 : W m 501 3 1 → ¬ E m 3 1 2 → ¬ E m 3 1 3 → False :=
  fun a0 a1 a2 => b14 (t := 3) (drops (r := 501) (i := 1) (b := 3) (by decide) (by decide) a0 (f8 h)) a1 a2

theorem c252 : ¬ W m 501 3 2 → ¬ E m 3 0 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 a2 => b15 (t := 3) (rises (r := 501) (i := 2) (b := 0) (by decide) (by decide) a0 (f9 h)) a1 a2

theorem c253 : E m 0 2 3 → W m 503 1 2 → False :=
  fun a0 a1 => G1 503 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c254 : W m 503 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b12 (t := 0) (rises (r := 503) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c255 : E m 1 2 3 → W m 503 2 2 → ¬ W m 503 1 2 → False :=
  fun a0 a1 a2 => G0 503 1 2 3 lt23 lt39 a0 a1 a2

theorem c256 : E m 1 2 3 → W m 503 2 2 → ¬ W m 503 1 3 → False :=
  fun a0 a1 a2 => G1 503 1 2 3 lt23 lt39 a0 a1 a2

theorem c257 : ¬ W m 503 1 3 → W m 503 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b12 (t := 1) (rises (r := 503) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c258 : E m 2 1 2 → W m 503 3 1 → ¬ W m 503 2 2 → False :=
  fun a0 a1 a2 => G1 503 2 1 2 lt12 lt29 a0 a1 a2

theorem c259 : E m 2 1 3 → W m 503 3 1 → ¬ W m 503 2 3 → False :=
  fun a0 a1 a2 => G1 503 2 1 3 lt13 lt39 a0 a1 a2

theorem c260 : E m 2 2 3 → W m 503 3 2 → ¬ W m 503 2 3 → False :=
  fun a0 a1 a2 => G1 503 2 2 3 lt23 lt39 a0 a1 a2

theorem c261 : ¬ W m 503 2 2 → W m 503 3 2 → ¬ E m 2 0 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 a3 => b15 (t := 2) (rises (r := 503) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c262 : E m 3 1 2 → ¬ W m 503 3 1 → False :=
  fun a0 a1 => G0 503 3 1 2 lt12 lt29 a0 (f11 h) a1

theorem c263 : E m 3 1 2 → ¬ W m 503 3 2 → False :=
  fun a0 a1 => G1 503 3 1 2 lt12 lt29 a0 (f11 h) a1

theorem c264 : ¬ W m 503 3 1 → ¬ E m 3 0 1 → False :=
  fun a0 a1 => b11 (t := 3) (rises (r := 503) (i := 1) (b := 0) (by decide) (by decide) a0 (f11 h)) a1

theorem c265 : E m 0 0 1 → ¬ W m 425 1 1 → False :=
  fun a0 a1 => G3 425 0 0 1 lt01 lt19 a0 a1 rfl

theorem c266 : E m 0 3 4 → ¬ W m 425 1 4 → False :=
  fun a0 a1 => G3 425 0 3 4 lt34 lt49 a0 a1 rfl

theorem c267 : E m 1 1 4 → ¬ W m 425 2 1 → W m 425 1 1 → W m 425 1 4 → False :=
  fun a0 a1 a2 a3 => G2 425 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c268 : E m 2 1 2 → ¬ W m 425 3 2 → W m 425 2 1 → False :=
  fun a0 a1 a2 => G3 425 2 1 2 lt12 lt29 a0 a1 a2

theorem c269 : E m 3 2 3 → W m 425 3 2 → False :=
  fun a0 a1 => G3 425 3 2 3 lt23 lt39 a0 (f12 h) a1

theorem c270 : E m 0 0 1 → ¬ W m 437 1 1 → False :=
  fun a0 a1 => G3 437 0 0 1 lt01 lt19 a0 a1 rfl

theorem c271 : E m 0 0 3 → ¬ W m 437 1 3 → False :=
  fun a0 a1 => G3 437 0 0 3 lt03 lt39 a0 a1 rfl

theorem c272 : E m 0 2 4 → ¬ W m 437 1 2 → False :=
  fun a0 a1 => G2 437 0 2 4 lt24 lt49 a0 a1 rfl rfl

theorem c273 : E m 0 2 4 → ¬ W m 437 1 4 → False :=
  fun a0 a1 => G3 437 0 2 4 lt24 lt49 a0 a1 rfl

theorem c274 : E m 1 1 2 → ¬ W m 437 2 2 → W m 437 1 2 → False :=
  fun a0 a1 a2 => G4 437 1 1 2 lt12 lt29 a0 a1 a2

theorem c275 : E m 1 1 4 → ¬ W m 437 2 1 → W m 437 1 1 → W m 437 1 4 → False :=
  fun a0 a1 a2 a3 => G2 437 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c276 : E m 1 2 3 → ¬ W m 437 2 3 → W m 437 1 2 → False :=
  fun a0 a1 a2 => G3 437 1 2 3 lt23 lt39 a0 a1 a2

theorem c277 : E m 1 3 4 → ¬ W m 437 2 3 → W m 437 1 3 → W m 437 1 4 → False :=
  fun a0 a1 a2 a3 => G2 437 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c278 : E m 2 1 3 → ¬ W m 437 3 1 → W m 437 2 1 → W m 437 2 3 → False :=
  fun a0 a1 a2 a3 => G2 437 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c279 : E m 2 2 3 → ¬ W m 437 3 2 → W m 437 2 2 → W m 437 2 3 → False :=
  fun a0 a1 a2 a3 => G2 437 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c280 : E m 3 1 2 → W m 437 3 1 → False :=
  fun a0 a1 => G3 437 3 1 2 lt12 lt29 a0 (f13 h) a1

theorem c281 : E m 3 1 2 → W m 437 3 2 → False :=
  fun a0 a1 => G4 437 3 1 2 lt12 lt29 a0 (f13 h) a1

theorem c282 : E m 0 0 1 → ¬ W m 485 1 1 → False :=
  fun a0 a1 => G3 485 0 0 1 lt01 lt19 a0 a1 rfl

theorem c283 : E m 0 0 2 → ¬ W m 485 1 0 → False :=
  fun a0 a1 => G2 485 0 0 2 lt02 lt29 a0 a1 rfl rfl

theorem c284 : E m 0 2 3 → ¬ W m 485 1 3 → False :=
  fun a0 a1 => G3 485 0 2 3 lt23 lt39 a0 a1 rfl

theorem c285 : E m 0 3 4 → W m 485 1 3 → False :=
  fun a0 a1 => G0 485 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c286 : E m 0 3 4 → W m 485 1 4 → False :=
  fun a0 a1 => G5 485 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c287 : ¬ W m 485 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → False :=
  fun a0 a1 a2 a3 a4 => b17 (t := 0) (drops (r := 485) (i := 0) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c288 : W m 485 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b11 (t := 0) (rises (r := 485) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c289 : ¬ W m 485 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b0 (t := 0) (drops (r := 485) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c290 : E m 1 0 1 → ¬ W m 485 2 1 → W m 485 1 0 → False :=
  fun a0 a1 a2 => G3 485 1 0 1 lt01 lt19 a0 a1 a2

theorem c291 : E m 1 0 3 → ¬ W m 485 2 0 → W m 485 1 0 → W m 485 1 3 → False :=
  fun a0 a1 a2 a3 => G2 485 1 0 3 lt03 lt39 a0 a1 a2 a3

theorem c292 : E m 1 1 3 → ¬ W m 485 2 1 → W m 485 1 1 → W m 485 1 3 → False :=
  fun a0 a1 a2 a3 => G2 485 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c293 : E m 1 1 3 → W m 485 2 3 → ¬ W m 485 1 1 → ¬ W m 485 1 3 → False :=
  fun a0 a1 a2 a3 => G5 485 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c294 : E m 1 2 3 → ¬ W m 485 2 3 → W m 485 1 2 → False :=
  fun a0 a1 a2 => G3 485 1 2 3 lt23 lt39 a0 a1 a2

theorem c295 : E m 1 2 4 → W m 485 2 2 → ¬ W m 485 1 4 → False :=
  fun a0 a1 a2 => G1 485 1 2 4 lt24 lt49 a0 a1 a2

theorem c296 : W m 485 1 0 → ¬ W m 485 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → ¬ E m 1 0 3 → ¬ E m 1 0 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b17 (t := 1) (drops (r := 485) (i := 0) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c297 : W m 485 1 1 → ¬ W m 485 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b18 (t := 1) (drops (r := 485) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c298 : W m 485 1 3 → ¬ W m 485 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b1 (t := 1) (drops (r := 485) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c299 : E m 2 0 1 → ¬ W m 485 3 1 → W m 485 2 0 → False :=
  fun a0 a1 a2 => G3 485 2 0 1 lt01 lt19 a0 a1 a2

theorem c300 : E m 2 1 3 → ¬ W m 485 3 1 → W m 485 2 1 → W m 485 2 3 → False :=
  fun a0 a1 a2 a3 => G2 485 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c301 : E m 2 2 3 → W m 485 3 3 → ¬ W m 485 2 2 → ¬ W m 485 2 3 → False :=
  fun a0 a1 a2 a3 => G5 485 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c302 : W m 485 2 1 → ¬ W m 485 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → ¬ E m 2 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b18 (t := 2) (drops (r := 485) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c303 : E m 3 1 2 → W m 485 3 1 → False :=
  fun a0 a1 => G3 485 3 1 2 lt12 lt29 a0 (f14 h) a1

theorem c304 : ¬ W m 485 3 3 → ¬ E m 3 0 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 a3 => b12 (t := 3) (rises (r := 485) (i := 3) (b := 0) (by decide) (by decide) a0 (f15 h)) a1 a2 a3

theorem c305 : E m 0 0 1 → ¬ W m 489 1 1 → False :=
  fun a0 a1 => G3 489 0 0 1 lt01 lt19 a0 a1 rfl

theorem c306 : E m 0 0 2 → ¬ W m 489 1 2 → False :=
  fun a0 a1 => G3 489 0 0 2 lt02 lt29 a0 a1 rfl

theorem c307 : ¬ W m 489 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → False :=
  fun a0 a1 a2 a3 a4 => b17 (t := 0) (drops (r := 489) (i := 0) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c308 : ¬ W m 489 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b1 (t := 0) (drops (r := 489) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c309 : E m 1 0 1 → ¬ W m 489 2 1 → W m 489 1 0 → False :=
  fun a0 a1 a2 => G3 489 1 0 1 lt01 lt19 a0 a1 a2

theorem c310 : E m 1 0 2 → ¬ W m 489 2 2 → W m 489 1 0 → False :=
  fun a0 a1 a2 => G3 489 1 0 2 lt02 lt29 a0 a1 a2

theorem c311 : W m 489 1 1 → ¬ W m 489 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b18 (t := 1) (drops (r := 489) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c312 : W m 489 1 2 → ¬ W m 489 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b0 (t := 1) (drops (r := 489) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c313 : W m 489 1 3 → ¬ W m 489 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b1 (t := 1) (drops (r := 489) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c314 : E m 2 1 3 → ¬ W m 489 3 1 → W m 489 2 1 → W m 489 2 3 → False :=
  fun a0 a1 a2 a3 => G2 489 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c315 : E m 2 2 3 → ¬ W m 489 3 2 → W m 489 2 2 → W m 489 2 3 → False :=
  fun a0 a1 a2 a3 => G2 489 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c316 : E m 3 1 2 → W m 489 3 1 → False :=
  fun a0 a1 => G3 489 3 1 2 lt12 lt29 a0 (f16 h) a1

theorem c317 : E m 3 1 2 → W m 489 3 2 → False :=
  fun a0 a1 => G4 489 3 1 2 lt12 lt29 a0 (f16 h) a1

theorem c318 : E m 0 2 3 → ¬ W m 180 1 3 → False :=
  fun a0 a1 => G3 180 0 2 3 lt23 lt39 a0 a1 rfl

theorem c319 : E m 0 3 6 → W m 180 1 6 → False :=
  fun a0 a1 => G5 180 0 3 6 lt36 lt69 a0 a1 bitZero bitZero

theorem c320 : E m 0 5 6 → W m 180 1 5 → False :=
  fun a0 a1 => G1 180 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c321 : W m 180 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b19 (t := 0) (rises (r := 180) (i := 3) (b := 2) (by decide) (by decide) bitZero a0) a1

theorem c322 : E m 1 3 5 → W m 180 2 5 → ¬ W m 180 1 3 → ¬ W m 180 1 5 → False :=
  fun a0 a1 a2 a3 => G5 180 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c323 : E m 1 5 6 → W m 180 2 5 → ¬ W m 180 1 6 → False :=
  fun a0 a1 a2 => G1 180 1 5 6 lt56 lt69 a0 a1 a2

theorem c324 : W m 180 1 3 → ¬ W m 180 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → ¬ E m 1 3 7 → ¬ E m 1 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b20 (t := 1) (drops (r := 180) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c325 : E m 2 2 3 → ¬ W m 180 3 3 → W m 180 2 3 → False :=
  fun a0 a1 a2 => G4 180 2 2 3 lt23 lt39 a0 a1 a2

theorem c326 : E m 2 5 6 → W m 180 3 5 → ¬ W m 180 2 5 → False :=
  fun a0 a1 a2 => G0 180 2 5 6 lt56 lt69 a0 a1 a2

theorem c327 : E m 2 5 7 → W m 180 3 5 → ¬ W m 180 2 5 → False :=
  fun a0 a1 a2 => G0 180 2 5 7 lt57 lt79 a0 a1 a2

theorem c328 : ¬ W m 180 2 5 → W m 180 3 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b21 (t := 2) (rises (r := 180) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c329 : E m 3 3 4 → W m 180 3 3 → False :=
  fun a0 a1 => G3 180 3 3 4 lt34 lt49 a0 (f17 h) a1

theorem c330 : ¬ W m 180 3 5 → ¬ E m 3 2 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 a3 => b21 (t := 3) (rises (r := 180) (i := 5) (b := 2) (by decide) (by decide) a0 (f18 h)) a1 a2 a3

theorem c331 : E m 0 0 1 → ¬ W m 487 1 0 → False :=
  fun a0 a1 => G2 487 0 0 1 lt01 lt19 a0 a1 rfl rfl

theorem c332 : E m 0 1 3 → W m 487 1 1 → False :=
  fun a0 a1 => G1 487 0 1 3 lt13 lt39 a0 a1 bitZero

theorem c333 : E m 0 2 3 → W m 487 1 2 → False :=
  fun a0 a1 => G1 487 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c334 : W m 487 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b12 (t := 0) (rises (r := 487) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c335 : W m 487 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b22 (t := 0) (rises (r := 487) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c336 : E m 1 1 2 → W m 487 2 1 → ¬ W m 487 1 2 → False :=
  fun a0 a1 a2 => G1 487 1 1 2 lt12 lt29 a0 a1 a2

theorem c337 : E m 1 1 4 → W m 487 2 1 → ¬ W m 487 1 4 → False :=
  fun a0 a1 a2 => G1 487 1 1 4 lt14 lt49 a0 a1 a2

theorem c338 : E m 1 2 3 → W m 487 2 2 → ¬ W m 487 1 3 → False :=
  fun a0 a1 a2 => G1 487 1 2 3 lt23 lt39 a0 a1 a2

theorem c339 : E m 1 2 4 → W m 487 2 4 → ¬ W m 487 1 2 → ¬ W m 487 1 4 → False :=
  fun a0 a1 a2 a3 => G5 487 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c340 : E m 1 3 4 → W m 487 2 3 → ¬ W m 487 1 4 → False :=
  fun a0 a1 a2 => G1 487 1 3 4 lt34 lt49 a0 a1 a2

theorem c341 : W m 487 1 0 → ¬ W m 487 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → ¬ E m 1 0 3 → ¬ E m 1 0 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b17 (t := 1) (drops (r := 487) (i := 0) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c342 : ¬ W m 487 1 1 → W m 487 2 1 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b11 (t := 1) (rises (r := 487) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c343 : ¬ W m 487 1 3 → W m 487 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b12 (t := 1) (rises (r := 487) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c344 : E m 2 1 2 → W m 487 3 2 → ¬ W m 487 2 1 → ¬ W m 487 2 2 → False :=
  fun a0 a1 a2 a3 => G5 487 2 1 2 lt12 lt29 a0 a1 a2 a3

theorem c345 : E m 2 1 3 → W m 487 3 3 → ¬ W m 487 2 1 → ¬ W m 487 2 3 → False :=
  fun a0 a1 a2 a3 => G5 487 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c346 : E m 2 3 4 → W m 487 3 3 → ¬ W m 487 2 3 → False :=
  fun a0 a1 a2 => G0 487 2 3 4 lt34 lt49 a0 a1 a2

theorem c347 : E m 2 3 4 → W m 487 3 3 → ¬ W m 487 2 4 → False :=
  fun a0 a1 a2 => G1 487 2 3 4 lt34 lt49 a0 a1 a2

theorem c348 : W m 487 2 0 → ¬ W m 487 3 0 → ¬ E m 2 0 1 → ¬ E m 2 0 2 → ¬ E m 2 0 3 → ¬ E m 2 0 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b17 (t := 2) (drops (r := 487) (i := 0) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c349 : E m 3 0 1 → W m 487 3 0 → False :=
  fun a0 a1 => G3 487 3 0 1 lt01 lt19 a0 (f19 h) a1

theorem c350 : E m 3 2 3 → ¬ W m 487 3 3 → False :=
  fun a0 a1 => G1 487 3 2 3 lt23 lt39 a0 (f20 h) a1

theorem c351 : ¬ W m 487 3 2 → ¬ E m 3 0 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 a2 => b15 (t := 3) (rises (r := 487) (i := 2) (b := 0) (by decide) (by decide) a0 (f20 h)) a1 a2

theorem c352 : E m 0 0 1 → ¬ W m 257 1 1 → False :=
  fun a0 a1 => G3 257 0 0 1 lt01 lt19 a0 a1 rfl

theorem c353 : E m 0 0 2 → ¬ W m 257 1 2 → False :=
  fun a0 a1 => G3 257 0 0 2 lt02 lt29 a0 a1 rfl

theorem c354 : E m 0 0 3 → ¬ W m 257 1 3 → False :=
  fun a0 a1 => G3 257 0 0 3 lt03 lt39 a0 a1 rfl

theorem c355 : E m 1 1 2 → ¬ W m 257 2 2 → W m 257 1 1 → False :=
  fun a0 a1 a2 => G3 257 1 1 2 lt12 lt29 a0 a1 a2

theorem c356 : E m 1 1 3 → ¬ W m 257 2 3 → W m 257 1 1 → False :=
  fun a0 a1 a2 => G3 257 1 1 3 lt13 lt39 a0 a1 a2

theorem c357 : E m 1 1 3 → ¬ W m 257 2 3 → W m 257 1 3 → False :=
  fun a0 a1 a2 => G4 257 1 1 3 lt13 lt39 a0 a1 a2

theorem c358 : E m 1 1 4 → ¬ W m 257 2 4 → W m 257 1 1 → False :=
  fun a0 a1 a2 => G3 257 1 1 4 lt14 lt49 a0 a1 a2

theorem c359 : E m 1 2 3 → ¬ W m 257 2 3 → W m 257 1 2 → False :=
  fun a0 a1 a2 => G3 257 1 2 3 lt23 lt39 a0 a1 a2

theorem c360 : E m 1 2 3 → ¬ W m 257 2 3 → W m 257 1 3 → False :=
  fun a0 a1 a2 => G4 257 1 2 3 lt23 lt39 a0 a1 a2

theorem c361 : E m 1 3 5 → ¬ W m 257 2 5 → W m 257 1 3 → False :=
  fun a0 a1 a2 => G3 257 1 3 5 lt35 lt59 a0 a1 a2

theorem c362 : E m 2 2 3 → ¬ W m 257 3 3 → W m 257 2 2 → False :=
  fun a0 a1 a2 => G3 257 2 2 3 lt23 lt39 a0 a1 a2

theorem c363 : E m 2 2 3 → ¬ W m 257 3 3 → W m 257 2 3 → False :=
  fun a0 a1 a2 => G4 257 2 2 3 lt23 lt39 a0 a1 a2

theorem c364 : E m 2 3 4 → ¬ W m 257 3 4 → W m 257 2 3 → False :=
  fun a0 a1 a2 => G3 257 2 3 4 lt34 lt49 a0 a1 a2

theorem c365 : E m 2 3 4 → ¬ W m 257 3 4 → W m 257 2 4 → False :=
  fun a0 a1 a2 => G4 257 2 3 4 lt34 lt49 a0 a1 a2

theorem c366 : E m 2 3 5 → ¬ W m 257 3 5 → W m 257 2 3 → False :=
  fun a0 a1 a2 => G3 257 2 3 5 lt35 lt59 a0 a1 a2

theorem c367 : W m 257 2 5 → ¬ W m 257 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → False :=
  fun a0 a1 a2 a3 => b23 (t := 2) (drops (r := 257) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c368 : E m 3 3 4 → W m 257 3 3 → False :=
  fun a0 a1 => G3 257 3 3 4 lt34 lt49 a0 (f21 h) a1

theorem c369 : E m 3 4 5 → W m 257 3 4 → False :=
  fun a0 a1 => G3 257 3 4 5 lt45 lt59 a0 (f22 h) a1

theorem c370 : E m 3 4 6 → W m 257 3 4 → False :=
  fun a0 a1 => G3 257 3 4 6 lt46 lt69 a0 (f23 h) a1

theorem c371 : E m 3 5 6 → W m 257 3 5 → False :=
  fun a0 a1 => G3 257 3 5 6 lt56 lt69 a0 (f23 h) a1

theorem c372 : E m 0 2 3 → W m 502 1 2 → False :=
  fun a0 a1 => G1 502 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c373 : W m 502 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b24 (t := 0) (rises (r := 502) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c374 : E m 1 2 3 → W m 502 2 2 → ¬ W m 502 1 3 → False :=
  fun a0 a1 a2 => G1 502 1 2 3 lt23 lt39 a0 a1 a2

theorem c375 : ¬ W m 502 1 2 → W m 502 2 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b25 (t := 1) (rises (r := 502) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c376 : ¬ W m 502 1 3 → W m 502 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b24 (t := 1) (rises (r := 502) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c377 : E m 2 2 3 → W m 502 3 2 → ¬ W m 502 2 2 → False :=
  fun a0 a1 a2 => G0 502 2 2 3 lt23 lt39 a0 a1 a2

theorem c378 : E m 2 2 3 → W m 502 3 2 → ¬ W m 502 2 3 → False :=
  fun a0 a1 a2 => G1 502 2 2 3 lt23 lt39 a0 a1 a2

theorem c379 : ¬ W m 502 2 2 → W m 502 3 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b25 (t := 2) (rises (r := 502) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c380 : ¬ W m 502 2 3 → W m 502 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b24 (t := 2) (rises (r := 502) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c381 : E m 3 2 3 → ¬ W m 502 3 2 → False :=
  fun a0 a1 => G0 502 3 2 3 lt23 lt39 a0 (f24 h) a1

theorem c382 : E m 3 2 3 → ¬ W m 502 3 3 → False :=
  fun a0 a1 => G1 502 3 2 3 lt23 lt39 a0 (f24 h) a1

theorem c383 : ¬ W m 502 3 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b25 (t := 3) (rises (r := 502) (i := 2) (b := 1) (by decide) (by decide) a0 (f24 h)) a1

theorem c384 : E m 0 2 3 → ¬ W m 388 1 3 → False :=
  fun a0 a1 => G3 388 0 2 3 lt23 lt39 a0 a1 rfl

theorem c385 : ¬ W m 388 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → False :=
  fun a0 a1 a2 a3 a4 => b26 (t := 0) (drops (r := 388) (i := 2) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c386 : E m 1 2 3 → ¬ W m 388 2 3 → W m 388 1 2 → False :=
  fun a0 a1 a2 => G3 388 1 2 3 lt23 lt39 a0 a1 a2

theorem c387 : W m 388 1 3 → ¬ W m 388 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 1) (drops (r := 388) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c388 : E m 2 3 4 → ¬ W m 388 3 4 → W m 388 2 3 → False :=
  fun a0 a1 a2 => G3 388 2 3 4 lt34 lt49 a0 a1 a2

theorem c389 : E m 2 3 5 → ¬ W m 388 3 5 → W m 388 2 3 → False :=
  fun a0 a1 a2 => G3 388 2 3 5 lt35 lt59 a0 a1 a2

theorem c390 : E m 3 4 5 → W m 388 3 4 → False :=
  fun a0 a1 => G3 388 3 4 5 lt45 lt59 a0 (f25 h) a1

theorem c391 : W m 388 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b8 (t := 3) (drops (r := 388) (i := 4) (b := 6) (by decide) (by decide) a0 (f26 h)) a1 a2

theorem c392 : W m 388 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b5 (t := 3) (drops (r := 388) (i := 5) (b := 6) (by decide) (by decide) a0 (f25 h)) a1

theorem c393 : E m 0 0 1 → ¬ W m 505 1 1 → False :=
  fun a0 a1 => G3 505 0 0 1 lt01 lt19 a0 a1 rfl

theorem c394 : ¬ W m 505 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → False :=
  fun a0 a1 a2 => b27 (t := 0) (drops (r := 505) (i := 0) (b := 2) (by decide) (by decide) rfl a0) a1 a2

theorem c395 : E m 1 0 1 → ¬ W m 505 2 1 → W m 505 1 0 → False :=
  fun a0 a1 a2 => G3 505 1 0 1 lt01 lt19 a0 a1 a2

theorem c396 : W m 505 1 0 → ¬ W m 505 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → False :=
  fun a0 a1 a2 a3 => b27 (t := 1) (drops (r := 505) (i := 0) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c397 : W m 505 1 1 → ¬ W m 505 2 1 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b28 (t := 1) (drops (r := 505) (i := 1) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c398 : E m 2 0 1 → ¬ W m 505 3 1 → W m 505 2 0 → False :=
  fun a0 a1 a2 => G3 505 2 0 1 lt01 lt19 a0 a1 a2

theorem c399 : W m 505 2 0 → ¬ W m 505 3 0 → ¬ E m 2 0 1 → ¬ E m 2 0 2 → False :=
  fun a0 a1 a2 a3 => b27 (t := 2) (drops (r := 505) (i := 0) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c400 : W m 505 2 1 → ¬ W m 505 3 1 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b28 (t := 2) (drops (r := 505) (i := 1) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c401 : E m 3 0 1 → W m 505 3 0 → False :=
  fun a0 a1 => G3 505 3 0 1 lt01 lt19 a0 (f27 h) a1

theorem c402 : W m 505 3 1 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b28 (t := 3) (drops (r := 505) (i := 1) (b := 2) (by decide) (by decide) a0 (f27 h)) a1

theorem c403 : E m 0 0 2 → ¬ W m 493 1 0 → False :=
  fun a0 a1 => G2 493 0 0 2 lt02 lt29 a0 a1 rfl rfl

theorem c404 : E m 0 1 3 → ¬ W m 493 1 3 → False :=
  fun a0 a1 => G4 493 0 1 3 lt13 lt39 a0 a1 rfl

theorem c405 : E m 0 1 4 → W m 493 1 4 → False :=
  fun a0 a1 => G5 493 0 1 4 lt14 lt49 a0 a1 bitZero bitZero

theorem c406 : W m 493 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b11 (t := 0) (rises (r := 493) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c407 : W m 493 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b22 (t := 0) (rises (r := 493) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c408 : E m 1 0 3 → ¬ W m 493 2 0 → W m 493 1 0 → W m 493 1 3 → False :=
  fun a0 a1 a2 a3 => G2 493 1 0 3 lt03 lt39 a0 a1 a2 a3

theorem c409 : E m 1 3 4 → W m 493 2 3 → ¬ W m 493 1 4 → False :=
  fun a0 a1 a2 => G1 493 1 3 4 lt34 lt49 a0 a1 a2

theorem c410 : ¬ W m 493 1 1 → W m 493 2 1 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b11 (t := 1) (rises (r := 493) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c411 : E m 2 1 3 → W m 493 3 3 → ¬ W m 493 2 1 → ¬ W m 493 2 3 → False :=
  fun a0 a1 a2 a3 => G5 493 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c412 : W m 493 2 0 → ¬ W m 493 3 0 → ¬ E m 2 0 1 → ¬ E m 2 0 2 → ¬ E m 2 0 3 → ¬ E m 2 0 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b17 (t := 2) (drops (r := 493) (i := 0) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c413 : E m 3 0 1 → W m 493 3 0 → False :=
  fun a0 a1 => G3 493 3 0 1 lt01 lt19 a0 (f28 h) a1

theorem c414 : E m 3 2 3 → ¬ W m 493 3 3 → False :=
  fun a0 a1 => G1 493 3 2 3 lt23 lt39 a0 (f29 h) a1

theorem c415 : E m 0 2 3 → ¬ W m 492 1 2 → False :=
  fun a0 a1 => G2 492 0 2 3 lt23 lt39 a0 a1 rfl rfl

theorem c416 : E m 0 2 3 → ¬ W m 492 1 3 → False :=
  fun a0 a1 => G3 492 0 2 3 lt23 lt39 a0 a1 rfl

theorem c417 : E m 0 3 4 → W m 492 1 3 → False :=
  fun a0 a1 => G1 492 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c418 : ¬ W m 492 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b0 (t := 0) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c419 : ¬ W m 492 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b1 (t := 0) (drops (r := 492) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c420 : W m 492 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b2 (t := 0) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c421 : E m 1 2 3 → ¬ W m 492 2 2 → W m 492 1 2 → W m 492 1 3 → False :=
  fun a0 a1 a2 a3 => G2 492 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c422 : E m 1 3 4 → W m 492 2 3 → ¬ W m 492 1 4 → False :=
  fun a0 a1 a2 => G1 492 1 3 4 lt34 lt49 a0 a1 a2

theorem c423 : W m 492 1 2 → ¬ W m 492 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b0 (t := 1) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c424 : W m 492 1 3 → ¬ W m 492 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b1 (t := 1) (drops (r := 492) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c425 : ¬ W m 492 1 3 → W m 492 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b19 (t := 1) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c426 : ¬ W m 492 1 4 → W m 492 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b2 (t := 1) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c427 : E m 2 2 3 → ¬ W m 492 3 2 → W m 492 2 2 → W m 492 2 3 → False :=
  fun a0 a1 a2 a3 => G2 492 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c428 : W m 492 2 2 → ¬ W m 492 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b0 (t := 2) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c429 : ¬ W m 492 2 3 → W m 492 3 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b19 (t := 2) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c430 : ¬ W m 492 2 4 → W m 492 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b2 (t := 2) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c431 : E m 3 3 4 → ¬ W m 492 3 4 → False :=
  fun a0 a1 => G1 492 3 3 4 lt34 lt49 a0 (f30 h) a1

theorem c432 : W m 492 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → False :=
  fun a0 a1 a2 => b0 (t := 3) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 (f31 h)) a1 a2

theorem c433 : ¬ W m 492 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b19 (t := 3) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 (f30 h)) a1

theorem c434 : ¬ W m 488 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b1 (t := 0) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c435 : W m 488 1 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b29 (t := 0) (rises (r := 488) (i := 4) (b := 3) (by decide) (by decide) bitZero a0) a1

theorem c436 : W m 488 1 3 → ¬ W m 488 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b1 (t := 1) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c437 : ¬ W m 488 1 4 → W m 488 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b29 (t := 1) (rises (r := 488) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c438 : W m 488 2 3 → ¬ W m 488 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b1 (t := 2) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c439 : ¬ W m 488 2 4 → W m 488 3 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b29 (t := 2) (rises (r := 488) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c440 : W m 488 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b1 (t := 3) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 (f32 h)) a1

theorem c441 : ¬ W m 488 3 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b29 (t := 3) (rises (r := 488) (i := 4) (b := 3) (by decide) (by decide) a0 (f33 h)) a1

theorem c442 : E m 0 0 1 → ¬ W m 305 1 1 → False :=
  fun a0 a1 => G3 305 0 0 1 lt01 lt19 a0 a1 rfl

theorem c443 : E m 0 0 2 → ¬ W m 305 1 2 → False :=
  fun a0 a1 => G3 305 0 0 2 lt02 lt29 a0 a1 rfl

theorem c444 : E m 0 0 3 → ¬ W m 305 1 3 → False :=
  fun a0 a1 => G3 305 0 0 3 lt03 lt39 a0 a1 rfl

theorem c445 : E m 0 0 4 → ¬ W m 305 1 0 → False :=
  fun a0 a1 => G2 305 0 0 4 lt04 lt49 a0 a1 rfl rfl

theorem c446 : E m 0 0 5 → ¬ W m 305 1 0 → False :=
  fun a0 a1 => G2 305 0 0 5 lt05 lt59 a0 a1 rfl rfl

theorem c447 : E m 0 1 4 → ¬ W m 305 1 4 → False :=
  fun a0 a1 => G4 305 0 1 4 lt14 lt49 a0 a1 rfl

theorem c448 : E m 0 3 4 → ¬ W m 305 1 4 → False :=
  fun a0 a1 => G4 305 0 3 4 lt34 lt49 a0 a1 rfl

theorem c449 : E m 1 0 1 → ¬ W m 305 2 1 → W m 305 1 0 → False :=
  fun a0 a1 a2 => G3 305 1 0 1 lt01 lt19 a0 a1 a2

theorem c450 : E m 1 0 1 → ¬ W m 305 2 1 → W m 305 1 1 → False :=
  fun a0 a1 a2 => G4 305 1 0 1 lt01 lt19 a0 a1 a2

theorem c451 : E m 1 0 2 → ¬ W m 305 2 2 → W m 305 1 0 → False :=
  fun a0 a1 a2 => G3 305 1 0 2 lt02 lt29 a0 a1 a2

theorem c452 : E m 1 0 3 → ¬ W m 305 2 3 → W m 305 1 0 → False :=
  fun a0 a1 a2 => G3 305 1 0 3 lt03 lt39 a0 a1 a2

theorem c453 : E m 1 1 4 → ¬ W m 305 2 1 → W m 305 1 1 → W m 305 1 4 → False :=
  fun a0 a1 a2 a3 => G2 305 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c454 : E m 1 2 4 → ¬ W m 305 2 2 → W m 305 1 2 → W m 305 1 4 → False :=
  fun a0 a1 a2 a3 => G2 305 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c455 : E m 1 3 4 → ¬ W m 305 2 3 → W m 305 1 3 → W m 305 1 4 → False :=
  fun a0 a1 a2 a3 => G2 305 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c456 : E m 2 1 3 → ¬ W m 305 3 3 → W m 305 2 1 → False :=
  fun a0 a1 a2 => G3 305 2 1 3 lt13 lt39 a0 a1 a2

theorem c457 : E m 2 2 3 → ¬ W m 305 3 3 → W m 305 2 2 → False :=
  fun a0 a1 a2 => G3 305 2 2 3 lt23 lt39 a0 a1 a2

theorem c458 : E m 2 2 3 → ¬ W m 305 3 3 → W m 305 2 3 → False :=
  fun a0 a1 a2 => G4 305 2 2 3 lt23 lt39 a0 a1 a2

theorem c459 : E m 3 2 3 → W m 305 3 3 → False :=
  fun a0 a1 => G4 305 3 2 3 lt23 lt39 a0 (f34 h) a1

theorem c460 : E m 3 3 4 → W m 305 3 3 → False :=
  fun a0 a1 => G3 305 3 3 4 lt34 lt49 a0 (f35 h) a1

theorem c461 : E m 0 2 3 → ¬ W m 444 1 2 → False :=
  fun a0 a1 => G2 444 0 2 3 lt23 lt39 a0 a1 rfl rfl

theorem c462 : E m 0 2 3 → ¬ W m 444 1 3 → False :=
  fun a0 a1 => G3 444 0 2 3 lt23 lt39 a0 a1 rfl

theorem c463 : E m 0 2 4 → ¬ W m 444 1 2 → False :=
  fun a0 a1 => G2 444 0 2 4 lt24 lt49 a0 a1 rfl rfl

theorem c464 : E m 0 2 4 → ¬ W m 444 1 4 → False :=
  fun a0 a1 => G3 444 0 2 4 lt24 lt49 a0 a1 rfl

theorem c465 : E m 0 4 5 → ¬ W m 444 1 4 → False :=
  fun a0 a1 => G2 444 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c466 : ¬ W m 444 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → False :=
  fun a0 a1 a2 a3 => b4 (t := 0) (drops (r := 444) (i := 3) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c467 : ¬ W m 444 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b8 (t := 0) (drops (r := 444) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c468 : E m 1 3 4 → ¬ W m 444 2 3 → W m 444 1 3 → W m 444 1 4 → False :=
  fun a0 a1 a2 a3 => G2 444 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c469 : W m 444 1 2 → ¬ W m 444 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b26 (t := 1) (drops (r := 444) (i := 2) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c470 : E m 2 2 3 → ¬ W m 444 3 2 → W m 444 2 2 → W m 444 2 3 → False :=
  fun a0 a1 a2 a3 => G2 444 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c471 : W m 444 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → ¬ E m 3 2 5 → ¬ E m 3 2 6 → False :=
  fun a0 a1 a2 a3 a4 => b26 (t := 3) (drops (r := 444) (i := 2) (b := 6) (by decide) (by decide) a0 (f36 h)) a1 a2 a3 a4

theorem c472 : E m 0 2 4 → W m 494 1 2 → False :=
  fun a0 a1 => G1 494 0 2 4 lt24 lt49 a0 a1 bitZero

theorem c473 : E m 0 3 4 → W m 494 1 3 → False :=
  fun a0 a1 => G1 494 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c474 : W m 494 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b30 (t := 0) (rises (r := 494) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c475 : E m 1 2 4 → W m 494 2 2 → ¬ W m 494 1 4 → False :=
  fun a0 a1 a2 => G1 494 1 2 4 lt24 lt49 a0 a1 a2

theorem c476 : E m 1 3 4 → W m 494 2 3 → ¬ W m 494 1 4 → False :=
  fun a0 a1 a2 => G1 494 1 3 4 lt34 lt49 a0 a1 a2

theorem c477 : ¬ W m 494 1 2 → W m 494 2 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b25 (t := 1) (rises (r := 494) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c478 : ¬ W m 494 1 3 → W m 494 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b24 (t := 1) (rises (r := 494) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c479 : ¬ W m 494 1 4 → W m 494 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b30 (t := 1) (rises (r := 494) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c480 : E m 2 3 4 → W m 494 3 3 → ¬ W m 494 2 4 → False :=
  fun a0 a1 a2 => G1 494 2 3 4 lt34 lt49 a0 a1 a2

theorem c481 : ¬ W m 494 2 2 → W m 494 3 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b25 (t := 2) (rises (r := 494) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c482 : ¬ W m 494 2 3 → W m 494 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b24 (t := 2) (rises (r := 494) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c483 : E m 3 2 3 → ¬ W m 494 3 2 → False :=
  fun a0 a1 => G0 494 3 2 3 lt23 lt39 a0 (f37 h) a1

theorem c484 : E m 3 2 3 → ¬ W m 494 3 3 → False :=
  fun a0 a1 => G1 494 3 2 3 lt23 lt39 a0 (f37 h) a1

theorem c485 : E m 0 0 1 → ¬ W m 481 1 1 → False :=
  fun a0 a1 => G3 481 0 0 1 lt01 lt19 a0 a1 rfl

theorem c486 : E m 0 0 3 → ¬ W m 481 1 3 → False :=
  fun a0 a1 => G3 481 0 0 3 lt03 lt39 a0 a1 rfl

theorem c487 : E m 0 1 3 → W m 481 1 3 → False :=
  fun a0 a1 => G5 481 0 1 3 lt13 lt39 a0 a1 bitZero bitZero

theorem c488 : E m 0 2 3 → W m 481 1 3 → False :=
  fun a0 a1 => G5 481 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c489 : ¬ W m 481 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → False :=
  fun a0 a1 a2 a3 a4 => b17 (t := 0) (drops (r := 481) (i := 0) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c490 : W m 481 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b12 (t := 0) (rises (r := 481) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c491 : E m 1 0 1 → ¬ W m 481 2 1 → W m 481 1 0 → False :=
  fun a0 a1 a2 => G3 481 1 0 1 lt01 lt19 a0 a1 a2

theorem c492 : E m 1 0 3 → ¬ W m 481 2 3 → W m 481 1 0 → False :=
  fun a0 a1 a2 => G3 481 1 0 3 lt03 lt39 a0 a1 a2

theorem c493 : E m 1 1 2 → ¬ W m 481 2 2 → W m 481 1 1 → False :=
  fun a0 a1 a2 => G3 481 1 1 2 lt12 lt29 a0 a1 a2

theorem c494 : E m 1 1 3 → ¬ W m 481 2 3 → W m 481 1 1 → False :=
  fun a0 a1 a2 => G3 481 1 1 3 lt13 lt39 a0 a1 a2

theorem c495 : E m 1 1 3 → ¬ W m 481 2 3 → W m 481 1 3 → False :=
  fun a0 a1 a2 => G4 481 1 1 3 lt13 lt39 a0 a1 a2

theorem c496 : E m 1 2 3 → ¬ W m 481 2 3 → W m 481 1 3 → False :=
  fun a0 a1 a2 => G4 481 1 2 3 lt23 lt39 a0 a1 a2

theorem c497 : E m 1 3 4 → ¬ W m 481 2 4 → W m 481 1 3 → False :=
  fun a0 a1 a2 => G3 481 1 3 4 lt34 lt49 a0 a1 a2

theorem c498 : W m 481 1 1 → ¬ W m 481 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b18 (t := 1) (drops (r := 481) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c499 : W m 481 1 3 → ¬ W m 481 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b1 (t := 1) (drops (r := 481) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c500 : E m 2 1 2 → ¬ W m 481 3 2 → W m 481 2 1 → False :=
  fun a0 a1 a2 => G3 481 2 1 2 lt12 lt29 a0 a1 a2

theorem c501 : E m 2 1 3 → ¬ W m 481 3 3 → W m 481 2 1 → False :=
  fun a0 a1 a2 => G3 481 2 1 3 lt13 lt39 a0 a1 a2

theorem c502 : E m 2 1 3 → ¬ W m 481 3 3 → W m 481 2 3 → False :=
  fun a0 a1 a2 => G4 481 2 1 3 lt13 lt39 a0 a1 a2

theorem c503 : E m 2 2 3 → ¬ W m 481 3 3 → W m 481 2 2 → False :=
  fun a0 a1 a2 => G3 481 2 2 3 lt23 lt39 a0 a1 a2

theorem c504 : E m 2 2 3 → ¬ W m 481 3 3 → W m 481 2 3 → False :=
  fun a0 a1 a2 => G4 481 2 2 3 lt23 lt39 a0 a1 a2

theorem c505 : W m 481 2 2 → ¬ W m 481 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b0 (t := 2) (drops (r := 481) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c506 : W m 481 2 3 → ¬ W m 481 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b1 (t := 2) (drops (r := 481) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c507 : W m 481 2 4 → ¬ W m 481 3 4 → False :=
  fun a0 a1 => b31 (t := 2) (drops (r := 481) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c508 : E m 3 2 3 → W m 481 3 2 → False :=
  fun a0 a1 => G3 481 3 2 3 lt23 lt39 a0 (f38 h) a1

theorem c509 : E m 3 2 3 → W m 481 3 3 → False :=
  fun a0 a1 => G4 481 3 2 3 lt23 lt39 a0 (f38 h) a1

theorem c510 : E m 3 3 4 → W m 481 3 3 → W m 481 3 4 → False :=
  fun a0 a1 a2 => G2 481 3 3 4 lt34 lt49 a0 (f38 h) a1 a2

theorem c511 : W m 481 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b1 (t := 3) (drops (r := 481) (i := 3) (b := 4) (by decide) (by decide) a0 (f38 h)) a1

theorem c512 : E m 0 0 3 → ¬ W m 297 1 3 → False :=
  fun a0 a1 => G3 297 0 0 3 lt03 lt39 a0 a1 rfl

theorem c513 : E m 0 0 4 → ¬ W m 297 1 4 → False :=
  fun a0 a1 => G3 297 0 0 4 lt04 lt49 a0 a1 rfl

theorem c514 : E m 0 1 3 → ¬ W m 297 1 3 → False :=
  fun a0 a1 => G4 297 0 1 3 lt13 lt39 a0 a1 rfl

theorem c515 : E m 0 2 3 → ¬ W m 297 1 3 → False :=
  fun a0 a1 => G4 297 0 2 3 lt23 lt39 a0 a1 rfl

theorem c516 : E m 1 0 3 → ¬ W m 297 2 3 → W m 297 1 3 → False :=
  fun a0 a1 a2 => G4 297 1 0 3 lt03 lt39 a0 a1 a2

theorem c517 : E m 1 1 3 → ¬ W m 297 2 3 → W m 297 1 3 → False :=
  fun a0 a1 a2 => G4 297 1 1 3 lt13 lt39 a0 a1 a2

theorem c518 : E m 1 2 3 → ¬ W m 297 2 3 → W m 297 1 3 → False :=
  fun a0 a1 a2 => G4 297 1 2 3 lt23 lt39 a0 a1 a2

theorem c519 : E m 1 3 4 → ¬ W m 297 2 3 → W m 297 1 3 → W m 297 1 4 → False :=
  fun a0 a1 a2 a3 => G2 297 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c520 : E m 2 1 3 → ¬ W m 297 3 3 → W m 297 2 3 → False :=
  fun a0 a1 a2 => G4 297 2 1 3 lt13 lt39 a0 a1 a2

theorem c521 : E m 2 3 4 → ¬ W m 297 3 4 → W m 297 2 3 → False :=
  fun a0 a1 a2 => G3 297 2 3 4 lt34 lt49 a0 a1 a2

theorem c522 : W m 297 2 3 → ¬ W m 297 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b32 (t := 2) (drops (r := 297) (i := 3) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c523 : E m 3 3 4 → W m 297 3 3 → False :=
  fun a0 a1 => G3 297 3 3 4 lt34 lt49 a0 (f39 h) a1

theorem c524 : E m 3 3 4 → W m 297 3 4 → False :=
  fun a0 a1 => G4 297 3 3 4 lt34 lt49 a0 (f39 h) a1

theorem c525 : E m 0 3 4 → ¬ W m 312 1 3 → False :=
  fun a0 a1 => G2 312 0 3 4 lt34 lt49 a0 a1 rfl rfl

theorem c526 : W m 312 1 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 => b33 (t := 0) (rises (r := 312) (i := 6) (b := 3) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c527 : E m 1 5 6 → W m 312 2 5 → ¬ W m 312 1 6 → False :=
  fun a0 a1 a2 => G1 312 1 5 6 lt56 lt69 a0 a1 a2

theorem c528 : W m 312 1 3 → ¬ W m 312 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → ¬ E m 1 3 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b32 (t := 1) (drops (r := 312) (i := 3) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c529 : W m 312 2 3 → ¬ W m 312 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b32 (t := 2) (drops (r := 312) (i := 3) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c530 : ¬ W m 312 2 5 → W m 312 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b7 (t := 2) (rises (r := 312) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c531 : E m 3 3 4 → W m 312 3 3 → False :=
  fun a0 a1 => G3 312 3 3 4 lt34 lt49 a0 (f40 h) a1

theorem c532 : ¬ W m 312 3 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 => b7 (t := 3) (rises (r := 312) (i := 5) (b := 3) (by decide) (by decide) a0 (f41 h)) a1 a2

theorem c533 : E m 0 2 3 → ¬ W m 429 1 2 → False :=
  fun a0 a1 => G2 429 0 2 3 lt23 lt39 a0 a1 rfl rfl

theorem c534 : E m 0 2 3 → ¬ W m 429 1 3 → False :=
  fun a0 a1 => G3 429 0 2 3 lt23 lt39 a0 a1 rfl

theorem c535 : E m 1 2 3 → ¬ W m 429 2 2 → W m 429 1 2 → W m 429 1 3 → False :=
  fun a0 a1 a2 a3 => G2 429 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c536 : E m 2 0 2 → ¬ W m 429 3 2 → W m 429 2 2 → False :=
  fun a0 a1 a2 => G4 429 2 0 2 lt02 lt29 a0 a1 a2

theorem c537 : E m 3 1 2 → W m 429 3 2 → False :=
  fun a0 a1 => G4 429 3 1 2 lt12 lt29 a0 (f42 h) a1

theorem c538 : E m 0 0 1 → ¬ W m 453 1 1 → False :=
  fun a0 a1 => G3 453 0 0 1 lt01 lt19 a0 a1 rfl

theorem c539 : E m 0 0 2 → ¬ W m 453 1 0 → False :=
  fun a0 a1 => G2 453 0 0 2 lt02 lt29 a0 a1 rfl rfl

theorem c540 : E m 0 2 4 → ¬ W m 453 1 4 → False :=
  fun a0 a1 => G3 453 0 2 4 lt24 lt49 a0 a1 rfl

theorem c541 : ¬ W m 453 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → False :=
  fun a0 a1 a2 a3 => b34 (t := 0) (drops (r := 453) (i := 2) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c542 : E m 1 0 3 → ¬ W m 453 2 3 → W m 453 1 0 → False :=
  fun a0 a1 a2 => G3 453 1 0 3 lt03 lt39 a0 a1 a2

theorem c543 : E m 1 1 2 → ¬ W m 453 2 1 → W m 453 1 1 → W m 453 1 2 → False :=
  fun a0 a1 a2 a3 => G2 453 1 1 2 lt12 lt29 a0 a1 a2 a3

theorem c544 : E m 1 1 4 → ¬ W m 453 2 1 → W m 453 1 1 → W m 453 1 4 → False :=
  fun a0 a1 a2 a3 => G2 453 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c545 : E m 2 1 2 → ¬ W m 453 3 2 → W m 453 2 1 → False :=
  fun a0 a1 a2 => G3 453 2 1 2 lt12 lt29 a0 a1 a2

theorem c546 : E m 2 1 3 → ¬ W m 453 3 3 → W m 453 2 1 → False :=
  fun a0 a1 a2 => G3 453 2 1 3 lt13 lt39 a0 a1 a2

theorem c547 : E m 2 1 3 → ¬ W m 453 3 3 → W m 453 2 3 → False :=
  fun a0 a1 a2 => G4 453 2 1 3 lt13 lt39 a0 a1 a2

theorem c548 : E m 2 2 3 → ¬ W m 453 3 3 → W m 453 2 3 → False :=
  fun a0 a1 a2 => G4 453 2 2 3 lt23 lt39 a0 a1 a2

theorem c549 : E m 3 2 3 → W m 453 3 2 → False :=
  fun a0 a1 => G3 453 3 2 3 lt23 lt39 a0 (f43 h) a1

theorem c550 : E m 3 2 3 → W m 453 3 3 → False :=
  fun a0 a1 => G4 453 3 2 3 lt23 lt39 a0 (f43 h) a1

theorem c551 : E m 0 2 3 → ¬ W m 132 1 3 → False :=
  fun a0 a1 => G3 132 0 2 3 lt23 lt39 a0 a1 rfl

theorem c552 : W m 132 1 3 → ¬ W m 132 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → ¬ E m 1 3 7 → ¬ E m 1 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b20 (t := 1) (drops (r := 132) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c553 : E m 2 3 4 → ¬ W m 132 3 4 → W m 132 2 3 → False :=
  fun a0 a1 a2 => G3 132 2 3 4 lt34 lt49 a0 a1 a2

theorem c554 : E m 3 4 6 → W m 132 3 4 → False :=
  fun a0 a1 => G3 132 3 4 6 lt46 lt69 a0 (f44 h) a1

theorem c555 : E m 0 0 1 → ¬ W m 385 1 1 → False :=
  fun a0 a1 => G3 385 0 0 1 lt01 lt19 a0 a1 rfl

theorem c556 : E m 0 0 3 → ¬ W m 385 1 3 → False :=
  fun a0 a1 => G3 385 0 0 3 lt03 lt39 a0 a1 rfl

theorem c557 : E m 1 1 3 → ¬ W m 385 2 3 → W m 385 1 1 → False :=
  fun a0 a1 a2 => G3 385 1 1 3 lt13 lt39 a0 a1 a2

theorem c558 : E m 1 1 3 → ¬ W m 385 2 3 → W m 385 1 3 → False :=
  fun a0 a1 a2 => G4 385 1 1 3 lt13 lt39 a0 a1 a2

theorem c559 : E m 1 1 4 → ¬ W m 385 2 4 → W m 385 1 1 → False :=
  fun a0 a1 a2 => G3 385 1 1 4 lt14 lt49 a0 a1 a2

theorem c560 : E m 1 2 3 → ¬ W m 385 2 3 → W m 385 1 3 → False :=
  fun a0 a1 a2 => G4 385 1 2 3 lt23 lt39 a0 a1 a2

theorem c561 : E m 1 3 5 → ¬ W m 385 2 5 → W m 385 1 3 → False :=
  fun a0 a1 a2 => G3 385 1 3 5 lt35 lt59 a0 a1 a2

theorem c562 : E m 2 3 4 → ¬ W m 385 3 4 → W m 385 2 3 → False :=
  fun a0 a1 a2 => G3 385 2 3 4 lt34 lt49 a0 a1 a2

theorem c563 : E m 2 3 4 → ¬ W m 385 3 4 → W m 385 2 4 → False :=
  fun a0 a1 a2 => G4 385 2 3 4 lt34 lt49 a0 a1 a2

theorem c564 : E m 2 3 5 → ¬ W m 385 3 5 → W m 385 2 3 → False :=
  fun a0 a1 a2 => G3 385 2 3 5 lt35 lt59 a0 a1 a2

theorem c565 : W m 385 2 5 → ¬ W m 385 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b5 (t := 2) (drops (r := 385) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c566 : W m 385 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b8 (t := 3) (drops (r := 385) (i := 4) (b := 6) (by decide) (by decide) a0 (f45 h)) a1 a2

theorem c567 : W m 385 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b5 (t := 3) (drops (r := 385) (i := 5) (b := 6) (by decide) (by decide) a0 (f46 h)) a1

theorem c568 : ¬ W m 296 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → ¬ E m 0 3 7 → False :=
  fun a0 a1 a2 a3 a4 => b32 (t := 0) (drops (r := 296) (i := 3) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c569 : W m 296 1 3 → ¬ W m 296 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → ¬ E m 1 3 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b32 (t := 1) (drops (r := 296) (i := 3) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c570 : E m 2 3 4 → ¬ W m 296 3 4 → W m 296 2 3 → False :=
  fun a0 a1 a2 => G3 296 2 3 4 lt34 lt49 a0 a1 a2

theorem c571 : E m 3 4 5 → W m 296 3 4 → False :=
  fun a0 a1 => G3 296 3 4 5 lt45 lt59 a0 (f47 h) a1

theorem c572 : E m 0 2 3 → W m 486 1 2 → False :=
  fun a0 a1 => G1 486 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c573 : E m 0 2 3 → ¬ W m 486 1 3 → False :=
  fun a0 a1 => G3 486 0 2 3 lt23 lt39 a0 a1 rfl

theorem c574 : E m 0 2 4 → W m 486 1 2 → False :=
  fun a0 a1 => G1 486 0 2 4 lt24 lt49 a0 a1 bitZero

theorem c575 : E m 0 3 4 → W m 486 1 3 → False :=
  fun a0 a1 => G0 486 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c576 : E m 0 3 4 → W m 486 1 4 → False :=
  fun a0 a1 => G5 486 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c577 : ¬ W m 486 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → False :=
  fun a0 a1 a2 a3 => b18 (t := 0) (drops (r := 486) (i := 1) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c578 : W m 486 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b24 (t := 0) (rises (r := 486) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c579 : W m 486 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b30 (t := 0) (rises (r := 486) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c580 : E m 1 2 4 → W m 486 2 2 → ¬ W m 486 1 4 → False :=
  fun a0 a1 a2 => G1 486 1 2 4 lt24 lt49 a0 a1 a2

theorem c581 : E m 1 3 4 → W m 486 2 3 → ¬ W m 486 1 3 → False :=
  fun a0 a1 a2 => G0 486 1 3 4 lt34 lt49 a0 a1 a2

theorem c582 : E m 1 3 4 → W m 486 2 3 → ¬ W m 486 1 4 → False :=
  fun a0 a1 a2 => G1 486 1 3 4 lt34 lt49 a0 a1 a2

theorem c583 : W m 486 1 1 → ¬ W m 486 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b18 (t := 1) (drops (r := 486) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c584 : ¬ W m 486 1 2 → W m 486 2 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b25 (t := 1) (rises (r := 486) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c585 : W m 486 1 3 → ¬ W m 486 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b1 (t := 1) (drops (r := 486) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c586 : ¬ W m 486 1 3 → W m 486 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b24 (t := 1) (rises (r := 486) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c587 : E m 2 1 3 → ¬ W m 486 3 1 → W m 486 2 1 → W m 486 2 3 → False :=
  fun a0 a1 a2 a3 => G2 486 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c588 : E m 2 2 3 → W m 486 3 3 → ¬ W m 486 2 2 → ¬ W m 486 2 3 → False :=
  fun a0 a1 a2 a3 => G5 486 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c589 : E m 3 1 2 → W m 486 3 1 → False :=
  fun a0 a1 => G3 486 3 1 2 lt12 lt29 a0 (f48 h) a1

theorem c590 : ¬ W m 486 3 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 => b24 (t := 3) (rises (r := 486) (i := 3) (b := 1) (by decide) (by decide) a0 (f49 h)) a1 a2

theorem c591 : E m 0 0 1 → ¬ W m 449 1 1 → False :=
  fun a0 a1 => G3 449 0 0 1 lt01 lt19 a0 a1 rfl

theorem c592 : E m 0 0 2 → ¬ W m 449 1 2 → False :=
  fun a0 a1 => G3 449 0 0 2 lt02 lt29 a0 a1 rfl

theorem c593 : E m 0 0 3 → ¬ W m 449 1 3 → False :=
  fun a0 a1 => G3 449 0 0 3 lt03 lt39 a0 a1 rfl

theorem c594 : ¬ W m 449 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → ¬ E m 0 0 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b35 (t := 0) (drops (r := 449) (i := 0) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c595 : E m 1 0 3 → ¬ W m 449 2 3 → W m 449 1 0 → False :=
  fun a0 a1 a2 => G3 449 1 0 3 lt03 lt39 a0 a1 a2

theorem c596 : E m 1 1 3 → ¬ W m 449 2 3 → W m 449 1 1 → False :=
  fun a0 a1 a2 => G3 449 1 1 3 lt13 lt39 a0 a1 a2

theorem c597 : E m 1 2 3 → ¬ W m 449 2 3 → W m 449 1 2 → False :=
  fun a0 a1 a2 => G3 449 1 2 3 lt23 lt39 a0 a1 a2

theorem c598 : E m 1 2 3 → ¬ W m 449 2 3 → W m 449 1 3 → False :=
  fun a0 a1 a2 => G4 449 1 2 3 lt23 lt39 a0 a1 a2

theorem c599 : W m 449 1 3 → ¬ W m 449 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b36 (t := 1) (drops (r := 449) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c600 : E m 2 2 3 → ¬ W m 449 3 3 → W m 449 2 3 → False :=
  fun a0 a1 a2 => G4 449 2 2 3 lt23 lt39 a0 a1 a2

theorem c601 : E m 2 3 4 → ¬ W m 449 3 4 → W m 449 2 3 → False :=
  fun a0 a1 a2 => G3 449 2 3 4 lt34 lt49 a0 a1 a2

theorem c602 : W m 449 2 3 → ¬ W m 449 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b36 (t := 2) (drops (r := 449) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c603 : E m 3 3 4 → W m 449 3 3 → False :=
  fun a0 a1 => G3 449 3 3 4 lt34 lt49 a0 (f50 h) a1

theorem c604 : W m 449 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b37 (t := 3) (drops (r := 449) (i := 4) (b := 5) (by decide) (by decide) a0 (f50 h)) a1

theorem c605 : E m 0 0 2 → ¬ W m 389 1 0 → False :=
  fun a0 a1 => G2 389 0 0 2 lt02 lt29 a0 a1 rfl rfl

theorem c606 : E m 0 0 3 → ¬ W m 389 1 3 → False :=
  fun a0 a1 => G3 389 0 0 3 lt03 lt39 a0 a1 rfl

theorem c607 : E m 0 2 4 → ¬ W m 389 1 4 → False :=
  fun a0 a1 => G3 389 0 2 4 lt24 lt49 a0 a1 rfl

theorem c608 : E m 1 0 1 → ¬ W m 389 2 1 → W m 389 1 0 → False :=
  fun a0 a1 a2 => G3 389 1 0 1 lt01 lt19 a0 a1 a2

theorem c609 : E m 1 0 3 → ¬ W m 389 2 3 → W m 389 1 0 → False :=
  fun a0 a1 a2 => G3 389 1 0 3 lt03 lt39 a0 a1 a2

theorem c610 : E m 1 1 3 → ¬ W m 389 2 3 → W m 389 1 3 → False :=
  fun a0 a1 a2 => G4 389 1 1 3 lt13 lt39 a0 a1 a2

theorem c611 : E m 1 3 4 → ¬ W m 389 2 3 → W m 389 1 3 → W m 389 1 4 → False :=
  fun a0 a1 a2 a3 => G2 389 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c612 : E m 2 1 3 → ¬ W m 389 3 3 → W m 389 2 1 → False :=
  fun a0 a1 a2 => G3 389 2 1 3 lt13 lt39 a0 a1 a2

theorem c613 : E m 2 1 3 → ¬ W m 389 3 3 → W m 389 2 3 → False :=
  fun a0 a1 a2 => G4 389 2 1 3 lt13 lt39 a0 a1 a2

theorem c614 : E m 2 2 3 → ¬ W m 389 3 3 → W m 389 2 3 → False :=
  fun a0 a1 a2 => G4 389 2 2 3 lt23 lt39 a0 a1 a2

theorem c615 : E m 3 1 3 → W m 389 3 3 → False :=
  fun a0 a1 => G4 389 3 1 3 lt13 lt39 a0 (f51 h) a1

theorem c616 : E m 3 2 3 → W m 389 3 3 → False :=
  fun a0 a1 => G4 389 3 2 3 lt23 lt39 a0 (f51 h) a1

theorem c617 : E m 3 3 4 → W m 389 3 3 → False :=
  fun a0 a1 => G3 389 3 3 4 lt34 lt49 a0 (f52 h) a1

theorem c618 : E m 0 0 1 → ¬ W m 455 1 0 → False :=
  fun a0 a1 => G2 455 0 0 1 lt01 lt19 a0 a1 rfl rfl

theorem c619 : E m 0 0 1 → ¬ W m 455 1 1 → False :=
  fun a0 a1 => G3 455 0 0 1 lt01 lt19 a0 a1 rfl

theorem c620 : E m 1 0 3 → ¬ W m 455 2 3 → W m 455 1 0 → False :=
  fun a0 a1 a2 => G3 455 1 0 3 lt03 lt39 a0 a1 a2

theorem c621 : E m 1 1 2 → ¬ W m 455 2 2 → W m 455 1 1 → False :=
  fun a0 a1 a2 => G3 455 1 1 2 lt12 lt29 a0 a1 a2

theorem c622 : E m 2 2 3 → ¬ W m 455 3 2 → W m 455 2 2 → W m 455 2 3 → False :=
  fun a0 a1 a2 a3 => G2 455 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c623 : E m 3 1 2 → W m 455 3 2 → False :=
  fun a0 a1 => G4 455 3 1 2 lt12 lt29 a0 (f53 h) a1

theorem c624 : E m 0 1 3 → ¬ W m 230 1 3 → False :=
  fun a0 a1 => G3 230 0 1 3 lt13 lt39 a0 a1 rfl

theorem c625 : E m 0 2 5 → ¬ W m 230 1 2 → False :=
  fun a0 a1 => G2 230 0 2 5 lt25 lt59 a0 a1 rfl rfl

theorem c626 : E m 0 2 6 → ¬ W m 230 1 2 → False :=
  fun a0 a1 => G2 230 0 2 6 lt26 lt69 a0 a1 rfl rfl

theorem c627 : ¬ W m 230 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 5 → ¬ E m 0 1 6 → ¬ E m 0 1 7 → ¬ E m 0 1 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b38 (t := 0) (drops (r := 230) (i := 1) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5 a6 a7

theorem c628 : E m 1 1 2 → ¬ W m 230 2 1 → W m 230 1 1 → W m 230 1 2 → False :=
  fun a0 a1 a2 a3 => G2 230 1 1 2 lt12 lt29 a0 a1 a2 a3

theorem c629 : E m 1 2 3 → ¬ W m 230 2 2 → W m 230 1 2 → W m 230 1 3 → False :=
  fun a0 a1 a2 a3 => G2 230 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c630 : E m 2 1 3 → ¬ W m 230 3 3 → W m 230 2 1 → False :=
  fun a0 a1 a2 => G3 230 2 1 3 lt13 lt39 a0 a1 a2

theorem c631 : W m 230 2 2 → ¬ W m 230 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → ¬ E m 2 2 7 → ¬ E m 2 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b39 (t := 2) (drops (r := 230) (i := 2) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c632 : E m 3 2 3 → W m 230 3 2 → False :=
  fun a0 a1 => G3 230 3 2 3 lt23 lt39 a0 (f54 h) a1

theorem c633 : E m 3 2 3 → W m 230 3 3 → False :=
  fun a0 a1 => G4 230 3 2 3 lt23 lt39 a0 (f54 h) a1

theorem c634 : E m 0 2 4 → W m 495 1 2 → False :=
  fun a0 a1 => G1 495 0 2 4 lt24 lt49 a0 a1 bitZero

theorem c635 : E m 0 3 4 → W m 495 1 3 → False :=
  fun a0 a1 => G1 495 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c636 : W m 495 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b22 (t := 0) (rises (r := 495) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c637 : E m 1 1 4 → W m 495 2 1 → ¬ W m 495 1 4 → False :=
  fun a0 a1 a2 => G1 495 1 1 4 lt14 lt49 a0 a1 a2

theorem c638 : E m 1 2 4 → W m 495 2 2 → ¬ W m 495 1 4 → False :=
  fun a0 a1 a2 => G1 495 1 2 4 lt24 lt49 a0 a1 a2

theorem c639 : E m 1 3 4 → W m 495 2 3 → ¬ W m 495 1 4 → False :=
  fun a0 a1 a2 => G1 495 1 3 4 lt34 lt49 a0 a1 a2

theorem c640 : ¬ W m 495 1 2 → W m 495 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b15 (t := 1) (rises (r := 495) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c641 : ¬ W m 495 1 3 → W m 495 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b12 (t := 1) (rises (r := 495) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c642 : E m 2 1 3 → W m 495 3 1 → ¬ W m 495 2 3 → False :=
  fun a0 a1 a2 => G1 495 2 1 3 lt13 lt39 a0 a1 a2

theorem c643 : E m 2 2 3 → W m 495 3 2 → ¬ W m 495 2 3 → False :=
  fun a0 a1 a2 => G1 495 2 2 3 lt23 lt39 a0 a1 a2

theorem c644 : ¬ W m 495 2 1 → W m 495 3 1 → ¬ E m 2 0 1 → False :=
  fun a0 a1 a2 => b11 (t := 2) (rises (r := 495) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c645 : ¬ W m 495 2 2 → W m 495 3 2 → ¬ E m 2 0 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 a3 => b15 (t := 2) (rises (r := 495) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c646 : E m 3 1 2 → ¬ W m 495 3 1 → False :=
  fun a0 a1 => G0 495 3 1 2 lt12 lt29 a0 (f55 h) a1

theorem c647 : E m 3 1 2 → ¬ W m 495 3 2 → False :=
  fun a0 a1 => G1 495 3 1 2 lt12 lt29 a0 (f55 h) a1

theorem c648 : E m 0 2 3 → ¬ W m 198 1 3 → False :=
  fun a0 a1 => G3 198 0 2 3 lt23 lt39 a0 a1 rfl

theorem c649 : W m 198 1 3 → ¬ W m 198 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → ¬ E m 1 3 7 → ¬ E m 1 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b20 (t := 1) (drops (r := 198) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c650 : E m 2 1 3 → ¬ W m 198 3 3 → W m 198 2 3 → False :=
  fun a0 a1 a2 => G4 198 2 1 3 lt13 lt39 a0 a1 a2

theorem c651 : E m 3 3 4 → W m 198 3 3 → False :=
  fun a0 a1 => G3 198 3 3 4 lt34 lt49 a0 (f56 h) a1

theorem c652 : E m 0 2 3 → ¬ W m 428 1 2 → False :=
  fun a0 a1 => G2 428 0 2 3 lt23 lt39 a0 a1 rfl rfl

theorem c653 : E m 0 2 4 → ¬ W m 428 1 4 → False :=
  fun a0 a1 => G3 428 0 2 4 lt24 lt49 a0 a1 rfl

theorem c654 : ¬ W m 428 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → False :=
  fun a0 a1 a2 a3 a4 => b26 (t := 0) (drops (r := 428) (i := 2) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c655 : ¬ W m 428 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → False :=
  fun a0 a1 a2 a3 => b4 (t := 0) (drops (r := 428) (i := 3) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c656 : E m 1 2 3 → ¬ W m 428 2 2 → W m 428 1 2 → W m 428 1 3 → False :=
  fun a0 a1 a2 a3 => G2 428 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c657 : E m 1 3 4 → ¬ W m 428 2 3 → W m 428 1 3 → W m 428 1 4 → False :=
  fun a0 a1 a2 a3 => G2 428 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c658 : W m 428 1 2 → ¬ W m 428 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b26 (t := 1) (drops (r := 428) (i := 2) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c659 : W m 428 2 2 → ¬ W m 428 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b26 (t := 2) (drops (r := 428) (i := 2) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c660 : W m 428 2 3 → ¬ W m 428 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 2) (drops (r := 428) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c661 : E m 3 2 3 → W m 428 3 2 → False :=
  fun a0 a1 => G3 428 3 2 3 lt23 lt39 a0 (f57 h) a1

theorem c662 : E m 3 2 3 → W m 428 3 3 → False :=
  fun a0 a1 => G4 428 3 2 3 lt23 lt39 a0 (f57 h) a1

theorem c663 : ¬ W m 416 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b5 (t := 0) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c664 : W m 416 1 5 → ¬ W m 416 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b5 (t := 1) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c665 : W m 416 2 5 → ¬ W m 416 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b5 (t := 2) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c666 : W m 416 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b5 (t := 3) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 (f58 h)) a1

theorem c667 : E m 0 0 1 → W m 497 1 0 → False :=
  fun a0 a1 => G1 497 0 0 1 lt01 lt19 a0 a1 bitZero

theorem c668 : E m 0 0 1 → ¬ W m 497 1 1 → False :=
  fun a0 a1 => G3 497 0 0 1 lt01 lt19 a0 a1 rfl

theorem c669 : E m 0 0 3 → ¬ W m 497 1 3 → False :=
  fun a0 a1 => G3 497 0 0 3 lt03 lt39 a0 a1 rfl

theorem c670 : E m 0 1 2 → W m 497 1 2 → False :=
  fun a0 a1 => G5 497 0 1 2 lt12 lt29 a0 a1 bitZero bitZero

theorem c671 : E m 0 1 3 → W m 497 1 3 → False :=
  fun a0 a1 => G5 497 0 1 3 lt13 lt39 a0 a1 bitZero bitZero

theorem c672 : E m 0 2 3 → W m 497 1 2 → False :=
  fun a0 a1 => G0 497 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c673 : E m 0 2 3 → W m 497 1 3 → False :=
  fun a0 a1 => G5 497 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c674 : ¬ W m 497 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → False :=
  fun a0 a1 a2 a3 => b10 (t := 0) (drops (r := 497) (i := 0) (b := 3) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c675 : W m 497 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b11 (t := 0) (rises (r := 497) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c676 : W m 497 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b15 (t := 0) (rises (r := 497) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c677 : W m 497 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b12 (t := 0) (rises (r := 497) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c678 : E m 1 0 1 → W m 497 2 0 → ¬ W m 497 1 1 → False :=
  fun a0 a1 a2 => G1 497 1 0 1 lt01 lt19 a0 a1 a2

theorem c679 : E m 1 0 1 → ¬ W m 497 2 1 → W m 497 1 0 → False :=
  fun a0 a1 a2 => G3 497 1 0 1 lt01 lt19 a0 a1 a2

theorem c680 : E m 1 0 1 → ¬ W m 497 2 1 → W m 497 1 1 → False :=
  fun a0 a1 a2 => G4 497 1 0 1 lt01 lt19 a0 a1 a2

theorem c681 : E m 1 0 2 → ¬ W m 497 2 2 → W m 497 1 0 → False :=
  fun a0 a1 a2 => G3 497 1 0 2 lt02 lt29 a0 a1 a2

theorem c682 : E m 1 0 3 → ¬ W m 497 2 3 → W m 497 1 0 → False :=
  fun a0 a1 a2 => G3 497 1 0 3 lt03 lt39 a0 a1 a2

theorem c683 : E m 1 0 3 → W m 497 2 3 → ¬ W m 497 1 0 → ¬ W m 497 1 3 → False :=
  fun a0 a1 a2 a3 => G5 497 1 0 3 lt03 lt39 a0 a1 a2 a3

theorem c684 : E m 1 1 2 → W m 497 2 1 → ¬ W m 497 1 2 → False :=
  fun a0 a1 a2 => G1 497 1 1 2 lt12 lt29 a0 a1 a2

theorem c685 : E m 1 1 2 → ¬ W m 497 2 2 → W m 497 1 1 → False :=
  fun a0 a1 a2 => G3 497 1 1 2 lt12 lt29 a0 a1 a2

theorem c686 : E m 1 1 2 → W m 497 2 2 → ¬ W m 497 1 1 → ¬ W m 497 1 2 → False :=
  fun a0 a1 a2 a3 => G5 497 1 1 2 lt12 lt29 a0 a1 a2 a3

theorem c687 : E m 1 1 3 → W m 497 2 1 → ¬ W m 497 1 3 → False :=
  fun a0 a1 a2 => G1 497 1 1 3 lt13 lt39 a0 a1 a2

theorem c688 : E m 1 1 3 → W m 497 2 3 → ¬ W m 497 1 1 → ¬ W m 497 1 3 → False :=
  fun a0 a1 a2 a3 => G5 497 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c689 : E m 1 2 3 → W m 497 2 3 → ¬ W m 497 1 2 → ¬ W m 497 1 3 → False :=
  fun a0 a1 a2 a3 => G5 497 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c690 : W m 497 1 0 → ¬ W m 497 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → ¬ E m 1 0 3 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 1) (drops (r := 497) (i := 0) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c691 : ¬ W m 497 1 0 → W m 497 2 0 → False :=
  fun a0 a1 => b13 (t := 1) (rises (r := 497) (i := 0) (b := 0) (by decide) (by decide) a0 a1)

theorem c692 : W m 497 1 1 → ¬ W m 497 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → False :=
  fun a0 a1 a2 a3 => b14 (t := 1) (drops (r := 497) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c693 : ¬ W m 497 1 1 → W m 497 2 1 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b11 (t := 1) (rises (r := 497) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c694 : ¬ W m 497 1 2 → W m 497 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b15 (t := 1) (rises (r := 497) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c695 : W m 497 1 3 → ¬ W m 497 2 3 → False :=
  fun a0 a1 => b16 (t := 1) (drops (r := 497) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c696 : ¬ W m 497 1 3 → W m 497 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b12 (t := 1) (rises (r := 497) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c697 : E m 2 0 1 → W m 497 3 0 → ¬ W m 497 2 1 → False :=
  fun a0 a1 a2 => G1 497 2 0 1 lt01 lt19 a0 a1 a2

theorem c698 : E m 2 0 1 → ¬ W m 497 3 1 → W m 497 2 0 → False :=
  fun a0 a1 a2 => G3 497 2 0 1 lt01 lt19 a0 a1 a2

theorem c699 : E m 2 0 1 → ¬ W m 497 3 1 → W m 497 2 1 → False :=
  fun a0 a1 a2 => G4 497 2 0 1 lt01 lt19 a0 a1 a2

theorem c700 : E m 2 0 2 → ¬ W m 497 3 2 → W m 497 2 0 → False :=
  fun a0 a1 a2 => G3 497 2 0 2 lt02 lt29 a0 a1 a2

theorem c701 : E m 2 0 3 → W m 497 3 3 → ¬ W m 497 2 0 → ¬ W m 497 2 3 → False :=
  fun a0 a1 a2 a3 => G5 497 2 0 3 lt03 lt39 a0 a1 a2 a3

theorem c702 : E m 2 1 2 → W m 497 3 1 → ¬ W m 497 2 2 → False :=
  fun a0 a1 a2 => G1 497 2 1 2 lt12 lt29 a0 a1 a2

theorem c703 : E m 2 1 2 → ¬ W m 497 3 2 → W m 497 2 1 → False :=
  fun a0 a1 a2 => G3 497 2 1 2 lt12 lt29 a0 a1 a2

theorem c704 : E m 2 1 3 → ¬ W m 497 3 1 → W m 497 2 1 → W m 497 2 3 → False :=
  fun a0 a1 a2 a3 => G2 497 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c705 : E m 2 1 3 → W m 497 3 3 → ¬ W m 497 2 1 → ¬ W m 497 2 3 → False :=
  fun a0 a1 a2 a3 => G5 497 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c706 : E m 2 2 3 → W m 497 3 2 → ¬ W m 497 2 3 → False :=
  fun a0 a1 a2 => G1 497 2 2 3 lt23 lt39 a0 a1 a2

theorem c707 : E m 2 2 3 → W m 497 3 3 → ¬ W m 497 2 2 → ¬ W m 497 2 3 → False :=
  fun a0 a1 a2 a3 => G5 497 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c708 : ¬ W m 497 2 0 → W m 497 3 0 → False :=
  fun a0 a1 => b13 (t := 2) (rises (r := 497) (i := 0) (b := 0) (by decide) (by decide) a0 a1)

theorem c709 : W m 497 2 1 → ¬ W m 497 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → False :=
  fun a0 a1 a2 a3 => b14 (t := 2) (drops (r := 497) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c710 : W m 497 2 2 → ¬ W m 497 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b3 (t := 2) (drops (r := 497) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c711 : W m 497 2 3 → ¬ W m 497 3 3 → False :=
  fun a0 a1 => b16 (t := 2) (drops (r := 497) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c712 : ¬ W m 497 2 3 → W m 497 3 3 → ¬ E m 2 0 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b12 (t := 2) (rises (r := 497) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c713 : E m 3 0 2 → W m 497 3 2 → False :=
  fun a0 a1 => G4 497 3 0 2 lt02 lt29 a0 (f59 h) a1

theorem c714 : E m 3 0 3 → ¬ W m 497 3 0 → ¬ W m 497 3 3 → False :=
  fun a0 a1 a2 => G5 497 3 0 3 lt03 lt39 a0 (f60 h) a1 a2

theorem c715 : E m 3 1 2 → W m 497 3 1 → False :=
  fun a0 a1 => G3 497 3 1 2 lt12 lt29 a0 (f59 h) a1

theorem c716 : E m 3 1 3 → ¬ W m 497 3 1 → ¬ W m 497 3 3 → False :=
  fun a0 a1 a2 => G5 497 3 1 3 lt13 lt39 a0 (f60 h) a1 a2

theorem c717 : E m 3 2 3 → W m 497 3 2 → W m 497 3 3 → False :=
  fun a0 a1 a2 => G2 497 3 2 3 lt23 lt39 a0 (f59 h) a1 a2

theorem c718 : E m 3 2 3 → ¬ W m 497 3 2 → ¬ W m 497 3 3 → False :=
  fun a0 a1 a2 => G5 497 3 2 3 lt23 lt39 a0 (f60 h) a1 a2

theorem c719 : W m 497 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b3 (t := 3) (drops (r := 497) (i := 2) (b := 3) (by decide) (by decide) a0 (f59 h)) a1

theorem c720 : ¬ W m 497 3 3 → ¬ E m 3 0 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 a3 => b12 (t := 3) (rises (r := 497) (i := 3) (b := 0) (by decide) (by decide) a0 (f60 h)) a1 a2 a3

theorem c721 : ¬ E m 0 5 6 → W m 180 2 5 → W m 312 2 5 → W m 424 2 5 → ¬ W m 416 2 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c663 h · a0)
    have u1 := yes (c664 h u0 a4 ·)
    have u2 := yes (c167 h u1 a3 ·)
    have u3 := yes (c323 h u1 a1 ·)
    have u4 := yes (c527 h u1 a2 ·)
    have u5 := (c162 h · u2)
    have u6 := (c319 h · u3)
    exact c526 h u4 u6 u5 a0

theorem c722 : ¬ E m 1 2 3 → E m 0 3 4 → W m 501 3 2 → W m 492 3 3 → ¬ W m 313 3 3 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c21 h · a1)
    have u1 := (c24 h · a1)
    have u2 := (c28 h · a1)
    have u3 := (c195 h · u0 u1 u2)
    have u4 := (c417 h a1 ·)
    have u5 := yes (c137 h a1 ·)
    have u6 := (c425 h u4 · a0)
    have u7 := yes (c429 h u6 a3 ·)
    have u8 := (c152 h u7 a4 ·)
    have u9 := yes (c232 h u7 a2 ·)
    have u10 := (c141 h · u8 u5)
    have u11 := (c145 h · u8 u5)
    exact c219 h u3 u9 u10 u11 a0

theorem c723 : E m 2 3 4 → ¬ E m 1 2 3 → W m 497 3 3 → ¬ W m 500 3 2 → ¬ W m 297 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c82 h · a0)
    have u1 := (c86 h · a0)
    have u2 := (c90 h · a0)
    have u3 := (c521 h a0 a4 ·)
    have u4 := yes (c712 h · a2 u0 u1 u2)
    have u5 := (c160 h · a3 u2)
    have u6 := (c159 h · u5 a1)
    have u7 := yes (c158 h u6 ·)
    have u8 := yes (c515 h u7 ·)
    have u9 := (c673 h u7 ·)
    have u10 := (c516 h · u3 u8)
    have u11 := (c517 h · u3 u8)
    exact c696 h u9 u4 u10 u11 a1

theorem c724 : ¬ E m 2 2 3 → E m 1 3 4 → ¬ E m 1 2 3 → ¬ E m 0 3 4 → ¬ E m 3 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c433 h · a4)
    have u1 := (c161 h · a4)
    have u2 := (c160 h · u1 a0)
    have u3 := yes (c429 h · u0 a0)
    have u4 := (c159 h · u2 a2)
    have u5 := yes (c422 h a1 u3 ·)
    have u6 := yes (c158 h u4 ·)
    have u7 := yes (c420 h u5 · a3)
    exact c18 h u6 u7

theorem c725 : W m 501 2 0 → ¬ W m 509 3 0 → ¬ W m 501 3 1 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c213 h · a0)
    have u1 := (c220 h · a2 a0)
    have u2 := (c183 h · u0)
    have u3 := (c181 h · a1 u1)
    have u4 := yes (c179 h · u2)
    have u5 := (c193 h · u2)
    have u6 := yes (c180 h u4 u3 ·)
    exact c196 h u6 a0 u5

theorem c726 : E m 2 3 4 → E m 0 0 3 → ¬ W m 297 3 4 → ¬ W m 500 3 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c669 h a1 ·)
    have u1 := yes (c695 h u0 ·)
    have u2 := yes (c711 h u1 ·)
    have u3 := yes (c512 h a1 ·)
    have u4 := (c521 h a0 a2 ·)
    have u5 := yes (c723 h a0 · u2 a3 a2)
    exact c518 h u5 u4 u3

theorem c727 : E m 1 0 2 → W m 497 1 0 → W m 313 1 0 → ¬ W m 313 3 3 → ¬ W m 497 3 2 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c139 h a0 · a2)
    have u1 := yes (c681 h a0 · a1)
    have u2 := (c151 h · a3 u0)
    exact c710 h u1 a4 u2

theorem c728 : W m 501 2 2 → W m 501 2 3 → ¬ W m 501 3 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c233 h · a2 a0 a1)
    exact c239 h a0 a2 u0

theorem c729 : E m 2 3 5 → W m 388 2 3 → W m 257 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c366 h a0 · a2)
    have u1 := yes (c389 h a0 · a1)
    have u2 := (c371 h · u0)
    exact c392 h u1 u2

theorem c730 : ¬ E m 2 3 4 → ¬ E m 2 3 5 → W m 449 2 3 → W m 484 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c127 h a3 · a0)
    have u1 := yes (c602 h a2 · a0 a1)
    have u2 := yes (c131 h u0 ·)
    exact c603 h u2 u1

theorem c731 : E m 0 0 2 → ¬ W m 501 2 2 → False :=
  by
    intro a0 a1
    have u0 := (c14 h a0 ·)
    have u1 := (c15 h a0 ·)
    have u2 := (c16 h a0 ·)
    have u3 := (c17 h a0 ·)
    have u4 := yes (c186 h a0 ·)
    have u5 := yes (c353 h a0 ·)
    have u6 := yes (c592 h a0 ·)
    have u7 := yes (c119 h · u0 u1)
    have u8 := yes (c385 h · u0 u1 u2 u3)
    have u9 := yes (c216 h u4 a1 ·)
    have u10 := yes (c120 h u9 · u7)
    have u11 := yes (c597 h u9 · u6)
    have u12 := yes (c359 h u9 · u5)
    have u13 := yes (c386 h u9 · u8)
    have u14 := (c729 h · u13 u12)
    have u15 := yes (c730 h · u14 u11 u10)
    have u16 := yes (c601 h u15 · u11)
    have u17 := yes (c364 h u15 · u12)
    have u18 := yes (c604 h u16 ·)
    exact c369 h u18 u17

theorem c732 : W m 481 1 3 → ¬ E m 0 0 3 → False :=
  by
    intro a0 a1
    have u0 := (c487 h · a0)
    have u1 := (c488 h · a0)
    exact c490 h a0 a1 u0 u1

theorem c733 : E m 3 1 3 → W m 501 2 0 → W m 501 3 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c102 h · a0)
    have u1 := (c248 h a0 · a2)
    have u2 := (c182 h · u0)
    exact c725 h a1 u2 u1

theorem c734 : ¬ W m 497 3 3 → ¬ E m 2 0 3 → ¬ E m 2 0 2 → W m 501 2 0 → ¬ W m 497 2 1 → W m 501 3 3 → ¬ E m 3 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c733 h · a3 a5)
    have u1 := yes (c720 h a0 · u0 a6)
    have u2 := yes (c714 h u1 · a0)
    have u3 := (c245 h u1 · a5)
    have u4 := (c697 h · u2 a4)
    exact c235 h a3 u3 u4 a2 a1

theorem c735 : W m 497 1 2 → ¬ E m 0 0 2 → False :=
  by
    intro a0 a1
    have u0 := (c670 h · a0)
    exact c676 h a0 a1 u0

theorem c736 : ¬ E m 0 1 3 → W m 497 1 3 → ¬ E m 0 0 3 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c677 h a1 a2 a0 ·)
    exact c673 h u0 a1

theorem c737 : W m 497 1 3 → ¬ E m 0 0 3 → False :=
  by
    intro a0 a1
    have u0 := (c671 h · a0)
    exact c736 h u0 a0 a1

theorem c738 : W m 497 2 3 → ¬ W m 497 1 1 → ¬ E m 1 0 3 → ¬ W m 497 1 3 → ¬ W m 497 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c688 h · a0 a1 a3)
    have u1 := yes (c696 h a3 a0 a2 u0 ·)
    exact c689 h u1 a0 a4 a3

theorem c739 : E m 2 0 3 → W m 501 2 0 → W m 509 2 0 → W m 501 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c67 h · a0)
    have u1 := yes (c223 h a0 · a1 a3)
    have u2 := yes (c181 h a2 · u0)
    have u3 := (c243 h · u1)
    exact c182 h u2 u3

theorem c740 : ¬ E m 0 0 1 → ¬ E m 1 0 3 → ¬ E m 1 0 1 → ¬ E m 0 0 3 → ¬ W m 501 2 2 → W m 501 2 3 → ¬ E m 3 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c737 h · a3)
    have u1 := (c731 h · a4)
    have u2 := (c735 h · u1)
    have u3 := yes (c241 h a5 ·)
    have u4 := (c719 h · a6)
    have u5 := yes (c179 h · a0)
    have u6 := (c675 h · a0)
    have u7 := yes (c180 h u5 · a2)
    have u8 := (c693 h u6 · a2)
    have u9 := yes (c674 h · a0 u1 a3)
    have u10 := yes (c192 h · a0 u1 a3)
    have u11 := (c198 h · a4 u10)
    have u12 := yes (c690 h u9 · a2 u11 a1)
    have u13 := yes (c212 h u10 · a2 u11 a1)
    have u14 := (c700 h · u4 u12)
    have u15 := (c738 h · u6 a1 u0 u2)
    have u16 := (c739 h · u13 u7 a5)
    have u17 := yes (c734 h · u16 u14 u13 u8 u3 a6)
    have u18 := (c705 h · u17 u8 u15)
    have u19 := yes (c712 h u15 u17 u16 u18 ·)
    have u20 := yes (c707 h u19 u17 · u15)
    have u21 := (c686 h · u20 u6 u2)
    exact c694 h u2 u20 u11 u21

theorem c741 : ¬ E m 3 1 2 → W m 501 3 3 → ¬ W m 501 3 2 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c252 h a2 · a0)
    have u1 := (c100 h · u0)
    have u2 := yes (c244 h u0 · a2)
    have u3 := (c182 h · u1)
    have u4 := yes (c236 h · u2)
    have u5 := yes (c725 h u4 u3 ·)
    have u6 := (c733 h · u4 a1)
    exact c251 h u5 a0 u6

theorem c742 : E m 1 0 1 → ¬ W m 497 2 1 → ¬ E m 0 0 3 → ¬ E m 0 0 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c679 h a0 a1 ·)
    have u1 := (c680 h a0 a1 ·)
    have u2 := yes (c674 h u0 · a3 a2)
    exact c668 h u2 u1

theorem c743 : E m 0 0 1 → ¬ W m 497 2 1 → ¬ E m 2 1 2 → ¬ W m 485 3 1 → ¬ W m 313 3 1 → ¬ W m 501 2 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c133 h a0 ·)
    have u1 := yes (c184 h a0 ·)
    have u2 := yes (c282 h a0 ·)
    have u3 := yes (c352 h a0 ·)
    have u4 := yes (c591 h a0 ·)
    have u5 := yes (c668 h a0 ·)
    have u6 := (c203 h · a5 u1)
    have u7 := yes (c692 h u5 a1 u6 ·)
    have u8 := (c54 h u7 ·)
    have u9 := (c55 h u7 ·)
    have u10 := (c56 h u7 ·)
    have u11 := (c57 h u7 ·)
    have u12 := yes (c144 h u7 · u0)
    have u13 := yes (c356 h u7 · u3)
    have u14 := yes (c596 h u7 · u4)
    have u15 := (c216 h · a5 u8)
    have u16 := yes (c194 h u15 ·)
    have u17 := yes (c117 h u16 ·)
    have u18 := yes (c136 h u16 ·)
    have u19 := yes (c284 h u16 ·)
    have u20 := yes (c384 h u16 ·)
    have u21 := yes (c123 h u17 · u9)
    have u22 := yes (c143 h u7 · u0 u18)
    have u23 := yes (c292 h u7 · u2 u19)
    have u24 := yes (c387 h u20 · u9 u10 u11)
    have u25 := (c150 h · a4 u22 u12)
    have u26 := yes (c302 h u23 a3 a2 u25 ·)
    have u27 := (c729 h · u24 u13)
    have u28 := (c97 h u26 ·)
    exact c730 h u28 u27 u14 u21

theorem c744 : ¬ W m 497 2 1 → ¬ E m 0 0 3 → ¬ E m 2 1 2 → ¬ W m 509 3 0 → ¬ W m 485 3 1 → ¬ W m 313 3 1 → ¬ W m 501 2 2 → W m 501 2 3 → ¬ E m 3 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c731 h · a6)
    have u1 := (c742 h · a0 a1 u0)
    have u2 := (c743 h · a0 a2 a4 a5 a6)
    have u3 := yes (c179 h · u2)
    have u4 := yes (c740 h u2 · u1 a1 a6 a7 a8)
    have u5 := yes (c180 h u3 · u1)
    have u6 := (c48 h u4 ·)
    have u7 := yes (c181 h u5 a3 ·)
    have u8 := (c216 h · a6 u6)
    have u9 := (c146 h u7 a5 ·)
    have u10 := (c299 h u7 a4 ·)
    have u11 := yes (c194 h u8 ·)
    have u12 := yes (c136 h u11 ·)
    have u13 := yes (c284 h u11 ·)
    have u14 := (c140 h u4 u9 · u12)
    have u15 := (c291 h u4 u10 · u13)
    have u16 := (c134 h · u14)
    exact c287 h u15 u2 u0 a1 u16

theorem c745 : ¬ E m 1 2 3 → ¬ E m 1 0 3 → E m 1 0 1 → ¬ E m 0 0 1 → W m 495 2 3 → E m 2 1 3 → ¬ E m 1 1 3 → ¬ E m 1 1 2 → ¬ E m 0 0 3 → ¬ W m 486 3 1 → ¬ W m 485 3 1 → ¬ W m 501 2 2 → W m 501 2 3 → ¬ E m 3 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
    have u0 := (c36 h a2 ·)
    have u1 := (c85 h a5 ·)
    have u2 := (c731 h · a11)
    have u3 := (c216 h · a11 a0)
    have u4 := yes (c219 h · a12 a1 a6 a0)
    have u5 := yes (c641 h · a4 a1 a6 a0)
    have u6 := (c188 h · u3)
    have u7 := yes (c194 h u3 ·)
    have u8 := (c189 h · u4)
    have u9 := (c635 h · u5)
    have u10 := yes (c284 h u7 ·)
    have u11 := yes (c573 h u7 ·)
    have u12 := (c724 h u1 · a0 u9 a13)
    have u13 := yes (c298 h u10 · u12)
    have u14 := yes (c585 h u11 · u12)
    have u15 := (c300 h a5 a10 · u13)
    have u16 := (c587 h a5 a9 · u14)
    have u17 := (c290 h a2 u15 ·)
    have u18 := (c583 h · u16 a7 a6 u0)
    have u19 := yes (c287 h u17 a3 u2 a8 ·)
    have u20 := yes (c577 h u18 u6 u8 ·)
    exact c29 h u19 u20

theorem c746 : E m 0 2 3 → E m 1 2 3 → ¬ E m 2 1 2 → ¬ W m 429 3 2 → W m 503 3 2 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c253 h a0 ·)
    have u1 := yes (c533 h a0 ·)
    have u2 := yes (c534 h a0 ·)
    have u3 := (c255 h a1 · u0)
    have u4 := yes (c535 h a1 · u1 u2)
    have u5 := yes (c261 h u3 a4 · a2)
    exact c536 h u5 a3 u4

theorem c747 : E m 0 3 4 → ¬ E m 0 2 3 → E m 1 2 3 → E m 1 0 1 → ¬ E m 0 0 1 → E m 2 1 3 → ¬ E m 0 0 3 → ¬ W m 485 3 1 → ¬ E m 0 0 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c31 h · a0)
    have u1 := (c33 h · a0)
    have u2 := yes (c287 h · a4 a8 a6 u0)
    have u3 := yes (c289 h · a1 u1)
    have u4 := yes (c290 h a3 · u2)
    have u5 := yes (c294 h a2 · u3)
    exact c300 h a5 a7 u4 u5

theorem c748 : ¬ E m 0 0 1 → ¬ W m 497 2 3 → W m 495 2 3 → ¬ W m 509 2 0 → E m 2 1 3 → ¬ E m 1 1 3 → ¬ E m 1 1 2 → ¬ E m 0 0 3 → ¬ E m 2 1 2 → ¬ W m 486 3 1 → ¬ W m 429 3 2 → ¬ W m 489 3 1 → ¬ W m 485 3 1 → W m 503 3 2 → ¬ W m 501 2 2 → W m 501 2 3 → ¬ E m 3 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
    have u0 := (c86 h a4 ·)
    have u1 := (c731 h · a14)
    have u2 := yes (c179 h · a0)
    have u3 := yes (c674 h · a0 u1 a7)
    have u4 := yes (c180 h u2 a3 ·)
    have u5 := (c682 h · a1 u3)
    have u6 := yes (c745 h · u5 u4 a0 a2 a4 a5 a6 a7 a9 a12 a14 a15 a16)
    have u7 := (c59 h u6 ·)
    have u8 := (c746 h · u6 a8 a10 a13)
    have u9 := (c747 h · u8 u6 u4 a0 a4 a7 a12 u1)
    have u10 := yes (c308 h · u9)
    have u11 := yes (c434 h · u9)
    have u12 := yes (c313 h u10 · u7)
    have u13 := yes (c436 h u11 · u7)
    have u14 := (c314 h a4 a11 · u12)
    have u15 := yes (c438 h u13 · u0)
    have u16 := (c309 h u4 u14 ·)
    have u17 := yes (c440 h u15 ·)
    have u18 := yes (c307 h u16 a0 u1 a7 ·)
    have u19 := (c460 h u17 ·)
    have u20 := yes (c445 h u18 ·)
    have u21 := (c456 h a4 u19 ·)
    exact c449 h u4 u21 u20

theorem c749 : ¬ E m 0 3 4 → ¬ W m 492 2 2 → ¬ E m 0 2 3 → E m 1 2 3 → W m 489 1 1 → W m 437 1 1 → E m 2 1 3 → ¬ E m 1 1 3 → ¬ E m 1 1 2 → E m 3 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c59 h a3 ·)
    have u1 := (c316 h a9 ·)
    have u2 := (c280 h a9 ·)
    have u3 := yes (c308 h · a0)
    have u4 := yes (c419 h · a0)
    have u5 := yes (c313 h u3 · u0)
    have u6 := (c421 h a3 a1 · u4)
    have u7 := (c314 h a6 u1 · u5)
    have u8 := yes (c418 h u6 a2 ·)
    have u9 := yes (c311 h a4 u7 a8 a7 ·)
    have u10 := yes (c272 h u8 ·)
    have u11 := yes (c273 h u8 ·)
    have u12 := yes (c275 h u9 · a5 u11)
    have u13 := yes (c276 h a3 · u10)
    exact c278 h a6 u2 u12 u13

theorem c750 : E m 1 2 3 → W m 489 1 1 → W m 437 1 1 → ¬ E m 0 1 3 → E m 2 1 3 → ¬ E m 1 1 3 → ¬ E m 1 1 2 → ¬ E m 0 0 3 → ¬ E m 2 1 2 → ¬ W m 492 3 2 → E m 3 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have u0 := (c89 h a4 ·)
    have u1 := (c88 h a4 ·)
    have u2 := (c87 h a4 ·)
    have u3 := (c86 h a4 ·)
    have u4 := (c85 h a4 ·)
    have u5 := (c537 h a10 ·)
    have u6 := yes (c263 h a10 ·)
    have u7 := (c105 h a10 ·)
    have u8 := (c46 h a0 ·)
    have u9 := (c59 h a0 ·)
    have u10 := (c60 h a0 ·)
    have u11 := (c61 h a0 ·)
    have u12 := (c62 h a0 ·)
    have u13 := (c746 h · a0 a8 u5 u6)
    have u14 := (c254 h · a7 a3 u13)
    have u15 := (c256 h a0 · u14)
    have u16 := yes (c261 h u15 u6 · a8)
    have u17 := (c73 h u16 ·)
    have u18 := (c428 h · a9 u4 u17)
    have u19 := yes (c749 h · u18 u13 a0 a1 a2 a4 a5 a6 a10)
    have u20 := (c118 h u19 ·)
    have u21 := yes (c525 h u19 ·)
    have u22 := (c124 h u20 · u8 u9)
    have u23 := yes (c528 h u21 · u9 u10 u11 u12)
    have u24 := (c128 h u22 · u17 u3)
    have u25 := yes (c529 h u23 · u3 u2 u1 u0)
    have u26 := yes (c132 h u24 u7 ·)
    exact c531 h u26 u25

theorem c751 : ¬ E m 0 0 3 → ¬ E m 2 1 2 → E m 3 1 2 → ¬ W m 501 2 2 → W m 501 2 3 → ¬ E m 3 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c105 h a2 ·)
    have u1 := (c432 h · a5 u0)
    have u2 := (c101 h · a2)
    have u3 := (c182 h · u2)
    have u4 := (c715 h a2 ·)
    have u5 := yes (c646 h a2 ·)
    have u6 := (c589 h a2 ·)
    have u7 := (c537 h a2 ·)
    have u8 := (c316 h a2 ·)
    have u9 := (c303 h a2 ·)
    have u10 := yes (c263 h a2 ·)
    have u11 := (c154 h a2 ·)
    have u12 := (c731 h · a3)
    have u13 := (c735 h · u12)
    have u14 := yes (c433 h · a5)
    have u15 := (c737 h · a0)
    have u16 := yes (c744 h · a0 a1 u3 u9 u11 a3 a4 a5)
    have u17 := (c684 h · u16 u13)
    have u18 := (c687 h · u16 u15)
    have u19 := (c699 h · u4 u16)
    have u20 := yes (c709 h u16 u4 a1 ·)
    have u21 := (c181 h · u3 u19)
    have u22 := yes (c644 h · u5 u19)
    have u23 := (c85 h u20 ·)
    have u24 := yes (c642 h u20 u5 ·)
    have u25 := (c704 h u20 u4 u16 ·)
    have u26 := yes (c429 h · u14 u23)
    have u27 := yes (c748 h · u25 u24 u21 u20 u18 u17 a0 a1 u6 u7 u8 u9 u10 a3 a4 a5)
    have u28 := (c2 h u27 ·)
    have u29 := (c7 h u27 ·)
    have u30 := (c8 h u27 ·)
    have u31 := yes (c270 h u27 ·)
    have u32 := yes (c282 h u27 ·)
    have u33 := yes (c305 h u27 ·)
    have u34 := (c750 h · u33 u31 u29 u20 u18 u17 a0 a1 u1 a2)
    have u35 := (c216 h · a3 u34)
    have u36 := yes (c425 h · u26 u34)
    have u37 := yes (c194 h u35 ·)
    have u38 := (c417 h · u36)
    have u39 := (c18 h u37 ·)
    have u40 := yes (c284 h u37 ·)
    have u41 := (c724 h u23 · u34 u38 a5)
    have u42 := (c636 h · u28 u30 u39 u38)
    have u43 := yes (c298 h u40 · u41)
    have u44 := (c637 h · u22 u42)
    have u45 := (c300 h u20 u9 · u43)
    exact c297 h u32 u45 u17 u18 u44

theorem c752 : ¬ E m 2 1 2 → E m 3 1 2 → ¬ E m 3 2 3 → ¬ W m 501 2 2 → W m 501 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c751 h · a0 a1 a3 a4 a2)
    have u1 := (c20 h u0 ·)
    have u2 := yes (c187 h u0 ·)
    have u3 := yes (c194 h · u1)
    have u4 := yes (c216 h u3 a3 ·)
    exact c210 h u4 a3 u3 u2

theorem c753 : W m 501 2 3 → ¬ W m 501 3 2 → False :=
  by
    intro a0 a1
    have u0 := (c249 h · a1)
    have u1 := yes (c241 h a0 ·)
    have u2 := (c728 h · a0 a1)
    have u3 := yes (c741 h · u1 a1)
    have u4 := yes (c247 h u3 · a1)
    have u5 := (c225 h · u4 u2)
    exact c752 h u5 u3 u0 u2 a0

theorem c754 : ¬ E m 0 0 2 → ¬ W m 305 2 2 → ¬ W m 489 2 2 → ¬ E m 0 0 1 → ¬ W m 501 3 2 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c179 h · a3)
    have u1 := (c753 h · a4)
    have u2 := (c218 h · u1)
    have u3 := (c191 h · u2)
    have u4 := yes (c194 h · u3)
    have u5 := (c211 h · u1 u4)
    have u6 := yes (c216 h u4 · u5)
    have u7 := (c227 h · a4 u6)
    have u8 := yes (c239 h u6 a4 ·)
    have u9 := (c85 h · u8)
    have u10 := yes (c234 h u8 · u6)
    have u11 := yes (c741 h · u10 a4)
    have u12 := (c715 h u11 ·)
    have u13 := (c709 h · u12 u7 u9)
    have u14 := (c101 h · u11)
    have u15 := (c182 h · u14)
    have u16 := (c187 h · u2)
    have u17 := (c742 h · u13 u16 a0)
    have u18 := yes (c674 h · a3 a0 u16)
    have u19 := yes (c192 h · a3 a0 u16)
    have u20 := yes (c180 h u0 · u17)
    have u21 := (c200 h · u1 u19)
    have u22 := yes (c181 h u20 u15 ·)
    have u23 := (c698 h u22 u12 ·)
    have u24 := yes (c690 h u18 u23 u17 · u21)
    have u25 := (c310 h u24 a2 ·)
    have u26 := (c451 h u24 a1 ·)
    have u27 := yes (c307 h u25 a3 a0 u16 ·)
    exact c445 h u27 u26

theorem c755 : ¬ E m 1 3 4 → ¬ E m 0 3 4 → ¬ E m 0 0 1 → ¬ W m 501 3 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c434 h · a1)
    have u1 := yes (c308 h · a1)
    have u2 := (c753 h · a3)
    have u3 := (c218 h · u2)
    have u4 := (c191 h · u3)
    have u5 := yes (c194 h · u4)
    have u6 := (c211 h · u2 u5)
    have u7 := yes (c216 h u5 · u6)
    have u8 := (c227 h · a3 u7)
    have u9 := (c221 h · a3 u7)
    have u10 := yes (c239 h u7 a3 ·)
    have u11 := yes (c234 h u10 · u7)
    have u12 := yes (c741 h · u11 a3)
    have u13 := yes (c647 h u12 ·)
    have u14 := yes (c645 h · u13 u9 u8)
    have u15 := (c317 h u12 ·)
    have u16 := (c90 h u10 ·)
    have u17 := yes (c313 h u1 · a0)
    have u18 := yes (c436 h u0 · a0)
    have u19 := (c315 h u10 u15 · u17)
    have u20 := yes (c438 h u18 · u16)
    have u21 := yes (c440 h u20 ·)
    have u22 := (c460 h u21 ·)
    have u23 := (c457 h u10 u22 ·)
    have u24 := yes (c754 h · u23 u19 a2 a3)
    have u25 := (c4 h u24 ·)
    have u26 := (c15 h u24 ·)
    have u27 := yes (c306 h u24 ·)
    have u28 := yes (c443 h u24 ·)
    have u29 := yes (c312 h u27 u19 u6 ·)
    have u30 := (c454 h u29 u23 u28 ·)
    have u31 := yes (c638 h u29 u14 ·)
    have u32 := (c447 h · u30)
    exact c636 h u31 u25 u32 u26 a1

theorem c756 : E m 0 2 4 → W m 444 1 3 → E m 1 3 4 → ¬ E m 1 1 2 → ¬ W m 501 3 2 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c66 h · a2)
    have u1 := (c753 h · a4)
    have u2 := (c218 h · u1)
    have u3 := (c191 h · u2)
    have u4 := yes (c194 h · u3)
    have u5 := (c211 h · u1 u4)
    have u6 := yes (c216 h u4 · u5)
    have u7 := (c227 h · a4 u6)
    have u8 := (c221 h · a4 u6)
    have u9 := yes (c239 h u6 a4 ·)
    have u10 := yes (c234 h u9 · u6)
    have u11 := yes (c741 h · u10 a4)
    have u12 := yes (c647 h u11 ·)
    have u13 := yes (c645 h · u12 u8 u7)
    have u14 := (c106 h u11 ·)
    have u15 := (c105 h u11 ·)
    have u16 := (c249 h · a4)
    have u17 := (c107 h u11 ·)
    have u18 := (c471 h · u16 u15 u14 u17)
    have u19 := yes (c463 h a0 ·)
    have u20 := yes (c464 h a0 ·)
    have u21 := (c634 h a0 ·)
    have u22 := yes (c468 h a2 · a1 u20)
    have u23 := yes (c640 h u21 u13 · a3)
    have u24 := (c470 h u9 u18 · u22)
    have u25 := (c40 h u23 ·)
    have u26 := (c41 h u23 ·)
    exact c469 h u19 u24 u5 u0 u25 u26

theorem c757 : ¬ E m 0 3 4 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 0 0 1 → ¬ W m 501 3 2 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c753 h · a4)
    have u1 := (c218 h · u0)
    have u2 := (c191 h · u1)
    have u3 := yes (c194 h · u2)
    have u4 := (c211 h · u0 u3)
    have u5 := yes (c216 h u3 · u4)
    have u6 := yes (c239 h u5 a4 ·)
    have u7 := yes (c234 h u6 · u5)
    have u8 := yes (c741 h · u7 a4)
    have u9 := yes (c647 h u8 ·)
    have u10 := yes (c643 h u6 u9 ·)
    have u11 := yes (c263 h u8 ·)
    have u12 := yes (c260 h u6 u11 ·)
    have u13 := (c93 h u6 ·)
    have u14 := (c92 h u6 ·)
    have u15 := (c91 h u6 ·)
    have u16 := (c90 h u6 ·)
    have u17 := (c187 h · u1)
    have u18 := yes (c755 h · a0 a3 a4)
    have u19 := (c49 h · u18)
    have u20 := (c66 h · u18)
    have u21 := yes (c639 h u18 u10 ·)
    have u22 := yes (c257 h · u12 u19 a2 u4)
    have u23 := yes (c254 h u22 u17 · u2)
    have u24 := (c13 h u23 ·)
    have u25 := (c25 h u23 ·)
    have u26 := (c26 h u23 ·)
    have u27 := yes (c514 h u23 ·)
    have u28 := yes (c466 h · a0 u25 u26)
    have u29 := (c756 h · u28 u18 a1 a4)
    have u30 := yes (c119 h · u2 u29)
    have u31 := yes (c636 h u21 · u24 u29 a0)
    have u32 := yes (c122 h u30 · u4 u20)
    have u33 := yes (c513 h u31 ·)
    have u34 := yes (c125 h u6 · u32)
    have u35 := yes (c519 h u18 · u27 u33)
    have u36 := yes (c131 h u34 ·)
    have u37 := yes (c522 h u35 · u16 u15 u14 u13)
    exact c523 h u36 u37

theorem c758 : ¬ W m 501 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c185 h · a0)
    exact c192 h a0 a1 u0 a2

theorem c759 : ¬ E m 1 1 3 → ¬ E m 0 0 1 → ¬ W m 501 3 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c753 h · a2)
    have u1 := (c218 h · u0)
    have u2 := (c187 h · u1)
    have u3 := yes (c758 h · a1 u2)
    have u4 := (c200 h · u0 u3)
    have u5 := (c193 h · a1)
    have u6 := (c191 h · u1)
    have u7 := yes (c194 h · u6)
    have u8 := (c211 h · u0 u7)
    have u9 := yes (c216 h u7 · u8)
    have u10 := yes (c239 h u9 a2 ·)
    have u11 := yes (c234 h u10 · u9)
    have u12 := yes (c741 h · u11 a2)
    have u13 := yes (c647 h u12 ·)
    have u14 := yes (c643 h u10 u13 ·)
    have u15 := yes (c247 h u12 · a2)
    have u16 := (c715 h u12 ·)
    have u17 := (c303 h u12 ·)
    have u18 := yes (c641 h · u14 u4 a0 u8)
    have u19 := (c635 h · u18)
    have u20 := yes (c755 h · u19 a1 a2)
    have u21 := yes (c757 h u19 · a0 a1 a2)
    have u22 := (c64 h · u20)
    have u23 := (c35 h · u21)
    have u24 := (c38 h · u21)
    have u25 := (c202 h u21 · u5)
    have u26 := yes (c238 h u25 u15 ·)
    have u27 := (c299 h u26 u17 ·)
    have u28 := (c698 h u26 u16 ·)
    have u29 := (c296 h · u27 u23 u24 u4 u22)
    have u30 := (c690 h · u28 u23 u24 u4)
    have u31 := (c283 h · u29)
    exact c674 h u30 a1 u31 u2

theorem c760 : ¬ E m 0 0 1 → ¬ W m 501 3 2 → False :=
  by
    intro a0 a1
    have u0 := (c753 h · a1)
    have u1 := (c218 h · u0)
    have u2 := (c191 h · u1)
    have u3 := yes (c194 h · u2)
    have u4 := (c211 h · u0 u3)
    have u5 := yes (c216 h u3 · u4)
    have u6 := yes (c239 h u5 a1 ·)
    have u7 := yes (c234 h u6 · u5)
    have u8 := yes (c741 h · u7 a1)
    have u9 := (c103 h u8 ·)
    have u10 := (c93 h u6 ·)
    have u11 := (c92 h u6 ·)
    have u12 := (c91 h u6 ·)
    have u13 := (c90 h u6 ·)
    have u14 := (c249 h · a1)
    have u15 := (c288 h · a0)
    have u16 := yes (c759 h · a0 a1)
    have u17 := (c55 h u16 ·)
    have u18 := (c56 h u16 ·)
    have u19 := (c57 h u16 ·)
    have u20 := (c58 h u16 ·)
    have u21 := yes (c755 h u17 · a0 a1)
    have u22 := (c33 h · u21)
    have u23 := yes (c137 h u21 ·)
    have u24 := (c285 h u21 ·)
    have u25 := (c286 h u21 ·)
    have u26 := yes (c525 h u21 ·)
    have u27 := yes (c119 h · u2 u22)
    have u28 := yes (c145 h u16 · u23)
    have u29 := (c293 h u16 · u15 u24)
    have u30 := yes (c528 h u26 · u17 u18 u19 u20)
    have u31 := yes (c152 h u6 · u28)
    have u32 := yes (c529 h u30 · u13 u12 u11 u10)
    have u33 := (c153 h · u31)
    have u34 := (c531 h · u32)
    have u35 := yes (c304 h · u33 u9 u14)
    have u36 := (c131 h · u34)
    have u37 := yes (c301 h u6 u35 · u29)
    have u38 := (c125 h u6 u36 ·)
    have u39 := (c295 h · u37 u25)
    exact c122 h u27 u38 u4 u39

theorem c761 : ¬ W m 501 3 2 → False :=
  by
    intro a0
    have u0 := (c753 h · a0)
    have u1 := (c218 h · u0)
    have u2 := (c187 h · u1)
    have u3 := (c191 h · u1)
    have u4 := yes (c194 h · u3)
    have u5 := (c211 h · u0 u4)
    have u6 := yes (c216 h u4 · u5)
    have u7 := (c227 h · a0 u6)
    have u8 := yes (c239 h u6 a0 ·)
    have u9 := (c85 h · u8)
    have u10 := yes (c234 h u8 · u6)
    have u11 := yes (c741 h · u10 a0)
    have u12 := yes (c263 h u11 ·)
    have u13 := (c623 h u11 ·)
    have u14 := (c715 h u11 ·)
    have u15 := yes (c260 h u8 u12 ·)
    have u16 := (c709 h · u14 u7 u9)
    have u17 := yes (c760 h · a0)
    have u18 := (c7 h u17 ·)
    have u19 := yes (c184 h u17 ·)
    have u20 := yes (c618 h u17 ·)
    have u21 := yes (c619 h u17 ·)
    have u22 := yes (c668 h u17 ·)
    have u23 := (c254 h · u2 u18 u3)
    have u24 := (c206 h · u0 u19)
    have u25 := yes (c257 h u23 u15 · u24 u5)
    have u26 := yes (c692 h u22 u16 · u24)
    have u27 := yes (c620 h u25 · u20)
    have u28 := yes (c621 h u26 · u21)
    exact c622 h u8 u13 u28 u27

theorem c762 : W m 501 2 3 → ¬ E m 1 1 3 → ¬ W m 501 1 3 → ¬ E m 1 2 3 → ¬ W m 501 1 0 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c201 h · a0 a4 a2)
    exact c219 h a2 a0 u0 a1 a3

theorem c763 : ¬ E m 1 1 3 → E m 0 3 4 → ¬ E m 1 2 3 → E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c761 h ·)
    have u1 := (c28 h · a1)
    have u2 := yes (c158 h · u1)
    have u3 := yes (c159 h u2 · a2)
    have u4 := (c7 h a3 ·)
    have u5 := (c373 h · u4 u1)
    have u6 := (c1 h a3 ·)
    have u7 := (c195 h · u6 u4 u1)
    have u8 := yes (c448 h a1 ·)
    have u9 := (c33 h · a1)
    have u10 := (c11 h a3 ·)
    have u11 := (c10 h a3 ·)
    have u12 := (c9 h a3 ·)
    have u13 := (c8 h a3 ·)
    have u14 := (c6 h a3 ·)
    have u15 := (c12 h a3 ·)
    have u16 := yes (c627 h · u14 u4 u13 u12 u11 u10 u15)
    have u17 := yes (c538 h a3 ·)
    have u18 := yes (c485 h a3 ·)
    have u19 := yes (c442 h a3 ·)
    have u20 := (c183 h a3 ·)
    have u21 := (c376 h u5 · a0 a2)
    have u22 := (c762 h · a0 u7 a2 u20)
    have u23 := (c232 h · u0 u22)
    have u24 := yes (c160 h u3 · u23)
    have u25 := yes (c161 h u24 ·)
    have u26 := yes (c382 h u25 ·)
    have u27 := (c459 h u25 ·)
    have u28 := (c509 h u25 ·)
    have u29 := (c550 h u25 ·)
    have u30 := (c633 h u25 ·)
    have u31 := yes (c380 h u21 u26 · u23)
    have u32 := (c456 h u31 u27 ·)
    have u33 := (c501 h u31 u28 ·)
    have u34 := (c546 h u31 u29 ·)
    have u35 := (c630 h u31 u30 ·)
    have u36 := (c453 h · u32 u19 u8)
    have u37 := yes (c498 h u18 u33 · a0 u36)
    have u38 := (c543 h u37 u34 u17 ·)
    have u39 := (c628 h u37 u35 u16 ·)
    have u40 := yes (c541 h u38 u1 u9 ·)
    exact c625 h u40 u39

theorem c764 : E m 3 2 3 → W m 505 2 1 → W m 313 2 1 → False :=
  by
    intro a0 a1 a2
    have u0 := (c104 h · a0)
    have u1 := (c156 h a0 ·)
    have u2 := (c402 h · u0)
    have u3 := (c149 h · u1 a2)
    exact c400 h a1 u2 u3

theorem c765 : E m 0 3 4 → ¬ E m 1 2 3 → E m 0 0 1 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c485 h a2 ·)
    have u1 := yes (c393 h a2 ·)
    have u2 := yes (c352 h a2 ·)
    have u3 := yes (c133 h a2 ·)
    have u4 := (c28 h · a0)
    have u5 := yes (c137 h a0 ·)
    have u6 := yes (c158 h · u4)
    have u7 := yes (c159 h u6 · a1)
    have u8 := yes (c763 h · a0 a1 a2)
    have u9 := (c37 h · u8)
    have u10 := yes (c356 h u8 · u2)
    have u11 := yes (c494 h u8 · u0)
    have u12 := yes (c143 h u8 · u3 u5)
    have u13 := yes (c397 h u1 · u9)
    have u14 := (c764 h · u13 u12)
    have u15 := (c161 h · u14)
    have u16 := yes (c160 h u7 u15 ·)
    have u17 := yes (c363 h u16 · u10)
    have u18 := yes (c504 h u16 · u11)
    have u19 := (c368 h · u17)
    exact c511 h u18 u19

theorem c766 : E m 2 3 4 → W m 385 2 3 → W m 257 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c364 h a0 · a2)
    have u1 := yes (c562 h a0 · a1)
    have u2 := (c369 h · u0)
    have u3 := (c370 h · u0)
    exact c566 h u1 u2 u3

theorem c767 : E m 1 1 3 → E m 0 0 1 → False :=
  by
    intro a0 a1
    have u0 := yes (c591 h a1 ·)
    have u1 := yes (c555 h a1 ·)
    have u2 := yes (c485 h a1 ·)
    have u3 := yes (c352 h a1 ·)
    have u4 := yes (c356 h a0 · u3)
    have u5 := yes (c494 h a0 · u2)
    have u6 := yes (c557 h a0 · u1)
    have u7 := yes (c596 h a0 · u0)
    have u8 := (c766 h · u6 u4)
    have u9 := yes (c506 h u5 · u8)
    have u10 := yes (c511 h u9 ·)
    have u11 := (c603 h u10 ·)
    have u12 := yes (c602 h u7 u11 u8 ·)
    have u13 := yes (c366 h u12 · u4)
    have u14 := yes (c564 h u12 · u6)
    have u15 := (c371 h · u13)
    exact c567 h u14 u15

theorem c768 : ¬ E m 0 2 3 → ¬ E m 1 0 3 → ¬ E m 1 2 3 → E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c761 h ·)
    have u1 := (c765 h · a2 a3)
    have u2 := yes (c434 h · u1)
    have u3 := (c767 h · a3)
    have u4 := (c183 h a3 ·)
    have u5 := (c213 h u4 ·)
    have u6 := yes (c485 h a3 ·)
    have u7 := yes (c442 h a3 ·)
    have u8 := yes (c393 h a3 ·)
    have u9 := yes (c331 h a3 ·)
    have u10 := yes (c133 h a3 ·)
    have u11 := (c7 h a3 ·)
    have u12 := (c1 h a3 ·)
    have u13 := yes (c158 h · a0)
    have u14 := (c195 h · u12 u11 a0)
    have u15 := (c254 h · u12 u11 a0)
    have u16 := (c334 h · u12 u11 a0)
    have u17 := yes (c159 h u13 · a2)
    have u18 := (c762 h · u3 u14 a2 u4)
    have u19 := (c257 h u15 · a1 u3 a2)
    have u20 := (c343 h u16 · a1 u3 a2)
    have u21 := (c232 h · u0 u18)
    have u22 := yes (c160 h u17 · u21)
    have u23 := yes (c161 h u22 ·)
    have u24 := (c104 h · u23)
    have u25 := (c112 h u23 ·)
    have u26 := (c156 h u23 ·)
    have u27 := yes (c250 h u23 ·)
    have u28 := yes (c350 h u23 ·)
    have u29 := (c459 h u23 ·)
    have u30 := (c508 h u23 ·)
    have u31 := (c402 h · u24)
    have u32 := (c440 h · u25)
    have u33 := (c224 h · u27 u5 u18)
    have u34 := yes (c242 h u18 u27 u33 · u21)
    have u35 := (c346 h · u28 u20)
    have u36 := (c456 h u34 u29 ·)
    have u37 := (c438 h · u32 u35)
    have u38 := (c70 h · u34)
    have u39 := (c71 h · u34)
    have u40 := (c259 h u34 · u19)
    have u41 := (c450 h · u36 u7)
    have u42 := yes (c436 h u2 u37 ·)
    have u43 := (c400 h · u31 u39)
    have u44 := yes (c264 h u40 ·)
    have u45 := (c64 h · u42)
    have u46 := yes (c397 h u8 u43 ·)
    have u47 := (c349 h u44 ·)
    have u48 := (c38 h · u46)
    have u49 := yes (c142 h u46 · u10)
    have u50 := yes (c493 h u46 · u6)
    have u51 := yes (c341 h u9 · u41 u48 a1 u45)
    have u52 := (c147 h · u26 u49)
    have u53 := yes (c505 h u50 u30 u21 ·)
    have u54 := yes (c348 h u51 u47 u38 u52 u33 ·)
    exact c95 h u54 u53

theorem c769 : ¬ E m 3 3 4 → E m 2 1 3 → ¬ E m 2 2 3 → E m 0 2 3 → ¬ E m 1 2 3 → E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c86 h a1 ·)
    have u1 := (c765 h · a4 a5)
    have u2 := (c8 h a5 ·)
    have u3 := (c2 h a5 ·)
    have u4 := (c18 h a3 ·)
    have u5 := (c335 h · u3 u2 u4 u1)
    have u6 := (c333 h a3 ·)
    have u7 := yes (c117 h a3 ·)
    have u8 := (c767 h · a5)
    have u9 := yes (c485 h a5 ·)
    have u10 := (c131 h · a0)
    have u11 := (c511 h · a0)
    have u12 := (c127 h · u10 u0)
    have u13 := (c501 h a1 u11 ·)
    have u14 := yes (c123 h u7 u12 ·)
    have u15 := (c65 h · u14)
    have u16 := yes (c724 h a2 u14 a4 u1 ·)
    have u17 := (c340 h u14 · u5)
    have u18 := yes (c498 h u9 u13 · u8 u15)
    have u19 := yes (c350 h u16 ·)
    have u20 := yes (c345 h a1 u19 · u17)
    exact c336 h u18 u20 u6

theorem c770 : E m 2 1 3 → ¬ E m 2 2 3 → ¬ E m 1 0 3 → ¬ E m 1 2 3 → E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c761 h ·)
    have u1 := yes (c768 h · a2 a3 a4)
    have u2 := yes (c191 h u1 ·)
    have u3 := yes (c218 h u2 ·)
    have u4 := (c1 h a4 ·)
    have u5 := (c737 h · u4)
    have u6 := (c767 h · a4)
    have u7 := (c696 h u5 · a2 u6 a3)
    have u8 := (c0 h a4 ·)
    have u9 := (c735 h · u8)
    have u10 := yes (c393 h a4 ·)
    have u11 := yes (c184 h a4 ·)
    have u12 := (c71 h · a0)
    have u13 := yes (c769 h · a0 a1 u1 a3 a4)
    have u14 := (c109 h · u13)
    have u15 := (c111 h · u13)
    have u16 := (c112 h · u13)
    have u17 := yes (c720 h · u14 u15 u16)
    have u18 := yes (c705 h a0 u17 · u7)
    have u19 := (c684 h · u18 u9)
    have u20 := yes (c397 h u10 · u19)
    have u21 := yes (c214 h u11 · u19 u6)
    have u22 := yes (c400 h u20 · u12)
    have u23 := yes (c229 h a0 · u21 u3)
    have u24 := yes (c402 h u22 ·)
    exact c246 h u24 u23 u0

theorem c771 : W m 497 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → ¬ W m 497 2 3 → ¬ W m 497 2 0 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c712 h a3 a0 · a1 a2)
    exact c701 h u0 a0 a4 a3

theorem c772 : ¬ E m 3 2 3 → ¬ E m 3 0 3 → ¬ W m 497 3 3 → ¬ E m 2 2 3 → ¬ W m 502 1 2 → W m 497 1 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c719 h · a0)
    have u1 := yes (c720 h a2 a1 · a0)
    have u2 := (c710 h · u0 a3)
    have u3 := (c103 h · u1)
    have u4 := yes (c716 h u1 · a2)
    have u5 := (c685 h · u2 a5)
    have u6 := yes (c383 h · u3)
    have u7 := (c702 h · u4 u2)
    have u8 := (c375 h a4 · u5)
    exact c379 h u8 u6 u7

theorem c773 : ¬ E m 2 2 3 → ¬ E m 1 0 3 → ¬ E m 1 2 3 → E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c765 h · a2 a3)
    have u1 := (c8 h a3 ·)
    have u2 := yes (c768 h · a1 a2 a3)
    have u3 := (c18 h u2 ·)
    have u4 := (c474 h · u1 u3 u0)
    have u5 := (c2 h a3 ·)
    have u6 := (c335 h · u5 u1 u3 u0)
    have u7 := (c372 h u2 ·)
    have u8 := (c333 h u2 ·)
    have u9 := (c1 h a3 ·)
    have u10 := (c737 h · u9)
    have u11 := (c767 h · a3)
    have u12 := (c696 h u10 · a1 u11 a2)
    have u13 := yes (c434 h · u0)
    have u14 := (c667 h a3 ·)
    have u15 := (c691 h u14 ·)
    have u16 := (c708 h u15 ·)
    have u17 := yes (c668 h a3 ·)
    have u18 := yes (c555 h a3 ·)
    have u19 := yes (c352 h a3 ·)
    have u20 := (c770 h · a0 a1 a2 a3)
    have u21 := (c771 h · u20 a0 u12 u15)
    have u22 := (c714 h · u16 u21)
    have u23 := yes (c772 h · u22 u21 a0 u7 u17)
    have u24 := (c112 h u23 ·)
    have u25 := yes (c350 h u23 ·)
    have u26 := yes (c484 h u23 ·)
    have u27 := (c440 h · u24)
    have u28 := yes (c482 h · u26 u20 a0)
    have u29 := (c476 h · u28 u4)
    have u30 := yes (c436 h u13 · u29)
    have u31 := yes (c438 h u30 u27 ·)
    have u32 := yes (c347 h u31 u25 ·)
    have u33 := yes (c480 h u31 u26 ·)
    have u34 := (c339 h · u32 u8 u6)
    have u35 := yes (c479 h u4 u33 · u34 u29)
    have u36 := yes (c358 h u35 · u19)
    have u37 := yes (c559 h u35 · u18)
    have u38 := yes (c365 h u31 · u36)
    have u39 := yes (c563 h u31 · u37)
    have u40 := (c369 h · u38)
    have u41 := (c370 h · u38)
    exact c566 h u39 u40 u41

theorem c774 : ¬ E m 1 0 3 → ¬ E m 1 2 3 → E m 0 0 1 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c761 h ·)
    have u1 := yes (c485 h a2 ·)
    have u2 := yes (c352 h a2 ·)
    have u3 := (c183 h a2 ·)
    have u4 := yes (c768 h · a0 a1 a2)
    have u5 := (c190 h u4 ·)
    have u6 := yes (c773 h · a0 a1 a2)
    have u7 := yes (c231 h u6 u0 ·)
    have u8 := (c199 h · u7 u3 u5)
    have u9 := yes (c217 h u5 u7 u8 ·)
    have u10 := yes (c355 h u9 · u2)
    have u11 := yes (c493 h u9 · u1)
    have u12 := yes (c362 h u6 · u10)
    have u13 := yes (c503 h u6 · u11)
    have u14 := (c368 h · u12)
    exact c511 h u13 u14

theorem c775 : E m 2 2 3 → ¬ E m 1 2 3 → E m 0 0 1 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c761 h ·)
    have u1 := (c765 h · a1 a2)
    have u2 := yes (c434 h · u1)
    have u3 := yes (c774 h · a1 a2)
    have u4 := (c49 h u3 ·)
    have u5 := yes (c436 h u2 · u4)
    have u6 := (c53 h u3 ·)
    have u7 := (c52 h u3 ·)
    have u8 := (c51 h u3 ·)
    have u9 := (c50 h u3 ·)
    have u10 := (c183 h a2 ·)
    have u11 := (c7 h a2 ·)
    have u12 := (c1 h a2 ·)
    have u13 := (c90 h a0 ·)
    have u14 := yes (c232 h a0 u0 ·)
    have u15 := yes (c438 h u5 · u13)
    have u16 := yes (c201 h u3 u14 u10 ·)
    have u17 := yes (c440 h u15 ·)
    have u18 := yes (c195 h u16 u12 u11 ·)
    have u19 := (c329 h u17 ·)
    have u20 := yes (c318 h u18 ·)
    have u21 := (c325 h a0 u19 ·)
    exact c324 h u20 u21 u4 u9 u8 u7 u6

theorem c776 : E m 3 3 4 → ¬ E m 2 2 3 → ¬ W m 497 2 3 → ¬ E m 1 3 8 → ¬ E m 1 3 7 → ¬ E m 1 3 6 → ¬ E m 1 3 5 → ¬ E m 1 3 4 → ¬ E m 1 2 3 → ¬ W m 497 2 0 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c109 h · a0)
    have u1 := (c111 h · a0)
    have u2 := (c112 h · a0)
    have u3 := (c651 h a0 ·)
    have u4 := (c161 h · u2)
    have u5 := yes (c720 h · u0 u1 u2)
    have u6 := (c160 h · u4 a1)
    have u7 := yes (c771 h u5 · a1 a2 a9)
    have u8 := (c159 h · u6 a8)
    have u9 := (c650 h u7 u3 ·)
    have u10 := yes (c158 h u8 ·)
    have u11 := (c649 h · u9 a7 a6 a5 a4 a3)
    exact c648 h u10 u11

theorem c777 : E m 0 2 3 → E m 2 3 4 → ¬ E m 1 3 8 → ¬ E m 1 3 7 → ¬ E m 1 3 6 → ¬ E m 1 3 5 → ¬ E m 1 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c384 h a0 ·)
    have u1 := yes (c551 h a0 ·)
    have u2 := yes (c387 h u0 · a6 a5 a4)
    have u3 := yes (c552 h u1 · a6 a5 a4 a3 a2)
    have u4 := yes (c388 h a1 · u2)
    have u5 := yes (c553 h a1 · u3)
    have u6 := (c390 h · u4)
    have u7 := yes (c391 h u4 u6 ·)
    exact c554 h u7 u5

theorem c778 : ¬ E m 1 2 3 → E m 0 0 1 → False :=
  by
    intro a0 a1
    have u0 := (c767 h · a1)
    have u1 := (c667 h a1 ·)
    have u2 := (c691 h u1 ·)
    have u3 := (c1 h a1 ·)
    have u4 := (c737 h · u3)
    have u5 := (c183 h a1 ·)
    have u6 := (c7 h a1 ·)
    have u7 := (c765 h · a0 a1)
    have u8 := yes (c434 h · u7)
    have u9 := yes (c774 h · a0 a1)
    have u10 := (c49 h u9 ·)
    have u11 := (c50 h u9 ·)
    have u12 := (c51 h u9 ·)
    have u13 := (c52 h u9 ·)
    have u14 := (c53 h u9 ·)
    have u15 := (c683 h u9 · u1 u4)
    have u16 := yes (c436 h u8 · u10)
    have u17 := (c775 h · a0 a1)
    have u18 := (c776 h · u17 u15 u14 u13 u12 u11 u10 a0 u2)
    have u19 := (c440 h · u18)
    have u20 := yes (c438 h u16 u19 ·)
    have u21 := (c82 h · u20)
    have u22 := (c86 h · u20)
    have u23 := (c777 h · u20 u14 u13 u12 u11 u10)
    have u24 := yes (c158 h · u23)
    have u25 := (c195 h · u3 u6 u23)
    have u26 := yes (c159 h u24 · a0)
    have u27 := (c762 h · u0 u25 a0 u5)
    have u28 := yes (c160 h u26 · u17)
    have u29 := (c242 h u27 · u21 u22 u17)
    have u30 := yes (c161 h u28 ·)
    exact c250 h u30 u29

theorem c779 : ¬ E m 0 2 3 → E m 0 0 1 → False :=
  by
    intro a0 a1
    have u0 := yes (c761 h ·)
    have u1 := yes (c668 h a1 ·)
    have u2 := (c767 h · a1)
    have u3 := yes (c778 h · a1)
    have u4 := (c42 h · u3)
    have u5 := yes (c692 h u1 · u4 u2)
    have u6 := (c183 h a1 ·)
    have u7 := (c213 h u6 ·)
    have u8 := yes (c538 h a1 ·)
    have u9 := yes (c485 h a1 ·)
    have u10 := yes (c265 h a1 ·)
    have u11 := (c8 h a1 ·)
    have u12 := (c7 h a1 ·)
    have u13 := (c2 h a1 ·)
    have u14 := (c1 h a1 ·)
    have u15 := (c195 h · u14 u12 a0)
    have u16 := (c254 h · u14 u12 a0)
    have u17 := (c334 h · u14 u12 a0)
    have u18 := (c209 h u3 · u15)
    have u19 := (c256 h u3 · u16)
    have u20 := (c338 h u3 · u17)
    have u21 := (c222 h · u0 u7 u18)
    have u22 := yes (c240 h u18 u0 u21 ·)
    have u23 := (c258 h u22 · u19)
    have u24 := yes (c703 h u22 · u5)
    have u25 := (c262 h · u23)
    have u26 := (c713 h · u24)
    have u27 := yes (c719 h u24 ·)
    have u28 := yes (c351 h · u26 u25)
    have u29 := (c269 h u27 ·)
    have u30 := (c508 h u27 ·)
    have u31 := (c549 h u27 ·)
    have u32 := yes (c344 h u22 u28 · u20)
    have u33 := (c268 h u22 u29 ·)
    have u34 := (c500 h u22 u30 ·)
    have u35 := (c545 h u22 u31 ·)
    have u36 := yes (c498 h u9 u34 u4 u2 ·)
    have u37 := (c267 h u36 u33 u10 ·)
    have u38 := yes (c337 h u36 u32 ·)
    have u39 := (c544 h u36 u35 u8 ·)
    have u40 := (c266 h · u37)
    have u41 := yes (c335 h u38 u13 u11 · u40)
    exact c540 h u41 u39

theorem c780 : E m 0 0 1 → False :=
  by
    intro a0
    have u0 := yes (c761 h ·)
    have u1 := (c183 h a0 ·)
    have u2 := yes (c668 h a0 ·)
    have u3 := (c213 h u1 ·)
    have u4 := (c767 h · a0)
    have u5 := yes (c778 h · a0)
    have u6 := (c42 h · u5)
    have u7 := (c59 h u5 ·)
    have u8 := (c60 h u5 ·)
    have u9 := (c61 h u5 ·)
    have u10 := (c62 h u5 ·)
    have u11 := (c63 h u5 ·)
    have u12 := yes (c692 h u2 · u6 u4)
    have u13 := yes (c779 h · a0)
    have u14 := yes (c117 h u13 ·)
    have u15 := (c190 h u13 ·)
    have u16 := (c777 h u13 · u11 u10 u9 u8 u7)
    have u17 := yes (c121 h u5 · u14)
    have u18 := (c208 h u5 · u15)
    have u19 := yes (c127 h u17 · u16)
    have u20 := (c222 h · u0 u3 u18)
    have u21 := (c130 h · u19)
    have u22 := yes (c240 h u18 u0 u20 ·)
    have u23 := (c719 h · u21)
    exact c703 h u22 u23 u12

theorem c781 : ¬ W m 509 1 0 → False :=
  by
    intro a0
    have u0 := (c780 h ·)
    exact c179 h a0 u0

theorem c782 : W m 501 1 1 → False :=
  by
    intro a0
    have u0 := (c780 h ·)
    exact c193 h a0 u0

theorem c783 : W m 493 1 1 → False :=
  by
    intro a0
    have u0 := (c780 h ·)
    exact c406 h a0 u0

theorem c784 : W m 497 1 1 → False :=
  by
    intro a0
    have u0 := (c780 h ·)
    exact c675 h a0 u0

theorem c785 : E m 1 2 3 → E m 0 2 3 → False :=
  by
    intro a0 a1
    have u0 := yes (c761 h ·)
    have u1 := (c780 h ·)
    have u2 := (c784 h ·)
    have u3 := yes (c191 h a1 ·)
    have u4 := yes (c218 h u3 ·)
    have u5 := (c673 h a1 ·)
    have u6 := (c672 h a1 ·)
    have u7 := yes (c515 h a1 ·)
    have u8 := (c190 h a1 ·)
    have u9 := yes (c117 h a1 ·)
    have u10 := (c20 h · a1)
    have u11 := (c48 h · a0)
    have u12 := (c59 h a0 ·)
    have u13 := (c60 h a0 ·)
    have u14 := (c61 h a0 ·)
    have u15 := (c62 h a0 ·)
    have u16 := (c63 h a0 ·)
    have u17 := (c689 h a0 · u6 u5)
    have u18 := yes (c121 h a0 · u9)
    have u19 := (c208 h a0 · u8)
    have u20 := yes (c518 h a0 · u7)
    have u21 := (c777 h a1 · u16 u15 u14 u13 u12)
    have u22 := yes (c127 h u18 · u21)
    have u23 := (c231 h · u0 u19)
    have u24 := (c130 h · u22)
    have u25 := yes (c131 h u22 ·)
    have u26 := yes (c740 h u1 u11 · u10 u19 u4 u24)
    have u27 := (c109 h · u25)
    have u28 := (c111 h · u25)
    have u29 := (c523 h u25 ·)
    have u30 := (c678 h u26 · u2)
    have u31 := yes (c720 h · u27 u28 u24)
    have u32 := (c520 h · u29 u20)
    exact c771 h u31 u32 u23 u17 u30

theorem c786 : E m 1 0 1 → ¬ W m 501 2 2 → ¬ W m 497 3 2 → W m 497 1 0 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c782 h ·)
    have u1 := yes (c761 h ·)
    have u2 := yes (c679 h a0 · a3)
    have u3 := (c196 h a0 · u0)
    have u4 := (c703 h · a2 u2)
    have u5 := (c222 h · u1 u3 a1)
    exact c240 h a1 u1 u5 u4

theorem c787 : ¬ W m 501 2 2 → ¬ E m 3 2 3 → E m 0 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c782 h ·)
    have u1 := (c780 h ·)
    have u2 := yes (c761 h ·)
    have u3 := (c719 h · a1)
    have u4 := (c785 h · a2)
    have u5 := yes (c191 h a2 ·)
    have u6 := yes (c218 h u5 ·)
    have u7 := (c28 h a2 ·)
    have u8 := (c18 h a2 ·)
    have u9 := (c420 h · u8 u7)
    have u10 := (c20 h · a2)
    have u11 := (c14 h · a2)
    have u12 := yes (c674 h · u1 u11 u10)
    have u13 := (c372 h a2 ·)
    have u14 := yes (c117 h a2 ·)
    have u15 := (c231 h · u2 a0)
    have u16 := (c724 h u15 · u4 u7 a1)
    have u17 := yes (c123 h u14 · u16)
    have u18 := (c786 h · a0 u3 u12)
    have u19 := (c215 h u0 · u18)
    have u20 := yes (c740 h u1 · u18 u10 a0 u6 a1)
    have u21 := (c228 h · u2 u19 a0)
    have u22 := (c50 h u20 ·)
    have u23 := (c51 h u20 ·)
    have u24 := (c52 h u20 ·)
    have u25 := (c53 h u20 ·)
    have u26 := yes (c240 h a0 u2 · u21)
    have u27 := (c752 h u21 · a1 a0 u6)
    have u28 := (c777 h a2 · u25 u24 u23 u22 u16)
    have u29 := (c73 h u26 ·)
    have u30 := yes (c383 h · u27)
    have u31 := yes (c127 h u17 · u28)
    have u32 := yes (c379 h · u30 u21)
    have u33 := yes (c131 h u31 ·)
    have u34 := yes (c375 h u13 u32 ·)
    have u35 := yes (c431 h u33 ·)
    have u36 := (c43 h u34 ·)
    have u37 := yes (c430 h · u35 u29 u28)
    exact c426 h u9 u37 u36 u16

theorem c788 : ¬ E m 3 2 3 → E m 0 2 3 → False :=
  by
    intro a0 a1
    have u0 := (c780 h ·)
    have u1 := (c782 h ·)
    have u2 := (c785 h · a1)
    have u3 := (c20 h · a1)
    have u4 := (c14 h · a1)
    have u5 := yes (c674 h · u0 u4 u3)
    have u6 := (c572 h a1 ·)
    have u7 := yes (c462 h a1 ·)
    have u8 := yes (c461 h a1 ·)
    have u9 := yes (c416 h a1 ·)
    have u10 := yes (c415 h a1 ·)
    have u11 := (c372 h a1 ·)
    have u12 := (c190 h a1 ·)
    have u13 := (c28 h a1 ·)
    have u14 := (c18 h a1 ·)
    have u15 := (c719 h · a0)
    have u16 := yes (c787 h · a0 a1)
    have u17 := (c205 h · u16 u1 u12)
    have u18 := yes (c217 h u12 u16 · u17)
    have u19 := (c375 h u11 · u17)
    have u20 := (c584 h u6 · u17)
    have u21 := (c39 h u18 ·)
    have u22 := (c40 h u18 ·)
    have u23 := (c41 h u18 ·)
    have u24 := yes (c681 h u18 · u5)
    have u25 := yes (c423 h u10 · u2 u21)
    have u26 := yes (c469 h u8 · u2 u21 u22 u23)
    have u27 := yes (c710 h u24 u15 ·)
    have u28 := (c377 h u27 · u19)
    have u29 := yes (c383 h u28 ·)
    have u30 := (c103 h u29 ·)
    have u31 := (c105 h u29 ·)
    have u32 := (c106 h u29 ·)
    have u33 := (c107 h u29 ·)
    have u34 := yes (c590 h · u30 a0)
    have u35 := (c432 h · a0 u31)
    have u36 := (c471 h · a0 u31 u32 u33)
    have u37 := yes (c588 h u27 u34 u20 ·)
    have u38 := (c427 h u27 u35 u25 ·)
    have u39 := (c470 h u27 u36 u26 ·)
    have u40 := yes (c424 h u9 u38 ·)
    have u41 := (c468 h u40 u39 u7 ·)
    have u42 := yes (c582 h u40 u37 ·)
    have u43 := (c465 h · u41)
    have u44 := yes (c467 h u41 u43 ·)
    have u45 := yes (c579 h u42 · u14 u13)
    exact c32 h u45 u44

theorem c789 : W m 501 2 2 → E m 0 2 3 → False :=
  by
    intro a0 a1
    have u0 := (c782 h ·)
    have u1 := yes (c788 h · a1)
    have u2 := (c661 h u1 ·)
    have u3 := yes (c381 h u1 ·)
    have u4 := (c785 h · a1)
    have u5 := yes (c652 h a1 ·)
    have u6 := (c372 h a1 ·)
    have u7 := (c190 h a1 ·)
    have u8 := (c205 h · a0 u0 u7)
    have u9 := yes (c217 h u7 a0 · u8)
    have u10 := (c375 h u6 · u8)
    have u11 := (c39 h u9 ·)
    have u12 := (c40 h u9 ·)
    have u13 := (c41 h u9 ·)
    have u14 := (c377 h · u3 u10)
    have u15 := yes (c379 h u10 u3 ·)
    have u16 := yes (c658 h u5 · u4 u11 u12 u13)
    have u17 := (c79 h u15 ·)
    have u18 := (c80 h u15 ·)
    have u19 := (c81 h u15 ·)
    exact c659 h u16 u2 u14 u17 u18 u19

theorem c790 : E m 2 1 2 → E m 0 2 3 → False :=
  by
    intro a0 a1
    have u0 := yes (c761 h ·)
    have u1 := (c782 h ·)
    have u2 := (c780 h ·)
    have u3 := (c789 h · a1)
    have u4 := yes (c788 h · a1)
    have u5 := (c508 h u4 ·)
    have u6 := (c156 h u4 ·)
    have u7 := (c20 h · a1)
    have u8 := (c14 h · a1)
    have u9 := yes (c228 h a0 u0 · u3)
    have u10 := (c149 h a0 u6 ·)
    have u11 := (c500 h a0 u5 ·)
    have u12 := yes (c215 h u1 u9 ·)
    have u13 := (c138 h u12 u10 ·)
    have u14 := (c491 h u12 u11 ·)
    have u15 := (c134 h · u13)
    exact c489 h u14 u2 u8 u7 u15

theorem c791 : E m 0 2 3 → False :=
  by
    intro a0
    have u0 := yes (c761 h ·)
    have u1 := (c372 h a0 ·)
    have u2 := yes (c652 h a0 ·)
    have u3 := (c785 h · a0)
    have u4 := yes (c788 h · a0)
    have u5 := yes (c381 h u4 ·)
    have u6 := (c661 h u4 ·)
    have u7 := (c789 h · a0)
    have u8 := (c231 h · u0 u7)
    have u9 := (c790 h · a0)
    have u10 := yes (c240 h u7 u0 · u9)
    have u11 := yes (c379 h · u5 u9)
    have u12 := (c73 h u10 ·)
    have u13 := (c74 h u10 ·)
    have u14 := (c75 h u10 ·)
    have u15 := yes (c375 h u1 u11 ·)
    have u16 := (c659 h · u6 u8 u12 u13 u14)
    have u17 := (c43 h u15 ·)
    have u18 := (c44 h u15 ·)
    have u19 := (c45 h u15 ·)
    exact c658 h u2 u16 u3 u17 u18 u19

theorem c792 : ¬ W m 500 1 2 → False :=
  by
    intro a0
    have u0 := (c791 h ·)
    exact c158 h a0 u0

theorem c793 : ¬ W m 501 1 2 → False :=
  by
    intro a0
    have u0 := (c791 h ·)
    exact c194 h a0 u0

theorem c794 : W m 180 1 3 → False :=
  by
    intro a0
    have u0 := (c791 h ·)
    exact c321 h a0 u0

theorem c795 : ¬ E m 2 1 2 → E m 0 1 3 → ¬ W m 501 2 2 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c793 h ·)
    have u1 := yes (c761 h ·)
    have u2 := (c782 h ·)
    have u3 := (c780 h ·)
    have u4 := (c791 h ·)
    have u5 := (c24 h a1 ·)
    have u6 := (c26 h a1 ·)
    have u7 := (c25 h a1 ·)
    have u8 := yes (c655 h · u5 u7 u6)
    have u9 := yes (c624 h a1 ·)
    have u10 := yes (c216 h u0 a2 ·)
    have u11 := (c210 h u10 a2 u0 ·)
    have u12 := (c187 h · u11)
    have u13 := yes (c211 h u10 · u0)
    have u14 := (c48 h · u10)
    have u15 := (c204 h · a2 u0)
    have u16 := (c231 h · u1 a2)
    have u17 := yes (c240 h a2 u1 · a0)
    have u18 := (c73 h u17 ·)
    have u19 := (c74 h u17 ·)
    have u20 := (c75 h u17 ·)
    have u21 := (c76 h u17 ·)
    have u22 := (c77 h u17 ·)
    have u23 := yes (c222 h u17 u1 · a2)
    have u24 := (c196 h · u23 u2)
    have u25 := yes (c740 h u3 u14 u24 u12 a2 u13 ·)
    have u26 := yes (c483 h u25 ·)
    have u27 := (c632 h u25 ·)
    have u28 := (c661 h u25 ·)
    have u29 := yes (c481 h · u26 a0)
    have u30 := (c631 h · u27 u16 u18 u19 u20 u21 u22)
    have u31 := (c659 h · u28 u16 u18 u19 u20)
    have u32 := yes (c477 h · u29 u15)
    have u33 := (c629 h u10 u30 · u9)
    have u34 := (c656 h u10 u31 · u8)
    have u35 := (c472 h · u32)
    have u36 := (c625 h · u33)
    have u37 := (c626 h · u33)
    exact c654 h u34 u4 u35 u36 u37

theorem c796 : E m 2 1 2 → ¬ W m 501 2 2 → False :=
  by
    intro a0 a1
    have u0 := yes (c793 h ·)
    have u1 := yes (c761 h ·)
    have u2 := (c782 h ·)
    have u3 := (c780 h ·)
    have u4 := (c731 h · a1)
    have u5 := yes (c216 h u0 a1 ·)
    have u6 := (c210 h u5 a1 u0 ·)
    have u7 := (c187 h · u6)
    have u8 := yes (c674 h · u3 u4 u7)
    have u9 := yes (c394 h · u3 u4)
    have u10 := yes (c228 h a0 u1 · a1)
    have u11 := yes (c215 h u2 u10 ·)
    have u12 := yes (c395 h u11 · u9)
    have u13 := yes (c786 h u11 a1 · u8)
    have u14 := yes (c719 h u13 ·)
    have u15 := (c508 h u14 ·)
    have u16 := (c764 h u14 u12 ·)
    have u17 := (c500 h a0 u15 ·)
    have u18 := (c138 h u11 u16 ·)
    have u19 := (c491 h u11 u17 ·)
    have u20 := (c134 h · u18)
    exact c489 h u19 u3 u4 u7 u20

theorem c797 : ¬ W m 501 2 2 → False :=
  by
    intro a0
    have u0 := yes (c793 h ·)
    have u1 := yes (c761 h ·)
    have u2 := (c791 h ·)
    have u3 := (c782 h ·)
    have u4 := (c780 h ·)
    have u5 := yes (c216 h u0 a0 ·)
    have u6 := (c48 h · u5)
    have u7 := (c210 h u5 a0 u0 ·)
    have u8 := yes (c211 h u5 · u0)
    have u9 := (c187 h · u7)
    have u10 := (c796 h · a0)
    have u11 := yes (c240 h a0 u1 · u10)
    have u12 := (c795 h u10 · a0)
    have u13 := yes (c222 h u11 u1 · a0)
    have u14 := (c373 h · u12 u2)
    have u15 := (c196 h · u13 u3)
    have u16 := (c374 h u5 · u14)
    have u17 := yes (c740 h u4 u6 u15 u9 a0 u8 ·)
    have u18 := (c379 h u16 · u10)
    exact c381 h u17 u18

theorem c798 : E m 2 1 3 → W m 497 3 3 → W m 481 1 0 → ¬ W m 497 1 2 → ¬ W m 481 3 3 → ¬ W m 497 2 1 → ¬ W m 497 1 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c784 h ·)
    have u1 := (c502 h a0 a4 ·)
    have u2 := yes (c705 h a0 a1 a5 ·)
    have u3 := (c492 h · u1 a2)
    exact c738 h u2 u0 u3 a6 a3

theorem c799 : ¬ E m 2 2 3 → ¬ W m 497 2 3 → ¬ E m 2 1 3 → W m 497 3 3 → ¬ W m 497 3 2 → W m 497 1 0 → W m 505 1 0 → ¬ E m 1 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := yes (c781 h ·)
    have u1 := yes (c180 h u0 · a7)
    have u2 := (c710 h · a4 a0)
    have u3 := yes (c712 h a1 a3 · a2 a0)
    have u4 := (c681 h · u2 a5)
    have u5 := (c67 h · u3)
    have u6 := (c68 h · u3)
    have u7 := yes (c396 h a6 · a7 u4)
    have u8 := yes (c181 h u1 · u5)
    have u9 := yes (c399 h u7 · u5 u6)
    have u10 := yes (c182 h u8 ·)
    exact c401 h u10 u9

theorem c800 : W m 501 2 3 → ¬ E m 1 0 3 → ¬ W m 501 1 3 → ¬ E m 1 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c782 h ·)
    have u1 := yes (c219 h a2 a0 a1 · a3)
    exact c207 h u1 a0 u0 a2

theorem c801 : ¬ E m 1 0 3 → ¬ E m 2 1 3 → W m 497 3 3 → ¬ W m 497 3 2 → W m 497 1 0 → W m 505 1 0 → ¬ W m 497 1 2 → ¬ E m 1 2 3 → ¬ W m 501 1 3 → ¬ E m 1 0 1 → ¬ W m 497 1 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have u0 := (c784 h ·)
    have u1 := yes (c761 h ·)
    have u2 := (c738 h · u0 a0 a10 a6)
    have u3 := yes (c799 h · u2 a1 a2 a3 a4 a5 a9)
    have u4 := yes (c232 h u3 u1 ·)
    exact c800 h u4 a0 a8 a7

theorem c802 : ¬ W m 497 3 2 → W m 481 1 0 → W m 497 1 0 → W m 505 1 0 → ¬ W m 497 1 2 → ¬ E m 1 2 3 → ¬ W m 501 1 3 → ¬ W m 502 1 3 → E m 3 2 3 → ¬ E m 1 0 1 → ¬ W m 497 1 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have u0 := (c784 h ·)
    have u1 := (c509 h a8 ·)
    have u2 := yes (c382 h a8 ·)
    have u3 := (c693 h u0 · a9)
    have u4 := yes (c718 h a8 a0 ·)
    have u5 := (c798 h · u4 a1 a4 u1 u3 a10)
    have u6 := yes (c801 h · u5 u4 a0 a2 a3 a4 a5 a6 a9 a10)
    have u7 := (c47 h u6 ·)
    have u8 := yes (c492 h u6 · a1)
    have u9 := (c376 h a7 · u7 a5)
    have u10 := (c504 h · u1 u8)
    exact c380 h u9 u2 u5 u10

theorem c803 : W m 497 3 2 → W m 497 1 0 → ¬ E m 1 2 3 → ¬ W m 501 1 3 → ¬ W m 502 1 3 → E m 3 2 3 → ¬ W m 501 2 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c112 h a5 ·)
    have u1 := yes (c441 h · u0)
    have u2 := yes (c382 h a5 ·)
    have u3 := yes (c250 h a5 ·)
    have u4 := (c157 h a5 ·)
    have u5 := (c717 h a5 a0 ·)
    have u6 := (c711 h · u5)
    have u7 := (c682 h · u6 a1)
    have u8 := (c706 h · a0 u6)
    have u9 := (c800 h · u7 a3 a2)
    have u10 := (c230 h · u3 a6 u9)
    have u11 := yes (c380 h · u2 u10 u8)
    have u12 := yes (c242 h u9 u3 · u10 u8)
    have u13 := yes (c376 h a4 u11 · a2)
    have u14 := (c82 h u12 ·)
    have u15 := (c148 h u12 u4 ·)
    have u16 := (c55 h u13 ·)
    have u17 := (c145 h u13 u15 ·)
    have u18 := yes (c439 h · u1 u14)
    have u19 := (c137 h · u17)
    have u20 := yes (c437 h · u18 u16)
    exact c435 h u20 u19

theorem c804 : ¬ E m 0 0 2 → ¬ E m 1 2 3 → ¬ W m 501 1 3 → ¬ W m 502 1 3 → W m 494 2 2 → E m 3 2 3 → ¬ E m 1 0 1 → ¬ E m 0 0 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := yes (c781 h ·)
    have u1 := (c782 h ·)
    have u2 := (c780 h ·)
    have u3 := (c791 h ·)
    have u4 := (c104 h · a5)
    have u5 := (c402 h · u4)
    have u6 := (c157 h a5 ·)
    have u7 := (c130 h a5 ·)
    have u8 := (c129 h a5 ·)
    have u9 := (c215 h u1 · a6)
    have u10 := yes (c180 h u0 · a6)
    have u11 := (c737 h · a7)
    have u12 := (c735 h · a0)
    have u13 := yes (c394 h · u2 a0)
    have u14 := yes (c674 h · u2 a0 a7)
    have u15 := (c803 h · u14 a1 a2 a3 a5 u9)
    have u16 := (c802 h u15 · u14 u13 u12 a1 a2 a3 a5 a6 u11)
    have u17 := yes (c489 h u16 u2 a0 a7 ·)
    have u18 := (c29 h u17 ·)
    have u19 := (c30 h u17 ·)
    have u20 := (c31 h u17 ·)
    have u21 := yes (c134 h u17 ·)
    have u22 := yes (c119 h · u3 u19)
    have u23 := (c474 h · u18 u19 u20)
    have u24 := (c727 h · u14 u21 u6 u15)
    have u25 := (c475 h · a4 u23)
    have u26 := yes (c396 h u13 · a6 u24)
    have u27 := yes (c122 h u22 · a1 u25)
    have u28 := (c398 h · u5 u26)
    have u29 := (c125 h · u7 u27)
    have u30 := yes (c126 h u27 u8 u29 ·)
    have u31 := yes (c181 h u10 · u28)
    have u32 := (c73 h · u30)
    have u33 := yes (c182 h u31 ·)
    have u34 := yes (c399 h u26 · u28 u32)
    exact c401 h u33 u34

theorem c805 : E m 2 2 3 → W m 453 1 0 → ¬ E m 1 2 3 → ¬ W m 501 1 3 → ¬ W m 453 3 3 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c761 h ·)
    have u1 := yes (c232 h a0 u0 ·)
    have u2 := (c548 h a0 a4 ·)
    have u3 := yes (c800 h u1 · a3 a2)
    exact c542 h u3 u2 a1

theorem c806 : E m 1 0 3 → ¬ E m 2 2 3 → W m 453 1 0 → ¬ E m 1 2 3 → ¬ W m 502 1 3 → E m 3 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c550 h a5 ·)
    have u1 := yes (c382 h a5 ·)
    have u2 := (c47 h a0 ·)
    have u3 := yes (c542 h a0 · a2)
    have u4 := (c376 h a4 · u2 a3)
    have u5 := (c547 h · u0 u3)
    exact c380 h u4 u1 u5 a1

theorem c807 : ¬ E m 0 1 3 → W m 494 2 2 → W m 502 2 2 → E m 3 2 3 → ¬ E m 1 0 1 → ¬ E m 0 0 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c782 h ·)
    have u1 := (c791 h ·)
    have u2 := (c112 h a3 ·)
    have u3 := yes (c441 h · u2)
    have u4 := (c550 h a3 ·)
    have u5 := yes (c382 h a3 ·)
    have u6 := yes (c250 h a3 ·)
    have u7 := (c157 h a3 ·)
    have u8 := (c215 h u0 · a4)
    have u9 := (c373 h · a0 u1)
    have u10 := (c195 h · a5 a0 u1)
    have u11 := (c374 h · a2 u9)
    have u12 := yes (c804 h · u11 u10 u9 a1 a3 a4 a5)
    have u13 := yes (c539 h u12 ·)
    have u14 := (c805 h · u13 u11 u10 u4)
    have u15 := (c806 h · u14 u13 u11 u9 a3)
    have u16 := (c800 h · u15 u10 u11)
    have u17 := (c230 h · u6 u8 u16)
    have u18 := yes (c380 h · u5 u17 u14)
    have u19 := yes (c242 h u16 u6 · u17 u14)
    have u20 := yes (c376 h u9 u18 · u11)
    have u21 := (c82 h u19 ·)
    have u22 := (c148 h u19 u7 ·)
    have u23 := (c55 h u20 ·)
    have u24 := (c145 h u20 u22 ·)
    have u25 := yes (c439 h · u3 u21)
    have u26 := (c137 h · u24)
    have u27 := yes (c437 h · u25 u23)
    exact c435 h u27 u26

theorem c808 : E m 0 0 2 → ¬ W m 487 2 1 → ¬ W m 501 1 3 → ¬ E m 0 3 4 → ¬ E m 0 1 4 → W m 494 2 2 → ¬ W m 488 3 3 → ¬ W m 453 3 3 → W m 494 3 3 → W m 487 3 3 → ¬ W m 484 3 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have u0 := yes (c797 h ·)
    have u1 := (c791 h ·)
    have u2 := (c209 h · u0 a2)
    have u3 := yes (c434 h · a3)
    have u4 := (c4 h a0 ·)
    have u5 := (c15 h a0 ·)
    have u6 := yes (c539 h a0 ·)
    have u7 := (c335 h · u4 a4 u5 a3)
    have u8 := yes (c119 h · u1 u5)
    have u9 := (c474 h · a4 u5 a3)
    have u10 := (c805 h · u6 u2 a2 a7)
    have u11 := (c475 h · a5 u9)
    have u12 := yes (c122 h u8 · u2 u11)
    have u13 := yes (c126 h u12 a10 u10 ·)
    have u14 := (c98 h u13 ·)
    have u15 := (c438 h · a6 u14)
    have u16 := yes (c436 h u3 u15 ·)
    have u17 := (c476 h u16 · u9)
    have u18 := (c340 h u16 · u7)
    have u19 := yes (c482 h u17 a8 · u10)
    exact c345 h u19 a9 a1 u18

theorem c809 : E m 1 0 3 → W m 505 1 0 → W m 296 1 3 → W m 424 1 3 → W m 488 1 3 → ¬ W m 488 3 3 → ¬ W m 505 3 1 → ¬ E m 3 3 5 → ¬ E m 3 2 5 → ¬ E m 1 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := yes (c781 h ·)
    have u1 := yes (c180 h u0 · a9)
    have u2 := (c34 h · a0)
    have u3 := (c49 h a0 ·)
    have u4 := (c50 h a0 ·)
    have u5 := (c51 h a0 ·)
    have u6 := (c52 h a0 ·)
    have u7 := yes (c396 h a1 · a9 u2)
    have u8 := yes (c436 h a4 · u3)
    have u9 := yes (c168 h a3 · u3 u4 u5)
    have u10 := yes (c569 h a2 · u3 u4 u5 u6)
    have u11 := (c398 h · a6 u7)
    have u12 := yes (c438 h u8 a5 ·)
    have u13 := yes (c181 h u1 · u11)
    have u14 := (c94 h u12 ·)
    have u15 := (c99 h u12 ·)
    have u16 := yes (c170 h u12 · u9)
    have u17 := yes (c570 h u12 · u10)
    have u18 := yes (c182 h u13 ·)
    have u19 := (c571 h · u17)
    have u20 := (c401 h u18 ·)
    have u21 := yes (c178 h · a7 u19)
    have u22 := yes (c532 h · a7 u19)
    have u23 := yes (c330 h · a8 a7 u19)
    have u24 := yes (c177 h u16 u19 ·)
    have u25 := yes (c399 h u7 u20 u11 ·)
    have u26 := yes (c173 h · u21 u14 u15)
    have u27 := yes (c530 h · u22 u14 u15)
    have u28 := (c116 h u24 ·)
    have u29 := (c176 h u24 u16 ·)
    have u30 := (c74 h u25 ·)
    have u31 := (c666 h · u28)
    have u32 := (c171 h · u29 u26)
    have u33 := (c174 h · u29)
    have u34 := yes (c328 h · u23 u30 u14 u15)
    have u35 := (c665 h · u31 u32)
    have u36 := (c169 h · u33)
    have u37 := yes (c721 h · u34 u27 u26 u35)
    exact c163 h u37 u36

theorem c810 : ¬ E m 2 2 3 → ¬ E m 2 1 3 → ¬ W m 501 2 3 → W m 428 1 3 → ¬ E m 0 3 4 → ¬ E m 0 1 4 → ¬ W m 488 3 3 → ¬ W m 428 3 3 → W m 494 3 3 → W m 501 3 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := yes (c434 h · a4)
    have u1 := yes (c242 h a2 a9 · a1 a0)
    have u2 := yes (c482 h · a8 a1 a0)
    have u3 := (c82 h u1 ·)
    have u4 := (c83 h u1 ·)
    have u5 := (c84 h u1 ·)
    have u6 := (c438 h · a6 u3)
    have u7 := (c660 h · a7 u3 u4 u5)
    have u8 := yes (c436 h u0 u6 ·)
    have u9 := (c657 h u8 u7 a3 ·)
    have u10 := yes (c476 h u8 u2 ·)
    have u11 := (c653 h · u9)
    exact c474 h u10 a5 u11 a4

theorem c811 : ¬ E m 2 1 3 → W m 501 3 3 → ¬ W m 501 2 3 → W m 428 1 3 → ¬ E m 0 3 4 → ¬ E m 0 1 4 → ¬ W m 488 3 3 → ¬ W m 428 3 3 → W m 494 3 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := yes (c761 h ·)
    have u1 := yes (c810 h · a0 a2 a3 a4 a5 a6 a7 a8 a1)
    exact c232 h u1 u0 a2

theorem c812 : E m 3 2 3 → ¬ E m 1 0 1 → ¬ E m 0 0 3 → ¬ E m 2 1 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c782 h ·)
    have u1 := yes (c797 h ·)
    have u2 := (c780 h ·)
    have u3 := (c215 h u0 · a1)
    have u4 := (c104 h · a0)
    have u5 := (c108 h a0 ·)
    have u6 := (c112 h a0 ·)
    have u7 := (c113 h a0 ·)
    have u8 := (c129 h a0 ·)
    have u9 := yes (c250 h a0 ·)
    have u10 := yes (c350 h a0 ·)
    have u11 := yes (c381 h a0 ·)
    have u12 := yes (c483 h a0 ·)
    have u13 := yes (c484 h a0 ·)
    have u14 := (c550 h a0 ·)
    have u15 := (c662 h a0 ·)
    have u16 := (c402 h · u4)
    have u17 := (c440 h · u6)
    have u18 := yes (c379 h · u11 a3)
    have u19 := yes (c481 h · u12 a3)
    have u20 := yes (c807 h · u19 u18 a0 a1 a2)
    have u21 := (c13 h u20 ·)
    have u22 := (c24 h u20 ·)
    have u23 := (c25 h u20 ·)
    have u24 := (c26 h u20 ·)
    have u25 := (c27 h u20 ·)
    have u26 := (c189 h u20 ·)
    have u27 := (c332 h u20 ·)
    have u28 := yes (c434 h · u22)
    have u29 := yes (c164 h · u22 u23 u24)
    have u30 := yes (c655 h · u22 u23 u24)
    have u31 := yes (c568 h · u22 u23 u24 u25)
    have u32 := (c209 h · u1 u26)
    have u33 := (c342 h u27 · a1)
    have u34 := (c808 h · u33 u26 u22 u21 u19 u17 u14 u13 u10 u8)
    have u35 := yes (c394 h · u2 u34)
    have u36 := (c809 h · u35 u31 u29 u28 u17 u16 u7 u5 a1)
    have u37 := (c800 h · u36 u26 u32)
    have u38 := (c230 h · u9 u3 u37)
    exact c811 h u38 u9 u37 u30 u22 u21 u17 u15 u13

theorem c813 : ¬ W m 501 2 3 → ¬ W m 500 3 2 → False :=
  by
    intro a0 a1
    have u0 := yes (c761 h ·)
    have u1 := yes (c793 h ·)
    have u2 := yes (c792 h ·)
    have u3 := (c232 h · u0 a0)
    have u4 := (c211 h · a0 u1)
    have u5 := (c160 h · a1 u3)
    exact c159 h u2 u5 u4

theorem c814 : W m 501 1 3 → ¬ E m 0 0 3 → False :=
  by
    intro a0 a1
    have u0 := (c791 h ·)
    have u1 := (c189 h · a0)
    exact c195 h a0 a1 u1 u0

theorem c815 : E m 3 3 4 → ¬ W m 500 3 2 → ¬ E m 0 0 3 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c797 h ·)
    have u1 := yes (c792 h ·)
    have u2 := (c780 h ·)
    have u3 := (c814 h · a2)
    have u4 := (c209 h · u0 u3)
    have u5 := yes (c159 h u1 · u4)
    have u6 := yes (c160 h u5 a1 ·)
    have u7 := yes (c813 h · a1)
    have u8 := yes (c800 h u7 · u3 u4)
    have u9 := (c460 h a0 ·)
    have u10 := (c603 h a0 ·)
    have u11 := (c617 h a0 ·)
    have u12 := (c458 h u6 u9 ·)
    have u13 := (c600 h u6 u10 ·)
    have u14 := (c614 h u6 u11 ·)
    have u15 := (c452 h u8 u12 ·)
    have u16 := (c595 h u8 u13 ·)
    have u17 := (c609 h u8 u14 ·)
    have u18 := (c445 h · u15)
    have u19 := (c446 h · u15)
    have u20 := (c605 h · u17)
    exact c594 h u16 u2 u20 a2 u18 u19

theorem c816 : ¬ E m 3 2 3 → ¬ E m 0 0 3 → False :=
  by
    intro a0 a1
    have u0 := yes (c797 h ·)
    have u1 := yes (c792 h ·)
    have u2 := (c782 h ·)
    have u3 := yes (c761 h ·)
    have u4 := (c791 h ·)
    have u5 := (c814 h · a1)
    have u6 := (c209 h · u0 u5)
    have u7 := yes (c159 h u1 · u6)
    have u8 := (c161 h · a0)
    have u9 := yes (c433 h · a0)
    have u10 := yes (c813 h · u8)
    have u11 := yes (c800 h u10 · u5 u6)
    have u12 := (c207 h · u10 u2 u5)
    have u13 := (c49 h u11 ·)
    have u14 := yes (c160 h u7 u8 ·)
    have u15 := (c90 h u14 ·)
    have u16 := (c815 h · u8 a1)
    have u17 := (c131 h · u16)
    have u18 := (c440 h · u16)
    have u19 := (c125 h u14 u17 ·)
    have u20 := (c438 h · u18 u15)
    have u21 := (c436 h · u20 u13)
    have u22 := yes (c434 h u21 ·)
    have u23 := (c33 h · u22)
    have u24 := (c575 h u22 ·)
    have u25 := (c576 h u22 ·)
    have u26 := yes (c722 h u6 u22 u3 u9 ·)
    have u27 := yes (c119 h · u4 u23)
    have u28 := (c586 h u24 · u12 u6)
    have u29 := (c155 h · u26)
    have u30 := yes (c122 h u27 u19 u6 ·)
    have u31 := yes (c590 h · u29 a0)
    have u32 := (c580 h u30 · u25)
    exact c588 h u14 u31 u32 u28

theorem c817 : ¬ E m 0 0 3 → ¬ E m 2 1 2 → False :=
  by
    intro a0 a1
    have u0 := (c780 h ·)
    have u1 := yes (c758 h · u0 a0)
    have u2 := yes (c816 h · a0)
    have u3 := (c104 h · u2)
    have u4 := (c110 h · u2)
    have u5 := (c616 h u2 ·)
    have u6 := yes (c812 h u2 · a0 a1)
    have u7 := (c402 h · u3)
    have u8 := (c251 h · u3 u4)
    have u9 := yes (c197 h u6 · u1)
    have u10 := (c400 h · u7 a1)
    have u11 := yes (c237 h u9 u8 a1 ·)
    have u12 := (c395 h u6 u10 ·)
    have u13 := (c612 h u11 u5 ·)
    have u14 := yes (c394 h u12 u0 ·)
    have u15 := (c608 h u6 u13 ·)
    exact c605 h u14 u15

theorem c818 : E m 2 1 3 → ¬ W m 493 2 1 → ¬ W m 389 3 3 → ¬ W m 481 3 3 → W m 493 3 3 → E m 0 0 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c606 h a5 ·)
    have u1 := yes (c486 h a5 ·)
    have u2 := (c21 h a5 ·)
    have u3 := (c5 h a5 ·)
    have u4 := (c502 h a0 a3 ·)
    have u5 := (c613 h a0 a2 ·)
    have u6 := yes (c411 h a0 a4 a1 ·)
    have u7 := yes (c499 h u1 u4 ·)
    have u8 := (c611 h u7 u5 u0 ·)
    have u9 := yes (c409 h u7 u6 ·)
    have u10 := (c607 h · u8)
    have u11 := (c405 h · u9)
    exact c407 h u9 u3 u11 u10 u2

theorem c819 : ¬ W m 502 2 3 → ¬ E m 2 1 3 → W m 502 3 3 → W m 502 3 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c378 h · a3 a0)
    exact c380 h a0 a2 a1 u0

theorem c820 : E m 3 2 3 → ¬ E m 2 1 2 → False :=
  by
    intro a0 a1
    have u0 := (c780 h ·)
    have u1 := (c791 h ·)
    have u2 := (c783 h ·)
    have u3 := yes (c817 h · a1)
    have u4 := (c19 h u3 ·)
    have u5 := (c373 h · u4 u1)
    have u6 := (c3 h · u3)
    have u7 := yes (c394 h · u0 u6)
    have u8 := yes (c556 h u3 ·)
    have u9 := yes (c486 h u3 ·)
    have u10 := yes (c354 h u3 ·)
    have u11 := (c104 h · a0)
    have u12 := yes (c381 h a0 ·)
    have u13 := yes (c382 h a0 ·)
    have u14 := yes (c414 h a0 ·)
    have u15 := (c509 h a0 ·)
    have u16 := (c616 h a0 ·)
    have u17 := (c402 h · u11)
    have u18 := yes (c379 h · u12 a1)
    have u19 := (c400 h · u17 a1)
    have u20 := (c374 h · u18 u5)
    have u21 := (c395 h · u19 u7)
    have u22 := (c410 h u2 · u21)
    have u23 := (c818 h · u22 u16 u15 u14 u3)
    have u24 := yes (c819 h · u23 u13 u12)
    have u25 := yes (c376 h u5 u24 · u20)
    have u26 := yes (c495 h u25 · u9)
    have u27 := yes (c357 h u25 · u10)
    have u28 := yes (c558 h u25 · u8)
    have u29 := yes (c506 h u26 u15 ·)
    exact c766 h u29 u28 u27

theorem c821 : ¬ E m 1 2 3 → ¬ W m 481 3 3 → ¬ W m 389 3 3 → ¬ E m 2 1 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c792 h ·)
    have u1 := (c791 h ·)
    have u2 := (c820 h · a3)
    have u3 := (c161 h · u2)
    have u4 := yes (c817 h · a3)
    have u5 := (c19 h u4 ·)
    have u6 := (c373 h · u5 u1)
    have u7 := yes (c606 h u4 ·)
    have u8 := yes (c486 h u4 ·)
    have u9 := yes (c444 h u4 ·)
    have u10 := (c21 h u4 ·)
    have u11 := (c5 h u4 ·)
    have u12 := yes (c159 h u0 · a0)
    have u13 := yes (c160 h u12 u3 ·)
    have u14 := (c504 h u13 a1 ·)
    have u15 := (c614 h u13 a2 ·)
    have u16 := yes (c499 h u8 u14 ·)
    have u17 := (c495 h · u14 u8)
    have u18 := (c611 h u16 u15 u7 ·)
    have u19 := (c66 h · u16)
    have u20 := (c376 h u6 · u17 a0)
    have u21 := (c607 h · u18)
    have u22 := (c378 h u13 · u20)
    have u23 := yes (c119 h · u1 u21)
    have u24 := yes (c383 h u22 ·)
    have u25 := yes (c122 h u23 · a0 u19)
    have u26 := yes (c647 h u24 ·)
    have u27 := yes (c125 h u13 · u25)
    have u28 := yes (c643 h u13 u26 ·)
    have u29 := yes (c131 h u27 ·)
    have u30 := yes (c639 h u16 u28 ·)
    have u31 := (c460 h u29 ·)
    have u32 := yes (c636 h u30 u11 · u21 u10)
    have u33 := (c458 h u13 u31 ·)
    have u34 := yes (c447 h u32 ·)
    exact c455 h u16 u33 u9 u34

theorem c822 : ¬ W m 481 3 3 → ¬ W m 389 3 3 → ¬ E m 2 1 2 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c817 h · a2)
    have u1 := yes (c556 h u0 ·)
    have u2 := yes (c486 h u0 ·)
    have u3 := yes (c354 h u0 ·)
    have u4 := yes (c821 h · a0 a1 a2)
    have u5 := yes (c360 h u4 · u3)
    have u6 := yes (c496 h u4 · u2)
    have u7 := yes (c560 h u4 · u1)
    have u8 := yes (c506 h u6 a0 ·)
    exact c766 h u8 u7 u5

theorem c823 : E m 1 2 3 → ¬ E m 2 3 4 → ¬ W m 449 3 3 → E m 0 0 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c593 h a3 ·)
    have u1 := yes (c556 h a3 ·)
    have u2 := yes (c354 h a3 ·)
    have u3 := yes (c360 h a0 · u2)
    have u4 := yes (c560 h a0 · u1)
    have u5 := yes (c598 h a0 · u0)
    have u6 := yes (c602 h u5 a2 a1 ·)
    have u7 := yes (c366 h u6 · u3)
    have u8 := yes (c564 h u6 · u4)
    have u9 := (c371 h · u7)
    exact c567 h u8 u9

theorem c824 : ¬ W m 389 3 3 → ¬ E m 2 1 2 → False :=
  by
    intro a0 a1
    have u0 := (c791 h ·)
    have u1 := yes (c792 h ·)
    have u2 := (c794 h ·)
    have u3 := (c820 h · a1)
    have u4 := (c161 h · u3)
    have u5 := yes (c817 h · a1)
    have u6 := (c21 h u5 ·)
    have u7 := (c22 h u5 ·)
    have u8 := (c23 h u5 ·)
    have u9 := yes (c164 h · u6 u7 u8)
    have u10 := (c19 h u5 ·)
    have u11 := (c373 h · u10 u0)
    have u12 := yes (c606 h u5 ·)
    have u13 := yes (c593 h u5 ·)
    have u14 := yes (c556 h u5 ·)
    have u15 := yes (c486 h u5 ·)
    have u16 := yes (c354 h u5 ·)
    have u17 := yes (c822 h · a0 a1)
    have u18 := yes (c511 h u17 ·)
    have u19 := (c510 h u18 u17 ·)
    have u20 := (c114 h u18 ·)
    have u21 := (c115 h u18 ·)
    have u22 := (c175 h u18 ·)
    have u23 := (c524 h u18 ·)
    have u24 := (c603 h u18 ·)
    have u25 := (c507 h · u19)
    have u26 := (c726 h · u5 u23 u4)
    have u27 := (c497 h · u25 u15)
    have u28 := (c823 h · u26 u24 u5)
    have u29 := yes (c159 h u1 · u28)
    have u30 := yes (c160 h u29 u4 ·)
    have u31 := (c91 h u30 ·)
    have u32 := (c92 h u30 ·)
    have u33 := (c614 h u30 a0 ·)
    have u34 := (c600 h u30 u24 ·)
    have u35 := (c172 h · u22 u26 u31 u32)
    have u36 := (c610 h · u33 u12)
    have u37 := yes (c599 h u13 u34 u27 ·)
    have u38 := (c376 h u11 · u36 u28)
    have u39 := (c166 h u37 u35 u9 ·)
    have u40 := yes (c361 h u37 · u16)
    have u41 := yes (c561 h u37 · u14)
    have u42 := (c378 h u30 · u38)
    have u43 := yes (c165 h u39 ·)
    have u44 := yes (c383 h u42 ·)
    have u45 := (c320 h u43 ·)
    have u46 := (c106 h u44 ·)
    have u47 := (c322 h u37 · u2 u45)
    have u48 := yes (c330 h · u46 u20 u21)
    have u49 := (c326 h · u48 u47)
    have u50 := (c327 h · u48 u47)
    have u51 := yes (c565 h u41 · u49)
    have u52 := yes (c367 h u40 · u49 u50)
    have u53 := yes (c567 h u51 ·)
    exact c371 h u53 u52

theorem c825 : ¬ E m 1 2 3 → ¬ E m 2 1 2 → False :=
  by
    intro a0 a1
    have u0 := yes (c792 h ·)
    have u1 := (c791 h ·)
    have u2 := yes (c824 h · a1)
    have u3 := (c617 h · u2)
    have u4 := (c511 h · u3)
    have u5 := (c131 h · u3)
    have u6 := (c820 h · a1)
    have u7 := (c615 h · u2)
    have u8 := yes (c590 h · u7 u6)
    have u9 := (c161 h · u6)
    have u10 := yes (c817 h · a1)
    have u11 := (c19 h u10 ·)
    have u12 := (c578 h · u11 u1)
    have u13 := (c373 h · u11 u1)
    have u14 := yes (c486 h u10 ·)
    have u15 := yes (c271 h u10 ·)
    have u16 := yes (c159 h u0 · a0)
    have u17 := yes (c160 h u16 u9 ·)
    have u18 := (c504 h u17 u4 ·)
    have u19 := (c125 h u17 u5 ·)
    have u20 := yes (c499 h u14 u18 ·)
    have u21 := (c495 h · u18 u14)
    have u22 := (c66 h · u20)
    have u23 := (c581 h u20 · u12)
    have u24 := (c376 h u13 · u21 a0)
    have u25 := (c122 h · u19 a0 u22)
    have u26 := yes (c588 h u17 u8 · u23)
    have u27 := (c378 h u17 · u24)
    have u28 := yes (c119 h u25 u1 ·)
    have u29 := yes (c383 h u27 ·)
    have u30 := yes (c272 h u28 ·)
    have u31 := yes (c273 h u28 ·)
    have u32 := (c574 h u28 ·)
    have u33 := (c281 h u29 ·)
    have u34 := yes (c277 h u20 · u15 u31)
    have u35 := yes (c584 h u32 u26 ·)
    have u36 := (c279 h u17 u33 · u34)
    exact c274 h u35 u36 u30

theorem c826 : ¬ E m 2 1 2 → False :=
  by
    intro a0
    have u0 := yes (c817 h · a0)
    have u1 := yes (c354 h u0 ·)
    have u2 := yes (c486 h u0 ·)
    have u3 := yes (c556 h u0 ·)
    have u4 := yes (c824 h · a0)
    have u5 := (c617 h · u4)
    have u6 := (c511 h · u5)
    have u7 := yes (c825 h · a0)
    have u8 := yes (c360 h u7 · u1)
    have u9 := yes (c496 h u7 · u2)
    have u10 := yes (c560 h u7 · u3)
    have u11 := yes (c506 h u9 u6 ·)
    exact c766 h u11 u10 u8

theorem c827 : E m 2 0 1 → False :=
  by
    intro a0
    have u0 := yes (c826 h ·)
    exact c69 h a0 u0

theorem c828 : E m 2 1 3 → False :=
  by
    intro a0
    have u0 := yes (c826 h ·)
    exact c71 h u0 a0

theorem c829 : E m 2 0 2 → False :=
  by
    intro a0
    have u0 := yes (c826 h ·)
    exact c72 h a0 u0

theorem c830 : E m 2 2 3 → False :=
  by
    intro a0
    have u0 := yes (c826 h ·)
    exact c78 h u0 a0

theorem c831 : E m 1 2 3 → False :=
  by
    intro a0
    have u0 := yes (c797 h ·)
    have u1 := yes (c209 h a0 u0 ·)
    have u2 := yes (c814 h u1 ·)
    have u3 := yes (c354 h u2 ·)
    have u4 := yes (c486 h u2 ·)
    have u5 := yes (c556 h u2 ·)
    have u6 := yes (c360 h a0 · u3)
    have u7 := yes (c496 h a0 · u4)
    have u8 := yes (c560 h a0 · u5)
    have u9 := (c766 h · u8 u6)
    have u10 := yes (c506 h u7 · u9)
    have u11 := yes (c823 h a0 u9 · u2)
    have u12 := yes (c511 h u10 ·)
    exact c603 h u12 u11

theorem c832 : ¬ W m 500 2 2 → False :=
  by
    intro a0
    have u0 := (c831 h ·)
    have u1 := yes (c792 h ·)
    exact c159 h u1 a0 u0

theorem c833 : ¬ W m 500 3 2 → False :=
  by
    intro a0
    have u0 := yes (c832 h ·)
    have u1 := (c830 h ·)
    exact c160 h u0 a0 u1

theorem c834 : ¬ E m 3 2 3 → False :=
  by
    intro a0
    have u0 := yes (c833 h ·)
    exact c161 h u0 a0

theorem c835 : E m 3 1 2 → False :=
  by
    intro a0
    have u0 := yes (c834 h ·)
    exact c104 h a0 u0

theorem c836 : E m 3 2 5 → False :=
  by
    intro a0
    have u0 := yes (c834 h ·)
    exact c108 h u0 a0

theorem c837 : E m 3 1 3 → False :=
  by
    intro a0
    have u0 := yes (c834 h ·)
    exact c110 h a0 u0

theorem c838 : E m 3 3 4 → False :=
  by
    intro a0
    have u0 := yes (c834 h ·)
    exact c112 h u0 a0

theorem c839 : E m 3 3 5 → False :=
  by
    intro a0
    have u0 := yes (c834 h ·)
    exact c113 h u0 a0

theorem c840 : W m 313 3 3 → False :=
  by
    intro a0
    have u0 := yes (c834 h ·)
    exact c157 h u0 a0

theorem c841 : ¬ W m 501 3 3 → False :=
  by
    intro a0
    have u0 := yes (c834 h ·)
    exact c250 h u0 a0

theorem c842 : ¬ W m 502 3 3 → False :=
  by
    intro a0
    have u0 := yes (c834 h ·)
    exact c382 h u0 a0

theorem c843 : ¬ W m 494 3 3 → False :=
  by
    intro a0
    have u0 := yes (c834 h ·)
    exact c484 h u0 a0

theorem c844 : W m 481 3 3 → False :=
  by
    intro a0
    have u0 := yes (c834 h ·)
    exact c509 h u0 a0

theorem c845 : W m 428 3 3 → False :=
  by
    intro a0
    have u0 := yes (c834 h ·)
    exact c662 h u0 a0

theorem c846 : W m 505 3 1 → False :=
  by
    intro a0
    have u0 := (c835 h ·)
    exact c402 h a0 u0

theorem c847 : W m 501 3 1 → False :=
  by
    intro a0
    have u0 := (c835 h ·)
    have u1 := (c837 h ·)
    exact c251 h a0 u0 u1

theorem c848 : W m 488 3 3 → False :=
  by
    intro a0
    have u0 := (c838 h ·)
    exact c440 h a0 u0

theorem c849 : ¬ W m 502 2 3 → False :=
  by
    intro a0
    have u0 := yes (c842 h ·)
    have u1 := (c828 h ·)
    have u2 := (c830 h ·)
    exact c380 h a0 u0 u1 u2

theorem c850 : ¬ W m 494 2 3 → False :=
  by
    intro a0
    have u0 := yes (c843 h ·)
    have u1 := (c830 h ·)
    have u2 := (c828 h ·)
    exact c482 h a0 u0 u2 u1

theorem c851 : W m 501 2 1 → False :=
  by
    intro a0
    have u0 := (c847 h ·)
    have u1 := yes (c826 h ·)
    have u2 := yes (c797 h ·)
    exact c226 h u1 u0 a0 u2

theorem c852 : W m 481 1 3 → False :=
  by
    intro a0
    have u0 := (c791 h ·)
    have u1 := yes (c849 h ·)
    have u2 := (c831 h ·)
    have u3 := (c844 h ·)
    have u4 := (c487 h · a0)
    have u5 := yes (c732 h a0 ·)
    have u6 := (c373 h · u4 u0)
    have u7 := yes (c354 h u5 ·)
    have u8 := yes (c556 h u5 ·)
    have u9 := yes (c376 h u6 u1 · u2)
    have u10 := yes (c495 h u9 · a0)
    have u11 := yes (c357 h u9 · u7)
    have u12 := yes (c558 h u9 · u8)
    have u13 := yes (c506 h u10 u3 ·)
    exact c766 h u13 u12 u11

theorem c853 : E m 0 0 3 → False :=
  by
    intro a0
    have u0 := (c852 h ·)
    exact c486 h a0 u0

theorem c854 : ¬ W m 501 1 0 → False :=
  by
    intro a0
    have u0 := (c853 h ·)
    have u1 := (c780 h ·)
    exact c758 h a0 u1 u0

theorem c855 : W m 501 1 3 → False :=
  by
    intro a0
    have u0 := (c853 h ·)
    exact c814 h a0 u0

theorem c856 : E m 1 0 1 → False :=
  by
    intro a0
    have u0 := yes (c854 h ·)
    have u1 := (c851 h ·)
    exact c197 h a0 u1 u0

theorem c857 : ¬ W m 509 2 0 → False :=
  by
    intro a0
    have u0 := (c856 h ·)
    have u1 := yes (c781 h ·)
    exact c180 h u1 a0 u0

theorem c858 : ¬ W m 509 3 0 → False :=
  by
    intro a0
    have u0 := yes (c857 h ·)
    have u1 := (c827 h ·)
    exact c181 h u0 a0 u1

theorem c859 : ¬ E m 3 0 1 → False :=
  by
    intro a0
    have u0 := yes (c858 h ·)
    exact c182 h u0 a0

theorem c860 : W m 493 3 0 → False :=
  by
    intro a0
    have u0 := yes (c859 h ·)
    exact c413 h u0 a0

theorem c861 : E m 1 1 3 → False :=
  by
    intro a0
    have u0 := (c782 h ·)
    have u1 := (c855 h ·)
    have u2 := (c830 h ·)
    have u3 := (c828 h ·)
    have u4 := yes (c841 h ·)
    have u5 := (c840 h ·)
    have u6 := (c848 h ·)
    have u7 := (c55 h a0 ·)
    have u8 := (c207 h a0 · u0 u1)
    have u9 := yes (c242 h u8 u4 · u3 u2)
    have u10 := (c82 h u9 ·)
    have u11 := (c148 h u9 u5 ·)
    have u12 := (c438 h · u6 u10)
    have u13 := (c145 h a0 u11 ·)
    have u14 := (c436 h · u12 u7)
    have u15 := (c137 h · u13)
    exact c434 h u14 u15

theorem c862 : ¬ W m 502 1 3 → False :=
  by
    intro a0
    have u0 := (c861 h ·)
    have u1 := (c831 h ·)
    have u2 := yes (c849 h ·)
    exact c376 h a0 u2 u0 u1

theorem c863 : ¬ W m 494 1 3 → False :=
  by
    intro a0
    have u0 := (c861 h ·)
    have u1 := (c831 h ·)
    have u2 := yes (c850 h ·)
    exact c478 h a0 u2 u0 u1

theorem c864 : ¬ E m 0 1 3 → False :=
  by
    intro a0
    have u0 := yes (c862 h ·)
    have u1 := (c791 h ·)
    exact c373 h u0 a0 u1

theorem c865 : E m 0 3 4 → False :=
  by
    intro a0
    have u0 := yes (c863 h ·)
    exact c473 h a0 u0

theorem c866 : E m 0 1 4 → False :=
  by
    intro a0
    have u0 := yes (c864 h ·)
    exact c13 h u0 a0

theorem c867 : E m 0 3 5 → False :=
  by
    intro a0
    have u0 := yes (c864 h ·)
    exact c25 h u0 a0

theorem c868 : E m 0 3 6 → False :=
  by
    intro a0
    have u0 := yes (c864 h ·)
    exact c26 h u0 a0

theorem c869 : E m 0 3 7 → False :=
  by
    intro a0
    have u0 := yes (c864 h ·)
    exact c27 h u0 a0

theorem c870 : ¬ W m 313 1 3 → False :=
  by
    intro a0
    have u0 := yes (c864 h ·)
    exact c135 h u0 a0

theorem c871 : ¬ W m 493 1 3 → False :=
  by
    intro a0
    have u0 := yes (c864 h ·)
    exact c404 h u0 a0

theorem c872 : ¬ W m 488 1 3 → False :=
  by
    intro a0
    have u0 := (c865 h ·)
    exact c434 h a0 u0

theorem c873 : ¬ W m 428 1 3 → False :=
  by
    intro a0
    have u0 := (c867 h ·)
    have u1 := (c868 h ·)
    have u2 := (c865 h ·)
    exact c655 h a0 u2 u0 u1

theorem c874 : ¬ W m 424 1 3 → False :=
  by
    intro a0
    have u0 := (c868 h ·)
    have u1 := (c867 h ·)
    have u2 := (c865 h ·)
    exact c164 h a0 u2 u1 u0

theorem c875 : ¬ W m 296 1 3 → False :=
  by
    intro a0
    have u0 := (c869 h ·)
    have u1 := (c868 h ·)
    have u2 := (c865 h ·)
    have u3 := (c867 h ·)
    exact c568 h a0 u2 u3 u1 u0

theorem c876 : ¬ W m 501 2 3 → False :=
  by
    intro a0
    have u0 := yes (c873 h ·)
    have u1 := (c828 h ·)
    have u2 := yes (c841 h ·)
    have u3 := (c865 h ·)
    have u4 := (c866 h ·)
    have u5 := (c848 h ·)
    have u6 := (c845 h ·)
    have u7 := yes (c843 h ·)
    exact c811 h u1 u2 a0 u0 u3 u4 u5 u6 u7

theorem c877 : ¬ E m 1 0 3 → False :=
  by
    intro a0
    have u0 := yes (c876 h ·)
    have u1 := (c855 h ·)
    have u2 := (c831 h ·)
    exact c800 h u0 a0 u1 u2

theorem c878 : E m 1 3 4 → False :=
  by
    intro a0
    have u0 := yes (c877 h ·)
    exact c49 h u0 a0

theorem c879 : ¬ W m 313 2 3 → False :=
  by
    intro a0
    have u0 := yes (c877 h ·)
    have u1 := yes (c870 h ·)
    exact c141 h u0 a0 u1

theorem c880 : W m 505 1 0 → False :=
  by
    intro a0
    have u0 := yes (c877 h ·)
    have u1 := (c856 h ·)
    have u2 := yes (c874 h ·)
    have u3 := yes (c872 h ·)
    have u4 := yes (c875 h ·)
    have u5 := (c846 h ·)
    have u6 := (c839 h ·)
    have u7 := (c836 h ·)
    have u8 := (c848 h ·)
    exact c809 h u0 a0 u4 u2 u3 u8 u5 u6 u7 u1

theorem c881 : ¬ W m 488 2 3 → False :=
  by
    intro a0
    have u0 := (c878 h ·)
    have u1 := yes (c872 h ·)
    exact c436 h u1 a0 u0

theorem c882 : E m 2 0 3 → False :=
  by
    intro a0
    have u0 := yes (c879 h ·)
    have u1 := (c840 h ·)
    exact c148 h a0 u1 u0

theorem c883 : ¬ E m 0 0 2 → False :=
  by
    intro a0
    have u0 := (c880 h ·)
    have u1 := (c780 h ·)
    exact c394 h u0 u1 a0

theorem c884 : ¬ E m 2 3 4 → False :=
  by
    intro a0
    have u0 := yes (c881 h ·)
    have u1 := (c848 h ·)
    exact c438 h u0 u1 a0

theorem c885 : ¬ W m 493 1 0 → False :=
  by
    intro a0
    have u0 := yes (c883 h ·)
    exact c403 h u0 a0

theorem c886 : E m 2 0 4 → False :=
  by
    intro a0
    have u0 := yes (c884 h ·)
    exact c96 h a0 u0

theorem c887 : ¬ W m 493 2 0 → False :=
  by
    intro a0
    have u0 := yes (c885 h ·)
    have u1 := yes (c871 h ·)
    have u2 := yes (c877 h ·)
    exact c408 h u2 a0 u0 u1

theorem c888 : False :=
  by
    have u0 := yes (c887 h ·)
    have u1 := (c886 h ·)
    have u2 := (c829 h ·)
    have u3 := (c827 h ·)
    have u4 := (c860 h ·)
    have u5 := (c882 h ·)
    exact c412 h u0 u4 u3 u2 u5 u1

end DepthNineCase06

theorem Bounds.d9_prefix_06 : Bounds.d9_prefix_06.Statement := fun _ => DepthNineCase06.c888
