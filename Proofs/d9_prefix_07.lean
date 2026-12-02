import Bounds.DepthNineStatements
open NinePrefix
namespace DepthNineCase07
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

private theorem finalYes {m : Layers} (h : (CompletesAt 7) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 7 x = r) (hi : i < 9) (one : outputOne x i) : W m r 4 i := by
  subst r
  exact (h x hx i hi).mpr one

private theorem finalNo {m : Layers} (h : (CompletesAt 7) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 7 x = r) (hi : i < 9) (zero : ¬ outputOne x i) : ¬ W m r 4 i := by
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
private theorem f0 (h : (CompletesAt 7) m) : ¬ W m 341 4 3 :=
  finalNo h (x := 341) (by decide) (by decide) (by decide) (by decide)

private theorem f1 (h : (CompletesAt 7) m) : ¬ W m 417 4 3 :=
  finalNo h (x := 267) (by decide) (by decide) (by decide) (by decide)

private theorem f2 (h : (CompletesAt 7) m) : ¬ W m 417 4 4 :=
  finalNo h (x := 267) (by decide) (by decide) (by decide) (by decide)

private theorem f3 (h : (CompletesAt 7) m) : W m 501 4 2 :=
  finalYes h (x := 351) (by decide) (by decide) (by decide) (by decide)

private theorem f4 (h : (CompletesAt 7) m) : W m 489 4 3 :=
  finalYes h (x := 303) (by decide) (by decide) (by decide) (by decide)

private theorem f5 (h : (CompletesAt 7) m) : ¬ W m 389 4 4 :=
  finalNo h (x := 387) (by decide) (by decide) (by decide) (by decide)

private theorem f6 (h : (CompletesAt 7) m) : W m 486 4 3 :=
  finalYes h (x := 207) (by decide) (by decide) (by decide) (by decide)

private theorem f7 (h : (CompletesAt 7) m) : W m 486 4 4 :=
  finalYes h (x := 207) (by decide) (by decide) (by decide) (by decide)

private theorem f8 (h : (CompletesAt 7) m) : W m 487 4 2 :=
  finalYes h (x := 463) (by decide) (by decide) (by decide) (by decide)

private theorem f9 (h : (CompletesAt 7) m) : ¬ W m 393 4 4 :=
  finalNo h (x := 297) (by decide) (by decide) (by decide) (by decide)

private theorem f10 (h : (CompletesAt 7) m) : W m 472 4 4 :=
  finalYes h (x := 61) (by decide) (by decide) (by decide) (by decide)

private theorem f11 (h : (CompletesAt 7) m) : ¬ W m 472 4 3 :=
  finalNo h (x := 61) (by decide) (by decide) (by decide) (by decide)

private theorem f12 (h : (CompletesAt 7) m) : ¬ W m 321 4 5 :=
  finalNo h (x := 261) (by decide) (by decide) (by decide) (by decide)

private theorem f13 (h : (CompletesAt 7) m) : ¬ W m 484 4 3 :=
  finalNo h (x := 79) (by decide) (by decide) (by decide) (by decide)

private theorem f14 (h : (CompletesAt 7) m) : W m 484 4 4 :=
  finalYes h (x := 79) (by decide) (by decide) (by decide) (by decide)

private theorem f15 (h : (CompletesAt 7) m) : ¬ W m 84 4 4 :=
  finalNo h (x := 84) (by decide) (by decide) (by decide) (by decide)

private theorem f16 (h : (CompletesAt 7) m) : ¬ W m 84 4 5 :=
  finalNo h (x := 84) (by decide) (by decide) (by decide) (by decide)

private theorem f17 (h : (CompletesAt 7) m) : ¬ W m 337 4 4 :=
  finalNo h (x := 277) (by decide) (by decide) (by decide) (by decide)

private theorem f18 (h : (CompletesAt 7) m) : W m 497 4 3 :=
  finalYes h (x := 287) (by decide) (by decide) (by decide) (by decide)

private theorem f19 (h : (CompletesAt 7) m) : ¬ W m 392 4 5 :=
  finalNo h (x := 41) (by decide) (by decide) (by decide) (by decide)

private theorem f20 (h : (CompletesAt 7) m) : ¬ W m 460 4 3 :=
  finalNo h (x := 109) (by decide) (by decide) (by decide) (by decide)

private theorem f21 (h : (CompletesAt 7) m) : W m 460 4 4 :=
  finalYes h (x := 109) (by decide) (by decide) (by decide) (by decide)

private theorem f22 (h : (CompletesAt 7) m) : ¬ W m 481 4 3 :=
  finalNo h (x := 271) (by decide) (by decide) (by decide) (by decide)

private theorem f23 (h : (CompletesAt 7) m) : W m 481 4 4 :=
  finalYes h (x := 271) (by decide) (by decide) (by decide) (by decide)

private theorem f24 (h : (CompletesAt 7) m) : ¬ W m 452 4 4 :=
  finalNo h (x := 71) (by decide) (by decide) (by decide) (by decide)

private theorem f25 (h : (CompletesAt 7) m) : ¬ W m 428 4 3 :=
  finalNo h (x := 171) (by decide) (by decide) (by decide) (by decide)

private theorem f26 (h : (CompletesAt 7) m) : W m 428 4 4 :=
  finalYes h (x := 171) (by decide) (by decide) (by decide) (by decide)

private theorem f27 (h : (CompletesAt 7) m) : ¬ W m 488 4 3 :=
  finalNo h (x := 47) (by decide) (by decide) (by decide) (by decide)

private theorem f28 (h : (CompletesAt 7) m) : W m 461 4 3 :=
  finalYes h (x := 365) (by decide) (by decide) (by decide) (by decide)

private theorem f29 (h : (CompletesAt 7) m) : ¬ W m 198 4 4 :=
  finalNo h (x := 198) (by decide) (by decide) (by decide) (by decide)

private theorem f30 (h : (CompletesAt 7) m) : ¬ W m 453 4 3 :=
  finalNo h (x := 327) (by decide) (by decide) (by decide) (by decide)

private theorem f31 (h : (CompletesAt 7) m) : ¬ W m 68 4 5 :=
  finalNo h (x := 68) (by decide) (by decide) (by decide) (by decide)

private theorem f32 (h : (CompletesAt 7) m) : ¬ W m 68 4 6 :=
  finalNo h (x := 68) (by decide) (by decide) (by decide) (by decide)

private theorem f33 (h : (CompletesAt 7) m) : W m 493 4 2 :=
  finalYes h (x := 367) (by decide) (by decide) (by decide) (by decide)

private theorem f34 (h : (CompletesAt 7) m) : ¬ W m 454 4 3 :=
  finalNo h (x := 199) (by decide) (by decide) (by decide) (by decide)

private theorem f35 (h : (CompletesAt 7) m) : W m 454 4 4 :=
  finalYes h (x := 199) (by decide) (by decide) (by decide) (by decide)

private theorem f36 (h : (CompletesAt 7) m) : ¬ W m 230 4 3 :=
  finalNo h (x := 206) (by decide) (by decide) (by decide) (by decide)

private theorem f37 (h : (CompletesAt 7) m) : W m 230 4 4 :=
  finalYes h (x := 206) (by decide) (by decide) (by decide) (by decide)

private theorem f38 (h : (CompletesAt 7) m) : W m 505 4 2 :=
  finalYes h (x := 319) (by decide) (by decide) (by decide) (by decide)

private theorem f39 (h : (CompletesAt 7) m) : W m 476 4 3 :=
  finalYes h (x := 125) (by decide) (by decide) (by decide) (by decide)

private theorem f40 (h : (CompletesAt 7) m) : ¬ W m 164 4 4 :=
  finalNo h (x := 138) (by decide) (by decide) (by decide) (by decide)

private theorem f41 (h : (CompletesAt 7) m) : ¬ W m 164 4 5 :=
  finalNo h (x := 138) (by decide) (by decide) (by decide) (by decide)

private theorem f42 (h : (CompletesAt 7) m) : ¬ W m 500 4 2 :=
  finalNo h (x := 95) (by decide) (by decide) (by decide) (by decide)

private theorem f43 (h : (CompletesAt 7) m) : W m 502 4 2 :=
  finalYes h (x := 223) (by decide) (by decide) (by decide) (by decide)

private theorem f44 (h : (CompletesAt 7) m) : ¬ W m 325 4 4 :=
  finalNo h (x := 325) (by decide) (by decide) (by decide) (by decide)

private theorem f45 (h : (CompletesAt 7) m) : ¬ W m 470 4 2 :=
  finalNo h (x := 215) (by decide) (by decide) (by decide) (by decide)

private theorem f46 (h : (CompletesAt 7) m) : W m 470 4 3 :=
  finalYes h (x := 215) (by decide) (by decide) (by decide) (by decide)

private theorem f47 (h : (CompletesAt 7) m) : ¬ W m 420 4 4 :=
  finalNo h (x := 139) (by decide) (by decide) (by decide) (by decide)

private theorem f48 (h : (CompletesAt 7) m) : W m 495 4 1 :=
  finalYes h (x := 495) (by decide) (by decide) (by decide) (by decide)

private theorem f49 (h : (CompletesAt 7) m) : W m 455 4 3 :=
  finalYes h (x := 455) (by decide) (by decide) (by decide) (by decide)

private theorem f50 (h : (CompletesAt 7) m) : W m 465 4 4 :=
  finalYes h (x := 279) (by decide) (by decide) (by decide) (by decide)

private theorem f51 (h : (CompletesAt 7) m) : W m 503 4 1 :=
  finalYes h (x := 479) (by decide) (by decide) (by decide) (by decide)

private theorem f52 (h : (CompletesAt 7) m) : W m 485 4 3 :=
  finalYes h (x := 335) (by decide) (by decide) (by decide) (by decide)

private theorem f53 (h : (CompletesAt 7) m) : W m 469 4 3 :=
  finalYes h (x := 343) (by decide) (by decide) (by decide) (by decide)

private theorem f54 (h : (CompletesAt 7) m) : W m 492 4 3 :=
  finalYes h (x := 111) (by decide) (by decide) (by decide) (by decide)

private theorem f55 (h : (CompletesAt 7) m) : ¬ W m 492 4 2 :=
  finalNo h (x := 111) (by decide) (by decide) (by decide) (by decide)

private theorem f56 (h : (CompletesAt 7) m) : W m 494 4 2 :=
  finalYes h (x := 239) (by decide) (by decide) (by decide) (by decide)

private theorem f57 (h : (CompletesAt 7) m) : W m 457 4 4 :=
  finalYes h (x := 301) (by decide) (by decide) (by decide) (by decide)

private theorem f58 (h : (CompletesAt 7) m) : ¬ W m 457 4 3 :=
  finalNo h (x := 301) (by decide) (by decide) (by decide) (by decide)

private theorem f59 (h : (CompletesAt 7) m) : ¬ W m 388 4 5 :=
  finalNo h (x := 131) (by decide) (by decide) (by decide) (by decide)

private theorem f60 (h : (CompletesAt 7) m) : ¬ W m 456 4 4 :=
  finalNo h (x := 45) (by decide) (by decide) (by decide) (by decide)

private theorem f61 (h : (CompletesAt 7) m) : ¬ W m 456 4 3 :=
  finalNo h (x := 45) (by decide) (by decide) (by decide) (by decide)

private theorem f62 (h : (CompletesAt 7) m) : W m 456 4 5 :=
  finalYes h (x := 45) (by decide) (by decide) (by decide) (by decide)

private theorem b0 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 6) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) (a3 : ¬ E m t 0 3) (a4 : ¬ E m t 0 4) (a5 : ¬ E m t 0 5) (a6 : ¬ E m t 0 6) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  have h3 : m.partner t 0 ≠ 3 := fun v => a3 ((edge m (by decide : 0 < 9)).mpr v)
  have h4 : m.partner t 0 ≠ 4 := fun v => a4 ((edge m (by decide : 0 < 9)).mpr v)
  have h5 : m.partner t 0 ≠ 5 := fun v => a5 ((edge m (by decide : 0 < 9)).mpr v)
  have h6 : m.partner t 0 ≠ 6 := fun v => a6 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b1 {t : Nat} (lim : 0 ≤ m.partner t 1 ∧ m.partner t 1 < 1) (a0 : ¬ E m t 0 1) : False := by
  have h0 : m.partner t 1 ≠ 0 := fun v => a0 ((show E m t 1 0 from (edge m (by decide : 1 < 9)).mpr v))
  omega

private theorem b2 {t : Nat} (lim : 0 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a0 : ¬ E m t 0 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h0 : m.partner t 3 ≠ 0 := fun v => a0 ((show E m t 3 0 from (edge m (by decide : 3 < 9)).mpr v))
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b3 {t : Nat} (lim : 0 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a0 : ¬ E m t 0 2) (a1 : ¬ E m t 1 2) : False := by
  have h0 : m.partner t 2 ≠ 0 := fun v => a0 ((show E m t 2 0 from (edge m (by decide : 2 < 9)).mpr v))
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b4 {t : Nat} (lim : 0 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a0 : ¬ E m t 0 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h0 : m.partner t 4 ≠ 0 := fun v => a0 ((show E m t 4 0 from (edge m (by decide : 4 < 9)).mpr v))
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b5 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 6) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) (a6 : ¬ E m t 2 6) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  have h6 : m.partner t 2 ≠ 6 := fun v => a6 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b6 {t : Nat} (lim : 1 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b7 {t : Nat} (lim : 1 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b8 {t : Nat} (lim : 1 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a1 : ¬ E m t 1 2) : False := by
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b9 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 5) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b10 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 5) (a5 : ¬ E m t 4 5) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b11 {t : Nat} (lim : 3 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b12 {t : Nat} (lim : 3 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a3 : ¬ E m t 3 4) : False := by
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b13 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 4) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b14 {t : Nat} (lim : 2 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a2 : ¬ E m t 2 3) : False := by
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b15 {t : Nat} (lim : 2 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b16 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 4) (a4 : ¬ E m t 3 4) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b17 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 8) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) (a6 : ¬ E m t 2 6) (a7 : ¬ E m t 2 7) (a8 : ¬ E m t 2 8) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  have h6 : m.partner t 2 ≠ 6 := fun v => a6 ((edge m (by decide : 2 < 9)).mpr v)
  have h7 : m.partner t 2 ≠ 7 := fun v => a7 ((edge m (by decide : 2 < 9)).mpr v)
  have h8 : m.partner t 2 ≠ 8 := fun v => a8 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b18 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 8) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) (a7 : ¬ E m t 3 7) (a8 : ¬ E m t 3 8) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  have h7 : m.partner t 3 ≠ 7 := fun v => a7 ((edge m (by decide : 3 < 9)).mpr v)
  have h8 : m.partner t 3 ≠ 8 := fun v => a8 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b19 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 8) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) (a8 : ¬ E m t 4 8) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  have h8 : m.partner t 4 ≠ 8 := fun v => a8 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b20 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 6) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b21 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 6) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b22 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 5) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b23 {t : Nat} (lim : 2 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b24 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 4) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b25 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 6) (a6 : ¬ E m t 5 6) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b26 {t : Nat} (lim : 2 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a2 : ¬ E m t 2 6) (a3 : ¬ E m t 3 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h2 : m.partner t 6 ≠ 2 := fun v => a2 ((show E m t 6 2 from (edge m (by decide : 6 < 9)).mpr v))
  have h3 : m.partner t 6 ≠ 3 := fun v => a3 ((show E m t 6 3 from (edge m (by decide : 6 < 9)).mpr v))
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b27 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 5) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) (a5 : ¬ E m t 1 5) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  have h5 : m.partner t 1 ≠ 5 := fun v => a5 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b28 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 8) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) (a5 : ¬ E m t 1 5) (a6 : ¬ E m t 1 6) (a7 : ¬ E m t 1 7) (a8 : ¬ E m t 1 8) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  have h5 : m.partner t 1 ≠ 5 := fun v => a5 ((edge m (by decide : 1 < 9)).mpr v)
  have h6 : m.partner t 1 ≠ 6 := fun v => a6 ((edge m (by decide : 1 < 9)).mpr v)
  have h7 : m.partner t 1 ≠ 7 := fun v => a7 ((edge m (by decide : 1 < 9)).mpr v)
  have h8 : m.partner t 1 ≠ 8 := fun v => a8 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b29 {t : Nat} (lim : 2 ≤ m.partner t 2 ∧ m.partner t 2 < 2) : False := by
  omega

private theorem b30 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 8) (a6 : ¬ E m t 5 6) (a7 : ¬ E m t 5 7) (a8 : ¬ E m t 5 8) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  have h7 : m.partner t 5 ≠ 7 := fun v => a7 ((edge m (by decide : 5 < 9)).mpr v)
  have h8 : m.partner t 5 ≠ 8 := fun v => a8 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b31 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 3) (a3 : ¬ E m t 2 3) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b32 {t : Nat} (lim : 1 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a1 : ¬ E m t 1 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h1 : m.partner t 5 ≠ 1 := fun v => a1 ((show E m t 5 1 from (edge m (by decide : 5 < 9)).mpr v))
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b33 {t : Nat} (lim : 0 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a0 : ¬ E m t 0 5) (a1 : ¬ E m t 1 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h0 : m.partner t 5 ≠ 0 := fun v => a0 ((show E m t 5 0 from (edge m (by decide : 5 < 9)).mpr v))
  have h1 : m.partner t 5 ≠ 1 := fun v => a1 ((show E m t 5 1 from (edge m (by decide : 5 < 9)).mpr v))
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b34 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 4) : False := by
  omega

private theorem b35 {t : Nat} (lim : 3 ≤ m.partner t 3 ∧ m.partner t 3 < 3) : False := by
  omega

private theorem b36 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 5) : False := by
  omega

variable (h : (CompletesAt 7) m)
include h

theorem c0 : E m 0 0 1 → E m 0 1 2 → False :=
  fun a0 a1 => X 1 0 2 0 lt19 (by decide) a0 a1

theorem c1 : E m 0 0 1 → E m 0 1 5 → False :=
  fun a0 a1 => X 1 0 5 0 lt19 (by decide) a0 a1

theorem c2 : E m 0 0 1 → E m 0 1 6 → False :=
  fun a0 a1 => X 1 0 6 0 lt19 (by decide) a0 a1

theorem c3 : E m 0 0 1 → E m 0 1 7 → False :=
  fun a0 a1 => X 1 0 7 0 lt19 (by decide) a0 a1

theorem c4 : E m 0 0 1 → E m 0 1 8 → False :=
  fun a0 a1 => X 1 0 8 0 lt19 (by decide) a0 a1

theorem c5 : E m 0 1 2 → E m 0 1 3 → False :=
  fun a0 a1 => X 1 2 3 0 lt19 (by decide) a0 a1

theorem c6 : E m 0 1 2 → E m 0 1 4 → False :=
  fun a0 a1 => X 1 2 4 0 lt19 (by decide) a0 a1

theorem c7 : E m 0 1 3 → E m 0 1 4 → False :=
  fun a0 a1 => X 1 3 4 0 lt19 (by decide) a0 a1

theorem c8 : E m 0 1 3 → E m 0 1 5 → False :=
  fun a0 a1 => X 1 3 5 0 lt19 (by decide) a0 a1

theorem c9 : E m 0 0 2 → E m 0 2 6 → False :=
  fun a0 a1 => X 2 0 6 0 lt29 (by decide) a0 a1

theorem c10 : E m 0 1 2 → E m 0 2 3 → False :=
  fun a0 a1 => X 2 1 3 0 lt29 (by decide) a0 a1

theorem c11 : E m 0 1 2 → E m 0 2 4 → False :=
  fun a0 a1 => X 2 1 4 0 lt29 (by decide) a0 a1

theorem c12 : E m 0 1 2 → E m 0 2 5 → False :=
  fun a0 a1 => X 2 1 5 0 lt29 (by decide) a0 a1

theorem c13 : E m 0 2 3 → E m 0 2 4 → False :=
  fun a0 a1 => X 2 3 4 0 lt29 (by decide) a0 a1

theorem c14 : E m 0 2 3 → E m 0 2 5 → False :=
  fun a0 a1 => X 2 3 5 0 lt29 (by decide) a0 a1

theorem c15 : E m 0 2 3 → E m 0 2 6 → False :=
  fun a0 a1 => X 2 3 6 0 lt29 (by decide) a0 a1

theorem c16 : E m 0 2 4 → E m 0 2 5 → False :=
  fun a0 a1 => X 2 4 5 0 lt29 (by decide) a0 a1

theorem c17 : E m 0 0 3 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 0 5 0 lt39 (by decide) a0 a1

theorem c18 : E m 0 1 3 → E m 0 2 3 → False :=
  fun a0 a1 => X 3 1 2 0 lt39 (by decide) a0 a1

theorem c19 : E m 0 1 3 → E m 0 3 4 → False :=
  fun a0 a1 => X 3 1 4 0 lt39 (by decide) a0 a1

theorem c20 : E m 0 1 3 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 1 5 0 lt39 (by decide) a0 a1

theorem c21 : E m 0 1 3 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 1 6 0 lt39 (by decide) a0 a1

theorem c22 : E m 0 2 3 → E m 0 3 4 → False :=
  fun a0 a1 => X 3 2 4 0 lt39 (by decide) a0 a1

theorem c23 : E m 0 2 3 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 2 5 0 lt39 (by decide) a0 a1

theorem c24 : E m 0 2 3 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 2 6 0 lt39 (by decide) a0 a1

theorem c25 : E m 0 3 4 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 4 5 0 lt39 (by decide) a0 a1

theorem c26 : E m 0 0 4 → E m 0 3 4 → False :=
  fun a0 a1 => X 4 0 3 0 lt49 (by decide) a0 a1

theorem c27 : E m 0 0 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 0 5 0 lt49 (by decide) a0 a1

theorem c28 : E m 0 1 4 → E m 0 2 4 → False :=
  fun a0 a1 => X 4 1 2 0 lt49 (by decide) a0 a1

theorem c29 : E m 0 1 4 → E m 0 3 4 → False :=
  fun a0 a1 => X 4 1 3 0 lt49 (by decide) a0 a1

theorem c30 : E m 0 1 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 1 5 0 lt49 (by decide) a0 a1

theorem c31 : E m 0 2 4 → E m 0 3 4 → False :=
  fun a0 a1 => X 4 2 3 0 lt49 (by decide) a0 a1

theorem c32 : E m 0 2 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 2 5 0 lt49 (by decide) a0 a1

theorem c33 : E m 0 3 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 3 5 0 lt49 (by decide) a0 a1

theorem c34 : E m 0 0 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 0 6 0 lt59 (by decide) a0 a1

theorem c35 : E m 0 0 5 → E m 0 5 8 → False :=
  fun a0 a1 => X 5 0 8 0 lt59 (by decide) a0 a1

theorem c36 : E m 0 1 5 → E m 0 2 5 → False :=
  fun a0 a1 => X 5 1 2 0 lt59 (by decide) a0 a1

theorem c37 : E m 0 1 5 → E m 0 3 5 → False :=
  fun a0 a1 => X 5 1 3 0 lt59 (by decide) a0 a1

theorem c38 : E m 0 1 5 → E m 0 4 5 → False :=
  fun a0 a1 => X 5 1 4 0 lt59 (by decide) a0 a1

theorem c39 : E m 0 1 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 1 6 0 lt59 (by decide) a0 a1

theorem c40 : E m 0 2 5 → E m 0 3 5 → False :=
  fun a0 a1 => X 5 2 3 0 lt59 (by decide) a0 a1

theorem c41 : E m 1 1 3 → E m 1 1 4 → False :=
  fun a0 a1 => X 1 3 4 1 lt19 (by decide) a0 a1

theorem c42 : E m 1 1 3 → E m 1 1 5 → False :=
  fun a0 a1 => X 1 3 5 1 lt19 (by decide) a0 a1

theorem c43 : E m 1 0 2 → E m 1 2 4 → False :=
  fun a0 a1 => X 2 0 4 1 lt29 (by decide) a0 a1

theorem c44 : E m 1 0 2 → E m 1 2 5 → False :=
  fun a0 a1 => X 2 0 5 1 lt29 (by decide) a0 a1

theorem c45 : E m 1 1 2 → E m 1 2 4 → False :=
  fun a0 a1 => X 2 1 4 1 lt29 (by decide) a0 a1

theorem c46 : E m 1 1 2 → E m 1 2 5 → False :=
  fun a0 a1 => X 2 1 5 1 lt29 (by decide) a0 a1

theorem c47 : E m 1 1 2 → E m 1 2 6 → False :=
  fun a0 a1 => X 2 1 6 1 lt29 (by decide) a0 a1

theorem c48 : E m 1 1 2 → E m 1 2 7 → False :=
  fun a0 a1 => X 2 1 7 1 lt29 (by decide) a0 a1

theorem c49 : E m 1 1 2 → E m 1 2 8 → False :=
  fun a0 a1 => X 2 1 8 1 lt29 (by decide) a0 a1

theorem c50 : E m 1 2 3 → E m 1 2 4 → False :=
  fun a0 a1 => X 2 3 4 1 lt29 (by decide) a0 a1

theorem c51 : E m 1 2 3 → E m 1 2 5 → False :=
  fun a0 a1 => X 2 3 5 1 lt29 (by decide) a0 a1

theorem c52 : E m 1 2 4 → E m 1 2 5 → False :=
  fun a0 a1 => X 2 4 5 1 lt29 (by decide) a0 a1

theorem c53 : E m 1 0 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 0 4 1 lt39 (by decide) a0 a1

theorem c54 : E m 1 0 3 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 0 5 1 lt39 (by decide) a0 a1

theorem c55 : E m 1 0 3 → E m 1 3 6 → False :=
  fun a0 a1 => X 3 0 6 1 lt39 (by decide) a0 a1

theorem c56 : E m 1 0 3 → E m 1 3 7 → False :=
  fun a0 a1 => X 3 0 7 1 lt39 (by decide) a0 a1

theorem c57 : E m 1 0 3 → E m 1 3 8 → False :=
  fun a0 a1 => X 3 0 8 1 lt39 (by decide) a0 a1

theorem c58 : E m 1 1 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 1 4 1 lt39 (by decide) a0 a1

theorem c59 : E m 1 1 3 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 1 5 1 lt39 (by decide) a0 a1

theorem c60 : E m 1 1 3 → E m 1 3 6 → False :=
  fun a0 a1 => X 3 1 6 1 lt39 (by decide) a0 a1

theorem c61 : E m 1 1 3 → E m 1 3 7 → False :=
  fun a0 a1 => X 3 1 7 1 lt39 (by decide) a0 a1

theorem c62 : E m 1 1 3 → E m 1 3 8 → False :=
  fun a0 a1 => X 3 1 8 1 lt39 (by decide) a0 a1

theorem c63 : E m 1 2 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 2 4 1 lt39 (by decide) a0 a1

theorem c64 : E m 1 2 3 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 2 5 1 lt39 (by decide) a0 a1

theorem c65 : E m 1 3 4 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 4 5 1 lt39 (by decide) a0 a1

theorem c66 : E m 1 0 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 0 5 1 lt49 (by decide) a0 a1

theorem c67 : E m 1 1 4 → E m 1 2 4 → False :=
  fun a0 a1 => X 4 1 2 1 lt49 (by decide) a0 a1

theorem c68 : E m 1 1 4 → E m 1 3 4 → False :=
  fun a0 a1 => X 4 1 3 1 lt49 (by decide) a0 a1

theorem c69 : E m 1 1 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 1 5 1 lt49 (by decide) a0 a1

theorem c70 : E m 1 2 4 → E m 1 3 4 → False :=
  fun a0 a1 => X 4 2 3 1 lt49 (by decide) a0 a1

theorem c71 : E m 1 2 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 2 5 1 lt49 (by decide) a0 a1

theorem c72 : E m 1 2 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 2 6 1 lt49 (by decide) a0 a1

theorem c73 : E m 1 2 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 2 7 1 lt49 (by decide) a0 a1

theorem c74 : E m 1 2 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 2 8 1 lt49 (by decide) a0 a1

theorem c75 : E m 1 3 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 3 5 1 lt49 (by decide) a0 a1

theorem c76 : E m 1 3 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 3 6 1 lt49 (by decide) a0 a1

theorem c77 : E m 1 3 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 3 7 1 lt49 (by decide) a0 a1

theorem c78 : E m 1 3 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 3 8 1 lt49 (by decide) a0 a1

theorem c79 : E m 1 1 5 → E m 1 2 5 → False :=
  fun a0 a1 => X 5 1 2 1 lt59 (by decide) a0 a1

theorem c80 : E m 1 1 5 → E m 1 3 5 → False :=
  fun a0 a1 => X 5 1 3 1 lt59 (by decide) a0 a1

theorem c81 : E m 1 2 5 → E m 1 3 5 → False :=
  fun a0 a1 => X 5 2 3 1 lt59 (by decide) a0 a1

theorem c82 : E m 1 3 5 → E m 1 4 5 → False :=
  fun a0 a1 => X 5 3 4 1 lt59 (by decide) a0 a1

theorem c83 : E m 2 1 3 → E m 2 1 4 → False :=
  fun a0 a1 => X 1 3 4 2 lt19 (by decide) a0 a1

theorem c84 : E m 2 0 2 → E m 2 2 4 → False :=
  fun a0 a1 => X 2 0 4 2 lt29 (by decide) a0 a1

theorem c85 : E m 2 1 2 → E m 2 2 3 → False :=
  fun a0 a1 => X 2 1 3 2 lt29 (by decide) a0 a1

theorem c86 : E m 2 1 2 → E m 2 2 4 → False :=
  fun a0 a1 => X 2 1 4 2 lt29 (by decide) a0 a1

theorem c87 : E m 2 2 3 → E m 2 2 4 → False :=
  fun a0 a1 => X 2 3 4 2 lt29 (by decide) a0 a1

theorem c88 : E m 2 2 3 → E m 2 2 5 → False :=
  fun a0 a1 => X 2 3 5 2 lt29 (by decide) a0 a1

theorem c89 : E m 2 0 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 0 4 2 lt39 (by decide) a0 a1

theorem c90 : E m 2 0 3 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 0 5 2 lt39 (by decide) a0 a1

theorem c91 : E m 2 0 3 → E m 2 3 6 → False :=
  fun a0 a1 => X 3 0 6 2 lt39 (by decide) a0 a1

theorem c92 : E m 2 0 3 → E m 2 3 7 → False :=
  fun a0 a1 => X 3 0 7 2 lt39 (by decide) a0 a1

theorem c93 : E m 2 0 3 → E m 2 3 8 → False :=
  fun a0 a1 => X 3 0 8 2 lt39 (by decide) a0 a1

theorem c94 : E m 2 1 3 → E m 2 2 3 → False :=
  fun a0 a1 => X 3 1 2 2 lt39 (by decide) a0 a1

theorem c95 : E m 2 1 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 1 4 2 lt39 (by decide) a0 a1

theorem c96 : E m 2 1 3 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 1 5 2 lt39 (by decide) a0 a1

theorem c97 : E m 2 1 3 → E m 2 3 6 → False :=
  fun a0 a1 => X 3 1 6 2 lt39 (by decide) a0 a1

theorem c98 : E m 2 1 3 → E m 2 3 7 → False :=
  fun a0 a1 => X 3 1 7 2 lt39 (by decide) a0 a1

theorem c99 : E m 2 1 3 → E m 2 3 8 → False :=
  fun a0 a1 => X 3 1 8 2 lt39 (by decide) a0 a1

theorem c100 : E m 2 2 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 2 4 2 lt39 (by decide) a0 a1

theorem c101 : E m 2 2 3 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 2 5 2 lt39 (by decide) a0 a1

theorem c102 : E m 2 3 4 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 4 5 2 lt39 (by decide) a0 a1

theorem c103 : E m 2 0 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 0 5 2 lt49 (by decide) a0 a1

theorem c104 : E m 2 0 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 0 6 2 lt49 (by decide) a0 a1

theorem c105 : E m 2 1 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 1 5 2 lt49 (by decide) a0 a1

theorem c106 : E m 2 1 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 1 6 2 lt49 (by decide) a0 a1

theorem c107 : E m 2 1 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 1 7 2 lt49 (by decide) a0 a1

theorem c108 : E m 2 1 4 → E m 2 4 8 → False :=
  fun a0 a1 => X 4 1 8 2 lt49 (by decide) a0 a1

theorem c109 : E m 2 2 4 → E m 2 3 4 → False :=
  fun a0 a1 => X 4 2 3 2 lt49 (by decide) a0 a1

theorem c110 : E m 2 2 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 2 5 2 lt49 (by decide) a0 a1

theorem c111 : E m 2 2 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 2 6 2 lt49 (by decide) a0 a1

theorem c112 : E m 2 3 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 3 5 2 lt49 (by decide) a0 a1

theorem c113 : E m 2 3 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 3 6 2 lt49 (by decide) a0 a1

theorem c114 : E m 2 0 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 0 6 2 lt59 (by decide) a0 a1

theorem c115 : E m 2 1 5 → E m 2 4 5 → False :=
  fun a0 a1 => X 5 1 4 2 lt59 (by decide) a0 a1

theorem c116 : E m 2 1 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 1 6 2 lt59 (by decide) a0 a1

theorem c117 : E m 2 3 5 → E m 2 4 5 → False :=
  fun a0 a1 => X 5 3 4 2 lt59 (by decide) a0 a1

theorem c118 : E m 3 1 2 → E m 3 1 3 → False :=
  fun a0 a1 => X 1 2 3 3 lt19 (by decide) a0 a1

theorem c119 : E m 3 0 2 → E m 3 2 3 → False :=
  fun a0 a1 => X 2 0 3 3 lt29 (by decide) a0 a1

theorem c120 : E m 3 1 2 → E m 3 2 3 → False :=
  fun a0 a1 => X 2 1 3 3 lt29 (by decide) a0 a1

theorem c121 : E m 3 2 3 → E m 3 2 4 → False :=
  fun a0 a1 => X 2 3 4 3 lt29 (by decide) a0 a1

theorem c122 : E m 3 0 3 → E m 3 3 4 → False :=
  fun a0 a1 => X 3 0 4 3 lt39 (by decide) a0 a1

theorem c123 : E m 3 0 3 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 0 5 3 lt39 (by decide) a0 a1

theorem c124 : E m 3 1 3 → E m 3 3 4 → False :=
  fun a0 a1 => X 3 1 4 3 lt39 (by decide) a0 a1

theorem c125 : E m 3 1 3 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 1 5 3 lt39 (by decide) a0 a1

theorem c126 : E m 3 2 3 → E m 3 3 4 → False :=
  fun a0 a1 => X 3 2 4 3 lt39 (by decide) a0 a1

theorem c127 : E m 3 2 3 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 2 5 3 lt39 (by decide) a0 a1

theorem c128 : E m 3 3 4 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 4 5 3 lt39 (by decide) a0 a1

theorem c129 : E m 3 0 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 0 5 3 lt49 (by decide) a0 a1

theorem c130 : E m 3 1 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 1 5 3 lt49 (by decide) a0 a1

theorem c131 : E m 3 1 4 → E m 3 4 6 → False :=
  fun a0 a1 => X 4 1 6 3 lt49 (by decide) a0 a1

theorem c132 : E m 3 2 4 → E m 3 3 4 → False :=
  fun a0 a1 => X 4 2 3 3 lt49 (by decide) a0 a1

theorem c133 : E m 3 2 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 2 5 3 lt49 (by decide) a0 a1

theorem c134 : E m 3 3 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 3 5 3 lt49 (by decide) a0 a1

theorem c135 : E m 3 3 5 → E m 3 4 5 → False :=
  fun a0 a1 => X 5 3 4 3 lt59 (by decide) a0 a1

theorem c136 : E m 3 3 6 → E m 3 4 6 → False :=
  fun a0 a1 => X 6 3 4 3 lt69 (by decide) a0 a1

theorem c137 : E m 0 0 2 → ¬ W m 341 1 0 → False :=
  fun a0 a1 => G2 341 0 0 2 lt02 lt29 a0 a1 rfl rfl

theorem c138 : E m 0 0 6 → ¬ W m 341 1 0 → False :=
  fun a0 a1 => G2 341 0 0 6 lt06 lt69 a0 a1 rfl rfl

theorem c139 : E m 1 0 1 → ¬ W m 341 2 1 → W m 341 1 0 → False :=
  fun a0 a1 a2 => G3 341 1 0 1 lt01 lt19 a0 a1 a2

theorem c140 : E m 2 1 3 → ¬ W m 341 3 3 → W m 341 2 1 → False :=
  fun a0 a1 a2 => G3 341 2 1 3 lt13 lt39 a0 a1 a2

theorem c141 : E m 3 2 3 → W m 341 3 3 → False :=
  fun a0 a1 => G4 341 3 2 3 lt23 lt39 a0 (f0 h) a1

theorem c142 : E m 0 0 1 → ¬ W m 417 1 1 → False :=
  fun a0 a1 => G3 417 0 0 1 lt01 lt19 a0 a1 rfl

theorem c143 : E m 0 0 5 → ¬ W m 417 1 0 → False :=
  fun a0 a1 => G2 417 0 0 5 lt05 lt59 a0 a1 rfl rfl

theorem c144 : ¬ W m 417 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → ¬ E m 0 0 5 → ¬ E m 0 0 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b0 (t := 0) (drops (r := 417) (i := 0) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5 a6

theorem c145 : E m 1 0 1 → ¬ W m 417 2 1 → W m 417 1 0 → False :=
  fun a0 a1 a2 => G3 417 1 0 1 lt01 lt19 a0 a1 a2

theorem c146 : E m 1 1 3 → ¬ W m 417 2 3 → W m 417 1 1 → False :=
  fun a0 a1 a2 => G3 417 1 1 3 lt13 lt39 a0 a1 a2

theorem c147 : E m 2 1 3 → ¬ W m 417 3 3 → W m 417 2 1 → False :=
  fun a0 a1 a2 => G3 417 2 1 3 lt13 lt39 a0 a1 a2

theorem c148 : E m 2 2 3 → ¬ W m 417 3 3 → W m 417 2 3 → False :=
  fun a0 a1 a2 => G4 417 2 2 3 lt23 lt39 a0 a1 a2

theorem c149 : E m 3 2 3 → W m 417 3 3 → False :=
  fun a0 a1 => G4 417 3 2 3 lt23 lt39 a0 (f1 h) a1

theorem c150 : E m 3 3 4 → W m 417 3 3 → False :=
  fun a0 a1 => G3 417 3 3 4 lt34 lt49 a0 (f2 h) a1

theorem c151 : E m 0 1 3 → W m 501 1 3 → False :=
  fun a0 a1 => G5 501 0 1 3 lt13 lt39 a0 a1 bitZero bitZero

theorem c152 : W m 501 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b1 (t := 0) (rises (r := 501) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c153 : W m 501 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b2 (t := 0) (rises (r := 501) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c154 : ¬ W m 501 1 1 → W m 501 2 1 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b1 (t := 1) (rises (r := 501) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c155 : ¬ W m 501 1 3 → W m 501 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b2 (t := 1) (rises (r := 501) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c156 : E m 2 1 3 → W m 501 3 3 → ¬ W m 501 2 1 → ¬ W m 501 2 3 → False :=
  fun a0 a1 a2 a3 => G5 501 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c157 : ¬ W m 501 2 3 → W m 501 3 3 → ¬ E m 2 0 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b2 (t := 2) (rises (r := 501) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c158 : E m 3 2 3 → ¬ W m 501 3 3 → False :=
  fun a0 a1 => G1 501 3 2 3 lt23 lt39 a0 (f3 h) a1

theorem c159 : E m 0 1 4 → W m 489 1 4 → False :=
  fun a0 a1 => G5 489 0 1 4 lt14 lt49 a0 a1 bitZero bitZero

theorem c160 : E m 0 2 4 → W m 489 1 2 → False :=
  fun a0 a1 => G0 489 0 2 4 lt24 lt49 a0 a1 bitZero

theorem c161 : E m 0 2 4 → W m 489 1 4 → False :=
  fun a0 a1 => G5 489 0 2 4 lt24 lt49 a0 a1 bitZero bitZero

theorem c162 : W m 489 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b3 (t := 0) (rises (r := 489) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c163 : E m 1 2 4 → W m 489 2 4 → ¬ W m 489 1 2 → ¬ W m 489 1 4 → False :=
  fun a0 a1 a2 a3 => G5 489 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c164 : ¬ W m 489 2 4 → W m 489 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b4 (t := 2) (rises (r := 489) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c165 : E m 3 3 4 → ¬ W m 489 3 4 → False :=
  fun a0 a1 => G1 489 3 3 4 lt34 lt49 a0 (f4 h) a1

theorem c166 : E m 0 0 3 → ¬ W m 389 1 3 → False :=
  fun a0 a1 => G3 389 0 0 3 lt03 lt39 a0 a1 rfl

theorem c167 : ¬ W m 389 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → False :=
  fun a0 a1 a2 a3 a4 => b5 (t := 0) (drops (r := 389) (i := 2) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c168 : E m 1 2 3 → ¬ W m 389 2 2 → W m 389 1 2 → W m 389 1 3 → False :=
  fun a0 a1 a2 a3 => G2 389 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c169 : E m 2 2 4 → ¬ W m 389 3 4 → W m 389 2 2 → False :=
  fun a0 a1 a2 => G3 389 2 2 4 lt24 lt49 a0 a1 a2

theorem c170 : E m 3 3 4 → W m 389 3 4 → False :=
  fun a0 a1 => G4 389 3 3 4 lt34 lt49 a0 (f5 h) a1

theorem c171 : E m 0 1 4 → ¬ W m 486 1 4 → False :=
  fun a0 a1 => G3 486 0 1 4 lt14 lt49 a0 a1 rfl

theorem c172 : E m 0 2 3 → W m 486 1 2 → False :=
  fun a0 a1 => G1 486 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c173 : E m 0 2 4 → W m 486 1 2 → False :=
  fun a0 a1 => G1 486 0 2 4 lt24 lt49 a0 a1 bitZero

theorem c174 : E m 0 2 4 → ¬ W m 486 1 4 → False :=
  fun a0 a1 => G3 486 0 2 4 lt24 lt49 a0 a1 rfl

theorem c175 : E m 0 3 4 → W m 486 1 3 → False :=
  fun a0 a1 => G0 486 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c176 : E m 0 3 4 → W m 486 1 4 → False :=
  fun a0 a1 => G5 486 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c177 : W m 486 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b6 (t := 0) (rises (r := 486) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c178 : W m 486 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b7 (t := 0) (rises (r := 486) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c179 : E m 1 2 3 → W m 486 2 2 → ¬ W m 486 1 3 → False :=
  fun a0 a1 a2 => G1 486 1 2 3 lt23 lt39 a0 a1 a2

theorem c180 : E m 1 2 3 → W m 486 2 3 → ¬ W m 486 1 2 → ¬ W m 486 1 3 → False :=
  fun a0 a1 a2 a3 => G5 486 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c181 : E m 1 2 4 → W m 486 2 2 → ¬ W m 486 1 4 → False :=
  fun a0 a1 a2 => G1 486 1 2 4 lt24 lt49 a0 a1 a2

theorem c182 : E m 1 2 4 → W m 486 2 4 → ¬ W m 486 1 2 → ¬ W m 486 1 4 → False :=
  fun a0 a1 a2 a3 => G5 486 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c183 : E m 1 3 4 → W m 486 2 3 → ¬ W m 486 1 3 → False :=
  fun a0 a1 a2 => G0 486 1 3 4 lt34 lt49 a0 a1 a2

theorem c184 : E m 1 3 4 → W m 486 2 4 → ¬ W m 486 1 3 → ¬ W m 486 1 4 → False :=
  fun a0 a1 a2 a3 => G5 486 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c185 : ¬ W m 486 1 2 → W m 486 2 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b8 (t := 1) (rises (r := 486) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c186 : ¬ W m 486 1 3 → W m 486 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b6 (t := 1) (rises (r := 486) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c187 : ¬ W m 486 1 4 → W m 486 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b7 (t := 1) (rises (r := 486) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c188 : E m 2 1 2 → W m 486 3 1 → ¬ W m 486 2 2 → False :=
  fun a0 a1 a2 => G1 486 2 1 2 lt12 lt29 a0 a1 a2

theorem c189 : E m 2 2 3 → W m 486 3 3 → ¬ W m 486 2 2 → ¬ W m 486 2 3 → False :=
  fun a0 a1 a2 a3 => G5 486 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c190 : E m 2 3 4 → W m 486 3 3 → ¬ W m 486 2 3 → False :=
  fun a0 a1 a2 => G0 486 2 3 4 lt34 lt49 a0 a1 a2

theorem c191 : E m 2 3 4 → W m 486 3 3 → ¬ W m 486 2 4 → False :=
  fun a0 a1 a2 => G1 486 2 3 4 lt34 lt49 a0 a1 a2

theorem c192 : E m 2 3 4 → W m 486 3 4 → ¬ W m 486 2 3 → ¬ W m 486 2 4 → False :=
  fun a0 a1 a2 a3 => G5 486 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c193 : ¬ W m 486 2 3 → W m 486 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b6 (t := 2) (rises (r := 486) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c194 : ¬ W m 486 2 4 → W m 486 3 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b7 (t := 2) (rises (r := 486) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c195 : E m 3 1 3 → ¬ W m 486 3 1 → ¬ W m 486 3 3 → False :=
  fun a0 a1 a2 => G5 486 3 1 3 lt13 lt39 a0 (f6 h) a1 a2

theorem c196 : E m 3 3 4 → ¬ W m 486 3 3 → False :=
  fun a0 a1 => G0 486 3 3 4 lt34 lt49 a0 (f6 h) a1

theorem c197 : E m 3 3 4 → ¬ W m 486 3 4 → False :=
  fun a0 a1 => G1 486 3 3 4 lt34 lt49 a0 (f6 h) a1

theorem c198 : ¬ W m 486 3 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 => b6 (t := 3) (rises (r := 486) (i := 3) (b := 1) (by decide) (by decide) a0 (f6 h)) a1 a2

theorem c199 : ¬ W m 486 3 4 → ¬ E m 3 1 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 a3 => b7 (t := 3) (rises (r := 486) (i := 4) (b := 1) (by decide) (by decide) a0 (f7 h)) a1 a2 a3

theorem c200 : E m 0 3 4 → W m 487 1 3 → False :=
  fun a0 a1 => G0 487 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c201 : E m 0 3 4 → W m 487 1 4 → False :=
  fun a0 a1 => G5 487 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c202 : W m 487 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b2 (t := 0) (rises (r := 487) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c203 : W m 487 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 0) (rises (r := 487) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c204 : E m 1 1 4 → W m 487 2 1 → ¬ W m 487 1 4 → False :=
  fun a0 a1 a2 => G1 487 1 1 4 lt14 lt49 a0 a1 a2

theorem c205 : E m 1 3 4 → W m 487 2 3 → ¬ W m 487 1 4 → False :=
  fun a0 a1 a2 => G1 487 1 3 4 lt34 lt49 a0 a1 a2

theorem c206 : E m 1 3 4 → W m 487 2 4 → ¬ W m 487 1 3 → ¬ W m 487 1 4 → False :=
  fun a0 a1 a2 a3 => G5 487 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c207 : ¬ W m 487 1 3 → W m 487 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b2 (t := 1) (rises (r := 487) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c208 : ¬ W m 487 1 4 → W m 487 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b4 (t := 1) (rises (r := 487) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c209 : E m 2 1 3 → W m 487 3 3 → ¬ W m 487 2 1 → ¬ W m 487 2 3 → False :=
  fun a0 a1 a2 a3 => G5 487 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c210 : E m 2 2 3 → W m 487 3 2 → ¬ W m 487 2 3 → False :=
  fun a0 a1 a2 => G1 487 2 2 3 lt23 lt39 a0 a1 a2

theorem c211 : E m 2 2 4 → W m 487 3 2 → ¬ W m 487 2 4 → False :=
  fun a0 a1 a2 => G1 487 2 2 4 lt24 lt49 a0 a1 a2

theorem c212 : E m 2 3 4 → W m 487 3 3 → ¬ W m 487 2 4 → False :=
  fun a0 a1 a2 => G1 487 2 3 4 lt34 lt49 a0 a1 a2

theorem c213 : E m 3 2 3 → ¬ W m 487 3 2 → False :=
  fun a0 a1 => G0 487 3 2 3 lt23 lt39 a0 (f8 h) a1

theorem c214 : E m 3 2 3 → ¬ W m 487 3 3 → False :=
  fun a0 a1 => G1 487 3 2 3 lt23 lt39 a0 (f8 h) a1

theorem c215 : E m 0 0 2 → ¬ W m 393 1 2 → False :=
  fun a0 a1 => G3 393 0 0 2 lt02 lt29 a0 a1 rfl

theorem c216 : E m 0 0 4 → ¬ W m 393 1 4 → False :=
  fun a0 a1 => G3 393 0 0 4 lt04 lt49 a0 a1 rfl

theorem c217 : E m 0 0 5 → ¬ W m 393 1 5 → False :=
  fun a0 a1 => G3 393 0 0 5 lt05 lt59 a0 a1 rfl

theorem c218 : E m 0 1 3 → ¬ W m 393 1 3 → False :=
  fun a0 a1 => G4 393 0 1 3 lt13 lt39 a0 a1 rfl

theorem c219 : E m 0 3 4 → ¬ W m 393 1 4 → False :=
  fun a0 a1 => G3 393 0 3 4 lt34 lt49 a0 a1 rfl

theorem c220 : E m 1 2 3 → ¬ W m 393 2 2 → W m 393 1 2 → W m 393 1 3 → False :=
  fun a0 a1 a2 a3 => G2 393 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c221 : E m 1 2 4 → ¬ W m 393 2 4 → W m 393 1 4 → False :=
  fun a0 a1 a2 => G4 393 1 2 4 lt24 lt49 a0 a1 a2

theorem c222 : E m 1 3 4 → ¬ W m 393 2 3 → W m 393 1 3 → W m 393 1 4 → False :=
  fun a0 a1 a2 a3 => G2 393 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c223 : E m 1 3 4 → ¬ W m 393 2 4 → W m 393 1 4 → False :=
  fun a0 a1 a2 => G4 393 1 3 4 lt34 lt49 a0 a1 a2

theorem c224 : E m 1 3 5 → ¬ W m 393 2 3 → W m 393 1 3 → W m 393 1 5 → False :=
  fun a0 a1 a2 a3 => G2 393 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c225 : E m 1 3 5 → ¬ W m 393 2 5 → W m 393 1 3 → False :=
  fun a0 a1 a2 => G3 393 1 3 5 lt35 lt59 a0 a1 a2

theorem c226 : E m 2 1 4 → ¬ W m 393 3 4 → W m 393 2 4 → False :=
  fun a0 a1 a2 => G4 393 2 1 4 lt14 lt49 a0 a1 a2

theorem c227 : E m 2 2 3 → ¬ W m 393 3 3 → W m 393 2 3 → False :=
  fun a0 a1 a2 => G4 393 2 2 3 lt23 lt39 a0 a1 a2

theorem c228 : E m 2 2 4 → ¬ W m 393 3 4 → W m 393 2 2 → False :=
  fun a0 a1 a2 => G3 393 2 2 4 lt24 lt49 a0 a1 a2

theorem c229 : E m 2 4 5 → ¬ W m 393 3 4 → W m 393 2 4 → W m 393 2 5 → False :=
  fun a0 a1 a2 a3 => G2 393 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c230 : E m 3 3 4 → W m 393 3 3 → False :=
  fun a0 a1 => G3 393 3 3 4 lt34 lt49 a0 (f9 h) a1

theorem c231 : E m 3 3 4 → W m 393 3 4 → False :=
  fun a0 a1 => G4 393 3 3 4 lt34 lt49 a0 (f9 h) a1

theorem c232 : E m 0 3 4 → ¬ W m 472 1 3 → False :=
  fun a0 a1 => G2 472 0 3 4 lt34 lt49 a0 a1 rfl rfl

theorem c233 : E m 0 3 4 → ¬ W m 472 1 4 → False :=
  fun a0 a1 => G3 472 0 3 4 lt34 lt49 a0 a1 rfl

theorem c234 : E m 0 4 5 → W m 472 1 4 → False :=
  fun a0 a1 => G1 472 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c235 : ¬ W m 472 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → False :=
  fun a0 a1 a2 => b9 (t := 0) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) rfl a0) a1 a2

theorem c236 : ¬ W m 472 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b10 (t := 0) (drops (r := 472) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c237 : W m 472 1 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 => b11 (t := 0) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) bitZero a0) a1 a2

theorem c238 : E m 1 3 4 → ¬ W m 472 2 3 → W m 472 1 3 → W m 472 1 4 → False :=
  fun a0 a1 a2 a3 => G2 472 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c239 : E m 1 3 4 → ¬ W m 472 2 4 → W m 472 1 3 → False :=
  fun a0 a1 a2 => G3 472 1 3 4 lt34 lt49 a0 a1 a2

theorem c240 : E m 1 4 5 → W m 472 2 4 → ¬ W m 472 1 5 → False :=
  fun a0 a1 a2 => G1 472 1 4 5 lt45 lt59 a0 a1 a2

theorem c241 : W m 472 1 3 → ¬ W m 472 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b9 (t := 1) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c242 : ¬ W m 472 1 4 → W m 472 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b12 (t := 1) (rises (r := 472) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c243 : ¬ W m 472 1 5 → W m 472 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 => b11 (t := 1) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c244 : E m 2 4 5 → W m 472 3 4 → ¬ W m 472 2 4 → False :=
  fun a0 a1 a2 => G0 472 2 4 5 lt45 lt59 a0 a1 a2

theorem c245 : E m 2 4 5 → W m 472 3 4 → ¬ W m 472 2 5 → False :=
  fun a0 a1 a2 => G1 472 2 4 5 lt45 lt59 a0 a1 a2

theorem c246 : W m 472 2 3 → ¬ W m 472 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b9 (t := 2) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c247 : ¬ W m 472 2 4 → W m 472 3 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b12 (t := 2) (rises (r := 472) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c248 : ¬ W m 472 2 5 → W m 472 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b11 (t := 2) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c249 : E m 3 4 5 → ¬ W m 472 3 4 → False :=
  fun a0 a1 => G0 472 3 4 5 lt45 lt59 a0 (f10 h) a1

theorem c250 : E m 3 4 5 → ¬ W m 472 3 5 → False :=
  fun a0 a1 => G1 472 3 4 5 lt45 lt59 a0 (f10 h) a1

theorem c251 : W m 472 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b9 (t := 3) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) a0 (f11 h)) a1 a2

theorem c252 : ¬ W m 472 3 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b12 (t := 3) (rises (r := 472) (i := 4) (b := 3) (by decide) (by decide) a0 (f10 h)) a1

theorem c253 : E m 0 0 1 → ¬ W m 321 1 1 → False :=
  fun a0 a1 => G3 321 0 0 1 lt01 lt19 a0 a1 rfl

theorem c254 : E m 0 0 3 → ¬ W m 321 1 3 → False :=
  fun a0 a1 => G3 321 0 0 3 lt03 lt39 a0 a1 rfl

theorem c255 : E m 0 0 4 → ¬ W m 321 1 4 → False :=
  fun a0 a1 => G3 321 0 0 4 lt04 lt49 a0 a1 rfl

theorem c256 : E m 0 0 5 → ¬ W m 321 1 5 → False :=
  fun a0 a1 => G3 321 0 0 5 lt05 lt59 a0 a1 rfl

theorem c257 : E m 1 1 3 → ¬ W m 321 2 3 → W m 321 1 1 → False :=
  fun a0 a1 a2 => G3 321 1 1 3 lt13 lt39 a0 a1 a2

theorem c258 : E m 1 2 5 → ¬ W m 321 2 5 → W m 321 1 5 → False :=
  fun a0 a1 a2 => G4 321 1 2 5 lt25 lt59 a0 a1 a2

theorem c259 : E m 1 3 4 → ¬ W m 321 2 4 → W m 321 1 3 → False :=
  fun a0 a1 a2 => G3 321 1 3 4 lt34 lt49 a0 a1 a2

theorem c260 : E m 1 3 4 → ¬ W m 321 2 4 → W m 321 1 4 → False :=
  fun a0 a1 a2 => G4 321 1 3 4 lt34 lt49 a0 a1 a2

theorem c261 : E m 2 2 4 → ¬ W m 321 3 4 → W m 321 2 4 → False :=
  fun a0 a1 a2 => G4 321 2 2 4 lt24 lt49 a0 a1 a2

theorem c262 : E m 2 3 5 → ¬ W m 321 3 5 → W m 321 2 3 → False :=
  fun a0 a1 a2 => G3 321 2 3 5 lt35 lt59 a0 a1 a2

theorem c263 : E m 2 3 5 → ¬ W m 321 3 5 → W m 321 2 5 → False :=
  fun a0 a1 a2 => G4 321 2 3 5 lt35 lt59 a0 a1 a2

theorem c264 : E m 3 4 5 → W m 321 3 4 → False :=
  fun a0 a1 => G3 321 3 4 5 lt45 lt59 a0 (f12 h) a1

theorem c265 : E m 3 4 5 → W m 321 3 5 → False :=
  fun a0 a1 => G4 321 3 4 5 lt45 lt59 a0 (f12 h) a1

theorem c266 : E m 0 2 3 → ¬ W m 484 1 3 → False :=
  fun a0 a1 => G3 484 0 2 3 lt23 lt39 a0 a1 rfl

theorem c267 : E m 0 3 4 → W m 484 1 3 → False :=
  fun a0 a1 => G0 484 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c268 : E m 0 3 4 → W m 484 1 4 → False :=
  fun a0 a1 => G5 484 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c269 : ¬ W m 484 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b13 (t := 0) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c270 : W m 484 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b14 (t := 0) (rises (r := 484) (i := 3) (b := 2) (by decide) (by decide) bitZero a0) a1

theorem c271 : W m 484 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b15 (t := 0) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c272 : E m 1 2 3 → ¬ W m 484 2 3 → W m 484 1 2 → False :=
  fun a0 a1 a2 => G3 484 1 2 3 lt23 lt39 a0 a1 a2

theorem c273 : E m 1 3 4 → W m 484 2 4 → ¬ W m 484 1 3 → ¬ W m 484 1 4 → False :=
  fun a0 a1 a2 a3 => G5 484 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c274 : W m 484 1 2 → ¬ W m 484 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b13 (t := 1) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c275 : W m 484 1 3 → ¬ W m 484 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b16 (t := 1) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c276 : ¬ W m 484 1 3 → W m 484 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b14 (t := 1) (rises (r := 484) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c277 : ¬ W m 484 1 4 → W m 484 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b15 (t := 1) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c278 : E m 2 2 3 → ¬ W m 484 3 3 → W m 484 2 2 → False :=
  fun a0 a1 a2 => G3 484 2 2 3 lt23 lt39 a0 a1 a2

theorem c279 : E m 2 3 4 → W m 484 3 4 → ¬ W m 484 2 3 → ¬ W m 484 2 4 → False :=
  fun a0 a1 a2 a3 => G5 484 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c280 : W m 484 2 2 → ¬ W m 484 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b13 (t := 2) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c281 : W m 484 2 3 → ¬ W m 484 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b16 (t := 2) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c282 : ¬ W m 484 2 4 → W m 484 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b15 (t := 2) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c283 : E m 3 2 3 → W m 484 3 2 → False :=
  fun a0 a1 => G3 484 3 2 3 lt23 lt39 a0 (f13 h) a1

theorem c284 : W m 484 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b16 (t := 3) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 (f13 h)) a1

theorem c285 : ¬ W m 484 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b15 (t := 3) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 (f14 h)) a1 a2

theorem c286 : E m 0 2 3 → ¬ W m 84 1 3 → False :=
  fun a0 a1 => G3 84 0 2 3 lt23 lt39 a0 a1 rfl

theorem c287 : E m 0 2 4 → ¬ W m 84 1 2 → False :=
  fun a0 a1 => G2 84 0 2 4 lt24 lt49 a0 a1 rfl rfl

theorem c288 : E m 0 2 4 → ¬ W m 84 1 4 → False :=
  fun a0 a1 => G3 84 0 2 4 lt24 lt49 a0 a1 rfl

theorem c289 : E m 0 2 5 → ¬ W m 84 1 5 → False :=
  fun a0 a1 => G3 84 0 2 5 lt25 lt59 a0 a1 rfl

theorem c290 : E m 0 2 6 → ¬ W m 84 1 2 → False :=
  fun a0 a1 => G2 84 0 2 6 lt26 lt69 a0 a1 rfl rfl

theorem c291 : E m 0 3 4 → ¬ W m 84 1 4 → False :=
  fun a0 a1 => G4 84 0 3 4 lt34 lt49 a0 a1 rfl

theorem c292 : E m 0 4 5 → ¬ W m 84 1 5 → False :=
  fun a0 a1 => G3 84 0 4 5 lt45 lt59 a0 a1 rfl

theorem c293 : E m 0 4 6 → ¬ W m 84 1 6 → False :=
  fun a0 a1 => G3 84 0 4 6 lt46 lt69 a0 a1 rfl

theorem c294 : E m 0 5 6 → ¬ W m 84 1 6 → False :=
  fun a0 a1 => G4 84 0 5 6 lt56 lt69 a0 a1 rfl

theorem c295 : E m 1 2 3 → ¬ W m 84 2 3 → W m 84 1 2 → False :=
  fun a0 a1 a2 => G3 84 1 2 3 lt23 lt39 a0 a1 a2

theorem c296 : E m 1 2 3 → ¬ W m 84 2 3 → W m 84 1 3 → False :=
  fun a0 a1 a2 => G4 84 1 2 3 lt23 lt39 a0 a1 a2

theorem c297 : E m 1 2 4 → ¬ W m 84 2 2 → W m 84 1 2 → W m 84 1 4 → False :=
  fun a0 a1 a2 a3 => G2 84 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c298 : E m 1 2 4 → ¬ W m 84 2 4 → W m 84 1 2 → False :=
  fun a0 a1 a2 => G3 84 1 2 4 lt24 lt49 a0 a1 a2

theorem c299 : E m 1 3 4 → ¬ W m 84 2 4 → W m 84 1 3 → False :=
  fun a0 a1 a2 => G3 84 1 3 4 lt34 lt49 a0 a1 a2

theorem c300 : E m 1 3 4 → ¬ W m 84 2 4 → W m 84 1 4 → False :=
  fun a0 a1 a2 => G4 84 1 3 4 lt34 lt49 a0 a1 a2

theorem c301 : E m 1 3 5 → ¬ W m 84 2 3 → W m 84 1 3 → W m 84 1 5 → False :=
  fun a0 a1 a2 a3 => G2 84 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c302 : E m 1 3 5 → ¬ W m 84 2 5 → W m 84 1 3 → False :=
  fun a0 a1 a2 => G3 84 1 3 5 lt35 lt59 a0 a1 a2

theorem c303 : E m 1 3 6 → ¬ W m 84 2 3 → W m 84 1 3 → W m 84 1 6 → False :=
  fun a0 a1 a2 a3 => G2 84 1 3 6 lt36 lt69 a0 a1 a2 a3

theorem c304 : E m 1 4 5 → ¬ W m 84 2 4 → W m 84 1 4 → W m 84 1 5 → False :=
  fun a0 a1 a2 a3 => G2 84 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c305 : E m 1 4 5 → ¬ W m 84 2 5 → W m 84 1 4 → False :=
  fun a0 a1 a2 => G3 84 1 4 5 lt45 lt59 a0 a1 a2

theorem c306 : W m 84 1 2 → ¬ W m 84 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → ¬ E m 1 2 7 → ¬ E m 1 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b17 (t := 1) (drops (r := 84) (i := 2) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c307 : E m 2 2 3 → ¬ W m 84 3 3 → W m 84 2 2 → False :=
  fun a0 a1 a2 => G3 84 2 2 3 lt23 lt39 a0 a1 a2

theorem c308 : E m 2 2 3 → ¬ W m 84 3 3 → W m 84 2 3 → False :=
  fun a0 a1 a2 => G4 84 2 2 3 lt23 lt39 a0 a1 a2

theorem c309 : E m 2 2 4 → ¬ W m 84 3 4 → W m 84 2 4 → False :=
  fun a0 a1 a2 => G4 84 2 2 4 lt24 lt49 a0 a1 a2

theorem c310 : E m 2 2 5 → ¬ W m 84 3 5 → W m 84 2 5 → False :=
  fun a0 a1 a2 => G4 84 2 2 5 lt25 lt59 a0 a1 a2

theorem c311 : E m 2 3 4 → ¬ W m 84 3 4 → W m 84 2 3 → False :=
  fun a0 a1 a2 => G3 84 2 3 4 lt34 lt49 a0 a1 a2

theorem c312 : E m 2 3 4 → ¬ W m 84 3 4 → W m 84 2 4 → False :=
  fun a0 a1 a2 => G4 84 2 3 4 lt34 lt49 a0 a1 a2

theorem c313 : E m 2 3 5 → ¬ W m 84 3 3 → W m 84 2 3 → W m 84 2 5 → False :=
  fun a0 a1 a2 a3 => G2 84 2 3 5 lt35 lt59 a0 a1 a2 a3

theorem c314 : E m 2 4 5 → ¬ W m 84 3 5 → W m 84 2 4 → False :=
  fun a0 a1 a2 => G3 84 2 4 5 lt45 lt59 a0 a1 a2

theorem c315 : W m 84 2 3 → ¬ W m 84 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → ¬ E m 2 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b18 (t := 2) (drops (r := 84) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c316 : W m 84 2 4 → ¬ W m 84 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → ¬ E m 2 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b19 (t := 2) (drops (r := 84) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c317 : E m 3 2 4 → W m 84 3 4 → False :=
  fun a0 a1 => G4 84 3 2 4 lt24 lt49 a0 (f15 h) a1

theorem c318 : E m 3 3 4 → W m 84 3 3 → False :=
  fun a0 a1 => G3 84 3 3 4 lt34 lt49 a0 (f15 h) a1

theorem c319 : E m 3 3 4 → W m 84 3 4 → False :=
  fun a0 a1 => G4 84 3 3 4 lt34 lt49 a0 (f15 h) a1

theorem c320 : E m 3 3 5 → W m 84 3 5 → False :=
  fun a0 a1 => G4 84 3 3 5 lt35 lt59 a0 (f16 h) a1

theorem c321 : E m 3 4 5 → W m 84 3 4 → False :=
  fun a0 a1 => G3 84 3 4 5 lt45 lt59 a0 (f16 h) a1

theorem c322 : E m 3 4 5 → W m 84 3 5 → False :=
  fun a0 a1 => G4 84 3 4 5 lt45 lt59 a0 (f16 h) a1

theorem c323 : E m 0 0 2 → ¬ W m 337 1 2 → False :=
  fun a0 a1 => G3 337 0 0 2 lt02 lt29 a0 a1 rfl

theorem c324 : E m 0 0 3 → ¬ W m 337 1 3 → False :=
  fun a0 a1 => G3 337 0 0 3 lt03 lt39 a0 a1 rfl

theorem c325 : E m 0 1 4 → ¬ W m 337 1 4 → False :=
  fun a0 a1 => G4 337 0 1 4 lt14 lt49 a0 a1 rfl

theorem c326 : E m 1 2 4 → ¬ W m 337 2 2 → W m 337 1 2 → W m 337 1 4 → False :=
  fun a0 a1 a2 a3 => G2 337 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c327 : E m 1 2 4 → ¬ W m 337 2 4 → W m 337 1 4 → False :=
  fun a0 a1 a2 => G4 337 1 2 4 lt24 lt49 a0 a1 a2

theorem c328 : E m 1 3 4 → ¬ W m 337 2 3 → W m 337 1 3 → W m 337 1 4 → False :=
  fun a0 a1 a2 a3 => G2 337 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c329 : E m 2 0 4 → ¬ W m 337 3 4 → W m 337 2 4 → False :=
  fun a0 a1 a2 => G4 337 2 0 4 lt04 lt49 a0 a1 a2

theorem c330 : E m 2 1 4 → ¬ W m 337 3 4 → W m 337 2 4 → False :=
  fun a0 a1 a2 => G4 337 2 1 4 lt14 lt49 a0 a1 a2

theorem c331 : E m 2 2 3 → ¬ W m 337 3 3 → W m 337 2 2 → False :=
  fun a0 a1 a2 => G3 337 2 2 3 lt23 lt39 a0 a1 a2

theorem c332 : E m 2 2 3 → ¬ W m 337 3 3 → W m 337 2 3 → False :=
  fun a0 a1 a2 => G4 337 2 2 3 lt23 lt39 a0 a1 a2

theorem c333 : E m 3 3 4 → W m 337 3 3 → False :=
  fun a0 a1 => G3 337 3 3 4 lt34 lt49 a0 (f17 h) a1

theorem c334 : E m 3 3 4 → W m 337 3 4 → False :=
  fun a0 a1 => G4 337 3 3 4 lt34 lt49 a0 (f17 h) a1

theorem c335 : E m 0 1 3 → W m 497 1 3 → False :=
  fun a0 a1 => G5 497 0 1 3 lt13 lt39 a0 a1 bitZero bitZero

theorem c336 : E m 0 2 3 → W m 497 1 2 → False :=
  fun a0 a1 => G0 497 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c337 : E m 0 2 3 → W m 497 1 3 → False :=
  fun a0 a1 => G5 497 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c338 : W m 497 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b3 (t := 0) (rises (r := 497) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c339 : E m 1 2 3 → W m 497 2 3 → ¬ W m 497 1 2 → ¬ W m 497 1 3 → False :=
  fun a0 a1 a2 a3 => G5 497 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c340 : ¬ W m 497 1 2 → W m 497 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b3 (t := 1) (rises (r := 497) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c341 : ¬ W m 497 1 3 → W m 497 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b2 (t := 1) (rises (r := 497) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c342 : E m 2 2 3 → W m 497 3 3 → ¬ W m 497 2 2 → ¬ W m 497 2 3 → False :=
  fun a0 a1 a2 a3 => G5 497 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c343 : ¬ W m 497 2 3 → W m 497 3 3 → ¬ E m 2 0 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b2 (t := 2) (rises (r := 497) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c344 : ¬ W m 497 3 3 → ¬ E m 3 0 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 a3 => b2 (t := 3) (rises (r := 497) (i := 3) (b := 0) (by decide) (by decide) a0 (f18 h)) a1 a2 a3

theorem c345 : E m 0 3 4 → ¬ W m 392 1 4 → False :=
  fun a0 a1 => G3 392 0 3 4 lt34 lt49 a0 a1 rfl

theorem c346 : ¬ W m 392 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → False :=
  fun a0 a1 a2 a3 => b20 (t := 0) (drops (r := 392) (i := 3) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c347 : E m 1 3 4 → ¬ W m 392 2 4 → W m 392 1 3 → False :=
  fun a0 a1 a2 => G3 392 1 3 4 lt34 lt49 a0 a1 a2

theorem c348 : W m 392 1 4 → ¬ W m 392 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b21 (t := 1) (drops (r := 392) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c349 : E m 2 4 5 → ¬ W m 392 3 5 → W m 392 2 4 → False :=
  fun a0 a1 a2 => G3 392 2 4 5 lt45 lt59 a0 a1 a2

theorem c350 : W m 392 2 4 → ¬ W m 392 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b21 (t := 2) (drops (r := 392) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c351 : E m 3 4 5 → W m 392 3 4 → False :=
  fun a0 a1 => G3 392 3 4 5 lt45 lt59 a0 (f19 h) a1

theorem c352 : E m 3 4 5 → W m 392 3 5 → False :=
  fun a0 a1 => G4 392 3 4 5 lt45 lt59 a0 (f19 h) a1

theorem c353 : E m 0 2 3 → ¬ W m 460 1 2 → False :=
  fun a0 a1 => G2 460 0 2 3 lt23 lt39 a0 a1 rfl rfl

theorem c354 : E m 0 2 4 → ¬ W m 460 1 4 → False :=
  fun a0 a1 => G3 460 0 2 4 lt24 lt49 a0 a1 rfl

theorem c355 : E m 0 3 4 → W m 460 1 3 → False :=
  fun a0 a1 => G1 460 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c356 : E m 0 3 5 → W m 460 1 3 → False :=
  fun a0 a1 => G1 460 0 3 5 lt35 lt59 a0 a1 bitZero

theorem c357 : E m 0 4 5 → W m 460 1 5 → False :=
  fun a0 a1 => G5 460 0 4 5 lt45 lt59 a0 a1 bitZero bitZero

theorem c358 : ¬ W m 460 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → False :=
  fun a0 a1 a2 a3 => b22 (t := 0) (drops (r := 460) (i := 2) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c359 : ¬ W m 460 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → False :=
  fun a0 a1 a2 => b9 (t := 0) (drops (r := 460) (i := 3) (b := 5) (by decide) (by decide) rfl a0) a1 a2

theorem c360 : W m 460 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b15 (t := 0) (rises (r := 460) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c361 : W m 460 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 => b23 (t := 0) (rises (r := 460) (i := 5) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c362 : E m 1 2 4 → ¬ W m 460 2 4 → W m 460 1 2 → False :=
  fun a0 a1 a2 => G3 460 1 2 4 lt24 lt49 a0 a1 a2

theorem c363 : E m 1 3 4 → ¬ W m 460 2 3 → W m 460 1 3 → W m 460 1 4 → False :=
  fun a0 a1 a2 a3 => G2 460 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c364 : E m 1 3 4 → ¬ W m 460 2 4 → W m 460 1 3 → False :=
  fun a0 a1 a2 => G3 460 1 3 4 lt34 lt49 a0 a1 a2

theorem c365 : E m 1 3 4 → W m 460 2 4 → ¬ W m 460 1 3 → ¬ W m 460 1 4 → False :=
  fun a0 a1 a2 a3 => G5 460 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c366 : E m 1 3 5 → ¬ W m 460 2 5 → W m 460 1 3 → False :=
  fun a0 a1 a2 => G3 460 1 3 5 lt35 lt59 a0 a1 a2

theorem c367 : E m 1 3 5 → W m 460 2 5 → ¬ W m 460 1 3 → ¬ W m 460 1 5 → False :=
  fun a0 a1 a2 a3 => G5 460 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c368 : W m 460 1 2 → ¬ W m 460 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b22 (t := 1) (drops (r := 460) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c369 : W m 460 1 3 → ¬ W m 460 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b9 (t := 1) (drops (r := 460) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c370 : W m 460 1 4 → ¬ W m 460 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b10 (t := 1) (drops (r := 460) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c371 : ¬ W m 460 1 5 → W m 460 2 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b23 (t := 1) (rises (r := 460) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c372 : E m 2 2 4 → ¬ W m 460 3 2 → W m 460 2 2 → W m 460 2 4 → False :=
  fun a0 a1 a2 a3 => G2 460 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c373 : E m 2 2 5 → ¬ W m 460 3 2 → W m 460 2 2 → W m 460 2 5 → False :=
  fun a0 a1 a2 a3 => G2 460 2 2 5 lt25 lt59 a0 a1 a2 a3

theorem c374 : E m 2 3 4 → ¬ W m 460 3 3 → W m 460 2 3 → W m 460 2 4 → False :=
  fun a0 a1 a2 a3 => G2 460 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c375 : E m 2 4 5 → W m 460 3 4 → ¬ W m 460 2 5 → False :=
  fun a0 a1 a2 => G1 460 2 4 5 lt45 lt59 a0 a1 a2

theorem c376 : W m 460 2 2 → ¬ W m 460 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b22 (t := 2) (drops (r := 460) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c377 : W m 460 2 3 → ¬ W m 460 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b9 (t := 2) (drops (r := 460) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c378 : ¬ W m 460 2 4 → W m 460 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b15 (t := 2) (rises (r := 460) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c379 : ¬ W m 460 2 5 → W m 460 3 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b23 (t := 2) (rises (r := 460) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c380 : E m 3 2 3 → W m 460 3 2 → False :=
  fun a0 a1 => G3 460 3 2 3 lt23 lt39 a0 (f20 h) a1

theorem c381 : E m 3 4 5 → ¬ W m 460 3 4 → False :=
  fun a0 a1 => G0 460 3 4 5 lt45 lt59 a0 (f21 h) a1

theorem c382 : E m 3 4 5 → ¬ W m 460 3 5 → False :=
  fun a0 a1 => G1 460 3 4 5 lt45 lt59 a0 (f21 h) a1

theorem c383 : W m 460 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b9 (t := 3) (drops (r := 460) (i := 3) (b := 5) (by decide) (by decide) a0 (f20 h)) a1 a2

theorem c384 : ¬ W m 460 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b15 (t := 3) (rises (r := 460) (i := 4) (b := 2) (by decide) (by decide) a0 (f21 h)) a1 a2

theorem c385 : E m 0 0 1 → ¬ W m 481 1 1 → False :=
  fun a0 a1 => G3 481 0 0 1 lt01 lt19 a0 a1 rfl

theorem c386 : E m 0 0 3 → ¬ W m 481 1 3 → False :=
  fun a0 a1 => G3 481 0 0 3 lt03 lt39 a0 a1 rfl

theorem c387 : E m 0 1 4 → W m 481 1 4 → False :=
  fun a0 a1 => G5 481 0 1 4 lt14 lt49 a0 a1 bitZero bitZero

theorem c388 : E m 0 2 3 → W m 481 1 3 → False :=
  fun a0 a1 => G5 481 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c389 : E m 1 3 4 → W m 481 2 4 → ¬ W m 481 1 3 → ¬ W m 481 1 4 → False :=
  fun a0 a1 a2 a3 => G5 481 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c390 : W m 481 1 1 → ¬ W m 481 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b24 (t := 1) (drops (r := 481) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c391 : W m 481 1 3 → ¬ W m 481 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b16 (t := 1) (drops (r := 481) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c392 : E m 2 1 3 → ¬ W m 481 3 3 → W m 481 2 1 → False :=
  fun a0 a1 a2 => G3 481 2 1 3 lt13 lt39 a0 a1 a2

theorem c393 : W m 481 2 3 → ¬ W m 481 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b16 (t := 2) (drops (r := 481) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c394 : ¬ W m 481 2 4 → W m 481 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b4 (t := 2) (rises (r := 481) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c395 : W m 481 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b16 (t := 3) (drops (r := 481) (i := 3) (b := 4) (by decide) (by decide) a0 (f22 h)) a1

theorem c396 : ¬ W m 481 3 4 → ¬ E m 3 0 4 → ¬ E m 3 1 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 3) (rises (r := 481) (i := 4) (b := 0) (by decide) (by decide) a0 (f23 h)) a1 a2 a3 a4

theorem c397 : E m 0 2 3 → ¬ W m 452 1 3 → False :=
  fun a0 a1 => G3 452 0 2 3 lt23 lt39 a0 a1 rfl

theorem c398 : E m 0 2 4 → ¬ W m 452 1 4 → False :=
  fun a0 a1 => G3 452 0 2 4 lt24 lt49 a0 a1 rfl

theorem c399 : E m 0 3 5 → W m 452 1 5 → False :=
  fun a0 a1 => G5 452 0 3 5 lt35 lt59 a0 a1 bitZero bitZero

theorem c400 : ¬ W m 452 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → False :=
  fun a0 a1 a2 a3 => b22 (t := 0) (drops (r := 452) (i := 2) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c401 : W m 452 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b14 (t := 0) (rises (r := 452) (i := 3) (b := 2) (by decide) (by decide) bitZero a0) a1

theorem c402 : W m 452 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b15 (t := 0) (rises (r := 452) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c403 : E m 1 2 3 → ¬ W m 452 2 3 → W m 452 1 2 → False :=
  fun a0 a1 a2 => G3 452 1 2 3 lt23 lt39 a0 a1 a2

theorem c404 : E m 1 2 4 → ¬ W m 452 2 4 → W m 452 1 2 → False :=
  fun a0 a1 a2 => G3 452 1 2 4 lt24 lt49 a0 a1 a2

theorem c405 : E m 1 2 4 → ¬ W m 452 2 4 → W m 452 1 4 → False :=
  fun a0 a1 a2 => G4 452 1 2 4 lt24 lt49 a0 a1 a2

theorem c406 : E m 1 2 5 → W m 452 2 2 → ¬ W m 452 1 5 → False :=
  fun a0 a1 a2 => G1 452 1 2 5 lt25 lt59 a0 a1 a2

theorem c407 : E m 1 3 4 → ¬ W m 452 2 4 → W m 452 1 3 → False :=
  fun a0 a1 a2 => G3 452 1 3 4 lt34 lt49 a0 a1 a2

theorem c408 : E m 1 3 4 → ¬ W m 452 2 4 → W m 452 1 4 → False :=
  fun a0 a1 a2 => G4 452 1 3 4 lt34 lt49 a0 a1 a2

theorem c409 : E m 1 3 4 → W m 452 2 4 → ¬ W m 452 1 3 → ¬ W m 452 1 4 → False :=
  fun a0 a1 a2 a3 => G5 452 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c410 : W m 452 1 2 → ¬ W m 452 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b22 (t := 1) (drops (r := 452) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c411 : W m 452 1 3 → ¬ W m 452 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b9 (t := 1) (drops (r := 452) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c412 : W m 452 1 4 → ¬ W m 452 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b10 (t := 1) (drops (r := 452) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c413 : E m 2 2 3 → ¬ W m 452 3 3 → W m 452 2 2 → False :=
  fun a0 a1 a2 => G3 452 2 2 3 lt23 lt39 a0 a1 a2

theorem c414 : E m 2 2 3 → ¬ W m 452 3 3 → W m 452 2 3 → False :=
  fun a0 a1 a2 => G4 452 2 2 3 lt23 lt39 a0 a1 a2

theorem c415 : E m 2 2 4 → ¬ W m 452 3 4 → W m 452 2 2 → False :=
  fun a0 a1 a2 => G3 452 2 2 4 lt24 lt49 a0 a1 a2

theorem c416 : E m 2 2 4 → W m 452 3 4 → ¬ W m 452 2 2 → ¬ W m 452 2 4 → False :=
  fun a0 a1 a2 a3 => G5 452 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c417 : E m 2 3 4 → ¬ W m 452 3 4 → W m 452 2 3 → False :=
  fun a0 a1 a2 => G3 452 2 3 4 lt34 lt49 a0 a1 a2

theorem c418 : W m 452 2 3 → ¬ W m 452 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b9 (t := 2) (drops (r := 452) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c419 : W m 452 2 4 → ¬ W m 452 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b10 (t := 2) (drops (r := 452) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c420 : E m 3 3 4 → W m 452 3 3 → False :=
  fun a0 a1 => G3 452 3 3 4 lt34 lt49 a0 (f24 h) a1

theorem c421 : W m 452 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b10 (t := 3) (drops (r := 452) (i := 4) (b := 5) (by decide) (by decide) a0 (f24 h)) a1

theorem c422 : E m 0 2 3 → ¬ W m 428 1 2 → False :=
  fun a0 a1 => G2 428 0 2 3 lt23 lt39 a0 a1 rfl rfl

theorem c423 : E m 0 2 3 → ¬ W m 428 1 3 → False :=
  fun a0 a1 => G3 428 0 2 3 lt23 lt39 a0 a1 rfl

theorem c424 : E m 0 2 4 → ¬ W m 428 1 4 → False :=
  fun a0 a1 => G3 428 0 2 4 lt24 lt49 a0 a1 rfl

theorem c425 : E m 0 3 5 → ¬ W m 428 1 3 → False :=
  fun a0 a1 => G2 428 0 3 5 lt35 lt59 a0 a1 rfl rfl

theorem c426 : E m 0 3 5 → ¬ W m 428 1 5 → False :=
  fun a0 a1 => G3 428 0 3 5 lt35 lt59 a0 a1 rfl

theorem c427 : E m 0 4 5 → ¬ W m 428 1 5 → False :=
  fun a0 a1 => G4 428 0 4 5 lt45 lt59 a0 a1 rfl

theorem c428 : ¬ W m 428 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → False :=
  fun a0 a1 a2 a3 a4 => b5 (t := 0) (drops (r := 428) (i := 2) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c429 : W m 428 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b15 (t := 0) (rises (r := 428) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c430 : ¬ W m 428 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b25 (t := 0) (drops (r := 428) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c431 : W m 428 1 6 → ¬ E m 0 2 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b26 (t := 0) (rises (r := 428) (i := 6) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c432 : E m 1 2 4 → ¬ W m 428 2 4 → W m 428 1 2 → False :=
  fun a0 a1 a2 => G3 428 1 2 4 lt24 lt49 a0 a1 a2

theorem c433 : E m 1 2 5 → ¬ W m 428 2 2 → W m 428 1 2 → W m 428 1 5 → False :=
  fun a0 a1 a2 a3 => G2 428 1 2 5 lt25 lt59 a0 a1 a2 a3

theorem c434 : E m 1 3 4 → ¬ W m 428 2 4 → W m 428 1 3 → False :=
  fun a0 a1 a2 => G3 428 1 3 4 lt34 lt49 a0 a1 a2

theorem c435 : E m 1 3 5 → ¬ W m 428 2 3 → W m 428 1 3 → W m 428 1 5 → False :=
  fun a0 a1 a2 a3 => G2 428 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c436 : E m 1 3 6 → W m 428 2 3 → ¬ W m 428 1 6 → False :=
  fun a0 a1 a2 => G1 428 1 3 6 lt36 lt69 a0 a1 a2

theorem c437 : E m 1 4 5 → ¬ W m 428 2 4 → W m 428 1 4 → W m 428 1 5 → False :=
  fun a0 a1 a2 a3 => G2 428 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c438 : W m 428 1 3 → ¬ W m 428 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b20 (t := 1) (drops (r := 428) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c439 : ¬ W m 428 1 4 → W m 428 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b15 (t := 1) (rises (r := 428) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c440 : E m 2 2 4 → ¬ W m 428 3 2 → W m 428 2 2 → W m 428 2 4 → False :=
  fun a0 a1 a2 a3 => G2 428 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c441 : E m 2 3 4 → ¬ W m 428 3 3 → W m 428 2 3 → W m 428 2 4 → False :=
  fun a0 a1 a2 a3 => G2 428 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c442 : E m 2 3 4 → W m 428 3 4 → ¬ W m 428 2 3 → ¬ W m 428 2 4 → False :=
  fun a0 a1 a2 a3 => G5 428 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c443 : E m 3 2 3 → W m 428 3 2 → False :=
  fun a0 a1 => G3 428 3 2 3 lt23 lt39 a0 (f25 h) a1

theorem c444 : E m 3 2 3 → W m 428 3 3 → False :=
  fun a0 a1 => G4 428 3 2 3 lt23 lt39 a0 (f25 h) a1

theorem c445 : E m 3 4 5 → ¬ W m 428 3 4 → False :=
  fun a0 a1 => G0 428 3 4 5 lt45 lt59 a0 (f26 h) a1

theorem c446 : W m 428 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → ¬ E m 3 3 6 → False :=
  fun a0 a1 a2 a3 => b20 (t := 3) (drops (r := 428) (i := 3) (b := 6) (by decide) (by decide) a0 (f25 h)) a1 a2 a3

theorem c447 : E m 0 3 4 → W m 488 1 3 → False :=
  fun a0 a1 => G1 488 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c448 : ¬ W m 488 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b16 (t := 0) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c449 : W m 488 1 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b12 (t := 0) (rises (r := 488) (i := 4) (b := 3) (by decide) (by decide) bitZero a0) a1

theorem c450 : E m 1 3 4 → W m 488 2 3 → ¬ W m 488 1 4 → False :=
  fun a0 a1 a2 => G1 488 1 3 4 lt34 lt49 a0 a1 a2

theorem c451 : W m 488 1 3 → ¬ W m 488 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b16 (t := 1) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c452 : W m 488 2 3 → ¬ W m 488 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b16 (t := 2) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c453 : W m 488 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b16 (t := 3) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 (f27 h)) a1

theorem c454 : E m 0 2 4 → W m 461 1 2 → False :=
  fun a0 a1 => G1 461 0 2 4 lt24 lt49 a0 a1 bitZero

theorem c455 : E m 0 3 5 → W m 461 1 3 → False :=
  fun a0 a1 => G1 461 0 3 5 lt35 lt59 a0 a1 bitZero

theorem c456 : E m 1 2 3 → W m 461 2 3 → ¬ W m 461 1 2 → ¬ W m 461 1 3 → False :=
  fun a0 a1 a2 a3 => G5 461 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c457 : E m 2 3 5 → W m 461 3 3 → ¬ W m 461 2 3 → False :=
  fun a0 a1 a2 => G0 461 2 3 5 lt35 lt59 a0 a1 a2

theorem c458 : E m 3 3 4 → ¬ W m 461 3 3 → False :=
  fun a0 a1 => G0 461 3 3 4 lt34 lt49 a0 (f28 h) a1

theorem c459 : E m 0 1 3 → ¬ W m 198 1 3 → False :=
  fun a0 a1 => G3 198 0 1 3 lt13 lt39 a0 a1 rfl

theorem c460 : E m 0 1 5 → ¬ W m 198 1 5 → False :=
  fun a0 a1 => G3 198 0 1 5 lt15 lt59 a0 a1 rfl

theorem c461 : E m 0 2 3 → ¬ W m 198 1 3 → False :=
  fun a0 a1 => G3 198 0 2 3 lt23 lt39 a0 a1 rfl

theorem c462 : E m 0 2 5 → ¬ W m 198 1 5 → False :=
  fun a0 a1 => G3 198 0 2 5 lt25 lt59 a0 a1 rfl

theorem c463 : E m 1 3 5 → ¬ W m 198 2 3 → W m 198 1 3 → W m 198 1 5 → False :=
  fun a0 a1 a2 a3 => G2 198 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c464 : E m 2 2 3 → ¬ W m 198 3 3 → W m 198 2 3 → False :=
  fun a0 a1 a2 => G4 198 2 2 3 lt23 lt39 a0 a1 a2

theorem c465 : W m 198 2 3 → ¬ W m 198 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → ¬ E m 2 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b18 (t := 2) (drops (r := 198) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c466 : E m 3 3 4 → W m 198 3 3 → False :=
  fun a0 a1 => G3 198 3 3 4 lt34 lt49 a0 (f29 h) a1

theorem c467 : E m 0 0 1 → ¬ W m 453 1 1 → False :=
  fun a0 a1 => G3 453 0 0 1 lt01 lt19 a0 a1 rfl

theorem c468 : ¬ W m 453 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → False :=
  fun a0 a1 a2 a3 => b22 (t := 0) (drops (r := 453) (i := 2) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c469 : E m 1 1 2 → ¬ W m 453 2 1 → W m 453 1 1 → W m 453 1 2 → False :=
  fun a0 a1 a2 a3 => G2 453 1 1 2 lt12 lt29 a0 a1 a2 a3

theorem c470 : E m 2 1 3 → ¬ W m 453 3 3 → W m 453 2 1 → False :=
  fun a0 a1 a2 => G3 453 2 1 3 lt13 lt39 a0 a1 a2

theorem c471 : W m 453 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b9 (t := 3) (drops (r := 453) (i := 3) (b := 5) (by decide) (by decide) a0 (f30 h)) a1 a2

theorem c472 : E m 0 2 3 → ¬ W m 68 1 3 → False :=
  fun a0 a1 => G3 68 0 2 3 lt23 lt39 a0 a1 rfl

theorem c473 : E m 0 2 4 → ¬ W m 68 1 4 → False :=
  fun a0 a1 => G3 68 0 2 4 lt24 lt49 a0 a1 rfl

theorem c474 : E m 1 3 4 → ¬ W m 68 2 4 → W m 68 1 3 → False :=
  fun a0 a1 a2 => G3 68 1 3 4 lt34 lt49 a0 a1 a2

theorem c475 : E m 1 3 4 → ¬ W m 68 2 4 → W m 68 1 4 → False :=
  fun a0 a1 a2 => G4 68 1 3 4 lt34 lt49 a0 a1 a2

theorem c476 : W m 68 1 3 → ¬ W m 68 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → ¬ E m 1 3 7 → ¬ E m 1 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b18 (t := 1) (drops (r := 68) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c477 : W m 68 1 4 → ¬ W m 68 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b19 (t := 1) (drops (r := 68) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c478 : E m 2 2 4 → ¬ W m 68 3 4 → W m 68 2 4 → False :=
  fun a0 a1 a2 => G4 68 2 2 4 lt24 lt49 a0 a1 a2

theorem c479 : E m 2 3 5 → ¬ W m 68 3 5 → W m 68 2 3 → False :=
  fun a0 a1 a2 => G3 68 2 3 5 lt35 lt59 a0 a1 a2

theorem c480 : E m 2 4 5 → ¬ W m 68 3 5 → W m 68 2 4 → False :=
  fun a0 a1 a2 => G3 68 2 4 5 lt45 lt59 a0 a1 a2

theorem c481 : E m 3 4 5 → W m 68 3 4 → False :=
  fun a0 a1 => G3 68 3 4 5 lt45 lt59 a0 (f31 h) a1

theorem c482 : E m 3 5 6 → W m 68 3 5 → False :=
  fun a0 a1 => G3 68 3 5 6 lt56 lt69 a0 (f32 h) a1

theorem c483 : E m 0 3 4 → W m 493 1 3 → False :=
  fun a0 a1 => G1 493 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c484 : W m 493 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b1 (t := 0) (rises (r := 493) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c485 : E m 1 1 3 → W m 493 2 3 → ¬ W m 493 1 1 → ¬ W m 493 1 3 → False :=
  fun a0 a1 a2 a3 => G5 493 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c486 : ¬ W m 493 2 3 → W m 493 3 3 → ¬ E m 2 0 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b2 (t := 2) (rises (r := 493) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c487 : E m 3 2 3 → ¬ W m 493 3 3 → False :=
  fun a0 a1 => G1 493 3 2 3 lt23 lt39 a0 (f33 h) a1

theorem c488 : E m 0 1 4 → ¬ W m 454 1 4 → False :=
  fun a0 a1 => G3 454 0 1 4 lt14 lt49 a0 a1 rfl

theorem c489 : E m 0 2 4 → W m 454 1 2 → False :=
  fun a0 a1 => G1 454 0 2 4 lt24 lt49 a0 a1 bitZero

theorem c490 : E m 0 2 4 → ¬ W m 454 1 4 → False :=
  fun a0 a1 => G3 454 0 2 4 lt24 lt49 a0 a1 rfl

theorem c491 : E m 0 3 5 → W m 454 1 3 → False :=
  fun a0 a1 => G0 454 0 3 5 lt35 lt59 a0 a1 bitZero

theorem c492 : E m 0 3 5 → W m 454 1 5 → False :=
  fun a0 a1 => G5 454 0 3 5 lt35 lt59 a0 a1 bitZero bitZero

theorem c493 : ¬ W m 454 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 5 → False :=
  fun a0 a1 a2 a3 a4 => b27 (t := 0) (drops (r := 454) (i := 1) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c494 : ¬ W m 454 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → False :=
  fun a0 a1 a2 a3 => b22 (t := 0) (drops (r := 454) (i := 2) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c495 : E m 1 1 3 → ¬ W m 454 2 3 → W m 454 1 1 → False :=
  fun a0 a1 a2 => G3 454 1 1 3 lt13 lt39 a0 a1 a2

theorem c496 : E m 1 2 3 → W m 454 2 3 → ¬ W m 454 1 2 → ¬ W m 454 1 3 → False :=
  fun a0 a1 a2 a3 => G5 454 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c497 : E m 1 3 4 → ¬ W m 454 2 4 → W m 454 1 4 → False :=
  fun a0 a1 a2 => G4 454 1 3 4 lt34 lt49 a0 a1 a2

theorem c498 : E m 1 4 5 → W m 454 2 4 → ¬ W m 454 1 5 → False :=
  fun a0 a1 a2 => G1 454 1 4 5 lt45 lt59 a0 a1 a2

theorem c499 : W m 454 1 1 → ¬ W m 454 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → ¬ E m 1 1 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b27 (t := 1) (drops (r := 454) (i := 1) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c500 : W m 454 1 2 → ¬ W m 454 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b22 (t := 1) (drops (r := 454) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c501 : W m 454 1 4 → ¬ W m 454 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b10 (t := 1) (drops (r := 454) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c502 : E m 2 1 2 → ¬ W m 454 3 2 → W m 454 2 1 → False :=
  fun a0 a1 a2 => G3 454 2 1 2 lt12 lt29 a0 a1 a2

theorem c503 : E m 2 1 3 → ¬ W m 454 3 3 → W m 454 2 1 → False :=
  fun a0 a1 a2 => G3 454 2 1 3 lt13 lt39 a0 a1 a2

theorem c504 : E m 2 2 4 → ¬ W m 454 3 2 → W m 454 2 2 → W m 454 2 4 → False :=
  fun a0 a1 a2 a3 => G2 454 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c505 : E m 2 3 4 → ¬ W m 454 3 3 → W m 454 2 3 → W m 454 2 4 → False :=
  fun a0 a1 a2 a3 => G2 454 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c506 : E m 2 3 4 → W m 454 3 4 → ¬ W m 454 2 3 → ¬ W m 454 2 4 → False :=
  fun a0 a1 a2 a3 => G5 454 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c507 : E m 3 2 3 → W m 454 3 2 → False :=
  fun a0 a1 => G3 454 3 2 3 lt23 lt39 a0 (f34 h) a1

theorem c508 : W m 454 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b9 (t := 3) (drops (r := 454) (i := 3) (b := 5) (by decide) (by decide) a0 (f34 h)) a1 a2

theorem c509 : ¬ W m 454 3 4 → ¬ E m 3 1 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 a3 => b7 (t := 3) (rises (r := 454) (i := 4) (b := 1) (by decide) (by decide) a0 (f35 h)) a1 a2 a3

theorem c510 : E m 0 1 4 → ¬ W m 230 1 4 → False :=
  fun a0 a1 => G3 230 0 1 4 lt14 lt49 a0 a1 rfl

theorem c511 : E m 0 2 3 → ¬ W m 230 1 3 → False :=
  fun a0 a1 => G3 230 0 2 3 lt23 lt39 a0 a1 rfl

theorem c512 : E m 0 2 5 → ¬ W m 230 1 2 → False :=
  fun a0 a1 => G2 230 0 2 5 lt25 lt59 a0 a1 rfl rfl

theorem c513 : E m 0 3 4 → W m 230 1 4 → False :=
  fun a0 a1 => G5 230 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c514 : E m 0 5 6 → ¬ W m 230 1 5 → False :=
  fun a0 a1 => G2 230 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c515 : ¬ W m 230 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 5 → ¬ E m 0 1 6 → ¬ E m 0 1 7 → ¬ E m 0 1 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b28 (t := 0) (drops (r := 230) (i := 1) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5 a6 a7

theorem c516 : E m 1 1 2 → ¬ W m 230 2 1 → W m 230 1 1 → W m 230 1 2 → False :=
  fun a0 a1 a2 a3 => G2 230 1 1 2 lt12 lt29 a0 a1 a2 a3

theorem c517 : E m 1 3 5 → ¬ W m 230 2 3 → W m 230 1 3 → W m 230 1 5 → False :=
  fun a0 a1 a2 a3 => G2 230 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c518 : E m 1 4 6 → W m 230 2 4 → ¬ W m 230 1 4 → False :=
  fun a0 a1 a2 => G0 230 1 4 6 lt46 lt69 a0 a1 a2

theorem c519 : W m 230 1 4 → ¬ W m 230 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b19 (t := 1) (drops (r := 230) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c520 : E m 2 1 3 → ¬ W m 230 3 3 → W m 230 2 1 → False :=
  fun a0 a1 a2 => G3 230 2 1 3 lt13 lt39 a0 a1 a2

theorem c521 : E m 2 3 4 → ¬ W m 230 3 3 → W m 230 2 3 → W m 230 2 4 → False :=
  fun a0 a1 a2 a3 => G2 230 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c522 : E m 2 4 5 → W m 230 3 4 → ¬ W m 230 2 4 → False :=
  fun a0 a1 a2 => G0 230 2 4 5 lt45 lt59 a0 a1 a2

theorem c523 : E m 3 2 3 → W m 230 3 3 → False :=
  fun a0 a1 => G4 230 3 2 3 lt23 lt39 a0 (f36 h) a1

theorem c524 : E m 3 4 5 → ¬ W m 230 3 4 → False :=
  fun a0 a1 => G0 230 3 4 5 lt45 lt59 a0 (f37 h) a1

theorem c525 : E m 0 1 2 → W m 505 1 2 → False :=
  fun a0 a1 => G5 505 0 1 2 lt12 lt29 a0 a1 bitZero bitZero

theorem c526 : W m 505 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b3 (t := 0) (rises (r := 505) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c527 : ¬ W m 505 1 2 → W m 505 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b3 (t := 1) (rises (r := 505) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c528 : ¬ W m 505 2 2 → W m 505 3 2 → ¬ E m 2 0 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 a3 => b3 (t := 2) (rises (r := 505) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c529 : ¬ W m 505 3 2 → ¬ E m 3 0 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 a2 => b3 (t := 3) (rises (r := 505) (i := 2) (b := 0) (by decide) (by decide) a0 (f38 h)) a1 a2

theorem c530 : E m 0 2 3 → ¬ W m 476 1 2 → False :=
  fun a0 a1 => G2 476 0 2 3 lt23 lt39 a0 a1 rfl rfl

theorem c531 : E m 0 2 5 → W m 476 1 2 → False :=
  fun a0 a1 => G1 476 0 2 5 lt25 lt59 a0 a1 bitZero

theorem c532 : E m 0 3 5 → W m 476 1 3 → False :=
  fun a0 a1 => G1 476 0 3 5 lt35 lt59 a0 a1 bitZero

theorem c533 : E m 0 4 5 → W m 476 1 4 → False :=
  fun a0 a1 => G1 476 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c534 : E m 0 4 5 → ¬ W m 476 1 5 → False :=
  fun a0 a1 => G3 476 0 4 5 lt45 lt59 a0 a1 rfl

theorem c535 : W m 476 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 => b23 (t := 0) (rises (r := 476) (i := 5) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c536 : E m 1 2 5 → W m 476 2 2 → ¬ W m 476 1 5 → False :=
  fun a0 a1 a2 => G1 476 1 2 5 lt25 lt59 a0 a1 a2

theorem c537 : E m 1 2 5 → ¬ W m 476 2 2 → W m 476 1 2 → W m 476 1 5 → False :=
  fun a0 a1 a2 a3 => G2 476 1 2 5 lt25 lt59 a0 a1 a2 a3

theorem c538 : E m 1 3 4 → W m 476 2 3 → ¬ W m 476 1 4 → False :=
  fun a0 a1 a2 => G1 476 1 3 4 lt34 lt49 a0 a1 a2

theorem c539 : E m 1 3 5 → W m 476 2 3 → ¬ W m 476 1 5 → False :=
  fun a0 a1 a2 => G1 476 1 3 5 lt35 lt59 a0 a1 a2

theorem c540 : E m 1 4 5 → W m 476 2 4 → ¬ W m 476 1 5 → False :=
  fun a0 a1 a2 => G1 476 1 4 5 lt45 lt59 a0 a1 a2

theorem c541 : ¬ W m 476 1 2 → W m 476 2 2 → False :=
  fun a0 a1 => b29 (t := 1) (rises (r := 476) (i := 2) (b := 2) (by decide) (by decide) a0 a1)

theorem c542 : ¬ W m 476 1 3 → W m 476 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b14 (t := 1) (rises (r := 476) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c543 : ¬ W m 476 1 5 → W m 476 2 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b23 (t := 1) (rises (r := 476) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c544 : E m 2 2 3 → ¬ W m 476 3 3 → W m 476 2 2 → False :=
  fun a0 a1 a2 => G3 476 2 2 3 lt23 lt39 a0 a1 a2

theorem c545 : E m 2 3 4 → W m 476 3 3 → ¬ W m 476 2 3 → False :=
  fun a0 a1 a2 => G0 476 2 3 4 lt34 lt49 a0 a1 a2

theorem c546 : E m 2 3 5 → W m 476 3 3 → ¬ W m 476 2 5 → False :=
  fun a0 a1 a2 => G1 476 2 3 5 lt35 lt59 a0 a1 a2

theorem c547 : E m 2 4 5 → W m 476 3 4 → ¬ W m 476 2 5 → False :=
  fun a0 a1 a2 => G1 476 2 4 5 lt45 lt59 a0 a1 a2

theorem c548 : ¬ W m 476 2 2 → W m 476 3 2 → False :=
  fun a0 a1 => b29 (t := 2) (rises (r := 476) (i := 2) (b := 2) (by decide) (by decide) a0 a1)

theorem c549 : ¬ W m 476 2 3 → W m 476 3 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b14 (t := 2) (rises (r := 476) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c550 : ¬ W m 476 2 4 → W m 476 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b15 (t := 2) (rises (r := 476) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c551 : E m 3 2 3 → ¬ W m 476 3 2 → ¬ W m 476 3 3 → False :=
  fun a0 a1 a2 => G5 476 3 2 3 lt23 lt39 a0 (f39 h) a1 a2

theorem c552 : E m 3 3 4 → ¬ W m 476 3 3 → False :=
  fun a0 a1 => G0 476 3 3 4 lt34 lt49 a0 (f39 h) a1

theorem c553 : E m 3 3 4 → ¬ W m 476 3 4 → False :=
  fun a0 a1 => G1 476 3 3 4 lt34 lt49 a0 (f39 h) a1

theorem c554 : E m 3 3 5 → ¬ W m 476 3 3 → False :=
  fun a0 a1 => G0 476 3 3 5 lt35 lt59 a0 (f39 h) a1

theorem c555 : ¬ W m 476 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b14 (t := 3) (rises (r := 476) (i := 3) (b := 2) (by decide) (by decide) a0 (f39 h)) a1

theorem c556 : E m 0 2 3 → ¬ W m 164 1 3 → False :=
  fun a0 a1 => G3 164 0 2 3 lt23 lt39 a0 a1 rfl

theorem c557 : E m 0 2 4 → ¬ W m 164 1 4 → False :=
  fun a0 a1 => G3 164 0 2 4 lt24 lt49 a0 a1 rfl

theorem c558 : E m 0 2 5 → ¬ W m 164 1 2 → False :=
  fun a0 a1 => G2 164 0 2 5 lt25 lt59 a0 a1 rfl rfl

theorem c559 : E m 0 3 5 → ¬ W m 164 1 5 → False :=
  fun a0 a1 => G4 164 0 3 5 lt35 lt59 a0 a1 rfl

theorem c560 : E m 0 4 5 → ¬ W m 164 1 5 → False :=
  fun a0 a1 => G4 164 0 4 5 lt45 lt59 a0 a1 rfl

theorem c561 : E m 0 5 7 → ¬ W m 164 1 5 → False :=
  fun a0 a1 => G2 164 0 5 7 lt57 lt79 a0 a1 rfl rfl

theorem c562 : ¬ W m 164 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → ¬ E m 0 5 8 → False :=
  fun a0 a1 a2 a3 => b30 (t := 0) (drops (r := 164) (i := 5) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c563 : E m 1 2 3 → ¬ W m 164 2 3 → W m 164 1 2 → False :=
  fun a0 a1 a2 => G3 164 1 2 3 lt23 lt39 a0 a1 a2

theorem c564 : E m 1 2 4 → ¬ W m 164 2 4 → W m 164 1 2 → False :=
  fun a0 a1 a2 => G3 164 1 2 4 lt24 lt49 a0 a1 a2

theorem c565 : E m 1 3 5 → ¬ W m 164 2 3 → W m 164 1 3 → W m 164 1 5 → False :=
  fun a0 a1 a2 a3 => G2 164 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c566 : E m 1 4 5 → ¬ W m 164 2 4 → W m 164 1 4 → W m 164 1 5 → False :=
  fun a0 a1 a2 a3 => G2 164 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c567 : E m 2 2 3 → ¬ W m 164 3 3 → W m 164 2 3 → False :=
  fun a0 a1 a2 => G4 164 2 2 3 lt23 lt39 a0 a1 a2

theorem c568 : E m 2 3 4 → ¬ W m 164 3 4 → W m 164 2 3 → False :=
  fun a0 a1 a2 => G3 164 2 3 4 lt34 lt49 a0 a1 a2

theorem c569 : E m 2 3 4 → ¬ W m 164 3 4 → W m 164 2 4 → False :=
  fun a0 a1 a2 => G4 164 2 3 4 lt34 lt49 a0 a1 a2

theorem c570 : W m 164 2 3 → ¬ W m 164 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → ¬ E m 2 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b18 (t := 2) (drops (r := 164) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c571 : E m 3 3 4 → W m 164 3 3 → False :=
  fun a0 a1 => G3 164 3 3 4 lt34 lt49 a0 (f40 h) a1

theorem c572 : E m 3 4 5 → W m 164 3 4 → False :=
  fun a0 a1 => G3 164 3 4 5 lt45 lt59 a0 (f41 h) a1

theorem c573 : ¬ W m 500 1 2 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b31 (t := 0) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) rfl a0) a1

theorem c574 : W m 500 1 2 → ¬ W m 500 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b31 (t := 1) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c575 : W m 500 2 2 → ¬ W m 500 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b31 (t := 2) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c576 : W m 500 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b31 (t := 3) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 (f42 h)) a1

theorem c577 : E m 0 2 3 → W m 502 1 2 → False :=
  fun a0 a1 => G1 502 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c578 : W m 502 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b6 (t := 0) (rises (r := 502) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c579 : E m 1 2 3 → W m 502 2 2 → ¬ W m 502 1 3 → False :=
  fun a0 a1 a2 => G1 502 1 2 3 lt23 lt39 a0 a1 a2

theorem c580 : ¬ W m 502 1 2 → W m 502 2 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b8 (t := 1) (rises (r := 502) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c581 : ¬ W m 502 1 3 → W m 502 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b6 (t := 1) (rises (r := 502) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c582 : E m 2 2 3 → W m 502 3 2 → ¬ W m 502 2 3 → False :=
  fun a0 a1 a2 => G1 502 2 2 3 lt23 lt39 a0 a1 a2

theorem c583 : ¬ W m 502 2 2 → W m 502 3 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b8 (t := 2) (rises (r := 502) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c584 : ¬ W m 502 2 3 → W m 502 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b6 (t := 2) (rises (r := 502) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c585 : E m 3 2 3 → ¬ W m 502 3 2 → False :=
  fun a0 a1 => G0 502 3 2 3 lt23 lt39 a0 (f43 h) a1

theorem c586 : E m 3 2 3 → ¬ W m 502 3 3 → False :=
  fun a0 a1 => G1 502 3 2 3 lt23 lt39 a0 (f43 h) a1

theorem c587 : ¬ W m 502 3 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b8 (t := 3) (rises (r := 502) (i := 2) (b := 1) (by decide) (by decide) a0 (f43 h)) a1

theorem c588 : E m 0 0 3 → ¬ W m 325 1 3 → False :=
  fun a0 a1 => G3 325 0 0 3 lt03 lt39 a0 a1 rfl

theorem c589 : E m 0 2 6 → ¬ W m 325 1 2 → False :=
  fun a0 a1 => G2 325 0 2 6 lt26 lt69 a0 a1 rfl rfl

theorem c590 : E m 1 2 3 → ¬ W m 325 2 2 → W m 325 1 2 → W m 325 1 3 → False :=
  fun a0 a1 a2 a3 => G2 325 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c591 : E m 2 2 4 → ¬ W m 325 3 4 → W m 325 2 2 → False :=
  fun a0 a1 a2 => G3 325 2 2 4 lt24 lt49 a0 a1 a2

theorem c592 : E m 3 3 4 → W m 325 3 4 → False :=
  fun a0 a1 => G4 325 3 3 4 lt34 lt49 a0 (f44 h) a1

theorem c593 : E m 0 2 5 → W m 470 1 2 → False :=
  fun a0 a1 => G1 470 0 2 5 lt25 lt59 a0 a1 bitZero

theorem c594 : E m 0 3 4 → W m 470 1 3 → False :=
  fun a0 a1 => G0 470 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c595 : E m 0 3 4 → ¬ W m 470 1 4 → False :=
  fun a0 a1 => G4 470 0 3 4 lt34 lt49 a0 a1 rfl

theorem c596 : E m 0 3 5 → W m 470 1 3 → False :=
  fun a0 a1 => G0 470 0 3 5 lt35 lt59 a0 a1 bitZero

theorem c597 : E m 0 3 5 → W m 470 1 5 → False :=
  fun a0 a1 => G5 470 0 3 5 lt35 lt59 a0 a1 bitZero bitZero

theorem c598 : ¬ W m 470 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 5 → False :=
  fun a0 a1 a2 a3 a4 => b27 (t := 0) (drops (r := 470) (i := 1) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c599 : W m 470 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b6 (t := 0) (rises (r := 470) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c600 : W m 470 1 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b32 (t := 0) (rises (r := 470) (i := 5) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c601 : E m 1 1 4 → ¬ W m 470 2 1 → W m 470 1 1 → W m 470 1 4 → False :=
  fun a0 a1 a2 a3 => G2 470 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c602 : E m 1 2 3 → W m 470 2 3 → ¬ W m 470 1 2 → ¬ W m 470 1 3 → False :=
  fun a0 a1 a2 a3 => G5 470 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c603 : E m 1 2 5 → W m 470 2 2 → ¬ W m 470 1 5 → False :=
  fun a0 a1 a2 => G1 470 1 2 5 lt25 lt59 a0 a1 a2

theorem c604 : E m 1 3 4 → W m 470 2 3 → ¬ W m 470 1 3 → False :=
  fun a0 a1 a2 => G0 470 1 3 4 lt34 lt49 a0 a1 a2

theorem c605 : E m 1 3 5 → W m 470 2 3 → ¬ W m 470 1 5 → False :=
  fun a0 a1 a2 => G1 470 1 3 5 lt35 lt59 a0 a1 a2

theorem c606 : E m 1 3 5 → W m 470 2 5 → ¬ W m 470 1 3 → ¬ W m 470 1 5 → False :=
  fun a0 a1 a2 a3 => G5 470 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c607 : E m 1 4 5 → W m 470 2 4 → ¬ W m 470 1 5 → False :=
  fun a0 a1 a2 => G1 470 1 4 5 lt45 lt59 a0 a1 a2

theorem c608 : ¬ W m 470 1 5 → W m 470 2 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b32 (t := 1) (rises (r := 470) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c609 : E m 2 2 3 → W m 470 3 3 → ¬ W m 470 2 2 → ¬ W m 470 2 3 → False :=
  fun a0 a1 a2 a3 => G5 470 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c610 : E m 2 3 5 → W m 470 3 3 → ¬ W m 470 2 3 → False :=
  fun a0 a1 a2 => G0 470 2 3 5 lt35 lt59 a0 a1 a2

theorem c611 : E m 2 4 5 → W m 470 3 4 → ¬ W m 470 2 4 → False :=
  fun a0 a1 a2 => G0 470 2 4 5 lt45 lt59 a0 a1 a2

theorem c612 : E m 2 4 5 → W m 470 3 4 → ¬ W m 470 2 5 → False :=
  fun a0 a1 a2 => G1 470 2 4 5 lt45 lt59 a0 a1 a2

theorem c613 : W m 470 2 1 → ¬ W m 470 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → ¬ E m 2 1 4 → ¬ E m 2 1 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b27 (t := 2) (drops (r := 470) (i := 1) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c614 : ¬ W m 470 2 3 → W m 470 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b6 (t := 2) (rises (r := 470) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c615 : ¬ W m 470 2 4 → W m 470 3 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b7 (t := 2) (rises (r := 470) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c616 : E m 3 1 2 → W m 470 3 1 → False :=
  fun a0 a1 => G3 470 3 1 2 lt12 lt29 a0 (f45 h) a1

theorem c617 : E m 3 3 4 → ¬ W m 470 3 3 → False :=
  fun a0 a1 => G0 470 3 3 4 lt34 lt49 a0 (f46 h) a1

theorem c618 : E m 3 3 4 → ¬ W m 470 3 4 → False :=
  fun a0 a1 => G1 470 3 3 4 lt34 lt49 a0 (f46 h) a1

theorem c619 : E m 0 2 3 → ¬ W m 420 1 3 → False :=
  fun a0 a1 => G3 420 0 2 3 lt23 lt39 a0 a1 rfl

theorem c620 : E m 0 2 4 → ¬ W m 420 1 4 → False :=
  fun a0 a1 => G3 420 0 2 4 lt24 lt49 a0 a1 rfl

theorem c621 : E m 0 3 5 → ¬ W m 420 1 5 → False :=
  fun a0 a1 => G4 420 0 3 5 lt35 lt59 a0 a1 rfl

theorem c622 : E m 0 4 5 → ¬ W m 420 1 5 → False :=
  fun a0 a1 => G4 420 0 4 5 lt45 lt59 a0 a1 rfl

theorem c623 : E m 1 3 5 → ¬ W m 420 2 3 → W m 420 1 3 → W m 420 1 5 → False :=
  fun a0 a1 a2 a3 => G2 420 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c624 : E m 1 4 5 → ¬ W m 420 2 4 → W m 420 1 4 → W m 420 1 5 → False :=
  fun a0 a1 a2 a3 => G2 420 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c625 : E m 2 3 4 → ¬ W m 420 3 4 → W m 420 2 3 → False :=
  fun a0 a1 a2 => G3 420 2 3 4 lt34 lt49 a0 a1 a2

theorem c626 : W m 420 2 4 → ¬ W m 420 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b21 (t := 2) (drops (r := 420) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c627 : E m 3 3 4 → W m 420 3 4 → False :=
  fun a0 a1 => G4 420 3 3 4 lt34 lt49 a0 (f47 h) a1

theorem c628 : W m 420 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b21 (t := 3) (drops (r := 420) (i := 4) (b := 6) (by decide) (by decide) a0 (f47 h)) a1 a2

theorem c629 : E m 0 3 4 → W m 495 1 3 → False :=
  fun a0 a1 => G1 495 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c630 : W m 495 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 0) (rises (r := 495) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c631 : E m 1 2 4 → W m 495 2 2 → ¬ W m 495 1 4 → False :=
  fun a0 a1 a2 => G1 495 1 2 4 lt24 lt49 a0 a1 a2

theorem c632 : E m 1 3 4 → W m 495 2 3 → ¬ W m 495 1 4 → False :=
  fun a0 a1 a2 => G1 495 1 3 4 lt34 lt49 a0 a1 a2

theorem c633 : ¬ W m 495 1 3 → W m 495 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b2 (t := 1) (rises (r := 495) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c634 : E m 2 2 3 → W m 495 3 2 → ¬ W m 495 2 2 → False :=
  fun a0 a1 a2 => G0 495 2 2 3 lt23 lt39 a0 a1 a2

theorem c635 : E m 2 2 3 → W m 495 3 2 → ¬ W m 495 2 3 → False :=
  fun a0 a1 a2 => G1 495 2 2 3 lt23 lt39 a0 a1 a2

theorem c636 : E m 3 1 2 → ¬ W m 495 3 2 → False :=
  fun a0 a1 => G1 495 3 1 2 lt12 lt29 a0 (f48 h) a1

theorem c637 : E m 0 1 5 → W m 455 1 1 → False :=
  fun a0 a1 => G1 455 0 1 5 lt15 lt59 a0 a1 bitZero

theorem c638 : E m 0 2 4 → W m 455 1 2 → False :=
  fun a0 a1 => G1 455 0 2 4 lt24 lt49 a0 a1 bitZero

theorem c639 : E m 0 2 5 → W m 455 1 2 → False :=
  fun a0 a1 => G1 455 0 2 5 lt25 lt59 a0 a1 bitZero

theorem c640 : E m 0 3 4 → W m 455 1 3 → False :=
  fun a0 a1 => G0 455 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c641 : E m 0 3 4 → W m 455 1 4 → False :=
  fun a0 a1 => G5 455 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c642 : E m 0 3 5 → W m 455 1 5 → False :=
  fun a0 a1 => G5 455 0 3 5 lt35 lt59 a0 a1 bitZero bitZero

theorem c643 : E m 1 1 4 → W m 455 2 1 → ¬ W m 455 1 4 → False :=
  fun a0 a1 a2 => G1 455 1 1 4 lt14 lt49 a0 a1 a2

theorem c644 : E m 1 1 4 → W m 455 2 4 → ¬ W m 455 1 1 → ¬ W m 455 1 4 → False :=
  fun a0 a1 a2 a3 => G5 455 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c645 : E m 1 2 3 → W m 455 2 2 → ¬ W m 455 1 3 → False :=
  fun a0 a1 a2 => G1 455 1 2 3 lt23 lt39 a0 a1 a2

theorem c646 : E m 1 2 3 → W m 455 2 3 → ¬ W m 455 1 2 → ¬ W m 455 1 3 → False :=
  fun a0 a1 a2 a3 => G5 455 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c647 : E m 1 2 5 → W m 455 2 5 → ¬ W m 455 1 2 → ¬ W m 455 1 5 → False :=
  fun a0 a1 a2 a3 => G5 455 1 2 5 lt25 lt59 a0 a1 a2 a3

theorem c648 : E m 1 4 5 → W m 455 2 4 → ¬ W m 455 1 4 → False :=
  fun a0 a1 a2 => G0 455 1 4 5 lt45 lt59 a0 a1 a2

theorem c649 : E m 2 1 3 → W m 455 3 3 → ¬ W m 455 2 1 → ¬ W m 455 2 3 → False :=
  fun a0 a1 a2 a3 => G5 455 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c650 : E m 2 2 4 → W m 455 3 4 → ¬ W m 455 2 2 → ¬ W m 455 2 4 → False :=
  fun a0 a1 a2 a3 => G5 455 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c651 : E m 2 3 4 → W m 455 3 3 → ¬ W m 455 2 4 → False :=
  fun a0 a1 a2 => G1 455 2 3 4 lt34 lt49 a0 a1 a2

theorem c652 : E m 2 4 5 → W m 455 3 4 → ¬ W m 455 2 4 → False :=
  fun a0 a1 a2 => G0 455 2 4 5 lt45 lt59 a0 a1 a2

theorem c653 : E m 2 4 5 → W m 455 3 4 → ¬ W m 455 2 5 → False :=
  fun a0 a1 a2 => G1 455 2 4 5 lt45 lt59 a0 a1 a2

theorem c654 : E m 3 3 4 → ¬ W m 455 3 3 → False :=
  fun a0 a1 => G0 455 3 3 4 lt34 lt49 a0 (f49 h) a1

theorem c655 : E m 3 3 4 → ¬ W m 455 3 4 → False :=
  fun a0 a1 => G1 455 3 3 4 lt34 lt49 a0 (f49 h) a1

theorem c656 : E m 0 1 5 → W m 465 1 5 → False :=
  fun a0 a1 => G5 465 0 1 5 lt15 lt59 a0 a1 bitZero bitZero

theorem c657 : E m 0 2 3 → W m 465 1 2 → False :=
  fun a0 a1 => G0 465 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c658 : E m 0 2 3 → W m 465 1 3 → False :=
  fun a0 a1 => G5 465 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c659 : E m 0 4 5 → W m 465 1 4 → False :=
  fun a0 a1 => G1 465 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c660 : W m 465 1 5 → ¬ E m 0 0 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b33 (t := 0) (rises (r := 465) (i := 5) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c661 : E m 1 2 5 → W m 465 2 5 → ¬ W m 465 1 2 → ¬ W m 465 1 5 → False :=
  fun a0 a1 a2 a3 => G5 465 1 2 5 lt25 lt59 a0 a1 a2 a3

theorem c662 : E m 1 3 4 → W m 465 2 3 → ¬ W m 465 1 3 → False :=
  fun a0 a1 a2 => G0 465 1 3 4 lt34 lt49 a0 a1 a2

theorem c663 : E m 1 3 4 → W m 465 2 4 → ¬ W m 465 1 3 → ¬ W m 465 1 4 → False :=
  fun a0 a1 a2 a3 => G5 465 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c664 : E m 2 3 5 → W m 465 3 5 → ¬ W m 465 2 3 → ¬ W m 465 2 5 → False :=
  fun a0 a1 a2 a3 => G5 465 2 3 5 lt35 lt59 a0 a1 a2 a3

theorem c665 : ¬ W m 465 2 4 → W m 465 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b4 (t := 2) (rises (r := 465) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c666 : E m 3 4 5 → ¬ W m 465 3 4 → False :=
  fun a0 a1 => G0 465 3 4 5 lt45 lt59 a0 (f50 h) a1

theorem c667 : E m 3 4 5 → ¬ W m 465 3 5 → False :=
  fun a0 a1 => G1 465 3 4 5 lt45 lt59 a0 (f50 h) a1

theorem c668 : E m 0 2 3 → W m 503 1 2 → False :=
  fun a0 a1 => G1 503 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c669 : W m 503 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b2 (t := 0) (rises (r := 503) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c670 : E m 1 2 3 → W m 503 2 2 → ¬ W m 503 1 3 → False :=
  fun a0 a1 a2 => G1 503 1 2 3 lt23 lt39 a0 a1 a2

theorem c671 : ¬ W m 503 1 2 → W m 503 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b3 (t := 1) (rises (r := 503) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c672 : ¬ W m 503 1 3 → W m 503 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b2 (t := 1) (rises (r := 503) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c673 : E m 2 2 3 → W m 503 3 2 → ¬ W m 503 2 2 → False :=
  fun a0 a1 a2 => G0 503 2 2 3 lt23 lt39 a0 a1 a2

theorem c674 : E m 2 2 3 → W m 503 3 2 → ¬ W m 503 2 3 → False :=
  fun a0 a1 a2 => G1 503 2 2 3 lt23 lt39 a0 a1 a2

theorem c675 : ¬ W m 503 2 2 → W m 503 3 2 → ¬ E m 2 0 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 a3 => b3 (t := 2) (rises (r := 503) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c676 : E m 3 1 2 → ¬ W m 503 3 2 → False :=
  fun a0 a1 => G1 503 3 1 2 lt12 lt29 a0 (f51 h) a1

theorem c677 : E m 0 1 2 → W m 485 1 1 → False :=
  fun a0 a1 => G0 485 0 1 2 lt12 lt29 a0 a1 bitZero

theorem c678 : E m 0 1 3 → W m 485 1 3 → False :=
  fun a0 a1 => G5 485 0 1 3 lt13 lt39 a0 a1 bitZero bitZero

theorem c679 : E m 0 1 4 → W m 485 1 4 → False :=
  fun a0 a1 => G5 485 0 1 4 lt14 lt49 a0 a1 bitZero bitZero

theorem c680 : E m 0 3 4 → W m 485 1 3 → False :=
  fun a0 a1 => G0 485 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c681 : E m 0 3 4 → W m 485 1 4 → False :=
  fun a0 a1 => G5 485 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c682 : W m 485 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b1 (t := 0) (rises (r := 485) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c683 : W m 485 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b2 (t := 0) (rises (r := 485) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c684 : W m 485 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 0) (rises (r := 485) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c685 : E m 1 1 3 → W m 485 2 3 → ¬ W m 485 1 1 → ¬ W m 485 1 3 → False :=
  fun a0 a1 a2 a3 => G5 485 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c686 : E m 1 1 4 → W m 485 2 4 → ¬ W m 485 1 1 → ¬ W m 485 1 4 → False :=
  fun a0 a1 a2 a3 => G5 485 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c687 : E m 1 2 4 → W m 485 2 2 → ¬ W m 485 1 4 → False :=
  fun a0 a1 a2 => G1 485 1 2 4 lt24 lt49 a0 a1 a2

theorem c688 : E m 1 3 4 → W m 485 2 4 → ¬ W m 485 1 3 → ¬ W m 485 1 4 → False :=
  fun a0 a1 a2 a3 => G5 485 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c689 : E m 2 2 3 → W m 485 3 3 → ¬ W m 485 2 2 → ¬ W m 485 2 3 → False :=
  fun a0 a1 a2 a3 => G5 485 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c690 : ¬ W m 485 2 4 → W m 485 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b4 (t := 2) (rises (r := 485) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c691 : E m 3 3 4 → ¬ W m 485 3 3 → False :=
  fun a0 a1 => G0 485 3 3 4 lt34 lt49 a0 (f52 h) a1

theorem c692 : E m 3 3 4 → ¬ W m 485 3 4 → False :=
  fun a0 a1 => G1 485 3 3 4 lt34 lt49 a0 (f52 h) a1

theorem c693 : E m 0 1 3 → W m 469 1 3 → False :=
  fun a0 a1 => G5 469 0 1 3 lt13 lt39 a0 a1 bitZero bitZero

theorem c694 : W m 469 1 5 → ¬ E m 0 0 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b33 (t := 0) (rises (r := 469) (i := 5) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c695 : E m 1 3 5 → W m 469 2 5 → ¬ W m 469 1 3 → ¬ W m 469 1 5 → False :=
  fun a0 a1 a2 a3 => G5 469 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c696 : E m 2 4 5 → W m 469 3 4 → ¬ W m 469 2 5 → False :=
  fun a0 a1 a2 => G1 469 2 4 5 lt45 lt59 a0 a1 a2

theorem c697 : E m 3 3 4 → ¬ W m 469 3 4 → False :=
  fun a0 a1 => G1 469 3 3 4 lt34 lt49 a0 (f53 h) a1

theorem c698 : E m 0 3 4 → W m 492 1 3 → False :=
  fun a0 a1 => G1 492 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c699 : ¬ W m 492 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b13 (t := 0) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c700 : ¬ W m 492 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b16 (t := 0) (drops (r := 492) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c701 : W m 492 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b15 (t := 0) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c702 : E m 1 2 3 → ¬ W m 492 2 2 → W m 492 1 2 → W m 492 1 3 → False :=
  fun a0 a1 a2 a3 => G2 492 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c703 : E m 1 2 4 → W m 492 2 2 → ¬ W m 492 1 4 → False :=
  fun a0 a1 a2 => G1 492 1 2 4 lt24 lt49 a0 a1 a2

theorem c704 : E m 1 3 4 → W m 492 2 3 → ¬ W m 492 1 3 → False :=
  fun a0 a1 a2 => G0 492 1 3 4 lt34 lt49 a0 a1 a2

theorem c705 : E m 1 3 4 → W m 492 2 3 → ¬ W m 492 1 4 → False :=
  fun a0 a1 a2 => G1 492 1 3 4 lt34 lt49 a0 a1 a2

theorem c706 : E m 1 3 4 → ¬ W m 492 2 4 → W m 492 1 3 → False :=
  fun a0 a1 a2 => G3 492 1 3 4 lt34 lt49 a0 a1 a2

theorem c707 : W m 492 1 2 → ¬ W m 492 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b13 (t := 1) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c708 : W m 492 1 3 → ¬ W m 492 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b16 (t := 1) (drops (r := 492) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c709 : ¬ W m 492 1 3 → W m 492 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b14 (t := 1) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c710 : ¬ W m 492 1 4 → W m 492 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b15 (t := 1) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c711 : E m 2 2 3 → ¬ W m 492 3 2 → W m 492 2 2 → W m 492 2 3 → False :=
  fun a0 a1 a2 a3 => G2 492 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c712 : E m 2 3 4 → W m 492 3 3 → ¬ W m 492 2 4 → False :=
  fun a0 a1 a2 => G1 492 2 3 4 lt34 lt49 a0 a1 a2

theorem c713 : W m 492 2 2 → ¬ W m 492 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b13 (t := 2) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c714 : ¬ W m 492 2 2 → W m 492 3 2 → False :=
  fun a0 a1 => b29 (t := 2) (rises (r := 492) (i := 2) (b := 2) (by decide) (by decide) a0 a1)

theorem c715 : ¬ W m 492 2 3 → W m 492 3 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b14 (t := 2) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c716 : W m 492 2 4 → ¬ W m 492 3 4 → False :=
  fun a0 a1 => b34 (t := 2) (drops (r := 492) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c717 : ¬ W m 492 2 4 → W m 492 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b15 (t := 2) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c718 : E m 3 2 3 → ¬ W m 492 3 2 → ¬ W m 492 3 3 → False :=
  fun a0 a1 a2 => G5 492 3 2 3 lt23 lt39 a0 (f54 h) a1 a2

theorem c719 : E m 3 2 4 → W m 492 3 2 → W m 492 3 4 → False :=
  fun a0 a1 a2 => G2 492 3 2 4 lt24 lt49 a0 (f55 h) a1 a2

theorem c720 : E m 3 3 4 → ¬ W m 492 3 3 → False :=
  fun a0 a1 => G0 492 3 3 4 lt34 lt49 a0 (f54 h) a1

theorem c721 : E m 3 3 4 → ¬ W m 492 3 4 → False :=
  fun a0 a1 => G1 492 3 3 4 lt34 lt49 a0 (f54 h) a1

theorem c722 : W m 492 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → False :=
  fun a0 a1 a2 => b13 (t := 3) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 (f55 h)) a1 a2

theorem c723 : ¬ W m 492 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b14 (t := 3) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 (f54 h)) a1

theorem c724 : E m 0 3 4 → W m 494 1 3 → False :=
  fun a0 a1 => G1 494 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c725 : W m 494 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b7 (t := 0) (rises (r := 494) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c726 : E m 1 2 4 → W m 494 2 2 → ¬ W m 494 1 4 → False :=
  fun a0 a1 a2 => G1 494 1 2 4 lt24 lt49 a0 a1 a2

theorem c727 : E m 1 3 4 → W m 494 2 3 → ¬ W m 494 1 4 → False :=
  fun a0 a1 a2 => G1 494 1 3 4 lt34 lt49 a0 a1 a2

theorem c728 : ¬ W m 494 1 3 → W m 494 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b6 (t := 1) (rises (r := 494) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c729 : E m 2 2 3 → W m 494 3 2 → ¬ W m 494 2 2 → False :=
  fun a0 a1 a2 => G0 494 2 2 3 lt23 lt39 a0 a1 a2

theorem c730 : E m 2 2 3 → W m 494 3 2 → ¬ W m 494 2 3 → False :=
  fun a0 a1 a2 => G1 494 2 2 3 lt23 lt39 a0 a1 a2

theorem c731 : ¬ W m 494 2 3 → W m 494 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b6 (t := 2) (rises (r := 494) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c732 : E m 3 2 3 → ¬ W m 494 3 3 → False :=
  fun a0 a1 => G1 494 3 2 3 lt23 lt39 a0 (f56 h) a1

theorem c733 : ¬ W m 494 3 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b8 (t := 3) (rises (r := 494) (i := 2) (b := 1) (by decide) (by decide) a0 (f56 h)) a1

theorem c734 : E m 0 1 5 → W m 457 1 5 → False :=
  fun a0 a1 => G5 457 0 1 5 lt15 lt59 a0 a1 bitZero bitZero

theorem c735 : E m 0 2 4 → W m 457 1 4 → False :=
  fun a0 a1 => G5 457 0 2 4 lt24 lt49 a0 a1 bitZero bitZero

theorem c736 : E m 0 3 5 → W m 457 1 3 → False :=
  fun a0 a1 => G1 457 0 3 5 lt35 lt59 a0 a1 bitZero

theorem c737 : ¬ W m 457 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → False :=
  fun a0 a1 a2 => b9 (t := 0) (drops (r := 457) (i := 3) (b := 5) (by decide) (by decide) rfl a0) a1 a2

theorem c738 : W m 457 1 5 → ¬ E m 0 0 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b33 (t := 0) (rises (r := 457) (i := 5) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c739 : E m 1 1 3 → ¬ W m 457 2 3 → W m 457 1 3 → False :=
  fun a0 a1 a2 => G4 457 1 1 3 lt13 lt39 a0 a1 a2

theorem c740 : E m 1 3 4 → W m 457 2 4 → ¬ W m 457 1 3 → ¬ W m 457 1 4 → False :=
  fun a0 a1 a2 a3 => G5 457 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c741 : E m 1 4 5 → W m 457 2 5 → ¬ W m 457 1 4 → ¬ W m 457 1 5 → False :=
  fun a0 a1 a2 a3 => G5 457 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c742 : W m 457 2 3 → ¬ W m 457 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b9 (t := 2) (drops (r := 457) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c743 : ¬ W m 457 2 4 → W m 457 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b4 (t := 2) (rises (r := 457) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c744 : ¬ W m 457 2 5 → W m 457 3 5 → ¬ E m 2 0 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b33 (t := 2) (rises (r := 457) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c745 : E m 3 4 5 → ¬ W m 457 3 4 → False :=
  fun a0 a1 => G0 457 3 4 5 lt45 lt59 a0 (f57 h) a1

theorem c746 : E m 3 4 5 → ¬ W m 457 3 5 → False :=
  fun a0 a1 => G1 457 3 4 5 lt45 lt59 a0 (f57 h) a1

theorem c747 : W m 457 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b9 (t := 3) (drops (r := 457) (i := 3) (b := 5) (by decide) (by decide) a0 (f58 h)) a1 a2

theorem c748 : E m 0 2 3 → ¬ W m 388 1 3 → False :=
  fun a0 a1 => G3 388 0 2 3 lt23 lt39 a0 a1 rfl

theorem c749 : E m 0 2 4 → ¬ W m 388 1 4 → False :=
  fun a0 a1 => G3 388 0 2 4 lt24 lt49 a0 a1 rfl

theorem c750 : ¬ W m 388 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → False :=
  fun a0 a1 a2 a3 a4 => b5 (t := 0) (drops (r := 388) (i := 2) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c751 : E m 1 2 3 → ¬ W m 388 2 3 → W m 388 1 2 → False :=
  fun a0 a1 a2 => G3 388 1 2 3 lt23 lt39 a0 a1 a2

theorem c752 : E m 1 2 4 → ¬ W m 388 2 4 → W m 388 1 2 → False :=
  fun a0 a1 a2 => G3 388 1 2 4 lt24 lt49 a0 a1 a2

theorem c753 : E m 1 3 4 → ¬ W m 388 2 4 → W m 388 1 3 → False :=
  fun a0 a1 a2 => G3 388 1 3 4 lt34 lt49 a0 a1 a2

theorem c754 : E m 1 3 4 → ¬ W m 388 2 4 → W m 388 1 4 → False :=
  fun a0 a1 a2 => G4 388 1 3 4 lt34 lt49 a0 a1 a2

theorem c755 : E m 1 4 5 → ¬ W m 388 2 5 → W m 388 1 4 → False :=
  fun a0 a1 a2 => G3 388 1 4 5 lt45 lt59 a0 a1 a2

theorem c756 : W m 388 1 3 → ¬ W m 388 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b20 (t := 1) (drops (r := 388) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c757 : W m 388 1 4 → ¬ W m 388 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b21 (t := 1) (drops (r := 388) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c758 : E m 2 3 4 → ¬ W m 388 3 4 → W m 388 2 3 → False :=
  fun a0 a1 a2 => G3 388 2 3 4 lt34 lt49 a0 a1 a2

theorem c759 : E m 2 3 4 → ¬ W m 388 3 4 → W m 388 2 4 → False :=
  fun a0 a1 a2 => G4 388 2 3 4 lt34 lt49 a0 a1 a2

theorem c760 : E m 2 3 5 → ¬ W m 388 3 5 → W m 388 2 3 → False :=
  fun a0 a1 a2 => G3 388 2 3 5 lt35 lt59 a0 a1 a2

theorem c761 : E m 2 4 5 → ¬ W m 388 3 5 → W m 388 2 4 → False :=
  fun a0 a1 a2 => G3 388 2 4 5 lt45 lt59 a0 a1 a2

theorem c762 : W m 388 2 4 → ¬ W m 388 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b21 (t := 2) (drops (r := 388) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c763 : W m 388 2 5 → ¬ W m 388 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b25 (t := 2) (drops (r := 388) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c764 : E m 3 4 5 → W m 388 3 4 → False :=
  fun a0 a1 => G3 388 3 4 5 lt45 lt59 a0 (f59 h) a1

theorem c765 : E m 3 4 5 → W m 388 3 5 → False :=
  fun a0 a1 => G4 388 3 4 5 lt45 lt59 a0 (f59 h) a1

theorem c766 : W m 388 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b25 (t := 3) (drops (r := 388) (i := 5) (b := 6) (by decide) (by decide) a0 (f59 h)) a1

theorem c767 : E m 0 3 4 → W m 456 1 3 → False :=
  fun a0 a1 => G1 456 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c768 : E m 0 3 4 → ¬ W m 456 1 4 → False :=
  fun a0 a1 => G3 456 0 3 4 lt34 lt49 a0 a1 rfl

theorem c769 : E m 0 3 5 → ¬ W m 456 1 5 → False :=
  fun a0 a1 => G3 456 0 3 5 lt35 lt59 a0 a1 rfl

theorem c770 : E m 0 4 5 → W m 456 1 4 → False :=
  fun a0 a1 => G0 456 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c771 : ¬ W m 456 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → False :=
  fun a0 a1 a2 => b9 (t := 0) (drops (r := 456) (i := 3) (b := 5) (by decide) (by decide) rfl a0) a1 a2

theorem c772 : W m 456 1 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b12 (t := 0) (rises (r := 456) (i := 4) (b := 3) (by decide) (by decide) bitZero a0) a1

theorem c773 : W m 456 1 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 => b11 (t := 0) (rises (r := 456) (i := 5) (b := 3) (by decide) (by decide) bitZero a0) a1 a2

theorem c774 : E m 1 3 4 → W m 456 2 3 → ¬ W m 456 1 4 → False :=
  fun a0 a1 a2 => G1 456 1 3 4 lt34 lt49 a0 a1 a2

theorem c775 : E m 1 3 4 → ¬ W m 456 2 4 → W m 456 1 3 → False :=
  fun a0 a1 a2 => G3 456 1 3 4 lt34 lt49 a0 a1 a2

theorem c776 : E m 1 3 4 → ¬ W m 456 2 4 → W m 456 1 4 → False :=
  fun a0 a1 a2 => G4 456 1 3 4 lt34 lt49 a0 a1 a2

theorem c777 : E m 1 3 5 → ¬ W m 456 2 5 → W m 456 1 3 → False :=
  fun a0 a1 a2 => G3 456 1 3 5 lt35 lt59 a0 a1 a2

theorem c778 : E m 1 4 5 → W m 456 2 4 → ¬ W m 456 1 4 → False :=
  fun a0 a1 a2 => G0 456 1 4 5 lt45 lt59 a0 a1 a2

theorem c779 : E m 1 4 5 → W m 456 2 4 → ¬ W m 456 1 5 → False :=
  fun a0 a1 a2 => G1 456 1 4 5 lt45 lt59 a0 a1 a2

theorem c780 : E m 1 4 5 → ¬ W m 456 2 5 → W m 456 1 4 → False :=
  fun a0 a1 a2 => G3 456 1 4 5 lt45 lt59 a0 a1 a2

theorem c781 : W m 456 1 3 → ¬ W m 456 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b9 (t := 1) (drops (r := 456) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c782 : ¬ W m 456 1 3 → W m 456 2 3 → False :=
  fun a0 a1 => b35 (t := 1) (rises (r := 456) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c783 : W m 456 1 4 → ¬ W m 456 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b10 (t := 1) (drops (r := 456) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c784 : ¬ W m 456 1 4 → W m 456 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b12 (t := 1) (rises (r := 456) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c785 : W m 456 1 5 → ¬ W m 456 2 5 → False :=
  fun a0 a1 => b36 (t := 1) (drops (r := 456) (i := 5) (b := 5) (by decide) (by decide) a0 a1)

theorem c786 : E m 2 3 4 → W m 456 3 3 → ¬ W m 456 2 4 → False :=
  fun a0 a1 a2 => G1 456 2 3 4 lt34 lt49 a0 a1 a2

theorem c787 : E m 2 3 4 → ¬ W m 456 3 4 → W m 456 2 3 → False :=
  fun a0 a1 a2 => G3 456 2 3 4 lt34 lt49 a0 a1 a2

theorem c788 : E m 2 3 4 → ¬ W m 456 3 4 → W m 456 2 4 → False :=
  fun a0 a1 a2 => G4 456 2 3 4 lt34 lt49 a0 a1 a2

theorem c789 : E m 2 4 5 → W m 456 3 4 → ¬ W m 456 2 5 → False :=
  fun a0 a1 a2 => G1 456 2 4 5 lt45 lt59 a0 a1 a2

theorem c790 : E m 2 4 5 → ¬ W m 456 3 4 → W m 456 2 4 → W m 456 2 5 → False :=
  fun a0 a1 a2 a3 => G2 456 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c791 : W m 456 2 3 → ¬ W m 456 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b9 (t := 2) (drops (r := 456) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c792 : ¬ W m 456 2 3 → W m 456 3 3 → False :=
  fun a0 a1 => b35 (t := 2) (rises (r := 456) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c793 : W m 456 2 4 → ¬ W m 456 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b10 (t := 2) (drops (r := 456) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c794 : ¬ W m 456 2 4 → W m 456 3 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b12 (t := 2) (rises (r := 456) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c795 : W m 456 2 5 → ¬ W m 456 3 5 → False :=
  fun a0 a1 => b36 (t := 2) (drops (r := 456) (i := 5) (b := 5) (by decide) (by decide) a0 a1)

theorem c796 : E m 3 3 4 → W m 456 3 3 → False :=
  fun a0 a1 => G3 456 3 3 4 lt34 lt49 a0 (f60 h) a1

theorem c797 : E m 3 3 4 → W m 456 3 4 → False :=
  fun a0 a1 => G4 456 3 3 4 lt34 lt49 a0 (f60 h) a1

theorem c798 : E m 3 3 5 → W m 456 3 3 → W m 456 3 5 → False :=
  fun a0 a1 a2 => G2 456 3 3 5 lt35 lt59 a0 (f61 h) a1 a2

theorem c799 : E m 3 3 5 → ¬ W m 456 3 3 → ¬ W m 456 3 5 → False :=
  fun a0 a1 a2 => G5 456 3 3 5 lt35 lt59 a0 (f62 h) a1 a2

theorem c800 : E m 3 4 5 → W m 456 3 4 → W m 456 3 5 → False :=
  fun a0 a1 a2 => G2 456 3 4 5 lt45 lt59 a0 (f60 h) a1 a2

theorem c801 : E m 3 4 5 → ¬ W m 456 3 4 → ¬ W m 456 3 5 → False :=
  fun a0 a1 a2 => G5 456 3 4 5 lt45 lt59 a0 (f62 h) a1 a2

theorem c802 : W m 456 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b9 (t := 3) (drops (r := 456) (i := 3) (b := 5) (by decide) (by decide) a0 (f61 h)) a1 a2

theorem c803 : W m 456 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b10 (t := 3) (drops (r := 456) (i := 4) (b := 5) (by decide) (by decide) a0 (f60 h)) a1

theorem c804 : ¬ W m 456 3 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 => b11 (t := 3) (rises (r := 456) (i := 5) (b := 3) (by decide) (by decide) a0 (f62 h)) a1 a2

theorem c805 : W m 456 3 4 → W m 456 3 5 → False :=
  by
    intro a0 a1
    have u0 := (c800 h · a0 a1)
    exact c803 h a0 u0

theorem c806 : W m 456 3 3 → W m 456 3 5 → False :=
  by
    intro a0 a1
    have u0 := (c796 h · a0)
    have u1 := (c798 h · a0 a1)
    exact c802 h a0 u0 u1

theorem c807 : W m 456 2 4 → W m 456 2 5 → ¬ W m 456 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c793 h a0 a2 ·)
    exact c790 h u0 a2 a0 a1

theorem c808 : E m 0 2 4 → E m 1 3 4 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c78 h a1 ·)
    have u1 := (c77 h a1 ·)
    have u2 := (c76 h a1 ·)
    have u3 := (c75 h a1 ·)
    have u4 := yes (c473 h a0 ·)
    have u5 := yes (c749 h a0 ·)
    have u6 := yes (c477 h u4 · u3 u2 u1 u0)
    have u7 := yes (c757 h u5 · u3 u2)
    have u8 := yes (c480 h a2 · u6)
    have u9 := yes (c761 h a2 · u7)
    have u10 := (c482 h · u8)
    exact c766 h u9 u10

theorem c809 : E m 0 3 5 → E m 2 4 5 → ¬ E m 3 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c453 h · a2)
    have u1 := (c112 h · a1)
    have u2 := (c452 h · u0 u1)
    have u3 := (c110 h · a1)
    have u4 := (c284 h · a2)
    have u5 := (c23 h · a0)
    have u6 := (c25 h · a0)
    have u7 := (c270 h · u5)
    have u8 := yes (c448 h · u6)
    have u9 := yes (c700 h · u6)
    have u10 := yes (c451 h u8 u2 ·)
    have u11 := (c63 h · u10)
    have u12 := (c70 h · u10)
    have u13 := yes (c706 h u10 · u9)
    have u14 := yes (c716 h u13 ·)
    have u15 := (c808 h · u10 a1)
    have u16 := yes (c269 h · u5 u15)
    have u17 := yes (c699 h · u5 u15)
    have u18 := (c271 h · u15 u6)
    have u19 := yes (c274 h u16 · u11 u12)
    have u20 := yes (c707 h u17 · u11 u12)
    have u21 := (c273 h u10 · u7 u18)
    have u22 := (c278 h · u4 u19)
    have u23 := (c282 h u21 · u3 u1)
    have u24 := yes (c713 h u20 · u22 u3)
    have u25 := yes (c285 h u23 · a2)
    exact c719 h u25 u24 u14

theorem c810 : W m 488 1 3 → ¬ E m 0 3 5 → ¬ W m 488 2 3 → ¬ W m 456 2 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c447 h · a0)
    have u1 := yes (c451 h a0 a2 ·)
    have u2 := yes (c771 h · u0 a1)
    exact c775 h u1 a3 u2

theorem c811 : E m 2 4 5 → ¬ W m 456 2 4 → ¬ E m 3 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c453 h · a2)
    have u1 := yes (c252 h · a2)
    have u2 := (c112 h · a0)
    have u3 := yes (c244 h a0 u1 ·)
    have u4 := (c452 h · u0 u2)
    have u5 := (c809 h · a0 a2)
    have u6 := (c810 h · u5 u4 a1)
    have u7 := yes (c448 h u6 ·)
    have u8 := (c33 h u7 ·)
    have u9 := yes (c768 h u7 ·)
    have u10 := (c237 h · u5 u8)
    have u11 := yes (c783 h u9 a1 ·)
    exact c240 h u11 u3 u10

theorem c812 : E m 0 3 4 → ¬ W m 456 2 4 → W m 472 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c19 h · a0)
    have u1 := (c22 h · a0)
    have u2 := (c25 h a0 ·)
    have u3 := (c33 h a0 ·)
    have u4 := (c175 h a0 ·)
    have u5 := (c176 h a0 ·)
    have u6 := (c201 h a0 ·)
    have u7 := yes (c768 h a0 ·)
    have u8 := yes (c573 h · u1)
    have u9 := (c578 h · u0 u1)
    have u10 := (c237 h · u2 u3)
    have u11 := yes (c783 h u7 a1 ·)
    have u12 := (c776 h · a1 u7)
    have u13 := (c66 h · u11)
    have u14 := (c69 h · u11)
    have u15 := (c71 h · u11)
    have u16 := (c240 h u11 · u10)
    have u17 := (c208 h u6 · u13 u14 u15 u12)
    have u18 := (c187 h u5 · u14 u15 u12)
    have u19 := yes (c247 h u16 a2 ·)
    have u20 := (c100 h · u19)
    have u21 := (c191 h u19 · u18)
    have u22 := (c212 h u19 · u17)
    have u23 := (c214 h · u22)
    have u24 := (c576 h · u23)
    have u25 := yes (c198 h u21 · u23)
    have u26 := (c575 h · u24 u20)
    have u27 := (c118 h · u25)
    have u28 := yes (c195 h u25 · u21)
    have u29 := yes (c574 h u8 u26 ·)
    have u30 := yes (c587 h · u27)
    have u31 := (c179 h u29 · u4)
    have u32 := (c579 h u29 · u9)
    have u33 := yes (c583 h u32 u30 ·)
    exact c188 h u33 u28 u31

theorem c813 : ¬ W m 488 2 3 → ¬ E m 0 3 4 → ¬ W m 452 2 4 → ¬ W m 456 2 4 → ¬ W m 484 3 3 → ¬ W m 452 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c448 h · a1)
    have u1 := yes (c451 h u0 a0 ·)
    have u2 := yes (c810 h u0 · a0 a3)
    have u3 := (c63 h · u1)
    have u4 := (c70 h · u1)
    have u5 := (c408 h u1 a2 ·)
    have u6 := (c23 h · u2)
    have u7 := (c40 h · u2)
    have u8 := yes (c425 h u2 ·)
    have u9 := yes (c426 h u2 ·)
    have u10 := (c398 h · u5)
    have u11 := yes (c400 h · u6 u10 u7)
    have u12 := yes (c434 h u1 · u8)
    have u13 := yes (c269 h · u6 u10)
    have u14 := (c701 h · u10 a1)
    have u15 := yes (c274 h u13 · u3 u4)
    have u16 := (c705 h u1 · u14)
    have u17 := (c278 h · a4 u15)
    have u18 := (c715 h u16 · u17)
    have u19 := yes (c723 h u18 ·)
    have u20 := (c119 h · u19)
    have u21 := (c120 h · u19)
    have u22 := (c283 h u19 ·)
    have u23 := (c443 h u19 ·)
    have u24 := yes (c529 h · u20 u21)
    have u25 := yes (c280 h u15 u22 u17 ·)
    have u26 := (c84 h · u25)
    have u27 := (c86 h · u25)
    have u28 := (c415 h u25 a5 ·)
    have u29 := (c440 h u25 u23 · u12)
    have u30 := yes (c528 h · u24 u26 u27)
    have u31 := yes (c410 h u11 u28 u3 u4 ·)
    have u32 := (c44 h · u31)
    have u33 := (c46 h · u31)
    have u34 := (c433 h u31 u29 · u9)
    have u35 := yes (c527 h · u30 u32 u33)
    have u36 := yes (c428 h u34 u6 u10 u7 ·)
    have u37 := (c525 h · u35)
    have u38 := (c9 h · u36)
    exact c526 h u35 u38 u37

theorem c814 : ¬ E m 1 2 3 → ¬ E m 1 2 4 → E m 0 3 5 → E m 2 3 4 → ¬ E m 1 3 4 → ¬ W m 452 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c20 h · a2)
    have u1 := (c23 h · a2)
    have u2 := (c578 h · u0 u1)
    have u3 := (c532 h a2 ·)
    have u4 := yes (c426 h a2 ·)
    have u5 := yes (c425 h a2 ·)
    have u6 := (c109 h · a3)
    have u7 := (c100 h · a3)
    have u8 := (c95 h · a3)
    have u9 := (c542 h u3 · a0)
    have u10 := (c545 h a3 · u9)
    have u11 := yes (c555 h u10 ·)
    have u12 := (c283 h u11 ·)
    have u13 := (c444 h u11 ·)
    have u14 := yes (c586 h u11 ·)
    have u15 := (c280 h · u12 u7 u6)
    have u16 := yes (c584 h · u14 u8 u7)
    have u17 := (c274 h · u15 a0 a1)
    have u18 := yes (c581 h u2 u16 · a0)
    have u19 := yes (c269 h u17 u1 ·)
    have u20 := (c59 h u18 ·)
    have u21 := (c60 h u18 ·)
    have u22 := yes (c398 h u19 ·)
    have u23 := yes (c424 h u19 ·)
    have u24 := yes (c438 h u5 · a4 u20 u21)
    have u25 := yes (c412 h u22 a5 ·)
    have u26 := (c441 h a3 u13 u24 ·)
    exact c437 h u25 u26 u23 u4

theorem c815 : E m 1 2 3 → E m 0 3 5 → ¬ W m 456 2 4 → ¬ E m 3 3 4 → ¬ E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c621 h a1 ·)
    have u1 := (c492 h a1 ·)
    have u2 := (c491 h a1 ·)
    have u3 := (c40 h · a1)
    have u4 := (c23 h · a1)
    have u5 := (c421 h · a4)
    have u6 := (c453 h · a3)
    have u7 := (c284 h · a3)
    have u8 := (c811 h · a2 a3)
    have u9 := (c419 h · u5 u8)
    have u10 := yes (c252 h · a3)
    have u11 := (c812 h · a2 u10)
    have u12 := yes (c813 h · u11 u9 a2 u7 u5)
    have u13 := yes (c452 h u12 u6 ·)
    have u14 := (c417 h u13 u5 ·)
    have u15 := (c113 h u13 ·)
    have u16 := (c403 h a0 u14 ·)
    have u17 := yes (c400 h u16 u4 · u3)
    have u18 := yes (c287 h u17 ·)
    have u19 := yes (c398 h u17 ·)
    have u20 := (c489 h u17 ·)
    have u21 := yes (c620 h u17 ·)
    have u22 := yes (c295 h a0 · u18)
    have u23 := yes (c412 h u19 u9 ·)
    have u24 := (c496 h a0 · u20 u2)
    have u25 := yes (c311 h u13 · u22)
    have u26 := (c498 h u23 · u1)
    have u27 := yes (c624 h u23 · u21 u0)
    have u28 := (c506 h u13 · u24 u26)
    have u29 := (c317 h · u25)
    have u30 := yes (c626 h u27 · u8 u15)
    have u31 := yes (c509 h u28 · u29 a3)
    have u32 := yes (c628 h u30 a4 ·)
    exact c131 h u31 u32

theorem c816 : E m 0 3 5 → ¬ W m 456 2 4 → ¬ E m 3 3 4 → ¬ E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c453 h · a2)
    have u1 := (c421 h · a3)
    have u2 := (c284 h · a2)
    have u3 := (c811 h · a1 a2)
    have u4 := (c419 h · u1 u3)
    have u5 := yes (c252 h · a2)
    have u6 := (c812 h · a1 u5)
    have u7 := yes (c813 h · u6 u4 a1 u2 u1)
    have u8 := yes (c452 h u7 u0 ·)
    have u9 := (c449 h · u6)
    have u10 := (c450 h · u7 u9)
    have u11 := (c23 h · a0)
    have u12 := (c40 h · a0)
    have u13 := (c815 h · a0 a1 a2 a3)
    have u14 := yes (c814 h u13 · a0 u8 u10 u4)
    have u15 := (c404 h u14 u4 ·)
    have u16 := (c405 h u14 u4 ·)
    have u17 := yes (c400 h u15 u11 · u12)
    exact c398 h u17 u16

theorem c817 : ¬ E m 0 2 3 → ¬ E m 1 2 3 → ¬ E m 1 1 3 → ¬ E m 1 0 3 → ¬ E m 2 2 3 → ¬ E m 2 1 3 → ¬ E m 2 0 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c573 h · a0)
    have u1 := yes (c574 h u0 · a1)
    have u2 := yes (c575 h u1 · a4)
    have u3 := yes (c576 h u2 ·)
    have u4 := yes (c158 h u3 ·)
    have u5 := yes (c586 h u3 ·)
    have u6 := yes (c157 h · u4 a6 a5 a4)
    have u7 := yes (c584 h · u5 a5 a4)
    have u8 := yes (c155 h · u6 a3 a2 a1)
    have u9 := yes (c581 h · u7 a2 a1)
    have u10 := (c151 h · u8)
    exact c578 h u9 u10 a0

theorem c818 : E m 3 2 3 → E m 1 2 4 → E m 1 3 5 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c45 h · a1)
    have u1 := (c89 h · a3)
    have u2 := (c95 h · a3)
    have u3 := (c100 h · a3)
    have u4 := (c54 h · a2)
    have u5 := (c59 h · a2)
    have u6 := (c64 h · a2)
    have u7 := yes (c817 h · u6 u5 u4 u3 u2 u1)
    have u8 := (c577 h u7 ·)
    have u9 := (c580 h u8 · u0)
    have u10 := yes (c422 h u7 ·)
    have u11 := yes (c432 h a1 · u10)
    have u12 := (c74 h a1 ·)
    have u13 := (c73 h a1 ·)
    have u14 := (c72 h a1 ·)
    have u15 := (c67 h · a1)
    have u16 := yes (c511 h u7 ·)
    have u17 := yes (c423 h u7 ·)
    have u18 := (c18 h · u7)
    have u19 := (c10 h · u7)
    have u20 := (c82 h a2 ·)
    have u21 := (c80 h · a2)
    have u22 := (c444 h a0 ·)
    have u23 := (c507 h a0 ·)
    have u24 := (c523 h a0 ·)
    have u25 := yes (c585 h a0 ·)
    have u26 := (c441 h a3 u22 · u11)
    have u27 := yes (c583 h u9 u25 ·)
    have u28 := (c435 h a2 u26 u17 ·)
    have u29 := (c502 h u27 u23 ·)
    have u30 := yes (c430 h u28 ·)
    have u31 := (c499 h · u29 u0 u5 u15 u21)
    have u32 := (c39 h · u30)
    have u33 := yes (c514 h u30 ·)
    have u34 := yes (c493 h u31 u19 u18 · u32)
    have u35 := yes (c517 h a2 · u16 u33)
    have u36 := yes (c510 h u34 ·)
    have u37 := (c521 h a3 u24 u35 ·)
    exact c519 h u36 u37 u20 u14 u13 u12

theorem c819 : E m 1 2 4 → E m 1 3 5 → ¬ E m 0 3 5 → E m 2 3 4 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c89 h · a3)
    have u1 := (c95 h · a3)
    have u2 := (c100 h · a3)
    have u3 := (c54 h · a1)
    have u4 := (c59 h · a1)
    have u5 := (c64 h · a1)
    have u6 := yes (c817 h · u5 u4 u3 u2 u1 u0)
    have u7 := yes (c619 h u6 ·)
    have u8 := yes (c423 h u6 ·)
    have u9 := yes (c422 h u6 ·)
    have u10 := (c14 h u6 ·)
    have u11 := yes (c432 h a0 · u9)
    have u12 := (c818 h · a0 a1 a3)
    have u13 := yes (c555 h · u12)
    have u14 := yes (c549 h · u13 u2)
    have u15 := yes (c539 h a1 u14 ·)
    have u16 := yes (c535 h u15 u10 a2 ·)
    have u17 := yes (c427 h u16 ·)
    have u18 := yes (c622 h u16 ·)
    have u19 := yes (c435 h a1 · u8 u17)
    have u20 := yes (c623 h a1 · u7 u18)
    have u21 := yes (c441 h a3 · u19 u11)
    have u22 := yes (c625 h a3 · u20)
    have u23 := yes (c446 h u21 a4 a5 ·)
    have u24 := yes (c628 h u22 a6 ·)
    exact c136 h u23 u24

theorem c820 : ¬ W m 456 2 4 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → ¬ W m 456 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c453 h · a1)
    have u1 := (c284 h · a1)
    have u2 := yes (c252 h · a1)
    have u3 := (c421 h · a3)
    have u4 := (c811 h · a0 a1)
    have u5 := (c419 h · u3 u4)
    have u6 := (c812 h · a0 u2)
    have u7 := (c449 h · u6)
    have u8 := yes (c813 h · u6 u5 a0 u1 u3)
    have u9 := (c450 h · u8 u7)
    have u10 := yes (c452 h u8 u0 ·)
    have u11 := (c89 h · u10)
    have u12 := (c95 h · u10)
    have u13 := (c100 h · u10)
    have u14 := (c109 h · u10)
    have u15 := (c787 h u10 a4 ·)
    have u16 := (c816 h · a0 a1 a3)
    have u17 := yes (c359 h · u6 u16)
    have u18 := yes (c771 h · u6 u16)
    have u19 := yes (c781 h u18 u15 u9 ·)
    have u20 := (c54 h · u19)
    have u21 := (c59 h · u19)
    have u22 := (c64 h · u19)
    have u23 := (c81 h · u19)
    have u24 := (c82 h u19 ·)
    have u25 := yes (c366 h u19 · u17)
    have u26 := (c412 h · u5 u24)
    have u27 := (c398 h · u26)
    have u28 := (c701 h · u27 u6)
    have u29 := yes (c817 h · u22 u21 u20 u13 u12 u11)
    have u30 := yes (c353 h u29 ·)
    have u31 := (c819 h · u19 u16 u10 a1 a2 a3)
    have u32 := yes (c368 h u30 · u22 u31 u23)
    have u33 := (c710 h u28 · u31 u9)
    have u34 := (c712 h u10 · u33)
    have u35 := yes (c723 h u34 ·)
    have u36 := (c380 h u35 ·)
    have u37 := yes (c376 h u32 u36 u13 u14 ·)
    exact c373 h u37 u36 u32 u25

theorem c821 : E m 1 3 5 → W m 460 2 5 → W m 484 2 4 → W m 494 3 3 → W m 487 3 2 → ¬ E m 0 3 5 → ¬ W m 456 2 5 → W m 456 2 4 → ¬ W m 454 3 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c54 h · a0)
    have u1 := (c59 h · a0)
    have u2 := (c64 h · a0)
    have u3 := (c65 h · a0)
    have u4 := (c80 h · a0)
    have u5 := (c777 h a0 a6 ·)
    have u6 := yes (c784 h · a7 u3)
    have u7 := yes (c771 h u5 · a5)
    have u8 := (c770 h · u6)
    have u9 := (c19 h · u7)
    have u10 := (c29 h · u7)
    have u11 := (c200 h u7 ·)
    have u12 := (c268 h u7 ·)
    have u13 := (c355 h u7 ·)
    have u14 := (c724 h u7 ·)
    have u15 := (c207 h u11 · u0 u1 u2)
    have u16 := yes (c277 h u12 a2 · u3)
    have u17 := yes (c367 h a0 a1 u13 ·)
    have u18 := (c728 h u14 · u1 u2)
    have u19 := (c210 h · a4 u15)
    have u20 := (c45 h · u16)
    have u21 := (c67 h · u16)
    have u22 := yes (c361 h u17 · a5 u8)
    have u23 := yes (c731 h u18 a3 · u19)
    have u24 := (c12 h · u22)
    have u25 := (c36 h · u22)
    have u26 := (c503 h u23 a8 ·)
    have u27 := yes (c493 h · u24 u9 u10 u25)
    exact c499 h u27 u26 u20 u1 u21 u4

theorem c822 : E m 3 2 3 → ¬ W m 457 2 3 → ¬ W m 456 2 5 → ¬ E m 2 3 4 → E m 2 4 5 → W m 456 2 4 → ¬ W m 454 3 3 → ¬ E m 3 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c785 h · a2)
    have u1 := (c779 h · a5 u0)
    have u2 := (c809 h · a4 a7)
    have u3 := yes (c252 h · a7)
    have u4 := yes (c245 h a4 u3 ·)
    have u5 := yes (c244 h a4 u3 ·)
    have u6 := (c110 h · a4)
    have u7 := (c121 h a0 ·)
    have u8 := yes (c213 h a0 ·)
    have u9 := yes (c732 h a0 ·)
    have u10 := yes (c285 h · u7 a7)
    have u11 := yes (c384 h · u7 a7)
    have u12 := yes (c282 h · u10 u6 a3)
    have u13 := yes (c375 h a4 u11 ·)
    have u14 := (c821 h · u13 u12 u9 u8 u2 a2 a5 a6)
    have u15 := yes (c243 h · u4 u14 u1)
    have u16 := yes (c237 h u15 u2 ·)
    have u17 := (c27 h · u16)
    have u18 := (c30 h · u16)
    have u19 := (c32 h · u16)
    have u20 := (c33 h · u16)
    have u21 := (c38 h · u16)
    have u22 := (c234 h u16 ·)
    have u23 := (c357 h u16 ·)
    have u24 := (c203 h · u17 u18 u19 u20)
    have u25 := (c725 h · u18 u19 u20)
    have u26 := (c271 h · u19 u20)
    have u27 := yes (c737 h · u20 u2)
    have u28 := yes (c242 h u22 u5 ·)
    have u29 := yes (c371 h u23 u13 · u14 u1)
    have u30 := (c205 h u28 · u24)
    have u31 := (c727 h u28 · u25)
    have u32 := (c739 h · a1 u27)
    have u33 := (c68 h · u28)
    have u34 := yes (c273 h u28 u12 · u26)
    have u35 := (c46 h · u29)
    have u36 := (c79 h · u29)
    have u37 := (c210 h · u8 u30)
    have u38 := yes (c731 h u31 u9 · u37)
    have u39 := yes (c270 h u34 ·)
    have u40 := (c503 h u38 a6 ·)
    have u41 := (c10 h · u39)
    have u42 := (c18 h · u39)
    have u43 := (c499 h · u40 u35 u32 u33 u36)
    exact c493 h u43 u41 u42 u18 u21

theorem c823 : E m 0 4 5 → W m 476 3 3 → W m 472 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c27 h · a0)
    have u1 := (c30 h · a0)
    have u2 := (c32 h · a0)
    have u3 := (c33 h · a0)
    have u4 := (c234 h a0 ·)
    have u5 := (c533 h a0 ·)
    have u6 := (c630 h · u0 u1 u2 u3)
    have u7 := (c725 h · u1 u2 u3)
    have u8 := yes (c242 h u4 a2 ·)
    have u9 := (c538 h u8 · u5)
    have u10 := (c632 h u8 · u6)
    have u11 := (c727 h u8 · u7)
    have u12 := yes (c549 h u9 a1 ·)
    have u13 := (c635 h u12 · u10)
    have u14 := (c730 h u12 · u11)
    have u15 := (c636 h · u13)
    exact c733 h u14 u15

theorem c824 : ¬ E m 3 3 4 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → ¬ W m 456 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c252 h · a0)
    have u1 := (c284 h · a0)
    have u2 := (c395 h · a0)
    have u3 := (c508 h · a0 a1)
    have u4 := (c747 h · a0 a1)
    have u5 := yes (c820 h · a0 a1 a2 a3)
    have u6 := yes (c793 h u5 a3 ·)
    have u7 := (c788 h · a3 u5)
    have u8 := (c807 h u5 · a3)
    have u9 := (c117 h · u6)
    have u10 := yes (c244 h u6 u0 ·)
    have u11 := yes (c245 h u6 u0 ·)
    have u12 := (c809 h · u6 a0)
    have u13 := (c281 h · u1 u7)
    have u14 := (c393 h · u2 u7)
    have u15 := (c742 h · u4 u7 u9)
    have u16 := (c785 h · u8)
    have u17 := (c779 h · u5 u16)
    have u18 := (c822 h · u15 u8 u7 u6 u5 u3 a0)
    have u19 := yes (c555 h · u18)
    have u20 := yes (c723 h · u18)
    have u21 := (c823 h · u19 u10)
    have u22 := (c237 h · u12 u21)
    have u23 := yes (c243 h u22 u11 · u17)
    have u24 := (c54 h · u23)
    have u25 := (c59 h · u23)
    have u26 := (c64 h · u23)
    have u27 := (c65 h · u23)
    have u28 := (c777 h u23 u8 ·)
    have u29 := (c275 h · u13 u27)
    have u30 := (c391 h · u14 u27)
    have u31 := yes (c771 h u28 · u12)
    have u32 := (c266 h · u29)
    have u33 := (c386 h · u30)
    have u34 := (c19 h · u31)
    have u35 := (c698 h u31 ·)
    have u36 := (c669 h · u33 u34 u32)
    have u37 := (c578 h · u34 u32)
    have u38 := (c709 h u35 · u26)
    have u39 := (c672 h u36 · u24 u25 u26)
    have u40 := (c581 h u37 · u25 u26)
    have u41 := yes (c715 h u38 u20 ·)
    have u42 := (c674 h u41 · u39)
    have u43 := (c582 h u41 · u40)
    have u44 := (c676 h · u42)
    exact c587 h u43 u44

theorem c825 : E m 1 3 5 → E m 0 3 4 → E m 2 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c724 h a1 ·)
    have u1 := (c629 h a1 ·)
    have u2 := (c54 h · a0)
    have u3 := (c59 h · a0)
    have u4 := (c64 h · a0)
    have u5 := (c633 h u1 · u2 u3 u4)
    have u6 := (c728 h u0 · u3 u4)
    have u7 := (c635 h a2 · u5)
    have u8 := (c730 h a2 · u6)
    have u9 := (c636 h · u7)
    exact c733 h u8 u9

theorem c826 : E m 1 1 3 → E m 0 3 4 → W m 486 2 4 → ¬ W m 417 2 3 → E m 2 2 3 → ¬ E m 1 3 4 → W m 485 3 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c681 h a1 ·)
    have u1 := (c680 h a1 ·)
    have u2 := (c176 h a1 ·)
    have u3 := (c41 h a0 ·)
    have u4 := (c146 h a0 a3 ·)
    have u5 := yes (c187 h u2 a2 u3 · a5)
    have u6 := (c142 h · u4)
    have u7 := (c687 h u5 · u0)
    have u8 := (c682 h · u6)
    have u9 := yes (c689 h a4 a6 u7 ·)
    exact c685 h a0 u9 u8 u1

theorem c827 : ¬ E m 1 2 3 → ¬ E m 1 1 3 → ¬ W m 494 1 3 → ¬ W m 485 1 4 → ¬ W m 455 1 4 → W m 470 1 4 → ¬ W m 486 1 4 → ¬ W m 486 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 3 → W m 485 2 4 → W m 486 2 4 → W m 455 2 4 → ¬ E m 2 1 5 → ¬ E m 2 1 4 → E m 2 2 3 → ¬ E m 1 3 4 → W m 486 3 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17
    have u0 := (c94 h · a15)
    have u1 := (c85 h · a15)
    have u2 := (c186 h a7 · a1 a0)
    have u3 := (c728 h a2 · a1 a0)
    have u4 := yes (c189 h a15 a17 · u2)
    have u5 := (c730 h a15 · u3)
    have u6 := (c181 h · u4 a6)
    have u7 := yes (c733 h u5 ·)
    have u8 := yes (c187 h a6 a11 · u6 a16)
    have u9 := (c616 h u7 ·)
    have u10 := yes (c644 h u8 a12 · a4)
    have u11 := yes (c686 h u8 a10 · a3)
    have u12 := (c613 h · u9 u1 u0 a14 a13)
    have u13 := (c637 h · u10)
    have u14 := (c677 h · u11)
    have u15 := (c601 h u8 u12 · a5)
    exact c598 h u15 u14 a9 a8 u13

theorem c828 : E m 0 3 4 → E m 2 4 5 → E m 2 2 3 → ¬ E m 1 3 4 → E m 3 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c100 h a2 ·)
    have u1 := (c103 h · a1)
    have u2 := (c87 h a2 ·)
    have u3 := yes (c692 h a4 ·)
    have u4 := (c105 h · a1)
    have u5 := yes (c690 h · u3 u1 u4 u2 u0)
    have u6 := yes (c197 h a4 ·)
    have u7 := yes (c194 h · u6 u4 u2 u0)
    have u8 := yes (c655 h a4 ·)
    have u9 := yes (c652 h a1 u8 ·)
    have u10 := (c115 h · a1)
    have u11 := (c571 h a4 ·)
    have u12 := (c567 h a2 u11 ·)
    have u13 := (c420 h a4 ·)
    have u14 := (c414 h a2 u13 ·)
    have u15 := (c150 h a4 ·)
    have u16 := (c148 h a2 u15 ·)
    have u17 := yes (c691 h a4 ·)
    have u18 := yes (c196 h a4 ·)
    have u19 := (c19 h · a0)
    have u20 := (c22 h · a0)
    have u21 := (c29 h · a0)
    have u22 := (c31 h · a0)
    have u23 := (c175 h a0 ·)
    have u24 := (c176 h a0 ·)
    have u25 := yes (c595 h a0 ·)
    have u26 := (c641 h a0 ·)
    have u27 := (c681 h a0 ·)
    have u28 := (c724 h a0 ·)
    have u29 := (c826 h · a0 u7 u16 a2 a3 u17)
    have u30 := yes (c827 h · u29 u28 u27 u26 u25 u24 u23 u21 u19 u5 u7 u9 u10 u4 a2 a3 u18)
    have u31 := (c403 h u30 u14 ·)
    have u32 := (c563 h u30 u12 ·)
    have u33 := yes (c400 h u31 u20 u22 ·)
    exact c558 h u33 u32

theorem c829 : ¬ W m 486 1 4 → E m 1 3 5 → E m 2 4 5 → E m 2 2 3 → ¬ E m 1 3 4 → E m 3 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c64 h · a1)
    have u1 := (c59 h · a1)
    have u2 := (c828 h · a2 a3 a4 a5)
    have u3 := (c100 h a3 ·)
    have u4 := (c87 h a3 ·)
    have u5 := yes (c197 h a5 ·)
    have u6 := (c105 h · a2)
    have u7 := yes (c194 h · u5 u6 u4 u3)
    have u8 := yes (c721 h a5 ·)
    have u9 := yes (c717 h · u8 u4 u3)
    have u10 := (c231 h a5 ·)
    have u11 := yes (c196 h a5 ·)
    have u12 := (c171 h · a0)
    have u13 := (c174 h · a0)
    have u14 := (c725 h · u12 u13 u2)
    have u15 := (c701 h · u13 u2)
    have u16 := yes (c710 h u15 u9 · a4)
    have u17 := (c181 h u16 · a0)
    have u18 := (c726 h u16 · u14)
    have u19 := yes (c182 h u16 u7 · a0)
    have u20 := yes (c189 h a3 u11 u17 ·)
    have u21 := (c729 h a3 · u18)
    have u22 := (c172 h · u19)
    have u23 := yes (c186 h · u20 u1 u0)
    have u24 := yes (c733 h u21 ·)
    have u25 := yes (c177 h u23 · u22)
    have u26 := yes (c636 h u24 ·)
    have u27 := yes (c218 h u25 ·)
    have u28 := yes (c634 h a3 u26 ·)
    have u29 := yes (c225 h a1 · u27)
    have u30 := yes (c631 h u16 u28 ·)
    have u31 := (c229 h a2 u10 · u29)
    have u32 := yes (c630 h u30 · u12 u13 u2)
    have u33 := (c221 h u16 u31 ·)
    exact c216 h u32 u33

theorem c830 : E m 0 1 3 → W m 486 1 4 → E m 1 3 5 → ¬ E m 0 3 4 → W m 469 2 5 → ¬ E m 0 3 5 → ¬ W m 393 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c7 h a0 ·)
    have u1 := (c8 h a0 ·)
    have u2 := yes (c218 h a0 ·)
    have u3 := (c693 h a0 ·)
    have u4 := yes (c178 h a1 u0 · a3)
    have u5 := (c224 h a2 a6 u2 ·)
    have u6 := yes (c695 h a2 a4 u3 ·)
    have u7 := (c16 h u4 ·)
    have u8 := (c32 h u4 ·)
    have u9 := (c217 h · u5)
    exact c694 h u6 u9 u1 u7 a5 u8

theorem c831 : E m 0 2 4 → ¬ E m 0 1 3 → ¬ E m 1 2 5 → ¬ E m 1 2 3 → ¬ E m 1 1 3 → W m 489 2 4 → ¬ W m 84 2 2 → E m 2 2 3 → W m 486 3 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c13 h · a0)
    have u1 := (c160 h a0 ·)
    have u2 := (c161 h a0 ·)
    have u3 := (c173 h a0 ·)
    have u4 := yes (c287 h a0 ·)
    have u5 := (c177 h · a1 u0)
    have u6 := (c163 h · a5 u1 u2)
    have u7 := (c186 h u5 · a4 a3)
    have u8 := yes (c189 h a7 a8 · u7)
    have u9 := yes (c185 h u3 u8 ·)
    have u10 := (c47 h u9 ·)
    have u11 := (c48 h u9 ·)
    have u12 := (c49 h u9 ·)
    exact c306 h u4 a6 a3 u6 a2 u10 u11 u12

theorem c832 : E m 2 4 5 → ¬ E m 0 3 5 → ¬ W m 456 2 3 → E m 2 2 3 → ¬ E m 1 3 4 → E m 3 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c721 h a5 ·)
    have u1 := (c87 h a3 ·)
    have u2 := (c100 h a3 ·)
    have u3 := yes (c717 h · u0 u1 u2)
    have u4 := (c333 h a5 ·)
    have u5 := (c331 h a3 u4 ·)
    have u6 := (c318 h a5 ·)
    have u7 := (c307 h a3 u6 ·)
    have u8 := (c230 h a5 ·)
    have u9 := (c227 h a3 u8 ·)
    have u10 := yes (c697 h a5 ·)
    have u11 := yes (c196 h a5 ·)
    have u12 := yes (c165 h a5 ·)
    have u13 := (c103 h · a0)
    have u14 := (c105 h · a0)
    have u15 := yes (c696 h a0 u10 ·)
    have u16 := yes (c164 h · u12 u13 u14 u1 u2)
    have u17 := (c828 h · a0 a3 a4 a5)
    have u18 := yes (c771 h · u17 a1)
    have u19 := yes (c781 h u18 a2 a4 ·)
    have u20 := (c59 h · u19)
    have u21 := (c64 h · u19)
    have u22 := (c81 h · u19)
    have u23 := yes (c829 h · u19 a0 a3 a4 a5)
    have u24 := (c830 h · u23 u19 u17 u15 a1 u9)
    have u25 := (c831 h · u24 u22 u21 u20 u16 u7 a3 u11)
    have u26 := (c701 h · u25 u17)
    have u27 := yes (c178 h u23 · u25 u17)
    have u28 := yes (c710 h u26 u3 · a4)
    have u29 := (c6 h · u27)
    have u30 := (c159 h u27 ·)
    have u31 := yes (c325 h u27 ·)
    have u32 := yes (c163 h u28 u16 · u30)
    have u33 := (c326 h u28 u5 · u31)
    have u34 := yes (c162 h u32 · u29)
    exact c323 h u34 u33

theorem c833 : E m 0 1 4 → E m 1 2 4 → E m 2 2 3 → E m 3 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c333 h a3 ·)
    have u1 := (c331 h a2 u0 ·)
    have u2 := (c100 h a2 ·)
    have u3 := (c87 h a2 ·)
    have u4 := (c334 h a3 ·)
    have u5 := yes (c165 h a3 ·)
    have u6 := (c6 h · a0)
    have u7 := (c159 h a0 ·)
    have u8 := yes (c325 h a0 ·)
    have u9 := yes (c327 h a1 · u8)
    have u10 := (c326 h a1 u1 · u8)
    have u11 := (c329 h · u4 u9)
    have u12 := (c330 h · u4 u9)
    have u13 := (c323 h · u10)
    have u14 := yes (c164 h · u5 u11 u12 u3 u2)
    have u15 := (c162 h · u13 u6)
    exact c163 h a1 u14 u15 u7

theorem c834 : ¬ E m 0 3 4 → ¬ W m 452 2 4 → ¬ E m 0 3 5 → ¬ W m 456 2 3 → E m 2 2 3 → ¬ E m 1 3 4 → E m 3 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c721 h a6 ·)
    have u1 := (c87 h a4 ·)
    have u2 := (c100 h a4 ·)
    have u3 := yes (c717 h · u0 u1 u2)
    have u4 := (c466 h a6 ·)
    have u5 := (c464 h a4 u4 ·)
    have u6 := yes (c196 h a6 ·)
    have u7 := yes (c771 h · a0 a2)
    have u8 := yes (c781 h u7 a3 a5 ·)
    have u9 := (c59 h · u8)
    have u10 := (c64 h · u8)
    have u11 := (c82 h u8 ·)
    have u12 := (c412 h · a1 u11)
    have u13 := (c398 h · u12)
    have u14 := (c701 h · u13 a0)
    have u15 := yes (c710 h u14 u3 · a5)
    have u16 := (c43 h · u15)
    have u17 := (c45 h · u15)
    have u18 := (c404 h u15 a1 ·)
    have u19 := (c833 h · u15 a4 a6)
    have u20 := (c178 h · u19 u13 a0)
    have u21 := (c725 h · u19 u13 a0)
    have u22 := (c181 h u15 · u20)
    have u23 := (c726 h u15 · u21)
    have u24 := yes (c189 h a4 u6 u22 ·)
    have u25 := (c729 h a4 · u23)
    have u26 := yes (c186 h · u24 u9 u10)
    have u27 := yes (c733 h u25 ·)
    have u28 := yes (c676 h u27 ·)
    have u29 := yes (c673 h a4 u28 ·)
    have u30 := yes (c671 h · u29 u16 u17)
    have u31 := (c668 h · u30)
    have u32 := yes (c177 h u26 · u31)
    have u33 := yes (c400 h u18 u31 u13 ·)
    have u34 := yes (c459 h u32 ·)
    have u35 := yes (c462 h u33 ·)
    exact c463 h u8 u5 u34 u35

theorem c835 : ¬ E m 0 3 5 → ¬ W m 456 2 3 → E m 2 2 3 → ¬ E m 1 3 4 → E m 3 3 4 → ¬ W m 452 3 4 → ¬ W m 456 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c553 h a4 ·)
    have u1 := (c87 h a2 ·)
    have u2 := (c100 h a2 ·)
    have u3 := yes (c550 h · u0 u1 u2)
    have u4 := (c319 h a4 ·)
    have u5 := yes (c197 h a4 ·)
    have u6 := (c832 h · a0 a1 a2 a3 a4)
    have u7 := (c793 h · a6 u6)
    have u8 := (c419 h · a5 u6)
    have u9 := yes (c834 h · u8 a0 a1 a2 a3 a4)
    have u10 := (c33 h u9 ·)
    have u11 := (c176 h u9 ·)
    have u12 := yes (c291 h u9 ·)
    have u13 := yes (c768 h u9 ·)
    have u14 := yes (c783 h u13 u7 ·)
    have u15 := (c69 h · u14)
    have u16 := (c71 h · u14)
    have u17 := yes (c540 h u14 u3 ·)
    have u18 := (c187 h u11 · u15 u16 a3)
    have u19 := yes (c535 h u17 · a0 u10)
    have u20 := yes (c194 h u18 u5 · u1 u2)
    have u21 := yes (c289 h u19 ·)
    have u22 := (c106 h u20 ·)
    have u23 := (c107 h u20 ·)
    have u24 := (c108 h u20 ·)
    have u25 := yes (c304 h u14 · u12 u21)
    exact c316 h u25 u4 u6 u22 u23 u24

theorem c836 : ¬ W m 486 1 4 → ¬ W m 486 1 3 → ¬ W m 470 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 4 → ¬ E m 0 2 3 → E m 2 2 3 → ¬ E m 1 3 4 → E m 3 3 4 → ¬ W m 452 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c126 h · a8)
    have u1 := (c132 h · a8)
    have u2 := (c722 h · u0 u1)
    have u3 := yes (c700 h · a4)
    have u4 := yes (c708 h u3 · a7)
    have u5 := (c711 h a6 u2 · u4)
    have u6 := yes (c721 h a8 ·)
    have u7 := (c87 h a6 ·)
    have u8 := (c100 h a6 ·)
    have u9 := yes (c717 h · u6 u7 u8)
    have u10 := yes (c618 h a8 ·)
    have u11 := yes (c196 h a8 ·)
    have u12 := (c174 h · a0)
    have u13 := (c701 h · u12 a4)
    have u14 := yes (c699 h · a5 u12)
    have u15 := yes (c400 h · a5 u12 a3)
    have u16 := yes (c710 h u13 u9 · a7)
    have u17 := (c702 h · u5 u14 u3)
    have u18 := (c52 h u16 ·)
    have u19 := (c71 h u16 ·)
    have u20 := yes (c404 h u16 · u15)
    have u21 := (c181 h u16 · a0)
    have u22 := yes (c419 h u20 a9 ·)
    have u23 := yes (c189 h a6 u11 u21 ·)
    have u24 := yes (c612 h u22 u10 ·)
    have u25 := (c829 h a0 · u22 a6 a7 a8)
    have u26 := yes (c186 h a1 u23 · u17)
    have u27 := yes (c608 h a2 u24 · u18 u25 u19)
    exact c42 h u26 u27

theorem c837 : E m 1 2 4 → W m 486 1 4 → ¬ E m 0 3 4 → E m 2 2 3 → E m 3 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c318 h a4 ·)
    have u1 := (c307 h a3 u0 ·)
    have u2 := (c833 h · a0 a3 a4)
    have u3 := yes (c178 h a1 u2 · a2)
    have u4 := yes (c287 h u3 ·)
    have u5 := yes (c288 h u3 ·)
    exact c297 h a0 u1 u4 u5

theorem c838 : E m 2 4 5 → E m 0 2 4 → ¬ W m 455 1 5 → ¬ W m 470 1 5 → ¬ W m 470 1 3 → ¬ E m 0 1 3 → E m 2 2 3 → E m 3 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c318 h a7 ·)
    have u1 := (c308 h a6 u0 ·)
    have u2 := yes (c287 h a1 ·)
    have u3 := (c295 h · u1 u2)
    have u4 := (c638 h a1 ·)
    have u5 := (c307 h a6 u0 ·)
    have u6 := (c100 h a6 ·)
    have u7 := (c87 h a6 ·)
    have u8 := yes (c655 h a7 ·)
    have u9 := yes (c618 h a7 ·)
    have u10 := yes (c196 h a7 ·)
    have u11 := yes (c165 h a7 ·)
    have u12 := (c103 h · a0)
    have u13 := (c105 h · a0)
    have u14 := yes (c611 h a0 u9 ·)
    have u15 := yes (c612 h a0 u9 ·)
    have u16 := yes (c653 h a0 u8 ·)
    have u17 := yes (c164 h · u11 u12 u13 u7 u6)
    have u18 := (c607 h · u14 a3)
    have u19 := (c606 h · u15 a4 a3)
    have u20 := (c647 h · u16 u4 a2)
    have u21 := yes (c831 h a1 a5 u20 u3 · u17 u5 a6 u10)
    have u22 := yes (c608 h a3 u15 · u20 u19 u18)
    exact c42 h u21 u22

theorem c839 : E m 2 2 3 → ¬ E m 1 3 4 → E m 3 3 4 → ¬ W m 452 3 4 → W m 456 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c721 h a2 ·)
    have u1 := (c627 h a2 ·)
    have u2 := yes (c618 h a2 ·)
    have u3 := (c806 h · a4)
    have u4 := (c805 h · a4)
    have u5 := (c87 h a0 ·)
    have u6 := (c100 h a0 ·)
    have u7 := (c101 h a0 ·)
    have u8 := (c791 h · u3 u6 u7)
    have u9 := yes (c717 h · u0 u5 u6)
    have u10 := yes (c835 h · u8 a0 a1 a2 a3 u4)
    have u11 := (c20 h · u10)
    have u12 := (c23 h · u10)
    have u13 := (c25 h · u10)
    have u14 := (c40 h · u10)
    have u15 := (c596 h u10 ·)
    have u16 := (c597 h u10 ·)
    have u17 := yes (c621 h u10 ·)
    have u18 := (c642 h u10 ·)
    have u19 := (c177 h · u11 u12)
    have u20 := yes (c836 h · u19 u16 u14 u13 u12 a0 a1 a2 a3)
    have u21 := (c837 h · u20 u13 a0 a2)
    have u22 := yes (c710 h · u9 u21 a1)
    have u23 := yes (c701 h u22 · u13)
    have u24 := yes (c398 h u23 ·)
    have u25 := yes (c620 h u23 ·)
    have u26 := (c838 h · u23 u18 u16 u15 u11 a0 a2)
    have u27 := (c419 h · a3 u26)
    have u28 := yes (c412 h u24 u27 ·)
    have u29 := yes (c624 h u28 · u25 u17)
    have u30 := (c607 h u28 · u16)
    have u31 := yes (c626 h u29 u1 u26 ·)
    have u32 := yes (c615 h u30 u2 · u5 u6)
    exact c106 h u32 u31

theorem c840 : E m 0 2 4 → E m 0 3 5 → ¬ E m 2 2 3 → E m 3 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c552 h a3 ·)
    have u1 := yes (c549 h · u0 a2)
    have u2 := (c532 h a1 ·)
    have u3 := yes (c542 h u2 u1 ·)
    have u4 := (c20 h · a1)
    have u5 := (c23 h · a1)
    have u6 := (c177 h · u4 u5)
    have u7 := (c455 h a1 ·)
    have u8 := yes (c458 h a3 ·)
    have u9 := (c318 h a3 ·)
    have u10 := yes (c196 h a3 ·)
    have u11 := (c173 h a0 ·)
    have u12 := yes (c287 h a0 ·)
    have u13 := (c454 h a0 ·)
    have u14 := (c180 h u3 · u11 u6)
    have u15 := yes (c295 h u3 · u12)
    have u16 := (c456 h u3 · u13 u7)
    have u17 := (c190 h · u10 u14)
    have u18 := yes (c193 h u14 u10 · a2)
    have u19 := (c457 h · u8 u16)
    have u20 := (c97 h u18 ·)
    have u21 := (c98 h u18 ·)
    have u22 := (c99 h u18 ·)
    exact c315 h u15 u9 u17 u19 u20 u21 u22

theorem c841 : E m 0 3 5 → W m 492 1 3 → ¬ E m 2 2 3 → E m 3 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c552 h a3 ·)
    have u1 := yes (c549 h · u0 a2)
    have u2 := (c126 h · a3)
    have u3 := (c132 h · a3)
    have u4 := (c722 h · u2 u3)
    have u5 := (c17 h · a0)
    have u6 := (c20 h · a0)
    have u7 := (c23 h · a0)
    have u8 := (c532 h a0 ·)
    have u9 := (c669 h · u5 u6 u7)
    have u10 := (c578 h · u6 u7)
    have u11 := yes (c542 h u8 u1 ·)
    have u12 := (c579 h u11 · u10)
    have u13 := (c670 h u11 · u9)
    have u14 := (c840 h · a0 a2 a3)
    have u15 := yes (c699 h · u7 u14)
    have u16 := yes (c702 h u11 · u15 a1)
    have u17 := yes (c713 h u16 u4 a2 ·)
    have u18 := (c84 h · u17)
    have u19 := (c86 h · u17)
    have u20 := (c675 h u13 · u18 u19)
    have u21 := (c583 h u12 · u19)
    have u22 := (c676 h · u20)
    exact c587 h u21 u22

theorem c842 : ¬ E m 0 2 3 → ¬ E m 0 1 3 → ¬ W m 325 2 2 → ¬ W m 389 2 2 → ¬ E m 2 1 2 → ¬ E m 2 0 2 → W m 470 2 3 → E m 1 2 3 → ¬ E m 0 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c578 h · a1 a0)
    have u1 := (c599 h · a1 a0)
    have u2 := (c579 h a7 · u0)
    have u3 := yes (c602 h a7 a6 · u1)
    have u4 := (c583 h u2 · a4)
    have u5 := (c593 h · u3)
    have u6 := yes (c587 h u4 ·)
    have u7 := yes (c676 h u6 ·)
    have u8 := yes (c675 h · u7 a5 a4)
    have u9 := yes (c670 h a7 u8 ·)
    have u10 := yes (c669 h u9 · a1 a0)
    have u11 := yes (c166 h u10 ·)
    have u12 := yes (c588 h u10 ·)
    have u13 := (c168 h a7 a3 · u11)
    have u14 := (c590 h a7 a2 · u12)
    have u15 := yes (c167 h u13 a0 a8 u5 ·)
    exact c589 h u15 u14

theorem c843 : E m 0 2 3 → W m 497 2 3 → E m 1 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c336 h a0 ·)
    have u1 := (c337 h a0 ·)
    exact c339 h a2 a1 u0 u1

theorem c844 : E m 1 2 3 → ¬ W m 492 1 4 → ¬ E m 0 2 4 → W m 456 1 3 → ¬ E m 2 2 3 → ¬ E m 1 3 4 → E m 3 3 4 → ¬ W m 456 3 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c126 h · a6)
    have u1 := (c122 h · a6)
    have u2 := (c124 h · a6)
    have u3 := yes (c344 h · u1 u2 u0)
    have u4 := yes (c721 h a6 ·)
    have u5 := yes (c720 h a6 ·)
    have u6 := yes (c617 h a6 ·)
    have u7 := (c592 h a6 ·)
    have u8 := (c231 h a6 ·)
    have u9 := (c170 h a6 ·)
    have u10 := (c50 h a0 ·)
    have u11 := (c64 h a0 ·)
    have u12 := (c710 h a1 · u10 a5)
    have u13 := yes (c781 h a3 · a5 u11)
    have u14 := (c712 h · u5 u12)
    have u15 := yes (c791 h u13 a7 u14 ·)
    have u16 := yes (c717 h u12 u4 · u14)
    have u17 := (c90 h · u15)
    have u18 := (c96 h · u15)
    have u19 := yes (c610 h u15 u6 ·)
    have u20 := (c84 h · u16)
    have u21 := (c86 h · u16)
    have u22 := (c169 h u16 u9 ·)
    have u23 := (c228 h u16 u8 ·)
    have u24 := (c591 h u16 u7 ·)
    have u25 := yes (c343 h · u3 u17 u18 a4)
    have u26 := (c843 h · u25 a0)
    have u27 := yes (c842 h u26 · u24 u22 u21 u20 u19 a0 a2)
    have u28 := (c5 h · u27)
    have u29 := yes (c218 h u27 ·)
    have u30 := (c335 h u27 ·)
    have u31 := (c220 h a0 u23 · u29)
    have u32 := yes (c339 h a0 u25 · u30)
    have u33 := (c215 h · u31)
    exact c338 h u32 u33 u28

theorem c845 : E m 1 3 5 → W m 497 2 3 → ¬ W m 497 1 3 → ¬ E m 1 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c54 h · a0)
    have u1 := (c59 h · a0)
    exact c341 h a2 a1 u0 u1 a3

theorem c846 : E m 1 0 3 → E m 2 3 5 → ¬ E m 1 3 5 → E m 0 2 3 → ¬ E m 1 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c748 h a3 ·)
    have u1 := yes (c472 h a3 ·)
    have u2 := (c55 h a0 ·)
    have u3 := (c56 h a0 ·)
    have u4 := (c57 h a0 ·)
    have u5 := yes (c476 h u1 · a4 a2 u2 u3 u4)
    have u6 := yes (c756 h u0 · a4 a2 u2)
    have u7 := yes (c479 h a1 · u5)
    have u8 := yes (c760 h a1 · u6)
    have u9 := (c482 h · u7)
    exact c766 h u8 u9

theorem c847 : W m 497 2 3 → E m 0 2 3 → ¬ E m 1 2 3 → W m 456 1 3 → ¬ E m 1 3 4 → W m 456 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c748 h a1 ·)
    have u1 := yes (c472 h a1 ·)
    have u2 := (c337 h a1 ·)
    have u3 := (c806 h · a5)
    have u4 := (c805 h · a5)
    have u5 := (c845 h · a0 u2 a2)
    have u6 := yes (c781 h a3 · a4 u5)
    have u7 := (c787 h · u4 u6)
    have u8 := yes (c791 h u6 u3 u7 ·)
    have u9 := (c846 h · u8 u5 a1 a4)
    have u10 := yes (c341 h u2 a0 u9 · a2)
    have u11 := (c60 h u10 ·)
    have u12 := (c61 h u10 ·)
    have u13 := (c62 h u10 ·)
    have u14 := yes (c476 h u1 · a4 u5 u11 u12 u13)
    have u15 := yes (c756 h u0 · a4 u5 u11)
    have u16 := yes (c479 h u8 · u14)
    have u17 := yes (c760 h u8 · u15)
    have u18 := (c482 h · u16)
    exact c766 h u17 u18

theorem c848 : E m 2 0 3 → W m 470 2 3 → E m 0 2 3 → ¬ E m 0 3 5 → ¬ E m 1 3 4 → E m 3 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c556 h a2 ·)
    have u1 := yes (c461 h a2 ·)
    have u2 := yes (c397 h a2 ·)
    have u3 := (c14 h a2 ·)
    have u4 := (c571 h a5 ·)
    have u5 := (c466 h a5 ·)
    have u6 := (c420 h a5 ·)
    have u7 := (c89 h a0 ·)
    have u8 := (c90 h a0 ·)
    have u9 := (c91 h a0 ·)
    have u10 := (c92 h a0 ·)
    have u11 := (c93 h a0 ·)
    have u12 := (c418 h · u6 u7 u8)
    have u13 := (c570 h · u4 u7 u8 u9 u10 u11)
    have u14 := (c465 h · u5 u7 u8 u9 u10 u11)
    have u15 := yes (c411 h u2 u12 a4 ·)
    have u16 := (c565 h u15 u13 u0 ·)
    have u17 := (c463 h u15 u14 u1 ·)
    have u18 := yes (c605 h u15 a1 ·)
    have u19 := (c560 h · u16)
    have u20 := (c460 h · u17)
    exact c600 h u18 u20 u3 a3 u19

theorem c849 : E m 2 1 3 → E m 0 2 3 → ¬ E m 0 3 5 → W m 476 2 3 → ¬ E m 1 3 4 → E m 3 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c556 h a1 ·)
    have u1 := yes (c397 h a1 ·)
    have u2 := (c14 h a1 ·)
    have u3 := (c571 h a5 ·)
    have u4 := (c420 h a5 ·)
    have u5 := (c95 h a0 ·)
    have u6 := (c96 h a0 ·)
    have u7 := (c97 h a0 ·)
    have u8 := (c98 h a0 ·)
    have u9 := (c99 h a0 ·)
    have u10 := (c418 h · u4 u5 u6)
    have u11 := (c570 h · u3 u5 u6 u7 u8 u9)
    have u12 := yes (c411 h u1 u10 a4 ·)
    have u13 := (c565 h u12 u11 u0 ·)
    have u14 := yes (c539 h u12 a3 ·)
    have u15 := (c560 h · u13)
    exact c535 h u14 u2 a2 u15

theorem c850 : ¬ E m 1 2 3 → ¬ E m 0 3 4 → ¬ E m 2 2 3 → ¬ E m 1 3 4 → E m 3 3 4 → W m 456 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c700 h · a1)
    have u1 := (c841 h · u0 a2 a4)
    have u2 := yes (c771 h · a1 u1)
    have u3 := (c126 h · a4)
    have u4 := (c576 h · u3)
    have u5 := (c575 h · u4 a2)
    have u6 := yes (c552 h a4 ·)
    have u7 := yes (c549 h · u6 a2)
    have u8 := (c122 h · a4)
    have u9 := (c124 h · a4)
    have u10 := yes (c344 h · u8 u9 u3)
    have u11 := yes (c617 h a4 ·)
    have u12 := (c574 h · u5 a0)
    have u13 := yes (c573 h u12 ·)
    have u14 := (c847 h · u13 a0 u2 a3 a5)
    have u15 := (c849 h · u13 u1 u7 a3 a4)
    have u16 := yes (c614 h · u11 u15 a2)
    have u17 := yes (c343 h u14 u10 · u15 a2)
    exact c848 h u17 u16 u13 u1 a3 a4

theorem c851 : ¬ E m 0 2 4 → E m 1 2 3 → ¬ E m 0 3 4 → ¬ E m 2 2 3 → ¬ E m 1 3 4 → E m 3 3 4 → ¬ W m 456 3 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c700 h · a2)
    have u1 := (c841 h · u0 a3 a5)
    have u2 := yes (c771 h · a2 u1)
    have u3 := (c701 h · a0 a2)
    exact c844 h a1 u3 a0 u2 a3 a4 a5 a6

theorem c852 : ¬ E m 0 3 4 → ¬ E m 1 3 4 → E m 3 3 4 → ¬ W m 452 3 4 → W m 456 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c839 h · a1 a2 a3 a4)
    have u1 := (c318 h a2 ·)
    have u2 := (c806 h · a4)
    have u3 := (c805 h · a4)
    have u4 := yes (c700 h · a0)
    have u5 := (c841 h · u4 u0 a2)
    have u6 := yes (c771 h · a0 u5)
    have u7 := yes (c850 h · a0 u0 a1 a2 a4)
    have u8 := (c64 h u7 ·)
    have u9 := yes (c781 h u6 · a1 u8)
    have u10 := (c787 h · u3 u9)
    have u11 := yes (c791 h u9 u2 u10 ·)
    have u12 := (c117 h u11 ·)
    have u13 := (c419 h · a3 u12)
    have u14 := yes (c851 h · u7 a0 u0 a1 a2 u2)
    have u15 := yes (c287 h u14 ·)
    have u16 := yes (c288 h u14 ·)
    have u17 := yes (c398 h u14 ·)
    have u18 := yes (c295 h u7 · u15)
    have u19 := yes (c412 h u17 u13 ·)
    have u20 := (c313 h u11 u1 u18 ·)
    exact c305 h u19 u20 u16

theorem c853 : E m 1 4 5 → ¬ W m 455 2 2 → E m 1 2 3 → ¬ W m 455 1 4 → ¬ W m 470 1 3 → ¬ W m 486 1 4 → ¬ E m 0 4 5 → ¬ E m 0 3 5 → ¬ E m 2 2 3 → ¬ E m 1 3 4 → E m 3 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have u0 := (c50 h a2 ·)
    have u1 := yes (c655 h a10 ·)
    have u2 := yes (c654 h a10 ·)
    have u3 := yes (c617 h a10 ·)
    have u4 := yes (c553 h a10 ·)
    have u5 := yes (c197 h a10 ·)
    have u6 := (c69 h · a0)
    have u7 := (c648 h a0 · a3)
    have u8 := (c187 h a5 · u6 u0 a9)
    have u9 := (c650 h · u1 a1 u7)
    have u10 := (c651 h · u2 u7)
    have u11 := yes (c550 h · u4 u9 u10)
    have u12 := yes (c194 h u8 u5 · u9 u10)
    have u13 := yes (c540 h a0 u11 ·)
    have u14 := (c83 h · u12)
    have u15 := yes (c535 h u13 · a7 a6)
    have u16 := yes (c614 h · u3 u14 a8)
    have u17 := (c593 h u15 ·)
    exact c602 h a2 u16 u17 a4

theorem c854 : ¬ E m 1 3 4 → E m 3 3 4 → ¬ W m 452 3 4 → W m 456 3 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c720 h a1 ·)
    have u1 := yes (c654 h a1 ·)
    have u2 := yes (c617 h a1 ·)
    have u3 := yes (c553 h a1 ·)
    have u4 := yes (c197 h a1 ·)
    have u5 := (c805 h · a3)
    have u6 := (c839 h · a0 a1 a2 a3)
    have u7 := yes (c715 h · u0 u6)
    have u8 := yes (c852 h · a0 a1 a2 a3)
    have u9 := (c25 h u8 ·)
    have u10 := (c33 h u8 ·)
    have u11 := (c176 h u8 ·)
    have u12 := (c594 h u8 ·)
    have u13 := (c640 h u8 ·)
    have u14 := (c641 h u8 ·)
    have u15 := (c698 h u8 ·)
    have u16 := yes (c768 h u8 ·)
    have u17 := yes (c709 h u15 u7 ·)
    have u18 := (c50 h u17 ·)
    have u19 := (c51 h u17 ·)
    have u20 := (c64 h u17 ·)
    have u21 := (c645 h u17 · u13)
    have u22 := (c853 h · u21 u17 u14 u12 u11 u10 u9 u6 a0 a1)
    have u23 := yes (c783 h u16 · u22)
    have u24 := yes (c793 h u23 u5 ·)
    have u25 := (c788 h · u5 u23)
    have u26 := (c105 h · u24)
    have u27 := (c110 h · u24)
    have u28 := yes (c547 h u24 u3 ·)
    have u29 := yes (c194 h · u4 u26 u27 u25)
    have u30 := yes (c543 h · u28 u19 u20 u22)
    have u31 := yes (c187 h u11 u29 · u18 a0)
    have u32 := yes (c535 h u30 · u9 u10)
    have u33 := (c643 h u31 · u14)
    have u34 := (c593 h u32 ·)
    have u35 := (c639 h u32 ·)
    have u36 := (c602 h u17 · u34 u12)
    have u37 := (c646 h u17 · u35 u13)
    have u38 := yes (c614 h u36 u2 · u6)
    exact c649 h u38 u1 u33 u37

theorem c855 : ¬ E m 2 2 3 → E m 1 3 4 → ¬ W m 500 3 2 → W m 492 3 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c63 h · a1)
    have u1 := (c575 h · a2 a0)
    have u2 := yes (c715 h · a3 a0)
    have u3 := (c574 h · u1 u0)
    have u4 := yes (c704 h a1 u2 ·)
    have u5 := yes (c705 h a1 u2 ·)
    have u6 := yes (c573 h u3 ·)
    have u7 := (c698 h · u4)
    have u8 := yes (c701 h u5 · u7)
    exact c13 h u6 u8

theorem c856 : E m 0 2 4 → E m 1 3 4 → ¬ W m 452 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c398 h a0 ·)
    have u1 := (c808 h a0 a1 ·)
    have u2 := yes (c408 h a1 · u0)
    exact c419 h u2 a2 u1

theorem c857 : E m 0 3 5 → ¬ E m 0 2 4 → ¬ W m 452 2 2 → E m 2 2 3 → E m 1 3 4 → W m 470 3 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c70 h · a4)
    have u1 := (c63 h · a4)
    have u2 := (c23 h · a0)
    have u3 := (c40 h · a0)
    have u4 := (c596 h a0 ·)
    have u5 := (c597 h a0 ·)
    have u6 := yes (c400 h · u2 a1 u3)
    have u7 := (c604 h a4 · u4)
    have u8 := yes (c410 h u6 a2 u1 u0 ·)
    have u9 := yes (c609 h a3 a5 · u7)
    exact c603 h u8 u9 u5

theorem c858 : ¬ E m 0 1 3 → ¬ E m 0 2 3 → W m 485 2 4 → W m 486 2 4 → ¬ E m 0 3 4 → ¬ E m 0 2 4 → ¬ W m 337 2 3 → E m 1 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c177 h · a0 a1)
    have u1 := yes (c184 h a7 a3 u0 ·)
    have u2 := yes (c178 h u1 · a5 a4)
    have u3 := yes (c325 h u2 ·)
    have u4 := (c679 h u2 ·)
    have u5 := (c328 h a7 a6 · u3)
    have u6 := yes (c688 h a7 a2 · u4)
    have u7 := (c324 h · u5)
    exact c683 h u6 u7 a0 a1

theorem c859 : E m 0 1 3 → W m 485 2 4 → ¬ E m 0 3 4 → ¬ E m 0 2 4 → ¬ W m 393 2 3 → E m 1 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c7 h a0 ·)
    have u1 := yes (c218 h a0 ·)
    have u2 := (c678 h a0 ·)
    have u3 := (c222 h a5 a4 u1 ·)
    have u4 := yes (c688 h a5 a1 u2 ·)
    have u5 := (c216 h · u3)
    exact c684 h u4 u5 u0 a3 a2

theorem c860 : ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 2 4 → ¬ W m 337 2 3 → ¬ W m 393 2 3 → E m 2 2 3 → E m 1 3 4 → W m 497 3 3 → W m 485 3 4 → W m 476 3 4 → W m 476 3 3 → W m 486 3 4 → ¬ W m 456 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    have u0 := (c100 h a5 ·)
    have u1 := (c87 h a5 ·)
    have u2 := (c75 h a6 ·)
    have u3 := (c65 h a6 ·)
    have u4 := (c63 h · a6)
    have u5 := (c58 h · a6)
    have u6 := (c53 h · a6)
    have u7 := yes (c448 h · a0)
    have u8 := (c449 h · a0)
    have u9 := (c450 h a6 · u8)
    have u10 := yes (c235 h · a0 a1)
    have u11 := yes (c810 h u7 a1 u9 ·)
    have u12 := yes (c239 h a6 · u10)
    have u13 := yes (c793 h u11 a12 ·)
    have u14 := (c823 h · a10 u12)
    have u15 := (c103 h · u13)
    have u16 := (c105 h · u13)
    have u17 := yes (c547 h u13 a9 ·)
    have u18 := yes (c194 h · a11 u16 u1 u0)
    have u19 := yes (c690 h · a8 u15 u16 u1 u0)
    have u20 := (c859 h · u19 a0 a2 a4 a6)
    have u21 := yes (c858 h u20 · u19 u18 a0 a2 a3 a6)
    have u22 := (c14 h u21 ·)
    have u23 := (c336 h u21 ·)
    have u24 := (c337 h u21 ·)
    have u25 := (c535 h · u22 a1 u14)
    have u26 := (c341 h u24 · u6 u5 u4)
    have u27 := yes (c543 h u25 u17 · u3 u2)
    have u28 := yes (c342 h a5 a7 · u26)
    have u29 := (c44 h · u27)
    have u30 := (c46 h · u27)
    exact c340 h u23 u28 u29 u30

theorem c861 : E m 3 3 4 → ¬ W m 452 3 4 → W m 456 3 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c805 h · a2)
    have u1 := (c122 h · a0)
    have u2 := (c124 h · a0)
    have u3 := (c126 h · a0)
    have u4 := yes (c197 h a0 ·)
    have u5 := (c230 h a0 ·)
    have u6 := (c231 h a0 ·)
    have u7 := (c333 h a0 ·)
    have u8 := (c420 h a0 ·)
    have u9 := yes (c552 h a0 ·)
    have u10 := yes (c553 h a0 ·)
    have u11 := yes (c617 h a0 ·)
    have u12 := yes (c692 h a0 ·)
    have u13 := yes (c720 h a0 ·)
    have u14 := yes (c344 h · u1 u2 u3)
    have u15 := (c576 h · u3)
    have u16 := yes (c854 h · a0 a1 a2)
    have u17 := yes (c855 h · u16 u15 u13)
    have u18 := (c87 h u17 ·)
    have u19 := (c100 h u17 ·)
    have u20 := (c227 h u17 u5 ·)
    have u21 := (c332 h u17 u7 ·)
    have u22 := (c413 h u17 u8 ·)
    have u23 := (c856 h · u16 a1)
    have u24 := (c857 h · u23 u22 u17 u16 u11)
    have u25 := yes (c860 h · u24 u23 u21 u20 u17 u16 u14 u12 u10 u9 u4 u0)
    have u26 := (c175 h u25 ·)
    have u27 := (c176 h u25 ·)
    have u28 := yes (c219 h u25 ·)
    have u29 := (c184 h u16 · u26 u27)
    have u30 := yes (c223 h u16 · u28)
    have u31 := yes (c194 h u29 u4 · u18 u19)
    exact c226 h u31 u6 u30

theorem c862 : E m 1 3 4 → W m 492 3 3 → ¬ W m 500 3 2 → ¬ W m 84 3 5 → ¬ W m 488 3 3 → ¬ W m 484 3 3 → ¬ W m 452 3 4 → ¬ W m 456 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c63 h · a0)
    have u1 := (c70 h · a0)
    have u2 := yes (c855 h · a0 a2 a1)
    have u3 := (c856 h · a0 a6)
    have u4 := (c100 h u2 ·)
    have u5 := (c278 h u2 a5 ·)
    have u6 := (c452 h · a4 u4)
    have u7 := (c274 h · u5 u0 u1)
    have u8 := yes (c269 h u7 · u3)
    have u9 := (c22 h u8 ·)
    have u10 := (c23 h u8 ·)
    have u11 := yes (c286 h u8 ·)
    have u12 := yes (c448 h · u9)
    have u13 := yes (c810 h u12 u10 u6 ·)
    have u14 := yes (c299 h a0 · u11)
    have u15 := yes (c793 h u13 a7 ·)
    exact c314 h u15 a3 u14

theorem c863 : E m 2 2 3 → ¬ E m 1 3 4 → W m 476 3 3 → ¬ W m 488 3 3 → W m 472 3 4 → ¬ W m 456 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c100 h a0 ·)
    have u1 := yes (c247 h · a4 u0)
    have u2 := (c452 h · a3 u0)
    have u3 := (c823 h · a2 u1)
    have u4 := (c451 h · u2 a1)
    have u5 := yes (c448 h u4 ·)
    have u6 := (c25 h u5 ·)
    have u7 := (c825 h · u5 a0)
    have u8 := yes (c812 h u5 · a4)
    have u9 := (c773 h · u6 u3)
    have u10 := (c237 h · u6 u3)
    have u11 := yes (c793 h u8 a5 ·)
    have u12 := (c779 h · u8 u9)
    have u13 := (c243 h u10 · u7 u12)
    exact c245 h u11 a4 u13

theorem c864 : E m 0 3 4 → ¬ E m 0 2 4 → W m 492 2 3 → ¬ W m 484 3 3 → W m 472 3 4 → ¬ W m 456 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c22 h · a0)
    have u1 := (c698 h a0 ·)
    have u2 := yes (c812 h a0 · a4)
    have u3 := yes (c269 h · u0 a1)
    have u4 := yes (c709 h u1 a2 ·)
    have u5 := (c788 h · a5 u2)
    have u6 := yes (c272 h u4 · u3)
    exact c281 h u6 a3 u5

theorem c865 : ¬ E m 0 2 4 → ¬ E m 3 4 5 → W m 456 3 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c805 h · a2)
    have u1 := (c421 h · a1)
    have u2 := (c861 h · u1 a2)
    have u3 := yes (c824 h u2 · a1 u0)
    have u4 := (c127 h · u3)
    have u5 := yes (c723 h · u4)
    have u6 := yes (c252 h · u2)
    have u7 := (c453 h · u2)
    have u8 := yes (c554 h u3 ·)
    have u9 := (c284 h · u2)
    have u10 := (c320 h u3 ·)
    have u11 := (c576 h · u4)
    have u12 := (c862 h · u5 u11 u10 u7 u9 u1 u0)
    have u13 := (c863 h · u12 u8 u7 u6 u0)
    have u14 := yes (c715 h · u5 u13)
    have u15 := (c123 h · u3)
    have u16 := (c125 h · u3)
    have u17 := yes (c344 h · u15 u16 u4)
    have u18 := (c864 h · a0 u14 u9 u6 u0)
    have u19 := yes (c448 h · u18)
    have u20 := (c772 h · u18)
    have u21 := (c701 h · a0 u18)
    have u22 := yes (c451 h u19 · u12)
    have u23 := (c784 h u20 · u12)
    have u24 := yes (c452 h u22 u7 ·)
    have u25 := (c816 h · u23 u2 a1)
    have u26 := (c89 h · u24)
    have u27 := (c95 h · u24)
    have u28 := (c787 h u24 u0 ·)
    have u29 := yes (c712 h u24 u5 ·)
    have u30 := yes (c771 h · u18 u25)
    have u31 := yes (c343 h · u17 u26 u27 u13)
    have u32 := yes (c710 h u21 u29 · u12)
    have u33 := yes (c781 h u30 u28 u12 ·)
    have u34 := (c50 h · u32)
    have u35 := (c54 h · u33)
    have u36 := (c59 h · u33)
    have u37 := (c847 h u31 · u34 u30 u12 a2)
    exact c817 h u37 u34 u36 u35 u13 u27 u26

theorem c866 : ¬ E m 3 4 5 → W m 456 3 5 → False :=
  by
    intro a0 a1
    have u0 := (c805 h · a1)
    have u1 := (c421 h · a0)
    have u2 := (c861 h · u1 a1)
    have u3 := yes (c252 h · u2)
    have u4 := (c284 h · u2)
    have u5 := (c453 h · u2)
    have u6 := yes (c824 h u2 · a0 u0)
    have u7 := (c127 h · u6)
    have u8 := (c320 h u6 ·)
    have u9 := yes (c554 h u6 ·)
    have u10 := (c576 h · u7)
    have u11 := yes (c723 h · u7)
    have u12 := (c862 h · u11 u10 u8 u5 u4 u1 u0)
    have u13 := (c863 h · u12 u9 u5 u3 u0)
    have u14 := (c575 h · u10 u13)
    have u15 := yes (c865 h · a0 a1)
    have u16 := (c13 h · u15)
    have u17 := (c31 h u15 ·)
    have u18 := yes (c573 h · u16)
    have u19 := yes (c448 h · u17)
    have u20 := (c772 h · u17)
    have u21 := yes (c574 h u18 u14 ·)
    have u22 := yes (c451 h u19 · u12)
    have u23 := (c784 h u20 · u12)
    have u24 := (c64 h u21 ·)
    have u25 := yes (c452 h u22 u5 ·)
    have u26 := (c816 h · u23 u2 a0)
    have u27 := (c787 h u25 u0 ·)
    have u28 := yes (c771 h · u17 u26)
    exact c781 h u28 u27 u12 u24

theorem c867 : E m 1 3 5 → ¬ E m 1 2 3 → ¬ E m 0 2 3 → E m 2 3 4 → ¬ E m 2 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c95 h · a3)
    have u1 := (c89 h · a3)
    have u2 := (c54 h · a0)
    have u3 := (c59 h · a0)
    exact c817 h a2 a1 u3 u2 a4 u0 u1

theorem c868 : E m 0 2 4 → ¬ W m 164 2 4 → ¬ W m 84 2 4 → ¬ W m 84 2 3 → ¬ W m 456 2 3 → E m 2 3 4 → ¬ E m 0 3 4 → ¬ E m 2 2 3 → ¬ W m 454 3 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c95 h · a5)
    have u1 := (c11 h · a0)
    have u2 := (c13 h · a0)
    have u3 := (c28 h · a0)
    have u4 := yes (c287 h a0 ·)
    have u5 := yes (c288 h a0 ·)
    have u6 := yes (c490 h a0 ·)
    have u7 := yes (c557 h a0 ·)
    have u8 := yes (c573 h · u2)
    have u9 := (c295 h · a3 u4)
    have u10 := (c300 h · a2 u5)
    have u11 := yes (c574 h u8 · u9)
    have u12 := yes (c575 h u11 · a7)
    have u13 := yes (c576 h u12 ·)
    have u14 := yes (c586 h u13 ·)
    have u15 := yes (c584 h · u14 u0 a7)
    have u16 := (c867 h · u9 u2 a5 a7)
    have u17 := (c781 h · a4 u10 u16)
    have u18 := yes (c771 h u17 a6 ·)
    have u19 := (c20 h · u18)
    have u20 := (c37 h · u18)
    have u21 := yes (c559 h u18 ·)
    have u22 := (c578 h · u19 u2)
    have u23 := yes (c493 h · u1 u19 u3 u20)
    have u24 := (c566 h · a1 u7 u21)
    have u25 := yes (c581 h u22 u15 · u9)
    have u26 := yes (c501 h u6 · u24)
    have u27 := yes (c495 h u25 · u23)
    exact c505 h a5 a8 u27 u26

theorem c869 : W m 492 3 3 → ¬ E m 0 2 4 → ¬ W m 388 2 4 → ¬ W m 164 2 4 → ¬ W m 84 2 4 → ¬ W m 84 2 3 → ¬ W m 456 2 3 → E m 2 3 4 → ¬ E m 0 3 4 → ¬ E m 2 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c701 h · a1 a8)
    have u1 := yes (c715 h · a0 a9)
    have u2 := yes (c712 h a7 a0 ·)
    have u3 := (c705 h · u1 u0)
    have u4 := yes (c710 h u0 u2 · u3)
    have u5 := (c298 h u4 a4 ·)
    have u6 := (c564 h u4 a3 ·)
    have u7 := (c752 h u4 a2 ·)
    have u8 := (c290 h · u5)
    have u9 := (c558 h · u6)
    have u10 := yes (c750 h u7 · a1 u9 u8)
    have u11 := (c23 h u10 ·)
    have u12 := yes (c286 h u10 ·)
    have u13 := yes (c771 h · a8 u11)
    have u14 := yes (c781 h u13 a6 u3 ·)
    have u15 := (c818 h · u4 u14 a7)
    have u16 := (c301 h u14 a5 u12 ·)
    have u17 := yes (c555 h · u15)
    have u18 := (c292 h · u16)
    have u19 := yes (c549 h · u17 a9)
    have u20 := (c535 h · u9 u11 u18)
    exact c539 h u14 u19 u20

theorem c870 : E m 0 2 3 → ¬ E m 1 2 4 → ¬ W m 460 3 2 → ¬ W m 84 2 4 → ¬ W m 84 2 3 → ¬ W m 456 2 3 → ¬ E m 2 2 4 → ¬ E m 0 3 4 → ¬ E m 2 2 3 → ¬ W m 84 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c23 h a0 ·)
    have u1 := yes (c286 h a0 ·)
    have u2 := yes (c353 h a0 ·)
    have u3 := yes (c771 h · a7 u0)
    have u4 := (c299 h · a3 u1)
    have u5 := (c296 h · a4 u1)
    have u6 := yes (c781 h u3 a5 u4 ·)
    have u7 := (c81 h · u6)
    have u8 := yes (c302 h u6 · u1)
    have u9 := yes (c368 h u2 · u5 a1 u7)
    have u10 := (c310 h · a9 u8)
    exact c376 h u9 a2 a8 a6 u10

theorem c871 : E m 2 3 4 → ¬ E m 0 3 4 → ¬ E m 2 2 3 → W m 456 3 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c866 h · a3)
    have u1 := (c134 h · u0)
    have u2 := (c135 h · u0)
    have u3 := (c508 h · u1 u2)
    have u4 := (c764 h u0 ·)
    have u5 := (c572 h u0 ·)
    have u6 := (c322 h u0 ·)
    have u7 := (c321 h u0 ·)
    have u8 := (c805 h · a3)
    have u9 := (c109 h · a0)
    have u10 := (c787 h a0 u8 ·)
    have u11 := (c311 h a0 u7 ·)
    have u12 := (c312 h a0 u7 ·)
    have u13 := (c568 h a0 u5 ·)
    have u14 := (c569 h a0 u5 ·)
    have u15 := (c758 h a0 u4 ·)
    have u16 := (c759 h a0 u4 ·)
    have u17 := (c868 h · u14 u12 u11 u10 a0 a1 a2 u3)
    have u18 := (c701 h · u17 a1)
    have u19 := (c869 h · u17 u16 u14 u12 u11 u10 a0 a1 a2)
    have u20 := yes (c723 h u19 ·)
    have u21 := yes (c718 h u20 · u19)
    have u22 := (c283 h u20 ·)
    have u23 := (c380 h u20 ·)
    have u24 := yes (c714 h · u21)
    have u25 := (c280 h · u22 a2 u9)
    have u26 := (c703 h · u24 u18)
    have u27 := (c870 h · u26 u23 u12 u11 u10 u9 a1 a2 u6)
    have u28 := yes (c269 h · u27 u17)
    have u29 := yes (c274 h u28 u25 · u26)
    have u30 := (c295 h u29 u11 ·)
    have u31 := (c563 h u29 u13 ·)
    have u32 := (c751 h u29 u15 ·)
    have u33 := (c290 h · u30)
    have u34 := (c558 h · u31)
    exact c750 h u32 u27 u17 u34 u33

theorem c872 : ¬ E m 0 2 4 → ¬ W m 454 3 2 → W m 487 3 2 → ¬ E m 0 2 3 → ¬ E m 2 3 4 → ¬ E m 0 3 4 → W m 456 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c401 h · a3)
    have u1 := (c270 h · a3)
    have u2 := yes (c448 h · a5)
    have u3 := yes (c866 h · a6)
    have u4 := (c134 h · u3)
    have u5 := (c453 h · u4)
    have u6 := (c452 h · u5 a4)
    have u7 := yes (c451 h u2 u6 ·)
    have u8 := (c70 h · u7)
    have u9 := (c63 h · u7)
    have u10 := (c284 h · u4)
    have u11 := (c133 h · u3)
    have u12 := yes (c285 h · u11 u4)
    have u13 := (c264 h u3 ·)
    have u14 := (c805 h · a6)
    have u15 := (c271 h · a0 a5)
    have u16 := (c402 h · a0 a5)
    have u17 := (c273 h u7 · u1 u15)
    have u18 := (c409 h u7 · u0 u16)
    have u19 := yes (c282 h u17 u12 · a4)
    have u20 := (c110 h u19 ·)
    have u21 := (c261 h u19 u13 ·)
    have u22 := yes (c211 h u19 a2 ·)
    have u23 := (c793 h · u14 u20)
    have u24 := (c259 h u7 u21 ·)
    have u25 := (c260 h u7 u21 ·)
    have u26 := yes (c810 h u2 · u6 u23)
    have u27 := yes (c813 h u6 a5 u18 u23 u10 ·)
    have u28 := (c254 h · u24)
    have u29 := (c255 h · u25)
    have u30 := (c20 h · u26)
    have u31 := (c40 h · u26)
    have u32 := (c399 h u26 ·)
    have u33 := yes (c416 h u19 u27 · u18)
    have u34 := (c202 h · u28 u30 a3)
    have u35 := yes (c494 h · a3 a0 u31)
    have u36 := (c406 h · u33 u32)
    have u37 := yes (c206 h u7 u22 u34 ·)
    have u38 := yes (c500 h u35 · u9 u8 u36)
    have u39 := yes (c203 h u37 u29 · a0 a5)
    have u40 := (c504 h u19 a1 u38 ·)
    have u41 := yes (c488 h u39 ·)
    exact c497 h u7 u40 u41

theorem c873 : E m 0 2 4 → ¬ E m 2 3 4 → W m 488 1 3 → W m 456 3 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c866 h · a3)
    have u1 := (c134 h · u0)
    have u2 := (c453 h · u1)
    have u3 := (c452 h · u2 a1)
    have u4 := yes (c451 h a2 u3 ·)
    have u5 := (c764 h u0 ·)
    have u6 := yes (c745 h u0 ·)
    have u7 := (c321 h u0 ·)
    have u8 := (c805 h · a3)
    have u9 := yes (c288 h a0 ·)
    have u10 := (c735 h a0 ·)
    have u11 := yes (c749 h a0 ·)
    have u12 := (c808 h a0 u4 ·)
    have u13 := yes (c300 h u4 · u9)
    have u14 := yes (c754 h u4 · u11)
    have u15 := (c793 h · u8 u12)
    have u16 := (c309 h · u7 u13)
    have u17 := yes (c762 h u14 u5 u12 ·)
    have u18 := yes (c810 h a2 · u3 u15)
    have u19 := (c104 h · u17)
    have u20 := (c106 h · u17)
    have u21 := (c736 h u18 ·)
    have u22 := yes (c743 h · u6 u19 u20 u16 a1)
    exact c740 h u4 u22 u21 u10

theorem c874 : ¬ E m 0 3 4 → ¬ E m 2 2 3 → W m 456 3 5 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c866 h · a2)
    have u1 := (c134 h · u0)
    have u2 := (c453 h · u1)
    have u3 := (c322 h u0 ·)
    have u4 := (c805 h · a2)
    have u5 := yes (c448 h · a0)
    have u6 := (c871 h · a0 a1 a2)
    have u7 := (c452 h · u2 u6)
    have u8 := yes (c451 h u5 u7 ·)
    have u9 := (c873 h · u6 u5 a2)
    have u10 := (c701 h · u9 a0)
    have u11 := (c705 h u8 · u10)
    have u12 := (c715 h u11 · a1)
    have u13 := yes (c723 h u12 ·)
    have u14 := yes (c213 h u13 ·)
    have u15 := (c507 h u13 ·)
    have u16 := yes (c872 h u9 u15 u14 · u6 a0 a2)
    have u17 := (c23 h u16 ·)
    have u18 := yes (c286 h u16 ·)
    have u19 := yes (c810 h u5 u17 u7 ·)
    have u20 := yes (c299 h u8 · u18)
    have u21 := yes (c793 h u19 u4 ·)
    exact c314 h u21 u3 u20

theorem c875 : E m 0 3 4 → W m 456 3 5 → False :=
  by
    intro a0 a1
    have u0 := yes (c866 h · a1)
    have u1 := yes (c524 h u0 ·)
    have u2 := (c352 h u0 ·)
    have u3 := yes (c249 h u0 ·)
    have u4 := (c805 h · a1)
    have u5 := (c25 h a0 ·)
    have u6 := (c33 h a0 ·)
    have u7 := yes (c345 h a0 ·)
    have u8 := (c513 h a0 ·)
    have u9 := yes (c812 h a0 · u3)
    have u10 := (c773 h · u5 u6)
    have u11 := yes (c793 h u9 u4 ·)
    have u12 := (c779 h · u9 u10)
    have u13 := (c349 h u11 u2 ·)
    have u14 := yes (c522 h u11 u1 ·)
    have u15 := yes (c348 h u7 u13 u12 ·)
    exact c518 h u15 u14 u8

theorem c876 : W m 456 3 5 → False :=
  by
    intro a0
    have u0 := (c805 h · a0)
    have u1 := yes (c866 h · a0)
    have u2 := (c133 h · u1)
    have u3 := (c134 h · u1)
    have u4 := (c322 h u1 ·)
    have u5 := yes (c381 h u1 ·)
    have u6 := yes (c285 h · u2 u3)
    have u7 := (c453 h · u3)
    have u8 := (c875 h · a0)
    have u9 := yes (c448 h · u8)
    have u10 := yes (c874 h u8 · a0)
    have u11 := (c87 h u10 ·)
    have u12 := (c100 h u10 ·)
    have u13 := yes (c378 h · u5 u11 u12)
    have u14 := yes (c282 h · u6 u11 u12)
    have u15 := (c452 h · u7 u12)
    have u16 := (c873 h · u12 u9 a0)
    have u17 := yes (c451 h u9 u15 ·)
    have u18 := (c271 h · u16 u8)
    have u19 := (c360 h · u16 u8)
    have u20 := yes (c273 h u17 u14 · u18)
    have u21 := yes (c365 h u17 u13 · u19)
    have u22 := yes (c270 h u20 ·)
    have u23 := (c356 h · u21)
    have u24 := yes (c286 h u22 ·)
    have u25 := yes (c810 h u9 u23 u15 ·)
    have u26 := yes (c299 h u17 · u24)
    have u27 := yes (c793 h u25 u0 ·)
    exact c314 h u27 u4 u26

theorem c877 : W m 456 2 5 → False :=
  by
    intro a0
    have u0 := (c876 h ·)
    exact c795 h a0 u0

theorem c878 : W m 456 1 5 → False :=
  by
    intro a0
    have u0 := (c877 h ·)
    exact c785 h a0 u0

theorem c879 : E m 0 3 5 → False :=
  by
    intro a0
    have u0 := (c878 h ·)
    exact c769 h a0 u0

theorem c880 : ¬ W m 456 3 4 → E m 2 2 3 → False :=
  by
    intro a0 a1
    have u0 := (c876 h ·)
    have u1 := (c801 h · a0 u0)
    have u2 := (c421 h · u1)
    have u3 := yes (c804 h u0 · u1)
    have u4 := (c127 h · u3)
    have u5 := (c128 h · u3)
    have u6 := (c320 h u3 ·)
    have u7 := yes (c554 h u3 ·)
    have u8 := (c576 h · u4)
    have u9 := yes (c723 h · u4)
    have u10 := yes (c252 h · u5)
    have u11 := (c284 h · u5)
    have u12 := (c453 h · u5)
    have u13 := yes (c863 h a1 · u7 u12 u10 a0)
    exact c862 h u13 u9 u8 u6 u12 u11 u2 a0

theorem c881 : ¬ E m 0 3 4 → E m 2 2 3 → False :=
  by
    intro a0 a1
    have u0 := (c877 h ·)
    have u1 := (c879 h ·)
    have u2 := yes (c880 h · a1)
    have u3 := (c797 h · u2)
    have u4 := (c284 h · u3)
    have u5 := (c278 h a1 u4 ·)
    have u6 := (c100 h a1 ·)
    have u7 := yes (c252 h · u3)
    have u8 := yes (c247 h · u7 u6)
    have u9 := (c101 h a1 ·)
    have u10 := yes (c803 h u2 ·)
    have u11 := yes (c250 h u10 ·)
    have u12 := (c789 h · u2 u0)
    have u13 := yes (c248 h · u11 u9 u12)
    have u14 := yes (c382 h u10 ·)
    have u15 := (c88 h a1 ·)
    have u16 := yes (c379 h · u14 u15 u9 u12)
    have u17 := yes (c794 h · u2 u6)
    have u18 := (c772 h · a0)
    have u19 := yes (c771 h · a0 u1)
    have u20 := (c777 h · u0 u19)
    have u21 := yes (c784 h u18 u17 ·)
    have u22 := (c778 h · u17 u18)
    have u23 := (c63 h · u21)
    have u24 := (c70 h · u21)
    have u25 := yes (c243 h · u13 u20 u22)
    have u26 := (c274 h · u5 u23 u24)
    have u27 := yes (c237 h u25 u1 ·)
    have u28 := (c32 h · u27)
    have u29 := (c357 h u27 ·)
    have u30 := yes (c534 h u27 ·)
    have u31 := (c823 h u27 · u8)
    have u32 := yes (c269 h u26 · u28)
    have u33 := yes (c371 h u29 u16 · u20 u22)
    have u34 := (c544 h a1 u31 ·)
    have u35 := yes (c530 h u32 ·)
    exact c537 h u33 u34 u35 u30

theorem c882 : E m 2 2 3 → False :=
  by
    intro a0
    have u0 := (c100 h a0 ·)
    have u1 := (c101 h a0 ·)
    have u2 := yes (c880 h · a0)
    have u3 := (c797 h · u2)
    have u4 := yes (c803 h u2 ·)
    have u5 := (c135 h · u4)
    have u6 := (c251 h · u3 u5)
    have u7 := (c246 h · u6 u0 u1)
    have u8 := yes (c881 h · a0)
    have u9 := yes (c232 h u8 ·)
    have u10 := yes (c233 h u8 ·)
    have u11 := (c825 h · u8 a0)
    have u12 := yes (c241 h u9 u7 · u11)
    exact c238 h u12 u7 u9 u10

theorem c883 : E m 0 3 4 → ¬ W m 476 3 3 → E m 1 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c876 h ·)
    have u1 := (c552 h · a1)
    have u2 := yes (c555 h a1 ·)
    have u3 := (c121 h u2 ·)
    have u4 := (c554 h · a1)
    have u5 := yes (c804 h u0 u4 ·)
    have u6 := (c130 h · u5)
    have u7 := yes (c199 h · u6 u3 u1)
    have u8 := yes (c285 h · u3 u1)
    have u9 := yes (c213 h u2 ·)
    have u10 := (c175 h a0 ·)
    have u11 := (c176 h a0 ·)
    have u12 := (c200 h a0 ·)
    have u13 := (c201 h a0 ·)
    have u14 := (c267 h a0 ·)
    have u15 := (c268 h a0 ·)
    have u16 := (c183 h a2 · u10)
    have u17 := (c184 h a2 · u10 u11)
    have u18 := (c206 h a2 · u12 u13)
    have u19 := (c273 h a2 · u14 u15)
    have u20 := (c192 h · u7 u16 u17)
    have u21 := (c211 h · u9 u18)
    exact c282 h u19 u8 u21 u20

theorem c884 : ¬ E m 0 2 3 → ¬ W m 484 1 2 → ¬ E m 2 3 4 → ¬ W m 476 3 3 → E m 1 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c879 h ·)
    have u1 := (c882 h ·)
    have u2 := (c883 h · a3 a4)
    have u3 := yes (c359 h · u2 u0)
    have u4 := (c552 h · a3)
    have u5 := (c554 h · a3)
    have u6 := (c383 h · u4 u5)
    have u7 := (c63 h · a4)
    have u8 := (c58 h · a4)
    have u9 := (c53 h · a4)
    have u10 := yes (c269 h a1 a0 ·)
    have u11 := yes (c354 h u10 ·)
    have u12 := yes (c363 h a4 · u3 u11)
    have u13 := yes (c377 h u12 u6 a2 ·)
    have u14 := (c90 h · u13)
    have u15 := (c96 h · u13)
    exact c817 h a0 u7 u8 u9 u1 u15 u14

theorem c885 : ¬ E m 2 2 4 → ¬ E m 2 3 4 → ¬ W m 476 3 3 → E m 1 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c876 h ·)
    have u1 := (c877 h ·)
    have u2 := (c879 h ·)
    have u3 := (c882 h ·)
    have u4 := (c883 h · a2 a3)
    have u5 := yes (c235 h · u4 u2)
    have u6 := (c554 h · a2)
    have u7 := yes (c804 h u0 u6 ·)
    have u8 := yes (c801 h u7 · u0)
    have u9 := (c789 h · u8 u1)
    have u10 := (c552 h · a2)
    have u11 := yes (c555 h a2 ·)
    have u12 := (c121 h u11 ·)
    have u13 := (c130 h · u7)
    have u14 := (c129 h · u7)
    have u15 := yes (c396 h · u14 u13 u12 u10)
    have u16 := (c764 h u7 ·)
    have u17 := yes (c666 h u7 ·)
    have u18 := yes (c732 h u11 ·)
    have u19 := (c283 h u11 ·)
    have u20 := (c251 h · u10 u6)
    have u21 := (c70 h · a3)
    have u22 := (c63 h · a3)
    have u23 := (c280 h · u19 u3 a0)
    have u24 := (c274 h · u23 u22 u21)
    have u25 := yes (c884 h · u24 a1 a2 a3)
    have u26 := (c13 h u25 ·)
    have u27 := (c388 h u25 ·)
    have u28 := (c658 h u25 ·)
    have u29 := yes (c748 h u25 ·)
    have u30 := yes (c753 h a3 · u29)
    have u31 := yes (c762 h u30 u16 u9 ·)
    have u32 := (c104 h · u31)
    have u33 := (c106 h · u31)
    have u34 := yes (c665 h · u17 u32 u33 a0 a1)
    have u35 := yes (c394 h · u15 u32 u33 a0 a1)
    have u36 := yes (c663 h a3 u34 u28 ·)
    have u37 := yes (c389 h a3 u35 u27 ·)
    have u38 := (c659 h · u36)
    have u39 := (c387 h · u37)
    have u40 := yes (c236 h · u38)
    have u41 := (c725 h · u39 u26 u4)
    have u42 := yes (c238 h a3 · u5 u40)
    have u43 := (c727 h a3 · u41)
    have u44 := yes (c246 h u42 u20 a1 ·)
    have u45 := yes (c731 h u43 u18 · u3)
    exact c96 h u45 u44

theorem c886 : E m 2 2 4 → ¬ W m 476 3 3 → E m 1 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c876 h ·)
    have u1 := (c877 h ·)
    have u2 := (c879 h ·)
    have u3 := (c883 h · a1 a2)
    have u4 := yes (c359 h · u3 u2)
    have u5 := yes (c364 h a2 · u4)
    have u6 := yes (c555 h a1 ·)
    have u7 := yes (c551 h u6 · a1)
    have u8 := yes (c548 h · u7)
    have u9 := yes (c541 h · u8)
    have u10 := (c531 h · u9)
    have u11 := (c554 h · a1)
    have u12 := yes (c804 h u0 u11 ·)
    have u13 := yes (c801 h u12 · u0)
    have u14 := (c789 h · u13 u1)
    have u15 := (c481 h u12 ·)
    have u16 := (c351 h u12 ·)
    have u17 := (c264 h u12 ·)
    have u18 := (c380 h u6 ·)
    have u19 := yes (c213 h u6 ·)
    have u20 := (c70 h · a2)
    have u21 := (c63 h · a2)
    have u22 := (c111 h a0 ·)
    have u23 := (c478 h a0 u15 ·)
    have u24 := (c261 h a0 u17 ·)
    have u25 := yes (c211 h a0 u19 ·)
    have u26 := (c372 h a0 u18 · u5)
    have u27 := (c350 h · u16 u14 u22)
    have u28 := (c474 h a2 u23 ·)
    have u29 := (c475 h a2 u23 ·)
    have u30 := (c259 h a2 u24 ·)
    have u31 := (c260 h a2 u24 ·)
    have u32 := (c347 h a2 u27 ·)
    have u33 := (c472 h · u28)
    have u34 := (c473 h · u29)
    have u35 := (c254 h · u30)
    have u36 := (c255 h · u31)
    have u37 := yes (c346 h u32 u3 u2 ·)
    have u38 := yes (c358 h · u33 u34 u10)
    have u39 := (c21 h · u37)
    have u40 := yes (c368 h u38 u26 u21 u20 ·)
    have u41 := (c202 h · u35 u39 u33)
    have u42 := yes (c536 h u40 u8 ·)
    have u43 := yes (c206 h a2 u25 u41 ·)
    have u44 := yes (c535 h u42 u10 u2 ·)
    have u45 := yes (c203 h u43 u36 · u34 u3)
    exact c30 h u45 u44

theorem c887 : ¬ W m 476 3 3 → E m 1 3 4 → False :=
  by
    intro a0 a1
    have u0 := (c876 h ·)
    have u1 := (c882 h ·)
    have u2 := (c70 h · a1)
    have u3 := (c63 h · a1)
    have u4 := (c58 h · a1)
    have u5 := (c53 h · a1)
    have u6 := (c554 h · a0)
    have u7 := yes (c555 h a0 ·)
    have u8 := yes (c804 h u0 u6 ·)
    have u9 := (c380 h u7 ·)
    have u10 := (c321 h u8 ·)
    have u11 := (c322 h u8 ·)
    have u12 := (c883 h · a0 a1)
    have u13 := (c772 h · u12)
    have u14 := (c774 h a1 · u13)
    have u15 := (c886 h · a0 a1)
    have u16 := yes (c885 h u15 · a0 a1)
    have u17 := (c89 h · u16)
    have u18 := (c95 h · u16)
    have u19 := (c311 h u16 u10 ·)
    have u20 := (c312 h u16 u10 ·)
    have u21 := yes (c817 h · u3 u4 u5 u1 u18 u17)
    exact c870 h u21 u2 u9 u20 u19 u14 u15 u12 u1 u11

theorem c888 : E m 2 3 4 → E m 1 3 4 → False :=
  by
    intro a0 a1
    have u0 := (c879 h ·)
    have u1 := (c882 h ·)
    have u2 := (c75 h a1 ·)
    have u3 := (c65 h a1 ·)
    have u4 := yes (c887 h · a1)
    have u5 := yes (c549 h · u4 u1)
    have u6 := yes (c538 h a1 u5 ·)
    have u7 := (c533 h · u6)
    have u8 := (c237 h · u0 u7)
    have u9 := (c243 h u8 · u3 u2)
    have u10 := (c63 h · a1)
    have u11 := (c58 h · a1)
    have u12 := (c53 h · a1)
    have u13 := (c89 h · a0)
    have u14 := (c95 h · a0)
    have u15 := (c102 h a0 ·)
    have u16 := (c112 h a0 ·)
    have u17 := yes (c817 h · u10 u11 u12 u1 u14 u13)
    have u18 := (c248 h u9 · u15 u16)
    have u19 := yes (c397 h u17 ·)
    have u20 := (c250 h · u18)
    have u21 := yes (c407 h a1 · u19)
    have u22 := (c421 h · u20)
    exact c419 h u21 u22 u16

theorem c889 : E m 0 2 3 → E m 1 3 4 → False :=
  by
    intro a0 a1
    have u0 := (c882 h ·)
    have u1 := (c876 h ·)
    have u2 := (c879 h ·)
    have u3 := (c888 h · a1)
    have u4 := yes (c887 h · a1)
    have u5 := yes (c549 h · u4 u0)
    have u6 := yes (c538 h a1 u5 ·)
    have u7 := (c533 h · u6)
    have u8 := yes (c236 h · u7)
    have u9 := (c75 h a1 ·)
    have u10 := (c65 h a1 ·)
    have u11 := (c13 h a0 ·)
    have u12 := (c14 h a0 ·)
    have u13 := (c22 h a0 ·)
    have u14 := (c657 h a0 ·)
    have u15 := (c658 h a0 ·)
    have u16 := (c701 h · u11 u13)
    have u17 := (c535 h · u12 u2 u7)
    have u18 := (c772 h · u13)
    have u19 := yes (c235 h · u13 u2)
    have u20 := (c662 h a1 · u15)
    have u21 := (c705 h a1 · u16)
    have u22 := (c774 h a1 · u18)
    have u23 := yes (c238 h a1 · u19 u8)
    have u24 := (c715 h u21 · u0)
    have u25 := (c792 h u22 ·)
    have u26 := (c720 h · u24)
    have u27 := (c799 h · u25 u1)
    have u28 := yes (c804 h u1 u27 ·)
    have u29 := (c251 h · u26 u27)
    have u30 := (c265 h u28 ·)
    have u31 := yes (c667 h u28 ·)
    have u32 := yes (c246 h u23 u29 u3 ·)
    have u33 := yes (c546 h u32 u4 ·)
    have u34 := (c263 h u32 u30 ·)
    have u35 := yes (c664 h u32 u31 u20 ·)
    have u36 := yes (c543 h u17 u33 · u10 u9)
    have u37 := (c258 h u36 u34 ·)
    have u38 := yes (c661 h u36 u35 u14 ·)
    have u39 := (c256 h · u37)
    have u40 := (c656 h · u38)
    exact c660 h u38 u39 u40 u12 u2 u7

theorem c890 : E m 1 3 4 → False :=
  by
    intro a0
    have u0 := (c879 h ·)
    have u1 := (c876 h ·)
    have u2 := (c882 h ·)
    have u3 := (c53 h · a0)
    have u4 := (c58 h · a0)
    have u5 := (c63 h · a0)
    have u6 := (c65 h a0 ·)
    have u7 := (c75 h a0 ·)
    have u8 := yes (c887 h · a0)
    have u9 := yes (c549 h · u8 u2)
    have u10 := yes (c538 h a0 u9 ·)
    have u11 := (c533 h · u10)
    have u12 := (c237 h · u0 u11)
    have u13 := (c243 h u12 · u6 u7)
    have u14 := (c889 h · a0)
    have u15 := yes (c573 h · u14)
    have u16 := yes (c574 h u15 · u5)
    have u17 := yes (c575 h u16 · u2)
    have u18 := yes (c576 h u17 ·)
    have u19 := (c126 h u18 ·)
    have u20 := (c127 h u18 ·)
    have u21 := yes (c252 h · u19)
    have u22 := yes (c804 h u1 u20 ·)
    have u23 := (c245 h · u21 u13)
    have u24 := yes (c250 h u22 ·)
    have u25 := yes (c248 h u13 u24 · u23)
    have u26 := (c90 h · u25)
    have u27 := (c96 h · u25)
    exact c817 h u14 u5 u4 u3 u2 u27 u26

theorem c891 : E m 2 3 5 → W m 494 3 3 → W m 493 3 3 → ¬ E m 1 2 3 → ¬ W m 494 1 3 → ¬ W m 493 1 3 → ¬ W m 321 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c882 h ·)
    have u1 := (c90 h · a0)
    have u2 := (c96 h · a0)
    have u3 := (c262 h a0 a6 ·)
    have u4 := yes (c486 h · a2 u1 u2 u0)
    have u5 := yes (c731 h · a1 u2 u0)
    have u6 := yes (c728 h a4 u5 · a3)
    have u7 := yes (c485 h u6 u4 · a5)
    have u8 := (c257 h u6 u3 ·)
    have u9 := yes (c484 h u7 ·)
    exact c253 h u9 u8

theorem c892 : E m 0 0 1 → ¬ E m 1 1 4 → ¬ W m 230 2 1 → ¬ W m 453 2 1 → ¬ W m 481 2 1 → ¬ E m 1 1 3 → ¬ E m 0 2 4 → ¬ E m 0 1 4 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c0 h a0 ·)
    have u1 := (c1 h a0 ·)
    have u2 := (c2 h a0 ·)
    have u3 := (c3 h a0 ·)
    have u4 := (c4 h a0 ·)
    have u5 := yes (c385 h a0 ·)
    have u6 := yes (c467 h a0 ·)
    have u7 := yes (c515 h · u0 a8 a7 u1 u2 u3 u4)
    have u8 := yes (c390 h u5 a4 · a5 a1)
    have u9 := (c469 h u8 a3 u6 ·)
    have u10 := (c516 h u8 a2 u7 ·)
    have u11 := yes (c468 h u9 a9 a6 ·)
    exact c512 h u11 u10

theorem c893 : E m 3 4 5 → ¬ E m 0 2 3 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c876 h ·)
    have u1 := (c890 h ·)
    have u2 := (c882 h ·)
    have u3 := yes (c573 h · a1)
    have u4 := (c134 h · a0)
    have u5 := (c135 h · a0)
    have u6 := (c265 h a0 ·)
    have u7 := yes (c801 h a0 · u0)
    have u8 := (c284 h · u4)
    have u9 := (c395 h · u4)
    have u10 := (c251 h · u4 u5)
    have u11 := (c471 h · u4 u5)
    have u12 := yes (c794 h · u7 a2)
    have u13 := (c281 h · u8 a2)
    have u14 := (c393 h · u9 a2)
    have u15 := yes (c784 h · u12 u1)
    have u16 := (c391 h · u14 u1)
    have u17 := yes (c772 h u15 ·)
    have u18 := (c386 h · u16)
    have u19 := (c19 h · u17)
    have u20 := (c26 h · u17)
    have u21 := (c29 h · u17)
    have u22 := (c31 h · u17)
    have u23 := (c200 h u17 ·)
    have u24 := (c201 h u17 ·)
    have u25 := yes (c232 h u17 ·)
    have u26 := (c483 h u17 ·)
    have u27 := (c724 h u17 ·)
    have u28 := (c153 h · u18 u19 a1)
    have u29 := yes (c269 h · a1 u22)
    have u30 := (c272 h · u13 u29)
    have u31 := yes (c574 h u3 · u30)
    have u32 := yes (c575 h u31 · u2)
    have u33 := yes (c576 h u32 ·)
    have u34 := (c141 h u33 ·)
    have u35 := (c149 h u33 ·)
    have u36 := yes (c158 h u33 ·)
    have u37 := yes (c214 h u33 ·)
    have u38 := yes (c487 h u33 ·)
    have u39 := (c523 h u33 ·)
    have u40 := yes (c732 h u33 ·)
    have u41 := (c891 h · u40 u38 u30 u27 u26 u6)
    have u42 := (c246 h · u10 a2 u41)
    have u43 := yes (c241 h u25 u42 u1 ·)
    have u44 := (c54 h · u43)
    have u45 := (c59 h · u43)
    have u46 := (c728 h u27 · u45 u30)
    have u47 := (c155 h u28 · u44 u45 u30)
    have u48 := (c207 h u23 · u44 u45 u30)
    have u49 := yes (c731 h u46 u40 · u2)
    have u50 := (c147 h u49 u35 ·)
    have u51 := yes (c209 h u49 u37 · u48)
    have u52 := yes (c156 h u49 u36 · u47)
    have u53 := (c392 h u49 u9 ·)
    have u54 := (c470 h u49 u11 ·)
    have u55 := (c140 h u49 u34 ·)
    have u56 := (c520 h u49 u39 ·)
    have u57 := (c204 h · u51 u24)
    have u58 := (c892 h · u57 u56 u54 u53 u45 u22 u21 u19 a1)
    have u59 := (c152 h · u58)
    have u60 := yes (c154 h u59 u52 ·)
    have u61 := (c139 h u60 u55 ·)
    have u62 := (c145 h u60 u50 ·)
    have u63 := (c137 h · u61)
    have u64 := (c138 h · u61)
    have u65 := (c143 h · u62)
    exact c144 h u62 u58 u63 u18 u20 u65 u64

theorem c894 : E m 3 3 5 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1
    have u0 := (c876 h ·)
    have u1 := (c890 h ·)
    have u2 := (c128 h · a0)
    have u3 := yes (c799 h a0 · u0)
    have u4 := (c453 h · u2)
    have u5 := yes (c792 h · u3)
    have u6 := (c452 h · u4 a1)
    have u7 := yes (c782 h · u5)
    have u8 := (c451 h · u6 u1)
    have u9 := (c767 h · u7)
    exact c448 h u8 u9

theorem c895 : ¬ E m 2 3 4 → False :=
  by
    intro a0
    have u0 := (c876 h ·)
    have u1 := (c890 h ·)
    have u2 := (c894 h · a0)
    have u3 := yes (c804 h u0 u2 ·)
    have u4 := yes (c801 h u3 · u0)
    have u5 := yes (c893 h u3 · a0)
    have u6 := yes (c794 h · u4 a0)
    have u7 := (c22 h u5 ·)
    have u8 := yes (c784 h · u6 u1)
    exact c772 h u8 u7

theorem c896 : E m 2 3 5 → False :=
  by
    intro a0
    have u0 := yes (c895 h ·)
    exact c102 h u0 a0

theorem c897 : E m 2 4 5 → False :=
  by
    intro a0
    have u0 := yes (c895 h ·)
    exact c112 h u0 a0

theorem c898 : E m 0 2 3 → ¬ E m 0 3 4 → False :=
  by
    intro a0 a1
    have u0 := (c876 h ·)
    have u1 := (c879 h ·)
    have u2 := (c877 h ·)
    have u3 := (c890 h ·)
    have u4 := yes (c895 h ·)
    have u5 := yes (c771 h · a1 u1)
    have u6 := (c777 h · u2 u5)
    have u7 := yes (c781 h u5 · u3 u6)
    have u8 := yes (c787 h u4 · u7)
    have u9 := yes (c803 h u8 ·)
    have u10 := (c764 h u9 ·)
    have u11 := (c758 h u4 u10 ·)
    have u12 := (c321 h u9 ·)
    have u13 := (c311 h u4 u12 ·)
    have u14 := yes (c359 h · a1 u1)
    have u15 := yes (c369 h u14 · u3 u6)
    have u16 := (c772 h · a1)
    have u17 := (c784 h u16 · u3)
    have u18 := (c786 h u4 · u17)
    have u19 := (c799 h · u18 u0)
    have u20 := (c797 h · u8)
    have u21 := (c383 h · u20 u19)
    have u22 := (c374 h u4 u21 u15 ·)
    have u23 := yes (c445 h u9 ·)
    have u24 := (c13 h a0 ·)
    have u25 := (c15 h a0 ·)
    have u26 := (c24 h a0 ·)
    have u27 := yes (c286 h a0 ·)
    have u28 := yes (c353 h a0 ·)
    have u29 := yes (c748 h a0 ·)
    have u30 := (c429 h · u24 a1)
    have u31 := (c362 h · u22 u28)
    have u32 := yes (c756 h u29 u11 u3 u6 ·)
    have u33 := (c439 h u30 · u31 u3)
    have u34 := (c303 h u32 u13 u27 ·)
    have u35 := yes (c442 h u4 u23 · u33)
    have u36 := (c293 h · u34)
    have u37 := (c294 h · u34)
    have u38 := yes (c436 h u32 u35 ·)
    exact c431 h u38 u25 u26 u36 u37

theorem c899 : E m 1 2 3 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c890 h ·)
    have u1 := (c879 h ·)
    have u2 := (c877 h ·)
    have u3 := yes (c895 h ·)
    have u4 := (c898 h · a2)
    have u5 := yes (c771 h · a2 u1)
    have u6 := (c777 h · u2 u5)
    have u7 := yes (c781 h u5 · u0 u6)
    have u8 := yes (c787 h u3 · u7)
    have u9 := yes (c803 h u8 ·)
    have u10 := (c764 h u9 ·)
    have u11 := (c758 h u3 u10 ·)
    have u12 := (c572 h u9 ·)
    have u13 := (c568 h u3 u12 ·)
    have u14 := (c321 h u9 ·)
    have u15 := (c311 h u3 u14 ·)
    have u16 := (c295 h a0 u15 ·)
    have u17 := (c563 h a0 u13 ·)
    have u18 := (c751 h a0 u11 ·)
    have u19 := (c290 h · u16)
    have u20 := (c558 h · u17)
    exact c750 h u18 u4 a1 u20 u19

theorem c900 : ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  by
    intro a0 a1
    have u0 := (c879 h ·)
    have u1 := (c877 h ·)
    have u2 := yes (c895 h ·)
    have u3 := (c890 h ·)
    have u4 := (c898 h · a1)
    have u5 := (c270 h · u4)
    have u6 := yes (c771 h · a1 u0)
    have u7 := (c777 h · u1 u6)
    have u8 := yes (c781 h u6 · u3 u7)
    have u9 := yes (c787 h u2 · u8)
    have u10 := yes (c803 h u9 ·)
    have u11 := (c764 h u10 ·)
    have u12 := (c759 h u2 u11 ·)
    have u13 := (c572 h u10 ·)
    have u14 := (c569 h u2 u13 ·)
    have u15 := (c321 h u10 ·)
    have u16 := (c312 h u2 u15 ·)
    have u17 := (c797 h · u9)
    have u18 := (c133 h · u10)
    have u19 := yes (c285 h · u18 u17)
    have u20 := (c271 h · a0 a1)
    have u21 := (c899 h · a0 a1)
    have u22 := (c276 h u5 · u21)
    have u23 := yes (c279 h u2 u19 u22 ·)
    have u24 := yes (c277 h u20 u23 · u3)
    have u25 := (c298 h u24 u16 ·)
    have u26 := (c564 h u24 u14 ·)
    have u27 := (c752 h u24 u12 ·)
    have u28 := (c290 h · u25)
    have u29 := (c558 h · u26)
    exact c750 h u27 u4 a0 u29 u28

theorem c901 : E m 0 0 5 → ¬ W m 164 1 5 → False :=
  by
    intro a0 a1
    have u0 := (c561 h · a1)
    have u1 := (c34 h a0 ·)
    have u2 := (c35 h a0 ·)
    exact c562 h a1 u1 u0 u2

theorem c902 : ¬ E m 0 3 4 → False :=
  by
    intro a0
    have u0 := (c877 h ·)
    have u1 := (c890 h ·)
    have u2 := (c876 h ·)
    have u3 := yes (c895 h ·)
    have u4 := (c896 h ·)
    have u5 := (c897 h ·)
    have u6 := (c879 h ·)
    have u7 := (c772 h · a0)
    have u8 := yes (c359 h · a0 u6)
    have u9 := yes (c771 h · a0 u6)
    have u10 := (c784 h u7 · u1)
    have u11 := (c777 h · u0 u9)
    have u12 := yes (c781 h u9 · u1 u11)
    have u13 := (c786 h u3 · u10)
    have u14 := yes (c369 h u8 · u1 u11)
    have u15 := yes (c787 h u3 · u12)
    have u16 := (c799 h · u13 u2)
    have u17 := (c797 h · u15)
    have u18 := yes (c803 h u15 ·)
    have u19 := (c383 h · u17 u16)
    have u20 := (c322 h u18 ·)
    have u21 := (c572 h u18 ·)
    have u22 := yes (c746 h u18 ·)
    have u23 := (c765 h u18 ·)
    have u24 := (c374 h u3 u19 u14 ·)
    have u25 := (c569 h u3 u21 ·)
    have u26 := yes (c900 h · a0)
    have u27 := (c16 h u26 ·)
    have u28 := (c32 h u26 ·)
    have u29 := yes (c288 h u26 ·)
    have u30 := yes (c354 h u26 ·)
    have u31 := yes (c557 h u26 ·)
    have u32 := (c735 h u26 ·)
    have u33 := yes (c749 h u26 ·)
    have u34 := yes (c370 h u30 u24 ·)
    have u35 := yes (c305 h u34 · u29)
    have u36 := (c566 h u34 u25 u31 ·)
    have u37 := yes (c755 h u34 · u33)
    have u38 := (c310 h · u20 u35)
    have u39 := yes (c763 h u37 u23 ·)
    have u40 := (c114 h · u39)
    have u41 := (c116 h · u39)
    have u42 := yes (c744 h · u22 u40 u41 u38 u4 u5)
    have u43 := (c901 h · u36)
    have u44 := yes (c741 h u34 u42 u32 ·)
    have u45 := (c734 h · u44)
    exact c738 h u44 u43 u45 u27 u6 u28

theorem c903 : E m 0 2 3 → False :=
  by
    intro a0
    have u0 := yes (c902 h ·)
    exact c22 h a0 u0

theorem c904 : E m 0 4 5 → False :=
  by
    intro a0
    have u0 := yes (c902 h ·)
    exact c33 h u0 a0

theorem c905 : W m 456 1 3 → False :=
  by
    intro a0
    have u0 := yes (c902 h ·)
    exact c767 h u0 a0

theorem c906 : ¬ W m 456 1 4 → False :=
  by
    intro a0
    have u0 := yes (c902 h ·)
    exact c768 h u0 a0

theorem c907 : W m 472 1 5 → False :=
  by
    intro a0
    have u0 := (c904 h ·)
    have u1 := (c879 h ·)
    exact c237 h a0 u1 u0

theorem c908 : W m 456 2 3 → False :=
  by
    intro a0
    have u0 := (c905 h ·)
    exact c782 h u0 a0

theorem c909 : E m 1 4 5 → False :=
  by
    intro a0
    have u0 := yes (c906 h ·)
    have u1 := (c877 h ·)
    exact c780 h a0 u1 u0

theorem c910 : W m 456 3 3 → False :=
  by
    intro a0
    have u0 := (c908 h ·)
    exact c792 h u0 a0

theorem c911 : E m 3 3 5 → False :=
  by
    intro a0
    have u0 := (c910 h ·)
    have u1 := (c876 h ·)
    exact c799 h a0 u0 u1

theorem c912 : ¬ E m 3 4 5 → False :=
  by
    intro a0
    have u0 := (c911 h ·)
    have u1 := (c876 h ·)
    exact c804 h u1 u0 a0

theorem c913 : ¬ W m 472 3 5 → False :=
  by
    intro a0
    have u0 := yes (c912 h ·)
    exact c250 h u0 a0

theorem c914 : ¬ W m 472 2 5 → False :=
  by
    intro a0
    have u0 := yes (c913 h ·)
    have u1 := (c896 h ·)
    have u2 := (c897 h ·)
    exact c248 h a0 u0 u1 u2

theorem c915 : ¬ E m 1 3 5 → False :=
  by
    intro a0
    have u0 := yes (c914 h ·)
    have u1 := (c909 h ·)
    have u2 := (c907 h ·)
    exact c243 h u2 u0 a0 u1

theorem c916 : E m 1 2 3 → False :=
  by
    intro a0
    have u0 := yes (c915 h ·)
    exact c64 h a0 u0

theorem c917 : False :=
  by
    have u0 := yes (c915 h ·)
    have u1 := (c916 h ·)
    have u2 := (c903 h ·)
    have u3 := yes (c895 h ·)
    have u4 := (c882 h ·)
    exact c867 h u0 u1 u2 u3 u4

end DepthNineCase07

theorem Bounds.d9_prefix_07 : Bounds.d9_prefix_07.Statement := fun _ => DepthNineCase07.c917
