import Bounds.DepthNineStatements
open NinePrefix
namespace DepthNineCase10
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

private theorem finalYes {m : Layers} (h : (CompletesAt 10) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 10 x = r) (hi : i < 9) (one : outputOne x i) : W m r 4 i := by
  subst r
  exact (h x hx i hi).mpr one

private theorem finalNo {m : Layers} (h : (CompletesAt 10) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 10 x = r) (hi : i < 9) (zero : ¬ outputOne x i) : ¬ W m r 4 i := by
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
private theorem f0 (h : (CompletesAt 10) m) : ¬ W m 489 4 2 :=
  finalNo h (x := 303) (by decide) (by decide) (by decide) (by decide)

private theorem f1 (h : (CompletesAt 10) m) : W m 489 4 3 :=
  finalYes h (x := 303) (by decide) (by decide) (by decide) (by decide)

private theorem f2 (h : (CompletesAt 10) m) : W m 502 4 2 :=
  finalYes h (x := 223) (by decide) (by decide) (by decide) (by decide)

private theorem f3 (h : (CompletesAt 10) m) : ¬ W m 502 4 1 :=
  finalNo h (x := 223) (by decide) (by decide) (by decide) (by decide)

private theorem f4 (h : (CompletesAt 10) m) : ¬ W m 499 4 1 :=
  finalNo h (x := 415) (by decide) (by decide) (by decide) (by decide)

private theorem f5 (h : (CompletesAt 10) m) : W m 499 4 2 :=
  finalYes h (x := 415) (by decide) (by decide) (by decide) (by decide)

private theorem f6 (h : (CompletesAt 10) m) : ¬ W m 493 4 1 :=
  finalNo h (x := 367) (by decide) (by decide) (by decide) (by decide)

private theorem f7 (h : (CompletesAt 10) m) : W m 493 4 2 :=
  finalYes h (x := 367) (by decide) (by decide) (by decide) (by decide)

private theorem f8 (h : (CompletesAt 10) m) : ¬ W m 505 4 1 :=
  finalNo h (x := 319) (by decide) (by decide) (by decide) (by decide)

private theorem f9 (h : (CompletesAt 10) m) : W m 505 4 2 :=
  finalYes h (x := 319) (by decide) (by decide) (by decide) (by decide)

private theorem f10 (h : (CompletesAt 10) m) : W m 503 4 1 :=
  finalYes h (x := 479) (by decide) (by decide) (by decide) (by decide)

private theorem f11 (h : (CompletesAt 10) m) : ¬ W m 297 4 3 :=
  finalNo h (x := 297) (by decide) (by decide) (by decide) (by decide)

private theorem f12 (h : (CompletesAt 10) m) : ¬ W m 297 4 4 :=
  finalNo h (x := 297) (by decide) (by decide) (by decide) (by decide)

private theorem f13 (h : (CompletesAt 10) m) : ¬ W m 437 4 2 :=
  finalNo h (x := 349) (by decide) (by decide) (by decide) (by decide)

private theorem f14 (h : (CompletesAt 10) m) : ¬ W m 228 4 3 :=
  finalNo h (x := 78) (by decide) (by decide) (by decide) (by decide)

private theorem f15 (h : (CompletesAt 10) m) : ¬ W m 435 4 2 :=
  finalNo h (x := 411) (by decide) (by decide) (by decide) (by decide)

private theorem f16 (h : (CompletesAt 10) m) : ¬ W m 449 4 3 :=
  finalNo h (x := 263) (by decide) (by decide) (by decide) (by decide)

private theorem f17 (h : (CompletesAt 10) m) : ¬ W m 449 4 4 :=
  finalNo h (x := 263) (by decide) (by decide) (by decide) (by decide)

private theorem f18 (h : (CompletesAt 10) m) : ¬ W m 484 4 3 :=
  finalNo h (x := 79) (by decide) (by decide) (by decide) (by decide)

private theorem f19 (h : (CompletesAt 10) m) : W m 484 4 4 :=
  finalYes h (x := 79) (by decide) (by decide) (by decide) (by decide)

private theorem f20 (h : (CompletesAt 10) m) : ¬ W m 497 4 2 :=
  finalNo h (x := 287) (by decide) (by decide) (by decide) (by decide)

private theorem f21 (h : (CompletesAt 10) m) : ¬ W m 385 4 5 :=
  finalNo h (x := 259) (by decide) (by decide) (by decide) (by decide)

private theorem f22 (h : (CompletesAt 10) m) : ¬ W m 385 4 3 :=
  finalNo h (x := 259) (by decide) (by decide) (by decide) (by decide)

private theorem f23 (h : (CompletesAt 10) m) : ¬ W m 273 4 3 :=
  finalNo h (x := 273) (by decide) (by decide) (by decide) (by decide)

private theorem f24 (h : (CompletesAt 10) m) : ¬ W m 273 4 4 :=
  finalNo h (x := 273) (by decide) (by decide) (by decide) (by decide)

private theorem f25 (h : (CompletesAt 10) m) : ¬ W m 164 4 5 :=
  finalNo h (x := 76) (by decide) (by decide) (by decide) (by decide)

private theorem f26 (h : (CompletesAt 10) m) : ¬ W m 180 4 3 :=
  finalNo h (x := 92) (by decide) (by decide) (by decide) (by decide)

private theorem f27 (h : (CompletesAt 10) m) : ¬ W m 257 4 6 :=
  finalNo h (x := 257) (by decide) (by decide) (by decide) (by decide)

private theorem f28 (h : (CompletesAt 10) m) : ¬ W m 313 4 2 :=
  finalNo h (x := 313) (by decide) (by decide) (by decide) (by decide)

private theorem f29 (h : (CompletesAt 10) m) : ¬ W m 313 4 3 :=
  finalNo h (x := 313) (by decide) (by decide) (by decide) (by decide)

private theorem f30 (h : (CompletesAt 10) m) : ¬ W m 421 4 3 :=
  finalNo h (x := 333) (by decide) (by decide) (by decide) (by decide)

private theorem f31 (h : (CompletesAt 10) m) : ¬ W m 501 4 1 :=
  finalNo h (x := 351) (by decide) (by decide) (by decide) (by decide)

private theorem f32 (h : (CompletesAt 10) m) : W m 501 4 2 :=
  finalYes h (x := 351) (by decide) (by decide) (by decide) (by decide)

private theorem f33 (h : (CompletesAt 10) m) : ¬ W m 488 4 3 :=
  finalNo h (x := 47) (by decide) (by decide) (by decide) (by decide)

private theorem f34 (h : (CompletesAt 10) m) : W m 444 4 3 :=
  finalYes h (x := 125) (by decide) (by decide) (by decide) (by decide)

private theorem f35 (h : (CompletesAt 10) m) : ¬ W m 146 4 4 :=
  finalNo h (x := 146) (by decide) (by decide) (by decide) (by decide)

private theorem f36 (h : (CompletesAt 10) m) : ¬ W m 146 4 5 :=
  finalNo h (x := 146) (by decide) (by decide) (by decide) (by decide)

private theorem f37 (h : (CompletesAt 10) m) : ¬ W m 210 4 3 :=
  finalNo h (x := 150) (by decide) (by decide) (by decide) (by decide)

private theorem f38 (h : (CompletesAt 10) m) : ¬ W m 210 4 4 :=
  finalNo h (x := 150) (by decide) (by decide) (by decide) (by decide)

private theorem f39 (h : (CompletesAt 10) m) : ¬ W m 500 4 2 :=
  finalNo h (x := 95) (by decide) (by decide) (by decide) (by decide)

private theorem f40 (h : (CompletesAt 10) m) : W m 500 4 3 :=
  finalYes h (x := 95) (by decide) (by decide) (by decide) (by decide)

private theorem f41 (h : (CompletesAt 10) m) : ¬ W m 403 4 3 :=
  finalNo h (x := 403) (by decide) (by decide) (by decide) (by decide)

private theorem f42 (h : (CompletesAt 10) m) : ¬ W m 506 4 1 :=
  finalNo h (x := 191) (by decide) (by decide) (by decide) (by decide)

private theorem f43 (h : (CompletesAt 10) m) : ¬ W m 178 4 3 :=
  finalNo h (x := 154) (by decide) (by decide) (by decide) (by decide)

private theorem f44 (h : (CompletesAt 10) m) : ¬ W m 178 4 4 :=
  finalNo h (x := 154) (by decide) (by decide) (by decide) (by decide)

private theorem f45 (h : (CompletesAt 10) m) : ¬ W m 428 4 3 :=
  finalNo h (x := 109) (by decide) (by decide) (by decide) (by decide)

private theorem f46 (h : (CompletesAt 10) m) : ¬ W m 429 4 2 :=
  finalNo h (x := 365) (by decide) (by decide) (by decide) (by decide)

private theorem f47 (h : (CompletesAt 10) m) : ¬ W m 312 4 4 :=
  finalNo h (x := 57) (by decide) (by decide) (by decide) (by decide)

private theorem f48 (h : (CompletesAt 10) m) : W m 312 4 5 :=
  finalYes h (x := 57) (by decide) (by decide) (by decide) (by decide)

private theorem f49 (h : (CompletesAt 10) m) : W m 492 4 3 :=
  finalYes h (x := 111) (by decide) (by decide) (by decide) (by decide)

private theorem f50 (h : (CompletesAt 10) m) : ¬ W m 492 4 2 :=
  finalNo h (x := 111) (by decide) (by decide) (by decide) (by decide)

private theorem f51 (h : (CompletesAt 10) m) : ¬ W m 481 4 3 :=
  finalNo h (x := 271) (by decide) (by decide) (by decide) (by decide)

private theorem f52 (h : (CompletesAt 10) m) : ¬ W m 465 4 3 :=
  finalNo h (x := 279) (by decide) (by decide) (by decide) (by decide)

private theorem f53 (h : (CompletesAt 10) m) : ¬ W m 402 4 3 :=
  finalNo h (x := 147) (by decide) (by decide) (by decide) (by decide)

private theorem f54 (h : (CompletesAt 10) m) : ¬ W m 402 4 4 :=
  finalNo h (x := 147) (by decide) (by decide) (by decide) (by decide)

private theorem f55 (h : (CompletesAt 10) m) : ¬ W m 498 4 2 :=
  finalNo h (x := 159) (by decide) (by decide) (by decide) (by decide)

private theorem f56 (h : (CompletesAt 10) m) : W m 498 4 3 :=
  finalYes h (x := 159) (by decide) (by decide) (by decide) (by decide)

private theorem f57 (h : (CompletesAt 10) m) : W m 507 4 1 :=
  finalYes h (x := 447) (by decide) (by decide) (by decide) (by decide)

private theorem f58 (h : (CompletesAt 10) m) : ¬ W m 485 4 2 :=
  finalNo h (x := 335) (by decide) (by decide) (by decide) (by decide)

private theorem f59 (h : (CompletesAt 10) m) : ¬ W m 289 4 4 :=
  finalNo h (x := 265) (by decide) (by decide) (by decide) (by decide)

private theorem f60 (h : (CompletesAt 10) m) : ¬ W m 466 4 3 :=
  finalNo h (x := 151) (by decide) (by decide) (by decide) (by decide)

private theorem f61 (h : (CompletesAt 10) m) : ¬ W m 509 4 0 :=
  finalNo h (x := 383) (by decide) (by decide) (by decide) (by decide)

private theorem b0 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 4) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) (a3 : ¬ E m t 0 3) (a4 : ¬ E m t 0 4) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  have h3 : m.partner t 0 ≠ 3 := fun v => a3 ((edge m (by decide : 0 < 9)).mpr v)
  have h4 : m.partner t 0 ≠ 4 := fun v => a4 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b1 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 4) (a4 : ¬ E m t 3 4) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b2 {t : Nat} (lim : 0 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a0 : ¬ E m t 0 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h0 : m.partner t 4 ≠ 0 := fun v => a0 ((show E m t 4 0 from (edge m (by decide : 4 < 9)).mpr v))
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b3 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 4) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b4 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 4) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b5 {t : Nat} (lim : 1 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b6 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 3) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b7 {t : Nat} (lim : 1 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a1 : ¬ E m t 1 2) : False := by
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b8 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 3) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) (a3 : ¬ E m t 0 3) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  have h3 : m.partner t 0 ≠ 3 := fun v => a3 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b9 {t : Nat} (lim : 0 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a0 : ¬ E m t 0 2) (a1 : ¬ E m t 1 2) : False := by
  have h0 : m.partner t 2 ≠ 0 := fun v => a0 ((show E m t 2 0 from (edge m (by decide : 2 < 9)).mpr v))
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b10 {t : Nat} (lim : 0 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a0 : ¬ E m t 0 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h0 : m.partner t 3 ≠ 0 := fun v => a0 ((show E m t 3 0 from (edge m (by decide : 3 < 9)).mpr v))
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b11 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 3) (a3 : ¬ E m t 2 3) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b12 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 2) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b13 {t : Nat} (lim : 0 ≤ m.partner t 1 ∧ m.partner t 1 < 1) (a0 : ¬ E m t 0 1) : False := by
  have h0 : m.partner t 1 ≠ 0 := fun v => a0 ((show E m t 1 0 from (edge m (by decide : 1 < 9)).mpr v))
  omega

private theorem b14 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 2) (a2 : ¬ E m t 1 2) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b15 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 7) (a6 : ¬ E m t 5 6) (a7 : ¬ E m t 5 7) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  have h7 : m.partner t 5 ≠ 7 := fun v => a7 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b16 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 8) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) (a6 : ¬ E m t 2 6) (a7 : ¬ E m t 2 7) (a8 : ¬ E m t 2 8) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  have h6 : m.partner t 2 ≠ 6 := fun v => a6 ((edge m (by decide : 2 < 9)).mpr v)
  have h7 : m.partner t 2 ≠ 7 := fun v => a7 ((edge m (by decide : 2 < 9)).mpr v)
  have h8 : m.partner t 2 ≠ 8 := fun v => a8 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b17 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 5) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) (a3 : ¬ E m t 0 3) (a4 : ¬ E m t 0 4) (a5 : ¬ E m t 0 5) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  have h3 : m.partner t 0 ≠ 3 := fun v => a3 ((edge m (by decide : 0 < 9)).mpr v)
  have h4 : m.partner t 0 ≠ 4 := fun v => a4 ((edge m (by decide : 0 < 9)).mpr v)
  have h5 : m.partner t 0 ≠ 5 := fun v => a5 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b18 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 5) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) (a5 : ¬ E m t 1 5) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  have h5 : m.partner t 1 ≠ 5 := fun v => a5 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b19 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 5) (a5 : ¬ E m t 4 5) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b20 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 5) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b21 {t : Nat} (lim : 2 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b22 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 3) : False := by
  omega

private theorem b23 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 6) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b24 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 7) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) (a5 : ¬ E m t 1 5) (a6 : ¬ E m t 1 6) (a7 : ¬ E m t 1 7) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  have h5 : m.partner t 1 ≠ 5 := fun v => a5 ((edge m (by decide : 1 < 9)).mpr v)
  have h6 : m.partner t 1 ≠ 6 := fun v => a6 ((edge m (by decide : 1 < 9)).mpr v)
  have h7 : m.partner t 1 ≠ 7 := fun v => a7 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b25 {t : Nat} (lim : 2 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b26 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 8) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) (a5 : ¬ E m t 1 5) (a6 : ¬ E m t 1 6) (a7 : ¬ E m t 1 7) (a8 : ¬ E m t 1 8) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  have h5 : m.partner t 1 ≠ 5 := fun v => a5 ((edge m (by decide : 1 < 9)).mpr v)
  have h6 : m.partner t 1 ≠ 6 := fun v => a6 ((edge m (by decide : 1 < 9)).mpr v)
  have h7 : m.partner t 1 ≠ 7 := fun v => a7 ((edge m (by decide : 1 < 9)).mpr v)
  have h8 : m.partner t 1 ≠ 8 := fun v => a8 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b27 {t : Nat} (lim : 2 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a2 : ¬ E m t 2 3) : False := by
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b28 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 6) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) (a6 : ¬ E m t 2 6) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  have h6 : m.partner t 2 ≠ 6 := fun v => a6 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b29 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 7) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) (a7 : ¬ E m t 3 7) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  have h7 : m.partner t 3 ≠ 7 := fun v => a7 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b30 {t : Nat} (lim : 3 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b31 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 6) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) (a5 : ¬ E m t 1 5) (a6 : ¬ E m t 1 6) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  have h5 : m.partner t 1 ≠ 5 := fun v => a5 ((edge m (by decide : 1 < 9)).mpr v)
  have h6 : m.partner t 1 ≠ 6 := fun v => a6 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b32 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 6) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b33 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 5) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b34 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 1) (a1 : ¬ E m t 0 1) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b35 {t : Nat} (lim : 0 ≤ m.partner t 0 ∧ m.partner t 0 < 0) : False := by
  omega

private theorem b36 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 1) : False := by
  omega

variable (h : (CompletesAt 10) m)
include h

theorem c0 : E m 0 0 1 → E m 0 0 2 → False :=
  fun a0 a1 => X 0 1 2 0 lt09 (by decide) a0 a1

theorem c1 : E m 0 0 1 → E m 0 0 3 → False :=
  fun a0 a1 => X 0 1 3 0 lt09 (by decide) a0 a1

theorem c2 : E m 0 0 2 → E m 0 0 3 → False :=
  fun a0 a1 => X 0 2 3 0 lt09 (by decide) a0 a1

theorem c3 : E m 0 0 2 → E m 0 0 4 → False :=
  fun a0 a1 => X 0 2 4 0 lt09 (by decide) a0 a1

theorem c4 : E m 0 0 3 → E m 0 0 4 → False :=
  fun a0 a1 => X 0 3 4 0 lt09 (by decide) a0 a1

theorem c5 : E m 0 0 1 → E m 0 1 2 → False :=
  fun a0 a1 => X 1 0 2 0 lt19 (by decide) a0 a1

theorem c6 : E m 0 0 1 → E m 0 1 3 → False :=
  fun a0 a1 => X 1 0 3 0 lt19 (by decide) a0 a1

theorem c7 : E m 0 0 1 → E m 0 1 4 → False :=
  fun a0 a1 => X 1 0 4 0 lt19 (by decide) a0 a1

theorem c8 : E m 0 0 1 → E m 0 1 5 → False :=
  fun a0 a1 => X 1 0 5 0 lt19 (by decide) a0 a1

theorem c9 : E m 0 0 1 → E m 0 1 6 → False :=
  fun a0 a1 => X 1 0 6 0 lt19 (by decide) a0 a1

theorem c10 : E m 0 0 1 → E m 0 1 7 → False :=
  fun a0 a1 => X 1 0 7 0 lt19 (by decide) a0 a1

theorem c11 : E m 0 0 1 → E m 0 1 8 → False :=
  fun a0 a1 => X 1 0 8 0 lt19 (by decide) a0 a1

theorem c12 : E m 0 1 2 → E m 0 1 3 → False :=
  fun a0 a1 => X 1 2 3 0 lt19 (by decide) a0 a1

theorem c13 : E m 0 1 2 → E m 0 1 4 → False :=
  fun a0 a1 => X 1 2 4 0 lt19 (by decide) a0 a1

theorem c14 : E m 0 0 2 → E m 0 1 2 → False :=
  fun a0 a1 => X 2 0 1 0 lt29 (by decide) a0 a1

theorem c15 : E m 0 0 2 → E m 0 2 3 → False :=
  fun a0 a1 => X 2 0 3 0 lt29 (by decide) a0 a1

theorem c16 : E m 0 0 2 → E m 0 2 4 → False :=
  fun a0 a1 => X 2 0 4 0 lt29 (by decide) a0 a1

theorem c17 : E m 0 1 2 → E m 0 2 3 → False :=
  fun a0 a1 => X 2 1 3 0 lt29 (by decide) a0 a1

theorem c18 : E m 0 1 2 → E m 0 2 4 → False :=
  fun a0 a1 => X 2 1 4 0 lt29 (by decide) a0 a1

theorem c19 : E m 0 1 2 → E m 0 2 5 → False :=
  fun a0 a1 => X 2 1 5 0 lt29 (by decide) a0 a1

theorem c20 : E m 0 1 2 → E m 0 2 6 → False :=
  fun a0 a1 => X 2 1 6 0 lt29 (by decide) a0 a1

theorem c21 : E m 0 1 2 → E m 0 2 7 → False :=
  fun a0 a1 => X 2 1 7 0 lt29 (by decide) a0 a1

theorem c22 : E m 0 1 2 → E m 0 2 8 → False :=
  fun a0 a1 => X 2 1 8 0 lt29 (by decide) a0 a1

theorem c23 : E m 0 2 3 → E m 0 2 4 → False :=
  fun a0 a1 => X 2 3 4 0 lt29 (by decide) a0 a1

theorem c24 : E m 0 0 3 → E m 0 1 3 → False :=
  fun a0 a1 => X 3 0 1 0 lt39 (by decide) a0 a1

theorem c25 : E m 0 0 3 → E m 0 2 3 → False :=
  fun a0 a1 => X 3 0 2 0 lt39 (by decide) a0 a1

theorem c26 : E m 0 0 3 → E m 0 3 4 → False :=
  fun a0 a1 => X 3 0 4 0 lt39 (by decide) a0 a1

theorem c27 : E m 0 1 3 → E m 0 2 3 → False :=
  fun a0 a1 => X 3 1 2 0 lt39 (by decide) a0 a1

theorem c28 : E m 0 1 3 → E m 0 3 4 → False :=
  fun a0 a1 => X 3 1 4 0 lt39 (by decide) a0 a1

theorem c29 : E m 0 0 4 → E m 0 2 4 → False :=
  fun a0 a1 => X 4 0 2 0 lt49 (by decide) a0 a1

theorem c30 : E m 0 0 4 → E m 0 3 4 → False :=
  fun a0 a1 => X 4 0 3 0 lt49 (by decide) a0 a1

theorem c31 : E m 0 2 4 → E m 0 3 4 → False :=
  fun a0 a1 => X 4 2 3 0 lt49 (by decide) a0 a1

theorem c32 : E m 1 0 1 → E m 1 0 2 → False :=
  fun a0 a1 => X 0 1 2 1 lt09 (by decide) a0 a1

theorem c33 : E m 1 0 2 → E m 1 0 4 → False :=
  fun a0 a1 => X 0 2 4 1 lt09 (by decide) a0 a1

theorem c34 : E m 1 0 1 → E m 1 1 2 → False :=
  fun a0 a1 => X 1 0 2 1 lt19 (by decide) a0 a1

theorem c35 : E m 1 0 1 → E m 1 1 3 → False :=
  fun a0 a1 => X 1 0 3 1 lt19 (by decide) a0 a1

theorem c36 : E m 1 1 2 → E m 1 1 3 → False :=
  fun a0 a1 => X 1 2 3 1 lt19 (by decide) a0 a1

theorem c37 : E m 1 1 3 → E m 1 1 4 → False :=
  fun a0 a1 => X 1 3 4 1 lt19 (by decide) a0 a1

theorem c38 : E m 1 0 2 → E m 1 1 2 → False :=
  fun a0 a1 => X 2 0 1 1 lt29 (by decide) a0 a1

theorem c39 : E m 1 0 2 → E m 1 2 3 → False :=
  fun a0 a1 => X 2 0 3 1 lt29 (by decide) a0 a1

theorem c40 : E m 1 0 2 → E m 1 2 4 → False :=
  fun a0 a1 => X 2 0 4 1 lt29 (by decide) a0 a1

theorem c41 : E m 1 0 2 → E m 1 2 5 → False :=
  fun a0 a1 => X 2 0 5 1 lt29 (by decide) a0 a1

theorem c42 : E m 1 0 2 → E m 1 2 6 → False :=
  fun a0 a1 => X 2 0 6 1 lt29 (by decide) a0 a1

theorem c43 : E m 1 0 2 → E m 1 2 7 → False :=
  fun a0 a1 => X 2 0 7 1 lt29 (by decide) a0 a1

theorem c44 : E m 1 0 2 → E m 1 2 8 → False :=
  fun a0 a1 => X 2 0 8 1 lt29 (by decide) a0 a1

theorem c45 : E m 1 1 2 → E m 1 2 3 → False :=
  fun a0 a1 => X 2 1 3 1 lt29 (by decide) a0 a1

theorem c46 : E m 1 1 2 → E m 1 2 4 → False :=
  fun a0 a1 => X 2 1 4 1 lt29 (by decide) a0 a1

theorem c47 : E m 1 1 2 → E m 1 2 5 → False :=
  fun a0 a1 => X 2 1 5 1 lt29 (by decide) a0 a1

theorem c48 : E m 1 1 2 → E m 1 2 6 → False :=
  fun a0 a1 => X 2 1 6 1 lt29 (by decide) a0 a1

theorem c49 : E m 1 1 2 → E m 1 2 7 → False :=
  fun a0 a1 => X 2 1 7 1 lt29 (by decide) a0 a1

theorem c50 : E m 1 1 2 → E m 1 2 8 → False :=
  fun a0 a1 => X 2 1 8 1 lt29 (by decide) a0 a1

theorem c51 : E m 1 2 3 → E m 1 2 4 → False :=
  fun a0 a1 => X 2 3 4 1 lt29 (by decide) a0 a1

theorem c52 : E m 1 0 3 → E m 1 1 3 → False :=
  fun a0 a1 => X 3 0 1 1 lt39 (by decide) a0 a1

theorem c53 : E m 1 0 3 → E m 1 2 3 → False :=
  fun a0 a1 => X 3 0 2 1 lt39 (by decide) a0 a1

theorem c54 : E m 1 0 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 0 4 1 lt39 (by decide) a0 a1

theorem c55 : E m 1 0 3 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 0 5 1 lt39 (by decide) a0 a1

theorem c56 : E m 1 0 3 → E m 1 3 6 → False :=
  fun a0 a1 => X 3 0 6 1 lt39 (by decide) a0 a1

theorem c57 : E m 1 0 3 → E m 1 3 7 → False :=
  fun a0 a1 => X 3 0 7 1 lt39 (by decide) a0 a1

theorem c58 : E m 1 1 3 → E m 1 2 3 → False :=
  fun a0 a1 => X 3 1 2 1 lt39 (by decide) a0 a1

theorem c59 : E m 1 1 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 1 4 1 lt39 (by decide) a0 a1

theorem c60 : E m 1 2 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 2 4 1 lt39 (by decide) a0 a1

theorem c61 : E m 1 0 4 → E m 1 2 4 → False :=
  fun a0 a1 => X 4 0 2 1 lt49 (by decide) a0 a1

theorem c62 : E m 1 0 4 → E m 1 3 4 → False :=
  fun a0 a1 => X 4 0 3 1 lt49 (by decide) a0 a1

theorem c63 : E m 1 1 4 → E m 1 3 4 → False :=
  fun a0 a1 => X 4 1 3 1 lt49 (by decide) a0 a1

theorem c64 : E m 1 2 4 → E m 1 3 4 → False :=
  fun a0 a1 => X 4 2 3 1 lt49 (by decide) a0 a1

theorem c65 : E m 1 1 5 → E m 1 2 5 → False :=
  fun a0 a1 => X 5 1 2 1 lt59 (by decide) a0 a1

theorem c66 : E m 1 1 5 → E m 1 3 5 → False :=
  fun a0 a1 => X 5 1 3 1 lt59 (by decide) a0 a1

theorem c67 : E m 1 1 5 → E m 1 4 5 → False :=
  fun a0 a1 => X 5 1 4 1 lt59 (by decide) a0 a1

theorem c68 : E m 2 0 1 → E m 2 0 2 → False :=
  fun a0 a1 => X 0 1 2 2 lt09 (by decide) a0 a1

theorem c69 : E m 2 0 1 → E m 2 0 4 → False :=
  fun a0 a1 => X 0 1 4 2 lt09 (by decide) a0 a1

theorem c70 : E m 2 0 1 → E m 2 1 2 → False :=
  fun a0 a1 => X 1 0 2 2 lt19 (by decide) a0 a1

theorem c71 : E m 2 0 1 → E m 2 1 3 → False :=
  fun a0 a1 => X 1 0 3 2 lt19 (by decide) a0 a1

theorem c72 : E m 2 0 1 → E m 2 1 4 → False :=
  fun a0 a1 => X 1 0 4 2 lt19 (by decide) a0 a1

theorem c73 : E m 2 0 1 → E m 2 1 5 → False :=
  fun a0 a1 => X 1 0 5 2 lt19 (by decide) a0 a1

theorem c74 : E m 2 0 1 → E m 2 1 6 → False :=
  fun a0 a1 => X 1 0 6 2 lt19 (by decide) a0 a1

theorem c75 : E m 2 0 1 → E m 2 1 7 → False :=
  fun a0 a1 => X 1 0 7 2 lt19 (by decide) a0 a1

theorem c76 : E m 2 1 2 → E m 2 1 3 → False :=
  fun a0 a1 => X 1 2 3 2 lt19 (by decide) a0 a1

theorem c77 : E m 2 0 2 → E m 2 1 2 → False :=
  fun a0 a1 => X 2 0 1 2 lt29 (by decide) a0 a1

theorem c78 : E m 2 0 2 → E m 2 2 3 → False :=
  fun a0 a1 => X 2 0 3 2 lt29 (by decide) a0 a1

theorem c79 : E m 2 0 2 → E m 2 2 4 → False :=
  fun a0 a1 => X 2 0 4 2 lt29 (by decide) a0 a1

theorem c80 : E m 2 0 2 → E m 2 2 5 → False :=
  fun a0 a1 => X 2 0 5 2 lt29 (by decide) a0 a1

theorem c81 : E m 2 0 2 → E m 2 2 6 → False :=
  fun a0 a1 => X 2 0 6 2 lt29 (by decide) a0 a1

theorem c82 : E m 2 0 2 → E m 2 2 7 → False :=
  fun a0 a1 => X 2 0 7 2 lt29 (by decide) a0 a1

theorem c83 : E m 2 0 2 → E m 2 2 8 → False :=
  fun a0 a1 => X 2 0 8 2 lt29 (by decide) a0 a1

theorem c84 : E m 2 1 2 → E m 2 2 3 → False :=
  fun a0 a1 => X 2 1 3 2 lt29 (by decide) a0 a1

theorem c85 : E m 2 1 2 → E m 2 2 4 → False :=
  fun a0 a1 => X 2 1 4 2 lt29 (by decide) a0 a1

theorem c86 : E m 2 1 2 → E m 2 2 5 → False :=
  fun a0 a1 => X 2 1 5 2 lt29 (by decide) a0 a1

theorem c87 : E m 2 1 2 → E m 2 2 6 → False :=
  fun a0 a1 => X 2 1 6 2 lt29 (by decide) a0 a1

theorem c88 : E m 2 2 3 → E m 2 2 4 → False :=
  fun a0 a1 => X 2 3 4 2 lt29 (by decide) a0 a1

theorem c89 : E m 2 1 3 → E m 2 2 3 → False :=
  fun a0 a1 => X 3 1 2 2 lt39 (by decide) a0 a1

theorem c90 : E m 2 1 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 1 4 2 lt39 (by decide) a0 a1

theorem c91 : E m 2 1 3 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 1 5 2 lt39 (by decide) a0 a1

theorem c92 : E m 2 2 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 2 4 2 lt39 (by decide) a0 a1

theorem c93 : E m 2 2 3 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 2 5 2 lt39 (by decide) a0 a1

theorem c94 : E m 2 2 3 → E m 2 3 6 → False :=
  fun a0 a1 => X 3 2 6 2 lt39 (by decide) a0 a1

theorem c95 : E m 2 2 3 → E m 2 3 7 → False :=
  fun a0 a1 => X 3 2 7 2 lt39 (by decide) a0 a1

theorem c96 : E m 2 1 4 → E m 2 2 4 → False :=
  fun a0 a1 => X 4 1 2 2 lt49 (by decide) a0 a1

theorem c97 : E m 2 1 4 → E m 2 3 4 → False :=
  fun a0 a1 => X 4 1 3 2 lt49 (by decide) a0 a1

theorem c98 : E m 2 2 4 → E m 2 3 4 → False :=
  fun a0 a1 => X 4 2 3 2 lt49 (by decide) a0 a1

theorem c99 : E m 3 0 1 → E m 3 0 2 → False :=
  fun a0 a1 => X 0 1 2 3 lt09 (by decide) a0 a1

theorem c100 : E m 3 0 1 → E m 3 1 2 → False :=
  fun a0 a1 => X 1 0 2 3 lt19 (by decide) a0 a1

theorem c101 : E m 3 0 1 → E m 3 1 3 → False :=
  fun a0 a1 => X 1 0 3 3 lt19 (by decide) a0 a1

theorem c102 : E m 3 1 2 → E m 3 1 3 → False :=
  fun a0 a1 => X 1 2 3 3 lt19 (by decide) a0 a1

theorem c103 : E m 3 1 2 → E m 3 2 3 → False :=
  fun a0 a1 => X 2 1 3 3 lt29 (by decide) a0 a1

theorem c104 : E m 3 1 2 → E m 3 2 4 → False :=
  fun a0 a1 => X 2 1 4 3 lt29 (by decide) a0 a1

theorem c105 : E m 3 1 3 → E m 3 2 3 → False :=
  fun a0 a1 => X 3 1 2 3 lt39 (by decide) a0 a1

theorem c106 : E m 3 2 3 → E m 3 3 4 → False :=
  fun a0 a1 => X 3 2 4 3 lt39 (by decide) a0 a1

theorem c107 : E m 3 2 3 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 2 5 3 lt39 (by decide) a0 a1

theorem c108 : E m 3 3 4 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 4 5 3 lt39 (by decide) a0 a1

theorem c109 : E m 3 2 4 → E m 3 3 4 → False :=
  fun a0 a1 => X 4 2 3 3 lt49 (by decide) a0 a1

theorem c110 : E m 3 3 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 3 5 3 lt49 (by decide) a0 a1

theorem c111 : E m 3 3 5 → E m 3 4 5 → False :=
  fun a0 a1 => X 5 3 4 3 lt59 (by decide) a0 a1

theorem c112 : E m 0 0 1 → ¬ W m 489 1 1 → False :=
  fun a0 a1 => G3 489 0 0 1 lt01 lt19 a0 a1 rfl

theorem c113 : E m 0 0 2 → W m 489 1 0 → False :=
  fun a0 a1 => G1 489 0 0 2 lt02 lt29 a0 a1 bitZero

theorem c114 : E m 0 0 2 → ¬ W m 489 1 2 → False :=
  fun a0 a1 => G3 489 0 0 2 lt02 lt29 a0 a1 rfl

theorem c115 : E m 0 0 3 → ¬ W m 489 1 0 → False :=
  fun a0 a1 => G2 489 0 0 3 lt03 lt39 a0 a1 rfl rfl

theorem c116 : E m 0 0 3 → ¬ W m 489 1 3 → False :=
  fun a0 a1 => G3 489 0 0 3 lt03 lt39 a0 a1 rfl

theorem c117 : E m 0 1 3 → ¬ W m 489 1 3 → False :=
  fun a0 a1 => G4 489 0 1 3 lt13 lt39 a0 a1 rfl

theorem c118 : E m 0 2 3 → ¬ W m 489 1 3 → False :=
  fun a0 a1 => G4 489 0 2 3 lt23 lt39 a0 a1 rfl

theorem c119 : E m 0 3 4 → W m 489 1 3 → False :=
  fun a0 a1 => G1 489 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c120 : ¬ W m 489 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → False :=
  fun a0 a1 a2 a3 a4 => b0 (t := 0) (drops (r := 489) (i := 0) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c121 : ¬ W m 489 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b1 (t := 0) (drops (r := 489) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c122 : W m 489 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b2 (t := 0) (rises (r := 489) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c123 : E m 1 0 1 → ¬ W m 489 2 1 → W m 489 1 0 → False :=
  fun a0 a1 a2 => G3 489 1 0 1 lt01 lt19 a0 a1 a2

theorem c124 : E m 1 0 3 → ¬ W m 489 2 0 → W m 489 1 0 → W m 489 1 3 → False :=
  fun a0 a1 a2 a3 => G2 489 1 0 3 lt03 lt39 a0 a1 a2 a3

theorem c125 : E m 1 0 4 → W m 489 2 4 → ¬ W m 489 1 0 → ¬ W m 489 1 4 → False :=
  fun a0 a1 a2 a3 => G5 489 1 0 4 lt04 lt49 a0 a1 a2 a3

theorem c126 : E m 1 1 3 → ¬ W m 489 2 1 → W m 489 1 1 → W m 489 1 3 → False :=
  fun a0 a1 a2 a3 => G2 489 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c127 : E m 1 1 3 → ¬ W m 489 2 3 → W m 489 1 1 → False :=
  fun a0 a1 a2 => G3 489 1 1 3 lt13 lt39 a0 a1 a2

theorem c128 : E m 1 2 3 → ¬ W m 489 2 2 → W m 489 1 2 → W m 489 1 3 → False :=
  fun a0 a1 a2 a3 => G2 489 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c129 : E m 1 3 4 → ¬ W m 489 2 4 → W m 489 1 3 → False :=
  fun a0 a1 a2 => G3 489 1 3 4 lt34 lt49 a0 a1 a2

theorem c130 : W m 489 1 0 → ¬ W m 489 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → ¬ E m 1 0 3 → ¬ E m 1 0 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b0 (t := 1) (drops (r := 489) (i := 0) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c131 : E m 2 0 1 → ¬ W m 489 3 1 → W m 489 2 0 → False :=
  fun a0 a1 a2 => G3 489 2 0 1 lt01 lt19 a0 a1 a2

theorem c132 : E m 2 1 2 → ¬ W m 489 3 2 → W m 489 2 1 → False :=
  fun a0 a1 a2 => G3 489 2 1 2 lt12 lt29 a0 a1 a2

theorem c133 : E m 2 1 4 → ¬ W m 489 3 1 → W m 489 2 1 → W m 489 2 4 → False :=
  fun a0 a1 a2 a3 => G2 489 2 1 4 lt14 lt49 a0 a1 a2 a3

theorem c134 : E m 2 3 4 → ¬ W m 489 3 4 → W m 489 2 3 → False :=
  fun a0 a1 a2 => G3 489 2 3 4 lt34 lt49 a0 a1 a2

theorem c135 : W m 489 2 1 → ¬ W m 489 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → ¬ E m 2 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b3 (t := 2) (drops (r := 489) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c136 : W m 489 2 2 → ¬ W m 489 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b4 (t := 2) (drops (r := 489) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c137 : ¬ W m 489 2 4 → W m 489 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b2 (t := 2) (rises (r := 489) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c138 : E m 3 1 2 → W m 489 3 1 → False :=
  fun a0 a1 => G3 489 3 1 2 lt12 lt29 a0 (f0 h) a1

theorem c139 : E m 3 1 2 → W m 489 3 2 → False :=
  fun a0 a1 => G4 489 3 1 2 lt12 lt29 a0 (f0 h) a1

theorem c140 : E m 3 2 4 → W m 489 3 2 → W m 489 3 4 → False :=
  fun a0 a1 a2 => G2 489 3 2 4 lt24 lt49 a0 (f0 h) a1 a2

theorem c141 : E m 3 3 4 → ¬ W m 489 3 4 → False :=
  fun a0 a1 => G1 489 3 3 4 lt34 lt49 a0 (f1 h) a1

theorem c142 : W m 489 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → False :=
  fun a0 a1 a2 => b4 (t := 3) (drops (r := 489) (i := 2) (b := 4) (by decide) (by decide) a0 (f0 h)) a1 a2

theorem c143 : E m 0 1 2 → ¬ W m 502 1 1 → False :=
  fun a0 a1 => G2 502 0 1 2 lt12 lt29 a0 a1 rfl rfl

theorem c144 : E m 0 2 3 → W m 502 1 2 → False :=
  fun a0 a1 => G1 502 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c145 : W m 502 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b5 (t := 0) (rises (r := 502) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c146 : E m 1 2 3 → W m 502 2 2 → ¬ W m 502 1 3 → False :=
  fun a0 a1 a2 => G1 502 1 2 3 lt23 lt39 a0 a1 a2

theorem c147 : W m 502 1 1 → ¬ W m 502 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → False :=
  fun a0 a1 a2 a3 => b6 (t := 1) (drops (r := 502) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c148 : ¬ W m 502 1 2 → W m 502 2 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b7 (t := 1) (rises (r := 502) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c149 : ¬ W m 502 1 3 → W m 502 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b5 (t := 1) (rises (r := 502) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c150 : E m 2 2 3 → W m 502 3 2 → ¬ W m 502 2 3 → False :=
  fun a0 a1 a2 => G1 502 2 2 3 lt23 lt39 a0 a1 a2

theorem c151 : W m 502 2 1 → ¬ W m 502 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → False :=
  fun a0 a1 a2 a3 => b6 (t := 2) (drops (r := 502) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c152 : ¬ W m 502 2 2 → W m 502 3 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b7 (t := 2) (rises (r := 502) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c153 : ¬ W m 502 2 3 → W m 502 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b5 (t := 2) (rises (r := 502) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c154 : E m 3 2 3 → ¬ W m 502 3 2 → False :=
  fun a0 a1 => G0 502 3 2 3 lt23 lt39 a0 (f2 h) a1

theorem c155 : E m 3 2 3 → ¬ W m 502 3 3 → False :=
  fun a0 a1 => G1 502 3 2 3 lt23 lt39 a0 (f2 h) a1

theorem c156 : W m 502 3 1 → ¬ E m 3 1 2 → ¬ E m 3 1 3 → False :=
  fun a0 a1 a2 => b6 (t := 3) (drops (r := 502) (i := 1) (b := 3) (by decide) (by decide) a0 (f3 h)) a1 a2

theorem c157 : ¬ W m 502 3 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b7 (t := 3) (rises (r := 502) (i := 2) (b := 1) (by decide) (by decide) a0 (f2 h)) a1

theorem c158 : E m 0 1 2 → ¬ W m 499 1 2 → False :=
  fun a0 a1 => G3 499 0 1 2 lt12 lt29 a0 a1 rfl

theorem c159 : E m 0 1 3 → W m 499 1 1 → False :=
  fun a0 a1 => G1 499 0 1 3 lt13 lt39 a0 a1 bitZero

theorem c160 : E m 0 2 3 → W m 499 1 3 → False :=
  fun a0 a1 => G5 499 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c161 : ¬ W m 499 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → False :=
  fun a0 a1 a2 a3 => b8 (t := 0) (drops (r := 499) (i := 0) (b := 3) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c162 : W m 499 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b9 (t := 0) (rises (r := 499) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c163 : W m 499 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b10 (t := 0) (rises (r := 499) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c164 : E m 1 1 2 → W m 499 2 2 → ¬ W m 499 1 1 → ¬ W m 499 1 2 → False :=
  fun a0 a1 a2 a3 => G5 499 1 1 2 lt12 lt29 a0 a1 a2 a3

theorem c165 : E m 1 1 3 → W m 499 2 1 → ¬ W m 499 1 3 → False :=
  fun a0 a1 a2 => G1 499 1 1 3 lt13 lt39 a0 a1 a2

theorem c166 : W m 499 1 0 → ¬ W m 499 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → ¬ E m 1 0 3 → False :=
  fun a0 a1 a2 a3 a4 => b8 (t := 1) (drops (r := 499) (i := 0) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c167 : W m 499 1 2 → ¬ W m 499 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b11 (t := 1) (drops (r := 499) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c168 : ¬ W m 499 1 2 → W m 499 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b9 (t := 1) (rises (r := 499) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c169 : E m 2 0 2 → ¬ W m 499 3 0 → W m 499 2 0 → W m 499 2 2 → False :=
  fun a0 a1 a2 a3 => G2 499 2 0 2 lt02 lt29 a0 a1 a2 a3

theorem c170 : E m 2 1 2 → W m 499 3 2 → ¬ W m 499 2 1 → ¬ W m 499 2 2 → False :=
  fun a0 a1 a2 a3 => G5 499 2 1 2 lt12 lt29 a0 a1 a2 a3

theorem c171 : ¬ W m 499 2 2 → W m 499 3 2 → ¬ E m 2 0 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 a3 => b9 (t := 2) (rises (r := 499) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c172 : E m 3 0 1 → W m 499 3 0 → False :=
  fun a0 a1 => G3 499 3 0 1 lt01 lt19 a0 (f4 h) a1

theorem c173 : ¬ W m 499 3 2 → ¬ E m 3 0 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 a2 => b9 (t := 3) (rises (r := 499) (i := 2) (b := 0) (by decide) (by decide) a0 (f5 h)) a1 a2

theorem c174 : E m 0 0 1 → ¬ W m 493 1 1 → False :=
  fun a0 a1 => G3 493 0 0 1 lt01 lt19 a0 a1 rfl

theorem c175 : E m 0 0 2 → ¬ W m 493 1 0 → False :=
  fun a0 a1 => G2 493 0 0 2 lt02 lt29 a0 a1 rfl rfl

theorem c176 : E m 0 0 2 → ¬ W m 493 1 2 → False :=
  fun a0 a1 => G3 493 0 0 2 lt02 lt29 a0 a1 rfl

theorem c177 : E m 0 1 3 → ¬ W m 493 1 3 → False :=
  fun a0 a1 => G4 493 0 1 3 lt13 lt39 a0 a1 rfl

theorem c178 : E m 0 2 3 → ¬ W m 493 1 2 → False :=
  fun a0 a1 => G2 493 0 2 3 lt23 lt39 a0 a1 rfl rfl

theorem c179 : E m 0 2 3 → ¬ W m 493 1 3 → False :=
  fun a0 a1 => G3 493 0 2 3 lt23 lt39 a0 a1 rfl

theorem c180 : W m 493 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b2 (t := 0) (rises (r := 493) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c181 : E m 1 0 1 → ¬ W m 493 2 1 → W m 493 1 0 → False :=
  fun a0 a1 a2 => G3 493 1 0 1 lt01 lt19 a0 a1 a2

theorem c182 : E m 1 0 2 → ¬ W m 493 2 2 → W m 493 1 2 → False :=
  fun a0 a1 a2 => G4 493 1 0 2 lt02 lt29 a0 a1 a2

theorem c183 : E m 1 1 3 → ¬ W m 493 2 1 → W m 493 1 1 → W m 493 1 3 → False :=
  fun a0 a1 a2 a3 => G2 493 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c184 : E m 1 2 3 → ¬ W m 493 2 2 → W m 493 1 2 → W m 493 1 3 → False :=
  fun a0 a1 a2 a3 => G2 493 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c185 : ¬ W m 493 1 4 → W m 493 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b2 (t := 1) (rises (r := 493) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c186 : E m 2 1 2 → ¬ W m 493 3 1 → W m 493 2 1 → W m 493 2 2 → False :=
  fun a0 a1 a2 a3 => G2 493 2 1 2 lt12 lt29 a0 a1 a2 a3

theorem c187 : E m 2 3 4 → W m 493 3 3 → ¬ W m 493 2 4 → False :=
  fun a0 a1 a2 => G1 493 2 3 4 lt34 lt49 a0 a1 a2

theorem c188 : E m 3 0 1 → W m 493 3 1 → False :=
  fun a0 a1 => G4 493 3 0 1 lt01 lt19 a0 (f6 h) a1

theorem c189 : E m 3 2 3 → ¬ W m 493 3 3 → False :=
  fun a0 a1 => G1 493 3 2 3 lt23 lt39 a0 (f7 h) a1

theorem c190 : E m 0 0 1 → ¬ W m 505 1 1 → False :=
  fun a0 a1 => G3 505 0 0 1 lt01 lt19 a0 a1 rfl

theorem c191 : E m 0 1 2 → W m 505 1 2 → False :=
  fun a0 a1 => G5 505 0 1 2 lt12 lt29 a0 a1 bitZero bitZero

theorem c192 : ¬ W m 505 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → False :=
  fun a0 a1 a2 => b12 (t := 0) (drops (r := 505) (i := 0) (b := 2) (by decide) (by decide) rfl a0) a1 a2

theorem c193 : W m 505 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b13 (t := 0) (rises (r := 505) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c194 : W m 505 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b9 (t := 0) (rises (r := 505) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c195 : E m 1 0 1 → ¬ W m 505 2 1 → W m 505 1 0 → False :=
  fun a0 a1 a2 => G3 505 1 0 1 lt01 lt19 a0 a1 a2

theorem c196 : E m 1 1 2 → W m 505 2 2 → ¬ W m 505 1 1 → ¬ W m 505 1 2 → False :=
  fun a0 a1 a2 a3 => G5 505 1 1 2 lt12 lt29 a0 a1 a2 a3

theorem c197 : W m 505 1 0 → ¬ W m 505 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → False :=
  fun a0 a1 a2 a3 => b12 (t := 1) (drops (r := 505) (i := 0) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c198 : W m 505 1 1 → ¬ W m 505 2 1 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b14 (t := 1) (drops (r := 505) (i := 1) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c199 : ¬ W m 505 1 1 → W m 505 2 1 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b13 (t := 1) (rises (r := 505) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c200 : ¬ W m 505 1 2 → W m 505 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b9 (t := 1) (rises (r := 505) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c201 : E m 2 0 1 → ¬ W m 505 3 1 → W m 505 2 0 → False :=
  fun a0 a1 a2 => G3 505 2 0 1 lt01 lt19 a0 a1 a2

theorem c202 : E m 2 0 1 → ¬ W m 505 3 1 → W m 505 2 1 → False :=
  fun a0 a1 a2 => G4 505 2 0 1 lt01 lt19 a0 a1 a2

theorem c203 : E m 2 1 2 → W m 505 3 2 → ¬ W m 505 2 1 → ¬ W m 505 2 2 → False :=
  fun a0 a1 a2 a3 => G5 505 2 1 2 lt12 lt29 a0 a1 a2 a3

theorem c204 : W m 505 2 0 → ¬ W m 505 3 0 → ¬ E m 2 0 1 → ¬ E m 2 0 2 → False :=
  fun a0 a1 a2 a3 => b12 (t := 2) (drops (r := 505) (i := 0) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c205 : W m 505 2 1 → ¬ W m 505 3 1 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b14 (t := 2) (drops (r := 505) (i := 1) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c206 : ¬ W m 505 2 2 → W m 505 3 2 → ¬ E m 2 0 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 a3 => b9 (t := 2) (rises (r := 505) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c207 : E m 3 0 1 → W m 505 3 0 → False :=
  fun a0 a1 => G3 505 3 0 1 lt01 lt19 a0 (f8 h) a1

theorem c208 : E m 3 0 1 → W m 505 3 1 → False :=
  fun a0 a1 => G4 505 3 0 1 lt01 lt19 a0 (f8 h) a1

theorem c209 : W m 505 3 1 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b14 (t := 3) (drops (r := 505) (i := 1) (b := 2) (by decide) (by decide) a0 (f8 h)) a1

theorem c210 : ¬ W m 505 3 2 → ¬ E m 3 0 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 a2 => b9 (t := 3) (rises (r := 505) (i := 2) (b := 0) (by decide) (by decide) a0 (f9 h)) a1 a2

theorem c211 : E m 0 0 1 → ¬ W m 503 1 1 → False :=
  fun a0 a1 => G3 503 0 0 1 lt01 lt19 a0 a1 rfl

theorem c212 : E m 0 2 3 → W m 503 1 2 → False :=
  fun a0 a1 => G1 503 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c213 : W m 503 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b10 (t := 0) (rises (r := 503) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c214 : E m 1 1 3 → W m 503 2 1 → ¬ W m 503 1 3 → False :=
  fun a0 a1 a2 => G1 503 1 1 3 lt13 lt39 a0 a1 a2

theorem c215 : E m 1 2 3 → W m 503 2 2 → ¬ W m 503 1 3 → False :=
  fun a0 a1 a2 => G1 503 1 2 3 lt23 lt39 a0 a1 a2

theorem c216 : W m 503 1 1 → ¬ W m 503 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → False :=
  fun a0 a1 a2 a3 => b6 (t := 1) (drops (r := 503) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c217 : ¬ W m 503 1 2 → W m 503 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b9 (t := 1) (rises (r := 503) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c218 : E m 2 1 2 → W m 503 3 1 → ¬ W m 503 2 1 → False :=
  fun a0 a1 a2 => G0 503 2 1 2 lt12 lt29 a0 a1 a2

theorem c219 : E m 2 1 2 → W m 503 3 1 → ¬ W m 503 2 2 → False :=
  fun a0 a1 a2 => G1 503 2 1 2 lt12 lt29 a0 a1 a2

theorem c220 : E m 2 1 3 → W m 503 3 1 → ¬ W m 503 2 1 → False :=
  fun a0 a1 a2 => G0 503 2 1 3 lt13 lt39 a0 a1 a2

theorem c221 : ¬ W m 503 2 1 → W m 503 3 1 → ¬ E m 2 0 1 → False :=
  fun a0 a1 a2 => b13 (t := 2) (rises (r := 503) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c222 : ¬ W m 503 2 2 → W m 503 3 2 → ¬ E m 2 0 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 a3 => b9 (t := 2) (rises (r := 503) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c223 : E m 3 1 2 → ¬ W m 503 3 2 → False :=
  fun a0 a1 => G1 503 3 1 2 lt12 lt29 a0 (f10 h) a1

theorem c224 : ¬ W m 503 3 1 → ¬ E m 3 0 1 → False :=
  fun a0 a1 => b13 (t := 3) (rises (r := 503) (i := 1) (b := 0) (by decide) (by decide) a0 (f10 h)) a1

theorem c225 : E m 0 0 1 → ¬ W m 297 1 1 → False :=
  fun a0 a1 => G3 297 0 0 1 lt01 lt19 a0 a1 rfl

theorem c226 : E m 0 0 2 → ¬ W m 297 1 2 → False :=
  fun a0 a1 => G3 297 0 0 2 lt02 lt29 a0 a1 rfl

theorem c227 : E m 0 0 3 → ¬ W m 297 1 0 → False :=
  fun a0 a1 => G2 297 0 0 3 lt03 lt39 a0 a1 rfl rfl

theorem c228 : E m 0 0 5 → ¬ W m 297 1 0 → False :=
  fun a0 a1 => G2 297 0 0 5 lt05 lt59 a0 a1 rfl rfl

theorem c229 : E m 0 1 2 → W m 297 1 2 → False :=
  fun a0 a1 => G5 297 0 1 2 lt12 lt29 a0 a1 bitZero bitZero

theorem c230 : E m 0 1 3 → ¬ W m 297 1 3 → False :=
  fun a0 a1 => G4 297 0 1 3 lt13 lt39 a0 a1 rfl

theorem c231 : E m 0 2 3 → W m 297 1 2 → False :=
  fun a0 a1 => G0 297 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c232 : E m 0 2 3 → ¬ W m 297 1 3 → False :=
  fun a0 a1 => G4 297 0 2 3 lt23 lt39 a0 a1 rfl

theorem c233 : E m 0 2 4 → W m 297 1 2 → False :=
  fun a0 a1 => G0 297 0 2 4 lt24 lt49 a0 a1 bitZero

theorem c234 : E m 0 4 5 → ¬ W m 297 1 5 → False :=
  fun a0 a1 => G4 297 0 4 5 lt45 lt59 a0 a1 rfl

theorem c235 : W m 297 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b9 (t := 0) (rises (r := 297) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c236 : ¬ W m 297 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b15 (t := 0) (drops (r := 297) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c237 : E m 1 0 1 → ¬ W m 297 2 1 → W m 297 1 0 → False :=
  fun a0 a1 a2 => G3 297 1 0 1 lt01 lt19 a0 a1 a2

theorem c238 : E m 1 0 2 → ¬ W m 297 2 2 → W m 297 1 0 → False :=
  fun a0 a1 a2 => G3 297 1 0 2 lt02 lt29 a0 a1 a2

theorem c239 : E m 1 1 2 → ¬ W m 297 2 2 → W m 297 1 1 → False :=
  fun a0 a1 a2 => G3 297 1 1 2 lt12 lt29 a0 a1 a2

theorem c240 : E m 1 1 2 → ¬ W m 297 2 2 → W m 297 1 2 → False :=
  fun a0 a1 a2 => G4 297 1 1 2 lt12 lt29 a0 a1 a2

theorem c241 : E m 1 1 3 → ¬ W m 297 2 1 → W m 297 1 1 → W m 297 1 3 → False :=
  fun a0 a1 a2 a3 => G2 297 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c242 : E m 1 1 3 → ¬ W m 297 2 3 → W m 297 1 1 → False :=
  fun a0 a1 a2 => G3 297 1 1 3 lt13 lt39 a0 a1 a2

theorem c243 : E m 1 1 5 → ¬ W m 297 2 1 → W m 297 1 1 → W m 297 1 5 → False :=
  fun a0 a1 a2 a3 => G2 297 1 1 5 lt15 lt59 a0 a1 a2 a3

theorem c244 : E m 1 2 3 → ¬ W m 297 2 2 → W m 297 1 2 → W m 297 1 3 → False :=
  fun a0 a1 a2 a3 => G2 297 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c245 : E m 1 2 3 → ¬ W m 297 2 3 → W m 297 1 2 → False :=
  fun a0 a1 a2 => G3 297 1 2 3 lt23 lt39 a0 a1 a2

theorem c246 : E m 1 2 4 → ¬ W m 297 2 4 → W m 297 1 2 → False :=
  fun a0 a1 a2 => G3 297 1 2 4 lt24 lt49 a0 a1 a2

theorem c247 : E m 1 3 4 → ¬ W m 297 2 4 → W m 297 1 3 → False :=
  fun a0 a1 a2 => G3 297 1 3 4 lt34 lt49 a0 a1 a2

theorem c248 : E m 2 0 2 → ¬ W m 297 3 2 → W m 297 2 2 → False :=
  fun a0 a1 a2 => G4 297 2 0 2 lt02 lt29 a0 a1 a2

theorem c249 : E m 2 1 2 → ¬ W m 297 3 2 → W m 297 2 1 → False :=
  fun a0 a1 a2 => G3 297 2 1 2 lt12 lt29 a0 a1 a2

theorem c250 : E m 2 1 2 → ¬ W m 297 3 2 → W m 297 2 2 → False :=
  fun a0 a1 a2 => G4 297 2 1 2 lt12 lt29 a0 a1 a2

theorem c251 : E m 2 1 3 → ¬ W m 297 3 3 → W m 297 2 1 → False :=
  fun a0 a1 a2 => G3 297 2 1 3 lt13 lt39 a0 a1 a2

theorem c252 : E m 2 1 3 → ¬ W m 297 3 3 → W m 297 2 3 → False :=
  fun a0 a1 a2 => G4 297 2 1 3 lt13 lt39 a0 a1 a2

theorem c253 : E m 2 1 4 → ¬ W m 297 3 4 → W m 297 2 1 → False :=
  fun a0 a1 a2 => G3 297 2 1 4 lt14 lt49 a0 a1 a2

theorem c254 : E m 2 1 4 → ¬ W m 297 3 4 → W m 297 2 4 → False :=
  fun a0 a1 a2 => G4 297 2 1 4 lt14 lt49 a0 a1 a2

theorem c255 : E m 2 2 3 → ¬ W m 297 3 3 → W m 297 2 2 → False :=
  fun a0 a1 a2 => G3 297 2 2 3 lt23 lt39 a0 a1 a2

theorem c256 : E m 3 1 3 → W m 297 3 3 → False :=
  fun a0 a1 => G4 297 3 1 3 lt13 lt39 a0 (f11 h) a1

theorem c257 : E m 3 2 3 → W m 297 3 2 → False :=
  fun a0 a1 => G3 297 3 2 3 lt23 lt39 a0 (f11 h) a1

theorem c258 : E m 3 2 3 → W m 297 3 3 → False :=
  fun a0 a1 => G4 297 3 2 3 lt23 lt39 a0 (f11 h) a1

theorem c259 : E m 3 2 4 → W m 297 3 2 → False :=
  fun a0 a1 => G3 297 3 2 4 lt24 lt49 a0 (f12 h) a1

theorem c260 : E m 3 3 4 → W m 297 3 3 → False :=
  fun a0 a1 => G3 297 3 3 4 lt34 lt49 a0 (f12 h) a1

theorem c261 : E m 3 3 4 → W m 297 3 4 → False :=
  fun a0 a1 => G4 297 3 3 4 lt34 lt49 a0 (f12 h) a1

theorem c262 : E m 0 0 2 → ¬ W m 437 1 0 → False :=
  fun a0 a1 => G2 437 0 0 2 lt02 lt29 a0 a1 rfl rfl

theorem c263 : E m 0 0 2 → ¬ W m 437 1 2 → False :=
  fun a0 a1 => G3 437 0 0 2 lt02 lt29 a0 a1 rfl

theorem c264 : E m 0 0 4 → ¬ W m 437 1 0 → False :=
  fun a0 a1 => G2 437 0 0 4 lt04 lt49 a0 a1 rfl rfl

theorem c265 : E m 0 0 4 → ¬ W m 437 1 4 → False :=
  fun a0 a1 => G3 437 0 0 4 lt04 lt49 a0 a1 rfl

theorem c266 : E m 0 1 2 → ¬ W m 437 1 2 → False :=
  fun a0 a1 => G4 437 0 1 2 lt12 lt29 a0 a1 rfl

theorem c267 : E m 0 1 4 → ¬ W m 437 1 4 → False :=
  fun a0 a1 => G4 437 0 1 4 lt14 lt49 a0 a1 rfl

theorem c268 : E m 0 3 4 → ¬ W m 437 1 4 → False :=
  fun a0 a1 => G4 437 0 3 4 lt34 lt49 a0 a1 rfl

theorem c269 : E m 1 0 1 → ¬ W m 437 2 1 → W m 437 1 0 → False :=
  fun a0 a1 a2 => G3 437 1 0 1 lt01 lt19 a0 a1 a2

theorem c270 : E m 1 0 2 → ¬ W m 437 2 0 → W m 437 1 0 → W m 437 1 2 → False :=
  fun a0 a1 a2 a3 => G2 437 1 0 2 lt02 lt29 a0 a1 a2 a3

theorem c271 : E m 1 0 3 → ¬ W m 437 2 3 → W m 437 1 0 → False :=
  fun a0 a1 a2 => G3 437 1 0 3 lt03 lt39 a0 a1 a2

theorem c272 : E m 1 0 4 → ¬ W m 437 2 0 → W m 437 1 0 → W m 437 1 4 → False :=
  fun a0 a1 a2 a3 => G2 437 1 0 4 lt04 lt49 a0 a1 a2 a3

theorem c273 : E m 1 2 4 → ¬ W m 437 2 2 → W m 437 1 2 → W m 437 1 4 → False :=
  fun a0 a1 a2 a3 => G2 437 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c274 : E m 1 2 4 → ¬ W m 437 2 4 → W m 437 1 2 → False :=
  fun a0 a1 a2 => G3 437 1 2 4 lt24 lt49 a0 a1 a2

theorem c275 : E m 2 0 1 → ¬ W m 437 3 1 → W m 437 2 0 → False :=
  fun a0 a1 a2 => G3 437 2 0 1 lt01 lt19 a0 a1 a2

theorem c276 : E m 2 1 4 → ¬ W m 437 3 1 → W m 437 2 1 → W m 437 2 4 → False :=
  fun a0 a1 a2 a3 => G2 437 2 1 4 lt14 lt49 a0 a1 a2 a3

theorem c277 : E m 2 2 3 → ¬ W m 437 3 2 → W m 437 2 2 → W m 437 2 3 → False :=
  fun a0 a1 a2 a3 => G2 437 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c278 : E m 3 1 2 → W m 437 3 1 → False :=
  fun a0 a1 => G3 437 3 1 2 lt12 lt29 a0 (f13 h) a1

theorem c279 : E m 3 1 2 → W m 437 3 2 → False :=
  fun a0 a1 => G4 437 3 1 2 lt12 lt29 a0 (f13 h) a1

theorem c280 : E m 0 2 6 → ¬ W m 228 1 2 → False :=
  fun a0 a1 => G2 228 0 2 6 lt26 lt69 a0 a1 rfl rfl

theorem c281 : W m 228 1 2 → ¬ W m 228 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → ¬ E m 1 2 7 → ¬ E m 1 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b16 (t := 1) (drops (r := 228) (i := 2) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c282 : W m 228 2 2 → ¬ W m 228 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → ¬ E m 2 2 7 → ¬ E m 2 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b16 (t := 2) (drops (r := 228) (i := 2) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c283 : E m 3 2 3 → W m 228 3 2 → False :=
  fun a0 a1 => G3 228 3 2 3 lt23 lt39 a0 (f14 h) a1

theorem c284 : E m 0 0 4 → ¬ W m 435 1 0 → False :=
  fun a0 a1 => G2 435 0 0 4 lt04 lt49 a0 a1 rfl rfl

theorem c285 : E m 0 1 3 → ¬ W m 435 1 3 → False :=
  fun a0 a1 => G3 435 0 1 3 lt13 lt39 a0 a1 rfl

theorem c286 : E m 1 0 3 → ¬ W m 435 2 0 → W m 435 1 0 → W m 435 1 3 → False :=
  fun a0 a1 a2 a3 => G2 435 1 0 3 lt03 lt39 a0 a1 a2 a3

theorem c287 : E m 2 0 1 → ¬ W m 435 3 1 → W m 435 2 0 → False :=
  fun a0 a1 a2 => G3 435 2 0 1 lt01 lt19 a0 a1 a2

theorem c288 : E m 3 1 2 → W m 435 3 1 → False :=
  fun a0 a1 => G3 435 3 1 2 lt12 lt29 a0 (f15 h) a1

theorem c289 : E m 0 0 1 → ¬ W m 449 1 1 → False :=
  fun a0 a1 => G3 449 0 0 1 lt01 lt19 a0 a1 rfl

theorem c290 : E m 0 0 2 → ¬ W m 449 1 2 → False :=
  fun a0 a1 => G3 449 0 0 2 lt02 lt29 a0 a1 rfl

theorem c291 : ¬ W m 449 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → ¬ E m 0 0 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b17 (t := 0) (drops (r := 449) (i := 0) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c292 : E m 1 0 1 → ¬ W m 449 2 1 → W m 449 1 0 → False :=
  fun a0 a1 a2 => G3 449 1 0 1 lt01 lt19 a0 a1 a2

theorem c293 : E m 1 0 2 → ¬ W m 449 2 2 → W m 449 1 0 → False :=
  fun a0 a1 a2 => G3 449 1 0 2 lt02 lt29 a0 a1 a2

theorem c294 : E m 1 1 2 → ¬ W m 449 2 2 → W m 449 1 1 → False :=
  fun a0 a1 a2 => G3 449 1 1 2 lt12 lt29 a0 a1 a2

theorem c295 : E m 1 1 2 → ¬ W m 449 2 2 → W m 449 1 2 → False :=
  fun a0 a1 a2 => G4 449 1 1 2 lt12 lt29 a0 a1 a2

theorem c296 : E m 1 1 3 → ¬ W m 449 2 3 → W m 449 1 1 → False :=
  fun a0 a1 a2 => G3 449 1 1 3 lt13 lt39 a0 a1 a2

theorem c297 : E m 1 1 4 → ¬ W m 449 2 4 → W m 449 1 1 → False :=
  fun a0 a1 a2 => G3 449 1 1 4 lt14 lt49 a0 a1 a2

theorem c298 : W m 449 1 1 → ¬ W m 449 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → ¬ E m 1 1 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b18 (t := 1) (drops (r := 449) (i := 1) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c299 : E m 2 1 2 → ¬ W m 449 3 2 → W m 449 2 2 → False :=
  fun a0 a1 a2 => G4 449 2 1 2 lt12 lt29 a0 a1 a2

theorem c300 : E m 2 1 3 → ¬ W m 449 3 3 → W m 449 2 1 → False :=
  fun a0 a1 a2 => G3 449 2 1 3 lt13 lt39 a0 a1 a2

theorem c301 : E m 2 1 3 → ¬ W m 449 3 3 → W m 449 2 3 → False :=
  fun a0 a1 a2 => G4 449 2 1 3 lt13 lt39 a0 a1 a2

theorem c302 : E m 2 2 3 → ¬ W m 449 3 3 → W m 449 2 2 → False :=
  fun a0 a1 a2 => G3 449 2 2 3 lt23 lt39 a0 a1 a2

theorem c303 : E m 2 2 4 → ¬ W m 449 3 4 → W m 449 2 2 → False :=
  fun a0 a1 a2 => G3 449 2 2 4 lt24 lt49 a0 a1 a2

theorem c304 : E m 2 3 4 → ¬ W m 449 3 4 → W m 449 2 3 → False :=
  fun a0 a1 a2 => G3 449 2 3 4 lt34 lt49 a0 a1 a2

theorem c305 : W m 449 2 4 → ¬ W m 449 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b19 (t := 2) (drops (r := 449) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c306 : E m 3 2 3 → W m 449 3 2 → False :=
  fun a0 a1 => G3 449 3 2 3 lt23 lt39 a0 (f16 h) a1

theorem c307 : E m 3 3 4 → W m 449 3 3 → False :=
  fun a0 a1 => G3 449 3 3 4 lt34 lt49 a0 (f17 h) a1

theorem c308 : W m 449 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b20 (t := 3) (drops (r := 449) (i := 3) (b := 5) (by decide) (by decide) a0 (f16 h)) a1 a2

theorem c309 : W m 449 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b19 (t := 3) (drops (r := 449) (i := 4) (b := 5) (by decide) (by decide) a0 (f17 h)) a1

theorem c310 : E m 0 2 3 → ¬ W m 484 1 3 → False :=
  fun a0 a1 => G3 484 0 2 3 lt23 lt39 a0 a1 rfl

theorem c311 : E m 0 3 4 → W m 484 1 4 → False :=
  fun a0 a1 => G5 484 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c312 : ¬ W m 484 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b4 (t := 0) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c313 : W m 484 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b21 (t := 0) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c314 : E m 1 2 3 → ¬ W m 484 2 3 → W m 484 1 2 → False :=
  fun a0 a1 a2 => G3 484 1 2 3 lt23 lt39 a0 a1 a2

theorem c315 : E m 1 2 3 → ¬ W m 484 2 3 → W m 484 1 3 → False :=
  fun a0 a1 a2 => G4 484 1 2 3 lt23 lt39 a0 a1 a2

theorem c316 : W m 484 1 2 → ¬ W m 484 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b4 (t := 1) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c317 : W m 484 1 3 → ¬ W m 484 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b1 (t := 1) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c318 : ¬ W m 484 1 4 → W m 484 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b21 (t := 1) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c319 : E m 2 2 3 → ¬ W m 484 3 3 → W m 484 2 2 → False :=
  fun a0 a1 a2 => G3 484 2 2 3 lt23 lt39 a0 a1 a2

theorem c320 : W m 484 2 2 → ¬ W m 484 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b4 (t := 2) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c321 : W m 484 2 3 → ¬ W m 484 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b1 (t := 2) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c322 : ¬ W m 484 2 4 → W m 484 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b21 (t := 2) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c323 : E m 3 2 3 → W m 484 3 2 → False :=
  fun a0 a1 => G3 484 3 2 3 lt23 lt39 a0 (f18 h) a1

theorem c324 : W m 484 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b1 (t := 3) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 (f18 h)) a1

theorem c325 : ¬ W m 484 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b21 (t := 3) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 (f19 h)) a1 a2

theorem c326 : E m 0 0 1 → ¬ W m 497 1 1 → False :=
  fun a0 a1 => G3 497 0 0 1 lt01 lt19 a0 a1 rfl

theorem c327 : E m 0 0 2 → ¬ W m 497 1 2 → False :=
  fun a0 a1 => G3 497 0 0 2 lt02 lt29 a0 a1 rfl

theorem c328 : E m 0 1 2 → W m 497 1 2 → False :=
  fun a0 a1 => G5 497 0 1 2 lt12 lt29 a0 a1 bitZero bitZero

theorem c329 : ¬ W m 497 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → False :=
  fun a0 a1 a2 a3 => b8 (t := 0) (drops (r := 497) (i := 0) (b := 3) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c330 : E m 1 0 1 → ¬ W m 497 2 1 → W m 497 1 0 → False :=
  fun a0 a1 a2 => G3 497 1 0 1 lt01 lt19 a0 a1 a2

theorem c331 : E m 1 0 2 → ¬ W m 497 2 2 → W m 497 1 0 → False :=
  fun a0 a1 a2 => G3 497 1 0 2 lt02 lt29 a0 a1 a2

theorem c332 : E m 1 0 3 → ¬ W m 497 2 3 → W m 497 1 0 → False :=
  fun a0 a1 a2 => G3 497 1 0 3 lt03 lt39 a0 a1 a2

theorem c333 : E m 1 1 2 → ¬ W m 497 2 2 → W m 497 1 1 → False :=
  fun a0 a1 a2 => G3 497 1 1 2 lt12 lt29 a0 a1 a2

theorem c334 : W m 497 1 0 → ¬ W m 497 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → ¬ E m 1 0 3 → False :=
  fun a0 a1 a2 a3 a4 => b8 (t := 1) (drops (r := 497) (i := 0) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c335 : W m 497 1 1 → ¬ W m 497 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → False :=
  fun a0 a1 a2 a3 => b6 (t := 1) (drops (r := 497) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c336 : W m 497 1 2 → ¬ W m 497 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b11 (t := 1) (drops (r := 497) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c337 : ¬ W m 497 1 2 → W m 497 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b9 (t := 1) (rises (r := 497) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c338 : E m 2 0 1 → ¬ W m 497 3 1 → W m 497 2 0 → False :=
  fun a0 a1 a2 => G3 497 2 0 1 lt01 lt19 a0 a1 a2

theorem c339 : E m 2 0 2 → ¬ W m 497 3 2 → W m 497 2 0 → False :=
  fun a0 a1 a2 => G3 497 2 0 2 lt02 lt29 a0 a1 a2

theorem c340 : E m 2 0 2 → ¬ W m 497 3 2 → W m 497 2 2 → False :=
  fun a0 a1 a2 => G4 497 2 0 2 lt02 lt29 a0 a1 a2

theorem c341 : E m 2 1 2 → ¬ W m 497 3 2 → W m 497 2 1 → False :=
  fun a0 a1 a2 => G3 497 2 1 2 lt12 lt29 a0 a1 a2

theorem c342 : E m 2 1 2 → ¬ W m 497 3 2 → W m 497 2 2 → False :=
  fun a0 a1 a2 => G4 497 2 1 2 lt12 lt29 a0 a1 a2

theorem c343 : W m 497 2 1 → ¬ W m 497 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → False :=
  fun a0 a1 a2 a3 => b6 (t := 2) (drops (r := 497) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c344 : W m 497 2 2 → ¬ W m 497 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b11 (t := 2) (drops (r := 497) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c345 : ¬ W m 497 2 2 → W m 497 3 2 → ¬ E m 2 0 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 a3 => b9 (t := 2) (rises (r := 497) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c346 : W m 497 2 3 → ¬ W m 497 3 3 → False :=
  fun a0 a1 => b22 (t := 2) (drops (r := 497) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c347 : E m 3 1 2 → W m 497 3 1 → False :=
  fun a0 a1 => G3 497 3 1 2 lt12 lt29 a0 (f20 h) a1

theorem c348 : E m 3 1 2 → W m 497 3 2 → False :=
  fun a0 a1 => G4 497 3 1 2 lt12 lt29 a0 (f20 h) a1

theorem c349 : E m 3 2 3 → W m 497 3 2 → W m 497 3 3 → False :=
  fun a0 a1 a2 => G2 497 3 2 3 lt23 lt39 a0 (f20 h) a1 a2

theorem c350 : W m 497 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b11 (t := 3) (drops (r := 497) (i := 2) (b := 3) (by decide) (by decide) a0 (f20 h)) a1

theorem c351 : E m 0 0 1 → ¬ W m 385 1 1 → False :=
  fun a0 a1 => G3 385 0 0 1 lt01 lt19 a0 a1 rfl

theorem c352 : E m 0 0 2 → ¬ W m 385 1 2 → False :=
  fun a0 a1 => G3 385 0 0 2 lt02 lt29 a0 a1 rfl

theorem c353 : E m 1 1 2 → ¬ W m 385 2 2 → W m 385 1 1 → False :=
  fun a0 a1 a2 => G3 385 1 1 2 lt12 lt29 a0 a1 a2

theorem c354 : E m 1 1 2 → ¬ W m 385 2 2 → W m 385 1 2 → False :=
  fun a0 a1 a2 => G4 385 1 1 2 lt12 lt29 a0 a1 a2

theorem c355 : E m 1 1 4 → ¬ W m 385 2 4 → W m 385 1 1 → False :=
  fun a0 a1 a2 => G3 385 1 1 4 lt14 lt49 a0 a1 a2

theorem c356 : E m 2 2 3 → ¬ W m 385 3 3 → W m 385 2 2 → False :=
  fun a0 a1 a2 => G3 385 2 2 3 lt23 lt39 a0 a1 a2

theorem c357 : E m 2 2 4 → ¬ W m 385 3 4 → W m 385 2 2 → False :=
  fun a0 a1 a2 => G3 385 2 2 4 lt24 lt49 a0 a1 a2

theorem c358 : E m 2 4 5 → ¬ W m 385 3 5 → W m 385 2 4 → False :=
  fun a0 a1 a2 => G3 385 2 4 5 lt45 lt59 a0 a1 a2

theorem c359 : E m 3 3 5 → W m 385 3 3 → False :=
  fun a0 a1 => G3 385 3 3 5 lt35 lt59 a0 (f21 h) a1

theorem c360 : E m 3 3 5 → W m 385 3 5 → False :=
  fun a0 a1 => G4 385 3 3 5 lt35 lt59 a0 (f21 h) a1

theorem c361 : E m 3 4 5 → W m 385 3 4 → False :=
  fun a0 a1 => G3 385 3 4 5 lt45 lt59 a0 (f21 h) a1

theorem c362 : W m 385 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → ¬ E m 3 3 6 → False :=
  fun a0 a1 a2 a3 => b23 (t := 3) (drops (r := 385) (i := 3) (b := 6) (by decide) (by decide) a0 (f22 h)) a1 a2 a3

theorem c363 : E m 0 0 4 → ¬ W m 273 1 0 → False :=
  fun a0 a1 => G2 273 0 0 4 lt04 lt49 a0 a1 rfl rfl

theorem c364 : E m 1 0 1 → ¬ W m 273 2 1 → W m 273 1 0 → False :=
  fun a0 a1 a2 => G3 273 1 0 1 lt01 lt19 a0 a1 a2

theorem c365 : E m 1 0 2 → ¬ W m 273 2 2 → W m 273 1 0 → False :=
  fun a0 a1 a2 => G3 273 1 0 2 lt02 lt29 a0 a1 a2

theorem c366 : E m 2 1 2 → ¬ W m 273 3 2 → W m 273 2 1 → False :=
  fun a0 a1 a2 => G3 273 2 1 2 lt12 lt29 a0 a1 a2

theorem c367 : E m 2 1 2 → ¬ W m 273 3 2 → W m 273 2 2 → False :=
  fun a0 a1 a2 => G4 273 2 1 2 lt12 lt29 a0 a1 a2

theorem c368 : E m 2 1 3 → ¬ W m 273 3 3 → W m 273 2 1 → False :=
  fun a0 a1 a2 => G3 273 2 1 3 lt13 lt39 a0 a1 a2

theorem c369 : E m 2 2 3 → ¬ W m 273 3 3 → W m 273 2 2 → False :=
  fun a0 a1 a2 => G3 273 2 2 3 lt23 lt39 a0 a1 a2

theorem c370 : E m 3 2 3 → W m 273 3 2 → False :=
  fun a0 a1 => G3 273 3 2 3 lt23 lt39 a0 (f23 h) a1

theorem c371 : E m 3 3 4 → W m 273 3 3 → False :=
  fun a0 a1 => G3 273 3 3 4 lt34 lt49 a0 (f24 h) a1

theorem c372 : ¬ W m 164 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → ¬ E m 0 2 7 → ¬ E m 0 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b16 (t := 0) (drops (r := 164) (i := 2) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5 a6

theorem c373 : W m 164 1 2 → ¬ W m 164 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → ¬ E m 1 2 7 → ¬ E m 1 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b16 (t := 1) (drops (r := 164) (i := 2) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c374 : E m 2 2 4 → ¬ W m 164 3 4 → W m 164 2 2 → False :=
  fun a0 a1 a2 => G3 164 2 2 4 lt24 lt49 a0 a1 a2

theorem c375 : E m 3 4 5 → W m 164 3 4 → False :=
  fun a0 a1 => G3 164 3 4 5 lt45 lt59 a0 (f25 h) a1

theorem c376 : E m 0 2 4 → ¬ W m 180 1 2 → False :=
  fun a0 a1 => G2 180 0 2 4 lt24 lt49 a0 a1 rfl rfl

theorem c377 : W m 180 1 2 → ¬ W m 180 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → ¬ E m 1 2 7 → ¬ E m 1 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b16 (t := 1) (drops (r := 180) (i := 2) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c378 : W m 180 2 2 → ¬ W m 180 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → ¬ E m 2 2 7 → ¬ E m 2 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b16 (t := 2) (drops (r := 180) (i := 2) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c379 : E m 3 2 3 → W m 180 3 2 → False :=
  fun a0 a1 => G3 180 3 2 3 lt23 lt39 a0 (f26 h) a1

theorem c380 : E m 0 0 1 → ¬ W m 257 1 1 → False :=
  fun a0 a1 => G3 257 0 0 1 lt01 lt19 a0 a1 rfl

theorem c381 : E m 0 0 2 → ¬ W m 257 1 2 → False :=
  fun a0 a1 => G3 257 0 0 2 lt02 lt29 a0 a1 rfl

theorem c382 : E m 1 1 2 → ¬ W m 257 2 2 → W m 257 1 1 → False :=
  fun a0 a1 a2 => G3 257 1 1 2 lt12 lt29 a0 a1 a2

theorem c383 : E m 1 1 2 → ¬ W m 257 2 2 → W m 257 1 2 → False :=
  fun a0 a1 a2 => G4 257 1 1 2 lt12 lt29 a0 a1 a2

theorem c384 : E m 2 2 3 → ¬ W m 257 3 3 → W m 257 2 2 → False :=
  fun a0 a1 a2 => G3 257 2 2 3 lt23 lt39 a0 a1 a2

theorem c385 : E m 3 3 6 → W m 257 3 3 → False :=
  fun a0 a1 => G3 257 3 3 6 lt36 lt69 a0 (f27 h) a1

theorem c386 : E m 0 0 1 → ¬ W m 313 1 1 → False :=
  fun a0 a1 => G3 313 0 0 1 lt01 lt19 a0 a1 rfl

theorem c387 : E m 0 0 2 → ¬ W m 313 1 2 → False :=
  fun a0 a1 => G3 313 0 0 2 lt02 lt29 a0 a1 rfl

theorem c388 : E m 0 0 3 → ¬ W m 313 1 0 → False :=
  fun a0 a1 => G2 313 0 0 3 lt03 lt39 a0 a1 rfl rfl

theorem c389 : E m 0 2 4 → ¬ W m 313 1 4 → False :=
  fun a0 a1 => G4 313 0 2 4 lt24 lt49 a0 a1 rfl

theorem c390 : E m 0 3 4 → ¬ W m 313 1 3 → False :=
  fun a0 a1 => G2 313 0 3 4 lt34 lt49 a0 a1 rfl rfl

theorem c391 : E m 0 4 5 → ¬ W m 313 1 4 → False :=
  fun a0 a1 => G2 313 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c392 : E m 1 0 4 → ¬ W m 313 2 0 → W m 313 1 0 → W m 313 1 4 → False :=
  fun a0 a1 a2 a3 => G2 313 1 0 4 lt04 lt49 a0 a1 a2 a3

theorem c393 : E m 1 1 3 → ¬ W m 313 2 1 → W m 313 1 1 → W m 313 1 3 → False :=
  fun a0 a1 a2 a3 => G2 313 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c394 : E m 1 2 4 → ¬ W m 313 2 2 → W m 313 1 2 → W m 313 1 4 → False :=
  fun a0 a1 a2 a3 => G2 313 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c395 : E m 2 0 1 → ¬ W m 313 3 1 → W m 313 2 0 → False :=
  fun a0 a1 a2 => G3 313 2 0 1 lt01 lt19 a0 a1 a2

theorem c396 : E m 2 1 2 → ¬ W m 313 3 2 → W m 313 2 2 → False :=
  fun a0 a1 a2 => G4 313 2 1 2 lt12 lt29 a0 a1 a2

theorem c397 : W m 313 2 1 → ¬ W m 313 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → ¬ E m 2 1 4 → ¬ E m 2 1 5 → ¬ E m 2 1 6 → ¬ E m 2 1 7 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b24 (t := 2) (drops (r := 313) (i := 1) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c398 : E m 3 1 2 → W m 313 3 1 → False :=
  fun a0 a1 => G3 313 3 1 2 lt12 lt29 a0 (f28 h) a1

theorem c399 : E m 3 2 3 → W m 313 3 2 → False :=
  fun a0 a1 => G3 313 3 2 3 lt23 lt39 a0 (f29 h) a1

theorem c400 : E m 0 0 2 → ¬ W m 421 1 0 → False :=
  fun a0 a1 => G2 421 0 0 2 lt02 lt29 a0 a1 rfl rfl

theorem c401 : E m 0 0 3 → ¬ W m 421 1 3 → False :=
  fun a0 a1 => G3 421 0 0 3 lt03 lt39 a0 a1 rfl

theorem c402 : E m 0 0 5 → ¬ W m 421 1 0 → False :=
  fun a0 a1 => G2 421 0 0 5 lt05 lt59 a0 a1 rfl rfl

theorem c403 : E m 0 1 2 → ¬ W m 421 1 2 → False :=
  fun a0 a1 => G4 421 0 1 2 lt12 lt29 a0 a1 rfl

theorem c404 : E m 0 2 5 → ¬ W m 421 1 2 → False :=
  fun a0 a1 => G2 421 0 2 5 lt25 lt59 a0 a1 rfl rfl

theorem c405 : E m 1 0 1 → ¬ W m 421 2 1 → W m 421 1 0 → False :=
  fun a0 a1 a2 => G3 421 1 0 1 lt01 lt19 a0 a1 a2

theorem c406 : E m 1 0 2 → ¬ W m 421 2 0 → W m 421 1 0 → W m 421 1 2 → False :=
  fun a0 a1 a2 a3 => G2 421 1 0 2 lt02 lt29 a0 a1 a2 a3

theorem c407 : E m 1 0 2 → ¬ W m 421 2 2 → W m 421 1 2 → False :=
  fun a0 a1 a2 => G4 421 1 0 2 lt02 lt29 a0 a1 a2

theorem c408 : E m 1 1 2 → ¬ W m 421 2 2 → W m 421 1 2 → False :=
  fun a0 a1 a2 => G4 421 1 1 2 lt12 lt29 a0 a1 a2

theorem c409 : E m 1 1 3 → ¬ W m 421 2 3 → W m 421 1 3 → False :=
  fun a0 a1 a2 => G4 421 1 1 3 lt13 lt39 a0 a1 a2

theorem c410 : E m 1 2 4 → ¬ W m 421 2 4 → W m 421 1 2 → False :=
  fun a0 a1 a2 => G3 421 1 2 4 lt24 lt49 a0 a1 a2

theorem c411 : E m 1 3 4 → ¬ W m 421 2 4 → W m 421 1 3 → False :=
  fun a0 a1 a2 => G3 421 1 3 4 lt34 lt49 a0 a1 a2

theorem c412 : E m 2 0 2 → ¬ W m 421 3 2 → W m 421 2 2 → False :=
  fun a0 a1 a2 => G4 421 2 0 2 lt02 lt29 a0 a1 a2

theorem c413 : E m 2 0 3 → ¬ W m 421 3 3 → W m 421 2 0 → False :=
  fun a0 a1 a2 => G3 421 2 0 3 lt03 lt39 a0 a1 a2

theorem c414 : E m 2 1 2 → ¬ W m 421 3 2 → W m 421 2 1 → False :=
  fun a0 a1 a2 => G3 421 2 1 2 lt12 lt29 a0 a1 a2

theorem c415 : E m 2 1 2 → ¬ W m 421 3 2 → W m 421 2 2 → False :=
  fun a0 a1 a2 => G4 421 2 1 2 lt12 lt29 a0 a1 a2

theorem c416 : E m 2 1 3 → ¬ W m 421 3 3 → W m 421 2 1 → False :=
  fun a0 a1 a2 => G3 421 2 1 3 lt13 lt39 a0 a1 a2

theorem c417 : E m 2 2 4 → ¬ W m 421 3 2 → W m 421 2 2 → W m 421 2 4 → False :=
  fun a0 a1 a2 a3 => G2 421 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c418 : E m 2 3 4 → ¬ W m 421 3 3 → W m 421 2 3 → W m 421 2 4 → False :=
  fun a0 a1 a2 a3 => G2 421 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c419 : E m 3 2 3 → W m 421 3 2 → False :=
  fun a0 a1 => G3 421 3 2 3 lt23 lt39 a0 (f30 h) a1

theorem c420 : E m 3 2 3 → W m 421 3 3 → False :=
  fun a0 a1 => G4 421 3 2 3 lt23 lt39 a0 (f30 h) a1

theorem c421 : E m 0 1 2 → ¬ W m 501 1 2 → False :=
  fun a0 a1 => G4 501 0 1 2 lt12 lt29 a0 a1 rfl

theorem c422 : E m 0 1 3 → W m 501 1 3 → False :=
  fun a0 a1 => G5 501 0 1 3 lt13 lt39 a0 a1 bitZero bitZero

theorem c423 : ¬ W m 501 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → False :=
  fun a0 a1 a2 a3 => b8 (t := 0) (drops (r := 501) (i := 0) (b := 3) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c424 : W m 501 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b13 (t := 0) (rises (r := 501) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c425 : ¬ W m 501 1 2 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b11 (t := 0) (drops (r := 501) (i := 2) (b := 3) (by decide) (by decide) rfl a0) a1

theorem c426 : W m 501 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b10 (t := 0) (rises (r := 501) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c427 : E m 1 0 2 → ¬ W m 501 2 0 → W m 501 1 0 → W m 501 1 2 → False :=
  fun a0 a1 a2 a3 => G2 501 1 0 2 lt02 lt29 a0 a1 a2 a3

theorem c428 : E m 1 2 3 → W m 501 2 2 → ¬ W m 501 1 3 → False :=
  fun a0 a1 a2 => G1 501 1 2 3 lt23 lt39 a0 a1 a2

theorem c429 : ¬ W m 501 1 1 → W m 501 2 1 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b13 (t := 1) (rises (r := 501) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c430 : E m 2 0 1 → ¬ W m 501 3 1 → W m 501 2 0 → False :=
  fun a0 a1 a2 => G3 501 2 0 1 lt01 lt19 a0 a1 a2

theorem c431 : E m 2 1 2 → W m 501 3 2 → ¬ W m 501 2 1 → ¬ W m 501 2 2 → False :=
  fun a0 a1 a2 a3 => G5 501 2 1 2 lt12 lt29 a0 a1 a2 a3

theorem c432 : W m 501 2 0 → ¬ W m 501 3 0 → ¬ E m 2 0 1 → ¬ E m 2 0 2 → ¬ E m 2 0 3 → False :=
  fun a0 a1 a2 a3 a4 => b8 (t := 2) (drops (r := 501) (i := 0) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c433 : E m 3 0 1 → W m 501 3 0 → False :=
  fun a0 a1 => G3 501 3 0 1 lt01 lt19 a0 (f31 h) a1

theorem c434 : W m 501 3 1 → ¬ E m 3 1 2 → ¬ E m 3 1 3 → False :=
  fun a0 a1 a2 => b6 (t := 3) (drops (r := 501) (i := 1) (b := 3) (by decide) (by decide) a0 (f31 h)) a1 a2

theorem c435 : ¬ W m 501 3 2 → ¬ E m 3 0 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 a2 => b9 (t := 3) (rises (r := 501) (i := 2) (b := 0) (by decide) (by decide) a0 (f32 h)) a1 a2

theorem c436 : ¬ W m 488 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b1 (t := 0) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c437 : W m 488 1 3 → ¬ W m 488 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b1 (t := 1) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c438 : W m 488 2 3 → ¬ W m 488 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b1 (t := 2) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c439 : W m 488 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b1 (t := 3) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 (f33 h)) a1

theorem c440 : E m 0 5 6 → W m 444 1 5 → False :=
  fun a0 a1 => G1 444 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c441 : ¬ W m 444 1 5 → W m 444 2 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b25 (t := 1) (rises (r := 444) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c442 : E m 2 4 5 → W m 444 3 4 → ¬ W m 444 2 5 → False :=
  fun a0 a1 a2 => G1 444 2 4 5 lt45 lt59 a0 a1 a2

theorem c443 : E m 3 3 4 → ¬ W m 444 3 4 → False :=
  fun a0 a1 => G1 444 3 3 4 lt34 lt49 a0 (f34 h) a1

theorem c444 : E m 0 1 2 → ¬ W m 146 1 2 → False :=
  fun a0 a1 => G3 146 0 1 2 lt12 lt29 a0 a1 rfl

theorem c445 : W m 146 1 2 → ¬ W m 146 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → ¬ E m 1 2 7 → ¬ E m 1 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b16 (t := 1) (drops (r := 146) (i := 2) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c446 : E m 2 2 3 → ¬ W m 146 3 3 → W m 146 2 2 → False :=
  fun a0 a1 a2 => G3 146 2 2 3 lt23 lt39 a0 a1 a2

theorem c447 : E m 3 3 4 → W m 146 3 3 → False :=
  fun a0 a1 => G3 146 3 3 4 lt34 lt49 a0 (f35 h) a1

theorem c448 : E m 3 3 5 → W m 146 3 3 → False :=
  fun a0 a1 => G3 146 3 3 5 lt35 lt59 a0 (f36 h) a1

theorem c449 : E m 0 1 2 → ¬ W m 210 1 2 → False :=
  fun a0 a1 => G3 210 0 1 2 lt12 lt29 a0 a1 rfl

theorem c450 : E m 0 4 6 → ¬ W m 210 1 4 → False :=
  fun a0 a1 => G2 210 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c451 : ¬ W m 210 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 5 → ¬ E m 0 1 6 → ¬ E m 0 1 7 → ¬ E m 0 1 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b26 (t := 0) (drops (r := 210) (i := 1) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5 a6 a7

theorem c452 : E m 1 1 4 → ¬ W m 210 2 1 → W m 210 1 1 → W m 210 1 4 → False :=
  fun a0 a1 a2 a3 => G2 210 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c453 : E m 1 2 4 → ¬ W m 210 2 2 → W m 210 1 2 → W m 210 1 4 → False :=
  fun a0 a1 a2 a3 => G2 210 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c454 : E m 2 1 3 → ¬ W m 210 3 3 → W m 210 2 1 → False :=
  fun a0 a1 a2 => G3 210 2 1 3 lt13 lt39 a0 a1 a2

theorem c455 : W m 210 2 2 → ¬ W m 210 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → ¬ E m 2 2 7 → ¬ E m 2 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b16 (t := 2) (drops (r := 210) (i := 2) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c456 : E m 3 2 3 → W m 210 3 2 → False :=
  fun a0 a1 => G3 210 3 2 3 lt23 lt39 a0 (f37 h) a1

theorem c457 : E m 3 3 4 → W m 210 3 3 → False :=
  fun a0 a1 => G3 210 3 3 4 lt34 lt49 a0 (f38 h) a1

theorem c458 : ¬ W m 500 1 2 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b11 (t := 0) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) rfl a0) a1

theorem c459 : W m 500 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b27 (t := 0) (rises (r := 500) (i := 3) (b := 2) (by decide) (by decide) bitZero a0) a1

theorem c460 : W m 500 1 2 → ¬ W m 500 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b11 (t := 1) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c461 : ¬ W m 500 1 3 → W m 500 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b27 (t := 1) (rises (r := 500) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c462 : W m 500 2 2 → ¬ W m 500 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b11 (t := 2) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c463 : ¬ W m 500 2 3 → W m 500 3 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b27 (t := 2) (rises (r := 500) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c464 : W m 500 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b11 (t := 3) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 (f39 h)) a1

theorem c465 : ¬ W m 500 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b27 (t := 3) (rises (r := 500) (i := 3) (b := 2) (by decide) (by decide) a0 (f40 h)) a1

theorem c466 : E m 0 0 1 → ¬ W m 403 1 0 → False :=
  fun a0 a1 => G2 403 0 0 1 lt01 lt19 a0 a1 rfl rfl

theorem c467 : E m 0 0 4 → ¬ W m 403 1 0 → False :=
  fun a0 a1 => G2 403 0 0 4 lt04 lt49 a0 a1 rfl rfl

theorem c468 : E m 0 1 2 → ¬ W m 403 1 2 → False :=
  fun a0 a1 => G3 403 0 1 2 lt12 lt29 a0 a1 rfl

theorem c469 : E m 1 0 2 → ¬ W m 403 2 0 → W m 403 1 0 → W m 403 1 2 → False :=
  fun a0 a1 a2 a3 => G2 403 1 0 2 lt02 lt29 a0 a1 a2 a3

theorem c470 : E m 1 0 2 → ¬ W m 403 2 2 → W m 403 1 0 → False :=
  fun a0 a1 a2 => G3 403 1 0 2 lt02 lt29 a0 a1 a2

theorem c471 : E m 2 0 3 → ¬ W m 403 3 3 → W m 403 2 0 → False :=
  fun a0 a1 a2 => G3 403 2 0 3 lt03 lt39 a0 a1 a2

theorem c472 : E m 2 1 2 → ¬ W m 403 3 2 → W m 403 2 2 → False :=
  fun a0 a1 a2 => G4 403 2 1 2 lt12 lt29 a0 a1 a2

theorem c473 : W m 403 2 2 → ¬ W m 403 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b28 (t := 2) (drops (r := 403) (i := 2) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c474 : E m 3 2 3 → W m 403 3 2 → False :=
  fun a0 a1 => G3 403 3 2 3 lt23 lt39 a0 (f41 h) a1

theorem c475 : E m 3 2 3 → W m 403 3 3 → False :=
  fun a0 a1 => G4 403 3 2 3 lt23 lt39 a0 (f41 h) a1

theorem c476 : ¬ W m 506 1 1 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b14 (t := 0) (drops (r := 506) (i := 1) (b := 2) (by decide) (by decide) rfl a0) a1

theorem c477 : W m 506 1 1 → ¬ W m 506 2 1 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b14 (t := 1) (drops (r := 506) (i := 1) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c478 : W m 506 2 1 → ¬ W m 506 3 1 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b14 (t := 2) (drops (r := 506) (i := 1) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c479 : W m 506 3 1 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b14 (t := 3) (drops (r := 506) (i := 1) (b := 2) (by decide) (by decide) a0 (f42 h)) a1

theorem c480 : E m 0 1 2 → ¬ W m 178 1 2 → False :=
  fun a0 a1 => G3 178 0 1 2 lt12 lt29 a0 a1 rfl

theorem c481 : E m 0 4 5 → ¬ W m 178 1 4 → False :=
  fun a0 a1 => G2 178 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c482 : E m 0 5 7 → ¬ W m 178 1 5 → False :=
  fun a0 a1 => G2 178 0 5 7 lt57 lt79 a0 a1 rfl rfl

theorem c483 : ¬ W m 178 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 5 → ¬ E m 0 1 6 → ¬ E m 0 1 7 → ¬ E m 0 1 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b26 (t := 0) (drops (r := 178) (i := 1) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5 a6 a7

theorem c484 : E m 1 1 4 → ¬ W m 178 2 1 → W m 178 1 1 → W m 178 1 4 → False :=
  fun a0 a1 a2 a3 => G2 178 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c485 : E m 1 1 5 → ¬ W m 178 2 1 → W m 178 1 1 → W m 178 1 5 → False :=
  fun a0 a1 a2 a3 => G2 178 1 1 5 lt15 lt59 a0 a1 a2 a3

theorem c486 : E m 1 2 4 → ¬ W m 178 2 2 → W m 178 1 2 → W m 178 1 4 → False :=
  fun a0 a1 a2 a3 => G2 178 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c487 : E m 2 1 2 → ¬ W m 178 3 2 → W m 178 2 1 → False :=
  fun a0 a1 a2 => G3 178 2 1 2 lt12 lt29 a0 a1 a2

theorem c488 : E m 2 1 3 → ¬ W m 178 3 3 → W m 178 2 1 → False :=
  fun a0 a1 a2 => G3 178 2 1 3 lt13 lt39 a0 a1 a2

theorem c489 : W m 178 2 2 → ¬ W m 178 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → ¬ E m 2 2 7 → ¬ E m 2 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b16 (t := 2) (drops (r := 178) (i := 2) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c490 : E m 3 2 3 → W m 178 3 2 → False :=
  fun a0 a1 => G3 178 3 2 3 lt23 lt39 a0 (f43 h) a1

theorem c491 : E m 3 3 4 → W m 178 3 3 → False :=
  fun a0 a1 => G3 178 3 3 4 lt34 lt49 a0 (f44 h) a1

theorem c492 : E m 0 2 3 → ¬ W m 428 1 2 → False :=
  fun a0 a1 => G2 428 0 2 3 lt23 lt39 a0 a1 rfl rfl

theorem c493 : ¬ W m 428 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → False :=
  fun a0 a1 a2 a3 a4 => b28 (t := 0) (drops (r := 428) (i := 2) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c494 : W m 428 1 2 → ¬ W m 428 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b28 (t := 1) (drops (r := 428) (i := 2) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c495 : W m 428 2 2 → ¬ W m 428 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b28 (t := 2) (drops (r := 428) (i := 2) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c496 : E m 3 2 3 → W m 428 3 2 → False :=
  fun a0 a1 => G3 428 3 2 3 lt23 lt39 a0 (f45 h) a1

theorem c497 : E m 0 0 2 → ¬ W m 429 1 0 → False :=
  fun a0 a1 => G2 429 0 0 2 lt02 lt29 a0 a1 rfl rfl

theorem c498 : E m 0 0 2 → ¬ W m 429 1 2 → False :=
  fun a0 a1 => G3 429 0 0 2 lt02 lt29 a0 a1 rfl

theorem c499 : E m 0 0 3 → ¬ W m 429 1 0 → False :=
  fun a0 a1 => G2 429 0 0 3 lt03 lt39 a0 a1 rfl rfl

theorem c500 : E m 0 0 3 → ¬ W m 429 1 3 → False :=
  fun a0 a1 => G3 429 0 0 3 lt03 lt39 a0 a1 rfl

theorem c501 : E m 0 1 2 → ¬ W m 429 1 2 → False :=
  fun a0 a1 => G4 429 0 1 2 lt12 lt29 a0 a1 rfl

theorem c502 : E m 0 1 3 → ¬ W m 429 1 3 → False :=
  fun a0 a1 => G4 429 0 1 3 lt13 lt39 a0 a1 rfl

theorem c503 : E m 0 2 3 → ¬ W m 429 1 2 → False :=
  fun a0 a1 => G2 429 0 2 3 lt23 lt39 a0 a1 rfl rfl

theorem c504 : E m 0 2 3 → ¬ W m 429 1 3 → False :=
  fun a0 a1 => G3 429 0 2 3 lt23 lt39 a0 a1 rfl

theorem c505 : E m 1 0 1 → ¬ W m 429 2 1 → W m 429 1 0 → False :=
  fun a0 a1 a2 => G3 429 1 0 1 lt01 lt19 a0 a1 a2

theorem c506 : E m 1 0 2 → ¬ W m 429 2 2 → W m 429 1 2 → False :=
  fun a0 a1 a2 => G4 429 1 0 2 lt02 lt29 a0 a1 a2

theorem c507 : E m 1 0 3 → ¬ W m 429 2 0 → W m 429 1 0 → W m 429 1 3 → False :=
  fun a0 a1 a2 a3 => G2 429 1 0 3 lt03 lt39 a0 a1 a2 a3

theorem c508 : E m 1 0 3 → ¬ W m 429 2 3 → W m 429 1 3 → False :=
  fun a0 a1 a2 => G4 429 1 0 3 lt03 lt39 a0 a1 a2

theorem c509 : E m 1 0 4 → ¬ W m 429 2 4 → W m 429 1 0 → False :=
  fun a0 a1 a2 => G3 429 1 0 4 lt04 lt49 a0 a1 a2

theorem c510 : E m 1 1 2 → ¬ W m 429 2 2 → W m 429 1 2 → False :=
  fun a0 a1 a2 => G4 429 1 1 2 lt12 lt29 a0 a1 a2

theorem c511 : E m 1 1 3 → ¬ W m 429 2 3 → W m 429 1 3 → False :=
  fun a0 a1 a2 => G4 429 1 1 3 lt13 lt39 a0 a1 a2

theorem c512 : E m 1 2 3 → ¬ W m 429 2 2 → W m 429 1 2 → W m 429 1 3 → False :=
  fun a0 a1 a2 a3 => G2 429 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c513 : E m 1 2 4 → ¬ W m 429 2 4 → W m 429 1 2 → False :=
  fun a0 a1 a2 => G3 429 1 2 4 lt24 lt49 a0 a1 a2

theorem c514 : E m 2 0 1 → ¬ W m 429 3 1 → W m 429 2 0 → False :=
  fun a0 a1 a2 => G3 429 2 0 1 lt01 lt19 a0 a1 a2

theorem c515 : E m 2 1 4 → ¬ W m 429 3 1 → W m 429 2 1 → W m 429 2 4 → False :=
  fun a0 a1 a2 a3 => G2 429 2 1 4 lt14 lt49 a0 a1 a2 a3

theorem c516 : E m 2 2 3 → ¬ W m 429 3 2 → W m 429 2 2 → W m 429 2 3 → False :=
  fun a0 a1 a2 a3 => G2 429 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c517 : E m 2 2 4 → ¬ W m 429 3 2 → W m 429 2 2 → W m 429 2 4 → False :=
  fun a0 a1 a2 a3 => G2 429 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c518 : E m 3 1 2 → W m 429 3 1 → False :=
  fun a0 a1 => G3 429 3 1 2 lt12 lt29 a0 (f46 h) a1

theorem c519 : E m 3 1 2 → W m 429 3 2 → False :=
  fun a0 a1 => G4 429 3 1 2 lt12 lt29 a0 (f46 h) a1

theorem c520 : E m 0 3 4 → ¬ W m 312 1 3 → False :=
  fun a0 a1 => G2 312 0 3 4 lt34 lt49 a0 a1 rfl rfl

theorem c521 : E m 0 5 6 → W m 312 1 5 → False :=
  fun a0 a1 => G1 312 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c522 : W m 312 1 3 → ¬ W m 312 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → ¬ E m 1 3 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b29 (t := 1) (drops (r := 312) (i := 3) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c523 : ¬ W m 312 1 5 → W m 312 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 => b30 (t := 1) (rises (r := 312) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c524 : W m 312 2 3 → ¬ W m 312 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b29 (t := 2) (drops (r := 312) (i := 3) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c525 : ¬ W m 312 2 5 → W m 312 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b30 (t := 2) (rises (r := 312) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c526 : E m 3 3 4 → W m 312 3 3 → False :=
  fun a0 a1 => G3 312 3 3 4 lt34 lt49 a0 (f47 h) a1

theorem c527 : ¬ W m 312 3 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 => b30 (t := 3) (rises (r := 312) (i := 5) (b := 3) (by decide) (by decide) a0 (f48 h)) a1 a2

theorem c528 : E m 0 3 4 → W m 492 1 3 → False :=
  fun a0 a1 => G1 492 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c529 : ¬ W m 492 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b4 (t := 0) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c530 : ¬ W m 492 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b1 (t := 0) (drops (r := 492) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c531 : W m 492 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b21 (t := 0) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c532 : E m 1 3 4 → W m 492 2 3 → ¬ W m 492 1 4 → False :=
  fun a0 a1 a2 => G1 492 1 3 4 lt34 lt49 a0 a1 a2

theorem c533 : W m 492 1 2 → ¬ W m 492 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b4 (t := 1) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c534 : W m 492 1 3 → ¬ W m 492 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b1 (t := 1) (drops (r := 492) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c535 : ¬ W m 492 1 3 → W m 492 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b27 (t := 1) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c536 : ¬ W m 492 1 4 → W m 492 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b21 (t := 1) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c537 : E m 2 2 3 → ¬ W m 492 3 2 → W m 492 2 2 → W m 492 2 3 → False :=
  fun a0 a1 a2 a3 => G2 492 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c538 : ¬ W m 492 2 3 → W m 492 3 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b27 (t := 2) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c539 : ¬ W m 492 2 4 → W m 492 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b21 (t := 2) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c540 : E m 3 3 4 → ¬ W m 492 3 4 → False :=
  fun a0 a1 => G1 492 3 3 4 lt34 lt49 a0 (f49 h) a1

theorem c541 : W m 492 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → False :=
  fun a0 a1 a2 => b4 (t := 3) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 (f50 h)) a1 a2

theorem c542 : ¬ W m 492 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b27 (t := 3) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 (f49 h)) a1

theorem c543 : E m 0 0 1 → ¬ W m 481 1 1 → False :=
  fun a0 a1 => G3 481 0 0 1 lt01 lt19 a0 a1 rfl

theorem c544 : E m 0 0 2 → ¬ W m 481 1 2 → False :=
  fun a0 a1 => G3 481 0 0 2 lt02 lt29 a0 a1 rfl

theorem c545 : E m 0 0 3 → ¬ W m 481 1 3 → False :=
  fun a0 a1 => G3 481 0 0 3 lt03 lt39 a0 a1 rfl

theorem c546 : ¬ W m 481 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → False :=
  fun a0 a1 a2 a3 a4 => b0 (t := 0) (drops (r := 481) (i := 0) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c547 : E m 1 0 1 → ¬ W m 481 2 1 → W m 481 1 0 → False :=
  fun a0 a1 a2 => G3 481 1 0 1 lt01 lt19 a0 a1 a2

theorem c548 : E m 1 0 2 → ¬ W m 481 2 2 → W m 481 1 0 → False :=
  fun a0 a1 a2 => G3 481 1 0 2 lt02 lt29 a0 a1 a2

theorem c549 : E m 1 0 3 → ¬ W m 481 2 3 → W m 481 1 0 → False :=
  fun a0 a1 a2 => G3 481 1 0 3 lt03 lt39 a0 a1 a2

theorem c550 : E m 1 1 2 → ¬ W m 481 2 2 → W m 481 1 1 → False :=
  fun a0 a1 a2 => G3 481 1 1 2 lt12 lt29 a0 a1 a2

theorem c551 : E m 1 1 3 → ¬ W m 481 2 3 → W m 481 1 1 → False :=
  fun a0 a1 a2 => G3 481 1 1 3 lt13 lt39 a0 a1 a2

theorem c552 : E m 1 1 3 → ¬ W m 481 2 3 → W m 481 1 3 → False :=
  fun a0 a1 a2 => G4 481 1 1 3 lt13 lt39 a0 a1 a2

theorem c553 : E m 1 2 3 → ¬ W m 481 2 3 → W m 481 1 2 → False :=
  fun a0 a1 a2 => G3 481 1 2 3 lt23 lt39 a0 a1 a2

theorem c554 : W m 481 1 1 → ¬ W m 481 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b3 (t := 1) (drops (r := 481) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c555 : W m 481 1 2 → ¬ W m 481 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b4 (t := 1) (drops (r := 481) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c556 : W m 481 1 3 → ¬ W m 481 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b1 (t := 1) (drops (r := 481) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c557 : E m 2 1 2 → ¬ W m 481 3 2 → W m 481 2 1 → False :=
  fun a0 a1 a2 => G3 481 2 1 2 lt12 lt29 a0 a1 a2

theorem c558 : E m 2 1 3 → ¬ W m 481 3 3 → W m 481 2 1 → False :=
  fun a0 a1 a2 => G3 481 2 1 3 lt13 lt39 a0 a1 a2

theorem c559 : E m 2 1 3 → ¬ W m 481 3 3 → W m 481 2 3 → False :=
  fun a0 a1 a2 => G4 481 2 1 3 lt13 lt39 a0 a1 a2

theorem c560 : E m 2 2 3 → ¬ W m 481 3 3 → W m 481 2 2 → False :=
  fun a0 a1 a2 => G3 481 2 2 3 lt23 lt39 a0 a1 a2

theorem c561 : E m 2 2 3 → ¬ W m 481 3 3 → W m 481 2 3 → False :=
  fun a0 a1 a2 => G4 481 2 2 3 lt23 lt39 a0 a1 a2

theorem c562 : W m 481 2 2 → ¬ W m 481 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b4 (t := 2) (drops (r := 481) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c563 : W m 481 2 3 → ¬ W m 481 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b1 (t := 2) (drops (r := 481) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c564 : E m 3 2 3 → W m 481 3 2 → False :=
  fun a0 a1 => G3 481 3 2 3 lt23 lt39 a0 (f51 h) a1

theorem c565 : E m 3 2 3 → W m 481 3 3 → False :=
  fun a0 a1 => G4 481 3 2 3 lt23 lt39 a0 (f51 h) a1

theorem c566 : W m 481 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b1 (t := 3) (drops (r := 481) (i := 3) (b := 4) (by decide) (by decide) a0 (f51 h)) a1

theorem c567 : E m 0 0 1 → ¬ W m 465 1 1 → False :=
  fun a0 a1 => G3 465 0 0 1 lt01 lt19 a0 a1 rfl

theorem c568 : E m 0 0 2 → ¬ W m 465 1 2 → False :=
  fun a0 a1 => G3 465 0 0 2 lt02 lt29 a0 a1 rfl

theorem c569 : E m 0 3 4 → ¬ W m 465 1 4 → False :=
  fun a0 a1 => G4 465 0 3 4 lt34 lt49 a0 a1 rfl

theorem c570 : ¬ W m 465 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b19 (t := 0) (drops (r := 465) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c571 : E m 1 1 4 → ¬ W m 465 2 1 → W m 465 1 1 → W m 465 1 4 → False :=
  fun a0 a1 a2 a3 => G2 465 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c572 : E m 1 2 4 → ¬ W m 465 2 2 → W m 465 1 2 → W m 465 1 4 → False :=
  fun a0 a1 a2 a3 => G2 465 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c573 : E m 2 1 2 → ¬ W m 465 3 2 → W m 465 2 2 → False :=
  fun a0 a1 a2 => G4 465 2 1 2 lt12 lt29 a0 a1 a2

theorem c574 : E m 2 1 3 → ¬ W m 465 3 3 → W m 465 2 1 → False :=
  fun a0 a1 a2 => G3 465 2 1 3 lt13 lt39 a0 a1 a2

theorem c575 : E m 3 2 3 → W m 465 3 2 → False :=
  fun a0 a1 => G3 465 3 2 3 lt23 lt39 a0 (f52 h) a1

theorem c576 : W m 465 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b20 (t := 3) (drops (r := 465) (i := 3) (b := 5) (by decide) (by decide) a0 (f52 h)) a1 a2

theorem c577 : E m 0 1 2 → ¬ W m 402 1 2 → False :=
  fun a0 a1 => G3 402 0 1 2 lt12 lt29 a0 a1 rfl

theorem c578 : ¬ W m 402 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 5 → ¬ E m 0 1 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b31 (t := 0) (drops (r := 402) (i := 1) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c579 : ¬ W m 402 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b32 (t := 0) (drops (r := 402) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c580 : E m 1 1 4 → ¬ W m 402 2 1 → W m 402 1 1 → W m 402 1 4 → False :=
  fun a0 a1 a2 a3 => G2 402 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c581 : E m 1 2 4 → ¬ W m 402 2 2 → W m 402 1 2 → W m 402 1 4 → False :=
  fun a0 a1 a2 a3 => G2 402 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c582 : E m 2 1 3 → ¬ W m 402 3 3 → W m 402 2 1 → False :=
  fun a0 a1 a2 => G3 402 2 1 3 lt13 lt39 a0 a1 a2

theorem c583 : W m 402 2 2 → ¬ W m 402 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b28 (t := 2) (drops (r := 402) (i := 2) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c584 : E m 3 2 3 → W m 402 3 2 → False :=
  fun a0 a1 => G3 402 3 2 3 lt23 lt39 a0 (f53 h) a1

theorem c585 : E m 3 3 4 → W m 402 3 3 → False :=
  fun a0 a1 => G3 402 3 3 4 lt34 lt49 a0 (f54 h) a1

theorem c586 : E m 0 1 2 → ¬ W m 498 1 2 → False :=
  fun a0 a1 => G3 498 0 1 2 lt12 lt29 a0 a1 rfl

theorem c587 : E m 0 2 3 → W m 498 1 3 → False :=
  fun a0 a1 => G5 498 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c588 : ¬ W m 498 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → False :=
  fun a0 a1 a2 => b6 (t := 0) (drops (r := 498) (i := 1) (b := 3) (by decide) (by decide) rfl a0) a1 a2

theorem c589 : W m 498 1 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b7 (t := 0) (rises (r := 498) (i := 2) (b := 1) (by decide) (by decide) bitZero a0) a1

theorem c590 : W m 498 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b5 (t := 0) (rises (r := 498) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c591 : E m 1 1 2 → ¬ W m 498 2 2 → W m 498 1 1 → False :=
  fun a0 a1 a2 => G3 498 1 1 2 lt12 lt29 a0 a1 a2

theorem c592 : E m 1 2 3 → W m 498 2 3 → ¬ W m 498 1 2 → ¬ W m 498 1 3 → False :=
  fun a0 a1 a2 a3 => G5 498 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c593 : W m 498 1 1 → ¬ W m 498 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → False :=
  fun a0 a1 a2 a3 => b6 (t := 1) (drops (r := 498) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c594 : W m 498 1 2 → ¬ W m 498 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b11 (t := 1) (drops (r := 498) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c595 : ¬ W m 498 1 2 → W m 498 2 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b7 (t := 1) (rises (r := 498) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c596 : ¬ W m 498 1 3 → W m 498 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b5 (t := 1) (rises (r := 498) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c597 : E m 2 1 2 → ¬ W m 498 3 2 → W m 498 2 1 → False :=
  fun a0 a1 a2 => G3 498 2 1 2 lt12 lt29 a0 a1 a2

theorem c598 : E m 2 1 2 → ¬ W m 498 3 2 → W m 498 2 2 → False :=
  fun a0 a1 a2 => G4 498 2 1 2 lt12 lt29 a0 a1 a2

theorem c599 : E m 2 2 3 → W m 498 3 3 → ¬ W m 498 2 2 → ¬ W m 498 2 3 → False :=
  fun a0 a1 a2 a3 => G5 498 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c600 : W m 498 2 1 → ¬ W m 498 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → False :=
  fun a0 a1 a2 a3 => b6 (t := 2) (drops (r := 498) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c601 : W m 498 2 2 → ¬ W m 498 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b11 (t := 2) (drops (r := 498) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c602 : ¬ W m 498 2 3 → W m 498 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b5 (t := 2) (rises (r := 498) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c603 : E m 3 1 2 → W m 498 3 1 → False :=
  fun a0 a1 => G3 498 3 1 2 lt12 lt29 a0 (f55 h) a1

theorem c604 : W m 498 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b11 (t := 3) (drops (r := 498) (i := 2) (b := 3) (by decide) (by decide) a0 (f55 h)) a1

theorem c605 : ¬ W m 498 3 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 => b5 (t := 3) (rises (r := 498) (i := 3) (b := 1) (by decide) (by decide) a0 (f56 h)) a1 a2

theorem c606 : E m 0 0 1 → ¬ W m 507 1 1 → False :=
  fun a0 a1 => G3 507 0 0 1 lt01 lt19 a0 a1 rfl

theorem c607 : W m 507 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b9 (t := 0) (rises (r := 507) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c608 : E m 1 1 2 → W m 507 2 1 → ¬ W m 507 1 2 → False :=
  fun a0 a1 a2 => G1 507 1 1 2 lt12 lt29 a0 a1 a2

theorem c609 : W m 507 1 1 → ¬ W m 507 2 1 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b14 (t := 1) (drops (r := 507) (i := 1) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c610 : ¬ W m 507 1 2 → W m 507 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b9 (t := 1) (rises (r := 507) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c611 : E m 2 1 2 → W m 507 3 1 → ¬ W m 507 2 2 → False :=
  fun a0 a1 a2 => G1 507 2 1 2 lt12 lt29 a0 a1 a2

theorem c612 : ¬ W m 507 2 2 → W m 507 3 2 → ¬ E m 2 0 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 a3 => b9 (t := 2) (rises (r := 507) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c613 : E m 3 1 2 → ¬ W m 507 3 2 → False :=
  fun a0 a1 => G1 507 3 1 2 lt12 lt29 a0 (f57 h) a1

theorem c614 : ¬ W m 507 3 1 → ¬ E m 3 0 1 → False :=
  fun a0 a1 => b13 (t := 3) (rises (r := 507) (i := 1) (b := 0) (by decide) (by decide) a0 (f57 h)) a1

theorem c615 : E m 0 0 2 → ¬ W m 485 1 0 → False :=
  fun a0 a1 => G2 485 0 0 2 lt02 lt29 a0 a1 rfl rfl

theorem c616 : E m 0 0 2 → ¬ W m 485 1 2 → False :=
  fun a0 a1 => G3 485 0 0 2 lt02 lt29 a0 a1 rfl

theorem c617 : E m 0 0 3 → ¬ W m 485 1 3 → False :=
  fun a0 a1 => G3 485 0 0 3 lt03 lt39 a0 a1 rfl

theorem c618 : E m 0 1 2 → ¬ W m 485 1 2 → False :=
  fun a0 a1 => G4 485 0 1 2 lt12 lt29 a0 a1 rfl

theorem c619 : ¬ W m 485 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → False :=
  fun a0 a1 a2 a3 a4 => b0 (t := 0) (drops (r := 485) (i := 0) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c620 : ¬ W m 485 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b4 (t := 0) (drops (r := 485) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c621 : E m 1 0 1 → ¬ W m 485 2 1 → W m 485 1 0 → False :=
  fun a0 a1 a2 => G3 485 1 0 1 lt01 lt19 a0 a1 a2

theorem c622 : E m 1 0 3 → ¬ W m 485 2 3 → W m 485 1 0 → False :=
  fun a0 a1 a2 => G3 485 1 0 3 lt03 lt39 a0 a1 a2

theorem c623 : E m 1 1 2 → ¬ W m 485 2 2 → W m 485 1 2 → False :=
  fun a0 a1 a2 => G4 485 1 1 2 lt12 lt29 a0 a1 a2

theorem c624 : E m 1 2 3 → ¬ W m 485 2 2 → W m 485 1 2 → W m 485 1 3 → False :=
  fun a0 a1 a2 a3 => G2 485 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c625 : W m 485 1 0 → ¬ W m 485 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → ¬ E m 1 0 3 → ¬ E m 1 0 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b0 (t := 1) (drops (r := 485) (i := 0) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c626 : W m 485 1 2 → ¬ W m 485 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b4 (t := 1) (drops (r := 485) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c627 : W m 485 1 3 → ¬ W m 485 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b1 (t := 1) (drops (r := 485) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c628 : E m 2 0 1 → ¬ W m 485 3 1 → W m 485 2 0 → False :=
  fun a0 a1 a2 => G3 485 2 0 1 lt01 lt19 a0 a1 a2

theorem c629 : E m 2 1 2 → ¬ W m 485 3 2 → W m 485 2 1 → False :=
  fun a0 a1 a2 => G3 485 2 1 2 lt12 lt29 a0 a1 a2

theorem c630 : E m 2 2 3 → ¬ W m 485 3 2 → W m 485 2 2 → W m 485 2 3 → False :=
  fun a0 a1 a2 a3 => G2 485 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c631 : W m 485 2 1 → ¬ W m 485 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → ¬ E m 2 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b3 (t := 2) (drops (r := 485) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c632 : W m 485 2 2 → ¬ W m 485 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b4 (t := 2) (drops (r := 485) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c633 : E m 3 1 2 → W m 485 3 1 → False :=
  fun a0 a1 => G3 485 3 1 2 lt12 lt29 a0 (f58 h) a1

theorem c634 : E m 3 1 2 → W m 485 3 2 → False :=
  fun a0 a1 => G4 485 3 1 2 lt12 lt29 a0 (f58 h) a1

theorem c635 : W m 485 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → False :=
  fun a0 a1 a2 => b4 (t := 3) (drops (r := 485) (i := 2) (b := 4) (by decide) (by decide) a0 (f58 h)) a1 a2

theorem c636 : E m 0 0 2 → ¬ W m 289 1 2 → False :=
  fun a0 a1 => G3 289 0 0 2 lt02 lt29 a0 a1 rfl

theorem c637 : E m 0 0 5 → ¬ W m 289 1 0 → False :=
  fun a0 a1 => G2 289 0 0 5 lt05 lt59 a0 a1 rfl rfl

theorem c638 : E m 1 0 1 → ¬ W m 289 2 1 → W m 289 1 0 → False :=
  fun a0 a1 a2 => G3 289 1 0 1 lt01 lt19 a0 a1 a2

theorem c639 : E m 1 2 3 → ¬ W m 289 2 3 → W m 289 1 2 → False :=
  fun a0 a1 a2 => G3 289 1 2 3 lt23 lt39 a0 a1 a2

theorem c640 : E m 2 1 3 → ¬ W m 289 3 3 → W m 289 2 1 → False :=
  fun a0 a1 a2 => G3 289 2 1 3 lt13 lt39 a0 a1 a2

theorem c641 : E m 2 2 3 → ¬ W m 289 3 3 → W m 289 2 3 → False :=
  fun a0 a1 a2 => G4 289 2 2 3 lt23 lt39 a0 a1 a2

theorem c642 : E m 3 3 4 → W m 289 3 3 → False :=
  fun a0 a1 => G3 289 3 3 4 lt34 lt49 a0 (f59 h) a1

theorem c643 : E m 0 1 2 → ¬ W m 466 1 2 → False :=
  fun a0 a1 => G3 466 0 1 2 lt12 lt29 a0 a1 rfl

theorem c644 : ¬ W m 466 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 5 → False :=
  fun a0 a1 a2 a3 a4 => b18 (t := 0) (drops (r := 466) (i := 1) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c645 : ¬ W m 466 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b19 (t := 0) (drops (r := 466) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c646 : E m 1 1 4 → ¬ W m 466 2 1 → W m 466 1 1 → W m 466 1 4 → False :=
  fun a0 a1 a2 a3 => G2 466 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c647 : E m 1 1 5 → ¬ W m 466 2 5 → W m 466 1 1 → False :=
  fun a0 a1 a2 => G3 466 1 1 5 lt15 lt59 a0 a1 a2

theorem c648 : W m 466 1 2 → ¬ W m 466 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b33 (t := 1) (drops (r := 466) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c649 : W m 466 1 4 → ¬ W m 466 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b19 (t := 1) (drops (r := 466) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c650 : E m 2 1 2 → ¬ W m 466 3 2 → W m 466 2 1 → False :=
  fun a0 a1 a2 => G3 466 2 1 2 lt12 lt29 a0 a1 a2

theorem c651 : E m 2 1 3 → ¬ W m 466 3 3 → W m 466 2 1 → False :=
  fun a0 a1 a2 => G3 466 2 1 3 lt13 lt39 a0 a1 a2

theorem c652 : E m 2 2 3 → ¬ W m 466 3 3 → W m 466 2 2 → False :=
  fun a0 a1 a2 => G3 466 2 2 3 lt23 lt39 a0 a1 a2

theorem c653 : E m 2 4 5 → ¬ W m 466 3 4 → W m 466 2 4 → W m 466 2 5 → False :=
  fun a0 a1 a2 a3 => G2 466 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c654 : W m 466 2 4 → ¬ W m 466 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b19 (t := 2) (drops (r := 466) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c655 : E m 3 2 3 → W m 466 3 2 → False :=
  fun a0 a1 => G3 466 3 2 3 lt23 lt39 a0 (f60 h) a1

theorem c656 : E m 3 3 4 → W m 466 3 3 → W m 466 3 4 → False :=
  fun a0 a1 a2 => G2 466 3 3 4 lt34 lt49 a0 (f60 h) a1 a2

theorem c657 : W m 466 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b20 (t := 3) (drops (r := 466) (i := 3) (b := 5) (by decide) (by decide) a0 (f60 h)) a1 a2

theorem c658 : E m 0 0 1 → W m 509 1 0 → False :=
  fun a0 a1 => G1 509 0 0 1 lt01 lt19 a0 a1 bitZero

theorem c659 : ¬ W m 509 1 0 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b34 (t := 0) (drops (r := 509) (i := 0) (b := 1) (by decide) (by decide) rfl a0) a1

theorem c660 : W m 509 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b13 (t := 0) (rises (r := 509) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c661 : E m 1 0 1 → W m 509 2 0 → ¬ W m 509 1 1 → False :=
  fun a0 a1 a2 => G1 509 1 0 1 lt01 lt19 a0 a1 a2

theorem c662 : E m 1 0 1 → ¬ W m 509 2 1 → W m 509 1 0 → False :=
  fun a0 a1 a2 => G3 509 1 0 1 lt01 lt19 a0 a1 a2

theorem c663 : W m 509 1 0 → ¬ W m 509 2 0 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b34 (t := 1) (drops (r := 509) (i := 0) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c664 : ¬ W m 509 1 0 → W m 509 2 0 → False :=
  fun a0 a1 => b35 (t := 1) (rises (r := 509) (i := 0) (b := 0) (by decide) (by decide) a0 a1)

theorem c665 : E m 2 0 1 → ¬ W m 509 3 1 → W m 509 2 0 → False :=
  fun a0 a1 a2 => G3 509 2 0 1 lt01 lt19 a0 a1 a2

theorem c666 : W m 509 2 0 → ¬ W m 509 3 0 → ¬ E m 2 0 1 → False :=
  fun a0 a1 a2 => b34 (t := 2) (drops (r := 509) (i := 0) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c667 : ¬ W m 509 2 0 → W m 509 3 0 → False :=
  fun a0 a1 => b35 (t := 2) (rises (r := 509) (i := 0) (b := 0) (by decide) (by decide) a0 a1)

theorem c668 : W m 509 2 1 → ¬ W m 509 3 1 → False :=
  fun a0 a1 => b36 (t := 2) (drops (r := 509) (i := 1) (b := 1) (by decide) (by decide) a0 a1)

theorem c669 : E m 3 0 1 → W m 509 3 0 → W m 509 3 1 → False :=
  fun a0 a1 a2 => G2 509 3 0 1 lt01 lt19 a0 (f61 h) a1 a2

theorem c670 : W m 509 3 0 → ¬ E m 3 0 1 → False :=
  fun a0 a1 => b34 (t := 3) (drops (r := 509) (i := 0) (b := 1) (by decide) (by decide) a0 (f61 h)) a1

theorem c671 : W m 509 3 0 → W m 509 3 1 → False :=
  by
    intro a0 a1
    have u0 := (c669 h · a0 a1)
    exact c670 h a0 u0

theorem c672 : E m 2 1 2 → ¬ W m 497 3 2 → ¬ W m 489 3 2 → ¬ E m 1 1 2 → W m 497 1 1 → W m 489 1 1 → ¬ E m 0 1 3 → ¬ E m 0 0 3 → W m 503 2 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c132 h a0 a2 ·)
    have u1 := (c341 h a0 a1 ·)
    have u2 := yes (c335 h a4 u1 a3 ·)
    have u3 := (c126 h u2 u0 a5 ·)
    have u4 := yes (c214 h u2 a8 ·)
    have u5 := (c118 h · u3)
    exact c213 h u4 a7 a6 u5

theorem c673 : E m 1 1 3 → ¬ W m 489 3 1 → ¬ E m 2 1 2 → ¬ W m 481 3 3 → ¬ W m 449 3 3 → E m 0 0 1 → W m 503 2 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c543 h a5 ·)
    have u1 := yes (c289 h a5 ·)
    have u2 := yes (c112 h a5 ·)
    have u3 := (c6 h a5 ·)
    have u4 := (c1 h a5 ·)
    have u5 := yes (c214 h a0 a6 ·)
    have u6 := yes (c296 h a0 · u1)
    have u7 := yes (c551 h a0 · u0)
    have u8 := yes (c213 h u5 u4 u3 ·)
    have u9 := (c301 h · a4 u6)
    have u10 := yes (c563 h u7 a3 ·)
    have u11 := yes (c118 h u8 ·)
    have u12 := (c97 h · u10)
    have u13 := yes (c126 h a0 · u2 u11)
    exact c135 h u13 a1 a2 u9 u12

theorem c674 : ¬ E m 2 1 2 → ¬ W m 465 3 3 → ¬ W m 481 3 3 → ¬ W m 488 3 3 → ¬ W m 449 3 3 → ¬ E m 1 1 2 → E m 0 0 1 → W m 503 2 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := yes (c190 h a6 ·)
    have u1 := yes (c198 h u0 · a5)
    have u2 := (c5 h a6 ·)
    have u3 := (c6 h a6 ·)
    have u4 := yes (c588 h · u2 u3)
    have u5 := yes (c567 h a6 ·)
    have u6 := yes (c543 h a6 ·)
    have u7 := yes (c205 h u1 · a0)
    have u8 := yes (c209 h u7 ·)
    have u9 := (c138 h u8 ·)
    have u10 := (c603 h u8 ·)
    have u11 := (c673 h · u9 a0 a2 a4 a6 a7)
    have u12 := yes (c593 h u4 · a5 u11)
    have u13 := yes (c600 h u12 u10 a0 ·)
    have u14 := (c90 h u13 ·)
    have u15 := (c558 h u13 a2 ·)
    have u16 := (c574 h u13 a1 ·)
    have u17 := (c438 h · a3 u14)
    have u18 := yes (c554 h u6 u15 a5 u11 ·)
    have u19 := (c63 h u18 ·)
    have u20 := (c571 h u18 u16 u5 ·)
    have u21 := (c437 h · u17 u19)
    have u22 := (c569 h · u20)
    exact c436 h u21 u22

theorem c675 : ¬ E m 3 3 4 → ¬ E m 3 3 5 → ¬ E m 1 1 2 → E m 0 0 1 → W m 503 2 1 → W m 507 3 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c0 h a3 ·)
    have u1 := (c5 h a3 ·)
    have u2 := (c607 h · u0 u1)
    have u3 := yes (c543 h a3 ·)
    have u4 := yes (c466 h a3 ·)
    have u5 := yes (c326 h a3 ·)
    have u6 := yes (c112 h a3 ·)
    have u7 := (c6 h a3 ·)
    have u8 := (c1 h a3 ·)
    have u9 := (c308 h · a0 a1)
    have u10 := (c439 h · a0)
    have u11 := (c566 h · a0)
    have u12 := (c576 h · a0 a1)
    have u13 := yes (c674 h · u12 u11 u10 u9 a2 a3 a4)
    have u14 := (c84 h u13 ·)
    have u15 := (c85 h u13 ·)
    have u16 := (c86 h u13 ·)
    have u17 := (c87 h u13 ·)
    have u18 := yes (c611 h u13 a5 ·)
    have u19 := yes (c610 h u2 u18 · a2)
    have u20 := yes (c470 h u19 · u4)
    have u21 := yes (c473 h u20 · u14 u15 u16 u17)
    have u22 := (c474 h · u21)
    have u23 := (c350 h · u22)
    have u24 := yes (c672 h u13 u23 · a2 u5 u6 u7 u8 a4)
    have u25 := (c341 h u13 u23 ·)
    have u26 := yes (c142 h u24 u22 ·)
    have u27 := yes (c335 h u5 u25 a2 ·)
    have u28 := (c140 h u26 u24 ·)
    have u29 := yes (c127 h u27 · u6)
    have u30 := yes (c551 h u27 · u3)
    have u31 := (c134 h · u28 u29)
    exact c563 h u30 u11 u31

theorem c676 : E m 1 1 3 → ¬ W m 489 3 1 → ¬ E m 2 1 2 → ¬ W m 297 3 4 → ¬ W m 297 3 3 → E m 0 0 1 → W m 503 2 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c225 h a5 ·)
    have u1 := yes (c112 h a5 ·)
    have u2 := (c6 h a5 ·)
    have u3 := (c1 h a5 ·)
    have u4 := yes (c214 h a0 a6 ·)
    have u5 := yes (c242 h a0 · u0)
    have u6 := yes (c213 h u4 u3 u2 ·)
    have u7 := (c252 h · a4 u5)
    have u8 := yes (c118 h u6 ·)
    have u9 := yes (c232 h u6 ·)
    have u10 := yes (c126 h a0 · u1 u8)
    have u11 := yes (c241 h a0 · u0 u9)
    have u12 := yes (c135 h u10 a1 a2 u7 ·)
    exact c253 h u12 a3 u11

theorem c677 : E m 1 1 4 → ¬ W m 178 2 1 → ¬ W m 466 2 1 → E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c10 h a3 ·)
    have u1 := (c9 h a3 ·)
    have u2 := (c8 h a3 ·)
    have u3 := (c7 h a3 ·)
    have u4 := (c6 h a3 ·)
    have u5 := (c5 h a3 ·)
    have u6 := (c11 h a3 ·)
    have u7 := yes (c483 h · u5 u4 u3 u2 u1 u0 u6)
    have u8 := yes (c644 h · u5 u4 u3 u2)
    have u9 := (c646 h a0 a2 u8 ·)
    have u10 := (c484 h a0 a1 u7 ·)
    have u11 := yes (c645 h u9 ·)
    exact c481 h u11 u10

theorem c678 : ¬ E m 3 3 5 → ¬ W m 466 3 3 → ¬ E m 1 1 2 → E m 0 0 1 → W m 503 2 1 → W m 507 3 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c190 h a3 ·)
    have u1 := yes (c198 h u0 · a2)
    have u2 := (c10 h a3 ·)
    have u3 := (c9 h a3 ·)
    have u4 := (c8 h a3 ·)
    have u5 := (c7 h a3 ·)
    have u6 := (c6 h a3 ·)
    have u7 := (c5 h a3 ·)
    have u8 := (c11 h a3 ·)
    have u9 := yes (c483 h · u7 u6 u5 u4 u3 u2 u8)
    have u10 := yes (c588 h · u7 u6)
    have u11 := yes (c326 h a3 ·)
    have u12 := yes (c289 h a3 ·)
    have u13 := yes (c225 h a3 ·)
    have u14 := yes (c112 h a3 ·)
    have u15 := (c1 h a3 ·)
    have u16 := yes (c675 h · a0 a2 a3 a4 a5)
    have u17 := (c106 h · u16)
    have u18 := (c109 h · u16)
    have u19 := (c110 h u16 ·)
    have u20 := (c260 h u16 ·)
    have u21 := (c261 h u16 ·)
    have u22 := (c307 h u16 ·)
    have u23 := yes (c443 h u16 ·)
    have u24 := (c491 h u16 ·)
    have u25 := (c350 h · u17)
    have u26 := (c142 h · u17 u18)
    have u27 := yes (c527 h · a0 u19)
    have u28 := (c672 h · u25 u26 a2 u11 u14 u6 u15 a4)
    have u29 := yes (c205 h u1 · u28)
    have u30 := yes (c209 h u29 ·)
    have u31 := (c138 h u30 ·)
    have u32 := (c603 h u30 ·)
    have u33 := (c676 h · u31 u28 u21 u20 a3 a4)
    have u34 := yes (c593 h u10 · a2 u33)
    have u35 := yes (c600 h u34 u32 u28 ·)
    have u36 := (c91 h u35 ·)
    have u37 := (c300 h u35 u22 ·)
    have u38 := (c651 h u35 a1 ·)
    have u39 := (c251 h u35 u20 ·)
    have u40 := (c488 h u35 u24 ·)
    have u41 := (c677 h · u40 u38 a3)
    have u42 := yes (c298 h u12 u37 a2 u33 u41 ·)
    have u43 := (c65 h u42 ·)
    have u44 := (c66 h u42 ·)
    have u45 := (c67 h u42 ·)
    have u46 := (c243 h u42 u39 u13 ·)
    have u47 := (c485 h u42 u40 u9 ·)
    have u48 := (c482 h · u47)
    have u49 := yes (c236 h u46 · u48)
    have u50 := (c440 h u49 ·)
    have u51 := (c521 h u49 ·)
    have u52 := (c441 h u50 · u43 u44 u45)
    have u53 := (c523 h u51 · u44 u45)
    have u54 := (c442 h · u23 u52)
    exact c525 h u53 u27 u36 u54

theorem c679 : E m 1 1 4 → E m 3 3 5 → E m 0 0 1 → False :=
  by
    intro a0 a1 a2
    have u0 := (c111 h a1 ·)
    have u1 := (c309 h · u0)
    have u2 := (c360 h a1 ·)
    have u3 := yes (c351 h a2 ·)
    have u4 := yes (c289 h a2 ·)
    have u5 := yes (c297 h a0 · u4)
    have u6 := yes (c355 h a0 · u3)
    have u7 := yes (c305 h u5 u1 ·)
    exact c358 h u7 u2 u6

theorem c680 : ¬ E m 1 1 3 → ¬ E m 1 1 4 → ¬ W m 481 3 3 → ¬ W m 498 3 2 → W m 505 2 1 → ¬ E m 1 1 2 → W m 498 1 1 → W m 481 1 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := yes (c593 h a6 · a5 a0)
    have u1 := yes (c554 h a7 · a5 a0 a1)
    have u2 := (c597 h · a3 u0)
    have u3 := (c558 h · a2 u1)
    have u4 := yes (c205 h a4 · u2)
    have u5 := yes (c600 h u0 · u2 u3)
    have u6 := yes (c209 h u4 ·)
    exact c603 h u6 u5

theorem c681 : E m 3 3 5 → ¬ E m 1 1 2 → E m 0 0 1 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c190 h a2 ·)
    have u1 := yes (c198 h u0 · a1)
    have u2 := (c5 h a2 ·)
    have u3 := (c6 h a2 ·)
    have u4 := yes (c588 h · u2 u3)
    have u5 := yes (c543 h a2 ·)
    have u6 := yes (c289 h a2 ·)
    have u7 := (c107 h · a0)
    have u8 := (c108 h · a0)
    have u9 := (c111 h a0 ·)
    have u10 := (c604 h · u7)
    have u11 := (c566 h · u8)
    have u12 := (c309 h · u9)
    have u13 := (c679 h · a0 a2)
    have u14 := yes (c680 h · u13 u11 u10 u1 a1 u4 u5)
    have u15 := yes (c296 h u14 · u6)
    have u16 := yes (c551 h u14 · u5)
    have u17 := (c304 h · u12 u15)
    exact c563 h u16 u11 u17

theorem c682 : W m 466 2 4 → W m 466 2 5 → ¬ W m 466 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c653 h · a2 a0 a1)
    exact c654 h a0 a2 u0

theorem c683 : E m 1 1 5 → ¬ W m 297 2 1 → ¬ W m 466 3 4 → W m 466 1 1 → W m 297 1 1 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c67 h a0 ·)
    have u1 := (c243 h a0 a1 a4 ·)
    have u2 := yes (c647 h a0 · a3)
    have u3 := (c234 h · u1)
    have u4 := yes (c645 h · u3)
    have u5 := yes (c649 h u4 · u0)
    exact c682 h u5 u2 a2

theorem c684 : E m 0 0 1 → W m 507 2 1 → W m 503 2 1 → W m 507 3 1 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c0 h a0 ·)
    have u1 := (c1 h a0 ·)
    have u2 := (c5 h a0 ·)
    have u3 := (c6 h a0 ·)
    have u4 := (c7 h a0 ·)
    have u5 := (c8 h a0 ·)
    have u6 := (c9 h a0 ·)
    have u7 := (c10 h a0 ·)
    have u8 := (c11 h a0 ·)
    have u9 := yes (c112 h a0 ·)
    have u10 := yes (c190 h a0 ·)
    have u11 := yes (c225 h a0 ·)
    have u12 := yes (c289 h a0 ·)
    have u13 := yes (c326 h a0 ·)
    have u14 := (c607 h · u0 u2)
    have u15 := yes (c588 h · u2 u3)
    have u16 := yes (c644 h · u2 u3 u4 u5)
    have u17 := yes (c578 h · u2 u3 u4 u5 u6)
    have u18 := yes (c451 h · u2 u3 u4 u5 u6 u7 u8)
    have u19 := yes (c483 h · u2 u3 u4 u5 u6 u7 u8)
    have u20 := (c608 h · a1 u14)
    have u21 := yes (c198 h u10 · u20)
    have u22 := (c681 h · u20 a0)
    have u23 := yes (c675 h · u22 u20 a0 a2 a3)
    have u24 := yes (c678 h u22 · u20 a0 a2 a3)
    have u25 := (c106 h · u23)
    have u26 := (c109 h · u23)
    have u27 := (c260 h u23 ·)
    have u28 := (c261 h u23 ·)
    have u29 := (c307 h u23 ·)
    have u30 := (c457 h u23 ·)
    have u31 := (c491 h u23 ·)
    have u32 := (c585 h u23 ·)
    have u33 := (c656 h u23 u24 ·)
    have u34 := (c350 h · u25)
    have u35 := (c142 h · u25 u26)
    have u36 := (c672 h · u34 u35 u20 u13 u9 u3 u1 a2)
    have u37 := yes (c205 h u21 · u36)
    have u38 := yes (c209 h u37 ·)
    have u39 := (c138 h u38 ·)
    have u40 := (c603 h u38 ·)
    have u41 := (c676 h · u39 u36 u28 u27 a0 a2)
    have u42 := yes (c593 h u15 · u20 u41)
    have u43 := yes (c600 h u42 u40 u36 ·)
    have u44 := (c251 h u43 u27 ·)
    have u45 := (c300 h u43 u29 ·)
    have u46 := (c454 h u43 u30 ·)
    have u47 := (c488 h u43 u31 ·)
    have u48 := (c582 h u43 u32 ·)
    have u49 := (c683 h · u44 u33 u16 u11)
    have u50 := yes (c298 h u12 u45 u20 u41 · u49)
    have u51 := (c452 h u50 u46 u18 ·)
    have u52 := (c484 h u50 u47 u19 ·)
    have u53 := (c580 h u50 u48 u17 ·)
    have u54 := (c450 h · u51)
    have u55 := (c481 h · u52)
    exact c579 h u53 u55 u54

theorem c685 : E m 2 1 3 → E m 3 3 4 → E m 1 0 1 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c106 h · a1)
    have u1 := (c350 h · u0)
    have u2 := (c642 h a1 ·)
    have u3 := (c371 h a1 ·)
    have u4 := (c307 h a1 ·)
    have u5 := (c260 h a1 ·)
    have u6 := (c89 h a0 ·)
    have u7 := (c368 h a0 u3 ·)
    have u8 := (c640 h a0 u2 ·)
    have u9 := (c252 h a0 u5 ·)
    have u10 := (c251 h a0 u5 ·)
    have u11 := (c300 h a0 u4 ·)
    have u12 := (c344 h · u1 u6)
    have u13 := (c364 h a2 u7 ·)
    have u14 := (c638 h a2 u8 ·)
    have u15 := (c237 h a2 u10 ·)
    have u16 := (c292 h a2 u11 ·)
    have u17 := (c363 h · u13)
    have u18 := (c637 h · u14)
    have u19 := (c227 h · u15)
    have u20 := yes (c291 h u16 a3 · u19 u17 u18)
    have u21 := yes (c226 h u20 ·)
    have u22 := yes (c327 h u20 ·)
    have u23 := (c245 h · u9 u21)
    exact c336 h u22 u12 u23

theorem c686 : E m 0 0 2 → ¬ E m 2 1 3 → ¬ W m 485 3 2 → W m 492 3 4 → ¬ W m 297 3 4 → E m 1 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c35 h a5 ·)
    have u1 := (c34 h a5 ·)
    have u2 := (c14 h a0 ·)
    have u3 := (c16 h a0 ·)
    have u4 := yes (c226 h a0 ·)
    have u5 := yes (c615 h a0 ·)
    have u6 := yes (c476 h · u2)
    have u7 := yes (c621 h a5 · u5)
    have u8 := yes (c477 h u6 · u1)
    have u9 := (c629 h · a2 u7)
    have u10 := yes (c478 h u8 · u9)
    have u11 := yes (c479 h u10 ·)
    have u12 := (c603 h u11 ·)
    have u13 := (c633 h u11 ·)
    have u14 := (c600 h · u12 u9 a1)
    have u15 := yes (c631 h u7 u13 u9 a1 ·)
    have u16 := (c593 h · u14 u1 u0)
    have u17 := (c96 h u15 ·)
    have u18 := (c97 h u15 ·)
    have u19 := (c254 h u15 a4 ·)
    have u20 := yes (c588 h u16 u2 ·)
    have u21 := yes (c539 h · a3 u17 u18)
    have u22 := (c246 h · u19 u4)
    have u23 := (c28 h u20 ·)
    have u24 := yes (c230 h u20 ·)
    have u25 := (c531 h · u3 u23)
    have u26 := (c247 h · u19 u24)
    exact c536 h u25 u21 u22 u26

theorem c687 : W m 297 1 2 → ¬ E m 0 0 2 → False :=
  by
    intro a0 a1
    have u0 := (c229 h · a0)
    exact c235 h a0 a1 u0

theorem c688 : ¬ E m 2 1 2 → E m 3 3 4 → E m 1 0 1 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c261 h a1 ·)
    have u1 := yes (c540 h a1 ·)
    have u2 := (c106 h · a1)
    have u3 := (c109 h · a1)
    have u4 := (c635 h · u2 u3)
    have u5 := (c685 h · a1 a2 a3)
    have u6 := (c686 h · u5 u4 u1 u0 a2)
    have u7 := yes (c192 h · a3 u6)
    have u8 := yes (c195 h a2 · u7)
    have u9 := yes (c205 h u8 · a0)
    have u10 := yes (c209 h u9 ·)
    have u11 := (c138 h u10 ·)
    have u12 := (c347 h u10 ·)
    have u13 := (c343 h · u12 a0 u5)
    have u14 := (c330 h a2 u13 ·)
    have u15 := yes (c329 h u14 a3 u6 ·)
    have u16 := yes (c115 h u15 ·)
    have u17 := yes (c227 h u15 ·)
    have u18 := yes (c123 h a2 · u16)
    have u19 := yes (c237 h a2 · u17)
    have u20 := yes (c135 h u18 u11 a0 u5 ·)
    exact c253 h u20 u0 u19

theorem c689 : E m 3 3 4 → E m 1 0 1 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2
    have u0 := (c106 h · a0)
    have u1 := (c109 h · a0)
    have u2 := (c261 h a0 ·)
    have u3 := yes (c540 h a0 ·)
    have u4 := (c350 h · u0)
    have u5 := (c142 h · u0 u1)
    have u6 := (c635 h · u0 u1)
    have u7 := (c685 h · a0 a1 a2)
    have u8 := (c686 h · u7 u6 u3 u2 a1)
    have u9 := yes (c688 h · a0 a1 a2)
    have u10 := (c341 h u9 u4 ·)
    have u11 := (c132 h u9 u5 ·)
    have u12 := (c330 h a1 u10 ·)
    have u13 := (c123 h a1 u11 ·)
    have u14 := yes (c329 h u12 a2 u8 ·)
    exact c115 h u14 u13

theorem c690 : E m 0 0 3 → E m 2 1 2 → E m 1 0 1 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c115 h a0 ·)
    have u1 := yes (c227 h a0 ·)
    have u2 := yes (c123 h a2 · u0)
    have u3 := yes (c237 h a2 · u1)
    have u4 := yes (c132 h a1 · u2)
    have u5 := yes (c249 h a1 · u3)
    have u6 := (c257 h · u5)
    have u7 := (c259 h · u5)
    exact c142 h u4 u6 u7

theorem c691 : E m 2 1 2 → ¬ E m 0 0 2 → ¬ E m 2 1 3 → E m 1 0 1 → ¬ E m 0 0 1 → ¬ E m 3 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c35 h a3 ·)
    have u1 := (c34 h a3 ·)
    have u2 := (c32 h a3 ·)
    have u3 := yes (c614 h · a5)
    have u4 := yes (c224 h · a5)
    have u5 := (c84 h a0 ·)
    have u6 := yes (c611 h a0 u3 ·)
    have u7 := yes (c219 h a0 u4 ·)
    have u8 := yes (c610 h · u6 u2 u1)
    have u9 := yes (c217 h · u7 u2 u1)
    have u10 := yes (c607 h u8 a1 ·)
    have u11 := (c212 h · u9)
    have u12 := (c12 h u10 ·)
    have u13 := (c145 h · u12 u11)
    have u14 := (c690 h · a0 a3)
    have u15 := yes (c329 h · a4 a1 u14)
    have u16 := (c213 h · u14 u12 u11)
    have u17 := yes (c330 h a3 · u15)
    have u18 := (c215 h · u7 u16)
    have u19 := yes (c341 h a0 · u17)
    have u20 := (c149 h u13 · u0 u18)
    have u21 := yes (c350 h u19 ·)
    have u22 := (c153 h u20 · a2 u5)
    exact c155 h u21 u22

theorem c692 : ¬ E m 0 0 2 → ¬ E m 2 1 3 → E m 1 0 1 → ¬ E m 0 0 1 → ¬ E m 3 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c689 h · a2 a3)
    have u1 := (c35 h a2 ·)
    have u2 := (c34 h a2 ·)
    have u3 := yes (c192 h · a3 a0)
    have u4 := yes (c195 h a2 · u3)
    have u5 := (c691 h · a0 a1 a2 a3 a4)
    have u6 := yes (c205 h u4 · u5)
    have u7 := yes (c209 h u6 ·)
    have u8 := (c104 h u7 ·)
    have u9 := (c138 h u7 ·)
    have u10 := (c347 h u7 ·)
    have u11 := (c518 h u7 ·)
    have u12 := (c603 h u7 ·)
    have u13 := yes (c325 h · u8 u0)
    have u14 := (c343 h · u10 u5 a1)
    have u15 := (c600 h · u12 u5 a1)
    have u16 := (c330 h a2 u14 ·)
    have u17 := (c593 h · u15 u2 u1)
    have u18 := yes (c329 h u16 a3 a0 ·)
    have u19 := (c24 h u18 ·)
    have u20 := (c26 h u18 ·)
    have u21 := yes (c115 h u18 ·)
    have u22 := yes (c116 h u18 ·)
    have u23 := yes (c499 h u18 ·)
    have u24 := yes (c588 h u17 · u19)
    have u25 := yes (c123 h a2 · u21)
    have u26 := yes (c505 h a2 · u23)
    have u27 := (c18 h u24 ·)
    have u28 := yes (c501 h u24 ·)
    have u29 := yes (c135 h u25 u9 u5 a1 ·)
    have u30 := (c313 h · u27 u20)
    have u31 := (c96 h u29 ·)
    have u32 := (c97 h u29 ·)
    have u33 := (c133 h u29 u9 u25 ·)
    have u34 := (c515 h u29 u11 u26 ·)
    have u35 := yes (c322 h · u13 u31 u32)
    have u36 := (c129 h · u33 u22)
    have u37 := (c513 h · u34 u28)
    exact c318 h u30 u35 u37 u36

theorem c693 : ¬ E m 2 1 2 → W m 506 2 1 → W m 485 2 1 → W m 437 2 1 → W m 484 1 2 → W m 485 1 2 → W m 437 1 2 → ¬ E m 2 1 3 → ¬ W m 484 3 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := yes (c478 h a1 · a0)
    have u1 := yes (c479 h u0 ·)
    have u2 := (c278 h u1 ·)
    have u3 := (c633 h u1 ·)
    have u4 := (c634 h u1 ·)
    have u5 := yes (c631 h a2 u3 a0 a7 ·)
    have u6 := (c96 h u5 ·)
    have u7 := (c97 h u5 ·)
    have u8 := (c276 h u5 u2 a3 ·)
    have u9 := (c321 h · a8 u7)
    have u10 := (c274 h · u8 a6)
    have u11 := (c314 h · u9 a4)
    have u12 := yes (c626 h a5 · u11 u10)
    have u13 := yes (c316 h a4 · u11 u10)
    have u14 := yes (c632 h u12 u4 · u6)
    exact c319 h u14 a8 u13

theorem c694 : ¬ E m 2 1 3 → E m 1 0 1 → ¬ E m 0 0 1 → ¬ E m 3 0 1 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c689 h · a1 a2)
    have u1 := (c324 h · u0)
    have u2 := (c35 h a1 ·)
    have u3 := (c34 h a1 ·)
    have u4 := yes (c692 h · a0 a1 a2 a3)
    have u5 := (c14 h u4 ·)
    have u6 := (c15 h u4 ·)
    have u7 := (c16 h u4 ·)
    have u8 := yes (c226 h u4 ·)
    have u9 := yes (c262 h u4 ·)
    have u10 := yes (c263 h u4 ·)
    have u11 := yes (c327 h u4 ·)
    have u12 := yes (c400 h u4 ·)
    have u13 := yes (c615 h u4 ·)
    have u14 := yes (c616 h u4 ·)
    have u15 := yes (c476 h · u5)
    have u16 := yes (c312 h · u6 u7)
    have u17 := yes (c269 h a1 · u9)
    have u18 := yes (c405 h a1 · u12)
    have u19 := yes (c621 h a1 · u13)
    have u20 := yes (c477 h u15 · u3)
    have u21 := yes (c693 h · u20 u19 u17 u16 u14 u10 a0 u1)
    have u22 := yes (c414 h u21 · u18)
    have u23 := yes (c629 h u21 · u19)
    have u24 := (c419 h · u22)
    have u25 := yes (c635 h u23 u24 ·)
    have u26 := (c350 h · u24)
    have u27 := (c604 h · u24)
    have u28 := (c259 h u25 ·)
    have u29 := (c342 h u21 u26 ·)
    have u30 := (c597 h u21 u27 ·)
    have u31 := (c250 h u21 u28 ·)
    have u32 := yes (c336 h u11 u29 ·)
    have u33 := (c593 h · u30 u3 u2)
    have u34 := (c244 h u32 u31 u8 ·)
    have u35 := yes (c588 h u33 u5 ·)
    exact c230 h u35 u34

theorem c695 : E m 0 0 2 → ¬ W m 481 2 3 → E m 2 1 3 → E m 1 0 1 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c89 h a2 ·)
    have u1 := (c15 h a0 ·)
    have u2 := yes (c400 h a0 ·)
    have u3 := yes (c544 h a0 ·)
    have u4 := (c459 h · u1)
    have u5 := yes (c405 h a3 · u2)
    have u6 := (c553 h · a1 u3)
    have u7 := yes (c416 h a2 · u5)
    have u8 := (c461 h u4 · u6)
    have u9 := (c420 h · u7)
    have u10 := (c463 h u8 · u0)
    exact c465 h u10 u9

theorem c696 : ¬ E m 1 2 3 → W m 492 2 3 → ¬ W m 500 2 2 → ¬ W m 484 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c460 h · a2 a0)
    have u1 := yes (c535 h · a1 a0)
    have u2 := yes (c458 h u0 ·)
    have u3 := (c528 h · u1)
    have u4 := (c23 h u2 ·)
    have u5 := yes (c310 h u2 ·)
    have u6 := (c531 h · u4 u3)
    have u7 := yes (c317 h u5 a3 ·)
    exact c532 h u7 a1 u6

theorem c697 : ¬ E m 0 0 1 → ¬ W m 509 2 0 → ¬ E m 3 0 1 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c659 h · a0)
    have u1 := yes (c663 h u0 a1 ·)
    have u2 := (c689 h · u1 a0)
    have u3 := (c324 h · u2)
    have u4 := (c439 h · u2)
    have u5 := (c566 h · u2)
    have u6 := yes (c694 h · u1 a0 a2)
    have u7 := (c76 h · u6)
    have u8 := (c89 h u6 ·)
    have u9 := (c90 h u6 ·)
    have u10 := (c559 h u6 u5 ·)
    have u11 := (c321 h · u3 u9)
    have u12 := (c438 h · u4 u9)
    have u13 := (c695 h · u10 u6 u1)
    have u14 := yes (c192 h · a0 u13)
    have u15 := yes (c195 h u1 · u14)
    have u16 := yes (c205 h u15 · u7)
    have u17 := yes (c209 h u16 ·)
    have u18 := (c103 h u17 ·)
    have u19 := (c464 h · u18)
    have u20 := yes (c542 h · u18)
    have u21 := (c462 h · u19 u8)
    have u22 := yes (c538 h · u20 u8)
    have u23 := yes (c696 h · u22 u21 u11)
    have u24 := (c60 h u23 ·)
    have u25 := (c314 h u23 u11 ·)
    have u26 := (c315 h u23 u11 ·)
    have u27 := (c437 h · u12 u24)
    have u28 := (c310 h · u26)
    have u29 := yes (c436 h u27 ·)
    have u30 := yes (c312 h u25 u28 ·)
    exact c31 h u30 u29

theorem c698 : W m 507 2 1 → E m 0 0 1 → ¬ E m 3 0 1 → False :=
  by
    intro a0 a1 a2
    have u0 := (c0 h a1 ·)
    have u1 := (c5 h a1 ·)
    have u2 := (c607 h · u0 u1)
    have u3 := yes (c386 h a1 ·)
    have u4 := yes (c211 h a1 ·)
    have u5 := yes (c190 h a1 ·)
    have u6 := yes (c112 h a1 ·)
    have u7 := yes (c614 h · a2)
    have u8 := yes (c224 h · a2)
    have u9 := (c684 h a1 a0 · u7)
    have u10 := (c608 h · a0 u2)
    have u11 := yes (c216 h u4 u9 u10 ·)
    have u12 := yes (c221 h u9 u8 ·)
    have u13 := (c218 h · u8 u9)
    have u14 := (c220 h · u8 u9)
    have u15 := yes (c198 h u5 · u10)
    have u16 := (c72 h u12 ·)
    have u17 := (c73 h u12 ·)
    have u18 := (c74 h u12 ·)
    have u19 := (c75 h u12 ·)
    have u20 := yes (c202 h u12 · u15)
    have u21 := yes (c209 h u20 ·)
    have u22 := (c138 h u21 ·)
    have u23 := (c398 h u21 ·)
    have u24 := (c135 h · u22 u13 u14 u16)
    have u25 := (c397 h · u23 u13 u14 u16 u17 u18 u19)
    have u26 := (c126 h u11 u24 u6 ·)
    have u27 := (c393 h u11 u25 u3 ·)
    have u28 := yes (c121 h u26 ·)
    exact c390 h u28 u27

theorem c699 : E m 2 2 3 → W m 257 2 2 → W m 385 2 2 → W m 297 2 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c255 h a0 · a3)
    have u1 := yes (c356 h a0 · a2)
    have u2 := yes (c384 h a0 · a1)
    have u3 := (c260 h · u0)
    have u4 := (c359 h · u1)
    have u5 := yes (c362 h u1 u3 u4 ·)
    exact c385 h u5 u2

theorem c700 : E m 0 0 1 → ¬ E m 3 0 1 → False :=
  by
    intro a0 a1
    have u0 := yes (c225 h a0 ·)
    have u1 := yes (c289 h a0 ·)
    have u2 := yes (c326 h a0 ·)
    have u3 := yes (c351 h a0 ·)
    have u4 := yes (c380 h a0 ·)
    have u5 := yes (c543 h a0 ·)
    have u6 := yes (c606 h a0 ·)
    have u7 := (c698 h · a0 a1)
    have u8 := yes (c609 h u6 u7 ·)
    have u9 := yes (c239 h u8 · u0)
    have u10 := yes (c294 h u8 · u1)
    have u11 := yes (c333 h u8 · u2)
    have u12 := yes (c353 h u8 · u3)
    have u13 := yes (c382 h u8 · u4)
    have u14 := yes (c550 h u8 · u5)
    have u15 := (c699 h · u13 u12 u9)
    have u16 := yes (c344 h u11 · u15)
    have u17 := yes (c350 h u16 ·)
    have u18 := (c564 h u17 ·)
    have u19 := yes (c562 h u14 u18 u15 ·)
    have u20 := yes (c303 h u19 · u10)
    have u21 := yes (c357 h u19 · u12)
    have u22 := yes (c309 h u20 ·)
    exact c361 h u22 u21

theorem c701 : W m 297 1 2 → ¬ E m 2 2 3 → E m 1 1 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c46 h a2 ·)
    have u1 := (c45 h a2 ·)
    have u2 := (c231 h · a0)
    have u3 := (c233 h · a0)
    have u4 := yes (c687 h a0 ·)
    have u5 := yes (c458 h · u2)
    have u6 := yes (c312 h · u2 u3)
    have u7 := yes (c290 h u4 ·)
    have u8 := yes (c352 h u4 ·)
    have u9 := yes (c460 h u5 · u1)
    have u10 := yes (c316 h u6 · u1 u0)
    have u11 := yes (c295 h a2 · u7)
    have u12 := yes (c354 h a2 · u8)
    have u13 := yes (c462 h u9 · a1)
    have u14 := yes (c464 h u13 ·)
    have u15 := (c323 h u14 ·)
    have u16 := yes (c320 h u10 u15 a1 ·)
    have u17 := yes (c303 h u16 · u11)
    have u18 := yes (c357 h u16 · u12)
    have u19 := yes (c309 h u17 ·)
    exact c361 h u19 u18

theorem c702 : ¬ E m 2 2 3 → E m 1 1 2 → E m 2 0 1 → ¬ E m 1 0 1 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c45 h a1 ·)
    have u1 := (c38 h · a1)
    have u2 := (c36 h a1 ·)
    have u3 := (c71 h a2 ·)
    have u4 := (c701 h · a0 a1)
    have u5 := (c226 h · u4)
    have u6 := yes (c192 h · a4 u5)
    have u7 := yes (c197 h u6 · a3 u1)
    have u8 := yes (c201 h a2 · u7)
    have u9 := yes (c209 h u8 ·)
    have u10 := (c102 h u9 ·)
    have u11 := (c103 h u9 ·)
    have u12 := yes (c605 h · u10 u11)
    have u13 := (c464 h · u11)
    have u14 := yes (c602 h · u12 u3 a0)
    have u15 := (c462 h · u13 a0)
    have u16 := yes (c596 h · u14 u2 u0)
    have u17 := (c460 h · u15 u0)
    have u18 := (c587 h · u16)
    exact c458 h u17 u18

theorem c703 : E m 0 1 3 → ¬ W m 497 2 0 → ¬ W m 435 2 0 → ¬ W m 489 2 0 → ¬ E m 0 0 2 → ¬ E m 1 0 2 → ¬ E m 3 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c700 h · a6)
    have u1 := yes (c697 h u0 · a6)
    have u2 := (c660 h · u0)
    have u3 := (c661 h · u1 u2)
    have u4 := (c24 h · a0)
    have u5 := yes (c117 h a0 ·)
    have u6 := yes (c285 h a0 ·)
    have u7 := yes (c329 h · u0 a4 u4)
    have u8 := yes (c334 h u7 a1 u3 a5 ·)
    have u9 := (c124 h u8 a3 · u5)
    have u10 := (c286 h u8 a2 · u6)
    have u11 := yes (c120 h u9 u0 a4 u4 ·)
    exact c284 h u11 u10

theorem c704 : ¬ E m 0 0 3 → W m 489 1 3 → ¬ W m 497 2 0 → ¬ W m 489 2 0 → ¬ W m 492 3 2 → ¬ E m 0 0 2 → ¬ E m 0 2 3 → E m 2 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 3 → ¬ E m 1 0 2 → ¬ E m 3 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    have u0 := (c119 h · a1)
    have u1 := yes (c530 h · u0)
    have u2 := (c700 h · a11)
    have u3 := yes (c697 h u2 · a11)
    have u4 := (c660 h · u2)
    have u5 := (c661 h · u3 u4)
    have u6 := yes (c329 h · u2 a5 a0)
    have u7 := yes (c334 h u6 a2 u5 a10 ·)
    have u8 := (c54 h u7 ·)
    have u9 := (c124 h u7 a3 · a1)
    have u10 := yes (c534 h u1 · u8)
    have u11 := yes (c120 h u9 u2 a5 a0 ·)
    have u12 := (c537 h a7 a4 · u10)
    have u13 := (c29 h u11 ·)
    have u14 := (c533 h · u12 a9 a8)
    exact c529 h u14 a6 u13

theorem c705 : W m 489 1 3 → ¬ W m 313 2 0 → ¬ W m 497 2 0 → ¬ W m 489 2 0 → ¬ W m 492 3 2 → ¬ E m 0 0 2 → ¬ E m 0 2 3 → E m 2 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 3 → ¬ E m 1 0 2 → ¬ E m 3 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    have u0 := (c700 h · a11)
    have u1 := yes (c697 h u0 · a11)
    have u2 := (c660 h · u0)
    have u3 := (c661 h · u1 u2)
    have u4 := (c119 h · a0)
    have u5 := yes (c530 h · u4)
    have u6 := yes (c704 h · a0 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)
    have u7 := yes (c115 h u6 ·)
    have u8 := yes (c388 h u6 ·)
    have u9 := (c124 h · a3 u7 a0)
    have u10 := yes (c130 h u7 a3 u3 a10 u9 ·)
    have u11 := (c62 h u10 ·)
    have u12 := (c392 h u10 a1 u8 ·)
    have u13 := yes (c534 h u5 · u11)
    have u14 := (c389 h · u12)
    have u15 := (c537 h a7 a4 · u13)
    have u16 := yes (c529 h · a6 u14)
    exact c533 h u16 u15 a9 a8

theorem c706 : ¬ E m 0 0 2 → ¬ E m 0 2 3 → ¬ E m 3 2 3 → E m 1 1 2 → E m 2 0 1 → ¬ E m 3 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c700 h · a5)
    have u1 := yes (c697 h u0 · a5)
    have u2 := (c660 h · u0)
    have u3 := (c661 h · u1 u2)
    have u4 := yes (c702 h · a3 a4 u3 u0)
    have u5 := (c46 h a3 ·)
    have u6 := (c45 h a3 ·)
    have u7 := (c38 h · a3)
    have u8 := yes (c192 h · u0 a0)
    have u9 := yes (c197 h u8 · u3 u7)
    have u10 := yes (c201 h a4 · u9)
    have u11 := yes (c209 h u10 ·)
    have u12 := (c104 h u11 ·)
    have u13 := (c138 h u11 ·)
    have u14 := (c347 h u11 ·)
    have u15 := (c398 h u11 ·)
    have u16 := (c634 h u11 ·)
    have u17 := (c541 h · a2 u12)
    have u18 := (c131 h a4 u13 ·)
    have u19 := (c338 h a4 u14 ·)
    have u20 := (c395 h a4 u15 ·)
    have u21 := (c705 h · u20 u19 u18 u17 a0 a1 u4 u5 u6 u7 a5)
    have u22 := (c116 h · u21)
    have u23 := yes (c121 h u21 ·)
    have u24 := yes (c329 h · u0 a0 u22)
    have u25 := (c30 h · u23)
    have u26 := (c31 h · u23)
    have u27 := yes (c334 h u24 u19 u3 u7 ·)
    have u28 := yes (c619 h · u0 a0 u22 u25)
    have u29 := yes (c620 h · a1 u26)
    have u30 := yes (c622 h u27 · u28)
    have u31 := yes (c623 h a3 · u29)
    exact c630 h u4 u16 u31 u30

theorem c707 : E m 0 0 2 → E m 2 2 3 → E m 1 1 2 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c226 h a0 ·)
    have u1 := yes (c352 h a0 ·)
    have u2 := yes (c381 h a0 ·)
    have u3 := yes (c240 h a2 · u0)
    have u4 := yes (c354 h a2 · u1)
    have u5 := yes (c383 h a2 · u2)
    exact c699 h a1 u5 u4 u3

theorem c708 : E m 0 2 3 → ¬ W m 497 2 0 → ¬ W m 429 3 2 → E m 2 2 3 → E m 1 1 2 → ¬ E m 3 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c707 h · a3 a4)
    have u1 := (c38 h · a4)
    have u2 := (c700 h · a5)
    have u3 := yes (c697 h u2 · a5)
    have u4 := (c660 h · u2)
    have u5 := (c661 h · u3 u4)
    have u6 := (c25 h · a0)
    have u7 := yes (c503 h a0 ·)
    have u8 := yes (c504 h a0 ·)
    have u9 := yes (c329 h · u2 u0 u6)
    have u10 := yes (c510 h a4 · u7)
    have u11 := (c516 h a3 a2 u10 ·)
    have u12 := yes (c334 h u9 a1 u5 u1 ·)
    exact c508 h u12 u11 u8

theorem c709 : E m 1 1 2 → E m 2 0 1 → ¬ E m 3 0 1 → False :=
  by
    intro a0 a1 a2
    have u0 := (c700 h · a2)
    have u1 := yes (c697 h u0 · a2)
    have u2 := (c660 h · u0)
    have u3 := (c661 h · u1 u2)
    have u4 := (c38 h · a0)
    have u5 := yes (c702 h · a0 a1 u3 u0)
    have u6 := (c707 h · u5 a0)
    have u7 := yes (c192 h · u0 u6)
    have u8 := yes (c197 h u7 · u3 u4)
    have u9 := yes (c201 h a1 · u8)
    have u10 := yes (c209 h u9 ·)
    have u11 := (c347 h u10 ·)
    have u12 := (c519 h u10 ·)
    have u13 := (c338 h a1 u11 ·)
    have u14 := (c708 h · u13 u12 u5 a0 a2)
    have u15 := (c103 h u10 ·)
    exact c706 h u6 u14 u15 a0 a1 a2

theorem c710 : E m 0 3 4 → E m 1 0 3 → ¬ E m 0 0 3 → E m 2 2 3 → ¬ E m 0 0 2 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c57 h a1 ·)
    have u1 := (c56 h a1 ·)
    have u2 := (c55 h a1 ·)
    have u3 := (c54 h a1 ·)
    have u4 := (c95 h a3 ·)
    have u5 := (c94 h a3 ·)
    have u6 := (c93 h a3 ·)
    have u7 := (c92 h a3 ·)
    have u8 := (c30 h · a0)
    have u9 := yes (c520 h a0 ·)
    have u10 := yes (c546 h · a5 a4 a2 u8)
    have u11 := yes (c522 h u9 · u3 u2 u1 u0)
    have u12 := yes (c549 h a1 · u10)
    have u13 := yes (c524 h u11 · u7 u6 u5 u4)
    have u14 := yes (c563 h u12 · u7)
    have u15 := (c526 h · u13)
    exact c566 h u14 u15

theorem c711 : ¬ E m 0 0 3 → W m 437 1 2 → ¬ E m 0 1 3 → ¬ W m 313 2 0 → ¬ W m 497 2 0 → W m 503 2 2 → ¬ W m 489 2 0 → ¬ W m 492 3 2 → ¬ W m 437 3 2 → ¬ E m 1 0 2 → E m 2 2 3 → ¬ E m 0 0 2 → ¬ E m 0 2 3 → ¬ E m 3 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
    have u0 := (c700 h · a13)
    have u1 := yes (c697 h u0 · a13)
    have u2 := (c660 h · u0)
    have u3 := (c661 h · u1 u2)
    have u4 := yes (c329 h · u0 a11 a0)
    have u5 := (c213 h · a0 a2 a12)
    have u6 := yes (c334 h u4 a4 u3 a9 ·)
    have u7 := (c215 h · a5 u5)
    have u8 := (c710 h · u6 a0 a10 a11 u0)
    have u9 := yes (c121 h · u8)
    have u10 := yes (c705 h u9 a3 a4 a6 a7 a11 a12 a10 · u7 a9 a13)
    have u11 := (c124 h u6 a6 · u9)
    have u12 := yes (c120 h u11 u0 a11 a0 ·)
    have u13 := yes (c264 h u12 ·)
    have u14 := yes (c265 h u12 ·)
    have u15 := yes (c271 h u6 · u13)
    have u16 := yes (c273 h u10 · a1 u14)
    exact c277 h a10 a8 u16 u15

theorem c712 : ¬ E m 1 0 2 → ¬ E m 3 2 3 → E m 2 2 3 → ¬ E m 0 0 2 → ¬ E m 0 2 3 → E m 2 0 1 → ¬ E m 3 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c700 h · a6)
    have u1 := yes (c192 h · u0 a3)
    have u2 := (c709 h · a5 a6)
    have u3 := (c70 h a5 ·)
    have u4 := (c68 h a5 ·)
    have u5 := yes (c697 h u0 · a6)
    have u6 := (c660 h · u0)
    have u7 := (c661 h · u5 u6)
    have u8 := yes (c197 h u1 · u7 a0)
    have u9 := yes (c201 h a5 · u8)
    have u10 := yes (c209 h u9 ·)
    have u11 := (c104 h u10 ·)
    have u12 := (c138 h u10 ·)
    have u13 := yes (c223 h u10 ·)
    have u14 := (c279 h u10 ·)
    have u15 := (c288 h u10 ·)
    have u16 := (c347 h u10 ·)
    have u17 := (c398 h u10 ·)
    have u18 := yes (c613 h u10 ·)
    have u19 := (c634 h u10 ·)
    have u20 := (c541 h · a1 u11)
    have u21 := (c131 h a5 u12 ·)
    have u22 := yes (c222 h · u13 u4 u3)
    have u23 := (c287 h a5 u15 ·)
    have u24 := (c338 h a5 u16 ·)
    have u25 := (c395 h a5 u17 ·)
    have u26 := yes (c612 h · u18 u4 u3)
    have u27 := (c703 h · u24 u23 u21 a3 a0 a6)
    have u28 := yes (c610 h · u26 a0 u2)
    have u29 := yes (c607 h u28 a3 ·)
    have u30 := yes (c266 h u29 ·)
    have u31 := yes (c618 h u29 ·)
    have u32 := yes (c711 h · u30 u27 u25 u24 u22 u21 u20 u14 a0 a2 a3 a4 a6)
    have u33 := yes (c115 h u32 ·)
    have u34 := yes (c116 h u32 ·)
    have u35 := yes (c617 h u32 ·)
    have u36 := (c124 h · u21 u33 u34)
    have u37 := yes (c130 h u33 u21 u7 a0 u36 ·)
    have u38 := (c61 h u37 ·)
    have u39 := (c62 h u37 ·)
    have u40 := yes (c705 h u34 u25 u24 u21 u20 a3 a4 a2 u38 · a0 a6)
    have u41 := yes (c627 h u35 · u39)
    have u42 := yes (c624 h u40 · u31 u35)
    exact c630 h a2 u19 u42 u41

theorem c713 : E m 0 0 3 → E m 1 0 2 → ¬ E m 3 2 3 → E m 2 2 3 → ¬ E m 0 2 3 → ¬ E m 1 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c40 h a1 ·)
    have u1 := (c39 h a1 ·)
    have u2 := (c24 h a0 ·)
    have u3 := yes (c227 h a0 ·)
    have u4 := yes (c545 h a0 ·)
    have u5 := (c590 h · u2 a4)
    have u6 := yes (c238 h a1 · u3)
    have u7 := yes (c255 h a3 · u6)
    have u8 := (c256 h · u7)
    have u9 := (c260 h · u7)
    have u10 := yes (c605 h · u8 a2)
    have u11 := (c324 h · u9)
    have u12 := (c566 h · u9)
    have u13 := (c319 h a3 u11 ·)
    have u14 := (c561 h a3 u12 ·)
    have u15 := (c316 h · u13 u1 u0)
    have u16 := (c552 h · u14 u4)
    have u17 := yes (c312 h u15 a4 ·)
    have u18 := (c596 h u5 · u16 u1)
    have u19 := (c18 h · u17)
    have u20 := yes (c599 h a3 u10 · u18)
    have u21 := (c589 h · u19)
    exact c595 h u21 u20 a5

theorem c714 : ¬ E m 3 3 4 → ¬ E m 1 3 4 → ¬ E m 3 2 4 → ¬ E m 1 2 4 → E m 2 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c92 h a4 ·)
    have u1 := (c88 h a4 ·)
    have u2 := (c439 h · a0)
    have u3 := yes (c325 h · a2 a0)
    have u4 := (c438 h · u2 u0)
    have u5 := yes (c322 h · u3 u1 u0)
    have u6 := (c437 h · u4 a1)
    have u7 := yes (c318 h · u5 a3 a1)
    have u8 := yes (c436 h u6 ·)
    exact c311 h u8 u7

theorem c715 : E m 3 3 4 → ¬ E m 0 0 3 → E m 1 0 2 → E m 2 2 3 → ¬ E m 0 0 2 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c260 h a0 ·)
    have u1 := (c307 h a0 ·)
    have u2 := (c371 h a0 ·)
    have u3 := (c255 h a3 u0 ·)
    have u4 := (c302 h a3 u1 ·)
    have u5 := (c369 h a3 u2 ·)
    have u6 := (c238 h a2 u3 ·)
    have u7 := (c293 h a2 u4 ·)
    have u8 := (c365 h a2 u5 ·)
    have u9 := (c228 h · u6)
    have u10 := yes (c291 h u7 a5 a4 a1 · u9)
    exact c363 h u10 u8

theorem c716 : ¬ E m 3 2 3 → E m 2 2 3 → ¬ E m 0 0 2 → ¬ E m 0 2 3 → E m 2 0 1 → ¬ E m 3 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c709 h · a4 a5)
    have u1 := (c700 h · a5)
    have u2 := yes (c712 h · a0 a1 a2 a3 a4 a5)
    have u3 := (c39 h u2 ·)
    have u4 := (c40 h u2 ·)
    have u5 := (c713 h · u2 a0 a1 a3 u0)
    have u6 := (c715 h · u5 u2 a1 a2 u1)
    have u7 := (c324 h · u6)
    have u8 := (c566 h · u6)
    have u9 := (c319 h a1 u7 ·)
    have u10 := (c560 h a1 u8 ·)
    have u11 := (c316 h · u9 u3 u4)
    have u12 := (c548 h u2 u10 ·)
    have u13 := yes (c312 h u11 a3 ·)
    have u14 := yes (c546 h u12 u1 a2 u5 ·)
    exact c29 h u14 u13

theorem c717 : E m 2 2 3 → ¬ E m 0 0 2 → ¬ E m 0 2 3 → E m 2 0 1 → ¬ E m 3 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c700 h · a4)
    have u1 := yes (c192 h · u0 a1)
    have u2 := yes (c425 h · a2)
    have u3 := yes (c697 h u0 · a4)
    have u4 := (c660 h · u0)
    have u5 := (c661 h · u3 u4)
    have u6 := yes (c716 h · a0 a1 a2 a3 a4)
    have u7 := (c103 h · u6)
    have u8 := (c105 h · u6)
    have u9 := (c258 h u6 ·)
    have u10 := (c209 h · u7)
    have u11 := (c434 h · u7 u8)
    have u12 := (c255 h a0 u9 ·)
    have u13 := (c201 h a3 u10 ·)
    have u14 := (c430 h a3 u11 ·)
    have u15 := yes (c197 h u1 u13 u5 ·)
    have u16 := (c427 h u15 u14 · u2)
    have u17 := (c238 h u15 u12 ·)
    have u18 := yes (c423 h u16 u0 a1 ·)
    exact c227 h u18 u17

theorem c718 : E m 1 0 2 → ¬ E m 2 2 3 → ¬ E m 0 0 2 → ¬ E m 0 2 3 → ¬ E m 1 1 2 → E m 2 0 1 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c458 h · a3)
    have u1 := yes (c425 h · a3)
    have u2 := (c71 h a5 ·)
    have u3 := (c70 h a5 ·)
    have u4 := (c33 h a0 ·)
    have u5 := (c39 h a0 ·)
    have u6 := (c40 h a0 ·)
    have u7 := yes (c460 h u0 · u5)
    have u8 := yes (c462 h u7 · a1)
    have u9 := yes (c464 h u8 ·)
    have u10 := (c103 h · u9)
    have u11 := (c105 h · u9)
    have u12 := yes (c189 h u9 ·)
    have u13 := (c565 h u9 ·)
    have u14 := (c479 h · u10)
    have u15 := (c156 h · u10 u11)
    have u16 := (c434 h · u10 u11)
    have u17 := (c478 h · u14 u3)
    have u18 := (c151 h · u15 u3 u2)
    have u19 := (c430 h a5 u16 ·)
    have u20 := (c477 h · u17 a4)
    have u21 := (c427 h a0 u19 · u1)
    have u22 := yes (c476 h u20 ·)
    have u23 := yes (c423 h u21 a6 a2 ·)
    have u24 := (c13 h u22 ·)
    have u25 := (c18 h u22 ·)
    have u26 := yes (c143 h u22 ·)
    have u27 := (c4 h u23 ·)
    have u28 := (c26 h u23 ·)
    have u29 := yes (c545 h u23 ·)
    have u30 := yes (c147 h u26 u18 a4 ·)
    have u31 := (c180 h · u27 u24 u25 u28)
    have u32 := (c37 h u30 ·)
    have u33 := (c59 h u30 ·)
    have u34 := yes (c552 h u30 · u29)
    have u35 := (c185 h u31 · u4 u32 u6 u33)
    have u36 := yes (c563 h u34 u13 ·)
    exact c187 h u36 u12 u35

theorem c719 : ¬ E m 0 0 2 → ¬ E m 0 2 3 → E m 2 0 1 → ¬ E m 3 0 1 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c458 h · a1)
    have u1 := (c709 h · a2 a3)
    have u2 := (c70 h a2 ·)
    have u3 := (c68 h a2 ·)
    have u4 := (c700 h · a3)
    have u5 := yes (c697 h u4 · a3)
    have u6 := (c660 h · u4)
    have u7 := (c661 h · u5 u6)
    have u8 := yes (c192 h · u4 a0)
    have u9 := (c717 h · a0 a1 a2 a3)
    have u10 := (c718 h · u9 a0 a1 u1 a2 u4)
    have u11 := yes (c197 h u8 · u7 u10)
    have u12 := yes (c201 h a2 · u11)
    have u13 := yes (c209 h u12 ·)
    have u14 := (c103 h u13 ·)
    have u15 := (c138 h u13 ·)
    have u16 := yes (c223 h u13 ·)
    have u17 := (c288 h u13 ·)
    have u18 := (c347 h u13 ·)
    have u19 := (c519 h u13 ·)
    have u20 := yes (c613 h u13 ·)
    have u21 := (c634 h u13 ·)
    have u22 := (c464 h · u14)
    have u23 := (c131 h a2 u15 ·)
    have u24 := yes (c222 h · u16 u3 u2)
    have u25 := (c287 h a2 u17 ·)
    have u26 := (c338 h a2 u18 ·)
    have u27 := yes (c612 h · u20 u3 u2)
    have u28 := (c462 h · u22 u9)
    have u29 := (c703 h · u26 u25 u23 a0 u10 a3)
    have u30 := yes (c610 h · u27 u10 u1)
    have u31 := yes (c460 h u0 u28 ·)
    have u32 := yes (c607 h u30 a0 ·)
    have u33 := (c53 h · u31)
    have u34 := yes (c215 h u31 u24 ·)
    have u35 := yes (c501 h u32 ·)
    have u36 := yes (c618 h u32 ·)
    have u37 := yes (c213 h u34 · u29 a1)
    have u38 := yes (c115 h u37 ·)
    have u39 := yes (c499 h u37 ·)
    have u40 := yes (c500 h u37 ·)
    have u41 := yes (c617 h u37 ·)
    have u42 := yes (c130 h u38 u23 u7 u10 u33 ·)
    have u43 := yes (c512 h u31 · u35 u40)
    have u44 := yes (c624 h u31 · u36 u41)
    have u45 := yes (c509 h u42 · u39)
    have u46 := yes (c632 h u44 u21 u9 ·)
    exact c517 h u46 u19 u43 u45

theorem c720 : ¬ E m 2 2 3 → ¬ E m 1 0 2 → ¬ W m 485 2 0 → W m 503 2 2 → ¬ W m 429 3 2 → ¬ W m 497 3 2 → ¬ W m 489 3 2 → W m 485 1 0 → W m 429 1 2 → W m 429 1 0 → W m 497 1 2 → W m 489 1 2 → ¬ E m 0 0 3 → ¬ E m 0 2 3 → ¬ E m 1 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
    have u0 := (c344 h · a5 a0)
    have u1 := yes (c336 h a10 u0 ·)
    have u2 := (c53 h · u1)
    have u3 := yes (c215 h u1 a3 ·)
    have u4 := yes (c625 h a7 a2 a14 a1 u2 ·)
    have u5 := yes (c213 h u3 a12 · a13)
    have u6 := yes (c509 h u4 · a9)
    have u7 := yes (c117 h u5 ·)
    have u8 := yes (c502 h u5 ·)
    have u9 := yes (c128 h u1 · a11 u7)
    have u10 := yes (c512 h u1 · a8 u8)
    have u11 := yes (c136 h u9 a6 a0 ·)
    exact c517 h u11 a4 u10 u6

theorem c721 : E m 1 2 3 → E m 2 2 3 → ¬ E m 3 2 4 → W m 289 1 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c51 h a0 ·)
    have u1 := (c60 h a0 ·)
    have u2 := yes (c639 h a0 · a3)
    have u3 := yes (c714 h · u1 a2 u0 a1)
    have u4 := yes (c641 h a1 · u2)
    exact c642 h u3 u4

theorem c722 : ¬ E m 1 2 4 → ¬ E m 1 2 3 → E m 2 2 3 → ¬ E m 1 0 2 → ¬ W m 485 2 0 → ¬ W m 437 2 0 → ¬ W m 485 3 2 → W m 485 1 2 → W m 485 1 0 → W m 481 1 2 → W m 437 1 0 → ¬ W m 489 1 0 → ¬ E m 0 2 4 → ¬ E m 0 0 4 → ¬ E m 2 1 4 → ¬ E m 2 0 4 → ¬ E m 1 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
    have u0 := (c92 h a2 ·)
    have u1 := (c88 h a2 ·)
    have u2 := yes (c555 h a9 · a1 a0)
    have u3 := yes (c626 h a7 · a1 a0)
    have u4 := yes (c560 h a2 · u2)
    have u5 := (c630 h a2 a6 u3 ·)
    have u6 := yes (c566 h u4 ·)
    have u7 := (c622 h · u5 a8)
    have u8 := yes (c141 h u6 ·)
    have u9 := yes (c625 h a8 a4 a16 a3 u7 ·)
    have u10 := yes (c137 h · u8 a15 a14 u1 u0)
    have u11 := (c272 h u9 a5 a10 ·)
    have u12 := yes (c125 h u9 u10 a11 ·)
    have u13 := (c267 h · u11)
    have u14 := (c268 h · u11)
    exact c122 h u12 a13 u13 a12 u14

theorem c723 : ¬ E m 0 2 3 → E m 2 0 1 → ¬ E m 3 0 1 → False :=
  by
    intro a0 a1 a2
    have u0 := (c709 h · a1 a2)
    have u1 := (c72 h a1 ·)
    have u2 := (c71 h a1 ·)
    have u3 := (c70 h a1 ·)
    have u4 := (c69 h a1 ·)
    have u5 := (c68 h a1 ·)
    have u6 := (c700 h · a2)
    have u7 := yes (c697 h u6 · a2)
    have u8 := (c660 h · u6)
    have u9 := (c661 h · u7 u8)
    have u10 := yes (c719 h · a0 a1 a2)
    have u11 := (c2 h u10 ·)
    have u12 := (c3 h u10 ·)
    have u13 := (c14 h u10 ·)
    have u14 := (c16 h u10 ·)
    have u15 := (c113 h u10 ·)
    have u16 := yes (c114 h u10 ·)
    have u17 := yes (c262 h u10 ·)
    have u18 := yes (c263 h u10 ·)
    have u19 := yes (c327 h u10 ·)
    have u20 := yes (c497 h u10 ·)
    have u21 := yes (c498 h u10 ·)
    have u22 := yes (c544 h u10 ·)
    have u23 := yes (c615 h u10 ·)
    have u24 := yes (c616 h u10 ·)
    have u25 := yes (c636 h u10 ·)
    have u26 := yes (c476 h · u13)
    have u27 := yes (c477 h u26 · u0)
    have u28 := yes (c478 h u27 · u3)
    have u29 := yes (c479 h u28 ·)
    have u30 := (c104 h u29 ·)
    have u31 := (c139 h u29 ·)
    have u32 := yes (c223 h u29 ·)
    have u33 := (c278 h u29 ·)
    have u34 := (c348 h u29 ·)
    have u35 := (c518 h u29 ·)
    have u36 := (c519 h u29 ·)
    have u37 := (c603 h u29 ·)
    have u38 := (c633 h u29 ·)
    have u39 := (c634 h u29 ·)
    have u40 := yes (c222 h · u32 u5 u3)
    have u41 := (c275 h a1 u33 ·)
    have u42 := (c514 h a1 u35 ·)
    have u43 := (c600 h · u37 u3 u2)
    have u44 := (c628 h a1 u38 ·)
    have u45 := (c270 h · u41 u17 u18)
    have u46 := yes (c720 h · u45 u44 u40 u36 u34 u31 u23 u21 u20 u19 u16 u11 a0 u9)
    have u47 := (c721 h · u46 u30 u25)
    have u48 := yes (c722 h · u47 u46 u45 u44 u41 u39 u24 u23 u22 u17 u15 u14 u12 u1 u4 u9)
    have u49 := (c61 h · u48)
    have u50 := yes (c625 h u23 u44 u9 u45 · u49)
    have u51 := (c52 h u50 ·)
    have u52 := (c507 h u50 u42 u20 ·)
    have u53 := (c593 h · u43 u0 u51)
    have u54 := (c502 h · u52)
    exact c588 h u53 u13 u54

theorem c724 : ¬ E m 3 0 1 → ¬ W m 509 3 0 → False :=
  by
    intro a0 a1
    have u0 := (c700 h · a0)
    have u1 := yes (c697 h u0 · a0)
    have u2 := yes (c666 h u1 a1 ·)
    have u3 := (c68 h u2 ·)
    have u4 := (c70 h u2 ·)
    have u5 := (c71 h u2 ·)
    have u6 := (c709 h · u2 a0)
    have u7 := yes (c723 h · u2 a0)
    have u8 := (c15 h · u7)
    have u9 := (c17 h · u7)
    have u10 := (c25 h · u7)
    have u11 := (c27 h · u7)
    have u12 := (c144 h u7 ·)
    have u13 := (c212 h u7 ·)
    have u14 := yes (c503 h u7 ·)
    have u15 := yes (c504 h u7 ·)
    have u16 := yes (c329 h · u0 u8 u10)
    have u17 := yes (c588 h · u9 u11)
    have u18 := (c148 h u12 · u6)
    have u19 := (c152 h u18 · u4)
    have u20 := (c154 h · u19)
    have u21 := yes (c157 h u19 ·)
    have u22 := (c350 h · u20)
    have u23 := yes (c223 h u21 ·)
    have u24 := (c519 h u21 ·)
    have u25 := (c603 h u21 ·)
    have u26 := yes (c222 h · u23 u3 u4)
    have u27 := (c600 h · u25 u4 u5)
    have u28 := yes (c217 h u13 u26 · u6)
    have u29 := yes (c593 h u17 u27 u6 ·)
    have u30 := yes (c506 h u28 · u14)
    have u31 := yes (c331 h u28 · u16)
    have u32 := yes (c511 h u29 · u15)
    have u33 := yes (c344 h u31 u22 ·)
    exact c516 h u33 u24 u30 u32

theorem c725 : E m 1 0 2 → ¬ W m 506 2 1 → E m 2 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c38 h a0 ·)
    have u1 := (c39 h a0 ·)
    have u2 := (c40 h a0 ·)
    have u3 := (c41 h a0 ·)
    have u4 := (c42 h a0 ·)
    have u5 := (c43 h a0 ·)
    have u6 := (c44 h a0 ·)
    have u7 := (c477 h · a1 u0)
    have u8 := yes (c476 h u7 ·)
    have u9 := yes (c444 h u8 ·)
    have u10 := yes (c643 h u8 ·)
    have u11 := yes (c445 h u9 · u1 u2 u3 u4 u5 u6)
    have u12 := yes (c648 h u10 · u1 u2 u3)
    have u13 := yes (c446 h a2 · u11)
    have u14 := yes (c652 h a2 · u12)
    have u15 := (c447 h · u13)
    have u16 := (c448 h · u13)
    exact c657 h u14 u15 u16

theorem c726 : ¬ E m 1 1 2 → ¬ E m 1 0 2 → ¬ W m 506 2 1 → W m 505 2 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c477 h · a2 a0)
    have u1 := yes (c200 h · a3 a1 a0)
    have u2 := yes (c476 h u0 ·)
    exact c191 h u2 u1

theorem c727 : E m 0 1 2 → W m 502 1 3 → False :=
  by
    intro a0 a1
    have u0 := (c12 h a0 ·)
    have u1 := (c17 h a0 ·)
    exact c145 h a1 u0 u1

theorem c728 : E m 2 2 3 → E m 3 0 1 → False :=
  by
    intro a0 a1
    have u0 := (c100 h a1 ·)
    have u1 := (c479 h · u0)
    have u2 := yes (c157 h · u0)
    have u3 := (c99 h a1 ·)
    have u4 := yes (c210 h · u3 u0)
    have u5 := (c78 h · a0)
    have u6 := (c84 h · a0)
    have u7 := yes (c150 h a0 u2 ·)
    have u8 := yes (c206 h · u4 u5 u6)
    have u9 := (c478 h · u1 u6)
    have u10 := (c725 h · u9 a0)
    have u11 := yes (c726 h · u10 u9 u8)
    have u12 := (c36 h u11 ·)
    have u13 := (c45 h u11 ·)
    have u14 := (c707 h · a0 u11)
    have u15 := yes (c149 h · u7 u12 u13)
    have u16 := (c727 h · u15)
    have u17 := (c194 h · u14 u16)
    have u18 := yes (c196 h u11 u8 · u17)
    have u19 := yes (c193 h u18 ·)
    have u20 := yes (c225 h u19 ·)
    have u21 := yes (c351 h u19 ·)
    have u22 := yes (c380 h u19 ·)
    have u23 := yes (c239 h u11 · u20)
    have u24 := yes (c353 h u11 · u21)
    have u25 := yes (c382 h u11 · u22)
    exact c699 h a0 u25 u24 u23

theorem c729 : ¬ E m 2 0 2 → ¬ E m 2 1 2 → ¬ E m 0 1 2 → E m 3 0 1 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c728 h · a3)
    have u1 := yes (c476 h · a2)
    have u2 := (c100 h a3 ·)
    have u3 := (c479 h · u2)
    have u4 := (c478 h · u3 a1)
    have u5 := yes (c477 h u1 u4 ·)
    have u6 := (c701 h · u0 u5)
    have u7 := (c226 h · u6)
    have u8 := (c194 h · u7 a2)
    have u9 := (c162 h · u7 a2)
    have u10 := (c99 h a3 ·)
    have u11 := yes (c210 h · u10 u2)
    have u12 := yes (c173 h · u10 u2)
    have u13 := yes (c171 h · u12 a0 a1)
    have u14 := yes (c206 h · u11 a0 a1)
    have u15 := yes (c164 h u5 u13 · u9)
    have u16 := yes (c196 h u5 u14 · u8)
    have u17 := (c159 h · u15)
    have u18 := yes (c193 h u16 ·)
    have u19 := yes (c588 h · a2 u17)
    have u20 := yes (c289 h u18 ·)
    have u21 := yes (c351 h u18 ·)
    have u22 := yes (c543 h u18 ·)
    have u23 := yes (c591 h u5 · u19)
    have u24 := yes (c294 h u5 · u20)
    have u25 := yes (c353 h u5 · u21)
    have u26 := yes (c550 h u5 · u22)
    have u27 := yes (c601 h u23 · u0)
    have u28 := yes (c604 h u27 ·)
    have u29 := (c564 h u28 ·)
    have u30 := yes (c562 h u26 u29 u0 ·)
    have u31 := yes (c303 h u30 · u24)
    have u32 := yes (c357 h u30 · u25)
    have u33 := yes (c309 h u31 ·)
    exact c361 h u33 u32

theorem c730 : ¬ E m 2 1 2 → ¬ E m 0 1 2 → ¬ W m 509 3 0 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c476 h · a1)
    have u1 := yes (c724 h · a2)
    have u2 := (c100 h u1 ·)
    have u3 := (c479 h · u2)
    have u4 := (c478 h · u3 a0)
    have u5 := yes (c477 h u0 u4 ·)
    have u6 := (c34 h · u5)
    have u7 := yes (c729 h · a0 a1 u1)
    have u8 := (c68 h · u7)
    have u9 := (c666 h · a2 u8)
    have u10 := (c663 h · u9 u6)
    have u11 := yes (c659 h u10 ·)
    have u12 := yes (c225 h u11 ·)
    have u13 := yes (c326 h u11 ·)
    have u14 := yes (c239 h u5 · u12)
    have u15 := yes (c333 h u5 · u13)
    have u16 := yes (c248 h u7 · u14)
    have u17 := yes (c340 h u7 · u15)
    have u18 := (c257 h · u16)
    exact c350 h u17 u18

theorem c731 : E m 0 0 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → E m 2 1 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c326 h a0 ·)
    have u1 := yes (c543 h a0 ·)
    have u2 := yes (c335 h u0 · a1 a2)
    have u3 := yes (c341 h a3 · u2)
    have u4 := yes (c350 h u3 ·)
    have u5 := (c490 h u4 ·)
    have u6 := (c564 h u4 ·)
    have u7 := (c655 h u4 ·)
    have u8 := (c487 h a3 u5 ·)
    have u9 := (c557 h a3 u6 ·)
    have u10 := (c650 h a3 u7 ·)
    have u11 := yes (c554 h u1 u9 a1 a2 ·)
    exact c677 h u11 u8 u10 a0

theorem c732 : E m 3 2 3 → E m 1 0 1 → ¬ E m 0 0 1 → E m 2 1 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c690 h · a3 a1)
    have u1 := (c370 h a0 ·)
    have u2 := (c419 h a0 ·)
    have u3 := (c564 h a0 ·)
    have u4 := (c366 h a3 u1 ·)
    have u5 := (c414 h a3 u2 ·)
    have u6 := (c557 h a3 u3 ·)
    have u7 := (c364 h a1 u4 ·)
    have u8 := (c405 h a1 u5 ·)
    have u9 := (c547 h a1 u6 ·)
    have u10 := (c363 h · u7)
    have u11 := (c400 h · u8)
    exact c546 h u9 a2 u11 u0 u10

theorem c733 : ¬ E m 0 0 1 → ¬ E m 1 2 3 → ¬ W m 509 2 0 → E m 2 1 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c659 h · a0)
    have u1 := yes (c663 h u0 a2 ·)
    have u2 := (c690 h · a3 u1)
    have u3 := (c732 h · u1 a0 a3)
    have u4 := (c350 h · u3)
    have u5 := (c341 h a3 u4 ·)
    have u6 := (c342 h a3 u4 ·)
    have u7 := (c330 h u1 u5 ·)
    have u8 := (c336 h · u6 a1)
    have u9 := yes (c329 h u7 a0 · u2)
    exact c327 h u9 u8

theorem c734 : E m 1 1 2 → E m 0 0 1 → E m 2 1 2 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c326 h a1 ·)
    have u1 := yes (c225 h a1 ·)
    have u2 := yes (c239 h a0 · u1)
    have u3 := yes (c333 h a0 · u0)
    have u4 := yes (c250 h a2 · u2)
    have u5 := yes (c342 h a2 · u3)
    have u6 := (c257 h · u4)
    exact c350 h u5 u6

theorem c735 : E m 0 2 3 → E m 1 1 3 → ¬ E m 1 1 2 → ¬ W m 499 1 2 → W m 493 1 1 → E m 2 1 2 → E m 3 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c100 h a6 ·)
    have u1 := (c99 h a6 ·)
    have u2 := yes (c173 h · u1 u0)
    have u3 := (c188 h a6 ·)
    have u4 := (c160 h a0 ·)
    have u5 := yes (c178 h a0 ·)
    have u6 := yes (c179 h a0 ·)
    have u7 := (c165 h a1 · u4)
    have u8 := yes (c183 h a1 · a4 u6)
    have u9 := yes (c170 h a5 u2 u7 ·)
    have u10 := (c186 h a5 u3 u8 ·)
    have u11 := yes (c168 h a3 u9 · a2)
    exact c182 h u11 u10 u5

theorem c736 : ¬ E m 1 2 3 → ¬ W m 509 2 0 → E m 2 1 2 → ¬ E m 0 1 2 → E m 3 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c728 h · a4)
    have u1 := (c100 h a4 ·)
    have u2 := (c99 h a4 ·)
    have u3 := yes (c173 h · u2 u1)
    have u4 := yes (c733 h · a0 a1 a2)
    have u5 := (c0 h u4 ·)
    have u6 := (c1 h u4 ·)
    have u7 := (c6 h u4 ·)
    have u8 := yes (c174 h u4 ·)
    have u9 := yes (c466 h u4 ·)
    have u10 := (c162 h · u5 a3)
    have u11 := (c734 h · u4 a2)
    have u12 := yes (c731 h u4 u11 · a2)
    have u13 := (c735 h · u12 u11 u10 u8 a2 a4)
    have u14 := yes (c458 h · u13)
    have u15 := (c163 h · u6 u7 u13)
    have u16 := yes (c460 h u14 · a0)
    have u17 := (c165 h u12 · u15)
    have u18 := yes (c462 h u16 · u0)
    have u19 := yes (c170 h a2 u3 u17 ·)
    have u20 := yes (c464 h u18 ·)
    have u21 := yes (c168 h u10 u19 · u11)
    have u22 := (c474 h u20 ·)
    have u23 := yes (c470 h u21 · u9)
    exact c472 h a2 u22 u23

theorem c737 : ¬ E m 0 1 2 → ¬ W m 509 3 0 → False :=
  by
    intro a0 a1
    have u0 := yes (c724 h · a1)
    have u1 := (c188 h u0 ·)
    have u2 := yes (c730 h · a0 a1)
    have u3 := (c70 h · u2)
    have u4 := (c666 h · a1 u3)
    have u5 := yes (c736 h · u4 u2 a0 u0)
    have u6 := (c45 h · u5)
    have u7 := (c58 h · u5)
    have u8 := (c731 h · u6 u7 u2)
    have u9 := yes (c659 h · u8)
    have u10 := yes (c663 h u9 u4 ·)
    have u11 := (c690 h · u2 u10)
    have u12 := (c732 h · u10 u8 u2)
    have u13 := (c350 h · u12)
    have u14 := (c604 h · u12)
    have u15 := (c341 h u2 u13 ·)
    have u16 := (c597 h u2 u14 ·)
    have u17 := (c330 h u10 u15 ·)
    have u18 := (c593 h · u16 u6 u7)
    have u19 := yes (c329 h u17 u8 · u11)
    have u20 := yes (c588 h u18 a0 ·)
    have u21 := yes (c175 h u19 ·)
    have u22 := yes (c176 h u19 ·)
    have u23 := yes (c177 h u20 ·)
    have u24 := yes (c181 h u10 · u21)
    have u25 := yes (c184 h u5 · u22 u23)
    exact c186 h u2 u1 u24 u25

theorem c738 : E m 2 1 2 → ¬ W m 509 3 0 → False :=
  by
    intro a0 a1
    have u0 := yes (c737 h · a1)
    have u1 := (c5 h · u0)
    have u2 := yes (c659 h · u1)
    have u3 := (c14 h · u0)
    have u4 := (c70 h · a0)
    have u5 := (c666 h · a1 u4)
    have u6 := yes (c663 h u2 u5 ·)
    have u7 := (c690 h · a0 u6)
    have u8 := (c732 h · u6 u1 a0)
    have u9 := yes (c329 h · u1 u3 u7)
    have u10 := (c350 h · u8)
    have u11 := yes (c330 h u6 · u9)
    exact c341 h a0 u10 u11

theorem c739 : ¬ W m 509 3 0 → False :=
  by
    intro a0
    have u0 := yes (c724 h · a0)
    have u1 := (c208 h u0 ·)
    have u2 := (c728 h · u0)
    have u3 := yes (c737 h · a0)
    have u4 := (c5 h · u3)
    have u5 := (c14 h · u3)
    have u6 := (c17 h u3 ·)
    have u7 := yes (c659 h · u4)
    have u8 := yes (c192 h · u4 u5)
    have u9 := (c738 h · a0)
    have u10 := (c205 h · u1 u9)
    have u11 := (c195 h · u10 u8)
    have u12 := yes (c663 h u7 · u11)
    have u13 := yes (c666 h u12 a0 ·)
    have u14 := (c201 h u13 u1 ·)
    have u15 := (c702 h u2 · u13 u11 u4)
    have u16 := (c718 h · u2 u5 u6 u15 u13 u4)
    exact c197 h u8 u14 u11 u16

theorem c740 : ¬ W m 509 2 0 → False :=
  by
    intro a0
    have u0 := yes (c739 h ·)
    exact c667 h a0 u0

theorem c741 : W m 509 3 1 → False :=
  by
    intro a0
    have u0 := yes (c739 h ·)
    exact c671 h u0 a0

theorem c742 : ¬ E m 3 0 1 → False :=
  by
    intro a0
    have u0 := yes (c739 h ·)
    exact c670 h u0 a0

theorem c743 : ¬ W m 509 1 0 → False :=
  by
    intro a0
    have u0 := yes (c740 h ·)
    exact c664 h a0 u0

theorem c744 : W m 509 2 1 → False :=
  by
    intro a0
    have u0 := (c741 h ·)
    exact c668 h a0 u0

theorem c745 : E m 2 0 1 → False :=
  by
    intro a0
    have u0 := (c741 h ·)
    have u1 := yes (c740 h ·)
    exact c665 h a0 u0 u1

theorem c746 : E m 3 0 2 → False :=
  by
    intro a0
    have u0 := yes (c742 h ·)
    exact c99 h u0 a0

theorem c747 : E m 3 1 2 → False :=
  by
    intro a0
    have u0 := yes (c742 h ·)
    exact c100 h u0 a0

theorem c748 : E m 3 1 3 → False :=
  by
    intro a0
    have u0 := yes (c742 h ·)
    exact c101 h u0 a0

theorem c749 : W m 499 3 0 → False :=
  by
    intro a0
    have u0 := yes (c742 h ·)
    exact c172 h u0 a0

theorem c750 : W m 505 3 0 → False :=
  by
    intro a0
    have u0 := yes (c742 h ·)
    exact c207 h u0 a0

theorem c751 : W m 501 3 0 → False :=
  by
    intro a0
    have u0 := yes (c742 h ·)
    exact c433 h u0 a0

theorem c752 : E m 2 2 3 → False :=
  by
    intro a0
    have u0 := yes (c742 h ·)
    exact c728 h a0 u0

theorem c753 : E m 0 0 1 → False :=
  by
    intro a0
    have u0 := yes (c743 h ·)
    exact c658 h a0 u0

theorem c754 : E m 1 0 1 → False :=
  by
    intro a0
    have u0 := (c744 h ·)
    have u1 := yes (c743 h ·)
    exact c662 h a0 u0 u1

theorem c755 : ¬ W m 505 3 2 → False :=
  by
    intro a0
    have u0 := (c746 h ·)
    have u1 := (c747 h ·)
    exact c210 h a0 u0 u1

theorem c756 : ¬ W m 501 3 2 → False :=
  by
    intro a0
    have u0 := (c746 h ·)
    have u1 := (c747 h ·)
    exact c435 h a0 u0 u1

theorem c757 : ¬ W m 502 3 2 → False :=
  by
    intro a0
    have u0 := (c747 h ·)
    exact c157 h a0 u0

theorem c758 : W m 506 3 1 → False :=
  by
    intro a0
    have u0 := (c747 h ·)
    exact c479 h a0 u0

theorem c759 : W m 502 3 1 → False :=
  by
    intro a0
    have u0 := (c747 h ·)
    have u1 := (c748 h ·)
    exact c156 h a0 u0 u1

theorem c760 : W m 505 1 1 → False :=
  by
    intro a0
    have u0 := (c753 h ·)
    exact c193 h a0 u0

theorem c761 : W m 501 1 1 → False :=
  by
    intro a0
    have u0 := (c753 h ·)
    exact c424 h a0 u0

theorem c762 : W m 505 2 1 → False :=
  by
    intro a0
    have u0 := (c754 h ·)
    have u1 := (c760 h ·)
    exact c199 h u1 a0 u0

theorem c763 : W m 501 2 1 → False :=
  by
    intro a0
    have u0 := (c754 h ·)
    have u1 := (c761 h ·)
    exact c429 h u1 a0 u0

theorem c764 : E m 0 1 2 → ¬ E m 1 2 3 → ¬ W m 178 2 2 → ¬ W m 210 2 2 → ¬ W m 402 2 2 → ¬ W m 484 2 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c17 h a0 ·)
    have u1 := (c18 h a0 ·)
    have u2 := yes (c449 h a0 ·)
    have u3 := yes (c480 h a0 ·)
    have u4 := yes (c577 h a0 ·)
    have u5 := yes (c312 h · u0 u1)
    have u6 := yes (c316 h u5 a5 a1 ·)
    have u7 := (c453 h u6 a3 u2 ·)
    have u8 := (c486 h u6 a2 u3 ·)
    have u9 := (c581 h u6 a4 u4 ·)
    have u10 := (c450 h · u7)
    have u11 := (c481 h · u8)
    exact c579 h u9 u11 u10

theorem c765 : ¬ W m 497 3 2 → W m 497 1 0 → E m 3 2 3 → W m 505 1 0 → ¬ W m 506 2 1 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c750 h ·)
    have u1 := (c745 h ·)
    have u2 := (c752 h ·)
    have u3 := (c754 h ·)
    have u4 := (c584 h a2 ·)
    have u5 := (c496 h a2 ·)
    have u6 := (c490 h a2 ·)
    have u7 := (c456 h a2 ·)
    have u8 := (c419 h a2 ·)
    have u9 := (c379 h a2 ·)
    have u10 := (c323 h a2 ·)
    have u11 := (c283 h a2 ·)
    have u12 := (c344 h · a0 u2)
    have u13 := (c331 h · u12 a1)
    have u14 := yes (c197 h a3 · u3 u13)
    have u15 := yes (c204 h u14 u0 u1 ·)
    have u16 := (c79 h u15 ·)
    have u17 := (c80 h u15 ·)
    have u18 := (c81 h u15 ·)
    have u19 := (c82 h u15 ·)
    have u20 := (c83 h u15 ·)
    have u21 := (c412 h u15 u8 ·)
    have u22 := (c339 h u15 a0 ·)
    have u23 := (c320 h · u10 u2 u16)
    have u24 := (c378 h · u9 u2 u16 u17 u18 u19 u20)
    have u25 := (c583 h · u4 u2 u16 u17 u18)
    have u26 := (c282 h · u11 u2 u16 u17 u18 u19 u20)
    have u27 := (c455 h · u7 u2 u16 u17 u18 u19 u20)
    have u28 := (c489 h · u6 u2 u16 u17 u18 u19 u20)
    have u29 := (c495 h · u5 u2 u16 u17 u18)
    have u30 := yes (c334 h a1 u22 u3 u13 ·)
    have u31 := (c53 h u30 ·)
    have u32 := (c764 h · u31 u28 u27 u25 u23)
    have u33 := yes (c476 h · u32)
    have u34 := yes (c477 h u33 a4 ·)
    have u35 := (c46 h u34 ·)
    have u36 := (c47 h u34 ·)
    have u37 := (c48 h u34 ·)
    have u38 := (c49 h u34 ·)
    have u39 := (c50 h u34 ·)
    have u40 := (c408 h u34 u21 ·)
    have u41 := (c377 h · u24 u31 u35 u36 u37 u38 u39)
    have u42 := (c281 h · u26 u31 u35 u36 u37 u38 u39)
    have u43 := (c494 h · u29 u31 u35 u36 u37)
    have u44 := (c404 h · u40)
    have u45 := (c376 h · u41)
    have u46 := (c280 h · u42)
    have u47 := (c492 h · u43)
    exact c493 h u43 u47 u45 u44 u46

theorem c766 : ¬ E m 0 1 2 → E m 3 2 3 → ¬ E m 2 1 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c758 h ·)
    have u1 := yes (c742 h ·)
    have u2 := (c752 h ·)
    have u3 := (c496 h a1 ·)
    have u4 := (c419 h a1 ·)
    have u5 := (c379 h a1 ·)
    have u6 := (c283 h a1 ·)
    have u7 := (c478 h · u0 a2)
    have u8 := yes (c476 h · a0)
    have u9 := yes (c729 h · a2 a0 u1)
    have u10 := yes (c477 h u8 u7 ·)
    have u11 := (c79 h u9 ·)
    have u12 := (c80 h u9 ·)
    have u13 := (c81 h u9 ·)
    have u14 := (c82 h u9 ·)
    have u15 := (c83 h u9 ·)
    have u16 := (c412 h u9 u4 ·)
    have u17 := (c45 h u10 ·)
    have u18 := (c46 h u10 ·)
    have u19 := (c47 h u10 ·)
    have u20 := (c48 h u10 ·)
    have u21 := (c49 h u10 ·)
    have u22 := (c50 h u10 ·)
    have u23 := (c408 h u10 u16 ·)
    have u24 := (c378 h · u5 u2 u11 u12 u13 u14 u15)
    have u25 := (c282 h · u6 u2 u11 u12 u13 u14 u15)
    have u26 := (c495 h · u3 u2 u11 u12 u13)
    have u27 := (c377 h · u24 u17 u18 u19 u20 u21 u22)
    have u28 := (c281 h · u25 u17 u18 u19 u20 u21 u22)
    have u29 := (c494 h · u26 u17 u18 u19 u20)
    have u30 := (c404 h · u23)
    have u31 := (c376 h · u27)
    have u32 := (c280 h · u28)
    have u33 := (c492 h · u29)
    exact c493 h u29 u33 u31 u30 u32

theorem c767 : E m 1 2 4 → ¬ E m 1 0 3 → W m 497 3 2 → W m 499 1 0 → E m 0 1 2 → ¬ E m 2 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c757 h ·)
    have u1 := (c754 h ·)
    have u2 := (c749 h ·)
    have u3 := yes (c158 h a4 ·)
    have u4 := yes (c152 h · u0 a5)
    have u5 := (c727 h a4 ·)
    have u6 := (c146 h · u4 u5)
    have u7 := yes (c167 h u3 · u6)
    have u8 := (c328 h a4 ·)
    have u9 := (c40 h · a0)
    have u10 := (c46 h · a0)
    have u11 := (c337 h u8 · u9 u10)
    have u12 := yes (c166 h a3 · u1 u9 a1)
    have u13 := yes (c345 h u11 a2 · a5)
    exact c169 h u13 u2 u12 u7

theorem c768 : ¬ E m 0 0 3 → E m 3 2 3 → ¬ E m 0 0 2 → ¬ E m 2 1 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c758 h ·)
    have u1 := yes (c757 h ·)
    have u2 := (c752 h ·)
    have u3 := yes (c755 h ·)
    have u4 := (c760 h ·)
    have u5 := (c745 h ·)
    have u6 := (c751 h ·)
    have u7 := (c753 h ·)
    have u8 := yes (c152 h · u1 a3)
    have u9 := yes (c766 h · a1 a3)
    have u10 := (c727 h u9 ·)
    have u11 := (c146 h · u8 u10)
    have u12 := (c21 h u9 ·)
    have u13 := (c20 h u9 ·)
    have u14 := (c19 h u9 ·)
    have u15 := (c18 h u9 ·)
    have u16 := (c17 h u9 ·)
    have u17 := (c22 h u9 ·)
    have u18 := yes (c372 h · u16 u15 u14 u13 u12 u17)
    have u19 := yes (c312 h · u16 u15)
    have u20 := yes (c468 h u9 ·)
    have u21 := yes (c421 h u9 ·)
    have u22 := yes (c403 h u9 ·)
    have u23 := (c191 h u9 ·)
    have u24 := (c475 h a1 ·)
    have u25 := (c420 h a1 ·)
    have u26 := (c323 h a1 ·)
    have u27 := yes (c192 h · u7 a2)
    have u28 := (c478 h · u0 a3)
    have u29 := yes (c161 h · u7 a2 a0)
    have u30 := yes (c329 h · u7 a2 a0)
    have u31 := yes (c423 h · u7 a2 a0)
    have u32 := yes (c765 h · u30 a1 u27 u28)
    have u33 := (c349 h a1 u32 ·)
    have u34 := (c346 h · u33)
    have u35 := (c332 h · u34 u30)
    have u36 := (c767 h · u35 u32 u29 u9 a3)
    have u37 := yes (c316 h u19 · u11 u36)
    have u38 := yes (c320 h u37 u26 u2 ·)
    have u39 := (c79 h · u38)
    have u40 := yes (c206 h · u3 u39 a3)
    have u41 := (c196 h · u40 u4 u23)
    have u42 := yes (c200 h u23 u40 · u41)
    have u43 := (c41 h u42 ·)
    have u44 := (c42 h u42 ·)
    have u45 := (c43 h u42 ·)
    have u46 := (c44 h u42 ·)
    have u47 := yes (c427 h u42 · u31 u21)
    have u48 := yes (c373 h u18 · u11 u36 u43 u44 u45 u46)
    have u49 := yes (c432 h u47 u6 u5 u39 ·)
    have u50 := yes (c374 h u38 · u48)
    have u51 := (c413 h u49 u25 ·)
    have u52 := (c471 h u49 u24 ·)
    have u53 := (c375 h · u50)
    have u54 := (c406 h u42 u51 · u22)
    have u55 := (c469 h u42 u52 · u20)
    have u56 := (c309 h · u53)
    have u57 := (c402 h · u54)
    have u58 := (c467 h · u55)
    have u59 := (c303 h u38 u56 ·)
    have u60 := yes (c291 h · u7 a2 a0 u58 u57)
    exact c293 h u42 u59 u60

theorem c769 : E m 2 2 4 → W m 481 1 3 → W m 421 1 3 → W m 421 1 2 → ¬ W m 505 1 2 → ¬ W m 481 3 3 → ¬ W m 421 3 2 → ¬ E m 2 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := yes (c755 h ·)
    have u1 := (c760 h ·)
    have u2 := (c79 h · a0)
    have u3 := (c98 h a0 ·)
    have u4 := yes (c206 h · u0 u2 a7)
    have u5 := (c563 h · a5 u3)
    have u6 := (c196 h · u4 u1 a4)
    have u7 := yes (c200 h a4 u4 · u6)
    have u8 := yes (c556 h a1 u5 ·)
    have u9 := yes (c407 h u7 · a3)
    have u10 := yes (c411 h u8 · a2)
    exact c417 h a0 a6 u9 u10

theorem c770 : E m 3 2 3 → ¬ E m 0 0 2 → ¬ E m 2 1 2 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c757 h ·)
    have u1 := (c752 h ·)
    have u2 := (c759 h ·)
    have u3 := yes (c152 h · u0 a2)
    have u4 := (c106 h a0 ·)
    have u5 := (c323 h a0 ·)
    have u6 := (c419 h a0 ·)
    have u7 := (c420 h a0 ·)
    have u8 := (c565 h a0 ·)
    have u9 := (c439 h · u4)
    have u10 := yes (c766 h · a0 a2)
    have u11 := (c17 h u10 ·)
    have u12 := (c18 h u10 ·)
    have u13 := yes (c143 h u10 ·)
    have u14 := (c191 h u10 ·)
    have u15 := yes (c403 h u10 ·)
    have u16 := (c727 h u10 ·)
    have u17 := yes (c312 h · u11 u12)
    have u18 := (c146 h · u3 u16)
    have u19 := yes (c768 h · a0 a1 a2)
    have u20 := (c26 h u19 ·)
    have u21 := yes (c401 h u19 ·)
    have u22 := yes (c545 h u19 ·)
    have u23 := yes (c436 h · u20)
    have u24 := (c769 h · u22 u21 u15 u14 u8 u6 a2)
    have u25 := (c320 h · u5 u1 u24)
    have u26 := yes (c316 h u17 u25 u18 ·)
    have u27 := (c46 h · u26)
    have u28 := (c64 h u26 ·)
    have u29 := yes (c410 h u26 · u15)
    have u30 := yes (c437 h u23 · u28)
    have u31 := yes (c556 h u22 · u28)
    have u32 := yes (c438 h u30 u9 ·)
    have u33 := (c559 h · u8 u31)
    have u34 := (c418 h u32 u7 · u29)
    have u35 := (c151 h · u2 a2 u33)
    have u36 := (c409 h · u34 u21)
    exact c147 h u13 u35 u27 u36

theorem c771 : E m 0 1 2 → ¬ W m 498 2 2 → W m 502 2 2 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c586 h a0 ·)
    have u1 := (c727 h a0 ·)
    have u2 := yes (c594 h u0 a1 ·)
    exact c146 h u2 a2 u1

theorem c772 : ¬ E m 3 2 3 → ¬ E m 2 1 2 → False :=
  by
    intro a0 a1
    have u0 := yes (c757 h ·)
    have u1 := (c758 h ·)
    have u2 := (c752 h ·)
    have u3 := (c478 h · u1 a1)
    have u4 := yes (c152 h · u0 a1)
    have u5 := (c464 h · a0)
    have u6 := (c604 h · a0)
    have u7 := (c462 h · u5 u2)
    have u8 := (c601 h · u6 u2)
    have u9 := (c771 h · u8 u4)
    have u10 := yes (c476 h · u9)
    have u11 := yes (c477 h u10 u3 ·)
    have u12 := (c45 h u11 ·)
    have u13 := (c591 h u11 u8 ·)
    have u14 := (c460 h · u7 u12)
    have u15 := yes (c588 h u13 u9 ·)
    have u16 := yes (c458 h u14 ·)
    exact c27 h u15 u16

theorem c773 : E m 3 2 3 → ¬ E m 2 1 2 → False :=
  by
    intro a0 a1
    have u0 := yes (c766 h · a0 a1)
    have u1 := yes (c770 h a0 · a1)
    exact c14 h u1 u0

theorem c774 : ¬ E m 2 1 2 → False :=
  by
    intro a0
    have u0 := yes (c772 h · a0)
    exact c773 h u0 a0

theorem c775 : E m 2 1 3 → False :=
  by
    intro a0
    have u0 := yes (c774 h ·)
    exact c76 h u0 a0

theorem c776 : E m 2 0 2 → False :=
  by
    intro a0
    have u0 := yes (c774 h ·)
    exact c77 h a0 u0

theorem c777 : E m 2 2 4 → False :=
  by
    intro a0
    have u0 := yes (c774 h ·)
    exact c85 h u0 a0

theorem c778 : ¬ W m 505 2 2 → False :=
  by
    intro a0
    have u0 := yes (c774 h ·)
    have u1 := yes (c755 h ·)
    have u2 := (c762 h ·)
    exact c203 h u0 u1 u2 a0

theorem c779 : ¬ W m 501 2 2 → False :=
  by
    intro a0
    have u0 := yes (c774 h ·)
    have u1 := (c763 h ·)
    have u2 := yes (c756 h ·)
    exact c431 h u0 u2 u1 a0

theorem c780 : W m 505 2 0 → False :=
  by
    intro a0
    have u0 := (c776 h ·)
    have u1 := (c745 h ·)
    have u2 := (c750 h ·)
    exact c204 h a0 u2 u1 u0

theorem c781 : E m 0 1 2 → False :=
  by
    intro a0
    have u0 := (c760 h ·)
    have u1 := yes (c778 h ·)
    have u2 := yes (c774 h ·)
    have u3 := (c191 h a0 ·)
    have u4 := yes (c403 h a0 ·)
    have u5 := yes (c586 h a0 ·)
    have u6 := (c196 h · u1 u0 u3)
    have u7 := yes (c200 h u3 u1 · u6)
    have u8 := (c39 h u7 ·)
    have u9 := yes (c407 h u7 · u4)
    have u10 := yes (c594 h u5 · u8)
    have u11 := yes (c415 h u2 · u9)
    have u12 := yes (c598 h u2 · u10)
    have u13 := (c419 h · u11)
    exact c604 h u12 u13

theorem c782 : W m 498 1 2 → False :=
  by
    intro a0
    have u0 := (c781 h ·)
    exact c589 h a0 u0

theorem c783 : ¬ E m 0 0 2 → ¬ E m 3 2 3 → False :=
  by
    intro a0 a1
    have u0 := yes (c774 h ·)
    have u1 := (c752 h ·)
    have u2 := (c780 h ·)
    have u3 := (c754 h ·)
    have u4 := (c753 h ·)
    have u5 := (c464 h · a1)
    have u6 := (c462 h · u5 u1)
    have u7 := (c350 h · a1)
    have u8 := (c342 h u0 u7 ·)
    have u9 := yes (c192 h · u4 a0)
    have u10 := yes (c197 h u9 u2 u3 ·)
    have u11 := (c39 h u10 ·)
    have u12 := (c331 h u10 u8 ·)
    have u13 := (c460 h · u6 u11)
    have u14 := yes (c329 h u12 u4 a0 ·)
    have u15 := yes (c458 h u13 ·)
    exact c25 h u14 u15

theorem c784 : ¬ E m 3 2 3 → False :=
  by
    intro a0
    have u0 := (c748 h ·)
    have u1 := yes (c774 h ·)
    have u2 := (c752 h ·)
    have u3 := (c775 h ·)
    have u4 := (c782 h ·)
    have u5 := yes (c779 h ·)
    have u6 := (c350 h · a0)
    have u7 := yes (c605 h · u0 a0)
    have u8 := (c342 h u1 u6 ·)
    have u9 := yes (c602 h · u7 u3 u2)
    have u10 := yes (c783 h · a0)
    have u11 := (c15 h u10 ·)
    have u12 := yes (c327 h u10 ·)
    have u13 := yes (c336 h u12 u8 ·)
    have u14 := yes (c592 h u13 u9 u4 ·)
    have u15 := yes (c428 h u13 u5 ·)
    have u16 := yes (c590 h u14 · u11)
    exact c422 h u16 u15

theorem c785 : W m 297 3 2 → False :=
  by
    intro a0
    have u0 := yes (c784 h ·)
    exact c257 h u0 a0

theorem c786 : W m 449 3 2 → False :=
  by
    intro a0
    have u0 := yes (c784 h ·)
    exact c306 h u0 a0

theorem c787 : W m 484 3 2 → False :=
  by
    intro a0
    have u0 := yes (c784 h ·)
    exact c323 h u0 a0

theorem c788 : W m 273 3 2 → False :=
  by
    intro a0
    have u0 := yes (c784 h ·)
    exact c370 h u0 a0

theorem c789 : W m 313 3 2 → False :=
  by
    intro a0
    have u0 := yes (c784 h ·)
    exact c399 h u0 a0

theorem c790 : W m 465 3 2 → False :=
  by
    intro a0
    have u0 := yes (c784 h ·)
    exact c575 h u0 a0

theorem c791 : W m 297 2 2 → False :=
  by
    intro a0
    have u0 := (c785 h ·)
    have u1 := yes (c774 h ·)
    exact c250 h u1 u0 a0

theorem c792 : W m 449 2 2 → False :=
  by
    intro a0
    have u0 := (c786 h ·)
    have u1 := yes (c774 h ·)
    exact c299 h u1 u0 a0

theorem c793 : W m 484 2 2 → False :=
  by
    intro a0
    have u0 := (c787 h ·)
    have u1 := (c752 h ·)
    have u2 := (c777 h ·)
    exact c320 h a0 u0 u1 u2

theorem c794 : W m 273 2 2 → False :=
  by
    intro a0
    have u0 := (c788 h ·)
    have u1 := yes (c774 h ·)
    exact c367 h u1 u0 a0

theorem c795 : W m 313 2 2 → False :=
  by
    intro a0
    have u0 := (c789 h ·)
    have u1 := yes (c774 h ·)
    exact c396 h u1 u0 a0

theorem c796 : W m 465 2 2 → False :=
  by
    intro a0
    have u0 := (c790 h ·)
    have u1 := yes (c774 h ·)
    exact c573 h u1 u0 a0

theorem c797 : W m 501 1 3 → E m 0 0 2 → False :=
  by
    intro a0 a1
    have u0 := (c15 h a1 ·)
    have u1 := (c2 h a1 ·)
    have u2 := (c422 h · a0)
    exact c426 h a0 u1 u2 u0

theorem c798 : E m 0 0 2 → False :=
  by
    intro a0
    have u0 := yes (c779 h ·)
    have u1 := (c793 h ·)
    have u2 := (c795 h ·)
    have u3 := (c796 h ·)
    have u4 := (c15 h a0 ·)
    have u5 := (c16 h a0 ·)
    have u6 := yes (c387 h a0 ·)
    have u7 := yes (c568 h a0 ·)
    have u8 := yes (c312 h · u4 u5)
    have u9 := (c797 h · a0)
    have u10 := (c428 h · u0 u9)
    have u11 := yes (c316 h u8 u1 u10 ·)
    have u12 := (c394 h u11 u2 u6 ·)
    have u13 := (c572 h u11 u3 u7 ·)
    have u14 := (c391 h · u12)
    exact c570 h u13 u14

theorem c799 : ¬ W m 505 1 0 → False :=
  by
    intro a0
    have u0 := (c798 h ·)
    have u1 := (c753 h ·)
    exact c192 h a0 u1 u0

theorem c800 : ¬ E m 1 0 2 → False :=
  by
    intro a0
    have u0 := yes (c799 h ·)
    have u1 := (c754 h ·)
    have u2 := (c780 h ·)
    exact c197 h u0 u2 u1 a0

theorem c801 : W m 297 1 0 → False :=
  by
    intro a0
    have u0 := yes (c800 h ·)
    have u1 := (c791 h ·)
    exact c238 h u0 u1 a0

theorem c802 : W m 449 1 0 → False :=
  by
    intro a0
    have u0 := yes (c800 h ·)
    have u1 := (c792 h ·)
    exact c293 h u0 u1 a0

theorem c803 : W m 273 1 0 → False :=
  by
    intro a0
    have u0 := yes (c800 h ·)
    have u1 := (c794 h ·)
    exact c365 h u0 u1 a0

theorem c804 : E m 0 0 3 → False :=
  by
    intro a0
    have u0 := (c801 h ·)
    exact c227 h a0 u0

theorem c805 : E m 0 0 5 → False :=
  by
    intro a0
    have u0 := (c801 h ·)
    exact c228 h a0 u0

theorem c806 : ¬ E m 0 0 4 → False :=
  by
    intro a0
    have u0 := (c802 h ·)
    have u1 := (c753 h ·)
    have u2 := (c798 h ·)
    have u3 := (c804 h ·)
    have u4 := (c805 h ·)
    exact c291 h u0 u1 u2 u3 a0 u4

theorem c807 : False :=
  by
    have u0 := yes (c806 h ·)
    have u1 := (c803 h ·)
    exact c363 h u0 u1

end DepthNineCase10

theorem Bounds.d9_prefix_10 : Bounds.d9_prefix_10.Statement := fun _ => DepthNineCase10.c807
