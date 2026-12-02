import Bounds.DepthNineStatements
open NinePrefix
namespace DepthNineCase09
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

private theorem finalYes {m : Layers} (h : (CompletesAt 9) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 9 x = r) (hi : i < 9) (one : outputOne x i) : W m r 4 i := by
  subst r
  exact (h x hx i hi).mpr one

private theorem finalNo {m : Layers} (h : (CompletesAt 9) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 9 x = r) (hi : i < 9) (zero : ¬ outputOne x i) : ¬ W m r 4 i := by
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
private theorem f0 (h : (CompletesAt 9) m) : ¬ W m 428 4 3 :=
  finalNo h (x := 110) (by decide) (by decide) (by decide) (by decide)

private theorem f1 (h : (CompletesAt 9) m) : W m 499 4 2 :=
  finalYes h (x := 415) (by decide) (by decide) (by decide) (by decide)

private theorem f2 (h : (CompletesAt 9) m) : ¬ W m 499 4 1 :=
  finalNo h (x := 415) (by decide) (by decide) (by decide) (by decide)

private theorem f3 (h : (CompletesAt 9) m) : ¬ W m 505 4 1 :=
  finalNo h (x := 319) (by decide) (by decide) (by decide) (by decide)

private theorem f4 (h : (CompletesAt 9) m) : ¬ W m 505 4 0 :=
  finalNo h (x := 319) (by decide) (by decide) (by decide) (by decide)

private theorem f5 (h : (CompletesAt 9) m) : W m 505 4 2 :=
  finalYes h (x := 319) (by decide) (by decide) (by decide) (by decide)

private theorem f6 (h : (CompletesAt 9) m) : W m 507 4 1 :=
  finalYes h (x := 447) (by decide) (by decide) (by decide) (by decide)

private theorem f7 (h : (CompletesAt 9) m) : ¬ W m 357 4 3 :=
  finalNo h (x := 333) (by decide) (by decide) (by decide) (by decide)

private theorem f8 (h : (CompletesAt 9) m) : ¬ W m 449 4 4 :=
  finalNo h (x := 263) (by decide) (by decide) (by decide) (by decide)

private theorem f9 (h : (CompletesAt 9) m) : W m 503 4 1 :=
  finalYes h (x := 479) (by decide) (by decide) (by decide) (by decide)

private theorem f10 (h : (CompletesAt 9) m) : ¬ W m 485 4 2 :=
  finalNo h (x := 335) (by decide) (by decide) (by decide) (by decide)

private theorem f11 (h : (CompletesAt 9) m) : W m 492 4 3 :=
  finalYes h (x := 111) (by decide) (by decide) (by decide) (by decide)

private theorem f12 (h : (CompletesAt 9) m) : ¬ W m 492 4 2 :=
  finalNo h (x := 111) (by decide) (by decide) (by decide) (by decide)

private theorem f13 (h : (CompletesAt 9) m) : ¬ W m 498 4 2 :=
  finalNo h (x := 159) (by decide) (by decide) (by decide) (by decide)

private theorem f14 (h : (CompletesAt 9) m) : W m 498 4 3 :=
  finalYes h (x := 159) (by decide) (by decide) (by decide) (by decide)

private theorem f15 (h : (CompletesAt 9) m) : ¬ W m 337 4 3 :=
  finalNo h (x := 277) (by decide) (by decide) (by decide) (by decide)

private theorem f16 (h : (CompletesAt 9) m) : ¬ W m 337 4 4 :=
  finalNo h (x := 277) (by decide) (by decide) (by decide) (by decide)

private theorem f17 (h : (CompletesAt 9) m) : ¬ W m 481 4 3 :=
  finalNo h (x := 271) (by decide) (by decide) (by decide) (by decide)

private theorem f18 (h : (CompletesAt 9) m) : W m 502 4 2 :=
  finalYes h (x := 223) (by decide) (by decide) (by decide) (by decide)

private theorem f19 (h : (CompletesAt 9) m) : ¬ W m 502 4 1 :=
  finalNo h (x := 223) (by decide) (by decide) (by decide) (by decide)

private theorem f20 (h : (CompletesAt 9) m) : ¬ W m 305 4 3 :=
  finalNo h (x := 281) (by decide) (by decide) (by decide) (by decide)

private theorem f21 (h : (CompletesAt 9) m) : ¬ W m 385 4 5 :=
  finalNo h (x := 259) (by decide) (by decide) (by decide) (by decide)

private theorem f22 (h : (CompletesAt 9) m) : ¬ W m 385 4 4 :=
  finalNo h (x := 259) (by decide) (by decide) (by decide) (by decide)

private theorem f23 (h : (CompletesAt 9) m) : ¬ W m 146 4 4 :=
  finalNo h (x := 146) (by decide) (by decide) (by decide) (by decide)

private theorem f24 (h : (CompletesAt 9) m) : ¬ W m 146 4 3 :=
  finalNo h (x := 146) (by decide) (by decide) (by decide) (by decide)

private theorem f25 (h : (CompletesAt 9) m) : ¬ W m 146 4 5 :=
  finalNo h (x := 146) (by decide) (by decide) (by decide) (by decide)

private theorem f26 (h : (CompletesAt 9) m) : ¬ W m 501 4 1 :=
  finalNo h (x := 351) (by decide) (by decide) (by decide) (by decide)

private theorem f27 (h : (CompletesAt 9) m) : W m 501 4 2 :=
  finalYes h (x := 351) (by decide) (by decide) (by decide) (by decide)

private theorem f28 (h : (CompletesAt 9) m) : ¬ W m 186 4 2 :=
  finalNo h (x := 186) (by decide) (by decide) (by decide) (by decide)

private theorem f29 (h : (CompletesAt 9) m) : ¬ W m 186 4 3 :=
  finalNo h (x := 186) (by decide) (by decide) (by decide) (by decide)

private theorem f30 (h : (CompletesAt 9) m) : ¬ W m 466 4 3 :=
  finalNo h (x := 151) (by decide) (by decide) (by decide) (by decide)

private theorem f31 (h : (CompletesAt 9) m) : ¬ W m 467 4 2 :=
  finalNo h (x := 407) (by decide) (by decide) (by decide) (by decide)

private theorem f32 (h : (CompletesAt 9) m) : W m 467 4 3 :=
  finalYes h (x := 407) (by decide) (by decide) (by decide) (by decide)

private theorem f33 (h : (CompletesAt 9) m) : ¬ W m 373 4 2 :=
  finalNo h (x := 349) (by decide) (by decide) (by decide) (by decide)

private theorem f34 (h : (CompletesAt 9) m) : ¬ W m 506 4 1 :=
  finalNo h (x := 191) (by decide) (by decide) (by decide) (by decide)

private theorem f35 (h : (CompletesAt 9) m) : ¬ W m 420 4 4 :=
  finalNo h (x := 78) (by decide) (by decide) (by decide) (by decide)

private theorem f36 (h : (CompletesAt 9) m) : ¬ W m 484 4 3 :=
  finalNo h (x := 79) (by decide) (by decide) (by decide) (by decide)

private theorem f37 (h : (CompletesAt 9) m) : W m 484 4 4 :=
  finalYes h (x := 79) (by decide) (by decide) (by decide) (by decide)

private theorem f38 (h : (CompletesAt 9) m) : W m 493 4 2 :=
  finalYes h (x := 367) (by decide) (by decide) (by decide) (by decide)

private theorem f39 (h : (CompletesAt 9) m) : ¬ W m 493 4 1 :=
  finalNo h (x := 367) (by decide) (by decide) (by decide) (by decide)

private theorem f40 (h : (CompletesAt 9) m) : ¬ W m 500 4 2 :=
  finalNo h (x := 95) (by decide) (by decide) (by decide) (by decide)

private theorem f41 (h : (CompletesAt 9) m) : ¬ W m 489 4 2 :=
  finalNo h (x := 303) (by decide) (by decide) (by decide) (by decide)

private theorem f42 (h : (CompletesAt 9) m) : W m 489 4 3 :=
  finalYes h (x := 303) (by decide) (by decide) (by decide) (by decide)

private theorem f43 (h : (CompletesAt 9) m) : ¬ W m 356 4 4 :=
  finalNo h (x := 77) (by decide) (by decide) (by decide) (by decide)

private theorem f44 (h : (CompletesAt 9) m) : W m 435 4 3 :=
  finalYes h (x := 411) (by decide) (by decide) (by decide) (by decide)

private theorem f45 (h : (CompletesAt 9) m) : ¬ W m 308 4 4 :=
  finalNo h (x := 92) (by decide) (by decide) (by decide) (by decide)

private theorem f46 (h : (CompletesAt 9) m) : ¬ W m 403 4 3 :=
  finalNo h (x := 403) (by decide) (by decide) (by decide) (by decide)

private theorem f47 (h : (CompletesAt 9) m) : ¬ W m 257 4 6 :=
  finalNo h (x := 257) (by decide) (by decide) (by decide) (by decide)

private theorem f48 (h : (CompletesAt 9) m) : ¬ W m 444 4 2 :=
  finalNo h (x := 126) (by decide) (by decide) (by decide) (by decide)

private theorem f49 (h : (CompletesAt 9) m) : ¬ W m 425 4 3 :=
  finalNo h (x := 299) (by decide) (by decide) (by decide) (by decide)

private theorem f50 (h : (CompletesAt 9) m) : ¬ W m 438 4 2 :=
  finalNo h (x := 222) (by decide) (by decide) (by decide) (by decide)

private theorem f51 (h : (CompletesAt 9) m) : ¬ W m 178 4 4 :=
  finalNo h (x := 154) (by decide) (by decide) (by decide) (by decide)

private theorem f52 (h : (CompletesAt 9) m) : ¬ W m 497 4 1 :=
  finalNo h (x := 287) (by decide) (by decide) (by decide) (by decide)

private theorem f53 (h : (CompletesAt 9) m) : ¬ W m 497 4 2 :=
  finalNo h (x := 287) (by decide) (by decide) (by decide) (by decide)

private theorem f54 (h : (CompletesAt 9) m) : W m 497 4 3 :=
  finalYes h (x := 287) (by decide) (by decide) (by decide) (by decide)

private theorem f55 (h : (CompletesAt 9) m) : ¬ W m 488 4 3 :=
  finalNo h (x := 47) (by decide) (by decide) (by decide) (by decide)

private theorem f56 (h : (CompletesAt 9) m) : ¬ W m 401 4 4 :=
  finalNo h (x := 275) (by decide) (by decide) (by decide) (by decide)

private theorem b0 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 6) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) (a6 : ¬ E m t 2 6) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  have h6 : m.partner t 2 ≠ 6 := fun v => a6 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b1 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 6) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b2 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 3) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) (a3 : ¬ E m t 0 3) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  have h3 : m.partner t 0 ≠ 3 := fun v => a3 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b3 {t : Nat} (lim : 0 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a0 : ¬ E m t 0 2) (a1 : ¬ E m t 1 2) : False := by
  have h0 : m.partner t 2 ≠ 0 := fun v => a0 ((show E m t 2 0 from (edge m (by decide : 2 < 9)).mpr v))
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b4 {t : Nat} (lim : 0 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a0 : ¬ E m t 0 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h0 : m.partner t 3 ≠ 0 := fun v => a0 ((show E m t 3 0 from (edge m (by decide : 3 < 9)).mpr v))
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b5 {t : Nat} (lim : 0 ≤ m.partner t 0 ∧ m.partner t 0 < 0) : False := by
  omega

private theorem b6 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 3) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b7 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 2) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b8 {t : Nat} (lim : 0 ≤ m.partner t 1 ∧ m.partner t 1 < 1) (a0 : ¬ E m t 0 1) : False := by
  have h0 : m.partner t 1 ≠ 0 := fun v => a0 ((show E m t 1 0 from (edge m (by decide : 1 < 9)).mpr v))
  omega

private theorem b9 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 2) (a2 : ¬ E m t 1 2) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b10 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 5) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b11 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 5) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b12 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 5) (a5 : ¬ E m t 4 5) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b13 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 4) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) (a3 : ¬ E m t 0 3) (a4 : ¬ E m t 0 4) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  have h3 : m.partner t 0 ≠ 3 := fun v => a3 ((edge m (by decide : 0 < 9)).mpr v)
  have h4 : m.partner t 0 ≠ 4 := fun v => a4 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b14 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 4) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b15 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 4) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b16 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 4) (a4 : ¬ E m t 3 4) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b17 {t : Nat} (lim : 2 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b18 {t : Nat} (lim : 2 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a2 : ¬ E m t 2 3) : False := by
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b19 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 3) (a3 : ¬ E m t 2 3) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b20 {t : Nat} (lim : 1 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a1 : ¬ E m t 1 2) : False := by
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b21 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 3) : False := by
  omega

private theorem b22 {t : Nat} (lim : 1 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b23 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 7) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b24 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 6) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b25 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 6) (a6 : ¬ E m t 5 6) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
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

private theorem b27 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 8) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) (a7 : ¬ E m t 3 7) (a8 : ¬ E m t 3 8) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  have h7 : m.partner t 3 ≠ 7 := fun v => a7 ((edge m (by decide : 3 < 9)).mpr v)
  have h8 : m.partner t 3 ≠ 8 := fun v => a8 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b28 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 8) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) (a8 : ¬ E m t 4 8) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  have h8 : m.partner t 4 ≠ 8 := fun v => a8 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b29 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 8) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) (a6 : ¬ E m t 2 6) (a7 : ¬ E m t 2 7) (a8 : ¬ E m t 2 8) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  have h6 : m.partner t 2 ≠ 6 := fun v => a6 ((edge m (by decide : 2 < 9)).mpr v)
  have h7 : m.partner t 2 ≠ 7 := fun v => a7 ((edge m (by decide : 2 < 9)).mpr v)
  have h8 : m.partner t 2 ≠ 8 := fun v => a8 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b30 {t : Nat} (lim : 0 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a0 : ¬ E m t 0 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h0 : m.partner t 4 ≠ 0 := fun v => a0 ((show E m t 4 0 from (edge m (by decide : 4 < 9)).mpr v))
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b31 {t : Nat} (lim : 2 ≤ m.partner t 2 ∧ m.partner t 2 < 2) : False := by
  omega

private theorem b32 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 7) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) (a6 : ¬ E m t 2 6) (a7 : ¬ E m t 2 7) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  have h6 : m.partner t 2 ≠ 6 := fun v => a6 ((edge m (by decide : 2 < 9)).mpr v)
  have h7 : m.partner t 2 ≠ 7 := fun v => a7 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b33 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 7) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) (a7 : ¬ E m t 3 7) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  have h7 : m.partner t 3 ≠ 7 := fun v => a7 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b34 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 6) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) (a3 : ¬ E m t 0 3) (a4 : ¬ E m t 0 4) (a5 : ¬ E m t 0 5) (a6 : ¬ E m t 0 6) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  have h3 : m.partner t 0 ≠ 3 := fun v => a3 ((edge m (by decide : 0 < 9)).mpr v)
  have h4 : m.partner t 0 ≠ 4 := fun v => a4 ((edge m (by decide : 0 < 9)).mpr v)
  have h5 : m.partner t 0 ≠ 5 := fun v => a5 ((edge m (by decide : 0 < 9)).mpr v)
  have h6 : m.partner t 0 ≠ 6 := fun v => a6 ((edge m (by decide : 0 < 9)).mpr v)
  omega

variable (h : (CompletesAt 9) m)
include h

theorem c0 : E m 0 0 1 → E m 0 0 2 → False :=
  fun a0 a1 => X 0 1 2 0 lt09 (by decide) a0 a1

theorem c1 : E m 0 0 3 → E m 0 0 4 → False :=
  fun a0 a1 => X 0 3 4 0 lt09 (by decide) a0 a1

theorem c2 : E m 0 0 1 → E m 0 1 2 → False :=
  fun a0 a1 => X 1 0 2 0 lt19 (by decide) a0 a1

theorem c3 : E m 0 0 1 → E m 0 1 3 → False :=
  fun a0 a1 => X 1 0 3 0 lt19 (by decide) a0 a1

theorem c4 : E m 0 0 1 → E m 0 1 4 → False :=
  fun a0 a1 => X 1 0 4 0 lt19 (by decide) a0 a1

theorem c5 : E m 0 0 1 → E m 0 1 5 → False :=
  fun a0 a1 => X 1 0 5 0 lt19 (by decide) a0 a1

theorem c6 : E m 0 0 1 → E m 0 1 6 → False :=
  fun a0 a1 => X 1 0 6 0 lt19 (by decide) a0 a1

theorem c7 : E m 0 0 1 → E m 0 1 7 → False :=
  fun a0 a1 => X 1 0 7 0 lt19 (by decide) a0 a1

theorem c8 : E m 0 0 1 → E m 0 1 8 → False :=
  fun a0 a1 => X 1 0 8 0 lt19 (by decide) a0 a1

theorem c9 : E m 0 1 2 → E m 0 1 3 → False :=
  fun a0 a1 => X 1 2 3 0 lt19 (by decide) a0 a1

theorem c10 : E m 0 1 2 → E m 0 1 4 → False :=
  fun a0 a1 => X 1 2 4 0 lt19 (by decide) a0 a1

theorem c11 : E m 0 0 2 → E m 0 1 2 → False :=
  fun a0 a1 => X 2 0 1 0 lt29 (by decide) a0 a1

theorem c12 : E m 0 0 2 → E m 0 2 3 → False :=
  fun a0 a1 => X 2 0 3 0 lt29 (by decide) a0 a1

theorem c13 : E m 0 0 2 → E m 0 2 4 → False :=
  fun a0 a1 => X 2 0 4 0 lt29 (by decide) a0 a1

theorem c14 : E m 0 0 2 → E m 0 2 5 → False :=
  fun a0 a1 => X 2 0 5 0 lt29 (by decide) a0 a1

theorem c15 : E m 0 0 2 → E m 0 2 6 → False :=
  fun a0 a1 => X 2 0 6 0 lt29 (by decide) a0 a1

theorem c16 : E m 0 0 2 → E m 0 2 7 → False :=
  fun a0 a1 => X 2 0 7 0 lt29 (by decide) a0 a1

theorem c17 : E m 0 1 2 → E m 0 2 3 → False :=
  fun a0 a1 => X 2 1 3 0 lt29 (by decide) a0 a1

theorem c18 : E m 0 1 2 → E m 0 2 4 → False :=
  fun a0 a1 => X 2 1 4 0 lt29 (by decide) a0 a1

theorem c19 : E m 0 2 3 → E m 0 2 4 → False :=
  fun a0 a1 => X 2 3 4 0 lt29 (by decide) a0 a1

theorem c20 : E m 0 0 3 → E m 0 1 3 → False :=
  fun a0 a1 => X 3 0 1 0 lt39 (by decide) a0 a1

theorem c21 : E m 0 0 3 → E m 0 2 3 → False :=
  fun a0 a1 => X 3 0 2 0 lt39 (by decide) a0 a1

theorem c22 : E m 0 0 3 → E m 0 3 4 → False :=
  fun a0 a1 => X 3 0 4 0 lt39 (by decide) a0 a1

theorem c23 : E m 0 0 3 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 0 5 0 lt39 (by decide) a0 a1

theorem c24 : E m 0 0 3 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 0 6 0 lt39 (by decide) a0 a1

theorem c25 : E m 0 0 3 → E m 0 3 7 → False :=
  fun a0 a1 => X 3 0 7 0 lt39 (by decide) a0 a1

theorem c26 : E m 0 0 3 → E m 0 3 8 → False :=
  fun a0 a1 => X 3 0 8 0 lt39 (by decide) a0 a1

theorem c27 : E m 0 1 3 → E m 0 2 3 → False :=
  fun a0 a1 => X 3 1 2 0 lt39 (by decide) a0 a1

theorem c28 : E m 0 1 3 → E m 0 3 4 → False :=
  fun a0 a1 => X 3 1 4 0 lt39 (by decide) a0 a1

theorem c29 : E m 0 2 3 → E m 0 3 4 → False :=
  fun a0 a1 => X 3 2 4 0 lt39 (by decide) a0 a1

theorem c30 : E m 0 0 4 → E m 0 2 4 → False :=
  fun a0 a1 => X 4 0 2 0 lt49 (by decide) a0 a1

theorem c31 : E m 0 0 4 → E m 0 3 4 → False :=
  fun a0 a1 => X 4 0 3 0 lt49 (by decide) a0 a1

theorem c32 : E m 0 2 4 → E m 0 3 4 → False :=
  fun a0 a1 => X 4 2 3 0 lt49 (by decide) a0 a1

theorem c33 : E m 1 0 1 → E m 1 0 3 → False :=
  fun a0 a1 => X 0 1 3 1 lt09 (by decide) a0 a1

theorem c34 : E m 1 0 2 → E m 1 0 3 → False :=
  fun a0 a1 => X 0 2 3 1 lt09 (by decide) a0 a1

theorem c35 : E m 1 0 1 → E m 1 1 2 → False :=
  fun a0 a1 => X 1 0 2 1 lt19 (by decide) a0 a1

theorem c36 : E m 1 0 1 → E m 1 1 3 → False :=
  fun a0 a1 => X 1 0 3 1 lt19 (by decide) a0 a1

theorem c37 : E m 1 0 1 → E m 1 1 4 → False :=
  fun a0 a1 => X 1 0 4 1 lt19 (by decide) a0 a1

theorem c38 : E m 1 0 1 → E m 1 1 5 → False :=
  fun a0 a1 => X 1 0 5 1 lt19 (by decide) a0 a1

theorem c39 : E m 1 0 1 → E m 1 1 6 → False :=
  fun a0 a1 => X 1 0 6 1 lt19 (by decide) a0 a1

theorem c40 : E m 1 0 1 → E m 1 1 7 → False :=
  fun a0 a1 => X 1 0 7 1 lt19 (by decide) a0 a1

theorem c41 : E m 1 0 1 → E m 1 1 8 → False :=
  fun a0 a1 => X 1 0 8 1 lt19 (by decide) a0 a1

theorem c42 : E m 1 1 2 → E m 1 1 3 → False :=
  fun a0 a1 => X 1 2 3 1 lt19 (by decide) a0 a1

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

theorem c54 : E m 1 2 3 → E m 1 2 4 → False :=
  fun a0 a1 => X 2 3 4 1 lt29 (by decide) a0 a1

theorem c55 : E m 1 0 3 → E m 1 1 3 → False :=
  fun a0 a1 => X 3 0 1 1 lt39 (by decide) a0 a1

theorem c56 : E m 1 0 3 → E m 1 2 3 → False :=
  fun a0 a1 => X 3 0 2 1 lt39 (by decide) a0 a1

theorem c57 : E m 1 0 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 0 4 1 lt39 (by decide) a0 a1

theorem c58 : E m 1 0 3 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 0 5 1 lt39 (by decide) a0 a1

theorem c59 : E m 1 0 3 → E m 1 3 6 → False :=
  fun a0 a1 => X 3 0 6 1 lt39 (by decide) a0 a1

theorem c60 : E m 1 0 3 → E m 1 3 7 → False :=
  fun a0 a1 => X 3 0 7 1 lt39 (by decide) a0 a1

theorem c61 : E m 1 0 3 → E m 1 3 8 → False :=
  fun a0 a1 => X 3 0 8 1 lt39 (by decide) a0 a1

theorem c62 : E m 1 1 3 → E m 1 2 3 → False :=
  fun a0 a1 => X 3 1 2 1 lt39 (by decide) a0 a1

theorem c63 : E m 1 1 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 1 4 1 lt39 (by decide) a0 a1

theorem c64 : E m 1 1 3 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 1 5 1 lt39 (by decide) a0 a1

theorem c65 : E m 1 1 3 → E m 1 3 6 → False :=
  fun a0 a1 => X 3 1 6 1 lt39 (by decide) a0 a1

theorem c66 : E m 1 2 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 2 4 1 lt39 (by decide) a0 a1

theorem c67 : E m 1 0 4 → E m 1 3 4 → False :=
  fun a0 a1 => X 4 0 3 1 lt49 (by decide) a0 a1

theorem c68 : E m 1 1 4 → E m 1 3 4 → False :=
  fun a0 a1 => X 4 1 3 1 lt49 (by decide) a0 a1

theorem c69 : E m 1 2 4 → E m 1 3 4 → False :=
  fun a0 a1 => X 4 2 3 1 lt49 (by decide) a0 a1

theorem c70 : E m 2 0 1 → E m 2 0 3 → False :=
  fun a0 a1 => X 0 1 3 2 lt09 (by decide) a0 a1

theorem c71 : E m 2 0 2 → E m 2 0 3 → False :=
  fun a0 a1 => X 0 2 3 2 lt09 (by decide) a0 a1

theorem c72 : E m 2 0 2 → E m 2 0 4 → False :=
  fun a0 a1 => X 0 2 4 2 lt09 (by decide) a0 a1

theorem c73 : E m 2 0 1 → E m 2 1 2 → False :=
  fun a0 a1 => X 1 0 2 2 lt19 (by decide) a0 a1

theorem c74 : E m 2 0 1 → E m 2 1 3 → False :=
  fun a0 a1 => X 1 0 3 2 lt19 (by decide) a0 a1

theorem c75 : E m 2 1 2 → E m 2 1 3 → False :=
  fun a0 a1 => X 1 2 3 2 lt19 (by decide) a0 a1

theorem c76 : E m 2 1 3 → E m 2 1 4 → False :=
  fun a0 a1 => X 1 3 4 2 lt19 (by decide) a0 a1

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

theorem c99 : E m 2 2 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 2 4 2 lt39 (by decide) a0 a1

theorem c100 : E m 2 0 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 0 5 2 lt49 (by decide) a0 a1

theorem c101 : E m 2 0 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 0 6 2 lt49 (by decide) a0 a1

theorem c102 : E m 2 0 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 0 7 2 lt49 (by decide) a0 a1

theorem c103 : E m 2 0 4 → E m 2 4 8 → False :=
  fun a0 a1 => X 4 0 8 2 lt49 (by decide) a0 a1

theorem c104 : E m 2 1 4 → E m 2 2 4 → False :=
  fun a0 a1 => X 4 1 2 2 lt49 (by decide) a0 a1

theorem c105 : E m 2 1 4 → E m 2 3 4 → False :=
  fun a0 a1 => X 4 1 3 2 lt49 (by decide) a0 a1

theorem c106 : E m 2 2 4 → E m 2 3 4 → False :=
  fun a0 a1 => X 4 2 3 2 lt49 (by decide) a0 a1

theorem c107 : E m 3 0 1 → E m 3 0 2 → False :=
  fun a0 a1 => X 0 1 2 3 lt09 (by decide) a0 a1

theorem c108 : E m 3 0 1 → E m 3 1 2 → False :=
  fun a0 a1 => X 1 0 2 3 lt19 (by decide) a0 a1

theorem c109 : E m 3 0 1 → E m 3 1 3 → False :=
  fun a0 a1 => X 1 0 3 3 lt19 (by decide) a0 a1

theorem c110 : E m 3 1 2 → E m 3 1 3 → False :=
  fun a0 a1 => X 1 2 3 3 lt19 (by decide) a0 a1

theorem c111 : E m 3 0 2 → E m 3 1 2 → False :=
  fun a0 a1 => X 2 0 1 3 lt29 (by decide) a0 a1

theorem c112 : E m 3 0 2 → E m 3 2 3 → False :=
  fun a0 a1 => X 2 0 3 3 lt29 (by decide) a0 a1

theorem c113 : E m 3 1 2 → E m 3 2 3 → False :=
  fun a0 a1 => X 2 1 3 3 lt29 (by decide) a0 a1

theorem c114 : E m 3 1 2 → E m 3 2 4 → False :=
  fun a0 a1 => X 2 1 4 3 lt29 (by decide) a0 a1

theorem c115 : E m 3 1 2 → E m 3 2 5 → False :=
  fun a0 a1 => X 2 1 5 3 lt29 (by decide) a0 a1

theorem c116 : E m 3 1 2 → E m 3 2 6 → False :=
  fun a0 a1 => X 2 1 6 3 lt29 (by decide) a0 a1

theorem c117 : E m 3 0 3 → E m 3 3 4 → False :=
  fun a0 a1 => X 3 0 4 3 lt39 (by decide) a0 a1

theorem c118 : E m 3 1 3 → E m 3 2 3 → False :=
  fun a0 a1 => X 3 1 2 3 lt39 (by decide) a0 a1

theorem c119 : E m 3 1 3 → E m 3 3 4 → False :=
  fun a0 a1 => X 3 1 4 3 lt39 (by decide) a0 a1

theorem c120 : E m 3 1 3 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 1 5 3 lt39 (by decide) a0 a1

theorem c121 : E m 3 1 3 → E m 3 3 6 → False :=
  fun a0 a1 => X 3 1 6 3 lt39 (by decide) a0 a1

theorem c122 : E m 3 2 3 → E m 3 3 4 → False :=
  fun a0 a1 => X 3 2 4 3 lt39 (by decide) a0 a1

theorem c123 : E m 3 2 4 → E m 3 3 4 → False :=
  fun a0 a1 => X 4 2 3 3 lt49 (by decide) a0 a1

theorem c124 : E m 3 3 5 → E m 3 4 5 → False :=
  fun a0 a1 => X 5 3 4 3 lt59 (by decide) a0 a1

theorem c125 : E m 0 2 3 → ¬ W m 428 1 2 → False :=
  fun a0 a1 => G2 428 0 2 3 lt23 lt39 a0 a1 rfl rfl

theorem c126 : E m 0 2 3 → ¬ W m 428 1 3 → False :=
  fun a0 a1 => G3 428 0 2 3 lt23 lt39 a0 a1 rfl

theorem c127 : E m 1 2 4 → ¬ W m 428 2 4 → W m 428 1 2 → False :=
  fun a0 a1 a2 => G3 428 1 2 4 lt24 lt49 a0 a1 a2

theorem c128 : E m 1 3 4 → ¬ W m 428 2 4 → W m 428 1 3 → False :=
  fun a0 a1 a2 => G3 428 1 3 4 lt34 lt49 a0 a1 a2

theorem c129 : W m 428 1 2 → ¬ W m 428 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b0 (t := 1) (drops (r := 428) (i := 2) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c130 : W m 428 1 3 → ¬ W m 428 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b1 (t := 1) (drops (r := 428) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c131 : E m 2 2 3 → ¬ W m 428 3 3 → W m 428 2 2 → False :=
  fun a0 a1 a2 => G3 428 2 2 3 lt23 lt39 a0 a1 a2

theorem c132 : E m 2 2 4 → ¬ W m 428 3 2 → W m 428 2 2 → W m 428 2 4 → False :=
  fun a0 a1 a2 a3 => G2 428 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c133 : E m 2 3 4 → ¬ W m 428 3 3 → W m 428 2 3 → W m 428 2 4 → False :=
  fun a0 a1 a2 a3 => G2 428 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c134 : W m 428 2 2 → ¬ W m 428 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b0 (t := 2) (drops (r := 428) (i := 2) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c135 : E m 3 2 3 → W m 428 3 2 → False :=
  fun a0 a1 => G3 428 3 2 3 lt23 lt39 a0 (f0 h) a1

theorem c136 : E m 3 2 3 → W m 428 3 3 → False :=
  fun a0 a1 => G4 428 3 2 3 lt23 lt39 a0 (f0 h) a1

theorem c137 : W m 428 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → ¬ E m 3 3 6 → False :=
  fun a0 a1 a2 a3 => b1 (t := 3) (drops (r := 428) (i := 3) (b := 6) (by decide) (by decide) a0 (f0 h)) a1 a2 a3

theorem c138 : E m 0 1 2 → W m 499 1 1 → False :=
  fun a0 a1 => G1 499 0 1 2 lt12 lt29 a0 a1 bitZero

theorem c139 : E m 0 1 2 → ¬ W m 499 1 2 → False :=
  fun a0 a1 => G3 499 0 1 2 lt12 lt29 a0 a1 rfl

theorem c140 : E m 0 1 3 → ¬ W m 499 1 3 → False :=
  fun a0 a1 => G3 499 0 1 3 lt13 lt39 a0 a1 rfl

theorem c141 : E m 0 2 3 → W m 499 1 2 → False :=
  fun a0 a1 => G0 499 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c142 : E m 0 2 3 → W m 499 1 3 → False :=
  fun a0 a1 => G5 499 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c143 : ¬ W m 499 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → False :=
  fun a0 a1 a2 a3 => b2 (t := 0) (drops (r := 499) (i := 0) (b := 3) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c144 : W m 499 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b3 (t := 0) (rises (r := 499) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c145 : W m 499 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b4 (t := 0) (rises (r := 499) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c146 : E m 1 0 2 → W m 499 2 0 → ¬ W m 499 1 2 → False :=
  fun a0 a1 a2 => G1 499 1 0 2 lt02 lt29 a0 a1 a2

theorem c147 : E m 1 0 2 → ¬ W m 499 2 0 → W m 499 1 0 → W m 499 1 2 → False :=
  fun a0 a1 a2 a3 => G2 499 1 0 2 lt02 lt29 a0 a1 a2 a3

theorem c148 : E m 1 0 3 → ¬ W m 499 2 0 → W m 499 1 0 → W m 499 1 3 → False :=
  fun a0 a1 a2 a3 => G2 499 1 0 3 lt03 lt39 a0 a1 a2 a3

theorem c149 : E m 1 1 2 → W m 499 2 1 → ¬ W m 499 1 2 → False :=
  fun a0 a1 a2 => G1 499 1 1 2 lt12 lt29 a0 a1 a2

theorem c150 : E m 1 1 3 → W m 499 2 1 → ¬ W m 499 1 3 → False :=
  fun a0 a1 a2 => G1 499 1 1 3 lt13 lt39 a0 a1 a2

theorem c151 : E m 1 1 3 → W m 499 2 3 → ¬ W m 499 1 1 → ¬ W m 499 1 3 → False :=
  fun a0 a1 a2 a3 => G5 499 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c152 : ¬ W m 499 1 2 → W m 499 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b3 (t := 1) (rises (r := 499) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c153 : ¬ W m 499 1 3 → W m 499 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 1) (rises (r := 499) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c154 : E m 2 0 1 → ¬ W m 499 3 1 → W m 499 2 0 → False :=
  fun a0 a1 a2 => G3 499 2 0 1 lt01 lt19 a0 a1 a2

theorem c155 : E m 2 0 3 → W m 499 3 3 → ¬ W m 499 2 0 → ¬ W m 499 2 3 → False :=
  fun a0 a1 a2 a3 => G5 499 2 0 3 lt03 lt39 a0 a1 a2 a3

theorem c156 : E m 2 1 2 → W m 499 3 2 → ¬ W m 499 2 1 → ¬ W m 499 2 2 → False :=
  fun a0 a1 a2 a3 => G5 499 2 1 2 lt12 lt29 a0 a1 a2 a3

theorem c157 : E m 2 1 3 → W m 499 3 3 → ¬ W m 499 2 1 → ¬ W m 499 2 3 → False :=
  fun a0 a1 a2 a3 => G5 499 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c158 : E m 2 2 3 → W m 499 3 2 → ¬ W m 499 2 3 → False :=
  fun a0 a1 a2 => G1 499 2 2 3 lt23 lt39 a0 a1 a2

theorem c159 : ¬ W m 499 2 0 → W m 499 3 0 → False :=
  fun a0 a1 => b5 (t := 2) (rises (r := 499) (i := 0) (b := 0) (by decide) (by decide) a0 a1)

theorem c160 : ¬ W m 499 2 3 → W m 499 3 3 → ¬ E m 2 0 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 2) (rises (r := 499) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c161 : E m 3 0 2 → ¬ W m 499 3 0 → ¬ W m 499 3 2 → False :=
  fun a0 a1 a2 => G5 499 3 0 2 lt02 lt29 a0 (f1 h) a1 a2

theorem c162 : E m 3 2 3 → ¬ W m 499 3 2 → False :=
  fun a0 a1 => G0 499 3 2 3 lt23 lt39 a0 (f1 h) a1

theorem c163 : E m 3 2 3 → ¬ W m 499 3 3 → False :=
  fun a0 a1 => G1 499 3 2 3 lt23 lt39 a0 (f1 h) a1

theorem c164 : W m 499 3 1 → ¬ E m 3 1 2 → ¬ E m 3 1 3 → False :=
  fun a0 a1 a2 => b6 (t := 3) (drops (r := 499) (i := 1) (b := 3) (by decide) (by decide) a0 (f2 h)) a1 a2

theorem c165 : ¬ W m 499 3 2 → ¬ E m 3 0 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 a2 => b3 (t := 3) (rises (r := 499) (i := 2) (b := 0) (by decide) (by decide) a0 (f1 h)) a1 a2

theorem c166 : E m 0 0 1 → ¬ W m 505 1 1 → False :=
  fun a0 a1 => G3 505 0 0 1 lt01 lt19 a0 a1 rfl

theorem c167 : E m 0 1 2 → W m 505 1 1 → False :=
  fun a0 a1 => G0 505 0 1 2 lt12 lt29 a0 a1 bitZero

theorem c168 : E m 0 1 2 → W m 505 1 2 → False :=
  fun a0 a1 => G5 505 0 1 2 lt12 lt29 a0 a1 bitZero bitZero

theorem c169 : ¬ W m 505 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → False :=
  fun a0 a1 a2 => b7 (t := 0) (drops (r := 505) (i := 0) (b := 2) (by decide) (by decide) rfl a0) a1 a2

theorem c170 : W m 505 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b8 (t := 0) (rises (r := 505) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c171 : W m 505 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b3 (t := 0) (rises (r := 505) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c172 : E m 1 0 1 → ¬ W m 505 2 1 → W m 505 1 0 → False :=
  fun a0 a1 a2 => G3 505 1 0 1 lt01 lt19 a0 a1 a2

theorem c173 : E m 1 1 2 → W m 505 2 1 → ¬ W m 505 1 2 → False :=
  fun a0 a1 a2 => G1 505 1 1 2 lt12 lt29 a0 a1 a2

theorem c174 : E m 1 1 2 → W m 505 2 2 → ¬ W m 505 1 1 → ¬ W m 505 1 2 → False :=
  fun a0 a1 a2 a3 => G5 505 1 1 2 lt12 lt29 a0 a1 a2 a3

theorem c175 : W m 505 1 0 → ¬ W m 505 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → False :=
  fun a0 a1 a2 a3 => b7 (t := 1) (drops (r := 505) (i := 0) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c176 : W m 505 1 1 → ¬ W m 505 2 1 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b9 (t := 1) (drops (r := 505) (i := 1) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c177 : ¬ W m 505 1 1 → W m 505 2 1 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b8 (t := 1) (rises (r := 505) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c178 : ¬ W m 505 1 2 → W m 505 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b3 (t := 1) (rises (r := 505) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c179 : E m 2 0 1 → ¬ W m 505 3 1 → W m 505 2 0 → False :=
  fun a0 a1 a2 => G3 505 2 0 1 lt01 lt19 a0 a1 a2

theorem c180 : E m 2 0 1 → ¬ W m 505 3 1 → W m 505 2 1 → False :=
  fun a0 a1 a2 => G4 505 2 0 1 lt01 lt19 a0 a1 a2

theorem c181 : E m 2 1 2 → W m 505 3 2 → ¬ W m 505 2 1 → ¬ W m 505 2 2 → False :=
  fun a0 a1 a2 a3 => G5 505 2 1 2 lt12 lt29 a0 a1 a2 a3

theorem c182 : W m 505 2 0 → ¬ W m 505 3 0 → ¬ E m 2 0 1 → ¬ E m 2 0 2 → False :=
  fun a0 a1 a2 a3 => b7 (t := 2) (drops (r := 505) (i := 0) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c183 : W m 505 2 1 → ¬ W m 505 3 1 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b9 (t := 2) (drops (r := 505) (i := 1) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c184 : ¬ W m 505 2 2 → W m 505 3 2 → ¬ E m 2 0 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 a3 => b3 (t := 2) (rises (r := 505) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c185 : E m 3 0 1 → W m 505 3 0 → False :=
  fun a0 a1 => G3 505 3 0 1 lt01 lt19 a0 (f3 h) a1

theorem c186 : W m 505 3 0 → ¬ E m 3 0 1 → ¬ E m 3 0 2 → False :=
  fun a0 a1 a2 => b7 (t := 3) (drops (r := 505) (i := 0) (b := 2) (by decide) (by decide) a0 (f4 h)) a1 a2

theorem c187 : W m 505 3 1 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b9 (t := 3) (drops (r := 505) (i := 1) (b := 2) (by decide) (by decide) a0 (f3 h)) a1

theorem c188 : ¬ W m 505 3 2 → ¬ E m 3 0 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 a2 => b3 (t := 3) (rises (r := 505) (i := 2) (b := 0) (by decide) (by decide) a0 (f5 h)) a1 a2

theorem c189 : E m 0 1 2 → W m 507 1 1 → False :=
  fun a0 a1 => G1 507 0 1 2 lt12 lt29 a0 a1 bitZero

theorem c190 : W m 507 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b3 (t := 0) (rises (r := 507) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c191 : E m 1 1 2 → W m 507 2 1 → ¬ W m 507 1 2 → False :=
  fun a0 a1 a2 => G1 507 1 1 2 lt12 lt29 a0 a1 a2

theorem c192 : ¬ W m 507 1 1 → W m 507 2 1 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b8 (t := 1) (rises (r := 507) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c193 : ¬ W m 507 1 2 → W m 507 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b3 (t := 1) (rises (r := 507) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c194 : E m 2 1 2 → W m 507 3 1 → ¬ W m 507 2 1 → False :=
  fun a0 a1 a2 => G0 507 2 1 2 lt12 lt29 a0 a1 a2

theorem c195 : E m 2 1 2 → W m 507 3 1 → ¬ W m 507 2 2 → False :=
  fun a0 a1 a2 => G1 507 2 1 2 lt12 lt29 a0 a1 a2

theorem c196 : ¬ W m 507 2 1 → W m 507 3 1 → ¬ E m 2 0 1 → False :=
  fun a0 a1 a2 => b8 (t := 2) (rises (r := 507) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c197 : ¬ W m 507 2 2 → W m 507 3 2 → ¬ E m 2 0 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 a3 => b3 (t := 2) (rises (r := 507) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c198 : E m 3 1 2 → ¬ W m 507 3 1 → False :=
  fun a0 a1 => G0 507 3 1 2 lt12 lt29 a0 (f6 h) a1

theorem c199 : E m 3 1 2 → ¬ W m 507 3 2 → False :=
  fun a0 a1 => G1 507 3 1 2 lt12 lt29 a0 (f6 h) a1

theorem c200 : ¬ W m 507 3 1 → ¬ E m 3 0 1 → False :=
  fun a0 a1 => b8 (t := 3) (rises (r := 507) (i := 1) (b := 0) (by decide) (by decide) a0 (f6 h)) a1

theorem c201 : E m 0 0 1 → ¬ W m 357 1 1 → False :=
  fun a0 a1 => G3 357 0 0 1 lt01 lt19 a0 a1 rfl

theorem c202 : E m 0 0 2 → ¬ W m 357 1 0 → False :=
  fun a0 a1 => G2 357 0 0 2 lt02 lt29 a0 a1 rfl rfl

theorem c203 : E m 0 0 3 → ¬ W m 357 1 3 → False :=
  fun a0 a1 => G3 357 0 0 3 lt03 lt39 a0 a1 rfl

theorem c204 : E m 0 0 4 → ¬ W m 357 1 4 → False :=
  fun a0 a1 => G3 357 0 0 4 lt04 lt49 a0 a1 rfl

theorem c205 : E m 0 0 5 → ¬ W m 357 1 0 → False :=
  fun a0 a1 => G2 357 0 0 5 lt05 lt59 a0 a1 rfl rfl

theorem c206 : E m 0 0 6 → ¬ W m 357 1 0 → False :=
  fun a0 a1 => G2 357 0 0 6 lt06 lt69 a0 a1 rfl rfl

theorem c207 : E m 0 1 2 → ¬ W m 357 1 2 → False :=
  fun a0 a1 => G4 357 0 1 2 lt12 lt29 a0 a1 rfl

theorem c208 : E m 0 2 3 → ¬ W m 357 1 3 → False :=
  fun a0 a1 => G3 357 0 2 3 lt23 lt39 a0 a1 rfl

theorem c209 : E m 1 0 1 → ¬ W m 357 2 1 → W m 357 1 0 → False :=
  fun a0 a1 a2 => G3 357 1 0 1 lt01 lt19 a0 a1 a2

theorem c210 : E m 1 0 3 → ¬ W m 357 2 3 → W m 357 1 3 → False :=
  fun a0 a1 a2 => G4 357 1 0 3 lt03 lt39 a0 a1 a2

theorem c211 : E m 1 1 4 → ¬ W m 357 2 4 → W m 357 1 1 → False :=
  fun a0 a1 a2 => G3 357 1 1 4 lt14 lt49 a0 a1 a2

theorem c212 : E m 1 2 3 → ¬ W m 357 2 2 → W m 357 1 2 → W m 357 1 3 → False :=
  fun a0 a1 a2 a3 => G2 357 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c213 : E m 1 3 4 → ¬ W m 357 2 3 → W m 357 1 3 → W m 357 1 4 → False :=
  fun a0 a1 a2 a3 => G2 357 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c214 : E m 2 0 3 → ¬ W m 357 3 3 → W m 357 2 3 → False :=
  fun a0 a1 a2 => G4 357 2 0 3 lt03 lt39 a0 a1 a2

theorem c215 : E m 2 1 2 → ¬ W m 357 3 2 → W m 357 2 1 → False :=
  fun a0 a1 a2 => G3 357 2 1 2 lt12 lt29 a0 a1 a2

theorem c216 : E m 2 1 2 → ¬ W m 357 3 2 → W m 357 2 2 → False :=
  fun a0 a1 a2 => G4 357 2 1 2 lt12 lt29 a0 a1 a2

theorem c217 : E m 2 1 3 → ¬ W m 357 3 3 → W m 357 2 1 → False :=
  fun a0 a1 a2 => G3 357 2 1 3 lt13 lt39 a0 a1 a2

theorem c218 : E m 2 3 4 → ¬ W m 357 3 3 → W m 357 2 3 → W m 357 2 4 → False :=
  fun a0 a1 a2 a3 => G2 357 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c219 : E m 3 2 3 → W m 357 3 2 → False :=
  fun a0 a1 => G3 357 3 2 3 lt23 lt39 a0 (f7 h) a1

theorem c220 : E m 3 2 3 → W m 357 3 3 → False :=
  fun a0 a1 => G4 357 3 2 3 lt23 lt39 a0 (f7 h) a1

theorem c221 : E m 0 0 1 → ¬ W m 449 1 1 → False :=
  fun a0 a1 => G3 449 0 0 1 lt01 lt19 a0 a1 rfl

theorem c222 : E m 0 0 2 → ¬ W m 449 1 2 → False :=
  fun a0 a1 => G3 449 0 0 2 lt02 lt29 a0 a1 rfl

theorem c223 : E m 0 0 3 → ¬ W m 449 1 3 → False :=
  fun a0 a1 => G3 449 0 0 3 lt03 lt39 a0 a1 rfl

theorem c224 : E m 1 0 3 → ¬ W m 449 2 3 → W m 449 1 3 → False :=
  fun a0 a1 a2 => G4 449 1 0 3 lt03 lt39 a0 a1 a2

theorem c225 : E m 1 1 2 → ¬ W m 449 2 2 → W m 449 1 1 → False :=
  fun a0 a1 a2 => G3 449 1 1 2 lt12 lt29 a0 a1 a2

theorem c226 : E m 1 1 3 → ¬ W m 449 2 3 → W m 449 1 1 → False :=
  fun a0 a1 a2 => G3 449 1 1 3 lt13 lt39 a0 a1 a2

theorem c227 : E m 1 1 4 → ¬ W m 449 2 4 → W m 449 1 1 → False :=
  fun a0 a1 a2 => G3 449 1 1 4 lt14 lt49 a0 a1 a2

theorem c228 : E m 1 2 3 → ¬ W m 449 2 3 → W m 449 1 2 → False :=
  fun a0 a1 a2 => G3 449 1 2 3 lt23 lt39 a0 a1 a2

theorem c229 : E m 1 2 3 → ¬ W m 449 2 3 → W m 449 1 3 → False :=
  fun a0 a1 a2 => G4 449 1 2 3 lt23 lt39 a0 a1 a2

theorem c230 : E m 1 2 4 → ¬ W m 449 2 4 → W m 449 1 2 → False :=
  fun a0 a1 a2 => G3 449 1 2 4 lt24 lt49 a0 a1 a2

theorem c231 : W m 449 1 2 → ¬ W m 449 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 1) (drops (r := 449) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c232 : E m 2 2 3 → ¬ W m 449 3 3 → W m 449 2 2 → False :=
  fun a0 a1 a2 => G3 449 2 2 3 lt23 lt39 a0 a1 a2

theorem c233 : E m 2 2 3 → ¬ W m 449 3 3 → W m 449 2 3 → False :=
  fun a0 a1 a2 => G4 449 2 2 3 lt23 lt39 a0 a1 a2

theorem c234 : E m 2 2 4 → ¬ W m 449 3 4 → W m 449 2 4 → False :=
  fun a0 a1 a2 => G4 449 2 2 4 lt24 lt49 a0 a1 a2

theorem c235 : E m 2 3 4 → ¬ W m 449 3 4 → W m 449 2 3 → False :=
  fun a0 a1 a2 => G3 449 2 3 4 lt34 lt49 a0 a1 a2

theorem c236 : E m 2 3 4 → ¬ W m 449 3 4 → W m 449 2 4 → False :=
  fun a0 a1 a2 => G4 449 2 3 4 lt34 lt49 a0 a1 a2

theorem c237 : W m 449 2 3 → ¬ W m 449 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b11 (t := 2) (drops (r := 449) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c238 : W m 449 2 4 → ¬ W m 449 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b12 (t := 2) (drops (r := 449) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c239 : E m 3 3 4 → W m 449 3 3 → False :=
  fun a0 a1 => G3 449 3 3 4 lt34 lt49 a0 (f8 h) a1

theorem c240 : E m 3 3 4 → W m 449 3 4 → False :=
  fun a0 a1 => G4 449 3 3 4 lt34 lt49 a0 (f8 h) a1

theorem c241 : W m 449 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b12 (t := 3) (drops (r := 449) (i := 4) (b := 5) (by decide) (by decide) a0 (f8 h)) a1

theorem c242 : E m 0 0 3 → ¬ W m 503 1 3 → False :=
  fun a0 a1 => G3 503 0 0 3 lt03 lt39 a0 a1 rfl

theorem c243 : E m 0 1 3 → W m 503 1 1 → False :=
  fun a0 a1 => G1 503 0 1 3 lt13 lt39 a0 a1 bitZero

theorem c244 : E m 0 2 3 → W m 503 1 2 → False :=
  fun a0 a1 => G1 503 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c245 : W m 503 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b4 (t := 0) (rises (r := 503) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c246 : E m 1 0 3 → W m 503 2 0 → ¬ W m 503 1 3 → False :=
  fun a0 a1 a2 => G1 503 1 0 3 lt03 lt39 a0 a1 a2

theorem c247 : E m 1 1 2 → W m 503 2 1 → ¬ W m 503 1 2 → False :=
  fun a0 a1 a2 => G1 503 1 1 2 lt12 lt29 a0 a1 a2

theorem c248 : E m 1 1 3 → W m 503 2 1 → ¬ W m 503 1 3 → False :=
  fun a0 a1 a2 => G1 503 1 1 3 lt13 lt39 a0 a1 a2

theorem c249 : E m 1 2 3 → W m 503 2 2 → ¬ W m 503 1 2 → False :=
  fun a0 a1 a2 => G0 503 1 2 3 lt23 lt39 a0 a1 a2

theorem c250 : E m 1 2 3 → W m 503 2 2 → ¬ W m 503 1 3 → False :=
  fun a0 a1 a2 => G1 503 1 2 3 lt23 lt39 a0 a1 a2

theorem c251 : ¬ W m 503 1 1 → W m 503 2 1 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b8 (t := 1) (rises (r := 503) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c252 : ¬ W m 503 1 2 → W m 503 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b3 (t := 1) (rises (r := 503) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c253 : ¬ W m 503 1 3 → W m 503 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 1) (rises (r := 503) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c254 : E m 2 0 3 → W m 503 3 0 → ¬ W m 503 2 3 → False :=
  fun a0 a1 a2 => G1 503 2 0 3 lt03 lt39 a0 a1 a2

theorem c255 : E m 2 1 2 → W m 503 3 1 → ¬ W m 503 2 1 → False :=
  fun a0 a1 a2 => G0 503 2 1 2 lt12 lt29 a0 a1 a2

theorem c256 : E m 2 1 2 → W m 503 3 1 → ¬ W m 503 2 2 → False :=
  fun a0 a1 a2 => G1 503 2 1 2 lt12 lt29 a0 a1 a2

theorem c257 : E m 2 1 3 → W m 503 3 1 → ¬ W m 503 2 1 → False :=
  fun a0 a1 a2 => G0 503 2 1 3 lt13 lt39 a0 a1 a2

theorem c258 : E m 2 1 3 → W m 503 3 1 → ¬ W m 503 2 3 → False :=
  fun a0 a1 a2 => G1 503 2 1 3 lt13 lt39 a0 a1 a2

theorem c259 : E m 2 2 3 → W m 503 3 2 → ¬ W m 503 2 3 → False :=
  fun a0 a1 a2 => G1 503 2 2 3 lt23 lt39 a0 a1 a2

theorem c260 : ¬ W m 503 2 0 → W m 503 3 0 → False :=
  fun a0 a1 => b5 (t := 2) (rises (r := 503) (i := 0) (b := 0) (by decide) (by decide) a0 a1)

theorem c261 : ¬ W m 503 2 1 → W m 503 3 1 → ¬ E m 2 0 1 → False :=
  fun a0 a1 a2 => b8 (t := 2) (rises (r := 503) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c262 : ¬ W m 503 2 2 → W m 503 3 2 → ¬ E m 2 0 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 a3 => b3 (t := 2) (rises (r := 503) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c263 : E m 3 0 1 → ¬ W m 503 3 0 → ¬ W m 503 3 1 → False :=
  fun a0 a1 a2 => G5 503 3 0 1 lt01 lt19 a0 (f9 h) a1 a2

theorem c264 : E m 3 1 2 → ¬ W m 503 3 1 → False :=
  fun a0 a1 => G0 503 3 1 2 lt12 lt29 a0 (f9 h) a1

theorem c265 : E m 3 1 2 → ¬ W m 503 3 2 → False :=
  fun a0 a1 => G1 503 3 1 2 lt12 lt29 a0 (f9 h) a1

theorem c266 : E m 3 1 3 → ¬ W m 503 3 1 → False :=
  fun a0 a1 => G0 503 3 1 3 lt13 lt39 a0 (f9 h) a1

theorem c267 : ¬ W m 503 3 1 → ¬ E m 3 0 1 → False :=
  fun a0 a1 => b8 (t := 3) (rises (r := 503) (i := 1) (b := 0) (by decide) (by decide) a0 (f9 h)) a1

theorem c268 : E m 0 0 1 → ¬ W m 485 1 1 → False :=
  fun a0 a1 => G3 485 0 0 1 lt01 lt19 a0 a1 rfl

theorem c269 : E m 0 0 3 → ¬ W m 485 1 3 → False :=
  fun a0 a1 => G3 485 0 0 3 lt03 lt39 a0 a1 rfl

theorem c270 : E m 0 1 2 → ¬ W m 485 1 2 → False :=
  fun a0 a1 => G4 485 0 1 2 lt12 lt29 a0 a1 rfl

theorem c271 : E m 0 2 3 → ¬ W m 485 1 3 → False :=
  fun a0 a1 => G3 485 0 2 3 lt23 lt39 a0 a1 rfl

theorem c272 : ¬ W m 485 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → False :=
  fun a0 a1 a2 a3 a4 => b13 (t := 0) (drops (r := 485) (i := 0) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c273 : ¬ W m 485 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b14 (t := 0) (drops (r := 485) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c274 : E m 1 0 1 → ¬ W m 485 2 1 → W m 485 1 0 → False :=
  fun a0 a1 a2 => G3 485 1 0 1 lt01 lt19 a0 a1 a2

theorem c275 : E m 1 0 3 → ¬ W m 485 2 3 → W m 485 1 0 → False :=
  fun a0 a1 a2 => G3 485 1 0 3 lt03 lt39 a0 a1 a2

theorem c276 : E m 1 1 3 → ¬ W m 485 2 1 → W m 485 1 1 → W m 485 1 3 → False :=
  fun a0 a1 a2 a3 => G2 485 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c277 : E m 1 2 3 → ¬ W m 485 2 2 → W m 485 1 2 → W m 485 1 3 → False :=
  fun a0 a1 a2 a3 => G2 485 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c278 : E m 1 2 3 → ¬ W m 485 2 3 → W m 485 1 2 → False :=
  fun a0 a1 a2 => G3 485 1 2 3 lt23 lt39 a0 a1 a2

theorem c279 : W m 485 1 1 → ¬ W m 485 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b15 (t := 1) (drops (r := 485) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c280 : W m 485 1 2 → ¬ W m 485 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b14 (t := 1) (drops (r := 485) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c281 : W m 485 1 3 → ¬ W m 485 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b16 (t := 1) (drops (r := 485) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c282 : E m 2 1 2 → ¬ W m 485 3 2 → W m 485 2 1 → False :=
  fun a0 a1 a2 => G3 485 2 1 2 lt12 lt29 a0 a1 a2

theorem c283 : E m 2 1 3 → ¬ W m 485 3 1 → W m 485 2 1 → W m 485 2 3 → False :=
  fun a0 a1 a2 a3 => G2 485 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c284 : E m 2 2 3 → ¬ W m 485 3 2 → W m 485 2 2 → W m 485 2 3 → False :=
  fun a0 a1 a2 a3 => G2 485 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c285 : W m 485 2 1 → ¬ W m 485 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → ¬ E m 2 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b15 (t := 2) (drops (r := 485) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c286 : W m 485 2 2 → ¬ W m 485 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b14 (t := 2) (drops (r := 485) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c287 : E m 3 1 2 → W m 485 3 1 → False :=
  fun a0 a1 => G3 485 3 1 2 lt12 lt29 a0 (f10 h) a1

theorem c288 : E m 3 1 2 → W m 485 3 2 → False :=
  fun a0 a1 => G4 485 3 1 2 lt12 lt29 a0 (f10 h) a1

theorem c289 : W m 485 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → False :=
  fun a0 a1 a2 => b14 (t := 3) (drops (r := 485) (i := 2) (b := 4) (by decide) (by decide) a0 (f10 h)) a1 a2

theorem c290 : E m 0 2 3 → ¬ W m 492 1 2 → False :=
  fun a0 a1 => G2 492 0 2 3 lt23 lt39 a0 a1 rfl rfl

theorem c291 : E m 0 3 4 → W m 492 1 3 → False :=
  fun a0 a1 => G1 492 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c292 : ¬ W m 492 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b14 (t := 0) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c293 : ¬ W m 492 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b16 (t := 0) (drops (r := 492) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c294 : W m 492 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b17 (t := 0) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c295 : E m 1 2 3 → ¬ W m 492 2 2 → W m 492 1 2 → W m 492 1 3 → False :=
  fun a0 a1 a2 a3 => G2 492 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c296 : E m 1 3 4 → W m 492 2 3 → ¬ W m 492 1 4 → False :=
  fun a0 a1 a2 => G1 492 1 3 4 lt34 lt49 a0 a1 a2

theorem c297 : W m 492 1 2 → ¬ W m 492 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b14 (t := 1) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c298 : ¬ W m 492 1 3 → W m 492 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b18 (t := 1) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c299 : ¬ W m 492 1 4 → W m 492 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b17 (t := 1) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c300 : E m 2 2 3 → ¬ W m 492 3 3 → W m 492 2 2 → False :=
  fun a0 a1 a2 => G3 492 2 2 3 lt23 lt39 a0 a1 a2

theorem c301 : E m 2 3 4 → W m 492 3 3 → ¬ W m 492 2 4 → False :=
  fun a0 a1 a2 => G1 492 2 3 4 lt34 lt49 a0 a1 a2

theorem c302 : W m 492 2 2 → ¬ W m 492 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b14 (t := 2) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c303 : ¬ W m 492 2 3 → W m 492 3 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b18 (t := 2) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c304 : ¬ W m 492 2 4 → W m 492 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b17 (t := 2) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c305 : E m 3 3 4 → ¬ W m 492 3 3 → False :=
  fun a0 a1 => G0 492 3 3 4 lt34 lt49 a0 (f11 h) a1

theorem c306 : E m 3 3 4 → ¬ W m 492 3 4 → False :=
  fun a0 a1 => G1 492 3 3 4 lt34 lt49 a0 (f11 h) a1

theorem c307 : W m 492 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → False :=
  fun a0 a1 a2 => b14 (t := 3) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 (f12 h)) a1 a2

theorem c308 : ¬ W m 492 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b18 (t := 3) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 (f11 h)) a1

theorem c309 : E m 0 1 2 → ¬ W m 498 1 2 → False :=
  fun a0 a1 => G3 498 0 1 2 lt12 lt29 a0 a1 rfl

theorem c310 : E m 0 1 3 → ¬ W m 498 1 3 → False :=
  fun a0 a1 => G3 498 0 1 3 lt13 lt39 a0 a1 rfl

theorem c311 : E m 0 2 3 → W m 498 1 2 → False :=
  fun a0 a1 => G0 498 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c312 : E m 0 2 3 → W m 498 1 3 → False :=
  fun a0 a1 => G5 498 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c313 : ¬ W m 498 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → False :=
  fun a0 a1 a2 => b6 (t := 0) (drops (r := 498) (i := 1) (b := 3) (by decide) (by decide) rfl a0) a1 a2

theorem c314 : E m 1 1 2 → ¬ W m 498 2 2 → W m 498 1 1 → False :=
  fun a0 a1 a2 => G3 498 1 1 2 lt12 lt29 a0 a1 a2

theorem c315 : W m 498 1 1 → ¬ W m 498 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → False :=
  fun a0 a1 a2 a3 => b6 (t := 1) (drops (r := 498) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c316 : W m 498 1 2 → ¬ W m 498 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b19 (t := 1) (drops (r := 498) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c317 : ¬ W m 498 1 2 → W m 498 2 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b20 (t := 1) (rises (r := 498) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c318 : W m 498 1 3 → ¬ W m 498 2 3 → False :=
  fun a0 a1 => b21 (t := 1) (drops (r := 498) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c319 : ¬ W m 498 1 3 → W m 498 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b22 (t := 1) (rises (r := 498) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c320 : E m 2 1 2 → ¬ W m 498 3 2 → W m 498 2 1 → False :=
  fun a0 a1 a2 => G3 498 2 1 2 lt12 lt29 a0 a1 a2

theorem c321 : E m 2 2 3 → ¬ W m 498 3 2 → W m 498 2 2 → W m 498 2 3 → False :=
  fun a0 a1 a2 a3 => G2 498 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c322 : W m 498 2 1 → ¬ W m 498 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → False :=
  fun a0 a1 a2 a3 => b6 (t := 2) (drops (r := 498) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c323 : W m 498 2 2 → ¬ W m 498 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b19 (t := 2) (drops (r := 498) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c324 : ¬ W m 498 2 3 → W m 498 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b22 (t := 2) (rises (r := 498) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c325 : E m 3 1 2 → W m 498 3 1 → False :=
  fun a0 a1 => G3 498 3 1 2 lt12 lt29 a0 (f13 h) a1

theorem c326 : E m 3 1 2 → W m 498 3 2 → False :=
  fun a0 a1 => G4 498 3 1 2 lt12 lt29 a0 (f13 h) a1

theorem c327 : W m 498 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b19 (t := 3) (drops (r := 498) (i := 2) (b := 3) (by decide) (by decide) a0 (f13 h)) a1

theorem c328 : ¬ W m 498 3 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 => b22 (t := 3) (rises (r := 498) (i := 3) (b := 1) (by decide) (by decide) a0 (f14 h)) a1 a2

theorem c329 : E m 0 0 1 → ¬ W m 337 1 1 → False :=
  fun a0 a1 => G3 337 0 0 1 lt01 lt19 a0 a1 rfl

theorem c330 : E m 0 0 3 → ¬ W m 337 1 3 → False :=
  fun a0 a1 => G3 337 0 0 3 lt03 lt39 a0 a1 rfl

theorem c331 : E m 0 0 4 → ¬ W m 337 1 0 → False :=
  fun a0 a1 => G2 337 0 0 4 lt04 lt49 a0 a1 rfl rfl

theorem c332 : E m 0 4 6 → ¬ W m 337 1 4 → False :=
  fun a0 a1 => G2 337 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c333 : ¬ W m 337 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b23 (t := 0) (drops (r := 337) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c334 : E m 1 0 1 → ¬ W m 337 2 1 → W m 337 1 0 → False :=
  fun a0 a1 a2 => G3 337 1 0 1 lt01 lt19 a0 a1 a2

theorem c335 : E m 1 0 3 → ¬ W m 337 2 3 → W m 337 1 0 → False :=
  fun a0 a1 a2 => G3 337 1 0 3 lt03 lt39 a0 a1 a2

theorem c336 : E m 1 1 4 → ¬ W m 337 2 1 → W m 337 1 1 → W m 337 1 4 → False :=
  fun a0 a1 a2 a3 => G2 337 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c337 : E m 1 2 4 → ¬ W m 337 2 4 → W m 337 1 4 → False :=
  fun a0 a1 a2 => G4 337 1 2 4 lt24 lt49 a0 a1 a2

theorem c338 : E m 1 3 4 → ¬ W m 337 2 3 → W m 337 1 3 → W m 337 1 4 → False :=
  fun a0 a1 a2 a3 => G2 337 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c339 : E m 2 1 2 → ¬ W m 337 3 2 → W m 337 2 1 → False :=
  fun a0 a1 a2 => G3 337 2 1 2 lt12 lt29 a0 a1 a2

theorem c340 : E m 2 1 3 → ¬ W m 337 3 3 → W m 337 2 3 → False :=
  fun a0 a1 a2 => G4 337 2 1 3 lt13 lt39 a0 a1 a2

theorem c341 : E m 2 1 4 → ¬ W m 337 3 4 → W m 337 2 4 → False :=
  fun a0 a1 a2 => G4 337 2 1 4 lt14 lt49 a0 a1 a2

theorem c342 : E m 2 2 3 → ¬ W m 337 3 3 → W m 337 2 3 → False :=
  fun a0 a1 a2 => G4 337 2 2 3 lt23 lt39 a0 a1 a2

theorem c343 : E m 3 2 3 → W m 337 3 2 → False :=
  fun a0 a1 => G3 337 3 2 3 lt23 lt39 a0 (f15 h) a1

theorem c344 : E m 3 2 3 → W m 337 3 3 → False :=
  fun a0 a1 => G4 337 3 2 3 lt23 lt39 a0 (f15 h) a1

theorem c345 : E m 3 3 4 → W m 337 3 3 → False :=
  fun a0 a1 => G3 337 3 3 4 lt34 lt49 a0 (f16 h) a1

theorem c346 : E m 3 3 4 → W m 337 3 4 → False :=
  fun a0 a1 => G4 337 3 3 4 lt34 lt49 a0 (f16 h) a1

theorem c347 : E m 0 0 1 → ¬ W m 481 1 1 → False :=
  fun a0 a1 => G3 481 0 0 1 lt01 lt19 a0 a1 rfl

theorem c348 : E m 0 0 2 → ¬ W m 481 1 2 → False :=
  fun a0 a1 => G3 481 0 0 2 lt02 lt29 a0 a1 rfl

theorem c349 : E m 0 0 3 → ¬ W m 481 1 3 → False :=
  fun a0 a1 => G3 481 0 0 3 lt03 lt39 a0 a1 rfl

theorem c350 : ¬ W m 481 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → False :=
  fun a0 a1 a2 a3 a4 => b13 (t := 0) (drops (r := 481) (i := 0) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c351 : E m 1 0 1 → ¬ W m 481 2 1 → W m 481 1 0 → False :=
  fun a0 a1 a2 => G3 481 1 0 1 lt01 lt19 a0 a1 a2

theorem c352 : E m 1 0 3 → ¬ W m 481 2 3 → W m 481 1 0 → False :=
  fun a0 a1 a2 => G3 481 1 0 3 lt03 lt39 a0 a1 a2

theorem c353 : E m 1 1 2 → ¬ W m 481 2 2 → W m 481 1 1 → False :=
  fun a0 a1 a2 => G3 481 1 1 2 lt12 lt29 a0 a1 a2

theorem c354 : E m 1 1 3 → ¬ W m 481 2 3 → W m 481 1 1 → False :=
  fun a0 a1 a2 => G3 481 1 1 3 lt13 lt39 a0 a1 a2

theorem c355 : E m 1 1 3 → ¬ W m 481 2 3 → W m 481 1 3 → False :=
  fun a0 a1 a2 => G4 481 1 1 3 lt13 lt39 a0 a1 a2

theorem c356 : E m 1 2 3 → ¬ W m 481 2 3 → W m 481 1 2 → False :=
  fun a0 a1 a2 => G3 481 1 2 3 lt23 lt39 a0 a1 a2

theorem c357 : E m 1 2 3 → ¬ W m 481 2 3 → W m 481 1 3 → False :=
  fun a0 a1 a2 => G4 481 1 2 3 lt23 lt39 a0 a1 a2

theorem c358 : W m 481 1 0 → ¬ W m 481 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → ¬ E m 1 0 3 → ¬ E m 1 0 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b13 (t := 1) (drops (r := 481) (i := 0) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c359 : W m 481 1 1 → ¬ W m 481 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b15 (t := 1) (drops (r := 481) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c360 : W m 481 1 2 → ¬ W m 481 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b14 (t := 1) (drops (r := 481) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c361 : W m 481 1 3 → ¬ W m 481 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b16 (t := 1) (drops (r := 481) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c362 : E m 2 0 3 → ¬ W m 481 3 3 → W m 481 2 0 → False :=
  fun a0 a1 a2 => G3 481 2 0 3 lt03 lt39 a0 a1 a2

theorem c363 : E m 2 1 2 → ¬ W m 481 3 2 → W m 481 2 1 → False :=
  fun a0 a1 a2 => G3 481 2 1 2 lt12 lt29 a0 a1 a2

theorem c364 : E m 2 1 3 → ¬ W m 481 3 3 → W m 481 2 3 → False :=
  fun a0 a1 a2 => G4 481 2 1 3 lt13 lt39 a0 a1 a2

theorem c365 : E m 2 2 3 → ¬ W m 481 3 3 → W m 481 2 2 → False :=
  fun a0 a1 a2 => G3 481 2 2 3 lt23 lt39 a0 a1 a2

theorem c366 : E m 2 2 3 → ¬ W m 481 3 3 → W m 481 2 3 → False :=
  fun a0 a1 a2 => G4 481 2 2 3 lt23 lt39 a0 a1 a2

theorem c367 : W m 481 2 2 → ¬ W m 481 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b14 (t := 2) (drops (r := 481) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c368 : W m 481 2 3 → ¬ W m 481 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b16 (t := 2) (drops (r := 481) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c369 : E m 3 2 3 → W m 481 3 2 → False :=
  fun a0 a1 => G3 481 3 2 3 lt23 lt39 a0 (f17 h) a1

theorem c370 : E m 3 2 3 → W m 481 3 3 → False :=
  fun a0 a1 => G4 481 3 2 3 lt23 lt39 a0 (f17 h) a1

theorem c371 : W m 481 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b16 (t := 3) (drops (r := 481) (i := 3) (b := 4) (by decide) (by decide) a0 (f17 h)) a1

theorem c372 : E m 0 1 2 → ¬ W m 502 1 1 → False :=
  fun a0 a1 => G2 502 0 1 2 lt12 lt29 a0 a1 rfl rfl

theorem c373 : E m 0 1 2 → ¬ W m 502 1 2 → False :=
  fun a0 a1 => G3 502 0 1 2 lt12 lt29 a0 a1 rfl

theorem c374 : E m 0 2 3 → W m 502 1 2 → False :=
  fun a0 a1 => G1 502 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c375 : E m 0 2 3 → ¬ W m 502 1 3 → False :=
  fun a0 a1 => G3 502 0 2 3 lt23 lt39 a0 a1 rfl

theorem c376 : ¬ W m 502 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → False :=
  fun a0 a1 a2 => b6 (t := 0) (drops (r := 502) (i := 1) (b := 3) (by decide) (by decide) rfl a0) a1 a2

theorem c377 : W m 502 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b22 (t := 0) (rises (r := 502) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c378 : E m 1 1 3 → ¬ W m 502 2 3 → W m 502 1 1 → False :=
  fun a0 a1 a2 => G3 502 1 1 3 lt13 lt39 a0 a1 a2

theorem c379 : E m 1 2 3 → W m 502 2 2 → ¬ W m 502 1 3 → False :=
  fun a0 a1 a2 => G1 502 1 2 3 lt23 lt39 a0 a1 a2

theorem c380 : W m 502 1 1 → ¬ W m 502 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → False :=
  fun a0 a1 a2 a3 => b6 (t := 1) (drops (r := 502) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c381 : W m 502 1 2 → ¬ W m 502 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b19 (t := 1) (drops (r := 502) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c382 : ¬ W m 502 1 2 → W m 502 2 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b20 (t := 1) (rises (r := 502) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c383 : W m 502 1 3 → ¬ W m 502 2 3 → False :=
  fun a0 a1 => b21 (t := 1) (drops (r := 502) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c384 : ¬ W m 502 1 3 → W m 502 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b22 (t := 1) (rises (r := 502) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c385 : E m 2 1 3 → ¬ W m 502 3 1 → W m 502 2 1 → W m 502 2 3 → False :=
  fun a0 a1 a2 a3 => G2 502 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c386 : E m 2 2 3 → W m 502 3 2 → ¬ W m 502 2 2 → False :=
  fun a0 a1 a2 => G0 502 2 2 3 lt23 lt39 a0 a1 a2

theorem c387 : E m 2 2 3 → W m 502 3 2 → ¬ W m 502 2 3 → False :=
  fun a0 a1 a2 => G1 502 2 2 3 lt23 lt39 a0 a1 a2

theorem c388 : E m 2 2 3 → ¬ W m 502 3 2 → W m 502 2 2 → W m 502 2 3 → False :=
  fun a0 a1 a2 a3 => G2 502 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c389 : ¬ W m 502 2 2 → W m 502 3 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b20 (t := 2) (rises (r := 502) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c390 : ¬ W m 502 2 3 → W m 502 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b22 (t := 2) (rises (r := 502) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c391 : E m 3 2 3 → ¬ W m 502 3 3 → False :=
  fun a0 a1 => G1 502 3 2 3 lt23 lt39 a0 (f18 h) a1

theorem c392 : W m 502 3 1 → ¬ E m 3 1 2 → ¬ E m 3 1 3 → False :=
  fun a0 a1 a2 => b6 (t := 3) (drops (r := 502) (i := 1) (b := 3) (by decide) (by decide) a0 (f19 h)) a1 a2

theorem c393 : ¬ W m 502 3 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b20 (t := 3) (rises (r := 502) (i := 2) (b := 1) (by decide) (by decide) a0 (f18 h)) a1

theorem c394 : E m 0 0 1 → ¬ W m 305 1 1 → False :=
  fun a0 a1 => G3 305 0 0 1 lt01 lt19 a0 a1 rfl

theorem c395 : E m 0 4 5 → ¬ W m 305 1 4 → False :=
  fun a0 a1 => G2 305 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c396 : ¬ W m 305 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b23 (t := 0) (drops (r := 305) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c397 : E m 1 1 4 → ¬ W m 305 2 1 → W m 305 1 1 → W m 305 1 4 → False :=
  fun a0 a1 a2 a3 => G2 305 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c398 : E m 2 1 2 → ¬ W m 305 3 2 → W m 305 2 1 → False :=
  fun a0 a1 a2 => G3 305 2 1 2 lt12 lt29 a0 a1 a2

theorem c399 : E m 3 2 3 → W m 305 3 2 → False :=
  fun a0 a1 => G3 305 3 2 3 lt23 lt39 a0 (f20 h) a1

theorem c400 : E m 0 0 2 → ¬ W m 385 1 2 → False :=
  fun a0 a1 => G3 385 0 0 2 lt02 lt29 a0 a1 rfl

theorem c401 : E m 0 0 3 → ¬ W m 385 1 3 → False :=
  fun a0 a1 => G3 385 0 0 3 lt03 lt39 a0 a1 rfl

theorem c402 : E m 1 1 3 → ¬ W m 385 2 3 → W m 385 1 3 → False :=
  fun a0 a1 a2 => G4 385 1 1 3 lt13 lt39 a0 a1 a2

theorem c403 : E m 1 2 3 → ¬ W m 385 2 3 → W m 385 1 2 → False :=
  fun a0 a1 a2 => G3 385 1 2 3 lt23 lt39 a0 a1 a2

theorem c404 : E m 1 2 3 → ¬ W m 385 2 3 → W m 385 1 3 → False :=
  fun a0 a1 a2 => G4 385 1 2 3 lt23 lt39 a0 a1 a2

theorem c405 : E m 1 2 4 → ¬ W m 385 2 4 → W m 385 1 2 → False :=
  fun a0 a1 a2 => G3 385 1 2 4 lt24 lt49 a0 a1 a2

theorem c406 : E m 2 3 4 → ¬ W m 385 3 4 → W m 385 2 3 → False :=
  fun a0 a1 a2 => G3 385 2 3 4 lt34 lt49 a0 a1 a2

theorem c407 : E m 2 3 5 → ¬ W m 385 3 5 → W m 385 2 3 → False :=
  fun a0 a1 a2 => G3 385 2 3 5 lt35 lt59 a0 a1 a2

theorem c408 : E m 2 4 5 → ¬ W m 385 3 5 → W m 385 2 4 → False :=
  fun a0 a1 a2 => G3 385 2 4 5 lt45 lt59 a0 a1 a2

theorem c409 : W m 385 2 4 → ¬ W m 385 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b24 (t := 2) (drops (r := 385) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c410 : E m 3 4 5 → W m 385 3 4 → False :=
  fun a0 a1 => G3 385 3 4 5 lt45 lt59 a0 (f21 h) a1

theorem c411 : W m 385 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b24 (t := 3) (drops (r := 385) (i := 4) (b := 6) (by decide) (by decide) a0 (f22 h)) a1 a2

theorem c412 : W m 385 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b25 (t := 3) (drops (r := 385) (i := 5) (b := 6) (by decide) (by decide) a0 (f21 h)) a1

theorem c413 : E m 0 1 2 → ¬ W m 146 1 2 → False :=
  fun a0 a1 => G3 146 0 1 2 lt12 lt29 a0 a1 rfl

theorem c414 : E m 0 1 3 → ¬ W m 146 1 3 → False :=
  fun a0 a1 => G3 146 0 1 3 lt13 lt39 a0 a1 rfl

theorem c415 : E m 0 3 4 → ¬ W m 146 1 4 → False :=
  fun a0 a1 => G4 146 0 3 4 lt34 lt49 a0 a1 rfl

theorem c416 : E m 0 4 7 → ¬ W m 146 1 4 → False :=
  fun a0 a1 => G2 146 0 4 7 lt47 lt79 a0 a1 rfl rfl

theorem c417 : ¬ W m 146 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 5 → ¬ E m 0 1 6 → ¬ E m 0 1 7 → ¬ E m 0 1 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b26 (t := 0) (drops (r := 146) (i := 1) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5 a6 a7

theorem c418 : E m 1 1 4 → ¬ W m 146 2 1 → W m 146 1 1 → W m 146 1 4 → False :=
  fun a0 a1 a2 a3 => G2 146 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c419 : E m 1 2 4 → ¬ W m 146 2 2 → W m 146 1 2 → W m 146 1 4 → False :=
  fun a0 a1 a2 a3 => G2 146 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c420 : E m 1 2 4 → ¬ W m 146 2 4 → W m 146 1 2 → False :=
  fun a0 a1 a2 => G3 146 1 2 4 lt24 lt49 a0 a1 a2

theorem c421 : W m 146 1 3 → ¬ W m 146 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → ¬ E m 1 3 7 → ¬ E m 1 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b27 (t := 1) (drops (r := 146) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c422 : E m 2 1 2 → ¬ W m 146 3 2 → W m 146 2 1 → False :=
  fun a0 a1 a2 => G3 146 2 1 2 lt12 lt29 a0 a1 a2

theorem c423 : E m 2 1 4 → ¬ W m 146 3 4 → W m 146 2 4 → False :=
  fun a0 a1 a2 => G4 146 2 1 4 lt14 lt49 a0 a1 a2

theorem c424 : E m 2 2 3 → ¬ W m 146 3 3 → W m 146 2 2 → False :=
  fun a0 a1 a2 => G3 146 2 2 3 lt23 lt39 a0 a1 a2

theorem c425 : E m 2 2 3 → ¬ W m 146 3 3 → W m 146 2 3 → False :=
  fun a0 a1 a2 => G4 146 2 2 3 lt23 lt39 a0 a1 a2

theorem c426 : E m 2 3 4 → ¬ W m 146 3 4 → W m 146 2 3 → False :=
  fun a0 a1 a2 => G3 146 2 3 4 lt34 lt49 a0 a1 a2

theorem c427 : W m 146 2 4 → ¬ W m 146 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → ¬ E m 2 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b28 (t := 2) (drops (r := 146) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c428 : E m 3 1 4 → W m 146 3 4 → False :=
  fun a0 a1 => G4 146 3 1 4 lt14 lt49 a0 (f23 h) a1

theorem c429 : E m 3 2 3 → W m 146 3 2 → False :=
  fun a0 a1 => G3 146 3 2 3 lt23 lt39 a0 (f24 h) a1

theorem c430 : E m 3 3 4 → W m 146 3 3 → False :=
  fun a0 a1 => G3 146 3 3 4 lt34 lt49 a0 (f23 h) a1

theorem c431 : E m 3 3 4 → W m 146 3 4 → False :=
  fun a0 a1 => G4 146 3 3 4 lt34 lt49 a0 (f23 h) a1

theorem c432 : E m 3 4 5 → W m 146 3 4 → False :=
  fun a0 a1 => G3 146 3 4 5 lt45 lt59 a0 (f25 h) a1

theorem c433 : E m 0 1 3 → W m 501 1 1 → False :=
  fun a0 a1 => G0 501 0 1 3 lt13 lt39 a0 a1 bitZero

theorem c434 : E m 0 1 3 → W m 501 1 3 → False :=
  fun a0 a1 => G5 501 0 1 3 lt13 lt39 a0 a1 bitZero bitZero

theorem c435 : E m 0 2 3 → W m 501 1 2 → False :=
  fun a0 a1 => G1 501 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c436 : E m 0 2 3 → ¬ W m 501 1 3 → False :=
  fun a0 a1 => G3 501 0 2 3 lt23 lt39 a0 a1 rfl

theorem c437 : ¬ W m 501 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → False :=
  fun a0 a1 a2 a3 => b2 (t := 0) (drops (r := 501) (i := 0) (b := 3) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c438 : W m 501 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b8 (t := 0) (rises (r := 501) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c439 : ¬ W m 501 1 2 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b19 (t := 0) (drops (r := 501) (i := 2) (b := 3) (by decide) (by decide) rfl a0) a1

theorem c440 : W m 501 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b4 (t := 0) (rises (r := 501) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c441 : E m 1 0 1 → W m 501 2 0 → ¬ W m 501 1 1 → False :=
  fun a0 a1 a2 => G1 501 1 0 1 lt01 lt19 a0 a1 a2

theorem c442 : E m 1 1 2 → W m 501 2 1 → ¬ W m 501 1 1 → False :=
  fun a0 a1 a2 => G0 501 1 1 2 lt12 lt29 a0 a1 a2

theorem c443 : E m 1 1 2 → W m 501 2 2 → ¬ W m 501 1 1 → ¬ W m 501 1 2 → False :=
  fun a0 a1 a2 a3 => G5 501 1 1 2 lt12 lt29 a0 a1 a2 a3

theorem c444 : E m 1 1 3 → W m 501 2 1 → ¬ W m 501 1 3 → False :=
  fun a0 a1 a2 => G1 501 1 1 3 lt13 lt39 a0 a1 a2

theorem c445 : E m 1 1 3 → W m 501 2 3 → ¬ W m 501 1 1 → ¬ W m 501 1 3 → False :=
  fun a0 a1 a2 a3 => G5 501 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c446 : E m 1 2 3 → W m 501 2 2 → ¬ W m 501 1 3 → False :=
  fun a0 a1 a2 => G1 501 1 2 3 lt23 lt39 a0 a1 a2

theorem c447 : E m 1 2 3 → ¬ W m 501 2 3 → W m 501 1 2 → False :=
  fun a0 a1 a2 => G3 501 1 2 3 lt23 lt39 a0 a1 a2

theorem c448 : W m 501 1 0 → ¬ W m 501 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → ¬ E m 1 0 3 → False :=
  fun a0 a1 a2 a3 a4 => b2 (t := 1) (drops (r := 501) (i := 0) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c449 : ¬ W m 501 1 1 → W m 501 2 1 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b8 (t := 1) (rises (r := 501) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c450 : W m 501 1 3 → ¬ W m 501 2 3 → False :=
  fun a0 a1 => b21 (t := 1) (drops (r := 501) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c451 : ¬ W m 501 1 3 → W m 501 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 1) (rises (r := 501) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c452 : E m 2 0 1 → ¬ W m 501 3 1 → W m 501 2 0 → False :=
  fun a0 a1 a2 => G3 501 2 0 1 lt01 lt19 a0 a1 a2

theorem c453 : E m 2 0 3 → ¬ W m 501 3 0 → W m 501 2 0 → W m 501 2 3 → False :=
  fun a0 a1 a2 a3 => G2 501 2 0 3 lt03 lt39 a0 a1 a2 a3

theorem c454 : E m 2 1 2 → W m 501 3 2 → ¬ W m 501 2 1 → ¬ W m 501 2 2 → False :=
  fun a0 a1 a2 a3 => G5 501 2 1 2 lt12 lt29 a0 a1 a2 a3

theorem c455 : E m 2 1 3 → W m 501 3 3 → ¬ W m 501 2 1 → ¬ W m 501 2 3 → False :=
  fun a0 a1 a2 a3 => G5 501 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c456 : E m 2 2 3 → W m 501 3 2 → ¬ W m 501 2 3 → False :=
  fun a0 a1 a2 => G1 501 2 2 3 lt23 lt39 a0 a1 a2

theorem c457 : ¬ W m 501 2 0 → W m 501 3 0 → False :=
  fun a0 a1 => b5 (t := 2) (rises (r := 501) (i := 0) (b := 0) (by decide) (by decide) a0 a1)

theorem c458 : ¬ W m 501 2 2 → W m 501 3 2 → ¬ E m 2 0 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 a3 => b3 (t := 2) (rises (r := 501) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c459 : ¬ W m 501 2 3 → W m 501 3 3 → ¬ E m 2 0 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 2) (rises (r := 501) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c460 : E m 3 0 1 → W m 501 3 0 → False :=
  fun a0 a1 => G3 501 3 0 1 lt01 lt19 a0 (f26 h) a1

theorem c461 : E m 3 0 2 → ¬ W m 501 3 0 → ¬ W m 501 3 2 → False :=
  fun a0 a1 a2 => G5 501 3 0 2 lt02 lt29 a0 (f27 h) a1 a2

theorem c462 : E m 3 2 3 → ¬ W m 501 3 2 → False :=
  fun a0 a1 => G0 501 3 2 3 lt23 lt39 a0 (f27 h) a1

theorem c463 : E m 3 2 3 → ¬ W m 501 3 3 → False :=
  fun a0 a1 => G1 501 3 2 3 lt23 lt39 a0 (f27 h) a1

theorem c464 : W m 501 3 1 → ¬ E m 3 1 2 → ¬ E m 3 1 3 → False :=
  fun a0 a1 a2 => b6 (t := 3) (drops (r := 501) (i := 1) (b := 3) (by decide) (by decide) a0 (f26 h)) a1 a2

theorem c465 : ¬ W m 501 3 2 → ¬ E m 3 0 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 a2 => b3 (t := 3) (rises (r := 501) (i := 2) (b := 0) (by decide) (by decide) a0 (f27 h)) a1 a2

theorem c466 : E m 0 1 3 → ¬ W m 186 1 1 → False :=
  fun a0 a1 => G2 186 0 1 3 lt13 lt39 a0 a1 rfl rfl

theorem c467 : E m 0 1 3 → ¬ W m 186 1 3 → False :=
  fun a0 a1 => G3 186 0 1 3 lt13 lt39 a0 a1 rfl

theorem c468 : E m 0 3 4 → ¬ W m 186 1 3 → False :=
  fun a0 a1 => G2 186 0 3 4 lt34 lt49 a0 a1 rfl rfl

theorem c469 : E m 0 3 4 → ¬ W m 186 1 4 → False :=
  fun a0 a1 => G3 186 0 3 4 lt34 lt49 a0 a1 rfl

theorem c470 : E m 0 4 5 → ¬ W m 186 1 4 → False :=
  fun a0 a1 => G2 186 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c471 : E m 0 4 7 → ¬ W m 186 1 4 → False :=
  fun a0 a1 => G2 186 0 4 7 lt47 lt79 a0 a1 rfl rfl

theorem c472 : ¬ W m 186 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → ¬ E m 0 3 7 → ¬ E m 0 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b27 (t := 0) (drops (r := 186) (i := 3) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c473 : E m 1 1 2 → ¬ W m 186 2 2 → W m 186 1 1 → False :=
  fun a0 a1 a2 => G3 186 1 1 2 lt12 lt29 a0 a1 a2

theorem c474 : E m 1 1 3 → ¬ W m 186 2 3 → W m 186 1 3 → False :=
  fun a0 a1 a2 => G4 186 1 1 3 lt13 lt39 a0 a1 a2

theorem c475 : E m 1 2 3 → ¬ W m 186 2 3 → W m 186 1 3 → False :=
  fun a0 a1 a2 => G4 186 1 2 3 lt23 lt39 a0 a1 a2

theorem c476 : E m 1 3 4 → ¬ W m 186 2 3 → W m 186 1 3 → W m 186 1 4 → False :=
  fun a0 a1 a2 a3 => G2 186 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c477 : W m 186 1 1 → ¬ W m 186 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → ¬ E m 1 1 5 → ¬ E m 1 1 6 → ¬ E m 1 1 7 → ¬ E m 1 1 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => b26 (t := 1) (drops (r := 186) (i := 1) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7 a8

theorem c478 : W m 186 1 3 → ¬ W m 186 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → ¬ E m 1 3 7 → ¬ E m 1 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b27 (t := 1) (drops (r := 186) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c479 : E m 2 1 3 → ¬ W m 186 3 1 → W m 186 2 1 → W m 186 2 3 → False :=
  fun a0 a1 a2 a3 => G2 186 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c480 : E m 2 1 3 → ¬ W m 186 3 3 → W m 186 2 3 → False :=
  fun a0 a1 a2 => G4 186 2 1 3 lt13 lt39 a0 a1 a2

theorem c481 : E m 2 2 3 → ¬ W m 186 3 3 → W m 186 2 2 → False :=
  fun a0 a1 a2 => G3 186 2 2 3 lt23 lt39 a0 a1 a2

theorem c482 : E m 2 2 3 → ¬ W m 186 3 3 → W m 186 2 3 → False :=
  fun a0 a1 a2 => G4 186 2 2 3 lt23 lt39 a0 a1 a2

theorem c483 : W m 186 2 2 → ¬ W m 186 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → ¬ E m 2 2 7 → ¬ E m 2 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b29 (t := 2) (drops (r := 186) (i := 2) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c484 : W m 186 2 3 → ¬ W m 186 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → ¬ E m 2 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b27 (t := 2) (drops (r := 186) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c485 : E m 3 1 2 → W m 186 3 1 → False :=
  fun a0 a1 => G3 186 3 1 2 lt12 lt29 a0 (f28 h) a1

theorem c486 : E m 3 1 3 → W m 186 3 3 → False :=
  fun a0 a1 => G4 186 3 1 3 lt13 lt39 a0 (f29 h) a1

theorem c487 : E m 3 2 3 → W m 186 3 2 → False :=
  fun a0 a1 => G3 186 3 2 3 lt23 lt39 a0 (f29 h) a1

theorem c488 : E m 3 2 3 → W m 186 3 3 → False :=
  fun a0 a1 => G4 186 3 2 3 lt23 lt39 a0 (f29 h) a1

theorem c489 : E m 0 1 3 → ¬ W m 466 1 3 → False :=
  fun a0 a1 => G3 466 0 1 3 lt13 lt39 a0 a1 rfl

theorem c490 : ¬ W m 466 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b12 (t := 0) (drops (r := 466) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c491 : E m 1 3 4 → ¬ W m 466 2 3 → W m 466 1 3 → W m 466 1 4 → False :=
  fun a0 a1 a2 a3 => G2 466 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c492 : W m 466 2 3 → ¬ W m 466 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b11 (t := 2) (drops (r := 466) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c493 : E m 3 2 3 → W m 466 3 3 → False :=
  fun a0 a1 => G4 466 3 2 3 lt23 lt39 a0 (f30 h) a1

theorem c494 : E m 0 0 4 → ¬ W m 467 1 0 → False :=
  fun a0 a1 => G2 467 0 0 4 lt04 lt49 a0 a1 rfl rfl

theorem c495 : E m 0 0 4 → ¬ W m 467 1 4 → False :=
  fun a0 a1 => G3 467 0 0 4 lt04 lt49 a0 a1 rfl

theorem c496 : E m 0 1 2 → ¬ W m 467 1 2 → False :=
  fun a0 a1 => G3 467 0 1 2 lt12 lt29 a0 a1 rfl

theorem c497 : E m 0 4 5 → W m 467 1 4 → False :=
  fun a0 a1 => G1 467 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c498 : W m 467 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b3 (t := 0) (rises (r := 467) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c499 : E m 1 0 3 → ¬ W m 467 2 3 → W m 467 1 0 → False :=
  fun a0 a1 a2 => G3 467 1 0 3 lt03 lt39 a0 a1 a2

theorem c500 : E m 1 2 4 → ¬ W m 467 2 2 → W m 467 1 2 → W m 467 1 4 → False :=
  fun a0 a1 a2 a3 => G2 467 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c501 : E m 1 2 4 → W m 467 2 4 → ¬ W m 467 1 2 → ¬ W m 467 1 4 → False :=
  fun a0 a1 a2 a3 => G5 467 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c502 : E m 2 2 3 → ¬ W m 467 3 2 → W m 467 2 2 → W m 467 2 3 → False :=
  fun a0 a1 a2 a3 => G2 467 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c503 : ¬ W m 467 2 4 → W m 467 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b30 (t := 2) (rises (r := 467) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c504 : E m 3 1 2 → W m 467 3 2 → False :=
  fun a0 a1 => G4 467 3 1 2 lt12 lt29 a0 (f31 h) a1

theorem c505 : E m 3 3 4 → ¬ W m 467 3 4 → False :=
  fun a0 a1 => G1 467 3 3 4 lt34 lt49 a0 (f32 h) a1

theorem c506 : E m 0 0 3 → ¬ W m 373 1 3 → False :=
  fun a0 a1 => G3 373 0 0 3 lt03 lt39 a0 a1 rfl

theorem c507 : E m 0 2 4 → ¬ W m 373 1 2 → False :=
  fun a0 a1 => G2 373 0 2 4 lt24 lt49 a0 a1 rfl rfl

theorem c508 : E m 0 2 4 → ¬ W m 373 1 4 → False :=
  fun a0 a1 => G3 373 0 2 4 lt24 lt49 a0 a1 rfl

theorem c509 : E m 1 1 2 → ¬ W m 373 2 2 → W m 373 1 2 → False :=
  fun a0 a1 a2 => G4 373 1 1 2 lt12 lt29 a0 a1 a2

theorem c510 : E m 1 3 4 → ¬ W m 373 2 3 → W m 373 1 3 → W m 373 1 4 → False :=
  fun a0 a1 a2 a3 => G2 373 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c511 : E m 2 2 3 → ¬ W m 373 3 2 → W m 373 2 2 → W m 373 2 3 → False :=
  fun a0 a1 a2 a3 => G2 373 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c512 : E m 3 1 2 → W m 373 3 2 → False :=
  fun a0 a1 => G4 373 3 1 2 lt12 lt29 a0 (f33 h) a1

theorem c513 : ¬ W m 506 1 1 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b9 (t := 0) (drops (r := 506) (i := 1) (b := 2) (by decide) (by decide) rfl a0) a1

theorem c514 : W m 506 1 1 → ¬ W m 506 2 1 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b9 (t := 1) (drops (r := 506) (i := 1) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c515 : W m 506 2 1 → ¬ W m 506 3 1 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b9 (t := 2) (drops (r := 506) (i := 1) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c516 : W m 506 3 1 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b9 (t := 3) (drops (r := 506) (i := 1) (b := 2) (by decide) (by decide) a0 (f34 h)) a1

theorem c517 : E m 0 2 3 → ¬ W m 420 1 3 → False :=
  fun a0 a1 => G3 420 0 2 3 lt23 lt39 a0 a1 rfl

theorem c518 : E m 0 2 5 → ¬ W m 420 1 2 → False :=
  fun a0 a1 => G2 420 0 2 5 lt25 lt59 a0 a1 rfl rfl

theorem c519 : ¬ W m 420 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → False :=
  fun a0 a1 a2 a3 a4 => b0 (t := 0) (drops (r := 420) (i := 2) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c520 : ¬ W m 420 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b25 (t := 0) (drops (r := 420) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c521 : E m 1 2 3 → ¬ W m 420 2 3 → W m 420 1 2 → False :=
  fun a0 a1 a2 => G3 420 1 2 3 lt23 lt39 a0 a1 a2

theorem c522 : E m 1 2 5 → ¬ W m 420 2 2 → W m 420 1 2 → W m 420 1 5 → False :=
  fun a0 a1 a2 a3 => G2 420 1 2 5 lt25 lt59 a0 a1 a2 a3

theorem c523 : W m 420 1 2 → ¬ W m 420 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b0 (t := 1) (drops (r := 420) (i := 2) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c524 : W m 420 1 3 → ¬ W m 420 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b1 (t := 1) (drops (r := 420) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c525 : E m 2 2 3 → ¬ W m 420 3 3 → W m 420 2 2 → False :=
  fun a0 a1 a2 => G3 420 2 2 3 lt23 lt39 a0 a1 a2

theorem c526 : E m 2 3 4 → ¬ W m 420 3 4 → W m 420 2 3 → False :=
  fun a0 a1 a2 => G3 420 2 3 4 lt34 lt49 a0 a1 a2

theorem c527 : W m 420 2 3 → ¬ W m 420 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b1 (t := 2) (drops (r := 420) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c528 : E m 3 2 4 → W m 420 3 4 → False :=
  fun a0 a1 => G4 420 3 2 4 lt24 lt49 a0 (f35 h) a1

theorem c529 : E m 3 3 4 → W m 420 3 3 → False :=
  fun a0 a1 => G3 420 3 3 4 lt34 lt49 a0 (f35 h) a1

theorem c530 : E m 0 2 3 → ¬ W m 484 1 3 → False :=
  fun a0 a1 => G3 484 0 2 3 lt23 lt39 a0 a1 rfl

theorem c531 : E m 0 3 4 → W m 484 1 4 → False :=
  fun a0 a1 => G5 484 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c532 : ¬ W m 484 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b14 (t := 0) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c533 : W m 484 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b18 (t := 0) (rises (r := 484) (i := 3) (b := 2) (by decide) (by decide) bitZero a0) a1

theorem c534 : W m 484 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b17 (t := 0) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c535 : E m 1 2 3 → W m 484 2 2 → ¬ W m 484 1 3 → False :=
  fun a0 a1 a2 => G1 484 1 2 3 lt23 lt39 a0 a1 a2

theorem c536 : E m 1 2 3 → ¬ W m 484 2 3 → W m 484 1 2 → False :=
  fun a0 a1 a2 => G3 484 1 2 3 lt23 lt39 a0 a1 a2

theorem c537 : E m 1 3 4 → ¬ W m 484 2 4 → W m 484 1 3 → False :=
  fun a0 a1 a2 => G3 484 1 3 4 lt34 lt49 a0 a1 a2

theorem c538 : E m 1 3 4 → W m 484 2 4 → ¬ W m 484 1 3 → ¬ W m 484 1 4 → False :=
  fun a0 a1 a2 a3 => G5 484 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c539 : W m 484 1 2 → ¬ W m 484 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b14 (t := 1) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c540 : W m 484 1 3 → ¬ W m 484 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b16 (t := 1) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c541 : ¬ W m 484 1 4 → W m 484 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b17 (t := 1) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c542 : E m 2 2 3 → ¬ W m 484 3 3 → W m 484 2 2 → False :=
  fun a0 a1 a2 => G3 484 2 2 3 lt23 lt39 a0 a1 a2

theorem c543 : ¬ W m 484 2 2 → W m 484 3 2 → False :=
  fun a0 a1 => b31 (t := 2) (rises (r := 484) (i := 2) (b := 2) (by decide) (by decide) a0 a1)

theorem c544 : W m 484 2 3 → ¬ W m 484 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b16 (t := 2) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c545 : ¬ W m 484 2 4 → W m 484 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b17 (t := 2) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c546 : E m 3 2 3 → W m 484 3 3 → False :=
  fun a0 a1 => G4 484 3 2 3 lt23 lt39 a0 (f36 h) a1

theorem c547 : E m 3 2 4 → ¬ W m 484 3 2 → ¬ W m 484 3 4 → False :=
  fun a0 a1 a2 => G5 484 3 2 4 lt24 lt49 a0 (f37 h) a1 a2

theorem c548 : W m 484 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b16 (t := 3) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 (f36 h)) a1

theorem c549 : ¬ W m 484 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b17 (t := 3) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 (f37 h)) a1 a2

theorem c550 : E m 0 0 2 → ¬ W m 493 1 0 → False :=
  fun a0 a1 => G2 493 0 0 2 lt02 lt29 a0 a1 rfl rfl

theorem c551 : E m 0 1 3 → ¬ W m 493 1 3 → False :=
  fun a0 a1 => G4 493 0 1 3 lt13 lt39 a0 a1 rfl

theorem c552 : E m 0 3 4 → W m 493 1 3 → False :=
  fun a0 a1 => G1 493 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c553 : W m 493 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b8 (t := 0) (rises (r := 493) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c554 : E m 1 0 3 → ¬ W m 493 2 0 → W m 493 1 0 → W m 493 1 3 → False :=
  fun a0 a1 a2 a3 => G2 493 1 0 3 lt03 lt39 a0 a1 a2 a3

theorem c555 : E m 1 1 3 → W m 493 2 3 → ¬ W m 493 1 1 → ¬ W m 493 1 3 → False :=
  fun a0 a1 a2 a3 => G5 493 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c556 : E m 2 0 1 → ¬ W m 493 3 1 → W m 493 2 0 → False :=
  fun a0 a1 a2 => G3 493 2 0 1 lt01 lt19 a0 a1 a2

theorem c557 : ¬ W m 493 2 3 → W m 493 3 3 → ¬ E m 2 0 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 2) (rises (r := 493) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c558 : E m 3 2 3 → ¬ W m 493 3 3 → False :=
  fun a0 a1 => G1 493 3 2 3 lt23 lt39 a0 (f38 h) a1

theorem c559 : W m 493 3 1 → ¬ E m 3 1 2 → ¬ E m 3 1 3 → ¬ E m 3 1 4 → False :=
  fun a0 a1 a2 a3 => b15 (t := 3) (drops (r := 493) (i := 1) (b := 4) (by decide) (by decide) a0 (f39 h)) a1 a2 a3

theorem c560 : ¬ W m 500 1 2 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b19 (t := 0) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) rfl a0) a1

theorem c561 : W m 500 1 2 → ¬ W m 500 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b19 (t := 1) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c562 : W m 500 2 2 → ¬ W m 500 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b19 (t := 2) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c563 : W m 500 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b19 (t := 3) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 (f40 h)) a1

theorem c564 : E m 0 0 1 → ¬ W m 489 1 1 → False :=
  fun a0 a1 => G3 489 0 0 1 lt01 lt19 a0 a1 rfl

theorem c565 : E m 0 0 2 → ¬ W m 489 1 2 → False :=
  fun a0 a1 => G3 489 0 0 2 lt02 lt29 a0 a1 rfl

theorem c566 : E m 0 0 3 → ¬ W m 489 1 0 → False :=
  fun a0 a1 => G2 489 0 0 3 lt03 lt39 a0 a1 rfl rfl

theorem c567 : E m 0 0 3 → ¬ W m 489 1 3 → False :=
  fun a0 a1 => G3 489 0 0 3 lt03 lt39 a0 a1 rfl

theorem c568 : E m 0 1 2 → W m 489 1 2 → False :=
  fun a0 a1 => G5 489 0 1 2 lt12 lt29 a0 a1 bitZero bitZero

theorem c569 : E m 0 1 3 → ¬ W m 489 1 3 → False :=
  fun a0 a1 => G4 489 0 1 3 lt13 lt39 a0 a1 rfl

theorem c570 : E m 0 3 4 → W m 489 1 3 → False :=
  fun a0 a1 => G1 489 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c571 : ¬ W m 489 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → False :=
  fun a0 a1 a2 a3 a4 => b13 (t := 0) (drops (r := 489) (i := 0) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c572 : ¬ W m 489 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b16 (t := 0) (drops (r := 489) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c573 : W m 489 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b30 (t := 0) (rises (r := 489) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c574 : E m 1 0 1 → ¬ W m 489 2 1 → W m 489 1 0 → False :=
  fun a0 a1 a2 => G3 489 1 0 1 lt01 lt19 a0 a1 a2

theorem c575 : E m 1 0 3 → ¬ W m 489 2 0 → W m 489 1 0 → W m 489 1 3 → False :=
  fun a0 a1 a2 a3 => G2 489 1 0 3 lt03 lt39 a0 a1 a2 a3

theorem c576 : E m 1 1 3 → ¬ W m 489 2 1 → W m 489 1 1 → W m 489 1 3 → False :=
  fun a0 a1 a2 a3 => G2 489 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c577 : E m 1 2 3 → ¬ W m 489 2 2 → W m 489 1 2 → W m 489 1 3 → False :=
  fun a0 a1 a2 a3 => G2 489 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c578 : E m 1 2 3 → ¬ W m 489 2 3 → W m 489 1 3 → False :=
  fun a0 a1 a2 => G4 489 1 2 3 lt23 lt39 a0 a1 a2

theorem c579 : E m 1 2 3 → W m 489 2 3 → ¬ W m 489 1 2 → ¬ W m 489 1 3 → False :=
  fun a0 a1 a2 a3 => G5 489 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c580 : E m 1 2 4 → W m 489 2 4 → ¬ W m 489 1 2 → ¬ W m 489 1 4 → False :=
  fun a0 a1 a2 a3 => G5 489 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c581 : E m 1 3 4 → W m 489 2 3 → ¬ W m 489 1 4 → False :=
  fun a0 a1 a2 => G1 489 1 3 4 lt34 lt49 a0 a1 a2

theorem c582 : ¬ W m 489 1 2 → W m 489 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b3 (t := 1) (rises (r := 489) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c583 : ¬ W m 489 1 3 → W m 489 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 1) (rises (r := 489) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c584 : E m 2 0 1 → ¬ W m 489 3 1 → W m 489 2 0 → False :=
  fun a0 a1 a2 => G3 489 2 0 1 lt01 lt19 a0 a1 a2

theorem c585 : E m 2 1 3 → ¬ W m 489 3 1 → W m 489 2 1 → W m 489 2 3 → False :=
  fun a0 a1 a2 a3 => G2 489 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c586 : E m 2 2 3 → W m 489 3 3 → ¬ W m 489 2 2 → ¬ W m 489 2 3 → False :=
  fun a0 a1 a2 a3 => G5 489 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c587 : W m 489 2 1 → ¬ W m 489 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → ¬ E m 2 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b15 (t := 2) (drops (r := 489) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c588 : W m 489 2 2 → ¬ W m 489 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b14 (t := 2) (drops (r := 489) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c589 : ¬ W m 489 2 3 → W m 489 3 3 → ¬ E m 2 0 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 2) (rises (r := 489) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c590 : ¬ W m 489 2 4 → W m 489 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b30 (t := 2) (rises (r := 489) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c591 : E m 3 1 2 → W m 489 3 1 → False :=
  fun a0 a1 => G3 489 3 1 2 lt12 lt29 a0 (f41 h) a1

theorem c592 : E m 3 3 4 → ¬ W m 489 3 3 → False :=
  fun a0 a1 => G0 489 3 3 4 lt34 lt49 a0 (f42 h) a1

theorem c593 : E m 3 3 4 → ¬ W m 489 3 4 → False :=
  fun a0 a1 => G1 489 3 3 4 lt34 lt49 a0 (f42 h) a1

theorem c594 : W m 489 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → False :=
  fun a0 a1 a2 => b14 (t := 3) (drops (r := 489) (i := 2) (b := 4) (by decide) (by decide) a0 (f41 h)) a1 a2

theorem c595 : E m 0 2 5 → ¬ W m 356 1 2 → False :=
  fun a0 a1 => G2 356 0 2 5 lt25 lt59 a0 a1 rfl rfl

theorem c596 : E m 0 2 6 → ¬ W m 356 1 2 → False :=
  fun a0 a1 => G2 356 0 2 6 lt26 lt69 a0 a1 rfl rfl

theorem c597 : E m 0 5 6 → ¬ W m 356 1 5 → False :=
  fun a0 a1 => G2 356 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c598 : ¬ W m 356 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → ¬ E m 0 2 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b32 (t := 0) (drops (r := 356) (i := 2) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c599 : E m 1 2 3 → ¬ W m 356 2 3 → W m 356 1 2 → False :=
  fun a0 a1 a2 => G3 356 1 2 3 lt23 lt39 a0 a1 a2

theorem c600 : E m 1 2 5 → ¬ W m 356 2 2 → W m 356 1 2 → W m 356 1 5 → False :=
  fun a0 a1 a2 a3 => G2 356 1 2 5 lt25 lt59 a0 a1 a2 a3

theorem c601 : W m 356 1 2 → ¬ W m 356 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → ¬ E m 1 2 7 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b32 (t := 1) (drops (r := 356) (i := 2) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c602 : E m 2 2 3 → ¬ W m 356 3 3 → W m 356 2 2 → False :=
  fun a0 a1 a2 => G3 356 2 2 3 lt23 lt39 a0 a1 a2

theorem c603 : W m 356 2 3 → ¬ W m 356 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b33 (t := 2) (drops (r := 356) (i := 3) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c604 : E m 3 3 4 → W m 356 3 3 → False :=
  fun a0 a1 => G3 356 3 3 4 lt34 lt49 a0 (f43 h) a1

theorem c605 : E m 0 4 6 → W m 435 1 4 → False :=
  fun a0 a1 => G1 435 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c606 : W m 435 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b3 (t := 0) (rises (r := 435) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c607 : E m 1 2 4 → W m 435 2 4 → ¬ W m 435 1 2 → ¬ W m 435 1 4 → False :=
  fun a0 a1 a2 a3 => G5 435 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c608 : ¬ W m 435 2 4 → W m 435 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b30 (t := 2) (rises (r := 435) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c609 : E m 3 3 4 → ¬ W m 435 3 4 → False :=
  fun a0 a1 => G1 435 3 3 4 lt34 lt49 a0 (f44 h) a1

theorem c610 : E m 0 2 4 → ¬ W m 308 1 2 → False :=
  fun a0 a1 => G2 308 0 2 4 lt24 lt49 a0 a1 rfl rfl

theorem c611 : E m 1 2 3 → ¬ W m 308 2 3 → W m 308 1 2 → False :=
  fun a0 a1 a2 => G3 308 1 2 3 lt23 lt39 a0 a1 a2

theorem c612 : W m 308 1 2 → ¬ W m 308 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → ¬ E m 1 2 7 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b32 (t := 1) (drops (r := 308) (i := 2) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c613 : E m 2 2 3 → ¬ W m 308 3 3 → W m 308 2 2 → False :=
  fun a0 a1 a2 => G3 308 2 2 3 lt23 lt39 a0 a1 a2

theorem c614 : W m 308 2 3 → ¬ W m 308 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b33 (t := 2) (drops (r := 308) (i := 3) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c615 : E m 3 3 4 → W m 308 3 3 → False :=
  fun a0 a1 => G3 308 3 3 4 lt34 lt49 a0 (f45 h) a1

theorem c616 : E m 0 0 1 → ¬ W m 403 1 0 → False :=
  fun a0 a1 => G2 403 0 0 1 lt01 lt19 a0 a1 rfl rfl

theorem c617 : E m 0 0 2 → ¬ W m 403 1 2 → False :=
  fun a0 a1 => G3 403 0 0 2 lt02 lt29 a0 a1 rfl

theorem c618 : E m 0 3 4 → ¬ W m 403 1 4 → False :=
  fun a0 a1 => G4 403 0 3 4 lt34 lt49 a0 a1 rfl

theorem c619 : E m 1 0 2 → ¬ W m 403 2 2 → W m 403 1 0 → False :=
  fun a0 a1 a2 => G3 403 1 0 2 lt02 lt29 a0 a1 a2

theorem c620 : E m 1 2 4 → ¬ W m 403 2 2 → W m 403 1 2 → W m 403 1 4 → False :=
  fun a0 a1 a2 a3 => G2 403 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c621 : E m 2 1 2 → ¬ W m 403 3 2 → W m 403 2 2 → False :=
  fun a0 a1 a2 => G4 403 2 1 2 lt12 lt29 a0 a1 a2

theorem c622 : E m 2 2 3 → ¬ W m 403 3 3 → W m 403 2 2 → False :=
  fun a0 a1 a2 => G3 403 2 2 3 lt23 lt39 a0 a1 a2

theorem c623 : E m 3 2 3 → W m 403 3 2 → False :=
  fun a0 a1 => G3 403 3 2 3 lt23 lt39 a0 (f46 h) a1

theorem c624 : W m 403 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → ¬ E m 3 3 6 → False :=
  fun a0 a1 a2 a3 => b1 (t := 3) (drops (r := 403) (i := 3) (b := 6) (by decide) (by decide) a0 (f46 h)) a1 a2 a3

theorem c625 : E m 0 0 2 → ¬ W m 257 1 2 → False :=
  fun a0 a1 => G3 257 0 0 2 lt02 lt29 a0 a1 rfl

theorem c626 : E m 0 0 3 → ¬ W m 257 1 3 → False :=
  fun a0 a1 => G3 257 0 0 3 lt03 lt39 a0 a1 rfl

theorem c627 : E m 1 1 3 → ¬ W m 257 2 3 → W m 257 1 3 → False :=
  fun a0 a1 a2 => G4 257 1 1 3 lt13 lt39 a0 a1 a2

theorem c628 : E m 1 2 3 → ¬ W m 257 2 3 → W m 257 1 2 → False :=
  fun a0 a1 a2 => G3 257 1 2 3 lt23 lt39 a0 a1 a2

theorem c629 : E m 1 2 3 → ¬ W m 257 2 3 → W m 257 1 3 → False :=
  fun a0 a1 a2 => G4 257 1 2 3 lt23 lt39 a0 a1 a2

theorem c630 : E m 1 2 4 → ¬ W m 257 2 4 → W m 257 1 2 → False :=
  fun a0 a1 a2 => G3 257 1 2 4 lt24 lt49 a0 a1 a2

theorem c631 : E m 2 3 4 → ¬ W m 257 3 4 → W m 257 2 3 → False :=
  fun a0 a1 a2 => G3 257 2 3 4 lt34 lt49 a0 a1 a2

theorem c632 : E m 2 3 5 → ¬ W m 257 3 5 → W m 257 2 3 → False :=
  fun a0 a1 a2 => G3 257 2 3 5 lt35 lt59 a0 a1 a2

theorem c633 : E m 2 4 5 → ¬ W m 257 3 5 → W m 257 2 4 → False :=
  fun a0 a1 a2 => G3 257 2 4 5 lt45 lt59 a0 a1 a2

theorem c634 : E m 2 4 6 → ¬ W m 257 3 6 → W m 257 2 4 → False :=
  fun a0 a1 a2 => G3 257 2 4 6 lt46 lt69 a0 a1 a2

theorem c635 : E m 3 3 6 → W m 257 3 6 → False :=
  fun a0 a1 => G4 257 3 3 6 lt36 lt69 a0 (f47 h) a1

theorem c636 : E m 3 4 6 → W m 257 3 4 → False :=
  fun a0 a1 => G3 257 3 4 6 lt46 lt69 a0 (f47 h) a1

theorem c637 : E m 3 5 6 → W m 257 3 5 → False :=
  fun a0 a1 => G3 257 3 5 6 lt56 lt69 a0 (f47 h) a1

theorem c638 : E m 0 2 3 → ¬ W m 444 1 2 → False :=
  fun a0 a1 => G2 444 0 2 3 lt23 lt39 a0 a1 rfl rfl

theorem c639 : E m 0 4 5 → ¬ W m 444 1 4 → False :=
  fun a0 a1 => G2 444 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c640 : ¬ W m 444 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b24 (t := 0) (drops (r := 444) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c641 : E m 1 2 4 → ¬ W m 444 2 2 → W m 444 1 2 → W m 444 1 4 → False :=
  fun a0 a1 a2 a3 => G2 444 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c642 : W m 444 2 2 → ¬ W m 444 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b0 (t := 2) (drops (r := 444) (i := 2) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c643 : W m 444 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → ¬ E m 3 2 5 → ¬ E m 3 2 6 → False :=
  fun a0 a1 a2 a3 a4 => b0 (t := 3) (drops (r := 444) (i := 2) (b := 6) (by decide) (by decide) a0 (f48 h)) a1 a2 a3 a4

theorem c644 : E m 0 0 3 → ¬ W m 425 1 0 → False :=
  fun a0 a1 => G2 425 0 0 3 lt03 lt39 a0 a1 rfl rfl

theorem c645 : ¬ W m 425 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → ¬ E m 0 0 5 → ¬ E m 0 0 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b34 (t := 0) (drops (r := 425) (i := 0) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5 a6

theorem c646 : E m 1 0 1 → ¬ W m 425 2 1 → W m 425 1 0 → False :=
  fun a0 a1 a2 => G3 425 1 0 1 lt01 lt19 a0 a1 a2

theorem c647 : E m 2 1 2 → ¬ W m 425 3 2 → W m 425 2 1 → False :=
  fun a0 a1 a2 => G3 425 2 1 2 lt12 lt29 a0 a1 a2

theorem c648 : E m 3 2 3 → W m 425 3 2 → False :=
  fun a0 a1 => G3 425 3 2 3 lt23 lt39 a0 (f49 h) a1

theorem c649 : E m 0 1 2 → ¬ W m 438 1 1 → False :=
  fun a0 a1 => G2 438 0 1 2 lt12 lt29 a0 a1 rfl rfl

theorem c650 : E m 0 1 2 → ¬ W m 438 1 2 → False :=
  fun a0 a1 => G3 438 0 1 2 lt12 lt29 a0 a1 rfl

theorem c651 : E m 0 1 3 → ¬ W m 438 1 3 → False :=
  fun a0 a1 => G3 438 0 1 3 lt13 lt39 a0 a1 rfl

theorem c652 : E m 0 2 4 → ¬ W m 438 1 2 → False :=
  fun a0 a1 => G2 438 0 2 4 lt24 lt49 a0 a1 rfl rfl

theorem c653 : E m 0 2 4 → ¬ W m 438 1 4 → False :=
  fun a0 a1 => G3 438 0 2 4 lt24 lt49 a0 a1 rfl

theorem c654 : E m 1 1 2 → ¬ W m 438 2 2 → W m 438 1 2 → False :=
  fun a0 a1 a2 => G4 438 1 1 2 lt12 lt29 a0 a1 a2

theorem c655 : E m 1 1 3 → ¬ W m 438 2 3 → W m 438 1 1 → False :=
  fun a0 a1 a2 => G3 438 1 1 3 lt13 lt39 a0 a1 a2

theorem c656 : E m 1 3 4 → ¬ W m 438 2 3 → W m 438 1 3 → W m 438 1 4 → False :=
  fun a0 a1 a2 a3 => G2 438 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c657 : W m 438 1 2 → ¬ W m 438 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b0 (t := 1) (drops (r := 438) (i := 2) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c658 : E m 2 2 3 → ¬ W m 438 3 2 → W m 438 2 2 → W m 438 2 3 → False :=
  fun a0 a1 a2 a3 => G2 438 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c659 : E m 3 1 2 → W m 438 3 2 → False :=
  fun a0 a1 => G4 438 3 1 2 lt12 lt29 a0 (f50 h) a1

theorem c660 : E m 0 1 2 → ¬ W m 178 1 2 → False :=
  fun a0 a1 => G3 178 0 1 2 lt12 lt29 a0 a1 rfl

theorem c661 : E m 1 1 2 → ¬ W m 178 2 2 → W m 178 1 2 → False :=
  fun a0 a1 a2 => G4 178 1 1 2 lt12 lt29 a0 a1 a2

theorem c662 : E m 2 2 3 → ¬ W m 178 3 3 → W m 178 2 2 → False :=
  fun a0 a1 a2 => G3 178 2 2 3 lt23 lt39 a0 a1 a2

theorem c663 : E m 3 3 4 → W m 178 3 3 → False :=
  fun a0 a1 => G3 178 3 3 4 lt34 lt49 a0 (f51 h) a1

theorem c664 : E m 0 0 1 → ¬ W m 497 1 1 → False :=
  fun a0 a1 => G3 497 0 0 1 lt01 lt19 a0 a1 rfl

theorem c665 : E m 0 0 2 → ¬ W m 497 1 2 → False :=
  fun a0 a1 => G3 497 0 0 2 lt02 lt29 a0 a1 rfl

theorem c666 : E m 0 1 2 → W m 497 1 2 → False :=
  fun a0 a1 => G5 497 0 1 2 lt12 lt29 a0 a1 bitZero bitZero

theorem c667 : E m 0 2 3 → W m 497 1 3 → False :=
  fun a0 a1 => G5 497 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c668 : ¬ W m 497 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → False :=
  fun a0 a1 a2 a3 => b2 (t := 0) (drops (r := 497) (i := 0) (b := 3) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c669 : W m 497 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b8 (t := 0) (rises (r := 497) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c670 : W m 497 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b3 (t := 0) (rises (r := 497) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c671 : W m 497 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b4 (t := 0) (rises (r := 497) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c672 : E m 1 0 1 → ¬ W m 497 2 1 → W m 497 1 0 → False :=
  fun a0 a1 a2 => G3 497 1 0 1 lt01 lt19 a0 a1 a2

theorem c673 : E m 1 0 2 → ¬ W m 497 2 2 → W m 497 1 0 → False :=
  fun a0 a1 a2 => G3 497 1 0 2 lt02 lt29 a0 a1 a2

theorem c674 : E m 1 1 2 → W m 497 2 2 → ¬ W m 497 1 1 → ¬ W m 497 1 2 → False :=
  fun a0 a1 a2 a3 => G5 497 1 1 2 lt12 lt29 a0 a1 a2 a3

theorem c675 : E m 1 1 3 → W m 497 2 3 → ¬ W m 497 1 1 → ¬ W m 497 1 3 → False :=
  fun a0 a1 a2 a3 => G5 497 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c676 : W m 497 1 0 → ¬ W m 497 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → ¬ E m 1 0 3 → False :=
  fun a0 a1 a2 a3 a4 => b2 (t := 1) (drops (r := 497) (i := 0) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c677 : W m 497 1 1 → ¬ W m 497 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → False :=
  fun a0 a1 a2 a3 => b6 (t := 1) (drops (r := 497) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c678 : W m 497 1 2 → ¬ W m 497 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b19 (t := 1) (drops (r := 497) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c679 : ¬ W m 497 1 2 → W m 497 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b3 (t := 1) (rises (r := 497) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c680 : ¬ W m 497 1 3 → W m 497 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 1) (rises (r := 497) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c681 : E m 2 0 1 → ¬ W m 497 3 1 → W m 497 2 0 → False :=
  fun a0 a1 a2 => G3 497 2 0 1 lt01 lt19 a0 a1 a2

theorem c682 : E m 2 0 2 → ¬ W m 497 3 2 → W m 497 2 0 → False :=
  fun a0 a1 a2 => G3 497 2 0 2 lt02 lt29 a0 a1 a2

theorem c683 : E m 2 1 2 → ¬ W m 497 3 2 → W m 497 2 1 → False :=
  fun a0 a1 a2 => G3 497 2 1 2 lt12 lt29 a0 a1 a2

theorem c684 : E m 2 2 3 → W m 497 3 3 → ¬ W m 497 2 2 → ¬ W m 497 2 3 → False :=
  fun a0 a1 a2 a3 => G5 497 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c685 : W m 497 2 0 → ¬ W m 497 3 0 → ¬ E m 2 0 1 → ¬ E m 2 0 2 → ¬ E m 2 0 3 → False :=
  fun a0 a1 a2 a3 a4 => b2 (t := 2) (drops (r := 497) (i := 0) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c686 : W m 497 2 1 → ¬ W m 497 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → False :=
  fun a0 a1 a2 a3 => b6 (t := 2) (drops (r := 497) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c687 : W m 497 2 2 → ¬ W m 497 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b19 (t := 2) (drops (r := 497) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c688 : ¬ W m 497 2 3 → W m 497 3 3 → ¬ E m 2 0 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 2) (rises (r := 497) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c689 : E m 3 0 1 → W m 497 3 0 → False :=
  fun a0 a1 => G3 497 3 0 1 lt01 lt19 a0 (f52 h) a1

theorem c690 : E m 3 1 2 → W m 497 3 1 → False :=
  fun a0 a1 => G3 497 3 1 2 lt12 lt29 a0 (f53 h) a1

theorem c691 : E m 3 1 2 → W m 497 3 2 → False :=
  fun a0 a1 => G4 497 3 1 2 lt12 lt29 a0 (f53 h) a1

theorem c692 : W m 497 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b19 (t := 3) (drops (r := 497) (i := 2) (b := 3) (by decide) (by decide) a0 (f53 h)) a1

theorem c693 : ¬ W m 497 3 3 → ¬ E m 3 0 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 a3 => b4 (t := 3) (rises (r := 497) (i := 3) (b := 0) (by decide) (by decide) a0 (f54 h)) a1 a2 a3

theorem c694 : ¬ W m 488 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b16 (t := 0) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c695 : W m 488 1 3 → ¬ W m 488 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b16 (t := 1) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c696 : W m 488 2 3 → ¬ W m 488 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b16 (t := 2) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c697 : W m 488 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b16 (t := 3) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 (f55 h)) a1

theorem c698 : E m 0 0 3 → ¬ W m 401 1 3 → False :=
  fun a0 a1 => G3 401 0 0 3 lt03 lt39 a0 a1 rfl

theorem c699 : E m 1 1 3 → ¬ W m 401 2 3 → W m 401 1 3 → False :=
  fun a0 a1 a2 => G4 401 1 1 3 lt13 lt39 a0 a1 a2

theorem c700 : E m 2 2 3 → ¬ W m 401 3 3 → W m 401 2 3 → False :=
  fun a0 a1 a2 => G4 401 2 2 3 lt23 lt39 a0 a1 a2

theorem c701 : E m 2 3 4 → ¬ W m 401 3 4 → W m 401 2 3 → False :=
  fun a0 a1 a2 => G3 401 2 3 4 lt34 lt49 a0 a1 a2

theorem c702 : E m 3 3 4 → W m 401 3 3 → False :=
  fun a0 a1 => G3 401 3 3 4 lt34 lt49 a0 (f56 h) a1

theorem c703 : W m 401 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b24 (t := 3) (drops (r := 401) (i := 4) (b := 6) (by decide) (by decide) a0 (f56 h)) a1 a2

theorem c704 : ¬ E m 0 2 4 → ¬ E m 0 3 4 → E m 1 3 4 → W m 484 2 4 → W m 499 3 2 → W m 492 3 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c66 h · a2)
    have u1 := (c63 h · a2)
    have u2 := (c57 h · a2)
    have u3 := (c294 h · a0 a1)
    have u4 := (c534 h · a0 a1)
    have u5 := (c296 h a2 · u3)
    have u6 := yes (c538 h a2 a3 · u4)
    have u7 := yes (c303 h u5 a5 ·)
    have u8 := yes (c533 h u6 ·)
    have u9 := yes (c158 h u7 a4 ·)
    have u10 := (c142 h u8 ·)
    exact c153 h u10 u9 u2 u1 u0

theorem c705 : ¬ E m 0 2 4 → W m 484 2 4 → ¬ E m 0 3 4 → E m 1 3 4 → E m 3 0 2 → ¬ W m 499 3 1 → W m 502 3 2 → W m 492 3 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c107 h · a4)
    have u1 := yes (c200 h · u0)
    have u2 := (c294 h · a0 a2)
    have u3 := (c534 h · a0 a2)
    have u4 := (c704 h a0 a2 a3 a1 · a7)
    have u5 := (c296 h a3 · u2)
    have u6 := yes (c538 h a3 a1 · u3)
    have u7 := yes (c161 h a4 · u4)
    have u8 := yes (c303 h u5 a7 ·)
    have u9 := yes (c533 h u6 ·)
    have u10 := yes (c159 h · u7)
    have u11 := yes (c386 h u8 a6 ·)
    have u12 := (c12 h · u9)
    have u13 := (c17 h · u9)
    have u14 := (c374 h u9 ·)
    have u15 := (c154 h · a5 u10)
    have u16 := (c190 h · u12 u13)
    have u17 := yes (c382 h u14 u11 ·)
    have u18 := yes (c196 h · u1 u15)
    exact c191 h u17 u18 u16

theorem c706 : ¬ E m 1 2 3 → ¬ W m 498 2 2 → W m 500 1 2 → E m 3 1 3 → ¬ W m 506 3 1 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c118 h a3 ·)
    have u1 := (c563 h · u0)
    have u2 := (c486 h a3 ·)
    have u3 := yes (c561 h a2 · a0)
    have u4 := (c316 h · a1 a0)
    have u5 := yes (c562 h u3 u1 ·)
    have u6 := (c309 h · u4)
    have u7 := (c84 h · u5)
    have u8 := (c481 h u5 u2 ·)
    have u9 := yes (c513 h · u6)
    have u10 := (c515 h · a4 u7)
    have u11 := yes (c514 h u9 u10 ·)
    have u12 := (c314 h u11 a1 ·)
    have u13 := (c473 h u11 u8 ·)
    have u14 := yes (c313 h u12 u6 ·)
    exact c466 h u14 u13

theorem c707 : W m 498 2 2 → E m 0 2 3 → ¬ E m 1 2 3 → E m 3 1 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c311 h a1 ·)
    have u1 := yes (c125 h a1 ·)
    have u2 := (c121 h a3 ·)
    have u3 := (c119 h a3 ·)
    have u4 := (c120 h a3 ·)
    have u5 := (c137 h · u3 u4 u2)
    have u6 := (c118 h a3 ·)
    have u7 := (c327 h · u6)
    have u8 := yes (c323 h a0 u7 ·)
    have u9 := yes (c317 h u0 a0 ·)
    have u10 := (c131 h u8 u5 ·)
    have u11 := (c50 h u9 ·)
    have u12 := (c51 h u9 ·)
    have u13 := (c52 h u9 ·)
    exact c129 h u1 u10 a2 u11 u12 u13

theorem c708 : E m 0 2 3 → ¬ E m 1 2 3 → ¬ E m 0 3 4 → E m 3 1 3 → W m 502 3 2 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c694 h · a2)
    have u1 := (c119 h a3 ·)
    have u2 := (c697 h · u1)
    have u3 := (c118 h a3 ·)
    have u4 := yes (c308 h · u3)
    have u5 := (c109 h · a3)
    have u6 := yes (c200 h · u5)
    have u7 := (c12 h · a0)
    have u8 := (c17 h · a0)
    have u9 := (c19 h a0 ·)
    have u10 := (c27 h · a0)
    have u11 := (c374 h a0 ·)
    have u12 := (c707 h · a0 a1 a3)
    have u13 := (c190 h · u7 u8)
    have u14 := yes (c313 h · u8 u10)
    have u15 := (c294 h · u9 a2)
    have u16 := (c314 h · u12 u14)
    have u17 := (c382 h u11 · u16)
    have u18 := (c386 h · a4 u17)
    have u19 := yes (c389 h u17 a4 ·)
    have u20 := yes (c303 h · u4 u18)
    have u21 := yes (c195 h u19 u6 ·)
    have u22 := (c296 h · u20 u15)
    have u23 := yes (c193 h u13 u21 · u16)
    have u24 := yes (c695 h u0 · u22)
    have u25 := (c45 h u23 ·)
    have u26 := yes (c696 h u24 u2 ·)
    have u27 := (c299 h u15 · u25 u22)
    exact c301 h u26 u4 u27

theorem c709 : ¬ E m 1 2 3 → ¬ E m 0 3 4 → E m 3 1 3 → ¬ E m 3 1 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c694 h · a1)
    have u1 := (c119 h a2 ·)
    have u2 := (c697 h · u1)
    have u3 := (c118 h a2 ·)
    have u4 := (c563 h · u3)
    have u5 := (c327 h · u3)
    have u6 := (c516 h · a3)
    have u7 := yes (c393 h · a3)
    have u8 := (c708 h · a0 a1 a2 u7)
    have u9 := yes (c560 h · u8)
    have u10 := yes (c561 h u9 · a0)
    have u11 := yes (c706 h a0 · u9 a2 u6)
    have u12 := yes (c562 h u10 u4 ·)
    have u13 := (c321 h u12 u5 u11 ·)
    have u14 := (c99 h u12 ·)
    have u15 := yes (c387 h u12 u7 ·)
    have u16 := (c318 h · u13)
    have u17 := (c696 h · u2 u14)
    have u18 := (c310 h · u16)
    have u19 := yes (c695 h u0 u17 ·)
    have u20 := (c377 h · u18 u8)
    have u21 := (c63 h · u19)
    exact c384 h u20 u15 u21 a0

theorem c710 : ¬ E m 0 3 4 → E m 3 1 3 → ¬ E m 3 1 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c119 h a1 ·)
    have u1 := (c697 h · u0)
    have u2 := (c118 h a1 ·)
    have u3 := yes (c308 h · u2)
    have u4 := (c109 h · a1)
    have u5 := yes (c200 h · u4)
    have u6 := (c516 h · a2)
    have u7 := yes (c694 h · a0)
    have u8 := yes (c709 h · a0 a1 a2)
    have u9 := (c44 h · u8)
    have u10 := (c49 h · u8)
    have u11 := (c54 h u8 ·)
    have u12 := (c66 h u8 ·)
    have u13 := yes (c695 h u7 · u12)
    have u14 := yes (c696 h u13 u1 ·)
    have u15 := yes (c301 h u14 u3 ·)
    have u16 := yes (c299 h · u15 u11 u12)
    have u17 := yes (c294 h u16 · a0)
    have u18 := (c13 h · u17)
    have u19 := (c18 h · u17)
    have u20 := (c190 h · u18 u19)
    have u21 := yes (c513 h · u19)
    have u22 := (c193 h u20 · u9 u10)
    have u23 := yes (c514 h u21 · u10)
    have u24 := (c195 h · u5 u22)
    exact c515 h u23 u6 u24

theorem c711 : E m 1 2 3 → ¬ W m 502 1 3 → ¬ W m 503 1 3 → W m 503 3 1 → W m 502 3 2 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c250 h a0 · a2)
    have u1 := (c379 h a0 · a1)
    have u2 := (c256 h · a3 u0)
    exact c389 h u1 a4 u2

theorem c712 : E m 3 1 3 → ¬ E m 3 1 2 → False :=
  by
    intro a0 a1
    have u0 := yes (c393 h · a1)
    have u1 := (c118 h a0 ·)
    have u2 := yes (c266 h a0 ·)
    have u3 := (c486 h a0 ·)
    have u4 := yes (c308 h · u1)
    have u5 := yes (c710 h · a0 a1)
    have u6 := (c22 h · u5)
    have u7 := (c28 h · u5)
    have u8 := (c29 h · u5)
    have u9 := (c291 h u5 ·)
    have u10 := yes (c468 h u5 ·)
    have u11 := (c245 h · u6 u7 u8)
    have u12 := (c377 h · u7 u8)
    have u13 := (c711 h · u12 u11 u2 u0)
    have u14 := (c298 h u9 · u13)
    have u15 := yes (c303 h u14 u4 ·)
    have u16 := yes (c387 h u15 u0 ·)
    have u17 := (c482 h u15 u3 ·)
    have u18 := yes (c384 h u12 u16 · u13)
    exact c474 h u18 u17 u10

theorem c713 : E m 2 2 3 → ¬ W m 503 1 3 → W m 503 3 1 → ¬ W m 502 1 3 → ¬ E m 1 2 3 → ¬ E m 3 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c242 h · a1)
    have u1 := (c712 h · a5)
    have u2 := (c164 h · a5 u1)
    have u3 := (c516 h · a5)
    have u4 := yes (c393 h · a5)
    have u5 := (c187 h · a5)
    have u6 := (c84 h · a0)
    have u7 := yes (c387 h a0 u4 ·)
    have u8 := (c183 h · u5 u6)
    have u9 := (c515 h · u3 u6)
    have u10 := yes (c384 h a3 u7 · a4)
    have u11 := (c36 h · u10)
    have u12 := (c42 h · u10)
    have u13 := (c248 h u10 · a1)
    have u14 := (c176 h · u8 u12)
    have u15 := (c514 h · u9 u12)
    have u16 := yes (c261 h u13 a2 ·)
    have u17 := (c166 h · u14)
    have u18 := yes (c513 h u15 ·)
    have u19 := (c154 h u16 u2 ·)
    have u20 := (c179 h u16 u5 ·)
    have u21 := (c11 h · u18)
    have u22 := yes (c139 h u18 ·)
    have u23 := yes (c169 h · u17 u21)
    have u24 := yes (c143 h · u17 u21 u0)
    have u25 := yes (c175 h u23 u20 u11 ·)
    exact c147 h u25 u19 u24 u22

theorem c714 : E m 1 1 3 → E m 0 3 4 → W m 493 3 3 → ¬ W m 186 3 3 → ¬ E m 2 2 3 → ¬ W m 503 1 3 → W m 503 3 1 → ¬ W m 505 3 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c552 h a1 ·)
    have u1 := yes (c468 h a1 ·)
    have u2 := (c42 h · a0)
    have u3 := yes (c474 h a0 · u1)
    have u4 := (c248 h a0 · a5)
    have u5 := (c480 h · a3 u3)
    have u6 := yes (c261 h u4 a6 ·)
    have u7 := (c70 h u6 ·)
    have u8 := (c180 h u6 a7 ·)
    have u9 := yes (c557 h · a2 u7 u5 a4)
    have u10 := (c176 h · u8 u2)
    have u11 := yes (c555 h a0 u9 · u0)
    have u12 := (c166 h · u10)
    exact c553 h u11 u12

theorem c715 : E m 0 3 4 → W m 493 3 3 → ¬ W m 186 3 3 → W m 502 3 3 → ¬ E m 2 2 3 → ¬ W m 503 1 3 → W m 503 3 1 → ¬ W m 502 1 3 → ¬ E m 1 2 3 → ¬ W m 505 3 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := yes (c468 h a0 ·)
    have u1 := yes (c469 h a0 ·)
    have u2 := (c714 h · a0 a1 a2 a4 a5 a6 a9)
    have u3 := (c384 h a7 · u2 a8)
    have u4 := yes (c390 h u3 a3 · a4)
    have u5 := yes (c258 h u4 a6 ·)
    have u6 := (c480 h u4 a2 ·)
    have u7 := yes (c253 h a5 u5 · u2 a8)
    have u8 := (c476 h · u6 u0 u1)
    have u9 := (c58 h u7 ·)
    have u10 := (c59 h u7 ·)
    have u11 := (c60 h u7 ·)
    have u12 := (c61 h u7 ·)
    exact c478 h u0 u6 u8 u9 u10 u11 u12

theorem c716 : ¬ E m 1 1 3 → ¬ W m 488 3 3 → W m 488 1 3 → W m 502 3 3 → ¬ E m 2 2 3 → ¬ W m 503 1 3 → W m 503 3 1 → ¬ W m 502 1 3 → ¬ E m 1 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c384 h a7 · a0 a8)
    have u1 := yes (c390 h u0 a3 · a4)
    have u2 := (c95 h u1 ·)
    have u3 := yes (c258 h u1 a6 ·)
    have u4 := (c696 h · a1 u2)
    have u5 := yes (c253 h a5 u3 · a0 a8)
    have u6 := yes (c695 h a2 u4 ·)
    exact c57 h u5 u6

theorem c717 : ¬ W m 503 1 3 → W m 503 3 1 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → ¬ E m 1 2 3 → ¬ E m 3 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c377 h · a2 a3)
    have u1 := yes (c560 h · a3)
    have u2 := yes (c561 h u1 · a4)
    have u3 := (c516 h · a5)
    have u4 := (c187 h · a5)
    have u5 := (c242 h · a0)
    have u6 := (c145 h · u5 a2 a3)
    have u7 := (c713 h · a0 a1 u0 a4 a5)
    have u8 := yes (c562 h u2 · u7)
    have u9 := yes (c563 h u8 ·)
    have u10 := yes (c163 h u9 ·)
    have u11 := yes (c391 h u9 ·)
    have u12 := (c488 h u9 ·)
    have u13 := yes (c558 h u9 ·)
    have u14 := (c715 h · u13 u12 u11 u7 a0 a1 u0 a4 u4)
    have u15 := (c122 h u9 ·)
    have u16 := yes (c694 h · u14)
    have u17 := (c697 h · u15)
    have u18 := yes (c716 h · u17 u16 u11 u7 a0 a1 u0 a4)
    have u19 := (c42 h · u18)
    have u20 := (c248 h u18 · a0)
    have u21 := yes (c261 h u20 a1 ·)
    have u22 := (c255 h · a1 u20)
    have u23 := (c257 h · a1 u20)
    have u24 := (c70 h u21 ·)
    have u25 := (c515 h · u3 u22)
    have u26 := yes (c160 h · u10 u24 u23 u7)
    have u27 := (c514 h · u25 u19)
    have u28 := yes (c151 h u18 u26 · u6)
    have u29 := yes (c513 h u27 ·)
    exact c138 h u29 u28

theorem c718 : E m 1 1 3 → ¬ W m 481 3 3 → E m 0 0 3 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c698 h a2 ·)
    have u1 := yes (c626 h a2 ·)
    have u2 := yes (c401 h a2 ·)
    have u3 := yes (c349 h a2 ·)
    have u4 := yes (c699 h a0 · u0)
    have u5 := yes (c355 h a0 · u3)
    have u6 := yes (c402 h a0 · u2)
    have u7 := yes (c627 h a0 · u1)
    have u8 := yes (c368 h u5 a1 ·)
    have u9 := yes (c406 h u8 · u6)
    have u10 := yes (c631 h u8 · u7)
    have u11 := yes (c701 h u8 · u4)
    have u12 := (c410 h · u9)
    have u13 := (c636 h · u10)
    exact c703 h u11 u12 u13

theorem c719 : ¬ E m 2 2 3 → E m 0 0 3 → ¬ W m 502 1 3 → W m 500 2 2 → ¬ E m 1 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c25 h a1 ·)
    have u1 := (c24 h a1 ·)
    have u2 := (c23 h a1 ·)
    have u3 := (c22 h a1 ·)
    have u4 := (c26 h a1 ·)
    have u5 := yes (c472 h · u3 u2 u1 u0 u4)
    have u6 := yes (c349 h a1 ·)
    have u7 := yes (c330 h a1 ·)
    have u8 := yes (c562 h a3 · a0)
    have u9 := yes (c563 h u8 ·)
    have u10 := (c344 h u9 ·)
    have u11 := (c370 h u9 ·)
    have u12 := yes (c391 h u9 ·)
    have u13 := (c488 h u9 ·)
    have u14 := (c718 h · u11 a1)
    have u15 := (c384 h a2 · u14 a4)
    have u16 := yes (c390 h u15 u12 · a0)
    have u17 := (c340 h u16 u10 ·)
    have u18 := (c364 h u16 u11 ·)
    have u19 := (c480 h u16 u13 ·)
    have u20 := yes (c361 h u6 u18 ·)
    have u21 := (c476 h u20 u19 u5 ·)
    have u22 := (c338 h u20 u17 u7 ·)
    have u23 := (c470 h · u21)
    have u24 := (c471 h · u21)
    have u25 := (c332 h · u22)
    exact c333 h u22 u23 u25 u24

theorem c720 : E m 0 0 3 → ¬ W m 502 1 3 → W m 500 2 2 → ¬ E m 1 2 3 → W m 502 3 2 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c698 h a0 ·)
    have u1 := yes (c719 h · a0 a1 a2 a3)
    have u2 := yes (c387 h u1 a4 ·)
    have u3 := yes (c384 h a1 u2 · a3)
    have u4 := yes (c699 h u3 · u0)
    have u5 := yes (c718 h u3 · a0)
    have u6 := yes (c700 h u1 · u4)
    have u7 := yes (c371 h u5 ·)
    exact c702 h u7 u6

theorem c721 : W m 481 3 3 → E m 1 1 3 → W m 501 3 2 → ¬ W m 501 1 3 → W m 500 2 2 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c370 h · a0)
    have u1 := yes (c371 h a0 ·)
    have u2 := (c563 h · u0)
    have u3 := (c239 h u1 ·)
    have u4 := yes (c562 h a4 u2 ·)
    have u5 := (c233 h u4 u3 ·)
    have u6 := yes (c456 h u4 a2 ·)
    have u7 := (c226 h a1 u5 ·)
    have u8 := yes (c445 h a1 u6 · a3)
    have u9 := (c221 h · u7)
    exact c438 h u8 u9

theorem c722 : E m 2 2 3 → ¬ W m 481 3 3 → E m 1 1 3 → W m 501 3 2 → ¬ W m 501 1 3 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c456 h a0 a3 ·)
    have u1 := (c366 h a0 a1 ·)
    have u2 := yes (c445 h a2 u0 · a4)
    have u3 := (c354 h a2 u1 ·)
    have u4 := yes (c438 h u2 ·)
    exact c347 h u4 u3

theorem c723 : E m 0 0 1 → ¬ W m 403 3 2 → ¬ W m 499 2 1 → ¬ E m 1 1 2 → W m 499 3 2 → ¬ W m 505 3 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c0 h a0 ·)
    have u1 := (c2 h a0 ·)
    have u2 := yes (c166 h a0 ·)
    have u3 := yes (c616 h a0 ·)
    have u4 := (c144 h · u0 u1)
    have u5 := yes (c176 h u2 · a3)
    have u6 := yes (c183 h u5 a5 ·)
    have u7 := (c621 h u6 a1 ·)
    have u8 := yes (c156 h u6 a4 a2 ·)
    have u9 := (c619 h · u7 u3)
    exact c152 h u4 u8 u9 a3

theorem c724 : E m 1 1 3 → W m 501 3 2 → W m 499 3 2 → ¬ W m 501 1 3 → ¬ W m 499 1 3 → W m 500 2 2 → ¬ W m 505 3 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c42 h · a0)
    have u1 := (c63 h a0 ·)
    have u2 := (c444 h a0 · a3)
    have u3 := (c150 h a0 · a4)
    have u4 := (c721 h · a0 a1 a3 a5)
    have u5 := (c722 h · u4 a0 a1 a3)
    have u6 := yes (c562 h a5 · u5)
    have u7 := yes (c563 h u6 ·)
    have u8 := (c122 h u7 ·)
    have u9 := yes (c463 h u7 ·)
    have u10 := (c488 h u7 ·)
    have u11 := (c623 h u7 ·)
    have u12 := (c697 h · u8)
    have u13 := (c723 h · u11 u3 u0 a2 a6)
    have u14 := (c438 h · u13)
    have u15 := (c445 h a0 · u14 a3)
    have u16 := (c455 h · u9 u2 u15)
    have u17 := yes (c459 h u15 u9 · u16 u5)
    have u18 := (c89 h u17 ·)
    have u19 := (c90 h u17 ·)
    have u20 := (c91 h u17 ·)
    have u21 := (c92 h u17 ·)
    have u22 := (c93 h u17 ·)
    have u23 := (c696 h · u12 u18)
    have u24 := (c484 h · u10 u18 u19 u20 u21 u22)
    have u25 := (c695 h · u23 u1)
    have u26 := (c474 h a0 u24 ·)
    have u27 := yes (c694 h u25 ·)
    exact c468 h u27 u26

theorem c725 : ¬ E m 0 0 1 → ¬ W m 505 2 1 → W m 501 2 1 → ¬ W m 357 2 1 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c438 h · a0)
    have u1 := yes (c449 h u0 a2 ·)
    have u2 := (c172 h u1 a1 ·)
    have u3 := (c209 h u1 a3 ·)
    have u4 := yes (c169 h u2 a0 ·)
    exact c202 h u4 u3

theorem c726 : ¬ E m 0 1 3 → ¬ E m 0 2 3 → ¬ E m 1 2 3 → ¬ E m 3 1 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c560 h · a1)
    have u1 := yes (c561 h u0 · a2)
    have u2 := yes (c393 h · a3)
    have u3 := (c187 h · a3)
    have u4 := (c377 h · a0 a1)
    have u5 := (c720 h · u4 u1 a2 u2)
    have u6 := (c145 h · u5 a0 a1)
    have u7 := (c245 h · u5 a0 a1)
    have u8 := (c440 h · u5 a0 a1)
    have u9 := (c717 h u7 · a0 a1 a2 a3)
    have u10 := yes (c267 h u9 ·)
    have u11 := (c107 h u10 ·)
    have u12 := yes (c263 h u10 · u9)
    have u13 := yes (c165 h · u11 a3)
    have u14 := yes (c465 h · u11 a3)
    have u15 := yes (c260 h · u12)
    have u16 := (c246 h · u15 u7)
    have u17 := (c724 h · u14 u13 u8 u6 u1 u3)
    have u18 := (c384 h u4 · u17 a2)
    have u19 := (c253 h u7 · u16 u17 a2)
    have u20 := (c153 h u6 · u16 u17 a2)
    have u21 := (c451 h u8 · u16 u17 a2)
    have u22 := (c387 h · u2 u18)
    have u23 := (c254 h · u12 u19)
    have u24 := yes (c562 h u1 · u22)
    have u25 := yes (c563 h u24 ·)
    have u26 := yes (c163 h u25 ·)
    have u27 := (c220 h u25 ·)
    have u28 := yes (c463 h u25 ·)
    have u29 := yes (c160 h u20 u26 u23 · u22)
    have u30 := (c75 h · u29)
    have u31 := (c217 h u29 u27 ·)
    have u32 := yes (c455 h u29 u28 · u21)
    have u33 := yes (c157 h u29 u26 · u20)
    have u34 := (c183 h · u3 u30)
    have u35 := yes (c725 h · u34 u32 u31)
    have u36 := (c0 h u35 ·)
    have u37 := (c2 h u35 ·)
    have u38 := yes (c166 h u35 ·)
    have u39 := (c144 h · u36 u37)
    have u40 := yes (c176 h u38 u34 ·)
    exact c149 h u40 u33 u39

theorem c727 : E m 2 1 3 → ¬ W m 501 2 3 → W m 506 1 1 → ¬ W m 501 1 1 → W m 500 2 2 → ¬ W m 506 3 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c75 h · a0)
    have u1 := (c94 h a0 ·)
    have u2 := (c515 h · a5 u0)
    have u3 := yes (c562 h a4 · u1)
    have u4 := yes (c514 h a2 u2 ·)
    have u5 := yes (c563 h u3 ·)
    have u6 := (c442 h u4 · a3)
    have u7 := yes (c463 h u5 ·)
    exact c455 h a0 u7 u6 a1

theorem c728 : E m 3 2 3 → W m 501 3 3 → ¬ E m 2 1 3 → ¬ W m 501 2 3 → E m 0 1 3 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c28 h a4 ·)
    have u1 := yes (c694 h · u0)
    have u2 := yes (c489 h a4 ·)
    have u3 := yes (c467 h a4 ·)
    have u4 := (c122 h a0 ·)
    have u5 := yes (c462 h a0 ·)
    have u6 := (c488 h a0 ·)
    have u7 := (c493 h a0 ·)
    have u8 := (c697 h · u4)
    have u9 := (c456 h · u5 a3)
    have u10 := yes (c459 h a3 a1 · a2 u9)
    have u11 := (c89 h u10 ·)
    have u12 := (c90 h u10 ·)
    have u13 := (c91 h u10 ·)
    have u14 := (c92 h u10 ·)
    have u15 := (c93 h u10 ·)
    have u16 := (c696 h · u8 u11)
    have u17 := (c484 h · u6 u11 u12 u13 u14 u15)
    have u18 := (c492 h · u7 u11 u12)
    have u19 := yes (c695 h u1 u16 ·)
    have u20 := (c476 h u19 u17 u3 ·)
    have u21 := (c491 h u19 u18 u2 ·)
    have u22 := (c470 h · u20)
    exact c490 h u21 u22

theorem c729 : ¬ W m 501 3 2 → E m 0 1 3 → ¬ E m 3 1 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c433 h a1 ·)
    have u1 := (c243 h a1 ·)
    have u2 := (c712 h · a2)
    have u3 := (c464 h · a2 u2)
    have u4 := yes (c465 h a0 · a2)
    have u5 := (c107 h · u4)
    have u6 := yes (c461 h u4 · a0)
    have u7 := yes (c267 h · u5)
    have u8 := yes (c457 h · u6)
    have u9 := (c441 h · u8 u0)
    have u10 := (c251 h u1 · u9)
    have u11 := (c452 h · u3 u8)
    exact c261 h u10 u7 u11

theorem c730 : ¬ W m 501 2 3 → W m 501 3 2 → E m 0 1 3 → W m 500 2 2 → ¬ W m 506 3 1 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c9 h · a2)
    have u1 := yes (c513 h · u0)
    have u2 := (c433 h a2 ·)
    have u3 := (c727 h · a0 u1 u2 a3 a4)
    have u4 := (c456 h · a1 a0)
    have u5 := yes (c562 h a3 · u4)
    have u6 := yes (c563 h u5 ·)
    have u7 := yes (c463 h u6 ·)
    exact c728 h u6 u7 u3 a0 a2

theorem c731 : E m 2 0 1 → ¬ W m 493 3 1 → E m 1 0 3 → W m 493 1 3 → W m 499 1 3 → ¬ E m 0 0 3 → ¬ E m 0 0 1 → ¬ W m 499 3 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c154 h a0 a7 ·)
    have u1 := (c556 h a0 a1 ·)
    have u2 := (c148 h a2 u0 · a4)
    have u3 := (c554 h a2 u1 · a3)
    have u4 := yes (c143 h u2 a6 · a5)
    exact c550 h u4 u3

theorem c732 : E m 0 0 2 → ¬ W m 449 2 4 → ¬ W m 481 2 2 → ¬ E m 1 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c222 h a0 ·)
    have u1 := yes (c348 h a0 ·)
    have u2 := (c230 h · a1 u0)
    exact c360 h u1 a2 a3 u2

theorem c733 : ¬ E m 2 2 3 → ¬ E m 0 2 3 → ¬ E m 1 2 3 → ¬ E m 3 1 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c726 h · a1 a2 a3)
    have u1 := (c434 h u0 ·)
    have u2 := (c516 h · a3)
    have u3 := yes (c560 h · a1)
    have u4 := yes (c561 h u3 · a2)
    have u5 := yes (c729 h · u0 a3)
    have u6 := yes (c730 h · u5 u0 u4 u2)
    have u7 := (c433 h u0 ·)
    have u8 := (c445 h · u6 u7 u1)
    have u9 := yes (c451 h u1 u6 · u8 a2)
    have u10 := (c61 h u9 ·)
    have u11 := (c60 h u9 ·)
    have u12 := (c59 h u9 ·)
    have u13 := (c57 h u9 ·)
    have u14 := yes (c414 h u0 ·)
    have u15 := (c58 h u9 ·)
    have u16 := yes (c421 h u14 · u13 u15 u12 u11 u10)
    have u17 := (c28 h u0 ·)
    have u18 := yes (c694 h · u17)
    have u19 := yes (c695 h u18 · u13)
    have u20 := (c243 h u0 ·)
    have u21 := (c33 h · u9)
    have u22 := (c251 h u20 · u21)
    have u23 := (c34 h · u9)
    have u24 := (c9 h · u0)
    have u25 := yes (c513 h · u24)
    have u26 := yes (c551 h u0 ·)
    have u27 := yes (c466 h u0 ·)
    have u28 := yes (c140 h u0 ·)
    have u29 := (c20 h · u0)
    have u30 := (c3 h · u0)
    have u31 := (c712 h · a3)
    have u32 := (c164 h · a3 u31)
    have u33 := yes (c562 h u4 · a0)
    have u34 := yes (c563 h u33 ·)
    have u35 := (c122 h u34 ·)
    have u36 := (c369 h u34 ·)
    have u37 := (c487 h u34 ·)
    have u38 := (c697 h · u35)
    have u39 := yes (c696 h u19 u38 ·)
    have u40 := (c106 h · u39)
    have u41 := yes (c426 h u39 · u16)
    have u42 := (c367 h · u36 a0 u40)
    have u43 := (c428 h · u41)
    have u44 := (c432 h · u41)
    have u45 := (c559 h · a3 u31 u43)
    have u46 := (c241 h · u44)
    have u47 := (c236 h u39 u46 ·)
    have u48 := (c731 h · u45 u9 u26 u28 u29 u30 u32)
    have u49 := (c261 h u22 · u48)
    have u50 := yes (c267 h u49 ·)
    have u51 := (c185 h u50 ·)
    have u52 := (c732 h · u47 u42 a2)
    have u53 := yes (c169 h · u30 u52)
    have u54 := yes (c175 h u53 · u21 u23)
    have u55 := yes (c182 h u54 u51 u48 ·)
    have u56 := (c77 h u55 ·)
    have u57 := (c80 h u55 ·)
    have u58 := (c81 h u55 ·)
    have u59 := (c82 h u55 ·)
    have u60 := (c83 h u55 ·)
    have u61 := (c515 h · u2 u56)
    have u62 := (c483 h · u37 a0 u40 u57 u58 u59 u60)
    have u63 := yes (c514 h u25 u61 ·)
    exact c473 h u63 u62 u27

theorem c734 : ¬ E m 0 2 3 → ¬ E m 1 2 3 → ¬ E m 3 1 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c516 h · a2)
    have u1 := yes (c560 h · a0)
    have u2 := yes (c561 h u1 · a1)
    have u3 := yes (c726 h · a0 a1 a2)
    have u4 := (c28 h u3 ·)
    have u5 := yes (c414 h u3 ·)
    have u6 := (c433 h u3 ·)
    have u7 := (c434 h u3 ·)
    have u8 := yes (c694 h · u4)
    have u9 := yes (c729 h · u3 a2)
    have u10 := yes (c730 h · u9 u3 u2 u0)
    have u11 := (c445 h · u10 u6 u7)
    have u12 := yes (c451 h u7 u10 · u11 a1)
    have u13 := (c57 h u12 ·)
    have u14 := (c58 h u12 ·)
    have u15 := (c59 h u12 ·)
    have u16 := (c60 h u12 ·)
    have u17 := (c61 h u12 ·)
    have u18 := yes (c695 h u8 · u13)
    have u19 := yes (c421 h u5 · u13 u14 u15 u16 u17)
    have u20 := yes (c733 h · a0 a1 a2)
    have u21 := (c99 h u20 ·)
    have u22 := yes (c425 h u20 · u19)
    have u23 := yes (c696 h u18 · u21)
    have u24 := (c430 h · u22)
    exact c697 h u23 u24

theorem c735 : ¬ E m 1 3 4 → ¬ E m 1 2 4 → ¬ E m 2 3 4 → ¬ E m 2 2 4 → E m 0 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c29 h a4 ·)
    have u1 := yes (c694 h · u0)
    have u2 := (c19 h a4 ·)
    have u3 := (c294 h · u2 u0)
    have u4 := yes (c695 h u1 · a0)
    have u5 := (c299 h u3 · a1 a0)
    have u6 := yes (c696 h u4 · a2)
    have u7 := (c304 h u5 · a3 a2)
    have u8 := yes (c697 h u6 ·)
    exact c306 h u8 u7

theorem c736 : E m 2 2 3 → ¬ E m 1 2 3 → ¬ E m 3 1 2 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c734 h · a1 a2)
    have u1 := yes (c530 h u0 ·)
    have u2 := (c374 h u0 ·)
    have u3 := yes (c290 h u0 ·)
    have u4 := (c29 h u0 ·)
    have u5 := (c19 h u0 ·)
    have u6 := (c712 h · a2)
    have u7 := (c164 h · a2 u6)
    have u8 := yes (c393 h · a2)
    have u9 := (c88 h a0 ·)
    have u10 := (c99 h a0 ·)
    have u11 := yes (c386 h a0 u8 ·)
    have u12 := yes (c382 h u2 u11 ·)
    have u13 := (c50 h u12 ·)
    have u14 := yes (c297 h u3 · a1 u13)
    have u15 := yes (c300 h a0 · u14)
    have u16 := yes (c735 h · u13 u10 u9 u0)
    have u17 := yes (c537 h u16 · u1)
    have u18 := (c705 h u5 u17 u4 u16 · u7 u8 u15)
    have u19 := (c704 h u5 u4 u16 u17 · u15)
    exact c165 h u19 u18 a2

theorem c737 : E m 1 1 2 → ¬ W m 481 2 2 → W m 505 3 2 → W m 499 3 3 → ¬ W m 499 2 3 → ¬ E m 2 2 3 → ¬ W m 505 1 2 → ¬ W m 499 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c173 h a0 · a6)
    have u1 := (c149 h a0 · a7)
    have u2 := (c353 h a0 a1 ·)
    have u3 := (c157 h · a3 u1 a4)
    have u4 := (c347 h · u2)
    have u5 := yes (c160 h a4 a3 · u3 a5)
    have u6 := (c170 h · u4)
    have u7 := (c71 h · u5)
    have u8 := (c174 h a0 · u6 a6)
    have u9 := yes (c184 h u8 a2 u7 ·)
    exact c181 h u9 a2 u0 u8

theorem c738 : ¬ E m 1 1 2 → E m 1 3 4 → ¬ E m 1 2 3 → ¬ E m 3 1 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c736 h · a2 a3)
    have u1 := yes (c734 h · a2 a3)
    have u2 := (c29 h u1 ·)
    have u3 := (c19 h u1 ·)
    have u4 := (c294 h · u3 u2)
    have u5 := (c296 h a1 · u4)
    have u6 := (c303 h u5 · u0)
    have u7 := yes (c308 h u6 ·)
    have u8 := (c369 h u7 ·)
    have u9 := (c220 h u7 ·)
    have u10 := yes (c163 h u7 ·)
    have u11 := (c305 h · u6)
    have u12 := (c371 h · u11)
    have u13 := (c142 h u1 ·)
    have u14 := (c63 h · a1)
    have u15 := (c57 h · a1)
    have u16 := (c153 h u13 · u15 u14 a2)
    have u17 := (c68 h · a1)
    have u18 := (c67 h · a1)
    have u19 := yes (c375 h u1 ·)
    have u20 := yes (c383 h u19 ·)
    have u21 := (c27 h · u1)
    have u22 := (c17 h · u1)
    have u23 := yes (c376 h · u22 u21)
    have u24 := yes (c513 h · u22)
    have u25 := yes (c208 h u1 ·)
    have u26 := (c141 h u1 ·)
    have u27 := (c21 h · u1)
    have u28 := (c12 h · u1)
    have u29 := (c712 h · a3)
    have u30 := (c392 h · a3 u29)
    have u31 := (c516 h · a3)
    have u32 := yes (c514 h u24 · a0)
    have u33 := yes (c380 h u23 · a0 u14)
    have u34 := yes (c515 h u32 u31 ·)
    have u35 := (c385 h · u30 u33 u20)
    have u36 := (c363 h u34 u8 ·)
    have u37 := yes (c160 h u16 u10 · u35 u0)
    have u38 := (c359 h · u36 a0 u14 u17)
    have u39 := (c214 h u37 u9 ·)
    have u40 := (c362 h u37 u12 ·)
    have u41 := yes (c155 h u37 u10 · u16)
    have u42 := (c347 h · u38)
    have u43 := (c213 h a1 u39 u25 ·)
    have u44 := (c146 h · u41 u26)
    have u45 := (c204 h · u43)
    have u46 := yes (c350 h · u42 u28 u27 u45)
    have u47 := (c351 h · u36 u46)
    exact c358 h u46 u40 u47 u44 u15 u18

theorem c739 : E m 1 3 4 → ¬ E m 1 2 3 → ¬ E m 3 1 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c736 h · a1 a2)
    have u1 := yes (c734 h · a1 a2)
    have u2 := (c29 h u1 ·)
    have u3 := (c19 h u1 ·)
    have u4 := (c294 h · u3 u2)
    have u5 := (c17 h · u1)
    have u6 := (c12 h · u1)
    have u7 := (c171 h · u6 u5)
    have u8 := (c142 h u1 ·)
    have u9 := (c141 h u1 ·)
    have u10 := yes (c126 h u1 ·)
    have u11 := yes (c125 h u1 ·)
    have u12 := (c57 h · a0)
    have u13 := (c63 h · a0)
    have u14 := (c69 h · a0)
    have u15 := yes (c128 h a0 · u10)
    have u16 := (c296 h a0 · u4)
    have u17 := (c153 h u8 · u12 u13 a1)
    have u18 := (c303 h u16 · u0)
    have u19 := yes (c308 h u18 ·)
    have u20 := (c112 h · u19)
    have u21 := (c135 h u19 ·)
    have u22 := yes (c163 h u19 ·)
    have u23 := (c369 h u19 ·)
    have u24 := yes (c188 h · u20 a2)
    have u25 := yes (c738 h · a0 a1 a2)
    have u26 := (c51 h u25 ·)
    have u27 := (c52 h u25 ·)
    have u28 := yes (c737 h u25 · u24 u22 u17 u0 u7 u9)
    have u29 := yes (c129 h u11 · a1 u14 u26 u27)
    have u30 := yes (c367 h u28 u23 u0 ·)
    exact c132 h u30 u21 u29 u15

theorem c740 : ¬ E m 2 3 4 → ¬ E m 1 2 3 → ¬ E m 3 1 2 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c734 h · a1 a2)
    have u1 := yes (c530 h u0 ·)
    have u2 := (c739 h · a1 a2)
    have u3 := yes (c540 h u1 · u2)
    have u4 := (c29 h u0 ·)
    have u5 := yes (c694 h · u4)
    have u6 := yes (c695 h u5 · u2)
    have u7 := (c736 h · a1 a2)
    have u8 := yes (c436 h u0 ·)
    have u9 := yes (c450 h u8 ·)
    have u10 := (c27 h · u0)
    have u11 := (c17 h · u0)
    have u12 := yes (c313 h · u11 u10)
    have u13 := yes (c513 h · u11)
    have u14 := (c667 h u0 ·)
    have u15 := yes (c271 h u0 ·)
    have u16 := (c244 h u0 ·)
    have u17 := (c21 h · u0)
    have u18 := (c12 h · u0)
    have u19 := (c712 h · a2)
    have u20 := (c516 h · a2)
    have u21 := yes (c696 h u6 · a0)
    have u22 := yes (c544 h u3 · a0)
    have u23 := yes (c697 h u21 ·)
    have u24 := (c546 h · u22)
    have u25 := (c117 h · u23)
    have u26 := (c123 h · u23)
    have u27 := (c327 h · u24)
    have u28 := yes (c693 h · u25 u19 u24)
    have u29 := (c289 h · u24 u26)
    have u30 := (c323 h · u27 u7)
    have u31 := (c314 h · u30 u12)
    have u32 := yes (c514 h u13 · u31)
    have u33 := yes (c515 h u32 u20 ·)
    have u34 := (c75 h u33 ·)
    have u35 := (c85 h u33 ·)
    have u36 := (c320 h u33 u27 ·)
    have u37 := (c282 h u33 u29 ·)
    have u38 := yes (c735 h u2 · a0 u35 u0)
    have u39 := yes (c315 h u12 u36 u31 ·)
    have u40 := (c276 h u39 u37 · u15)
    have u41 := (c45 h · u38)
    have u42 := (c36 h · u39)
    have u43 := (c55 h · u39)
    have u44 := (c268 h · u40)
    have u45 := (c252 h u16 · u41 u31)
    have u46 := (c669 h · u44)
    have u47 := yes (c437 h · u44 u18 u17)
    have u48 := (c256 h u33 · u45)
    have u49 := (c675 h u39 · u46 u14)
    have u50 := yes (c448 h u47 · u42 u41 u43)
    have u51 := yes (c267 h u48 ·)
    have u52 := yes (c688 h u49 u28 · u34 u7)
    have u53 := yes (c453 h u52 · u50 u9)
    exact c460 h u51 u53

theorem c741 : ¬ E m 3 2 3 → ¬ E m 3 2 4 → E m 1 1 3 → ¬ E m 1 0 3 → E m 2 1 2 → ¬ E m 1 1 2 → E m 2 3 4 → ¬ E m 1 3 4 → ¬ W m 492 1 4 → W m 485 1 3 → ¬ W m 503 1 2 → ¬ E m 0 0 3 → ¬ E m 0 0 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    have u0 := (c36 h · a2)
    have u1 := (c77 h · a4)
    have u2 := (c73 h · a4)
    have u3 := (c89 h · a6)
    have u4 := yes (c308 h · a0)
    have u5 := (c289 h · a0 a1)
    have u6 := yes (c301 h a6 u4 ·)
    have u7 := (c282 h a4 u5 ·)
    have u8 := yes (c299 h a8 u6 · a7)
    have u9 := (c276 h a2 u7 · a9)
    have u10 := (c45 h · u8)
    have u11 := (c268 h · u9)
    have u12 := (c252 h a10 · u10 a5)
    have u13 := yes (c668 h · u11 a12 a11)
    have u14 := (c256 h a4 · u12)
    have u15 := yes (c676 h u13 · u0 u10 a3)
    have u16 := yes (c267 h u14 ·)
    have u17 := yes (c685 h u15 · u2 u1 u3)
    exact c689 h u16 u17

theorem c742 : E m 1 1 3 → ¬ E m 1 0 3 → E m 2 1 2 → ¬ E m 1 1 2 → E m 2 3 4 → ¬ E m 1 3 4 → ¬ E m 2 2 3 → ¬ W m 492 1 4 → W m 420 1 3 → W m 485 1 3 → ¬ W m 503 1 2 → ¬ W m 499 1 3 → ¬ W m 499 1 2 → W m 428 1 3 → W m 428 1 2 → ¬ E m 0 0 3 → ¬ E m 0 0 2 → ¬ E m 1 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17
    have u0 := (c87 h a2 ·)
    have u1 := (c86 h a2 ·)
    have u2 := (c106 h · a4)
    have u3 := (c64 h a0 ·)
    have u4 := (c65 h a0 ·)
    have u5 := (c150 h a0 · a11)
    have u6 := yes (c524 h a8 · a5 u3 u4)
    have u7 := yes (c130 h a13 · a5 u3 u4)
    have u8 := yes (c526 h a4 · u6)
    have u9 := (c528 h · u8)
    have u10 := yes (c741 h · u9 a0 a1 a2 a3 a4 a5 a7 a9 a10 a15 a16)
    have u11 := (c135 h u10 ·)
    have u12 := (c136 h u10 ·)
    have u13 := yes (c162 h u10 ·)
    have u14 := (c134 h · u11 a6 u2 u1 u0)
    have u15 := (c133 h a4 u12 u7 ·)
    have u16 := yes (c156 h a2 u13 u5 ·)
    have u17 := (c127 h · u15 a14)
    have u18 := yes (c152 h a12 u16 · a3)
    have u19 := (c46 h u18 ·)
    have u20 := (c47 h u18 ·)
    exact c129 h a14 u14 a17 u17 u19 u20

theorem c743 : ¬ E m 1 0 3 → E m 2 1 2 → ¬ E m 1 1 2 → E m 2 3 4 → ¬ E m 1 3 4 → ¬ E m 2 2 3 → ¬ W m 492 1 4 → W m 420 1 3 → ¬ W m 498 1 3 → W m 485 1 3 → ¬ W m 503 1 2 → ¬ W m 499 1 3 → ¬ W m 499 1 2 → W m 428 1 3 → W m 428 1 2 → ¬ E m 0 0 3 → ¬ E m 0 0 2 → ¬ E m 1 2 3 → ¬ E m 3 1 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18
    have u0 := (c95 h · a3)
    have u1 := (c89 h · a3)
    have u2 := (c742 h · a0 a1 a2 a3 a4 a5 a6 a7 a9 a10 a11 a12 a13 a14 a15 a16 a17)
    have u3 := (c319 h a8 · u2 a17)
    have u4 := (c153 h a11 · a0 u2 a17)
    have u5 := (c324 h u3 · u0 a5)
    have u6 := (c160 h u4 · u1 u0 a5)
    have u7 := yes (c328 h u5 a18 ·)
    exact c163 h u7 u6

theorem c744 : ¬ E m 1 1 2 → ¬ E m 1 2 3 → ¬ E m 3 1 2 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c740 h · a1 a2)
    have u1 := (c95 h · u0)
    have u2 := (c739 h · a1 a2)
    have u3 := (c736 h · a1 a2)
    have u4 := yes (c734 h · a1 a2)
    have u5 := (c29 h u4 ·)
    have u6 := (c19 h u4 ·)
    have u7 := (c294 h · u6 u5)
    have u8 := (c17 h · u4)
    have u9 := yes (c513 h · u8)
    have u10 := yes (c517 h u4 ·)
    have u11 := (c312 h u4 ·)
    have u12 := yes (c271 h u4 ·)
    have u13 := (c244 h u4 ·)
    have u14 := yes (c208 h u4 ·)
    have u15 := (c142 h u4 ·)
    have u16 := (c141 h u4 ·)
    have u17 := yes (c126 h u4 ·)
    have u18 := yes (c125 h u4 ·)
    have u19 := (c21 h · u4)
    have u20 := (c12 h · u4)
    have u21 := (c712 h · a2)
    have u22 := (c516 h · a2)
    have u23 := yes (c514 h u9 · a0)
    have u24 := yes (c515 h u23 u22 ·)
    have u25 := (c73 h · u24)
    have u26 := (c77 h · u24)
    have u27 := yes (c743 h · u24 a0 u0 u2 u3 u7 u10 u11 u12 u13 u15 u16 u17 u18 u19 u20 a1 u21)
    have u28 := (c33 h · u27)
    have u29 := (c34 h · u27)
    have u30 := (c55 h u27 ·)
    have u31 := yes (c210 h u27 · u14)
    have u32 := (c252 h u13 · u29 a0)
    have u33 := (c319 h u11 · u30 a1)
    have u34 := (c256 h u24 · u32)
    have u35 := (c324 h u33 · u1 u3)
    have u36 := yes (c267 h u34 ·)
    have u37 := yes (c328 h u35 u21 ·)
    have u38 := (c185 h u36 ·)
    have u39 := (c220 h u37 ·)
    have u40 := (c369 h u37 ·)
    have u41 := (c182 h · u38 u25 u26)
    have u42 := (c218 h u0 u39 u31 ·)
    have u43 := (c363 h u24 u40 ·)
    have u44 := (c175 h · u41 u28 u29)
    have u45 := yes (c169 h u44 · u20)
    have u46 := yes (c201 h u45 ·)
    have u47 := yes (c347 h u45 ·)
    have u48 := (c211 h · u42 u46)
    exact c359 h u47 u43 a0 u30 u48

theorem c745 : ¬ E m 1 2 3 → ¬ E m 3 1 2 → False :=
  by
    intro a0 a1
    have u0 := yes (c734 h · a0 a1)
    have u1 := (c12 h · u0)
    have u2 := (c17 h · u0)
    have u3 := (c27 h · u0)
    have u4 := yes (c125 h u0 ·)
    have u5 := (c435 h u0 ·)
    have u6 := (c171 h · u1 u2)
    have u7 := yes (c313 h · u2 u3)
    have u8 := (c736 h · a0 a1)
    have u9 := yes (c740 h · a0 a1)
    have u10 := (c106 h · u9)
    have u11 := yes (c744 h · a0 a1)
    have u12 := (c50 h u11 ·)
    have u13 := (c51 h u11 ·)
    have u14 := (c52 h u11 ·)
    have u15 := (c173 h u11 · u6)
    have u16 := yes (c314 h u11 · u7)
    have u17 := yes (c129 h u4 · a0 u12 u13 u14)
    have u18 := yes (c323 h u16 · u8)
    have u19 := yes (c327 h u18 ·)
    have u20 := (c112 h · u19)
    have u21 := (c135 h u19 ·)
    have u22 := (c369 h u19 ·)
    have u23 := yes (c462 h u19 ·)
    have u24 := yes (c188 h · u20 a1)
    have u25 := (c367 h · u22 u8 u10)
    have u26 := (c353 h u11 u25 ·)
    have u27 := (c347 h · u26)
    have u28 := (c170 h · u27)
    have u29 := (c438 h · u27)
    have u30 := (c174 h u11 · u28 u6)
    have u31 := (c443 h u11 · u29 u5)
    have u32 := (c181 h · u24 u15 u30)
    have u33 := yes (c458 h u31 u23 · u32)
    have u34 := (c80 h u33 ·)
    have u35 := (c81 h u33 ·)
    exact c134 h u17 u21 u8 u10 u34 u35

theorem c746 : ¬ E m 2 1 2 → ¬ E m 3 1 2 → False :=
  by
    intro a0 a1
    have u0 := yes (c745 h · a1)
    have u1 := (c49 h · u0)
    have u2 := (c516 h · a1)
    have u3 := yes (c393 h · a1)
    have u4 := (c515 h · u2 a0)
    have u5 := yes (c389 h · u3 a0)
    have u6 := (c514 h · u4 u1)
    have u7 := yes (c379 h u0 u5 ·)
    have u8 := yes (c382 h · u5 u1)
    have u9 := yes (c513 h u6 ·)
    have u10 := (c374 h · u8)
    have u11 := (c9 h u9 ·)
    exact c377 h u7 u11 u10

theorem c747 : E m 0 1 2 → ¬ E m 0 0 2 → E m 3 2 3 → ¬ E m 3 1 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c369 h a2 ·)
    have u1 := yes (c746 h · a3)
    have u2 := (c363 h u1 u0 ·)
    have u3 := (c343 h a2 ·)
    have u4 := (c339 h u1 u3 ·)
    have u5 := (c219 h a2 ·)
    have u6 := (c216 h u1 u5 ·)
    have u7 := (c112 h · a2)
    have u8 := yes (c188 h · u7 a3)
    have u9 := yes (c745 h · a3)
    have u10 := (c49 h · u9)
    have u11 := (c44 h · u9)
    have u12 := (c2 h · a0)
    have u13 := (c167 h a0 ·)
    have u14 := (c168 h a0 ·)
    have u15 := yes (c207 h a0 ·)
    have u16 := (c178 h u14 · u11 u10)
    have u17 := (c212 h u9 u6 u15 ·)
    have u18 := yes (c181 h u1 u8 · u16)
    have u19 := (c203 h · u17)
    have u20 := yes (c177 h u13 u18 ·)
    have u21 := (c334 h u20 u4 ·)
    have u22 := (c351 h u20 u2 ·)
    have u23 := (c331 h · u21)
    exact c350 h u22 u12 a1 u19 u23

theorem c748 : ¬ E m 0 0 1 → W m 505 2 1 → ¬ E m 0 0 2 → ¬ W m 425 2 1 → ¬ W m 337 2 1 → ¬ W m 357 2 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c170 h · a0)
    have u1 := yes (c177 h u0 a1 ·)
    have u2 := (c209 h u1 a5 ·)
    have u3 := (c334 h u1 a4 ·)
    have u4 := (c646 h u1 a3 ·)
    have u5 := (c205 h · u2)
    have u6 := (c206 h · u2)
    have u7 := (c331 h · u3)
    have u8 := (c644 h · u4)
    exact c645 h u4 a0 a2 u8 u7 u5 u6

theorem c749 : ¬ E m 0 0 2 → E m 3 2 3 → ¬ E m 3 1 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c648 h a1 ·)
    have u1 := yes (c746 h · a2)
    have u2 := (c647 h u1 u0 ·)
    have u3 := (c429 h a1 ·)
    have u4 := (c422 h u1 u3 ·)
    have u5 := (c399 h a1 ·)
    have u6 := (c398 h u1 u5 ·)
    have u7 := (c369 h a1 ·)
    have u8 := (c363 h u1 u7 ·)
    have u9 := (c343 h a1 ·)
    have u10 := (c339 h u1 u9 ·)
    have u11 := (c219 h a1 ·)
    have u12 := (c215 h u1 u11 ·)
    have u13 := (c112 h · a1)
    have u14 := yes (c188 h · u13 a2)
    have u15 := yes (c745 h · a2)
    have u16 := (c62 h · u15)
    have u17 := (c49 h · u15)
    have u18 := (c44 h · u15)
    have u19 := (c747 h · a0 a1 a2)
    have u20 := (c171 h · a0 u19)
    have u21 := (c178 h u20 · u18 u17)
    have u22 := yes (c181 h u1 u14 · u21)
    have u23 := yes (c748 h · u22 a0 u2 u10 u12)
    have u24 := (c3 h u23 ·)
    have u25 := (c4 h u23 ·)
    have u26 := (c5 h u23 ·)
    have u27 := (c6 h u23 ·)
    have u28 := (c7 h u23 ·)
    have u29 := (c8 h u23 ·)
    have u30 := yes (c329 h u23 ·)
    have u31 := yes (c347 h u23 ·)
    have u32 := yes (c394 h u23 ·)
    have u33 := yes (c417 h · u19 u24 u25 u26 u27 u28 u29)
    have u34 := yes (c359 h u31 u8 u17 u16 ·)
    have u35 := (c336 h u34 u10 u30 ·)
    have u36 := (c397 h u34 u6 u32 ·)
    have u37 := (c418 h u34 u4 u33 ·)
    have u38 := (c332 h · u35)
    have u39 := (c395 h · u36)
    have u40 := yes (c396 h u36 u39 u38 ·)
    exact c416 h u40 u37

theorem c750 : E m 3 2 3 → ¬ E m 3 1 2 → False :=
  by
    intro a0 a1
    have u0 := yes (c745 h · a1)
    have u1 := (c370 h a0 ·)
    have u2 := yes (c749 h · a0 a1)
    have u3 := yes (c348 h u2 ·)
    have u4 := yes (c400 h u2 ·)
    have u5 := yes (c625 h u2 ·)
    have u6 := yes (c356 h u0 · u3)
    have u7 := yes (c403 h u0 · u4)
    have u8 := yes (c628 h u0 · u5)
    have u9 := yes (c368 h u6 u1 ·)
    have u10 := yes (c406 h u9 · u7)
    have u11 := yes (c631 h u9 · u8)
    have u12 := (c410 h · u10)
    have u13 := yes (c411 h u10 u12 ·)
    exact c636 h u13 u11

theorem c751 : E m 0 0 2 → ¬ E m 3 1 2 → False :=
  by
    intro a0 a1
    have u0 := yes (c745 h · a1)
    have u1 := (c62 h · u0)
    have u2 := (c49 h · u0)
    have u3 := yes (c746 h · a1)
    have u4 := (c750 h · a1)
    have u5 := (c327 h · u4)
    have u6 := (c320 h u3 u5 ·)
    have u7 := (c315 h · u6 u2 u1)
    have u8 := yes (c308 h · u4)
    have u9 := (c85 h u3 ·)
    have u10 := (c84 h u3 ·)
    have u11 := (c66 h u0 ·)
    have u12 := (c54 h u0 ·)
    have u13 := (c11 h a0 ·)
    have u14 := (c12 h a0 ·)
    have u15 := (c13 h a0 ·)
    have u16 := yes (c565 h a0 ·)
    have u17 := yes (c313 h u7 u13 ·)
    have u18 := (c533 h · u14)
    have u19 := (c28 h u17 ·)
    have u20 := yes (c569 h u17 ·)
    have u21 := (c535 h u0 · u18)
    have u22 := (c294 h · u15 u19)
    have u23 := (c534 h · u15 u19)
    have u24 := yes (c577 h u0 · u16 u20)
    have u25 := (c543 h u21 ·)
    have u26 := (c299 h u22 · u12 u11)
    have u27 := (c541 h u23 · u12 u11)
    have u28 := yes (c588 h u24 · u10 u9)
    have u29 := (c301 h · u8 u26)
    have u30 := yes (c594 h u28 u4 ·)
    have u31 := (c545 h u27 · u9 u29)
    exact c547 h u30 u25 u31

theorem c752 : E m 0 1 3 → ¬ E m 3 1 2 → False :=
  by
    intro a0 a1
    have u0 := (c751 h · a1)
    have u1 := yes (c745 h · a1)
    have u2 := (c49 h · u1)
    have u3 := (c62 h · u1)
    have u4 := yes (c746 h · a1)
    have u5 := (c750 h · a1)
    have u6 := (c692 h · u5)
    have u7 := (c683 h u4 u6 ·)
    have u8 := (c677 h · u7 u2 u3)
    have u9 := (c664 h · u8)
    have u10 := (c438 h · u9)
    have u11 := (c20 h · a0)
    have u12 := (c434 h a0 ·)
    have u13 := yes (c729 h · a0 a1)
    have u14 := yes (c668 h · u9 u0 u11)
    have u15 := (c446 h u1 · u12)
    have u16 := (c672 h · u7 u14)
    have u17 := yes (c454 h u4 u13 · u15)
    exact c449 h u10 u17 u16

theorem c753 : ¬ E m 2 3 4 → ¬ E m 3 1 2 → False :=
  by
    intro a0 a1
    have u0 := yes (c745 h · a1)
    have u1 := (c62 h · u0)
    have u2 := (c49 h · u0)
    have u3 := yes (c746 h · a1)
    have u4 := (c750 h · a1)
    have u5 := (c327 h · u4)
    have u6 := (c320 h u3 u5 ·)
    have u7 := (c315 h · u6 u2 u1)
    have u8 := (c752 h · a1)
    have u9 := yes (c313 h u7 · u8)
    have u10 := (c568 h u9 ·)
    have u11 := yes (c270 h u9 ·)
    have u12 := (c18 h u9 ·)
    have u13 := (c751 h · a1)
    have u14 := (c692 h · u4)
    have u15 := (c683 h u3 u14 ·)
    have u16 := (c677 h · u15 u2 u1)
    have u17 := (c664 h · u16)
    have u18 := (c85 h u3 ·)
    have u19 := (c84 h u3 ·)
    have u20 := (c75 h u3 ·)
    have u21 := (c66 h u0 ·)
    have u22 := (c56 h · u0)
    have u23 := (c54 h u0 ·)
    have u24 := (c44 h · u0)
    have u25 := yes (c393 h · a1)
    have u26 := (c735 h u21 u23 a0 u18 ·)
    have u27 := yes (c439 h · u26)
    have u28 := yes (c447 h u0 · u27)
    have u29 := (c377 h · u8 u26)
    have u30 := yes (c532 h · u26 u12)
    have u31 := yes (c536 h u0 · u30)
    have u32 := yes (c544 h u31 · a0)
    have u33 := yes (c548 h u32 ·)
    have u34 := (c123 h · u33)
    have u35 := yes (c306 h u33 ·)
    have u36 := yes (c592 h u33 ·)
    have u37 := (c289 h · u4 u34)
    have u38 := yes (c304 h · u35 u18 a0)
    have u39 := (c286 h · u37 u19 u18)
    have u40 := yes (c299 h · u38 u23 u21)
    have u41 := (c277 h u0 u39 u11 ·)
    have u42 := yes (c294 h u40 u12 ·)
    have u43 := (c269 h · u41)
    have u44 := (c570 h u42 ·)
    have u45 := yes (c437 h · u17 u13 u43)
    have u46 := yes (c668 h · u17 u13 u43)
    have u47 := (c245 h · u43 u8 u26)
    have u48 := (c579 h u0 · u10 u44)
    have u49 := (c672 h · u15 u46)
    have u50 := (c711 h u0 u29 u47 · u25)
    have u51 := yes (c589 h u48 u36 · u20 u19)
    have u52 := yes (c448 h u45 · u49 u24 u22)
    have u53 := yes (c267 h u50 ·)
    have u54 := yes (c453 h u51 · u52 u28)
    exact c460 h u53 u54

theorem c754 : ¬ E m 3 1 2 → False :=
  by
    intro a0
    have u0 := yes (c393 h · a0)
    have u1 := yes (c745 h · a0)
    have u2 := (c44 h · u1)
    have u3 := (c49 h · u1)
    have u4 := (c54 h u1 ·)
    have u5 := (c56 h · u1)
    have u6 := (c62 h · u1)
    have u7 := (c66 h u1 ·)
    have u8 := yes (c746 h · a0)
    have u9 := (c73 h · u8)
    have u10 := (c77 h · u8)
    have u11 := (c750 h · a0)
    have u12 := yes (c308 h · u11)
    have u13 := (c327 h · u11)
    have u14 := (c692 h · u11)
    have u15 := (c320 h u8 u13 ·)
    have u16 := (c683 h u8 u14 ·)
    have u17 := (c315 h · u15 u3 u6)
    have u18 := (c677 h · u16 u3 u6)
    have u19 := (c664 h · u18)
    have u20 := (c751 h · a0)
    have u21 := (c752 h · a0)
    have u22 := yes (c313 h u17 · u21)
    have u23 := (c18 h u22 ·)
    have u24 := yes (c753 h · a0)
    have u25 := (c17 h u22 ·)
    have u26 := (c89 h · u24)
    have u27 := yes (c301 h u24 u12 ·)
    have u28 := (c377 h · u21 u25)
    have u29 := yes (c299 h · u27 u4 u7)
    have u30 := yes (c294 h u29 u23 ·)
    have u31 := (c22 h · u30)
    have u32 := yes (c668 h · u19 u20 u31)
    have u33 := (c245 h · u31 u21 u25)
    have u34 := (c672 h · u16 u32)
    have u35 := (c711 h u1 u28 u33 · u0)
    have u36 := yes (c676 h u32 · u34 u2 u5)
    have u37 := yes (c267 h u35 ·)
    have u38 := yes (c685 h u36 · u9 u10 u26)
    exact c689 h u37 u38

theorem c755 : E m 3 0 1 → False :=
  by
    intro a0
    have u0 := yes (c754 h ·)
    exact c108 h a0 u0

theorem c756 : E m 3 1 3 → False :=
  by
    intro a0
    have u0 := yes (c754 h ·)
    exact c110 h u0 a0

theorem c757 : E m 3 0 2 → False :=
  by
    intro a0
    have u0 := yes (c754 h ·)
    exact c111 h a0 u0

theorem c758 : E m 3 2 3 → False :=
  by
    intro a0
    have u0 := yes (c754 h ·)
    exact c113 h u0 a0

theorem c759 : E m 3 2 4 → False :=
  by
    intro a0
    have u0 := yes (c754 h ·)
    exact c114 h u0 a0

theorem c760 : E m 3 2 5 → False :=
  by
    intro a0
    have u0 := yes (c754 h ·)
    exact c115 h u0 a0

theorem c761 : E m 3 2 6 → False :=
  by
    intro a0
    have u0 := yes (c754 h ·)
    exact c116 h u0 a0

theorem c762 : ¬ W m 507 3 1 → False :=
  by
    intro a0
    have u0 := yes (c754 h ·)
    exact c198 h u0 a0

theorem c763 : ¬ W m 507 3 2 → False :=
  by
    intro a0
    have u0 := yes (c754 h ·)
    exact c199 h u0 a0

theorem c764 : ¬ W m 503 3 1 → False :=
  by
    intro a0
    have u0 := yes (c754 h ·)
    exact c264 h u0 a0

theorem c765 : ¬ W m 503 3 2 → False :=
  by
    intro a0
    have u0 := yes (c754 h ·)
    exact c265 h u0 a0

theorem c766 : W m 485 3 1 → False :=
  by
    intro a0
    have u0 := yes (c754 h ·)
    exact c287 h u0 a0

theorem c767 : W m 485 3 2 → False :=
  by
    intro a0
    have u0 := yes (c754 h ·)
    exact c288 h u0 a0

theorem c768 : W m 498 3 1 → False :=
  by
    intro a0
    have u0 := yes (c754 h ·)
    exact c325 h u0 a0

theorem c769 : W m 498 3 2 → False :=
  by
    intro a0
    have u0 := yes (c754 h ·)
    exact c326 h u0 a0

theorem c770 : W m 186 3 1 → False :=
  by
    intro a0
    have u0 := yes (c754 h ·)
    exact c485 h u0 a0

theorem c771 : W m 467 3 2 → False :=
  by
    intro a0
    have u0 := yes (c754 h ·)
    exact c504 h u0 a0

theorem c772 : W m 373 3 2 → False :=
  by
    intro a0
    have u0 := yes (c754 h ·)
    exact c512 h u0 a0

theorem c773 : W m 489 3 1 → False :=
  by
    intro a0
    have u0 := yes (c754 h ·)
    exact c591 h u0 a0

theorem c774 : W m 438 3 2 → False :=
  by
    intro a0
    have u0 := yes (c754 h ·)
    exact c659 h u0 a0

theorem c775 : W m 497 3 1 → False :=
  by
    intro a0
    have u0 := yes (c754 h ·)
    exact c690 h u0 a0

theorem c776 : W m 497 3 2 → False :=
  by
    intro a0
    have u0 := yes (c754 h ·)
    exact c691 h u0 a0

theorem c777 : W m 505 3 0 → False :=
  by
    intro a0
    have u0 := (c755 h ·)
    have u1 := (c757 h ·)
    exact c186 h a0 u0 u1

theorem c778 : ¬ W m 492 3 3 → False :=
  by
    intro a0
    have u0 := (c758 h ·)
    exact c308 h a0 u0

theorem c779 : W m 500 3 2 → False :=
  by
    intro a0
    have u0 := (c758 h ·)
    exact c563 h a0 u0

theorem c780 : ¬ W m 498 3 3 → False :=
  by
    intro a0
    have u0 := (c758 h ·)
    have u1 := (c756 h ·)
    exact c328 h a0 u1 u0

theorem c781 : W m 492 3 2 → False :=
  by
    intro a0
    have u0 := (c759 h ·)
    have u1 := (c758 h ·)
    exact c307 h a0 u1 u0

theorem c782 : W m 444 3 2 → False :=
  by
    intro a0
    have u0 := (c760 h ·)
    have u1 := (c758 h ·)
    have u2 := (c759 h ·)
    have u3 := (c761 h ·)
    exact c643 h a0 u1 u2 u0 u3

theorem c783 : ¬ E m 1 0 1 → W m 497 1 0 → W m 505 1 0 → E m 1 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c776 h ·)
    have u1 := (c775 h ·)
    have u2 := (c777 h ·)
    have u3 := (c56 h · a3)
    have u4 := (c44 h · a3)
    have u5 := yes (c175 h a2 · a0 u4)
    have u6 := yes (c676 h a1 · a0 u4 u3)
    have u7 := (c682 h · u0 u6)
    have u8 := (c681 h · u1 u6)
    exact c182 h u5 u2 u8 u7

theorem c784 : W m 503 2 2 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → E m 1 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c249 h a3 a0 ·)
    have u1 := yes (c250 h a3 a0 ·)
    have u2 := (c244 h · u0)
    exact c245 h u1 a1 a2 u2

theorem c785 : E m 0 3 4 → ¬ E m 0 2 3 → ¬ E m 0 0 3 → ¬ E m 0 0 1 → E m 1 2 3 → ¬ E m 0 0 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c775 h ·)
    have u1 := (c776 h ·)
    have u2 := (c766 h ·)
    have u3 := yes (c668 h · a3 a5 a2)
    have u4 := yes (c169 h · a3 a5)
    have u5 := yes (c783 h · u3 u4 a4)
    have u6 := yes (c672 h u5 · u3)
    have u7 := (c683 h · u1 u6)
    have u8 := yes (c686 h u6 u0 u7 ·)
    have u9 := (c31 h · a0)
    have u10 := (c32 h · a0)
    have u11 := yes (c272 h · a3 a5 a2 u9)
    have u12 := yes (c273 h · a1 u10)
    have u13 := yes (c274 h u5 · u11)
    have u14 := yes (c278 h a4 · u12)
    exact c283 h u8 u2 u13 u14

theorem c786 : ¬ E m 0 0 3 → ¬ E m 0 0 1 → ¬ E m 0 1 3 → E m 1 2 3 → ¬ E m 0 0 2 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c776 h ·)
    have u1 := (c775 h ·)
    have u2 := yes (c765 h ·)
    have u3 := (c781 h ·)
    have u4 := (c773 h ·)
    have u5 := yes (c169 h · a1 a4)
    have u6 := (c66 h a3 ·)
    have u7 := (c54 h a3 ·)
    have u8 := yes (c668 h · a1 a4 a0)
    have u9 := yes (c783 h · u8 u5 a3)
    have u10 := yes (c672 h u9 · u8)
    have u11 := (c683 h · u0 u10)
    have u12 := yes (c686 h u10 u1 u11 ·)
    have u13 := (c94 h u12 ·)
    have u14 := (c95 h u12 ·)
    have u15 := (c784 h · a0 a2 a3)
    have u16 := yes (c262 h u15 u2 · u11)
    have u17 := (c79 h u16 ·)
    have u18 := (c302 h · u3 u13 u17)
    have u19 := (c735 h u6 u7 u14 u17 ·)
    have u20 := (c785 h · u19 a0 a1 a3 a4)
    have u21 := yes (c293 h · u20)
    have u22 := yes (c572 h · u20)
    have u23 := (c295 h a3 u18 · u21)
    have u24 := yes (c578 h a3 · u22)
    have u25 := (c585 h u12 u4 · u24)
    have u26 := (c574 h u9 u25 ·)
    have u27 := yes (c292 h u23 u19 ·)
    have u28 := yes (c571 h u26 a1 a4 a0 ·)
    exact c30 h u28 u27

theorem c787 : E m 2 3 5 → W m 257 2 3 → W m 385 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c407 h a0 · a2)
    have u1 := yes (c632 h a0 · a1)
    have u2 := yes (c412 h u0 ·)
    exact c637 h u2 u1

theorem c788 : ¬ E m 2 3 4 → ¬ E m 2 3 5 → W m 481 2 3 → W m 449 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c368 h a2 · a0)
    have u1 := yes (c237 h a3 · a0 a1)
    have u2 := yes (c371 h u0 ·)
    exact c239 h u2 u1

theorem c789 : E m 0 0 3 → E m 1 2 3 → False :=
  by
    intro a0 a1
    have u0 := yes (c223 h a0 ·)
    have u1 := yes (c349 h a0 ·)
    have u2 := yes (c401 h a0 ·)
    have u3 := yes (c626 h a0 ·)
    have u4 := yes (c229 h a1 · u0)
    have u5 := yes (c357 h a1 · u1)
    have u6 := yes (c404 h a1 · u2)
    have u7 := yes (c629 h a1 · u3)
    have u8 := (c787 h · u7 u6)
    have u9 := yes (c788 h · u8 u5 u4)
    have u10 := yes (c235 h u9 · u4)
    have u11 := yes (c406 h u9 · u6)
    have u12 := yes (c241 h u10 ·)
    exact c410 h u12 u11

theorem c790 : ¬ E m 3 3 4 → ¬ E m 2 3 4 → ¬ E m 2 2 4 → E m 1 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c759 h ·)
    have u1 := (c66 h a3 ·)
    have u2 := (c54 h a3 ·)
    have u3 := (c697 h · a0)
    have u4 := yes (c549 h · u0 a0)
    have u5 := (c696 h · u3 a1)
    have u6 := yes (c545 h · u4 a2 a1)
    have u7 := (c695 h · u5 u1)
    have u8 := yes (c541 h · u6 u2 u1)
    have u9 := yes (c694 h u7 ·)
    exact c531 h u9 u8

theorem c791 : ¬ E m 0 1 3 → E m 1 2 3 → ¬ E m 0 0 2 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c764 h ·)
    have u1 := yes (c765 h ·)
    have u2 := (c775 h ·)
    have u3 := (c789 h · a1)
    have u4 := (c66 h a1 ·)
    have u5 := (c62 h · a1)
    have u6 := (c54 h a1 ·)
    have u7 := (c49 h · a1)
    have u8 := (c784 h · u3 a0 a1)
    have u9 := yes (c786 h u3 · a0 a1 a2)
    have u10 := (c256 h · u0 u8)
    have u11 := yes (c262 h u8 u1 · u10)
    have u12 := yes (c664 h u9 ·)
    have u13 := (c79 h u11 ·)
    have u14 := yes (c677 h u12 · u7 u5)
    have u15 := yes (c686 h u14 u2 u10 ·)
    have u16 := (c95 h u15 ·)
    have u17 := (c96 h u15 ·)
    have u18 := (c97 h u15 ·)
    have u19 := (c98 h u15 ·)
    have u20 := (c735 h u4 u6 u16 u13 ·)
    have u21 := yes (c790 h · u16 u13 a1)
    have u22 := (c529 h u21 ·)
    have u23 := (c604 h u21 ·)
    have u24 := (c615 h u21 ·)
    have u25 := (c527 h · u22 u16 u17 u18)
    have u26 := (c603 h · u23 u16 u17 u18 u19)
    have u27 := (c614 h · u24 u16 u17 u18 u19)
    have u28 := (c521 h a1 u25 ·)
    have u29 := (c599 h a1 u26 ·)
    have u30 := (c611 h a1 u27 ·)
    have u31 := (c518 h · u28)
    have u32 := (c596 h · u29)
    have u33 := (c610 h · u30)
    exact c519 h u28 u20 u33 u31 u32

theorem c792 : E m 1 2 3 → ¬ E m 0 0 2 → False :=
  by
    intro a0 a1
    have u0 := yes (c762 h ·)
    have u1 := (c775 h ·)
    have u2 := (c770 h ·)
    have u3 := (c44 h · a0)
    have u4 := (c49 h · a0)
    have u5 := (c62 h · a0)
    have u6 := (c789 h · a0)
    have u7 := yes (c791 h · a0 a1)
    have u8 := (c3 h · u7)
    have u9 := (c9 h · u7)
    have u10 := yes (c466 h u7 ·)
    have u11 := yes (c467 h u7 ·)
    have u12 := yes (c169 h · u8 a1)
    have u13 := yes (c668 h · u8 a1 u6)
    have u14 := (c190 h · a1 u9)
    have u15 := yes (c475 h a0 · u11)
    have u16 := yes (c783 h · u13 u12 a0)
    have u17 := (c193 h u14 · u3 u4)
    have u18 := (c37 h u16 ·)
    have u19 := (c38 h u16 ·)
    have u20 := (c39 h u16 ·)
    have u21 := (c40 h u16 ·)
    have u22 := (c41 h u16 ·)
    have u23 := yes (c672 h u16 · u13)
    have u24 := (c195 h · u0 u17)
    have u25 := yes (c477 h u10 · u4 u5 u18 u19 u20 u21 u22)
    have u26 := yes (c686 h u23 u1 u24 ·)
    exact c479 h u26 u2 u25 u15

theorem c793 : E m 2 0 2 → W m 435 3 4 → W m 467 3 4 → ¬ E m 1 3 4 → ¬ W m 435 1 2 → ¬ W m 467 1 2 → E m 0 2 3 → ¬ E m 2 3 4 → ¬ E m 2 2 3 → ¬ E m 2 1 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c782 h ·)
    have u1 := yes (c638 h a6 ·)
    have u2 := (c72 h a0 ·)
    have u3 := (c79 h a0 ·)
    have u4 := (c80 h a0 ·)
    have u5 := (c81 h a0 ·)
    have u6 := yes (c503 h · a2 u2 a9 u3 a7)
    have u7 := yes (c735 h a3 · a7 u3 a6)
    have u8 := yes (c608 h · a1 u2 a9 u3 a7)
    have u9 := (c642 h · u0 a8 u3 u4 u5)
    have u10 := yes (c501 h u7 u6 a5 ·)
    have u11 := yes (c607 h u7 u8 a4 ·)
    have u12 := (c641 h u7 u9 u1 ·)
    have u13 := (c497 h · u10)
    have u14 := (c605 h · u11)
    exact c640 h u12 u13 u14

theorem c794 : E m 2 1 3 → ¬ E m 0 0 2 → False :=
  by
    intro a0 a1
    have u0 := yes (c762 h ·)
    have u1 := (c769 h ·)
    have u2 := (c776 h ·)
    have u3 := yes (c778 h ·)
    have u4 := (c779 h ·)
    have u5 := (c766 h ·)
    have u6 := yes (c765 h ·)
    have u7 := (c792 h · a1)
    have u8 := (c74 h · a0)
    have u9 := (c75 h · a0)
    have u10 := (c76 h a0 ·)
    have u11 := (c94 h a0 ·)
    have u12 := (c95 h a0 ·)
    have u13 := (c96 h a0 ·)
    have u14 := yes (c196 h · u0 u8)
    have u15 := (c323 h · u1 u11)
    have u16 := (c687 h · u2 u11)
    have u17 := yes (c303 h · u3 u11)
    have u18 := (c562 h · u4 u11)
    have u19 := (c316 h · u15 u7)
    have u20 := yes (c298 h · u17 u7)
    have u21 := (c561 h · u18 u7)
    have u22 := (c309 h · u19)
    have u23 := (c291 h · u20)
    have u24 := yes (c560 h u21 ·)
    have u25 := (c190 h · a1 u22)
    have u26 := (c498 h · a1 u22)
    have u27 := (c606 h · a1 u22)
    have u28 := yes (c694 h · u23)
    have u29 := (c19 h u24 ·)
    have u30 := (c21 h · u24)
    have u31 := (c244 h u24 ·)
    have u32 := yes (c271 h u24 ·)
    have u33 := (c191 h · u14 u25)
    have u34 := (c294 h · u29 u23)
    have u35 := (c296 h · u17 u34)
    have u36 := yes (c695 h u28 · u35)
    have u37 := yes (c281 h u32 · u35)
    have u38 := yes (c696 h u36 · u12)
    have u39 := (c283 h a0 u5 · u37)
    have u40 := yes (c697 h u38 ·)
    have u41 := (c239 h u40 ·)
    have u42 := (c240 h u40 ·)
    have u43 := yes (c505 h u40 ·)
    have u44 := yes (c609 h u40 ·)
    have u45 := (c237 h · u41 u12 u13)
    have u46 := (c793 h · u44 u43 u35 u27 u26 u24 u12 u11 u10)
    have u47 := yes (c262 h · u6 u46 u9)
    have u48 := yes (c252 h u31 u47 · u33)
    have u49 := (c45 h u48 ·)
    have u50 := (c673 h u48 u16 ·)
    have u51 := yes (c735 h u35 u49 u12 · u24)
    have u52 := yes (c668 h u50 · a1 u30)
    have u53 := (c234 h u51 u42 ·)
    have u54 := yes (c221 h u52 ·)
    have u55 := yes (c268 h u52 ·)
    have u56 := (c227 h · u53 u54)
    have u57 := (c226 h · u45 u54)
    exact c279 h u55 u39 u33 u57 u56

theorem c795 : E m 2 2 4 → ¬ E m 0 1 2 → ¬ E m 2 1 2 → ¬ E m 0 0 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c763 h ·)
    have u1 := (c769 h ·)
    have u2 := (c776 h ·)
    have u3 := yes (c778 h ·)
    have u4 := (c779 h ·)
    have u5 := yes (c780 h ·)
    have u6 := (c773 h ·)
    have u7 := (c190 h · a3 a1)
    have u8 := (c794 h · a3)
    have u9 := (c792 h · a3)
    have u10 := (c79 h · a0)
    have u11 := (c88 h · a0)
    have u12 := (c104 h · a0)
    have u13 := yes (c197 h · u0 u10 a2)
    have u14 := (c323 h · u1 u11)
    have u15 := (c687 h · u2 u11)
    have u16 := yes (c303 h · u3 u11)
    have u17 := (c562 h · u4 u11)
    have u18 := yes (c324 h · u5 u8 u11)
    have u19 := (c587 h · u6 a2 u8 u12)
    have u20 := yes (c298 h · u16 u9)
    have u21 := (c561 h · u17 u9)
    have u22 := (c291 h · u20)
    have u23 := yes (c560 h u21 ·)
    have u24 := yes (c572 h · u22)
    have u25 := (c21 h · u23)
    have u26 := (c27 h · u23)
    have u27 := (c312 h u23 ·)
    have u28 := yes (c313 h · a1 u26)
    have u29 := yes (c319 h u27 u18 · u9)
    have u30 := (c314 h · u14 u28)
    have u31 := (c576 h u29 u19 · u24)
    have u32 := yes (c193 h u7 u13 · u30)
    have u33 := (c564 h · u31)
    have u34 := (c673 h u32 u15 ·)
    exact c668 h u34 u33 a3 u25

theorem c796 : E m 0 2 3 → ¬ E m 1 2 4 → E m 3 3 4 → ¬ E m 2 3 4 → ¬ E m 2 2 4 → ¬ W m 497 1 2 → ¬ E m 0 1 2 → ¬ W m 498 2 1 → ¬ E m 1 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c756 h ·)
    have u1 := (c758 h ·)
    have u2 := (c781 h ·)
    have u3 := (c117 h · a2)
    have u4 := yes (c693 h · u3 u0 u1)
    have u5 := (c239 h a2 ·)
    have u6 := (c27 h · a0)
    have u7 := yes (c290 h a0 ·)
    have u8 := (c667 h a0 ·)
    have u9 := yes (c735 h · a1 a3 a4 a0)
    have u10 := yes (c313 h · a6 u6)
    have u11 := yes (c297 h u7 · a8 a1)
    have u12 := (c57 h · u9)
    have u13 := (c63 h · u9)
    have u14 := yes (c302 h u11 u2 · a4)
    have u15 := yes (c315 h u10 a7 · u13)
    have u16 := (c680 h u8 · u12 u13 a8)
    have u17 := (c232 h u14 u5 ·)
    have u18 := (c225 h u15 u17 ·)
    have u19 := yes (c684 h u14 u4 · u16)
    have u20 := (c221 h · u18)
    have u21 := yes (c674 h u15 u19 · a5)
    exact c669 h u21 u20

theorem c797 : E m 1 1 2 → ¬ W m 308 2 2 → ¬ W m 356 2 2 → ¬ W m 420 2 2 → ¬ E m 0 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c51 h a0 ·)
    have u1 := (c52 h a0 ·)
    have u2 := (c53 h a0 ·)
    have u3 := (c601 h · a2 a6 a5 u0 u1 u2)
    have u4 := (c612 h · a1 a6 a5 u0 u1 u2)
    have u5 := (c523 h · a3 a6 a5 u0 u1)
    have u6 := (c595 h · u3)
    have u7 := (c596 h · u3)
    have u8 := (c610 h · u4)
    exact c519 h u5 a4 u8 u6 u7

theorem c798 : E m 1 0 2 → ¬ W m 308 2 2 → ¬ W m 356 2 2 → ¬ W m 420 2 2 → ¬ E m 0 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c46 h a0 ·)
    have u1 := (c47 h a0 ·)
    have u2 := (c48 h a0 ·)
    have u3 := (c601 h · a2 a6 a5 u0 u1 u2)
    have u4 := (c612 h · a1 a6 a5 u0 u1 u2)
    have u5 := (c523 h · a3 a6 a5 u0 u1)
    have u6 := (c595 h · u3)
    have u7 := (c596 h · u3)
    have u8 := (c610 h · u4)
    exact c519 h u5 a4 u8 u6 u7

theorem c799 : ¬ E m 1 2 4 → E m 3 3 4 → ¬ E m 2 3 4 → ¬ E m 2 2 4 → ¬ W m 497 1 2 → ¬ W m 507 1 2 → ¬ E m 0 1 2 → ¬ W m 498 2 1 → ¬ E m 2 1 2 → ¬ E m 1 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c779 h ·)
    have u1 := yes (c763 h ·)
    have u2 := (c615 h a1 ·)
    have u3 := (c604 h a1 ·)
    have u4 := (c529 h a1 ·)
    have u5 := (c796 h · a0 a1 a2 a3 a4 a6 a7 a9)
    have u6 := yes (c560 h · u5)
    have u7 := yes (c561 h u6 · a9)
    have u8 := yes (c562 h u7 u0 ·)
    have u9 := (c525 h u8 u4 ·)
    have u10 := (c602 h u8 u3 ·)
    have u11 := (c613 h u8 u2 ·)
    have u12 := (c797 h · u11 u10 u9 u5 a0 a9)
    have u13 := (c798 h · u11 u10 u9 u5 a0 a9)
    have u14 := (c78 h · u8)
    have u15 := (c193 h a5 · u13 u12)
    exact c197 h u15 u1 u14 a8

theorem c800 : E m 3 3 4 → ¬ E m 2 3 4 → ¬ E m 2 2 4 → ¬ W m 497 1 2 → ¬ W m 435 1 2 → ¬ W m 467 1 2 → ¬ W m 507 1 2 → ¬ E m 0 1 2 → ¬ W m 498 2 1 → ¬ E m 2 1 2 → ¬ E m 1 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have u0 := yes (c763 h ·)
    have u1 := (c779 h ·)
    have u2 := (c782 h ·)
    have u3 := (c346 h a0 ·)
    have u4 := yes (c505 h a0 ·)
    have u5 := yes (c609 h a0 ·)
    have u6 := yes (c799 h · a0 a1 a2 a3 a6 a7 a8 a9 a10)
    have u7 := (c45 h · u6)
    have u8 := (c50 h · u6)
    have u9 := (c69 h u6 ·)
    have u10 := (c193 h a6 · u7 u8)
    have u11 := yes (c197 h u10 u0 · a9)
    have u12 := (c78 h u11 ·)
    have u13 := (c80 h u11 ·)
    have u14 := (c81 h u11 ·)
    have u15 := (c562 h · u1 u12)
    have u16 := (c642 h · u2 u12 a2 u13 u14)
    have u17 := (c561 h · u15 a10)
    have u18 := yes (c560 h u17 ·)
    have u19 := yes (c638 h u18 ·)
    have u20 := yes (c793 h u11 u5 u4 u9 a4 a5 u18 a1 u12 ·)
    have u21 := (c641 h u6 u16 u19 ·)
    have u22 := (c341 h u20 u3 ·)
    have u23 := (c639 h · u21)
    have u24 := (c337 h u6 u22 ·)
    have u25 := yes (c640 h u21 u23 ·)
    exact c332 h u25 u24

theorem c801 : E m 0 2 3 → ¬ W m 484 2 3 → ¬ W m 481 3 3 → ¬ E m 0 1 2 → ¬ W m 498 2 1 → ¬ E m 0 0 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c778 h ·)
    have u1 := yes (c764 h ·)
    have u2 := (c775 h ·)
    have u3 := (c19 h a0 ·)
    have u4 := (c21 h · a0)
    have u5 := (c27 h · a0)
    have u6 := (c29 h a0 ·)
    have u7 := (c244 h a0 ·)
    have u8 := yes (c530 h a0 ·)
    have u9 := (c294 h · u3 u6)
    have u10 := yes (c313 h · a3 u5)
    have u11 := yes (c540 h u8 a1 ·)
    have u12 := (c296 h u11 · u9)
    have u13 := (c57 h · u11)
    have u14 := (c63 h · u11)
    have u15 := yes (c303 h u12 u0 ·)
    have u16 := yes (c315 h u10 a4 · u14)
    have u17 := (c365 h u15 a2 ·)
    have u18 := (c35 h · u16)
    have u19 := (c43 h · u16)
    have u20 := (c247 h u16 · u7)
    have u21 := (c353 h u16 u17 ·)
    have u22 := yes (c261 h u20 u1 ·)
    have u23 := (c347 h · u21)
    have u24 := (c681 h u22 u2 ·)
    have u25 := yes (c668 h · u23 a5 u4)
    exact c676 h u25 u24 u18 u19 u13

theorem c802 : E m 1 1 2 → ¬ W m 484 2 2 → ¬ E m 0 2 3 → ¬ W m 488 2 3 → ¬ E m 1 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c779 h ·)
    have u1 := yes (c765 h ·)
    have u2 := (c772 h ·)
    have u3 := (c774 h ·)
    have u4 := yes (c560 h · a2)
    have u5 := yes (c561 h u4 · a4)
    have u6 := yes (c562 h u5 u0 ·)
    have u7 := yes (c259 h u6 u1 ·)
    have u8 := (c42 h a0 ·)
    have u9 := (c50 h a0 ·)
    have u10 := (c539 h · a1 a4 u9)
    have u11 := yes (c532 h u10 a2 ·)
    have u12 := (c32 h u11 ·)
    have u13 := yes (c507 h u11 ·)
    have u14 := yes (c508 h u11 ·)
    have u15 := yes (c652 h u11 ·)
    have u16 := yes (c653 h u11 ·)
    have u17 := yes (c694 h · u12)
    have u18 := yes (c509 h a0 · u13)
    have u19 := yes (c654 h a0 · u15)
    have u20 := yes (c695 h u17 a3 ·)
    have u21 := (c511 h u6 u2 u18 ·)
    have u22 := (c658 h u6 u3 u19 ·)
    have u23 := (c57 h · u20)
    have u24 := (c510 h u20 u21 · u14)
    have u25 := (c656 h u20 u22 · u16)
    have u26 := yes (c253 h · u7 u23 u8 a4)
    have u27 := (c506 h · u24)
    have u28 := (c651 h · u25)
    exact c245 h u26 u27 u28 a2

theorem c803 : ¬ E m 2 3 4 → ¬ E m 0 1 2 → ¬ E m 2 1 2 → ¬ E m 0 0 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c768 h ·)
    have u1 := (c779 h ·)
    have u2 := yes (c763 h ·)
    have u3 := (c774 h ·)
    have u4 := (c795 h · a1 a2 a3)
    have u5 := (c670 h · a3 a1)
    have u6 := (c606 h · a3 a1)
    have u7 := (c498 h · a3 a1)
    have u8 := (c190 h · a3 a1)
    have u9 := (c794 h · a3)
    have u10 := (c322 h · u0 a2 u9)
    have u11 := (c792 h · a3)
    have u12 := (c800 h · a0 u4 u5 u6 u7 u8 a1 u10 a2 u11)
    have u13 := (c371 h · u12)
    have u14 := (c548 h · u12)
    have u15 := (c697 h · u12)
    have u16 := (c544 h · u14 a0)
    have u17 := (c696 h · u15 a0)
    have u18 := (c801 h · u16 u13 a1 u10 a3)
    have u19 := yes (c560 h · u18)
    have u20 := yes (c561 h u19 · u11)
    have u21 := yes (c562 h u20 u1 ·)
    have u22 := (c78 h · u21)
    have u23 := (c542 h u21 u14 ·)
    have u24 := yes (c197 h · u2 u22 a2)
    have u25 := (c802 h · u23 u18 u17 u11)
    have u26 := yes (c193 h u8 u24 · u25)
    have u27 := (c45 h u26 ·)
    have u28 := (c46 h u26 ·)
    have u29 := (c47 h u26 ·)
    have u30 := (c539 h · u23 u11 u27)
    have u31 := yes (c532 h u30 u18 ·)
    have u32 := (c32 h u31 ·)
    have u33 := yes (c652 h u31 ·)
    have u34 := yes (c653 h u31 ·)
    have u35 := yes (c694 h · u32)
    have u36 := yes (c657 h u33 · u11 u27 u28 u29)
    have u37 := yes (c695 h u35 u17 ·)
    have u38 := (c658 h u21 u3 u36 ·)
    have u39 := (c63 h · u37)
    have u40 := (c656 h u37 u38 · u34)
    have u41 := (c315 h · u10 u25 u39)
    have u42 := (c651 h · u40)
    exact c313 h u41 a1 u42

theorem c804 : ¬ E m 0 1 2 → ¬ E m 2 1 2 → ¬ E m 0 0 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c769 h ·)
    have u1 := (c779 h ·)
    have u2 := yes (c780 h ·)
    have u3 := (c781 h ·)
    have u4 := (c766 h ·)
    have u5 := yes (c765 h ·)
    have u6 := (c776 h ·)
    have u7 := (c794 h · a2)
    have u8 := (c792 h · a2)
    have u9 := (c795 h · a0 a1 a2)
    have u10 := yes (c803 h · a0 a1 a2)
    have u11 := (c99 h · u10)
    have u12 := (c105 h · u10)
    have u13 := (c323 h · u0 u11)
    have u14 := (c562 h · u1 u11)
    have u15 := yes (c324 h · u2 u7 u11)
    have u16 := (c302 h · u3 u11 u9)
    have u17 := (c285 h · u4 a1 u7 u12)
    have u18 := (c561 h · u14 u8)
    have u19 := yes (c560 h u18 ·)
    have u20 := (c21 h · u19)
    have u21 := (c27 h · u19)
    have u22 := (c244 h u19 ·)
    have u23 := yes (c271 h u19 ·)
    have u24 := yes (c290 h u19 ·)
    have u25 := (c312 h u19 ·)
    have u26 := yes (c313 h · a0 u21)
    have u27 := yes (c297 h u24 u16 u8 ·)
    have u28 := yes (c319 h u25 u15 · u8)
    have u29 := (c314 h · u13 u26)
    have u30 := (c45 h · u27)
    have u31 := (c36 h · u28)
    have u32 := (c55 h · u28)
    have u33 := (c276 h u28 u17 · u23)
    have u34 := (c252 h u22 · u30 u29)
    have u35 := (c268 h · u33)
    have u36 := yes (c262 h u34 u5 · a1)
    have u37 := yes (c668 h · u35 a2 u20)
    have u38 := (c682 h u36 u6 ·)
    exact c676 h u37 u38 u31 u30 u32

theorem c805 : E m 1 1 3 → E m 0 1 2 → ¬ E m 0 0 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c769 h ·)
    have u1 := (c774 h ·)
    have u2 := yes (c762 h ·)
    have u3 := (c775 h ·)
    have u4 := (c792 h · a2)
    have u5 := yes (c309 h a1 ·)
    have u6 := yes (c316 h u5 · u4)
    have u7 := yes (c323 h u6 u0 ·)
    have u8 := (c17 h a1 ·)
    have u9 := yes (c560 h · u8)
    have u10 := yes (c561 h u9 · u4)
    have u11 := yes (c373 h a1 ·)
    have u12 := yes (c381 h u11 · u4)
    have u13 := (c9 h a1 ·)
    have u14 := (c377 h · u13 u8)
    have u15 := yes (c650 h a1 ·)
    have u16 := yes (c649 h a1 ·)
    have u17 := yes (c372 h a1 ·)
    have u18 := (c189 h a1 ·)
    have u19 := (c2 h · a1)
    have u20 := (c36 h · a0)
    have u21 := (c55 h · a0)
    have u22 := yes (c378 h a0 · u17)
    have u23 := yes (c655 h a0 · u16)
    have u24 := (c192 h u18 · u20)
    have u25 := yes (c388 h u7 · u12 u22)
    have u26 := (c658 h u7 u1 · u23)
    have u27 := yes (c196 h u24 u2 ·)
    have u28 := (c720 h · u14 u10 u4 u25)
    have u29 := (c681 h u27 u3 ·)
    have u30 := yes (c668 h · u19 a2 u28)
    have u31 := yes (c676 h u30 u29 u20 · u21)
    have u32 := (c45 h u31 ·)
    have u33 := (c46 h u31 ·)
    have u34 := (c47 h u31 ·)
    exact c657 h u15 u26 u4 u32 u33 u34

theorem c806 : ¬ E m 1 0 3 → W m 497 2 3 → W m 489 2 3 → ¬ W m 485 2 3 → ¬ E m 1 1 3 → ¬ E m 0 2 4 → ¬ E m 0 2 3 → ¬ E m 0 1 4 → ¬ E m 0 1 3 → ¬ E m 1 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := yes (c680 h · a1 a0 a4 a9)
    have u1 := yes (c583 h · a2 a0 a4 a9)
    have u2 := yes (c671 h u0 · a8 a6)
    have u3 := (c570 h · u1)
    have u4 := (c1 h u2 ·)
    have u5 := yes (c269 h u2 ·)
    have u6 := (c573 h · u4 a7 a5 u3)
    have u7 := yes (c281 h u5 a3 ·)
    exact c581 h u7 a2 u6

theorem c807 : ¬ E m 1 2 4 → ¬ E m 1 1 2 → E m 0 1 2 → ¬ E m 0 0 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c769 h ·)
    have u1 := (c767 h ·)
    have u2 := (c758 h ·)
    have u3 := (c756 h ·)
    have u4 := (c805 h · a2 a3)
    have u5 := (c792 h · a3)
    have u6 := yes (c309 h a2 ·)
    have u7 := yes (c316 h u6 · u5)
    have u8 := yes (c323 h u7 u0 ·)
    have u9 := (c17 h a2 ·)
    have u10 := (c18 h a2 ·)
    have u11 := yes (c532 h · u9 u10)
    have u12 := (c666 h a2 ·)
    have u13 := (c568 h a2 ·)
    have u14 := yes (c270 h a2 ·)
    have u15 := (c10 h a2 ·)
    have u16 := (c9 h a2 ·)
    have u17 := (c2 h · a2)
    have u18 := yes (c539 h u11 · u5 a0)
    have u19 := yes (c280 h u14 · u5 a0)
    have u20 := yes (c542 h u8 · u18)
    have u21 := (c284 h u8 u1 u19 ·)
    have u22 := yes (c548 h u20 ·)
    have u23 := (c117 h · u22)
    have u24 := (c239 h u22 ·)
    have u25 := (c345 h u22 ·)
    have u26 := (c529 h u22 ·)
    have u27 := yes (c592 h u22 ·)
    have u28 := (c604 h u22 ·)
    have u29 := (c615 h u22 ·)
    have u30 := yes (c693 h · u23 u3 u2)
    have u31 := (c233 h u8 u24 ·)
    have u32 := (c342 h u8 u25 ·)
    have u33 := (c525 h u8 u26 ·)
    have u34 := (c602 h u8 u28 ·)
    have u35 := (c613 h u8 u29 ·)
    have u36 := (c798 h · u35 u34 u33 u9 a0 u5)
    have u37 := (c582 h u13 · u36 a1)
    have u38 := (c679 h u12 · u36 a1)
    have u39 := yes (c586 h u8 u27 u37 ·)
    have u40 := yes (c684 h u8 u30 u38 ·)
    have u41 := yes (c806 h · u40 u39 u21 u4 u10 u9 u15 u16 u5)
    have u42 := (c224 h u41 u31 ·)
    have u43 := (c335 h u41 u32 ·)
    have u44 := (c275 h u41 u21 ·)
    have u45 := (c223 h · u42)
    have u46 := (c331 h · u43)
    exact c272 h u44 u17 a3 u45 u46

theorem c808 : E m 0 0 4 → E m 1 0 3 → E m 1 2 4 → E m 2 2 3 → W m 467 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c771 h ·)
    have u1 := yes (c494 h a0 ·)
    have u2 := yes (c495 h a0 ·)
    have u3 := yes (c499 h a1 · u1)
    have u4 := yes (c500 h a2 · a4 u2)
    exact c502 h a3 u0 u4 u3

theorem c809 : ¬ E m 0 0 3 → E m 1 0 3 → E m 1 2 4 → E m 0 1 2 → ¬ E m 0 0 2 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c762 h ·)
    have u1 := (c773 h ·)
    have u2 := (c769 h ·)
    have u3 := yes (c496 h a3 ·)
    have u4 := (c792 h · a4)
    have u5 := yes (c309 h a3 ·)
    have u6 := yes (c316 h u5 · u4)
    have u7 := yes (c323 h u6 u2 ·)
    have u8 := (c808 h · a1 a2 u7 u3)
    have u9 := (c189 h a3 ·)
    have u10 := (c33 h · a1)
    have u11 := (c192 h u9 · u10)
    have u12 := yes (c196 h u11 u0 ·)
    have u13 := (c584 h u12 u1 ·)
    have u14 := (c99 h u7 ·)
    have u15 := yes (c413 h a3 ·)
    have u16 := (c2 h · a3)
    have u17 := yes (c350 h · u16 a4 a0 u8)
    have u18 := yes (c571 h · u16 a4 a0 u8)
    have u19 := yes (c352 h a1 · u17)
    have u20 := (c575 h a1 u13 u18 ·)
    have u21 := yes (c368 h u19 · u14)
    have u22 := yes (c572 h u20 ·)
    have u23 := yes (c371 h u21 ·)
    have u24 := yes (c415 h u22 ·)
    have u25 := (c430 h u23 ·)
    have u26 := yes (c419 h a2 · u15 u24)
    exact c424 h u7 u25 u26

theorem c810 : E m 1 0 3 → E m 1 2 4 → E m 0 1 2 → ¬ E m 0 0 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c762 h ·)
    have u1 := (c773 h ·)
    have u2 := (c189 h a2 ·)
    have u3 := (c33 h · a0)
    have u4 := (c192 h u2 · u3)
    have u5 := yes (c196 h u4 u0 ·)
    have u6 := (c584 h u5 u1 ·)
    have u7 := yes (c809 h · a0 a1 a2 a3)
    have u8 := yes (c566 h u7 ·)
    have u9 := yes (c567 h u7 ·)
    exact c575 h a0 u6 u8 u9

theorem c811 : E m 1 2 4 → E m 0 1 2 → ¬ E m 0 0 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c769 h ·)
    have u1 := yes (c765 h ·)
    have u2 := (c805 h · a1 a2)
    have u3 := (c792 h · a2)
    have u4 := yes (c309 h a1 ·)
    have u5 := yes (c316 h u4 · u3)
    have u6 := yes (c323 h u5 u0 ·)
    have u7 := yes (c259 h u6 u1 ·)
    have u8 := (c99 h u6 ·)
    have u9 := (c88 h u6 ·)
    have u10 := (c568 h a1 ·)
    have u11 := yes (c413 h a1 ·)
    have u12 := (c18 h a1 ·)
    have u13 := (c17 h a1 ·)
    have u14 := (c10 h a1 ·)
    have u15 := (c9 h a1 ·)
    have u16 := (c69 h a0 ·)
    have u17 := yes (c420 h a0 · u11)
    have u18 := (c810 h · a0 a1 a2)
    have u19 := yes (c253 h · u7 u18 u2 u3)
    have u20 := yes (c245 h u19 · u15 u13)
    have u21 := (c1 h u20 ·)
    have u22 := (c22 h u20 ·)
    have u23 := yes (c349 h u20 ·)
    have u24 := (c573 h · u21 u14 u12 u22)
    have u25 := yes (c361 h u23 · u16)
    have u26 := (c580 h a0 · u10 u24)
    have u27 := yes (c368 h u25 · u8)
    have u28 := yes (c371 h u27 ·)
    have u29 := (c431 h u28 ·)
    have u30 := yes (c593 h u28 ·)
    have u31 := (c423 h · u29 u17)
    have u32 := yes (c590 h u26 u30 · u31 u9 u8)
    have u33 := (c100 h u32 ·)
    have u34 := (c101 h u32 ·)
    have u35 := (c102 h u32 ·)
    have u36 := (c103 h u32 ·)
    exact c427 h u17 u29 u33 u34 u35 u36

theorem c812 : E m 0 1 2 → ¬ E m 0 0 2 → False :=
  by
    intro a0 a1
    have u0 := (c769 h ·)
    have u1 := (c792 h · a1)
    have u2 := (c17 h a0 ·)
    have u3 := (c18 h a0 ·)
    have u4 := yes (c309 h a0 ·)
    have u5 := yes (c660 h a0 ·)
    have u6 := yes (c532 h · u2 u3)
    have u7 := yes (c316 h u4 · u1)
    have u8 := yes (c323 h u7 u0 ·)
    have u9 := (c811 h · a0 a1)
    have u10 := yes (c539 h u6 · u1 u9)
    have u11 := yes (c807 h u9 · a0 a1)
    have u12 := yes (c542 h u8 · u10)
    have u13 := yes (c661 h u11 · u5)
    have u14 := yes (c548 h u12 ·)
    have u15 := yes (c662 h u8 · u13)
    exact c663 h u14 u15

theorem c813 : ¬ E m 0 0 2 → False :=
  by
    intro a0
    have u0 := yes (c762 h ·)
    have u1 := (c779 h ·)
    have u2 := (c781 h ·)
    have u3 := (c792 h · a0)
    have u4 := (c812 h · a0)
    have u5 := (c190 h · a0 u4)
    have u6 := yes (c804 h u4 · a0)
    have u7 := (c84 h u6 ·)
    have u8 := (c85 h u6 ·)
    have u9 := yes (c195 h u6 u0 ·)
    have u10 := yes (c194 h u6 u0 ·)
    have u11 := (c562 h · u1 u7)
    have u12 := (c302 h · u2 u7 u8)
    have u13 := (c191 h · u10 u5)
    have u14 := (c561 h · u11 u3)
    have u15 := yes (c193 h u5 u9 · u13)
    have u16 := yes (c560 h u14 ·)
    have u17 := (c45 h u15 ·)
    have u18 := yes (c290 h u16 ·)
    exact c297 h u18 u12 u3 u17

theorem c814 : E m 0 2 3 → False :=
  by
    intro a0
    have u0 := yes (c813 h ·)
    exact c12 h u0 a0

theorem c815 : E m 0 2 4 → False :=
  by
    intro a0
    have u0 := yes (c813 h ·)
    exact c13 h u0 a0

theorem c816 : E m 0 2 5 → False :=
  by
    intro a0
    have u0 := yes (c813 h ·)
    exact c14 h u0 a0

theorem c817 : E m 0 2 6 → False :=
  by
    intro a0
    have u0 := yes (c813 h ·)
    exact c15 h u0 a0

theorem c818 : E m 0 2 7 → False :=
  by
    intro a0
    have u0 := yes (c813 h ·)
    exact c16 h u0 a0

theorem c819 : ¬ W m 449 1 2 → False :=
  by
    intro a0
    have u0 := yes (c813 h ·)
    exact c222 h u0 a0

theorem c820 : ¬ W m 481 1 2 → False :=
  by
    intro a0
    have u0 := yes (c813 h ·)
    exact c348 h u0 a0

theorem c821 : ¬ W m 385 1 2 → False :=
  by
    intro a0
    have u0 := yes (c813 h ·)
    exact c400 h u0 a0

theorem c822 : ¬ W m 403 1 2 → False :=
  by
    intro a0
    have u0 := yes (c813 h ·)
    exact c617 h u0 a0

theorem c823 : ¬ W m 257 1 2 → False :=
  by
    intro a0
    have u0 := yes (c813 h ·)
    exact c625 h u0 a0

theorem c824 : ¬ W m 497 1 2 → False :=
  by
    intro a0
    have u0 := yes (c813 h ·)
    exact c665 h u0 a0

theorem c825 : ¬ W m 484 1 2 → False :=
  by
    intro a0
    have u0 := (c815 h ·)
    have u1 := (c814 h ·)
    exact c532 h a0 u1 u0

theorem c826 : ¬ W m 420 1 2 → False :=
  by
    intro a0
    have u0 := (c817 h ·)
    have u1 := (c814 h ·)
    have u2 := (c815 h ·)
    have u3 := (c816 h ·)
    exact c519 h a0 u1 u2 u3 u0

theorem c827 : ¬ W m 356 1 2 → False :=
  by
    intro a0
    have u0 := (c817 h ·)
    have u1 := (c814 h ·)
    have u2 := (c815 h ·)
    have u3 := (c816 h ·)
    have u4 := (c818 h ·)
    exact c598 h a0 u1 u2 u3 u0 u4

theorem c828 : E m 1 2 3 → False :=
  by
    intro a0
    have u0 := yes (c819 h ·)
    have u1 := yes (c820 h ·)
    have u2 := yes (c821 h ·)
    have u3 := yes (c823 h ·)
    have u4 := yes (c228 h a0 · u0)
    have u5 := yes (c356 h a0 · u1)
    have u6 := yes (c403 h a0 · u2)
    have u7 := yes (c628 h a0 · u3)
    have u8 := (c787 h · u7 u6)
    have u9 := yes (c788 h · u8 u5 u4)
    have u10 := yes (c235 h u9 · u4)
    have u11 := yes (c406 h u9 · u6)
    have u12 := yes (c241 h u10 ·)
    exact c410 h u12 u11

theorem c829 : ¬ W m 497 2 2 → False :=
  by
    intro a0
    have u0 := (c828 h ·)
    have u1 := yes (c824 h ·)
    exact c678 h u1 a0 u0

theorem c830 : ¬ E m 2 2 3 → False :=
  by
    intro a0
    have u0 := yes (c829 h ·)
    have u1 := (c776 h ·)
    exact c687 h u0 u1 a0

theorem c831 : E m 2 3 4 → False :=
  by
    intro a0
    have u0 := yes (c830 h ·)
    exact c99 h u0 a0

theorem c832 : ¬ E m 1 2 4 → False :=
  by
    intro a0
    have u0 := yes (c825 h ·)
    have u1 := yes (c830 h ·)
    have u2 := yes (c819 h ·)
    have u3 := (c828 h ·)
    have u4 := yes (c826 h ·)
    have u5 := yes (c827 h ·)
    have u6 := yes (c539 h u0 · u3 a0)
    have u7 := yes (c542 h u1 · u6)
    have u8 := yes (c548 h u7 ·)
    have u9 := (c239 h u8 ·)
    have u10 := (c529 h u8 ·)
    have u11 := (c604 h u8 ·)
    have u12 := (c232 h u1 u9 ·)
    have u13 := (c525 h u1 u10 ·)
    have u14 := (c602 h u1 u11 ·)
    have u15 := yes (c231 h u2 u12 u3 a0 ·)
    have u16 := (c522 h u15 u13 u4 ·)
    have u17 := (c600 h u15 u14 u5 ·)
    have u18 := yes (c520 h u16 ·)
    exact c597 h u18 u17

theorem c833 : E m 1 3 4 → False :=
  by
    intro a0
    have u0 := yes (c832 h ·)
    exact c69 h u0 a0

theorem c834 : ¬ W m 449 2 4 → False :=
  by
    intro a0
    have u0 := yes (c832 h ·)
    have u1 := yes (c819 h ·)
    exact c230 h u0 a0 u1

theorem c835 : ¬ W m 385 2 4 → False :=
  by
    intro a0
    have u0 := yes (c832 h ·)
    have u1 := yes (c821 h ·)
    exact c405 h u0 a0 u1

theorem c836 : ¬ W m 257 2 4 → False :=
  by
    intro a0
    have u0 := yes (c832 h ·)
    have u1 := yes (c823 h ·)
    exact c630 h u0 a0 u1

theorem c837 : E m 2 4 5 → False :=
  by
    intro a0
    have u0 := yes (c835 h ·)
    have u1 := yes (c836 h ·)
    have u2 := yes (c408 h a0 · u0)
    have u3 := yes (c633 h a0 · u1)
    have u4 := yes (c412 h u2 ·)
    exact c637 h u4 u3

theorem c838 : ¬ W m 449 3 4 → False :=
  by
    intro a0
    have u0 := (c837 h ·)
    have u1 := yes (c834 h ·)
    exact c238 h u1 a0 u0

theorem c839 : E m 3 3 4 → False :=
  by
    intro a0
    have u0 := yes (c838 h ·)
    exact c240 h a0 u0

theorem c840 : ¬ E m 3 4 5 → False :=
  by
    intro a0
    have u0 := yes (c838 h ·)
    exact c241 h u0 a0

theorem c841 : W m 488 3 3 → False :=
  by
    intro a0
    have u0 := (c839 h ·)
    exact c697 h a0 u0

theorem c842 : E m 3 3 5 → False :=
  by
    intro a0
    have u0 := yes (c840 h ·)
    exact c124 h a0 u0

theorem c843 : W m 385 3 4 → False :=
  by
    intro a0
    have u0 := yes (c840 h ·)
    exact c410 h u0 a0

theorem c844 : W m 488 2 3 → False :=
  by
    intro a0
    have u0 := (c841 h ·)
    have u1 := (c831 h ·)
    exact c696 h a0 u0 u1

theorem c845 : ¬ E m 2 4 6 → False :=
  by
    intro a0
    have u0 := (c843 h ·)
    have u1 := yes (c835 h ·)
    have u2 := (c837 h ·)
    exact c409 h u1 u0 u2 a0

theorem c846 : W m 488 1 3 → False :=
  by
    intro a0
    have u0 := (c844 h ·)
    have u1 := (c833 h ·)
    exact c695 h a0 u0 u1

theorem c847 : ¬ W m 257 3 6 → False :=
  by
    intro a0
    have u0 := yes (c845 h ·)
    have u1 := yes (c836 h ·)
    exact c634 h u0 a0 u1

theorem c848 : ¬ E m 0 3 4 → False :=
  by
    intro a0
    have u0 := (c846 h ·)
    exact c694 h u0 a0

theorem c849 : E m 3 3 6 → False :=
  by
    intro a0
    have u0 := yes (c847 h ·)
    exact c635 h a0 u0

theorem c850 : ¬ W m 403 1 4 → False :=
  by
    intro a0
    have u0 := yes (c848 h ·)
    exact c618 h u0 a0

theorem c851 : W m 403 3 3 → False :=
  by
    intro a0
    have u0 := (c849 h ·)
    have u1 := (c839 h ·)
    have u2 := (c842 h ·)
    exact c624 h a0 u1 u2 u0

theorem c852 : ¬ W m 403 2 2 → False :=
  by
    intro a0
    have u0 := yes (c850 h ·)
    have u1 := yes (c822 h ·)
    have u2 := yes (c832 h ·)
    exact c620 h u2 a0 u1 u0

theorem c853 : False :=
  by
    have u0 := yes (c852 h ·)
    have u1 := (c851 h ·)
    have u2 := yes (c830 h ·)
    exact c622 h u2 u1 u0

end DepthNineCase09

theorem Bounds.d9_prefix_09 : Bounds.d9_prefix_09.Statement := fun _ => DepthNineCase09.c853
