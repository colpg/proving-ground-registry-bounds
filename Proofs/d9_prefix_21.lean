import Bounds.DepthNineStatements
open NinePrefix
namespace DepthNineCase21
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

private theorem finalYes {m : Layers} (h : (CompletesAt 21) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 21 x = r) (hi : i < 9) (one : outputOne x i) : W m r 4 i := by
  subst r
  exact (h x hx i hi).mpr one

private theorem finalNo {m : Layers} (h : (CompletesAt 21) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 21 x = r) (hi : i < 9) (zero : ¬ outputOne x i) : ¬ W m r 4 i := by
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
private theorem f0 (h : (CompletesAt 21) m) : ¬ W m 128 4 7 :=
  finalNo h (x := 2) (by decide) (by decide) (by decide) (by decide)

private theorem f1 (h : (CompletesAt 21) m) : ¬ W m 464 4 4 :=
  finalNo h (x := 23) (by decide) (by decide) (by decide) (by decide)

private theorem f2 (h : (CompletesAt 21) m) : ¬ W m 416 4 5 :=
  finalNo h (x := 11) (by decide) (by decide) (by decide) (by decide)

private theorem f3 (h : (CompletesAt 21) m) : ¬ W m 320 4 6 :=
  finalNo h (x := 5) (by decide) (by decide) (by decide) (by decide)

private theorem f4 (h : (CompletesAt 21) m) : ¬ W m 352 4 5 :=
  finalNo h (x := 13) (by decide) (by decide) (by decide) (by decide)

private theorem f5 (h : (CompletesAt 21) m) : W m 352 4 6 :=
  finalYes h (x := 13) (by decide) (by decide) (by decide) (by decide)

private theorem f6 (h : (CompletesAt 21) m) : W m 432 4 5 :=
  finalYes h (x := 27) (by decide) (by decide) (by decide) (by decide)

private theorem f7 (h : (CompletesAt 21) m) : ¬ W m 432 4 4 :=
  finalNo h (x := 27) (by decide) (by decide) (by decide) (by decide)

private theorem f8 (h : (CompletesAt 21) m) : ¬ W m 400 4 5 :=
  finalNo h (x := 19) (by decide) (by decide) (by decide) (by decide)

private theorem f9 (h : (CompletesAt 21) m) : W m 400 4 6 :=
  finalYes h (x := 19) (by decide) (by decide) (by decide) (by decide)

private theorem f10 (h : (CompletesAt 21) m) : ¬ W m 288 4 6 :=
  finalNo h (x := 9) (by decide) (by decide) (by decide) (by decide)

private theorem f11 (h : (CompletesAt 21) m) : W m 288 4 7 :=
  finalYes h (x := 9) (by decide) (by decide) (by decide) (by decide)

private theorem f12 (h : (CompletesAt 21) m) : ¬ W m 64 4 7 :=
  finalNo h (x := 4) (by decide) (by decide) (by decide) (by decide)

private theorem f13 (h : (CompletesAt 21) m) : ¬ W m 192 4 6 :=
  finalNo h (x := 6) (by decide) (by decide) (by decide) (by decide)

private theorem f14 (h : (CompletesAt 21) m) : W m 192 4 7 :=
  finalYes h (x := 6) (by decide) (by decide) (by decide) (by decide)

private theorem f15 (h : (CompletesAt 21) m) : W m 368 4 5 :=
  finalYes h (x := 29) (by decide) (by decide) (by decide) (by decide)

private theorem f16 (h : (CompletesAt 21) m) : ¬ W m 368 4 4 :=
  finalNo h (x := 29) (by decide) (by decide) (by decide) (by decide)

private theorem f17 (h : (CompletesAt 21) m) : ¬ W m 304 4 5 :=
  finalNo h (x := 25) (by decide) (by decide) (by decide) (by decide)

private theorem f18 (h : (CompletesAt 21) m) : W m 304 4 6 :=
  finalYes h (x := 25) (by decide) (by decide) (by decide) (by decide)

private theorem f19 (h : (CompletesAt 21) m) : ¬ W m 32 4 7 :=
  finalNo h (x := 8) (by decide) (by decide) (by decide) (by decide)

private theorem f20 (h : (CompletesAt 21) m) : W m 468 4 4 :=
  finalYes h (x := 87) (by decide) (by decide) (by decide) (by decide)

private theorem f21 (h : (CompletesAt 21) m) : ¬ W m 336 4 5 :=
  finalNo h (x := 21) (by decide) (by decide) (by decide) (by decide)

private theorem f22 (h : (CompletesAt 21) m) : W m 336 4 6 :=
  finalYes h (x := 21) (by decide) (by decide) (by decide) (by decide)

private theorem f23 (h : (CompletesAt 21) m) : W m 440 4 4 :=
  finalYes h (x := 59) (by decide) (by decide) (by decide) (by decide)

private theorem f24 (h : (CompletesAt 21) m) : W m 440 4 5 :=
  finalYes h (x := 59) (by decide) (by decide) (by decide) (by decide)

private theorem f25 (h : (CompletesAt 21) m) : ¬ W m 272 4 6 :=
  finalNo h (x := 17) (by decide) (by decide) (by decide) (by decide)

private theorem f26 (h : (CompletesAt 21) m) : W m 224 4 6 :=
  finalYes h (x := 14) (by decide) (by decide) (by decide) (by decide)

private theorem f27 (h : (CompletesAt 21) m) : ¬ W m 224 4 5 :=
  finalNo h (x := 14) (by decide) (by decide) (by decide) (by decide)

private theorem f28 (h : (CompletesAt 21) m) : ¬ W m 96 4 6 :=
  finalNo h (x := 12) (by decide) (by decide) (by decide) (by decide)

private theorem f29 (h : (CompletesAt 21) m) : ¬ W m 160 4 6 :=
  finalNo h (x := 10) (by decide) (by decide) (by decide) (by decide)

private theorem f30 (h : (CompletesAt 21) m) : W m 424 4 5 :=
  finalYes h (x := 43) (by decide) (by decide) (by decide) (by decide)

private theorem f31 (h : (CompletesAt 21) m) : ¬ W m 424 4 4 :=
  finalNo h (x := 43) (by decide) (by decide) (by decide) (by decide)

private theorem f32 (h : (CompletesAt 21) m) : ¬ W m 240 4 4 :=
  finalNo h (x := 30) (by decide) (by decide) (by decide) (by decide)

private theorem f33 (h : (CompletesAt 21) m) : W m 240 4 5 :=
  finalYes h (x := 30) (by decide) (by decide) (by decide) (by decide)

private theorem f34 (h : (CompletesAt 21) m) : ¬ W m 80 4 6 :=
  finalNo h (x := 20) (by decide) (by decide) (by decide) (by decide)

private theorem f35 (h : (CompletesAt 21) m) : W m 80 4 7 :=
  finalYes h (x := 20) (by decide) (by decide) (by decide) (by decide)

private theorem f36 (h : (CompletesAt 21) m) : W m 466 4 4 :=
  finalYes h (x := 151) (by decide) (by decide) (by decide) (by decide)

private theorem f37 (h : (CompletesAt 21) m) : ¬ W m 208 4 5 :=
  finalNo h (x := 22) (by decide) (by decide) (by decide) (by decide)

private theorem f38 (h : (CompletesAt 21) m) : W m 208 4 6 :=
  finalYes h (x := 22) (by decide) (by decide) (by decide) (by decide)

private theorem f39 (h : (CompletesAt 21) m) : ¬ W m 16 4 7 :=
  finalNo h (x := 16) (by decide) (by decide) (by decide) (by decide)

private theorem f40 (h : (CompletesAt 21) m) : ¬ W m 176 4 5 :=
  finalNo h (x := 26) (by decide) (by decide) (by decide) (by decide)

private theorem f41 (h : (CompletesAt 21) m) : W m 176 4 6 :=
  finalYes h (x := 26) (by decide) (by decide) (by decide) (by decide)

private theorem f42 (h : (CompletesAt 21) m) : W m 471 4 2 :=
  finalYes h (x := 471) (by decide) (by decide) (by decide) (by decide)

private theorem f43 (h : (CompletesAt 21) m) : W m 471 4 3 :=
  finalYes h (x := 471) (by decide) (by decide) (by decide) (by decide)

private theorem f44 (h : (CompletesAt 21) m) : W m 467 4 3 :=
  finalYes h (x := 407) (by decide) (by decide) (by decide) (by decide)

private theorem f45 (h : (CompletesAt 21) m) : W m 248 4 4 :=
  finalYes h (x := 62) (by decide) (by decide) (by decide) (by decide)

private theorem f46 (h : (CompletesAt 21) m) : W m 372 4 4 :=
  finalYes h (x := 93) (by decide) (by decide) (by decide) (by decide)

private theorem f47 (h : (CompletesAt 21) m) : W m 340 4 5 :=
  finalYes h (x := 85) (by decide) (by decide) (by decide) (by decide)

private theorem f48 (h : (CompletesAt 21) m) : W m 451 4 4 :=
  finalYes h (x := 391) (by decide) (by decide) (by decide) (by decide)

private theorem f49 (h : (CompletesAt 21) m) : W m 451 4 5 :=
  finalYes h (x := 391) (by decide) (by decide) (by decide) (by decide)

private theorem f50 (h : (CompletesAt 21) m) : ¬ W m 168 4 5 :=
  finalNo h (x := 42) (by decide) (by decide) (by decide) (by decide)

private theorem f51 (h : (CompletesAt 21) m) : W m 168 4 6 :=
  finalYes h (x := 42) (by decide) (by decide) (by decide) (by decide)

private theorem f52 (h : (CompletesAt 21) m) : W m 354 4 5 :=
  finalYes h (x := 269) (by decide) (by decide) (by decide) (by decide)

private theorem b0 {t : Nat} (lim : 7 < m.partner t 7 ∧ m.partner t 7 ≤ 8) (a8 : ¬ E m t 7 8) : False := by
  have h8 : m.partner t 7 ≠ 8 := fun v => a8 ((edge m (by decide : 7 < 9)).mpr v)
  omega

private theorem b1 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 5) (a5 : ¬ E m t 4 5) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b2 {t : Nat} (lim : 4 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a4 : ¬ E m t 4 5) : False := by
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b3 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 6) (a6 : ¬ E m t 5 6) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b4 {t : Nat} (lim : 5 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a5 : ¬ E m t 5 6) : False := by
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b5 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 7) (a7 : ¬ E m t 6 7) : False := by
  have h7 : m.partner t 6 ≠ 7 := fun v => a7 ((edge m (by decide : 6 < 9)).mpr v)
  omega

private theorem b6 {t : Nat} (lim : 6 ≤ m.partner t 6 ∧ m.partner t 6 < 6) : False := by
  omega

private theorem b7 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 7) (a6 : ¬ E m t 5 6) (a7 : ¬ E m t 5 7) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  have h7 : m.partner t 5 ≠ 7 := fun v => a7 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b8 {t : Nat} (lim : 5 ≤ m.partner t 7 ∧ m.partner t 7 < 7) (a5 : ¬ E m t 5 7) (a6 : ¬ E m t 6 7) : False := by
  have h5 : m.partner t 7 ≠ 5 := fun v => a5 ((show E m t 7 5 from (edge m (by decide : 7 < 9)).mpr v))
  have h6 : m.partner t 7 ≠ 6 := fun v => a6 ((show E m t 7 6 from (edge m (by decide : 7 < 9)).mpr v))
  omega

private theorem b9 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 6) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b10 {t : Nat} (lim : 4 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b11 {t : Nat} (lim : 5 ≤ m.partner t 5 ∧ m.partner t 5 < 5) : False := by
  omega

private theorem b12 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 8) (a7 : ¬ E m t 6 7) (a8 : ¬ E m t 6 8) : False := by
  have h7 : m.partner t 6 ≠ 7 := fun v => a7 ((edge m (by decide : 6 < 9)).mpr v)
  have h8 : m.partner t 6 ≠ 8 := fun v => a8 ((edge m (by decide : 6 < 9)).mpr v)
  omega

private theorem b13 {t : Nat} (lim : 6 ≤ m.partner t 8 ∧ m.partner t 8 < 8) (a6 : ¬ E m t 6 8) (a7 : ¬ E m t 7 8) : False := by
  have h6 : m.partner t 8 ≠ 6 := fun v => a6 ((show E m t 8 6 from (edge m (by decide : 8 < 9)).mpr v))
  have h7 : m.partner t 8 ≠ 7 := fun v => a7 ((show E m t 8 7 from (edge m (by decide : 8 < 9)).mpr v))
  omega

private theorem b14 {t : Nat} (lim : 6 ≤ m.partner t 7 ∧ m.partner t 7 < 7) (a6 : ¬ E m t 6 7) : False := by
  have h6 : m.partner t 7 ≠ 6 := fun v => a6 ((show E m t 7 6 from (edge m (by decide : 7 < 9)).mpr v))
  omega

private theorem b15 {t : Nat} (lim : 4 ≤ m.partner t 7 ∧ m.partner t 7 < 7) (a4 : ¬ E m t 4 7) (a5 : ¬ E m t 5 7) (a6 : ¬ E m t 6 7) : False := by
  have h4 : m.partner t 7 ≠ 4 := fun v => a4 ((show E m t 7 4 from (edge m (by decide : 7 < 9)).mpr v))
  have h5 : m.partner t 7 ≠ 5 := fun v => a5 ((show E m t 7 5 from (edge m (by decide : 7 < 9)).mpr v))
  have h6 : m.partner t 7 ≠ 6 := fun v => a6 ((show E m t 7 6 from (edge m (by decide : 7 < 9)).mpr v))
  omega

private theorem b16 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 7) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b17 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 8) (a6 : ¬ E m t 5 6) (a7 : ¬ E m t 5 7) (a8 : ¬ E m t 5 8) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  have h7 : m.partner t 5 ≠ 7 := fun v => a7 ((edge m (by decide : 5 < 9)).mpr v)
  have h8 : m.partner t 5 ≠ 8 := fun v => a8 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b18 {t : Nat} (lim : 2 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a2 : ¬ E m t 2 3) : False := by
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b19 {t : Nat} (lim : 2 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b20 {t : Nat} (lim : 3 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a3 : ¬ E m t 3 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h3 : m.partner t 6 ≠ 3 := fun v => a3 ((show E m t 6 3 from (edge m (by decide : 6 < 9)).mpr v))
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b21 {t : Nat} (lim : 3 ≤ m.partner t 3 ∧ m.partner t 3 < 3) : False := by
  omega

private theorem b22 {t : Nat} (lim : 3 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b23 {t : Nat} (lim : 3 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a3 : ¬ E m t 3 4) : False := by
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b24 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 6) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b25 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 8) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) (a8 : ¬ E m t 4 8) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  have h8 : m.partner t 4 ≠ 8 := fun v => a8 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b26 {t : Nat} (lim : 1 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a1 : ¬ E m t 1 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h1 : m.partner t 5 ≠ 1 := fun v => a1 ((show E m t 5 1 from (edge m (by decide : 5 < 9)).mpr v))
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b27 {t : Nat} (lim : 4 ≤ m.partner t 8 ∧ m.partner t 8 < 8) (a4 : ¬ E m t 4 8) (a5 : ¬ E m t 5 8) (a6 : ¬ E m t 6 8) (a7 : ¬ E m t 7 8) : False := by
  have h4 : m.partner t 8 ≠ 4 := fun v => a4 ((show E m t 8 4 from (edge m (by decide : 8 < 9)).mpr v))
  have h5 : m.partner t 8 ≠ 5 := fun v => a5 ((show E m t 8 5 from (edge m (by decide : 8 < 9)).mpr v))
  have h6 : m.partner t 8 ≠ 6 := fun v => a6 ((show E m t 8 6 from (edge m (by decide : 8 < 9)).mpr v))
  have h7 : m.partner t 8 ≠ 7 := fun v => a7 ((show E m t 8 7 from (edge m (by decide : 8 < 9)).mpr v))
  omega

private theorem b28 {t : Nat} (lim : 0 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a0 : ¬ E m t 0 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h0 : m.partner t 3 ≠ 0 := fun v => a0 ((show E m t 3 0 from (edge m (by decide : 3 < 9)).mpr v))
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b29 {t : Nat} (lim : 0 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a0 : ¬ E m t 0 5) (a1 : ¬ E m t 1 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h0 : m.partner t 5 ≠ 0 := fun v => a0 ((show E m t 5 0 from (edge m (by decide : 5 < 9)).mpr v))
  have h1 : m.partner t 5 ≠ 1 := fun v => a1 ((show E m t 5 1 from (edge m (by decide : 5 < 9)).mpr v))
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b30 {t : Nat} (lim : 0 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a0 : ¬ E m t 0 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h0 : m.partner t 4 ≠ 0 := fun v => a0 ((show E m t 4 0 from (edge m (by decide : 4 < 9)).mpr v))
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b31 {t : Nat} (lim : 2 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b32 {t : Nat} (lim : 2 ≤ m.partner t 7 ∧ m.partner t 7 < 7) (a2 : ¬ E m t 2 7) (a3 : ¬ E m t 3 7) (a4 : ¬ E m t 4 7) (a5 : ¬ E m t 5 7) (a6 : ¬ E m t 6 7) : False := by
  have h2 : m.partner t 7 ≠ 2 := fun v => a2 ((show E m t 7 2 from (edge m (by decide : 7 < 9)).mpr v))
  have h3 : m.partner t 7 ≠ 3 := fun v => a3 ((show E m t 7 3 from (edge m (by decide : 7 < 9)).mpr v))
  have h4 : m.partner t 7 ≠ 4 := fun v => a4 ((show E m t 7 4 from (edge m (by decide : 7 < 9)).mpr v))
  have h5 : m.partner t 7 ≠ 5 := fun v => a5 ((show E m t 7 5 from (edge m (by decide : 7 < 9)).mpr v))
  have h6 : m.partner t 7 ≠ 6 := fun v => a6 ((show E m t 7 6 from (edge m (by decide : 7 < 9)).mpr v))
  omega

private theorem b33 {t : Nat} (lim : 7 < m.partner t 7 ∧ m.partner t 7 ≤ 7) : False := by
  omega

private theorem b34 {t : Nat} (lim : 1 ≤ m.partner t 7 ∧ m.partner t 7 < 7) (a1 : ¬ E m t 1 7) (a2 : ¬ E m t 2 7) (a3 : ¬ E m t 3 7) (a4 : ¬ E m t 4 7) (a5 : ¬ E m t 5 7) (a6 : ¬ E m t 6 7) : False := by
  have h1 : m.partner t 7 ≠ 1 := fun v => a1 ((show E m t 7 1 from (edge m (by decide : 7 < 9)).mpr v))
  have h2 : m.partner t 7 ≠ 2 := fun v => a2 ((show E m t 7 2 from (edge m (by decide : 7 < 9)).mpr v))
  have h3 : m.partner t 7 ≠ 3 := fun v => a3 ((show E m t 7 3 from (edge m (by decide : 7 < 9)).mpr v))
  have h4 : m.partner t 7 ≠ 4 := fun v => a4 ((show E m t 7 4 from (edge m (by decide : 7 < 9)).mpr v))
  have h5 : m.partner t 7 ≠ 5 := fun v => a5 ((show E m t 7 5 from (edge m (by decide : 7 < 9)).mpr v))
  have h6 : m.partner t 7 ≠ 6 := fun v => a6 ((show E m t 7 6 from (edge m (by decide : 7 < 9)).mpr v))
  omega

variable (h : (CompletesAt 21) m)
include h

theorem c0 : E m 0 0 3 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 0 6 0 lt39 (by decide) a0 a1

theorem c1 : E m 0 1 3 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 1 6 0 lt39 (by decide) a0 a1

theorem c2 : E m 0 2 3 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 2 6 0 lt39 (by decide) a0 a1

theorem c3 : E m 0 3 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 3 5 0 lt49 (by decide) a0 a1

theorem c4 : E m 0 3 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 3 7 0 lt49 (by decide) a0 a1

theorem c5 : E m 0 3 4 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 3 8 0 lt49 (by decide) a0 a1

theorem c6 : E m 0 4 5 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 5 6 0 lt49 (by decide) a0 a1

theorem c7 : E m 0 4 5 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 5 7 0 lt49 (by decide) a0 a1

theorem c8 : E m 0 4 5 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 5 8 0 lt49 (by decide) a0 a1

theorem c9 : E m 0 4 6 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 6 7 0 lt49 (by decide) a0 a1

theorem c10 : E m 0 4 6 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 6 8 0 lt49 (by decide) a0 a1

theorem c11 : E m 0 0 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 0 6 0 lt59 (by decide) a0 a1

theorem c12 : E m 0 0 5 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 0 7 0 lt59 (by decide) a0 a1

theorem c13 : E m 0 0 5 → E m 0 5 8 → False :=
  fun a0 a1 => X 5 0 8 0 lt59 (by decide) a0 a1

theorem c14 : E m 0 1 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 1 6 0 lt59 (by decide) a0 a1

theorem c15 : E m 0 1 5 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 1 7 0 lt59 (by decide) a0 a1

theorem c16 : E m 0 1 5 → E m 0 5 8 → False :=
  fun a0 a1 => X 5 1 8 0 lt59 (by decide) a0 a1

theorem c17 : E m 0 2 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 2 6 0 lt59 (by decide) a0 a1

theorem c18 : E m 0 2 5 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 2 7 0 lt59 (by decide) a0 a1

theorem c19 : E m 0 2 5 → E m 0 5 8 → False :=
  fun a0 a1 => X 5 2 8 0 lt59 (by decide) a0 a1

theorem c20 : E m 0 3 5 → E m 0 4 5 → False :=
  fun a0 a1 => X 5 3 4 0 lt59 (by decide) a0 a1

theorem c21 : E m 0 3 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 3 6 0 lt59 (by decide) a0 a1

theorem c22 : E m 0 3 5 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 3 7 0 lt59 (by decide) a0 a1

theorem c23 : E m 0 3 5 → E m 0 5 8 → False :=
  fun a0 a1 => X 5 3 8 0 lt59 (by decide) a0 a1

theorem c24 : E m 0 4 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 4 6 0 lt59 (by decide) a0 a1

theorem c25 : E m 0 4 5 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 4 7 0 lt59 (by decide) a0 a1

theorem c26 : E m 0 4 5 → E m 0 5 8 → False :=
  fun a0 a1 => X 5 4 8 0 lt59 (by decide) a0 a1

theorem c27 : E m 0 5 6 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 6 7 0 lt59 (by decide) a0 a1

theorem c28 : E m 0 5 7 → E m 0 5 8 → False :=
  fun a0 a1 => X 5 7 8 0 lt59 (by decide) a0 a1

theorem c29 : E m 0 3 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 3 7 0 lt69 (by decide) a0 a1

theorem c30 : E m 0 4 6 → E m 0 5 6 → False :=
  fun a0 a1 => X 6 4 5 0 lt69 (by decide) a0 a1

theorem c31 : E m 0 4 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 4 7 0 lt69 (by decide) a0 a1

theorem c32 : E m 0 4 6 → E m 0 6 8 → False :=
  fun a0 a1 => X 6 4 8 0 lt69 (by decide) a0 a1

theorem c33 : E m 0 5 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 5 7 0 lt69 (by decide) a0 a1

theorem c34 : E m 0 5 6 → E m 0 6 8 → False :=
  fun a0 a1 => X 6 5 8 0 lt69 (by decide) a0 a1

theorem c35 : E m 0 6 7 → E m 0 6 8 → False :=
  fun a0 a1 => X 6 7 8 0 lt69 (by decide) a0 a1

theorem c36 : E m 0 2 7 → E m 0 7 8 → False :=
  fun a0 a1 => X 7 2 8 0 lt79 (by decide) a0 a1

theorem c37 : E m 0 3 7 → E m 0 7 8 → False :=
  fun a0 a1 => X 7 3 8 0 lt79 (by decide) a0 a1

theorem c38 : E m 0 4 7 → E m 0 5 7 → False :=
  fun a0 a1 => X 7 4 5 0 lt79 (by decide) a0 a1

theorem c39 : E m 0 4 7 → E m 0 6 7 → False :=
  fun a0 a1 => X 7 4 6 0 lt79 (by decide) a0 a1

theorem c40 : E m 0 4 7 → E m 0 7 8 → False :=
  fun a0 a1 => X 7 4 8 0 lt79 (by decide) a0 a1

theorem c41 : E m 0 5 7 → E m 0 6 7 → False :=
  fun a0 a1 => X 7 5 6 0 lt79 (by decide) a0 a1

theorem c42 : E m 0 5 7 → E m 0 7 8 → False :=
  fun a0 a1 => X 7 5 8 0 lt79 (by decide) a0 a1

theorem c43 : E m 0 6 7 → E m 0 7 8 → False :=
  fun a0 a1 => X 7 6 8 0 lt79 (by decide) a0 a1

theorem c44 : E m 0 4 8 → E m 0 5 8 → False :=
  fun a0 a1 => X 8 4 5 0 lt89 (by decide) a0 a1

theorem c45 : E m 0 4 8 → E m 0 6 8 → False :=
  fun a0 a1 => X 8 4 6 0 lt89 (by decide) a0 a1

theorem c46 : E m 0 5 8 → E m 0 6 8 → False :=
  fun a0 a1 => X 8 5 6 0 lt89 (by decide) a0 a1

theorem c47 : E m 0 5 8 → E m 0 7 8 → False :=
  fun a0 a1 => X 8 5 7 0 lt89 (by decide) a0 a1

theorem c48 : E m 0 6 8 → E m 0 7 8 → False :=
  fun a0 a1 => X 8 6 7 0 lt89 (by decide) a0 a1

theorem c49 : E m 1 0 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 0 6 1 lt49 (by decide) a0 a1

theorem c50 : E m 1 0 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 0 7 1 lt49 (by decide) a0 a1

theorem c51 : E m 1 1 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 1 6 1 lt49 (by decide) a0 a1

theorem c52 : E m 1 1 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 1 7 1 lt49 (by decide) a0 a1

theorem c53 : E m 1 2 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 2 6 1 lt49 (by decide) a0 a1

theorem c54 : E m 1 2 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 2 7 1 lt49 (by decide) a0 a1

theorem c55 : E m 1 3 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 3 6 1 lt49 (by decide) a0 a1

theorem c56 : E m 1 3 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 3 7 1 lt49 (by decide) a0 a1

theorem c57 : E m 1 3 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 3 8 1 lt49 (by decide) a0 a1

theorem c58 : E m 1 4 5 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 5 6 1 lt49 (by decide) a0 a1

theorem c59 : E m 1 4 5 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 5 7 1 lt49 (by decide) a0 a1

theorem c60 : E m 1 4 5 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 5 8 1 lt49 (by decide) a0 a1

theorem c61 : E m 1 0 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 0 6 1 lt59 (by decide) a0 a1

theorem c62 : E m 1 0 5 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 0 7 1 lt59 (by decide) a0 a1

theorem c63 : E m 1 0 5 → E m 1 5 8 → False :=
  fun a0 a1 => X 5 0 8 1 lt59 (by decide) a0 a1

theorem c64 : E m 1 1 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 1 6 1 lt59 (by decide) a0 a1

theorem c65 : E m 1 1 5 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 1 7 1 lt59 (by decide) a0 a1

theorem c66 : E m 1 1 5 → E m 1 5 8 → False :=
  fun a0 a1 => X 5 1 8 1 lt59 (by decide) a0 a1

theorem c67 : E m 1 2 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 2 6 1 lt59 (by decide) a0 a1

theorem c68 : E m 1 2 5 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 2 7 1 lt59 (by decide) a0 a1

theorem c69 : E m 1 2 5 → E m 1 5 8 → False :=
  fun a0 a1 => X 5 2 8 1 lt59 (by decide) a0 a1

theorem c70 : E m 1 3 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 3 6 1 lt59 (by decide) a0 a1

theorem c71 : E m 1 3 5 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 3 7 1 lt59 (by decide) a0 a1

theorem c72 : E m 1 3 5 → E m 1 5 8 → False :=
  fun a0 a1 => X 5 3 8 1 lt59 (by decide) a0 a1

theorem c73 : E m 1 4 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 4 6 1 lt59 (by decide) a0 a1

theorem c74 : E m 1 4 5 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 4 7 1 lt59 (by decide) a0 a1

theorem c75 : E m 1 4 5 → E m 1 5 8 → False :=
  fun a0 a1 => X 5 4 8 1 lt59 (by decide) a0 a1

theorem c76 : E m 1 5 6 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 6 7 1 lt59 (by decide) a0 a1

theorem c77 : E m 1 3 6 → E m 1 4 6 → False :=
  fun a0 a1 => X 6 3 4 1 lt69 (by decide) a0 a1

theorem c78 : E m 1 3 6 → E m 1 6 7 → False :=
  fun a0 a1 => X 6 3 7 1 lt69 (by decide) a0 a1

theorem c79 : E m 1 3 6 → E m 1 6 8 → False :=
  fun a0 a1 => X 6 3 8 1 lt69 (by decide) a0 a1

theorem c80 : E m 1 4 6 → E m 1 5 6 → False :=
  fun a0 a1 => X 6 4 5 1 lt69 (by decide) a0 a1

theorem c81 : E m 1 4 6 → E m 1 6 7 → False :=
  fun a0 a1 => X 6 4 7 1 lt69 (by decide) a0 a1

theorem c82 : E m 1 4 6 → E m 1 6 8 → False :=
  fun a0 a1 => X 6 4 8 1 lt69 (by decide) a0 a1

theorem c83 : E m 1 5 6 → E m 1 6 7 → False :=
  fun a0 a1 => X 6 5 7 1 lt69 (by decide) a0 a1

theorem c84 : E m 1 5 6 → E m 1 6 8 → False :=
  fun a0 a1 => X 6 5 8 1 lt69 (by decide) a0 a1

theorem c85 : E m 1 6 7 → E m 1 6 8 → False :=
  fun a0 a1 => X 6 7 8 1 lt69 (by decide) a0 a1

theorem c86 : E m 1 1 7 → E m 1 7 8 → False :=
  fun a0 a1 => X 7 1 8 1 lt79 (by decide) a0 a1

theorem c87 : E m 1 2 7 → E m 1 7 8 → False :=
  fun a0 a1 => X 7 2 8 1 lt79 (by decide) a0 a1

theorem c88 : E m 1 3 7 → E m 1 7 8 → False :=
  fun a0 a1 => X 7 3 8 1 lt79 (by decide) a0 a1

theorem c89 : E m 1 4 7 → E m 1 6 7 → False :=
  fun a0 a1 => X 7 4 6 1 lt79 (by decide) a0 a1

theorem c90 : E m 1 4 7 → E m 1 7 8 → False :=
  fun a0 a1 => X 7 4 8 1 lt79 (by decide) a0 a1

theorem c91 : E m 1 5 7 → E m 1 6 7 → False :=
  fun a0 a1 => X 7 5 6 1 lt79 (by decide) a0 a1

theorem c92 : E m 2 3 4 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 4 5 2 lt39 (by decide) a0 a1

theorem c93 : E m 2 0 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 0 7 2 lt49 (by decide) a0 a1

theorem c94 : E m 2 1 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 1 7 2 lt49 (by decide) a0 a1

theorem c95 : E m 2 2 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 2 7 2 lt49 (by decide) a0 a1

theorem c96 : E m 2 4 5 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 5 6 2 lt49 (by decide) a0 a1

theorem c97 : E m 2 4 6 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 6 7 2 lt49 (by decide) a0 a1

theorem c98 : E m 2 0 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 0 6 2 lt59 (by decide) a0 a1

theorem c99 : E m 2 0 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 0 7 2 lt59 (by decide) a0 a1

theorem c100 : E m 2 0 5 → E m 2 5 8 → False :=
  fun a0 a1 => X 5 0 8 2 lt59 (by decide) a0 a1

theorem c101 : E m 2 1 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 1 6 2 lt59 (by decide) a0 a1

theorem c102 : E m 2 1 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 1 7 2 lt59 (by decide) a0 a1

theorem c103 : E m 2 1 5 → E m 2 5 8 → False :=
  fun a0 a1 => X 5 1 8 2 lt59 (by decide) a0 a1

theorem c104 : E m 2 2 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 2 6 2 lt59 (by decide) a0 a1

theorem c105 : E m 2 2 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 2 7 2 lt59 (by decide) a0 a1

theorem c106 : E m 2 2 5 → E m 2 5 8 → False :=
  fun a0 a1 => X 5 2 8 2 lt59 (by decide) a0 a1

theorem c107 : E m 2 3 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 3 6 2 lt59 (by decide) a0 a1

theorem c108 : E m 2 3 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 3 7 2 lt59 (by decide) a0 a1

theorem c109 : E m 2 3 5 → E m 2 5 8 → False :=
  fun a0 a1 => X 5 3 8 2 lt59 (by decide) a0 a1

theorem c110 : E m 2 4 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 4 6 2 lt59 (by decide) a0 a1

theorem c111 : E m 2 4 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 4 7 2 lt59 (by decide) a0 a1

theorem c112 : E m 2 4 5 → E m 2 5 8 → False :=
  fun a0 a1 => X 5 4 8 2 lt59 (by decide) a0 a1

theorem c113 : E m 2 5 6 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 6 7 2 lt59 (by decide) a0 a1

theorem c114 : E m 2 3 6 → E m 2 6 7 → False :=
  fun a0 a1 => X 6 3 7 2 lt69 (by decide) a0 a1

theorem c115 : E m 2 4 6 → E m 2 5 6 → False :=
  fun a0 a1 => X 6 4 5 2 lt69 (by decide) a0 a1

theorem c116 : E m 2 4 6 → E m 2 6 7 → False :=
  fun a0 a1 => X 6 4 7 2 lt69 (by decide) a0 a1

theorem c117 : E m 2 4 6 → E m 2 6 8 → False :=
  fun a0 a1 => X 6 4 8 2 lt69 (by decide) a0 a1

theorem c118 : E m 2 5 6 → E m 2 6 7 → False :=
  fun a0 a1 => X 6 5 7 2 lt69 (by decide) a0 a1

theorem c119 : E m 2 5 6 → E m 2 6 8 → False :=
  fun a0 a1 => X 6 5 8 2 lt69 (by decide) a0 a1

theorem c120 : E m 2 4 7 → E m 2 7 8 → False :=
  fun a0 a1 => X 7 4 8 2 lt79 (by decide) a0 a1

theorem c121 : E m 2 5 7 → E m 2 6 7 → False :=
  fun a0 a1 => X 7 5 6 2 lt79 (by decide) a0 a1

theorem c122 : E m 3 3 4 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 4 5 3 lt39 (by decide) a0 a1

theorem c123 : E m 3 3 4 → E m 3 4 6 → False :=
  fun a0 a1 => X 4 3 6 3 lt49 (by decide) a0 a1

theorem c124 : E m 3 3 4 → E m 3 4 7 → False :=
  fun a0 a1 => X 4 3 7 3 lt49 (by decide) a0 a1

theorem c125 : E m 3 3 4 → E m 3 4 8 → False :=
  fun a0 a1 => X 4 3 8 3 lt49 (by decide) a0 a1

theorem c126 : E m 3 4 5 → E m 3 4 6 → False :=
  fun a0 a1 => X 4 5 6 3 lt49 (by decide) a0 a1

theorem c127 : E m 3 0 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 0 6 3 lt59 (by decide) a0 a1

theorem c128 : E m 3 1 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 1 6 3 lt59 (by decide) a0 a1

theorem c129 : E m 3 2 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 2 6 3 lt59 (by decide) a0 a1

theorem c130 : E m 3 3 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 3 6 3 lt59 (by decide) a0 a1

theorem c131 : E m 3 3 5 → E m 3 5 8 → False :=
  fun a0 a1 => X 5 3 8 3 lt59 (by decide) a0 a1

theorem c132 : E m 3 4 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 4 6 3 lt59 (by decide) a0 a1

theorem c133 : E m 3 4 5 → E m 3 5 7 → False :=
  fun a0 a1 => X 5 4 7 3 lt59 (by decide) a0 a1

theorem c134 : E m 3 4 5 → E m 3 5 8 → False :=
  fun a0 a1 => X 5 4 8 3 lt59 (by decide) a0 a1

theorem c135 : E m 3 5 6 → E m 3 5 7 → False :=
  fun a0 a1 => X 5 6 7 3 lt59 (by decide) a0 a1

theorem c136 : E m 3 4 6 → E m 3 5 6 → False :=
  fun a0 a1 => X 6 4 5 3 lt69 (by decide) a0 a1

theorem c137 : E m 3 4 6 → E m 3 6 7 → False :=
  fun a0 a1 => X 6 4 7 3 lt69 (by decide) a0 a1

theorem c138 : E m 3 4 6 → E m 3 6 8 → False :=
  fun a0 a1 => X 6 4 8 3 lt69 (by decide) a0 a1

theorem c139 : E m 3 5 6 → E m 3 6 7 → False :=
  fun a0 a1 => X 6 5 7 3 lt69 (by decide) a0 a1

theorem c140 : E m 3 5 6 → E m 3 6 8 → False :=
  fun a0 a1 => X 6 5 8 3 lt69 (by decide) a0 a1

theorem c141 : E m 3 5 7 → E m 3 6 7 → False :=
  fun a0 a1 => X 7 5 6 3 lt79 (by decide) a0 a1

theorem c142 : E m 3 6 7 → E m 3 7 8 → False :=
  fun a0 a1 => X 7 6 8 3 lt79 (by decide) a0 a1

theorem c143 : ¬ W m 128 1 7 → ¬ E m 0 7 8 → False :=
  fun a0 a1 => b0 (t := 0) (drops (r := 128) (i := 7) (b := 8) (by decide) (by decide) rfl a0) a1

theorem c144 : W m 128 1 7 → ¬ W m 128 2 7 → ¬ E m 1 7 8 → False :=
  fun a0 a1 a2 => b0 (t := 1) (drops (r := 128) (i := 7) (b := 8) (by decide) (by decide) a0 a1) a2

theorem c145 : W m 128 2 7 → ¬ W m 128 3 7 → ¬ E m 2 7 8 → False :=
  fun a0 a1 a2 => b0 (t := 2) (drops (r := 128) (i := 7) (b := 8) (by decide) (by decide) a0 a1) a2

theorem c146 : W m 128 3 7 → ¬ E m 3 7 8 → False :=
  fun a0 a1 => b0 (t := 3) (drops (r := 128) (i := 7) (b := 8) (by decide) (by decide) a0 (f0 h)) a1

theorem c147 : ¬ W m 464 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b1 (t := 0) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c148 : W m 464 1 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b2 (t := 0) (rises (r := 464) (i := 5) (b := 4) (by decide) (by decide) bitZero a0) a1

theorem c149 : E m 1 4 5 → W m 464 2 4 → ¬ W m 464 1 5 → False :=
  fun a0 a1 a2 => G1 464 1 4 5 lt45 lt59 a0 a1 a2

theorem c150 : W m 464 1 4 → ¬ W m 464 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b1 (t := 1) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c151 : W m 464 2 4 → ¬ W m 464 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b1 (t := 2) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c152 : W m 464 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b1 (t := 3) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 (f1 h)) a1

theorem c153 : ¬ W m 416 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b3 (t := 0) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c154 : W m 416 1 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b4 (t := 0) (rises (r := 416) (i := 6) (b := 5) (by decide) (by decide) bitZero a0) a1

theorem c155 : W m 416 1 5 → ¬ W m 416 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b3 (t := 1) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c156 : ¬ W m 416 1 6 → W m 416 2 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b4 (t := 1) (rises (r := 416) (i := 6) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c157 : E m 2 5 6 → W m 416 3 5 → ¬ W m 416 2 6 → False :=
  fun a0 a1 a2 => G1 416 2 5 6 lt56 lt69 a0 a1 a2

theorem c158 : W m 416 2 5 → ¬ W m 416 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b3 (t := 2) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c159 : W m 416 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b3 (t := 3) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 (f2 h)) a1

theorem c160 : E m 0 6 7 → W m 320 1 6 → False :=
  fun a0 a1 => G1 320 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c161 : ¬ W m 320 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b5 (t := 0) (drops (r := 320) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c162 : W m 320 1 6 → ¬ W m 320 2 6 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 => b5 (t := 1) (drops (r := 320) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c163 : ¬ W m 320 1 6 → W m 320 2 6 → False :=
  fun a0 a1 => b6 (t := 1) (rises (r := 320) (i := 6) (b := 6) (by decide) (by decide) a0 a1)

theorem c164 : W m 320 2 6 → ¬ W m 320 3 6 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 => b5 (t := 2) (drops (r := 320) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c165 : ¬ W m 320 2 6 → W m 320 3 6 → False :=
  fun a0 a1 => b6 (t := 2) (rises (r := 320) (i := 6) (b := 6) (by decide) (by decide) a0 a1)

theorem c166 : W m 320 3 6 → ¬ E m 3 6 7 → False :=
  fun a0 a1 => b5 (t := 3) (drops (r := 320) (i := 6) (b := 7) (by decide) (by decide) a0 (f3 h)) a1

theorem c167 : E m 0 5 6 → ¬ W m 352 1 5 → False :=
  fun a0 a1 => G2 352 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c168 : E m 0 5 6 → ¬ W m 352 1 6 → False :=
  fun a0 a1 => G3 352 0 5 6 lt56 lt69 a0 a1 rfl

theorem c169 : E m 0 6 7 → W m 352 1 6 → False :=
  fun a0 a1 => G1 352 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c170 : ¬ W m 352 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b7 (t := 0) (drops (r := 352) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c171 : ¬ W m 352 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b5 (t := 0) (drops (r := 352) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c172 : W m 352 1 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 => b8 (t := 0) (rises (r := 352) (i := 7) (b := 5) (by decide) (by decide) bitZero a0) a1 a2

theorem c173 : E m 1 5 6 → ¬ W m 352 2 5 → W m 352 1 5 → W m 352 1 6 → False :=
  fun a0 a1 a2 a3 => G2 352 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c174 : E m 1 5 6 → ¬ W m 352 2 6 → W m 352 1 5 → False :=
  fun a0 a1 a2 => G3 352 1 5 6 lt56 lt69 a0 a1 a2

theorem c175 : E m 1 6 7 → W m 352 2 6 → ¬ W m 352 1 7 → False :=
  fun a0 a1 a2 => G1 352 1 6 7 lt67 lt79 a0 a1 a2

theorem c176 : W m 352 1 5 → ¬ W m 352 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → False :=
  fun a0 a1 a2 a3 => b7 (t := 1) (drops (r := 352) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c177 : W m 352 1 6 → ¬ W m 352 2 6 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 => b5 (t := 1) (drops (r := 352) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c178 : ¬ W m 352 1 6 → W m 352 2 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b4 (t := 1) (rises (r := 352) (i := 6) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c179 : ¬ W m 352 1 7 → W m 352 2 7 → ¬ E m 1 5 7 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 a3 => b8 (t := 1) (rises (r := 352) (i := 7) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c180 : E m 2 5 6 → ¬ W m 352 3 5 → W m 352 2 5 → W m 352 2 6 → False :=
  fun a0 a1 a2 a3 => G2 352 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c181 : E m 2 6 7 → W m 352 3 6 → ¬ W m 352 2 7 → False :=
  fun a0 a1 a2 => G1 352 2 6 7 lt67 lt79 a0 a1 a2

theorem c182 : W m 352 2 5 → ¬ W m 352 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → False :=
  fun a0 a1 a2 a3 => b7 (t := 2) (drops (r := 352) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c183 : W m 352 2 6 → ¬ W m 352 3 6 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 => b5 (t := 2) (drops (r := 352) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c184 : ¬ W m 352 2 6 → W m 352 3 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b4 (t := 2) (rises (r := 352) (i := 6) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c185 : ¬ W m 352 2 7 → W m 352 3 7 → ¬ E m 2 5 7 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 a3 => b8 (t := 2) (rises (r := 352) (i := 7) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c186 : E m 3 5 6 → W m 352 3 5 → W m 352 3 6 → False :=
  fun a0 a1 a2 => G2 352 3 5 6 lt56 lt69 a0 (f4 h) a1 a2

theorem c187 : E m 3 6 7 → ¬ W m 352 3 6 → False :=
  fun a0 a1 => G0 352 3 6 7 lt67 lt79 a0 (f5 h) a1

theorem c188 : E m 3 6 7 → ¬ W m 352 3 7 → False :=
  fun a0 a1 => G1 352 3 6 7 lt67 lt79 a0 (f5 h) a1

theorem c189 : W m 352 3 5 → ¬ E m 3 5 6 → ¬ E m 3 5 7 → False :=
  fun a0 a1 a2 => b7 (t := 3) (drops (r := 352) (i := 5) (b := 7) (by decide) (by decide) a0 (f4 h)) a1 a2

theorem c190 : ¬ W m 352 3 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b4 (t := 3) (rises (r := 352) (i := 6) (b := 5) (by decide) (by decide) a0 (f5 h)) a1

theorem c191 : E m 0 4 5 → ¬ W m 432 1 4 → False :=
  fun a0 a1 => G2 432 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c192 : E m 0 5 6 → W m 432 1 5 → False :=
  fun a0 a1 => G1 432 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c193 : ¬ W m 432 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b9 (t := 0) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c194 : ¬ W m 432 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b3 (t := 0) (drops (r := 432) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c195 : W m 432 1 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 => b10 (t := 0) (rises (r := 432) (i := 6) (b := 4) (by decide) (by decide) bitZero a0) a1 a2

theorem c196 : E m 1 4 5 → ¬ W m 432 2 4 → W m 432 1 4 → W m 432 1 5 → False :=
  fun a0 a1 a2 a3 => G2 432 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c197 : E m 1 5 6 → W m 432 2 5 → ¬ W m 432 1 6 → False :=
  fun a0 a1 a2 => G1 432 1 5 6 lt56 lt69 a0 a1 a2

theorem c198 : W m 432 1 4 → ¬ W m 432 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b9 (t := 1) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c199 : W m 432 1 5 → ¬ W m 432 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b3 (t := 1) (drops (r := 432) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c200 : ¬ W m 432 1 5 → W m 432 2 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b2 (t := 1) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c201 : ¬ W m 432 1 6 → W m 432 2 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 => b10 (t := 1) (rises (r := 432) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c202 : E m 2 4 5 → ¬ W m 432 3 4 → W m 432 2 4 → W m 432 2 5 → False :=
  fun a0 a1 a2 a3 => G2 432 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c203 : E m 2 5 6 → W m 432 3 5 → ¬ W m 432 2 5 → False :=
  fun a0 a1 a2 => G0 432 2 5 6 lt56 lt69 a0 a1 a2

theorem c204 : E m 2 5 6 → W m 432 3 5 → ¬ W m 432 2 6 → False :=
  fun a0 a1 a2 => G1 432 2 5 6 lt56 lt69 a0 a1 a2

theorem c205 : W m 432 2 4 → ¬ W m 432 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b9 (t := 2) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c206 : ¬ W m 432 2 5 → W m 432 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b2 (t := 2) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c207 : ¬ W m 432 2 6 → W m 432 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 => b10 (t := 2) (rises (r := 432) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c208 : E m 3 5 6 → ¬ W m 432 3 5 → False :=
  fun a0 a1 => G0 432 3 5 6 lt56 lt69 a0 (f6 h) a1

theorem c209 : E m 3 5 6 → ¬ W m 432 3 6 → False :=
  fun a0 a1 => G1 432 3 5 6 lt56 lt69 a0 (f6 h) a1

theorem c210 : W m 432 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b9 (t := 3) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 (f7 h)) a1 a2

theorem c211 : ¬ W m 432 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b2 (t := 3) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 (f6 h)) a1

theorem c212 : E m 0 4 5 → ¬ W m 400 1 5 → False :=
  fun a0 a1 => G3 400 0 4 5 lt45 lt59 a0 a1 rfl

theorem c213 : ¬ W m 400 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b9 (t := 0) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c214 : W m 400 1 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b2 (t := 0) (rises (r := 400) (i := 5) (b := 4) (by decide) (by decide) bitZero a0) a1

theorem c215 : W m 400 1 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 => b10 (t := 0) (rises (r := 400) (i := 6) (b := 4) (by decide) (by decide) bitZero a0) a1 a2

theorem c216 : E m 1 4 5 → ¬ W m 400 2 5 → W m 400 1 4 → False :=
  fun a0 a1 a2 => G3 400 1 4 5 lt45 lt59 a0 a1 a2

theorem c217 : E m 1 5 6 → W m 400 2 6 → ¬ W m 400 1 5 → ¬ W m 400 1 6 → False :=
  fun a0 a1 a2 a3 => G5 400 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c218 : W m 400 1 4 → ¬ W m 400 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b9 (t := 1) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c219 : W m 400 1 5 → ¬ W m 400 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b3 (t := 1) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c220 : ¬ W m 400 1 5 → W m 400 2 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b2 (t := 1) (rises (r := 400) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c221 : ¬ W m 400 1 6 → W m 400 2 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 => b10 (t := 1) (rises (r := 400) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c222 : E m 2 4 5 → ¬ W m 400 3 5 → W m 400 2 4 → False :=
  fun a0 a1 a2 => G3 400 2 4 5 lt45 lt59 a0 a1 a2

theorem c223 : E m 2 5 6 → W m 400 3 6 → ¬ W m 400 2 5 → ¬ W m 400 2 6 → False :=
  fun a0 a1 a2 a3 => G5 400 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c224 : W m 400 2 4 → ¬ W m 400 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b9 (t := 2) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c225 : W m 400 2 5 → ¬ W m 400 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b3 (t := 2) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c226 : ¬ W m 400 2 6 → W m 400 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 => b10 (t := 2) (rises (r := 400) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c227 : E m 3 4 5 → W m 400 3 4 → False :=
  fun a0 a1 => G3 400 3 4 5 lt45 lt59 a0 (f8 h) a1

theorem c228 : E m 3 4 5 → W m 400 3 5 → False :=
  fun a0 a1 => G4 400 3 4 5 lt45 lt59 a0 (f8 h) a1

theorem c229 : W m 400 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b3 (t := 3) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 (f8 h)) a1

theorem c230 : ¬ W m 400 3 6 → ¬ E m 3 4 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 a2 => b10 (t := 3) (rises (r := 400) (i := 6) (b := 4) (by decide) (by decide) a0 (f9 h)) a1 a2

theorem c231 : E m 0 5 6 → ¬ W m 288 1 6 → False :=
  fun a0 a1 => G3 288 0 5 6 lt56 lt69 a0 a1 rfl

theorem c232 : ¬ W m 288 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b7 (t := 0) (drops (r := 288) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c233 : W m 288 1 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b4 (t := 0) (rises (r := 288) (i := 6) (b := 5) (by decide) (by decide) bitZero a0) a1

theorem c234 : W m 288 1 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 => b8 (t := 0) (rises (r := 288) (i := 7) (b := 5) (by decide) (by decide) bitZero a0) a1 a2

theorem c235 : E m 1 5 6 → W m 288 2 5 → ¬ W m 288 1 6 → False :=
  fun a0 a1 a2 => G1 288 1 5 6 lt56 lt69 a0 a1 a2

theorem c236 : E m 1 5 6 → ¬ W m 288 2 6 → W m 288 1 5 → False :=
  fun a0 a1 a2 => G3 288 1 5 6 lt56 lt69 a0 a1 a2

theorem c237 : W m 288 1 5 → ¬ W m 288 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → False :=
  fun a0 a1 a2 a3 => b7 (t := 1) (drops (r := 288) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c238 : W m 288 1 6 → ¬ W m 288 2 6 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 => b5 (t := 1) (drops (r := 288) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c239 : ¬ W m 288 1 7 → W m 288 2 7 → ¬ E m 1 5 7 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 a3 => b8 (t := 1) (rises (r := 288) (i := 7) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c240 : E m 2 5 6 → ¬ W m 288 3 6 → W m 288 2 5 → False :=
  fun a0 a1 a2 => G3 288 2 5 6 lt56 lt69 a0 a1 a2

theorem c241 : W m 288 2 5 → ¬ W m 288 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → False :=
  fun a0 a1 a2 a3 => b7 (t := 2) (drops (r := 288) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c242 : ¬ W m 288 2 5 → W m 288 3 5 → False :=
  fun a0 a1 => b11 (t := 2) (rises (r := 288) (i := 5) (b := 5) (by decide) (by decide) a0 a1)

theorem c243 : W m 288 2 6 → ¬ W m 288 3 6 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 => b5 (t := 2) (drops (r := 288) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c244 : ¬ W m 288 2 7 → W m 288 3 7 → ¬ E m 2 5 7 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 a3 => b8 (t := 2) (rises (r := 288) (i := 7) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c245 : E m 3 5 6 → W m 288 3 5 → False :=
  fun a0 a1 => G3 288 3 5 6 lt56 lt69 a0 (f10 h) a1

theorem c246 : E m 3 5 6 → W m 288 3 6 → False :=
  fun a0 a1 => G4 288 3 5 6 lt56 lt69 a0 (f10 h) a1

theorem c247 : E m 3 5 7 → ¬ W m 288 3 5 → ¬ W m 288 3 7 → False :=
  fun a0 a1 a2 => G5 288 3 5 7 lt57 lt79 a0 (f11 h) a1 a2

theorem c248 : W m 288 3 6 → ¬ E m 3 6 7 → False :=
  fun a0 a1 => b5 (t := 3) (drops (r := 288) (i := 6) (b := 7) (by decide) (by decide) a0 (f10 h)) a1

theorem c249 : ¬ W m 64 1 6 → ¬ E m 0 6 7 → ¬ E m 0 6 8 → False :=
  fun a0 a1 a2 => b12 (t := 0) (drops (r := 64) (i := 6) (b := 8) (by decide) (by decide) rfl a0) a1 a2

theorem c250 : E m 1 6 7 → ¬ W m 64 2 7 → W m 64 1 6 → False :=
  fun a0 a1 a2 => G3 64 1 6 7 lt67 lt79 a0 a1 a2

theorem c251 : W m 64 1 6 → ¬ W m 64 2 6 → ¬ E m 1 6 7 → ¬ E m 1 6 8 → False :=
  fun a0 a1 a2 a3 => b12 (t := 1) (drops (r := 64) (i := 6) (b := 8) (by decide) (by decide) a0 a1) a2 a3

theorem c252 : W m 64 2 6 → ¬ W m 64 3 6 → ¬ E m 2 6 7 → ¬ E m 2 6 8 → False :=
  fun a0 a1 a2 a3 => b12 (t := 2) (drops (r := 64) (i := 6) (b := 8) (by decide) (by decide) a0 a1) a2 a3

theorem c253 : W m 64 2 7 → ¬ W m 64 3 7 → ¬ E m 2 7 8 → False :=
  fun a0 a1 a2 => b0 (t := 2) (drops (r := 64) (i := 7) (b := 8) (by decide) (by decide) a0 a1) a2

theorem c254 : E m 3 6 7 → W m 64 3 6 → False :=
  fun a0 a1 => G3 64 3 6 7 lt67 lt79 a0 (f12 h) a1

theorem c255 : E m 3 6 7 → W m 64 3 7 → False :=
  fun a0 a1 => G4 64 3 6 7 lt67 lt79 a0 (f12 h) a1

theorem c256 : E m 0 6 7 → ¬ W m 192 1 6 → False :=
  fun a0 a1 => G2 192 0 6 7 lt67 lt79 a0 a1 rfl rfl

theorem c257 : ¬ W m 192 1 6 → ¬ E m 0 6 7 → ¬ E m 0 6 8 → False :=
  fun a0 a1 a2 => b12 (t := 0) (drops (r := 192) (i := 6) (b := 8) (by decide) (by decide) rfl a0) a1 a2

theorem c258 : ¬ W m 192 1 7 → ¬ E m 0 7 8 → False :=
  fun a0 a1 => b0 (t := 0) (drops (r := 192) (i := 7) (b := 8) (by decide) (by decide) rfl a0) a1

theorem c259 : W m 192 1 8 → ¬ E m 0 6 8 → ¬ E m 0 7 8 → False :=
  fun a0 a1 a2 => b13 (t := 0) (rises (r := 192) (i := 8) (b := 6) (by decide) (by decide) bitZero a0) a1 a2

theorem c260 : E m 1 6 7 → ¬ W m 192 2 6 → W m 192 1 6 → W m 192 1 7 → False :=
  fun a0 a1 a2 a3 => G2 192 1 6 7 lt67 lt79 a0 a1 a2 a3

theorem c261 : E m 1 7 8 → W m 192 2 7 → ¬ W m 192 1 8 → False :=
  fun a0 a1 a2 => G1 192 1 7 8 lt78 lt89 a0 a1 a2

theorem c262 : W m 192 1 6 → ¬ W m 192 2 6 → ¬ E m 1 6 7 → ¬ E m 1 6 8 → False :=
  fun a0 a1 a2 a3 => b12 (t := 1) (drops (r := 192) (i := 6) (b := 8) (by decide) (by decide) a0 a1) a2 a3

theorem c263 : W m 192 2 6 → ¬ W m 192 3 6 → ¬ E m 2 6 7 → ¬ E m 2 6 8 → False :=
  fun a0 a1 a2 a3 => b12 (t := 2) (drops (r := 192) (i := 6) (b := 8) (by decide) (by decide) a0 a1) a2 a3

theorem c264 : ¬ W m 192 2 7 → W m 192 3 7 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 => b14 (t := 2) (rises (r := 192) (i := 7) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c265 : W m 192 3 6 → ¬ E m 3 6 7 → ¬ E m 3 6 8 → False :=
  fun a0 a1 a2 => b12 (t := 3) (drops (r := 192) (i := 6) (b := 8) (by decide) (by decide) a0 (f13 h)) a1 a2

theorem c266 : ¬ W m 192 3 7 → ¬ E m 3 6 7 → False :=
  fun a0 a1 => b14 (t := 3) (rises (r := 192) (i := 7) (b := 6) (by decide) (by decide) a0 (f14 h)) a1

theorem c267 : E m 0 4 5 → ¬ W m 368 1 4 → False :=
  fun a0 a1 => G2 368 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c268 : E m 0 4 5 → ¬ W m 368 1 5 → False :=
  fun a0 a1 => G3 368 0 4 5 lt45 lt59 a0 a1 rfl

theorem c269 : E m 0 4 6 → ¬ W m 368 1 4 → False :=
  fun a0 a1 => G2 368 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c270 : E m 0 5 7 → W m 368 1 5 → False :=
  fun a0 a1 => G1 368 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c271 : E m 0 6 7 → W m 368 1 6 → False :=
  fun a0 a1 => G1 368 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c272 : ¬ W m 368 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b7 (t := 0) (drops (r := 368) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c273 : ¬ W m 368 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b5 (t := 0) (drops (r := 368) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c274 : W m 368 1 7 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 a3 => b15 (t := 0) (rises (r := 368) (i := 7) (b := 4) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c275 : E m 1 4 5 → W m 368 2 4 → ¬ W m 368 1 5 → False :=
  fun a0 a1 a2 => G1 368 1 4 5 lt45 lt59 a0 a1 a2

theorem c276 : E m 1 4 5 → ¬ W m 368 2 4 → W m 368 1 4 → W m 368 1 5 → False :=
  fun a0 a1 a2 a3 => G2 368 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c277 : E m 1 5 6 → ¬ W m 368 2 5 → W m 368 1 5 → W m 368 1 6 → False :=
  fun a0 a1 a2 a3 => G2 368 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c278 : E m 1 5 7 → W m 368 2 5 → ¬ W m 368 1 7 → False :=
  fun a0 a1 a2 => G1 368 1 5 7 lt57 lt79 a0 a1 a2

theorem c279 : E m 1 6 7 → W m 368 2 6 → ¬ W m 368 1 7 → False :=
  fun a0 a1 a2 => G1 368 1 6 7 lt67 lt79 a0 a1 a2

theorem c280 : W m 368 1 4 → ¬ W m 368 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b16 (t := 1) (drops (r := 368) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c281 : ¬ W m 368 1 5 → W m 368 2 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b2 (t := 1) (rises (r := 368) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c282 : ¬ W m 368 1 6 → W m 368 2 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 => b10 (t := 1) (rises (r := 368) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c283 : E m 2 4 5 → ¬ W m 368 3 4 → W m 368 2 4 → W m 368 2 5 → False :=
  fun a0 a1 a2 a3 => G2 368 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c284 : E m 2 5 6 → W m 368 3 5 → ¬ W m 368 2 6 → False :=
  fun a0 a1 a2 => G1 368 2 5 6 lt56 lt69 a0 a1 a2

theorem c285 : E m 2 5 7 → W m 368 3 5 → ¬ W m 368 2 5 → False :=
  fun a0 a1 a2 => G0 368 2 5 7 lt57 lt79 a0 a1 a2

theorem c286 : ¬ W m 368 2 5 → W m 368 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b2 (t := 2) (rises (r := 368) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c287 : E m 3 5 6 → ¬ W m 368 3 5 → False :=
  fun a0 a1 => G0 368 3 5 6 lt56 lt69 a0 (f15 h) a1

theorem c288 : W m 368 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → ¬ E m 3 4 7 → False :=
  fun a0 a1 a2 a3 => b16 (t := 3) (drops (r := 368) (i := 4) (b := 7) (by decide) (by decide) a0 (f16 h)) a1 a2 a3

theorem c289 : ¬ W m 368 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b2 (t := 3) (rises (r := 368) (i := 5) (b := 4) (by decide) (by decide) a0 (f15 h)) a1

theorem c290 : E m 0 4 5 → ¬ W m 304 1 4 → False :=
  fun a0 a1 => G2 304 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c291 : E m 0 4 6 → ¬ W m 304 1 6 → False :=
  fun a0 a1 => G3 304 0 4 6 lt46 lt69 a0 a1 rfl

theorem c292 : E m 0 5 6 → W m 304 1 5 → False :=
  fun a0 a1 => G1 304 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c293 : ¬ W m 304 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b16 (t := 0) (drops (r := 304) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c294 : ¬ W m 304 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b7 (t := 0) (drops (r := 304) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c295 : W m 304 1 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 => b10 (t := 0) (rises (r := 304) (i := 6) (b := 4) (by decide) (by decide) bitZero a0) a1 a2

theorem c296 : W m 304 1 7 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 a3 => b15 (t := 0) (rises (r := 304) (i := 7) (b := 4) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c297 : E m 1 4 6 → ¬ W m 304 2 6 → W m 304 1 4 → False :=
  fun a0 a1 a2 => G3 304 1 4 6 lt46 lt69 a0 a1 a2

theorem c298 : E m 1 5 6 → ¬ W m 304 2 5 → W m 304 1 5 → W m 304 1 6 → False :=
  fun a0 a1 a2 a3 => G2 304 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c299 : E m 1 5 6 → ¬ W m 304 2 6 → W m 304 1 5 → False :=
  fun a0 a1 a2 => G3 304 1 5 6 lt56 lt69 a0 a1 a2

theorem c300 : E m 1 5 7 → W m 304 2 7 → ¬ W m 304 1 5 → ¬ W m 304 1 7 → False :=
  fun a0 a1 a2 a3 => G5 304 1 5 7 lt57 lt79 a0 a1 a2 a3

theorem c301 : W m 304 1 4 → ¬ W m 304 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b16 (t := 1) (drops (r := 304) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c302 : W m 304 1 5 → ¬ W m 304 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → False :=
  fun a0 a1 a2 a3 => b7 (t := 1) (drops (r := 304) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c303 : W m 304 1 6 → ¬ W m 304 2 6 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 => b5 (t := 1) (drops (r := 304) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c304 : ¬ W m 304 1 6 → W m 304 2 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 => b10 (t := 1) (rises (r := 304) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c305 : E m 2 4 6 → ¬ W m 304 3 4 → W m 304 2 4 → W m 304 2 6 → False :=
  fun a0 a1 a2 a3 => G2 304 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c306 : E m 2 5 6 → ¬ W m 304 3 5 → W m 304 2 5 → W m 304 2 6 → False :=
  fun a0 a1 a2 a3 => G2 304 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c307 : E m 2 6 7 → W m 304 3 6 → ¬ W m 304 2 7 → False :=
  fun a0 a1 a2 => G1 304 2 6 7 lt67 lt79 a0 a1 a2

theorem c308 : W m 304 2 4 → ¬ W m 304 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b16 (t := 2) (drops (r := 304) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c309 : W m 304 2 5 → ¬ W m 304 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → False :=
  fun a0 a1 a2 a3 => b7 (t := 2) (drops (r := 304) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c310 : ¬ W m 304 2 7 → W m 304 3 7 → ¬ E m 2 4 7 → ¬ E m 2 5 7 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 a3 a4 => b15 (t := 2) (rises (r := 304) (i := 7) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c311 : E m 3 4 5 → W m 304 3 4 → False :=
  fun a0 a1 => G3 304 3 4 5 lt45 lt59 a0 (f17 h) a1

theorem c312 : E m 3 4 5 → W m 304 3 5 → False :=
  fun a0 a1 => G4 304 3 4 5 lt45 lt59 a0 (f17 h) a1

theorem c313 : E m 3 6 7 → ¬ W m 304 3 7 → False :=
  fun a0 a1 => G1 304 3 6 7 lt67 lt79 a0 (f18 h) a1

theorem c314 : W m 304 3 5 → ¬ E m 3 5 6 → ¬ E m 3 5 7 → False :=
  fun a0 a1 a2 => b7 (t := 3) (drops (r := 304) (i := 5) (b := 7) (by decide) (by decide) a0 (f17 h)) a1 a2

theorem c315 : ¬ W m 304 3 6 → ¬ E m 3 4 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 a2 => b10 (t := 3) (rises (r := 304) (i := 6) (b := 4) (by decide) (by decide) a0 (f18 h)) a1 a2

theorem c316 : ¬ W m 32 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → ¬ E m 0 5 8 → False :=
  fun a0 a1 a2 a3 => b17 (t := 0) (drops (r := 32) (i := 5) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c317 : W m 32 1 5 → ¬ W m 32 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → ¬ E m 1 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b17 (t := 1) (drops (r := 32) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c318 : E m 2 5 6 → ¬ W m 32 3 6 → W m 32 2 5 → False :=
  fun a0 a1 a2 => G3 32 2 5 6 lt56 lt69 a0 a1 a2

theorem c319 : E m 3 6 7 → W m 32 3 6 → False :=
  fun a0 a1 => G3 32 3 6 7 lt67 lt79 a0 (f19 h) a1

theorem c320 : W m 468 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b18 (t := 0) (rises (r := 468) (i := 3) (b := 2) (by decide) (by decide) bitZero a0) a1

theorem c321 : W m 468 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 => b19 (t := 0) (rises (r := 468) (i := 5) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c322 : E m 1 3 5 → W m 468 2 5 → ¬ W m 468 1 3 → ¬ W m 468 1 5 → False :=
  fun a0 a1 a2 a3 => G5 468 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c323 : ¬ W m 468 1 5 → W m 468 2 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b19 (t := 1) (rises (r := 468) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c324 : E m 2 4 5 → W m 468 3 4 → ¬ W m 468 2 5 → False :=
  fun a0 a1 a2 => G1 468 2 4 5 lt45 lt59 a0 a1 a2

theorem c325 : ¬ W m 468 2 5 → W m 468 3 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b19 (t := 2) (rises (r := 468) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c326 : E m 3 4 5 → ¬ W m 468 3 4 → False :=
  fun a0 a1 => G0 468 3 4 5 lt45 lt59 a0 (f20 h) a1

theorem c327 : E m 3 4 5 → ¬ W m 468 3 5 → False :=
  fun a0 a1 => G1 468 3 4 5 lt45 lt59 a0 (f20 h) a1

theorem c328 : E m 0 4 5 → ¬ W m 336 1 5 → False :=
  fun a0 a1 => G3 336 0 4 5 lt45 lt59 a0 a1 rfl

theorem c329 : E m 0 4 6 → ¬ W m 336 1 4 → False :=
  fun a0 a1 => G2 336 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c330 : E m 0 5 7 → W m 336 1 7 → False :=
  fun a0 a1 => G5 336 0 5 7 lt57 lt79 a0 a1 bitZero bitZero

theorem c331 : ¬ W m 336 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b16 (t := 0) (drops (r := 336) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c332 : W m 336 1 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b2 (t := 0) (rises (r := 336) (i := 5) (b := 4) (by decide) (by decide) bitZero a0) a1

theorem c333 : ¬ W m 336 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b5 (t := 0) (drops (r := 336) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c334 : E m 1 4 5 → W m 336 2 4 → ¬ W m 336 1 5 → False :=
  fun a0 a1 a2 => G1 336 1 4 5 lt45 lt59 a0 a1 a2

theorem c335 : E m 1 5 6 → ¬ W m 336 2 5 → W m 336 1 5 → W m 336 1 6 → False :=
  fun a0 a1 a2 a3 => G2 336 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c336 : E m 1 5 6 → ¬ W m 336 2 6 → W m 336 1 5 → False :=
  fun a0 a1 a2 => G3 336 1 5 6 lt56 lt69 a0 a1 a2

theorem c337 : E m 1 5 6 → ¬ W m 336 2 6 → W m 336 1 6 → False :=
  fun a0 a1 a2 => G4 336 1 5 6 lt56 lt69 a0 a1 a2

theorem c338 : W m 336 1 4 → ¬ W m 336 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b16 (t := 1) (drops (r := 336) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c339 : ¬ W m 336 1 7 → W m 336 2 7 → ¬ E m 1 4 7 → ¬ E m 1 5 7 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 a3 a4 => b15 (t := 1) (rises (r := 336) (i := 7) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c340 : E m 2 4 6 → ¬ W m 336 3 4 → W m 336 2 4 → W m 336 2 6 → False :=
  fun a0 a1 a2 a3 => G2 336 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c341 : E m 2 4 7 → W m 336 3 7 → ¬ W m 336 2 4 → ¬ W m 336 2 7 → False :=
  fun a0 a1 a2 a3 => G5 336 2 4 7 lt47 lt79 a0 a1 a2 a3

theorem c342 : E m 2 6 7 → ¬ W m 336 3 7 → W m 336 2 6 → False :=
  fun a0 a1 a2 => G3 336 2 6 7 lt67 lt79 a0 a1 a2

theorem c343 : W m 336 2 4 → ¬ W m 336 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b16 (t := 2) (drops (r := 336) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c344 : W m 336 2 5 → ¬ W m 336 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → False :=
  fun a0 a1 a2 a3 => b7 (t := 2) (drops (r := 336) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c345 : ¬ W m 336 2 7 → W m 336 3 7 → ¬ E m 2 4 7 → ¬ E m 2 5 7 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 a3 a4 => b15 (t := 2) (rises (r := 336) (i := 7) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c346 : E m 3 4 5 → W m 336 3 4 → False :=
  fun a0 a1 => G3 336 3 4 5 lt45 lt59 a0 (f21 h) a1

theorem c347 : E m 3 5 7 → W m 336 3 5 → W m 336 3 7 → False :=
  fun a0 a1 a2 => G2 336 3 5 7 lt57 lt79 a0 (f21 h) a1 a2

theorem c348 : E m 3 6 7 → ¬ W m 336 3 7 → False :=
  fun a0 a1 => G1 336 3 6 7 lt67 lt79 a0 (f22 h) a1

theorem c349 : E m 0 3 6 → W m 440 1 3 → False :=
  fun a0 a1 => G1 440 0 3 6 lt36 lt69 a0 a1 bitZero

theorem c350 : E m 0 4 5 → ¬ W m 440 1 4 → False :=
  fun a0 a1 => G2 440 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c351 : E m 0 5 6 → W m 440 1 5 → False :=
  fun a0 a1 => G1 440 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c352 : ¬ W m 440 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b3 (t := 0) (drops (r := 440) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c353 : W m 440 1 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 => b20 (t := 0) (rises (r := 440) (i := 6) (b := 3) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c354 : E m 1 3 4 → ¬ W m 440 2 4 → W m 440 1 3 → False :=
  fun a0 a1 a2 => G3 440 1 3 4 lt34 lt49 a0 a1 a2

theorem c355 : E m 1 3 6 → W m 440 2 3 → ¬ W m 440 1 6 → False :=
  fun a0 a1 a2 => G1 440 1 3 6 lt36 lt69 a0 a1 a2

theorem c356 : E m 1 4 5 → W m 440 2 4 → ¬ W m 440 1 5 → False :=
  fun a0 a1 a2 => G1 440 1 4 5 lt45 lt59 a0 a1 a2

theorem c357 : E m 1 4 6 → W m 440 2 4 → ¬ W m 440 1 6 → False :=
  fun a0 a1 a2 => G1 440 1 4 6 lt46 lt69 a0 a1 a2

theorem c358 : E m 1 5 6 → W m 440 2 5 → ¬ W m 440 1 5 → False :=
  fun a0 a1 a2 => G0 440 1 5 6 lt56 lt69 a0 a1 a2

theorem c359 : E m 1 5 6 → W m 440 2 5 → ¬ W m 440 1 6 → False :=
  fun a0 a1 a2 => G1 440 1 5 6 lt56 lt69 a0 a1 a2

theorem c360 : ¬ W m 440 1 3 → W m 440 2 3 → False :=
  fun a0 a1 => b21 (t := 1) (rises (r := 440) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c361 : W m 440 1 4 → ¬ W m 440 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b9 (t := 1) (drops (r := 440) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c362 : W m 440 1 5 → ¬ W m 440 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b3 (t := 1) (drops (r := 440) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c363 : ¬ W m 440 1 5 → W m 440 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 => b22 (t := 1) (rises (r := 440) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c364 : ¬ W m 440 1 6 → W m 440 2 6 → ¬ E m 1 3 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b20 (t := 1) (rises (r := 440) (i := 6) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c365 : E m 2 4 5 → W m 440 3 4 → ¬ W m 440 2 5 → False :=
  fun a0 a1 a2 => G1 440 2 4 5 lt45 lt59 a0 a1 a2

theorem c366 : E m 2 4 5 → ¬ W m 440 3 4 → W m 440 2 4 → W m 440 2 5 → False :=
  fun a0 a1 a2 a3 => G2 440 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c367 : E m 2 4 6 → W m 440 3 4 → ¬ W m 440 2 4 → False :=
  fun a0 a1 a2 => G0 440 2 4 6 lt46 lt69 a0 a1 a2

theorem c368 : E m 2 4 6 → W m 440 3 4 → ¬ W m 440 2 6 → False :=
  fun a0 a1 a2 => G1 440 2 4 6 lt46 lt69 a0 a1 a2

theorem c369 : E m 2 5 6 → W m 440 3 5 → ¬ W m 440 2 5 → False :=
  fun a0 a1 a2 => G0 440 2 5 6 lt56 lt69 a0 a1 a2

theorem c370 : E m 2 5 6 → W m 440 3 5 → ¬ W m 440 2 6 → False :=
  fun a0 a1 a2 => G1 440 2 5 6 lt56 lt69 a0 a1 a2

theorem c371 : ¬ W m 440 2 3 → W m 440 3 3 → False :=
  fun a0 a1 => b21 (t := 2) (rises (r := 440) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c372 : ¬ W m 440 2 4 → W m 440 3 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b23 (t := 2) (rises (r := 440) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c373 : ¬ W m 440 2 5 → W m 440 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b22 (t := 2) (rises (r := 440) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c374 : E m 3 3 4 → ¬ W m 440 3 3 → ¬ W m 440 3 4 → False :=
  fun a0 a1 a2 => G5 440 3 3 4 lt34 lt49 a0 (f23 h) a1 a2

theorem c375 : E m 3 4 5 → ¬ W m 440 3 4 → False :=
  fun a0 a1 => G0 440 3 4 5 lt45 lt59 a0 (f23 h) a1

theorem c376 : E m 3 4 5 → ¬ W m 440 3 5 → False :=
  fun a0 a1 => G1 440 3 4 5 lt45 lt59 a0 (f23 h) a1

theorem c377 : ¬ W m 440 3 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b23 (t := 3) (rises (r := 440) (i := 4) (b := 3) (by decide) (by decide) a0 (f23 h)) a1

theorem c378 : ¬ W m 440 3 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 => b22 (t := 3) (rises (r := 440) (i := 5) (b := 3) (by decide) (by decide) a0 (f24 h)) a1 a2

theorem c379 : E m 0 4 5 → ¬ W m 272 1 5 → False :=
  fun a0 a1 => G3 272 0 4 5 lt45 lt59 a0 a1 rfl

theorem c380 : ¬ W m 272 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b16 (t := 0) (drops (r := 272) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c381 : E m 1 4 5 → ¬ W m 272 2 5 → W m 272 1 4 → False :=
  fun a0 a1 a2 => G3 272 1 4 5 lt45 lt59 a0 a1 a2

theorem c382 : E m 1 5 6 → ¬ W m 272 2 6 → W m 272 1 5 → False :=
  fun a0 a1 a2 => G3 272 1 5 6 lt56 lt69 a0 a1 a2

theorem c383 : W m 272 1 4 → ¬ W m 272 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b16 (t := 1) (drops (r := 272) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c384 : W m 272 1 5 → ¬ W m 272 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → False :=
  fun a0 a1 a2 a3 => b7 (t := 1) (drops (r := 272) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c385 : E m 2 4 5 → ¬ W m 272 3 5 → W m 272 2 4 → False :=
  fun a0 a1 a2 => G3 272 2 4 5 lt45 lt59 a0 a1 a2

theorem c386 : E m 2 4 5 → ¬ W m 272 3 5 → W m 272 2 5 → False :=
  fun a0 a1 a2 => G4 272 2 4 5 lt45 lt59 a0 a1 a2

theorem c387 : E m 2 5 6 → ¬ W m 272 3 6 → W m 272 2 5 → False :=
  fun a0 a1 a2 => G3 272 2 5 6 lt56 lt69 a0 a1 a2

theorem c388 : E m 2 5 6 → ¬ W m 272 3 6 → W m 272 2 6 → False :=
  fun a0 a1 a2 => G4 272 2 5 6 lt56 lt69 a0 a1 a2

theorem c389 : W m 272 2 5 → ¬ W m 272 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → False :=
  fun a0 a1 a2 a3 => b7 (t := 2) (drops (r := 272) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c390 : E m 3 5 6 → W m 272 3 5 → False :=
  fun a0 a1 => G3 272 3 5 6 lt56 lt69 a0 (f25 h) a1

theorem c391 : W m 272 3 6 → ¬ E m 3 6 7 → False :=
  fun a0 a1 => b5 (t := 3) (drops (r := 272) (i := 6) (b := 7) (by decide) (by decide) a0 (f25 h)) a1

theorem c392 : E m 0 5 6 → ¬ W m 224 1 5 → False :=
  fun a0 a1 => G2 224 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c393 : E m 0 5 6 → ¬ W m 224 1 6 → False :=
  fun a0 a1 => G3 224 0 5 6 lt56 lt69 a0 a1 rfl

theorem c394 : E m 0 5 7 → ¬ W m 224 1 5 → False :=
  fun a0 a1 => G2 224 0 5 7 lt57 lt79 a0 a1 rfl rfl

theorem c395 : E m 0 6 7 → ¬ W m 224 1 6 → False :=
  fun a0 a1 => G2 224 0 6 7 lt67 lt79 a0 a1 rfl rfl

theorem c396 : E m 0 7 8 → W m 224 1 7 → False :=
  fun a0 a1 => G1 224 0 7 8 lt78 lt89 a0 a1 bitZero

theorem c397 : ¬ W m 224 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → ¬ E m 0 5 8 → False :=
  fun a0 a1 a2 a3 => b17 (t := 0) (drops (r := 224) (i := 5) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c398 : ¬ W m 224 1 6 → ¬ E m 0 6 7 → ¬ E m 0 6 8 → False :=
  fun a0 a1 a2 => b12 (t := 0) (drops (r := 224) (i := 6) (b := 8) (by decide) (by decide) rfl a0) a1 a2

theorem c399 : ¬ W m 224 1 7 → ¬ E m 0 7 8 → False :=
  fun a0 a1 => b0 (t := 0) (drops (r := 224) (i := 7) (b := 8) (by decide) (by decide) rfl a0) a1

theorem c400 : E m 1 5 6 → ¬ W m 224 2 5 → W m 224 1 5 → W m 224 1 6 → False :=
  fun a0 a1 a2 a3 => G2 224 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c401 : E m 1 5 7 → ¬ W m 224 2 5 → W m 224 1 5 → W m 224 1 7 → False :=
  fun a0 a1 a2 a3 => G2 224 1 5 7 lt57 lt79 a0 a1 a2 a3

theorem c402 : E m 1 6 7 → ¬ W m 224 2 6 → W m 224 1 6 → W m 224 1 7 → False :=
  fun a0 a1 a2 a3 => G2 224 1 6 7 lt67 lt79 a0 a1 a2 a3

theorem c403 : W m 224 1 5 → ¬ W m 224 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → ¬ E m 1 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b17 (t := 1) (drops (r := 224) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c404 : ¬ W m 224 1 7 → W m 224 2 7 → ¬ E m 1 5 7 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 a3 => b8 (t := 1) (rises (r := 224) (i := 7) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c405 : E m 2 5 6 → ¬ W m 224 3 5 → W m 224 2 5 → W m 224 2 6 → False :=
  fun a0 a1 a2 a3 => G2 224 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c406 : W m 224 2 5 → ¬ W m 224 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → ¬ E m 2 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b17 (t := 2) (drops (r := 224) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c407 : ¬ W m 224 2 7 → W m 224 3 7 → ¬ E m 2 5 7 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 a3 => b8 (t := 2) (rises (r := 224) (i := 7) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c408 : E m 3 6 7 → ¬ W m 224 3 7 → False :=
  fun a0 a1 => G1 224 3 6 7 lt67 lt79 a0 (f26 h) a1

theorem c409 : W m 224 3 5 → ¬ E m 3 5 6 → ¬ E m 3 5 7 → ¬ E m 3 5 8 → False :=
  fun a0 a1 a2 a3 => b17 (t := 3) (drops (r := 224) (i := 5) (b := 8) (by decide) (by decide) a0 (f27 h)) a1 a2 a3

theorem c410 : E m 0 5 6 → ¬ W m 96 1 5 → False :=
  fun a0 a1 => G2 96 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c411 : E m 0 6 7 → ¬ W m 96 1 7 → False :=
  fun a0 a1 => G3 96 0 6 7 lt67 lt79 a0 a1 rfl

theorem c412 : ¬ W m 96 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → ¬ E m 0 5 8 → False :=
  fun a0 a1 a2 a3 => b17 (t := 0) (drops (r := 96) (i := 5) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c413 : ¬ W m 96 1 6 → ¬ E m 0 6 7 → ¬ E m 0 6 8 → False :=
  fun a0 a1 a2 => b12 (t := 0) (drops (r := 96) (i := 6) (b := 8) (by decide) (by decide) rfl a0) a1 a2

theorem c414 : E m 1 5 6 → ¬ W m 96 2 5 → W m 96 1 5 → W m 96 1 6 → False :=
  fun a0 a1 a2 a3 => G2 96 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c415 : E m 1 5 6 → ¬ W m 96 2 6 → W m 96 1 5 → False :=
  fun a0 a1 a2 => G3 96 1 5 6 lt56 lt69 a0 a1 a2

theorem c416 : E m 1 5 7 → ¬ W m 96 2 5 → W m 96 1 5 → W m 96 1 7 → False :=
  fun a0 a1 a2 a3 => G2 96 1 5 7 lt57 lt79 a0 a1 a2 a3

theorem c417 : E m 1 5 7 → ¬ W m 96 2 7 → W m 96 1 5 → False :=
  fun a0 a1 a2 => G3 96 1 5 7 lt57 lt79 a0 a1 a2

theorem c418 : E m 1 6 7 → ¬ W m 96 2 7 → W m 96 1 6 → False :=
  fun a0 a1 a2 => G3 96 1 6 7 lt67 lt79 a0 a1 a2

theorem c419 : W m 96 1 5 → ¬ W m 96 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → ¬ E m 1 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b17 (t := 1) (drops (r := 96) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c420 : W m 96 1 6 → ¬ W m 96 2 6 → ¬ E m 1 6 7 → ¬ E m 1 6 8 → False :=
  fun a0 a1 a2 a3 => b12 (t := 1) (drops (r := 96) (i := 6) (b := 8) (by decide) (by decide) a0 a1) a2 a3

theorem c421 : W m 96 1 7 → ¬ W m 96 2 7 → ¬ E m 1 7 8 → False :=
  fun a0 a1 a2 => b0 (t := 1) (drops (r := 96) (i := 7) (b := 8) (by decide) (by decide) a0 a1) a2

theorem c422 : E m 2 5 7 → ¬ W m 96 3 5 → W m 96 2 5 → W m 96 2 7 → False :=
  fun a0 a1 a2 a3 => G2 96 2 5 7 lt57 lt79 a0 a1 a2 a3

theorem c423 : E m 2 6 7 → ¬ W m 96 3 6 → W m 96 2 6 → W m 96 2 7 → False :=
  fun a0 a1 a2 a3 => G2 96 2 6 7 lt67 lt79 a0 a1 a2 a3

theorem c424 : W m 96 2 5 → ¬ W m 96 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → ¬ E m 2 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b17 (t := 2) (drops (r := 96) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c425 : E m 3 5 6 → W m 96 3 5 → False :=
  fun a0 a1 => G3 96 3 5 6 lt56 lt69 a0 (f28 h) a1

theorem c426 : E m 3 5 6 → W m 96 3 6 → False :=
  fun a0 a1 => G4 96 3 5 6 lt56 lt69 a0 (f28 h) a1

theorem c427 : E m 0 5 7 → ¬ W m 160 1 5 → False :=
  fun a0 a1 => G2 160 0 5 7 lt57 lt79 a0 a1 rfl rfl

theorem c428 : E m 0 5 7 → ¬ W m 160 1 7 → False :=
  fun a0 a1 => G3 160 0 5 7 lt57 lt79 a0 a1 rfl

theorem c429 : E m 0 5 8 → W m 160 1 5 → False :=
  fun a0 a1 => G1 160 0 5 8 lt58 lt89 a0 a1 bitZero

theorem c430 : E m 0 6 7 → ¬ W m 160 1 7 → False :=
  fun a0 a1 => G4 160 0 6 7 lt67 lt79 a0 a1 rfl

theorem c431 : ¬ W m 160 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → ¬ E m 0 5 8 → False :=
  fun a0 a1 a2 a3 => b17 (t := 0) (drops (r := 160) (i := 5) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c432 : ¬ W m 160 1 7 → ¬ E m 0 7 8 → False :=
  fun a0 a1 => b0 (t := 0) (drops (r := 160) (i := 7) (b := 8) (by decide) (by decide) rfl a0) a1

theorem c433 : E m 1 5 6 → ¬ W m 160 2 6 → W m 160 1 5 → False :=
  fun a0 a1 a2 => G3 160 1 5 6 lt56 lt69 a0 a1 a2

theorem c434 : E m 1 5 7 → ¬ W m 160 2 5 → W m 160 1 5 → W m 160 1 7 → False :=
  fun a0 a1 a2 a3 => G2 160 1 5 7 lt57 lt79 a0 a1 a2 a3

theorem c435 : E m 1 6 7 → ¬ W m 160 2 7 → W m 160 1 7 → False :=
  fun a0 a1 a2 => G4 160 1 6 7 lt67 lt79 a0 a1 a2

theorem c436 : W m 160 1 5 → ¬ W m 160 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → ¬ E m 1 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b17 (t := 1) (drops (r := 160) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c437 : W m 160 1 7 → ¬ W m 160 2 7 → ¬ E m 1 7 8 → False :=
  fun a0 a1 a2 => b0 (t := 1) (drops (r := 160) (i := 7) (b := 8) (by decide) (by decide) a0 a1) a2

theorem c438 : E m 2 5 6 → ¬ W m 160 3 6 → W m 160 2 5 → False :=
  fun a0 a1 a2 => G3 160 2 5 6 lt56 lt69 a0 a1 a2

theorem c439 : E m 2 5 7 → ¬ W m 160 3 5 → W m 160 2 5 → W m 160 2 7 → False :=
  fun a0 a1 a2 a3 => G2 160 2 5 7 lt57 lt79 a0 a1 a2 a3

theorem c440 : E m 2 6 7 → ¬ W m 160 3 6 → W m 160 2 6 → W m 160 2 7 → False :=
  fun a0 a1 a2 a3 => G2 160 2 6 7 lt67 lt79 a0 a1 a2 a3

theorem c441 : W m 160 2 5 → ¬ W m 160 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → ¬ E m 2 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b17 (t := 2) (drops (r := 160) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c442 : E m 3 5 6 → W m 160 3 5 → False :=
  fun a0 a1 => G3 160 3 5 6 lt56 lt69 a0 (f29 h) a1

theorem c443 : E m 3 5 6 → W m 160 3 6 → False :=
  fun a0 a1 => G4 160 3 5 6 lt56 lt69 a0 (f29 h) a1

theorem c444 : W m 160 3 6 → ¬ E m 3 6 7 → ¬ E m 3 6 8 → False :=
  fun a0 a1 a2 => b12 (t := 3) (drops (r := 160) (i := 6) (b := 8) (by decide) (by decide) a0 (f29 h)) a1 a2

theorem c445 : E m 0 4 5 → W m 424 1 4 → False :=
  fun a0 a1 => G0 424 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c446 : E m 0 4 6 → W m 424 1 6 → False :=
  fun a0 a1 => G5 424 0 4 6 lt46 lt69 a0 a1 bitZero bitZero

theorem c447 : E m 0 5 6 → W m 424 1 5 → False :=
  fun a0 a1 => G1 424 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c448 : ¬ W m 424 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → False :=
  fun a0 a1 a2 a3 => b24 (t := 0) (drops (r := 424) (i := 3) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c449 : W m 424 1 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b23 (t := 0) (rises (r := 424) (i := 4) (b := 3) (by decide) (by decide) bitZero a0) a1

theorem c450 : W m 424 1 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 => b20 (t := 0) (rises (r := 424) (i := 6) (b := 3) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c451 : E m 1 3 4 → ¬ W m 424 2 4 → W m 424 1 3 → False :=
  fun a0 a1 a2 => G3 424 1 3 4 lt34 lt49 a0 a1 a2

theorem c452 : E m 1 4 5 → W m 424 2 4 → ¬ W m 424 1 5 → False :=
  fun a0 a1 a2 => G1 424 1 4 5 lt45 lt59 a0 a1 a2

theorem c453 : E m 1 4 5 → W m 424 2 5 → ¬ W m 424 1 4 → ¬ W m 424 1 5 → False :=
  fun a0 a1 a2 a3 => G5 424 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c454 : E m 1 4 6 → W m 424 2 6 → ¬ W m 424 1 4 → ¬ W m 424 1 6 → False :=
  fun a0 a1 a2 a3 => G5 424 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c455 : E m 1 5 6 → W m 424 2 5 → ¬ W m 424 1 6 → False :=
  fun a0 a1 a2 => G1 424 1 5 6 lt56 lt69 a0 a1 a2

theorem c456 : W m 424 1 3 → ¬ W m 424 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b24 (t := 1) (drops (r := 424) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c457 : ¬ W m 424 1 4 → W m 424 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b23 (t := 1) (rises (r := 424) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c458 : ¬ W m 424 1 6 → W m 424 2 6 → ¬ E m 1 3 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b20 (t := 1) (rises (r := 424) (i := 6) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c459 : E m 2 3 4 → W m 424 3 3 → ¬ W m 424 2 4 → False :=
  fun a0 a1 a2 => G1 424 2 3 4 lt34 lt49 a0 a1 a2

theorem c460 : E m 2 3 4 → ¬ W m 424 3 4 → W m 424 2 3 → False :=
  fun a0 a1 a2 => G3 424 2 3 4 lt34 lt49 a0 a1 a2

theorem c461 : E m 2 4 5 → W m 424 3 5 → ¬ W m 424 2 4 → ¬ W m 424 2 5 → False :=
  fun a0 a1 a2 a3 => G5 424 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c462 : E m 2 5 6 → W m 424 3 5 → ¬ W m 424 2 5 → False :=
  fun a0 a1 a2 => G0 424 2 5 6 lt56 lt69 a0 a1 a2

theorem c463 : E m 2 5 6 → W m 424 3 5 → ¬ W m 424 2 6 → False :=
  fun a0 a1 a2 => G1 424 2 5 6 lt56 lt69 a0 a1 a2

theorem c464 : W m 424 2 4 → ¬ W m 424 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b9 (t := 2) (drops (r := 424) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c465 : ¬ W m 424 2 6 → W m 424 3 6 → ¬ E m 2 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b20 (t := 2) (rises (r := 424) (i := 6) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c466 : E m 3 3 5 → ¬ W m 424 3 3 → ¬ W m 424 3 5 → False :=
  fun a0 a1 a2 => G5 424 3 3 5 lt35 lt59 a0 (f30 h) a1 a2

theorem c467 : E m 3 5 6 → ¬ W m 424 3 6 → False :=
  fun a0 a1 => G1 424 3 5 6 lt56 lt69 a0 (f30 h) a1

theorem c468 : W m 424 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b9 (t := 3) (drops (r := 424) (i := 4) (b := 6) (by decide) (by decide) a0 (f31 h)) a1 a2

theorem c469 : ¬ W m 424 3 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 => b22 (t := 3) (rises (r := 424) (i := 5) (b := 3) (by decide) (by decide) a0 (f30 h)) a1 a2

theorem c470 : E m 0 4 5 → ¬ W m 240 1 4 → False :=
  fun a0 a1 => G2 240 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c471 : E m 0 4 5 → ¬ W m 240 1 5 → False :=
  fun a0 a1 => G3 240 0 4 5 lt45 lt59 a0 a1 rfl

theorem c472 : E m 0 5 8 → W m 240 1 5 → False :=
  fun a0 a1 => G1 240 0 5 8 lt58 lt89 a0 a1 bitZero

theorem c473 : E m 0 6 7 → ¬ W m 240 1 6 → False :=
  fun a0 a1 => G2 240 0 6 7 lt67 lt79 a0 a1 rfl rfl

theorem c474 : E m 0 7 8 → W m 240 1 7 → False :=
  fun a0 a1 => G1 240 0 7 8 lt78 lt89 a0 a1 bitZero

theorem c475 : E m 1 5 6 → ¬ W m 240 2 5 → W m 240 1 5 → W m 240 1 6 → False :=
  fun a0 a1 a2 a3 => G2 240 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c476 : E m 1 5 7 → W m 240 2 5 → ¬ W m 240 1 5 → False :=
  fun a0 a1 a2 => G0 240 1 5 7 lt57 lt79 a0 a1 a2

theorem c477 : E m 1 5 7 → W m 240 2 5 → ¬ W m 240 1 7 → False :=
  fun a0 a1 a2 => G1 240 1 5 7 lt57 lt79 a0 a1 a2

theorem c478 : W m 240 1 4 → ¬ W m 240 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b25 (t := 1) (drops (r := 240) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c479 : ¬ W m 240 1 5 → W m 240 2 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b2 (t := 1) (rises (r := 240) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c480 : E m 2 4 5 → ¬ W m 240 3 4 → W m 240 2 4 → W m 240 2 5 → False :=
  fun a0 a1 a2 a3 => G2 240 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c481 : E m 2 5 7 → W m 240 3 5 → ¬ W m 240 2 5 → False :=
  fun a0 a1 a2 => G0 240 2 5 7 lt57 lt79 a0 a1 a2

theorem c482 : ¬ W m 240 2 5 → W m 240 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b2 (t := 2) (rises (r := 240) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c483 : W m 240 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → ¬ E m 3 4 7 → ¬ E m 3 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b25 (t := 3) (drops (r := 240) (i := 4) (b := 8) (by decide) (by decide) a0 (f32 h)) a1 a2 a3 a4

theorem c484 : ¬ W m 240 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b2 (t := 3) (rises (r := 240) (i := 5) (b := 4) (by decide) (by decide) a0 (f33 h)) a1

theorem c485 : E m 0 4 5 → ¬ W m 80 1 5 → False :=
  fun a0 a1 => G3 80 0 4 5 lt45 lt59 a0 a1 rfl

theorem c486 : E m 0 4 6 → ¬ W m 80 1 4 → False :=
  fun a0 a1 => G2 80 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c487 : E m 0 6 7 → ¬ W m 80 1 7 → False :=
  fun a0 a1 => G3 80 0 6 7 lt67 lt79 a0 a1 rfl

theorem c488 : E m 0 6 8 → W m 80 1 6 → False :=
  fun a0 a1 => G1 80 0 6 8 lt68 lt89 a0 a1 bitZero

theorem c489 : ¬ W m 80 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → ¬ E m 0 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b25 (t := 0) (drops (r := 80) (i := 4) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c490 : W m 80 1 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b2 (t := 0) (rises (r := 80) (i := 5) (b := 4) (by decide) (by decide) bitZero a0) a1

theorem c491 : ¬ W m 80 1 6 → ¬ E m 0 6 7 → ¬ E m 0 6 8 → False :=
  fun a0 a1 a2 => b12 (t := 0) (drops (r := 80) (i := 6) (b := 8) (by decide) (by decide) rfl a0) a1 a2

theorem c492 : W m 80 1 7 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 a3 => b15 (t := 0) (rises (r := 80) (i := 7) (b := 4) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c493 : E m 1 4 5 → ¬ W m 80 2 5 → W m 80 1 4 → False :=
  fun a0 a1 a2 => G3 80 1 4 5 lt45 lt59 a0 a1 a2

theorem c494 : E m 1 4 5 → ¬ W m 80 2 5 → W m 80 1 5 → False :=
  fun a0 a1 a2 => G4 80 1 4 5 lt45 lt59 a0 a1 a2

theorem c495 : E m 1 5 6 → W m 80 2 6 → ¬ W m 80 1 5 → ¬ W m 80 1 6 → False :=
  fun a0 a1 a2 a3 => G5 80 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c496 : E m 1 6 7 → ¬ W m 80 2 7 → W m 80 1 6 → False :=
  fun a0 a1 a2 => G3 80 1 6 7 lt67 lt79 a0 a1 a2

theorem c497 : E m 1 7 8 → W m 80 2 7 → ¬ W m 80 1 7 → False :=
  fun a0 a1 a2 => G0 80 1 7 8 lt78 lt89 a0 a1 a2

theorem c498 : W m 80 1 5 → ¬ W m 80 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → ¬ E m 1 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b17 (t := 1) (drops (r := 80) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c499 : W m 80 1 7 → ¬ W m 80 2 7 → ¬ E m 1 7 8 → False :=
  fun a0 a1 a2 => b0 (t := 1) (drops (r := 80) (i := 7) (b := 8) (by decide) (by decide) a0 a1) a2

theorem c500 : E m 2 5 7 → ¬ W m 80 3 5 → W m 80 2 5 → W m 80 2 7 → False :=
  fun a0 a1 a2 a3 => G2 80 2 5 7 lt57 lt79 a0 a1 a2 a3

theorem c501 : E m 2 6 7 → W m 80 3 7 → ¬ W m 80 2 6 → ¬ W m 80 2 7 → False :=
  fun a0 a1 a2 a3 => G5 80 2 6 7 lt67 lt79 a0 a1 a2 a3

theorem c502 : E m 3 5 6 → W m 80 3 5 → False :=
  fun a0 a1 => G3 80 3 5 6 lt56 lt69 a0 (f34 h) a1

theorem c503 : ¬ W m 80 3 7 → ¬ E m 3 4 7 → ¬ E m 3 5 7 → ¬ E m 3 6 7 → False :=
  fun a0 a1 a2 a3 => b15 (t := 3) (rises (r := 80) (i := 7) (b := 4) (by decide) (by decide) a0 (f35 h)) a1 a2 a3

theorem c504 : E m 0 2 3 → W m 466 1 3 → False :=
  fun a0 a1 => G5 466 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c505 : E m 0 2 5 → W m 466 1 5 → False :=
  fun a0 a1 => G5 466 0 2 5 lt25 lt59 a0 a1 bitZero bitZero

theorem c506 : E m 0 3 5 → W m 466 1 5 → False :=
  fun a0 a1 => G5 466 0 3 5 lt35 lt59 a0 a1 bitZero bitZero

theorem c507 : W m 466 1 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b26 (t := 0) (rises (r := 466) (i := 5) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c508 : E m 1 3 5 → W m 466 2 5 → ¬ W m 466 1 3 → ¬ W m 466 1 5 → False :=
  fun a0 a1 a2 a3 => G5 466 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c509 : ¬ W m 466 1 5 → W m 466 2 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b26 (t := 1) (rises (r := 466) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c510 : E m 2 4 5 → W m 466 3 4 → ¬ W m 466 2 5 → False :=
  fun a0 a1 a2 => G1 466 2 4 5 lt45 lt59 a0 a1 a2

theorem c511 : ¬ W m 466 2 5 → W m 466 3 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b26 (t := 2) (rises (r := 466) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c512 : E m 3 4 5 → ¬ W m 466 3 4 → False :=
  fun a0 a1 => G0 466 3 4 5 lt45 lt59 a0 (f36 h) a1

theorem c513 : E m 3 4 5 → ¬ W m 466 3 5 → False :=
  fun a0 a1 => G1 466 3 4 5 lt45 lt59 a0 (f36 h) a1

theorem c514 : E m 0 4 5 → ¬ W m 208 1 5 → False :=
  fun a0 a1 => G3 208 0 4 5 lt45 lt59 a0 a1 rfl

theorem c515 : E m 0 5 7 → W m 208 1 5 → False :=
  fun a0 a1 => G0 208 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c516 : E m 0 5 8 → W m 208 1 8 → False :=
  fun a0 a1 => G5 208 0 5 8 lt58 lt89 a0 a1 bitZero bitZero

theorem c517 : E m 0 6 7 → ¬ W m 208 1 6 → False :=
  fun a0 a1 => G2 208 0 6 7 lt67 lt79 a0 a1 rfl rfl

theorem c518 : E m 0 6 8 → W m 208 1 6 → False :=
  fun a0 a1 => G1 208 0 6 8 lt68 lt89 a0 a1 bitZero

theorem c519 : ¬ W m 208 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → ¬ E m 0 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b25 (t := 0) (drops (r := 208) (i := 4) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c520 : W m 208 1 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b2 (t := 0) (rises (r := 208) (i := 5) (b := 4) (by decide) (by decide) bitZero a0) a1

theorem c521 : ¬ W m 208 1 7 → ¬ E m 0 7 8 → False :=
  fun a0 a1 => b0 (t := 0) (drops (r := 208) (i := 7) (b := 8) (by decide) (by decide) rfl a0) a1

theorem c522 : W m 208 1 8 → ¬ E m 0 4 8 → ¬ E m 0 5 8 → ¬ E m 0 6 8 → ¬ E m 0 7 8 → False :=
  fun a0 a1 a2 a3 a4 => b27 (t := 0) (rises (r := 208) (i := 8) (b := 4) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c523 : E m 1 4 7 → ¬ W m 208 2 4 → W m 208 1 4 → W m 208 1 7 → False :=
  fun a0 a1 a2 a3 => G2 208 1 4 7 lt47 lt79 a0 a1 a2 a3

theorem c524 : E m 1 5 6 → ¬ W m 208 2 5 → W m 208 1 5 → W m 208 1 6 → False :=
  fun a0 a1 a2 a3 => G2 208 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c525 : E m 1 5 6 → ¬ W m 208 2 6 → W m 208 1 6 → False :=
  fun a0 a1 a2 => G4 208 1 5 6 lt56 lt69 a0 a1 a2

theorem c526 : E m 1 5 6 → W m 208 2 6 → ¬ W m 208 1 5 → ¬ W m 208 1 6 → False :=
  fun a0 a1 a2 a3 => G5 208 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c527 : E m 1 6 8 → W m 208 2 6 → ¬ W m 208 1 8 → False :=
  fun a0 a1 a2 => G1 208 1 6 8 lt68 lt89 a0 a1 a2

theorem c528 : E m 1 7 8 → W m 208 2 7 → ¬ W m 208 1 8 → False :=
  fun a0 a1 a2 => G1 208 1 7 8 lt78 lt89 a0 a1 a2

theorem c529 : ¬ W m 208 1 5 → W m 208 2 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b2 (t := 1) (rises (r := 208) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c530 : ¬ W m 208 1 8 → W m 208 2 8 → ¬ E m 1 4 8 → ¬ E m 1 5 8 → ¬ E m 1 6 8 → ¬ E m 1 7 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b27 (t := 1) (rises (r := 208) (i := 8) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c531 : E m 2 4 6 → ¬ W m 208 3 4 → W m 208 2 4 → W m 208 2 6 → False :=
  fun a0 a1 a2 a3 => G2 208 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c532 : E m 2 5 6 → W m 208 3 6 → ¬ W m 208 2 5 → ¬ W m 208 2 6 → False :=
  fun a0 a1 a2 a3 => G5 208 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c533 : E m 2 7 8 → W m 208 3 7 → ¬ W m 208 2 8 → False :=
  fun a0 a1 a2 => G1 208 2 7 8 lt78 lt89 a0 a1 a2

theorem c534 : W m 208 2 5 → ¬ W m 208 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → ¬ E m 2 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b17 (t := 2) (drops (r := 208) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c535 : ¬ W m 208 2 6 → W m 208 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 => b10 (t := 2) (rises (r := 208) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c536 : ¬ W m 208 2 7 → W m 208 3 7 → ¬ E m 2 4 7 → ¬ E m 2 5 7 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 a3 a4 => b15 (t := 2) (rises (r := 208) (i := 7) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c537 : E m 3 4 5 → W m 208 3 4 → False :=
  fun a0 a1 => G3 208 3 4 5 lt45 lt59 a0 (f37 h) a1

theorem c538 : E m 3 4 5 → W m 208 3 5 → False :=
  fun a0 a1 => G4 208 3 4 5 lt45 lt59 a0 (f37 h) a1

theorem c539 : E m 3 6 7 → ¬ W m 208 3 6 → False :=
  fun a0 a1 => G0 208 3 6 7 lt67 lt79 a0 (f38 h) a1

theorem c540 : E m 3 6 7 → ¬ W m 208 3 7 → False :=
  fun a0 a1 => G1 208 3 6 7 lt67 lt79 a0 (f38 h) a1

theorem c541 : ¬ W m 208 3 6 → ¬ E m 3 4 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 a2 => b10 (t := 3) (rises (r := 208) (i := 6) (b := 4) (by decide) (by decide) a0 (f38 h)) a1 a2

theorem c542 : E m 0 4 5 → ¬ W m 16 1 5 → False :=
  fun a0 a1 => G3 16 0 4 5 lt45 lt59 a0 a1 rfl

theorem c543 : E m 0 4 6 → ¬ W m 16 1 6 → False :=
  fun a0 a1 => G3 16 0 4 6 lt46 lt69 a0 a1 rfl

theorem c544 : ¬ W m 16 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → ¬ E m 0 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b25 (t := 0) (drops (r := 16) (i := 4) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c545 : E m 1 4 5 → ¬ W m 16 2 5 → W m 16 1 4 → False :=
  fun a0 a1 a2 => G3 16 1 4 5 lt45 lt59 a0 a1 a2

theorem c546 : E m 1 4 5 → ¬ W m 16 2 5 → W m 16 1 5 → False :=
  fun a0 a1 a2 => G4 16 1 4 5 lt45 lt59 a0 a1 a2

theorem c547 : E m 1 5 6 → ¬ W m 16 2 6 → W m 16 1 5 → False :=
  fun a0 a1 a2 => G3 16 1 5 6 lt56 lt69 a0 a1 a2

theorem c548 : W m 16 1 5 → ¬ W m 16 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → ¬ E m 1 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b17 (t := 1) (drops (r := 16) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c549 : W m 16 1 6 → ¬ W m 16 2 6 → ¬ E m 1 6 7 → ¬ E m 1 6 8 → False :=
  fun a0 a1 a2 a3 => b12 (t := 1) (drops (r := 16) (i := 6) (b := 8) (by decide) (by decide) a0 a1) a2 a3

theorem c550 : E m 2 5 6 → ¬ W m 16 3 6 → W m 16 2 5 → False :=
  fun a0 a1 a2 => G3 16 2 5 6 lt56 lt69 a0 a1 a2

theorem c551 : E m 2 5 6 → ¬ W m 16 3 6 → W m 16 2 6 → False :=
  fun a0 a1 a2 => G4 16 2 5 6 lt56 lt69 a0 a1 a2

theorem c552 : E m 2 5 7 → ¬ W m 16 3 7 → W m 16 2 5 → False :=
  fun a0 a1 a2 => G3 16 2 5 7 lt57 lt79 a0 a1 a2

theorem c553 : E m 3 6 7 → W m 16 3 6 → False :=
  fun a0 a1 => G3 16 3 6 7 lt67 lt79 a0 (f39 h) a1

theorem c554 : E m 3 6 7 → W m 16 3 7 → False :=
  fun a0 a1 => G4 16 3 6 7 lt67 lt79 a0 (f39 h) a1

theorem c555 : E m 0 4 5 → ¬ W m 176 1 5 → False :=
  fun a0 a1 => G3 176 0 4 5 lt45 lt59 a0 a1 rfl

theorem c556 : E m 0 4 6 → ¬ W m 176 1 6 → False :=
  fun a0 a1 => G3 176 0 4 6 lt46 lt69 a0 a1 rfl

theorem c557 : E m 0 5 6 → ¬ W m 176 1 6 → False :=
  fun a0 a1 => G3 176 0 5 6 lt56 lt69 a0 a1 rfl

theorem c558 : E m 0 5 7 → ¬ W m 176 1 5 → False :=
  fun a0 a1 => G2 176 0 5 7 lt57 lt79 a0 a1 rfl rfl

theorem c559 : E m 0 5 7 → ¬ W m 176 1 7 → False :=
  fun a0 a1 => G3 176 0 5 7 lt57 lt79 a0 a1 rfl

theorem c560 : E m 0 5 8 → W m 176 1 5 → False :=
  fun a0 a1 => G1 176 0 5 8 lt58 lt89 a0 a1 bitZero

theorem c561 : E m 0 6 7 → W m 176 1 6 → False :=
  fun a0 a1 => G0 176 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c562 : ¬ W m 176 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → ¬ E m 0 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b25 (t := 0) (drops (r := 176) (i := 4) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c563 : ¬ W m 176 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → ¬ E m 0 5 8 → False :=
  fun a0 a1 a2 a3 => b17 (t := 0) (drops (r := 176) (i := 5) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c564 : W m 176 1 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 => b10 (t := 0) (rises (r := 176) (i := 6) (b := 4) (by decide) (by decide) bitZero a0) a1 a2

theorem c565 : W m 176 1 8 → ¬ E m 0 4 8 → ¬ E m 0 5 8 → ¬ E m 0 6 8 → ¬ E m 0 7 8 → False :=
  fun a0 a1 a2 a3 a4 => b27 (t := 0) (rises (r := 176) (i := 8) (b := 4) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c566 : E m 1 4 5 → ¬ W m 176 2 5 → W m 176 1 5 → False :=
  fun a0 a1 a2 => G4 176 1 4 5 lt45 lt59 a0 a1 a2

theorem c567 : E m 1 4 6 → ¬ W m 176 2 6 → W m 176 1 4 → False :=
  fun a0 a1 a2 => G3 176 1 4 6 lt46 lt69 a0 a1 a2

theorem c568 : E m 1 4 7 → ¬ W m 176 2 4 → W m 176 1 4 → W m 176 1 7 → False :=
  fun a0 a1 a2 a3 => G2 176 1 4 7 lt47 lt79 a0 a1 a2 a3

theorem c569 : E m 1 5 6 → ¬ W m 176 2 5 → W m 176 1 5 → W m 176 1 6 → False :=
  fun a0 a1 a2 a3 => G2 176 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c570 : E m 1 5 6 → ¬ W m 176 2 6 → W m 176 1 5 → False :=
  fun a0 a1 a2 => G3 176 1 5 6 lt56 lt69 a0 a1 a2

theorem c571 : E m 1 5 6 → W m 176 2 6 → ¬ W m 176 1 5 → ¬ W m 176 1 6 → False :=
  fun a0 a1 a2 a3 => G5 176 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c572 : E m 1 5 8 → W m 176 2 5 → ¬ W m 176 1 8 → False :=
  fun a0 a1 a2 => G1 176 1 5 8 lt58 lt89 a0 a1 a2

theorem c573 : E m 1 6 7 → W m 176 2 6 → ¬ W m 176 1 6 → False :=
  fun a0 a1 a2 => G0 176 1 6 7 lt67 lt79 a0 a1 a2

theorem c574 : E m 1 6 7 → ¬ W m 176 2 6 → W m 176 1 6 → W m 176 1 7 → False :=
  fun a0 a1 a2 a3 => G2 176 1 6 7 lt67 lt79 a0 a1 a2 a3

theorem c575 : W m 176 1 5 → ¬ W m 176 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → ¬ E m 1 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b17 (t := 1) (drops (r := 176) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c576 : W m 176 1 6 → ¬ W m 176 2 6 → ¬ E m 1 6 7 → ¬ E m 1 6 8 → False :=
  fun a0 a1 a2 a3 => b12 (t := 1) (drops (r := 176) (i := 6) (b := 8) (by decide) (by decide) a0 a1) a2 a3

theorem c577 : ¬ W m 176 1 6 → W m 176 2 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 => b10 (t := 1) (rises (r := 176) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c578 : E m 2 4 6 → ¬ W m 176 3 4 → W m 176 2 4 → W m 176 2 6 → False :=
  fun a0 a1 a2 a3 => G2 176 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c579 : E m 2 5 6 → ¬ W m 176 3 5 → W m 176 2 5 → W m 176 2 6 → False :=
  fun a0 a1 a2 a3 => G2 176 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c580 : E m 2 5 6 → W m 176 3 6 → ¬ W m 176 2 5 → ¬ W m 176 2 6 → False :=
  fun a0 a1 a2 a3 => G5 176 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c581 : W m 176 2 5 → ¬ W m 176 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → ¬ E m 2 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b17 (t := 2) (drops (r := 176) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c582 : E m 3 4 5 → W m 176 3 4 → False :=
  fun a0 a1 => G3 176 3 4 5 lt45 lt59 a0 (f40 h) a1

theorem c583 : E m 3 4 5 → W m 176 3 5 → False :=
  fun a0 a1 => G4 176 3 4 5 lt45 lt59 a0 (f40 h) a1

theorem c584 : W m 176 3 5 → ¬ E m 3 5 6 → ¬ E m 3 5 7 → ¬ E m 3 5 8 → False :=
  fun a0 a1 a2 a3 => b17 (t := 3) (drops (r := 176) (i := 5) (b := 8) (by decide) (by decide) a0 (f40 h)) a1 a2 a3

theorem c585 : ¬ W m 176 3 6 → ¬ E m 3 4 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 a2 => b10 (t := 3) (rises (r := 176) (i := 6) (b := 4) (by decide) (by decide) a0 (f41 h)) a1 a2

theorem c586 : E m 0 3 5 → W m 471 1 5 → False :=
  fun a0 a1 => G5 471 0 3 5 lt35 lt59 a0 a1 bitZero bitZero

theorem c587 : E m 0 4 5 → W m 471 1 4 → False :=
  fun a0 a1 => G1 471 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c588 : W m 471 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b28 (t := 0) (rises (r := 471) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c589 : W m 471 1 5 → ¬ E m 0 0 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b29 (t := 0) (rises (r := 471) (i := 5) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c590 : E m 1 3 4 → W m 471 2 4 → ¬ W m 471 1 3 → ¬ W m 471 1 4 → False :=
  fun a0 a1 a2 a3 => G5 471 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c591 : ¬ W m 471 1 4 → W m 471 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b30 (t := 1) (rises (r := 471) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c592 : ¬ W m 471 1 5 → W m 471 2 5 → ¬ E m 1 0 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b29 (t := 1) (rises (r := 471) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c593 : E m 2 4 5 → W m 471 3 4 → ¬ W m 471 2 4 → False :=
  fun a0 a1 a2 => G0 471 2 4 5 lt45 lt59 a0 a1 a2

theorem c594 : E m 2 4 5 → W m 471 3 4 → ¬ W m 471 2 5 → False :=
  fun a0 a1 a2 => G1 471 2 4 5 lt45 lt59 a0 a1 a2

theorem c595 : E m 3 2 4 → ¬ W m 471 3 4 → False :=
  fun a0 a1 => G1 471 3 2 4 lt24 lt49 a0 (f42 h) a1

theorem c596 : E m 3 3 4 → ¬ W m 471 3 4 → False :=
  fun a0 a1 => G1 471 3 3 4 lt34 lt49 a0 (f43 h) a1

theorem c597 : E m 0 2 5 → W m 467 1 5 → False :=
  fun a0 a1 => G5 467 0 2 5 lt25 lt59 a0 a1 bitZero bitZero

theorem c598 : ¬ W m 467 1 5 → W m 467 2 5 → ¬ E m 1 0 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b29 (t := 1) (rises (r := 467) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c599 : E m 2 4 5 → W m 467 3 4 → ¬ W m 467 2 5 → False :=
  fun a0 a1 a2 => G1 467 2 4 5 lt45 lt59 a0 a1 a2

theorem c600 : E m 3 3 4 → ¬ W m 467 3 4 → False :=
  fun a0 a1 => G1 467 3 3 4 lt34 lt49 a0 (f44 h) a1

theorem c601 : E m 0 4 6 → ¬ W m 248 1 6 → False :=
  fun a0 a1 => G3 248 0 4 6 lt46 lt69 a0 a1 rfl

theorem c602 : E m 0 5 8 → W m 248 1 5 → False :=
  fun a0 a1 => G1 248 0 5 8 lt58 lt89 a0 a1 bitZero

theorem c603 : E m 0 6 7 → ¬ W m 248 1 6 → False :=
  fun a0 a1 => G2 248 0 6 7 lt67 lt79 a0 a1 rfl rfl

theorem c604 : E m 0 6 8 → W m 248 1 6 → False :=
  fun a0 a1 => G1 248 0 6 8 lt68 lt89 a0 a1 bitZero

theorem c605 : E m 0 7 8 → W m 248 1 7 → False :=
  fun a0 a1 => G1 248 0 7 8 lt78 lt89 a0 a1 bitZero

theorem c606 : ¬ W m 248 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → ¬ E m 0 5 8 → False :=
  fun a0 a1 a2 a3 => b17 (t := 0) (drops (r := 248) (i := 5) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c607 : ¬ W m 248 1 6 → ¬ E m 0 6 7 → ¬ E m 0 6 8 → False :=
  fun a0 a1 a2 => b12 (t := 0) (drops (r := 248) (i := 6) (b := 8) (by decide) (by decide) rfl a0) a1 a2

theorem c608 : E m 1 4 5 → W m 248 2 4 → ¬ W m 248 1 5 → False :=
  fun a0 a1 a2 => G1 248 1 4 5 lt45 lt59 a0 a1 a2

theorem c609 : E m 1 5 6 → W m 248 2 5 → ¬ W m 248 1 6 → False :=
  fun a0 a1 a2 => G1 248 1 5 6 lt56 lt69 a0 a1 a2

theorem c610 : E m 1 5 6 → ¬ W m 248 2 5 → W m 248 1 5 → W m 248 1 6 → False :=
  fun a0 a1 a2 a3 => G2 248 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c611 : E m 1 6 7 → W m 248 2 6 → ¬ W m 248 1 6 → False :=
  fun a0 a1 a2 => G0 248 1 6 7 lt67 lt79 a0 a1 a2

theorem c612 : E m 1 6 7 → W m 248 2 6 → ¬ W m 248 1 7 → False :=
  fun a0 a1 a2 => G1 248 1 6 7 lt67 lt79 a0 a1 a2

theorem c613 : ¬ W m 248 1 5 → W m 248 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 => b22 (t := 1) (rises (r := 248) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c614 : E m 2 4 5 → W m 248 3 4 → ¬ W m 248 2 5 → False :=
  fun a0 a1 a2 => G1 248 2 4 5 lt45 lt59 a0 a1 a2

theorem c615 : E m 2 4 7 → W m 248 3 4 → ¬ W m 248 2 4 → False :=
  fun a0 a1 a2 => G0 248 2 4 7 lt47 lt79 a0 a1 a2

theorem c616 : E m 2 5 6 → W m 248 3 5 → ¬ W m 248 2 6 → False :=
  fun a0 a1 a2 => G1 248 2 5 6 lt56 lt69 a0 a1 a2

theorem c617 : E m 2 5 7 → W m 248 3 5 → ¬ W m 248 2 5 → False :=
  fun a0 a1 a2 => G0 248 2 5 7 lt57 lt79 a0 a1 a2

theorem c618 : ¬ W m 248 2 5 → W m 248 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b22 (t := 2) (rises (r := 248) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c619 : E m 3 4 5 → ¬ W m 248 3 4 → False :=
  fun a0 a1 => G0 248 3 4 5 lt45 lt59 a0 (f45 h) a1

theorem c620 : E m 3 4 5 → ¬ W m 248 3 5 → False :=
  fun a0 a1 => G1 248 3 4 5 lt45 lt59 a0 (f45 h) a1

theorem c621 : E m 3 4 6 → ¬ W m 248 3 4 → False :=
  fun a0 a1 => G0 248 3 4 6 lt46 lt69 a0 (f45 h) a1

theorem c622 : E m 3 4 7 → ¬ W m 248 3 4 → False :=
  fun a0 a1 => G0 248 3 4 7 lt47 lt79 a0 (f45 h) a1

theorem c623 : ¬ W m 248 3 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b23 (t := 3) (rises (r := 248) (i := 4) (b := 3) (by decide) (by decide) a0 (f45 h)) a1

theorem c624 : E m 0 5 7 → W m 372 1 5 → False :=
  fun a0 a1 => G1 372 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c625 : E m 0 6 7 → W m 372 1 6 → False :=
  fun a0 a1 => G1 372 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c626 : E m 1 5 6 → W m 372 2 5 → ¬ W m 372 1 5 → False :=
  fun a0 a1 a2 => G0 372 1 5 6 lt56 lt69 a0 a1 a2

theorem c627 : E m 1 5 6 → W m 372 2 5 → ¬ W m 372 1 6 → False :=
  fun a0 a1 a2 => G1 372 1 5 6 lt56 lt69 a0 a1 a2

theorem c628 : E m 1 6 7 → W m 372 2 6 → ¬ W m 372 1 6 → False :=
  fun a0 a1 a2 => G0 372 1 6 7 lt67 lt79 a0 a1 a2

theorem c629 : ¬ W m 372 1 5 → W m 372 2 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b19 (t := 1) (rises (r := 372) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c630 : E m 2 4 5 → W m 372 3 4 → ¬ W m 372 2 5 → False :=
  fun a0 a1 a2 => G1 372 2 4 5 lt45 lt59 a0 a1 a2

theorem c631 : E m 2 5 6 → W m 372 3 5 → ¬ W m 372 2 5 → False :=
  fun a0 a1 a2 => G0 372 2 5 6 lt56 lt69 a0 a1 a2

theorem c632 : E m 2 5 6 → W m 372 3 5 → ¬ W m 372 2 6 → False :=
  fun a0 a1 a2 => G1 372 2 5 6 lt56 lt69 a0 a1 a2

theorem c633 : E m 2 5 7 → W m 372 3 5 → ¬ W m 372 2 5 → False :=
  fun a0 a1 a2 => G0 372 2 5 7 lt57 lt79 a0 a1 a2

theorem c634 : E m 3 4 5 → ¬ W m 372 3 5 → False :=
  fun a0 a1 => G1 372 3 4 5 lt45 lt59 a0 (f46 h) a1

theorem c635 : ¬ W m 372 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b31 (t := 3) (rises (r := 372) (i := 4) (b := 2) (by decide) (by decide) a0 (f46 h)) a1 a2

theorem c636 : E m 0 4 7 → W m 340 1 4 → False :=
  fun a0 a1 => G1 340 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c637 : E m 0 5 6 → W m 340 1 5 → False :=
  fun a0 a1 => G0 340 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c638 : E m 0 5 7 → W m 340 1 7 → False :=
  fun a0 a1 => G5 340 0 5 7 lt57 lt79 a0 a1 bitZero bitZero

theorem c639 : W m 340 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 => b19 (t := 0) (rises (r := 340) (i := 5) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c640 : W m 340 1 7 → ¬ E m 0 2 7 → ¬ E m 0 3 7 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b32 (t := 0) (rises (r := 340) (i := 7) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c641 : E m 1 4 5 → W m 340 2 5 → ¬ W m 340 1 4 → ¬ W m 340 1 5 → False :=
  fun a0 a1 a2 a3 => G5 340 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c642 : E m 1 5 7 → W m 340 2 7 → ¬ W m 340 1 5 → ¬ W m 340 1 7 → False :=
  fun a0 a1 a2 a3 => G5 340 1 5 7 lt57 lt79 a0 a1 a2 a3

theorem c643 : E m 1 6 7 → W m 340 2 6 → ¬ W m 340 1 7 → False :=
  fun a0 a1 a2 => G1 340 1 6 7 lt67 lt79 a0 a1 a2

theorem c644 : E m 2 5 6 → W m 340 3 5 → ¬ W m 340 2 6 → False :=
  fun a0 a1 a2 => G1 340 2 5 6 lt56 lt69 a0 a1 a2

theorem c645 : E m 2 6 7 → W m 340 3 6 → ¬ W m 340 2 7 → False :=
  fun a0 a1 a2 => G1 340 2 6 7 lt67 lt79 a0 a1 a2

theorem c646 : ¬ W m 340 2 5 → W m 340 3 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b19 (t := 2) (rises (r := 340) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c647 : E m 3 5 6 → ¬ W m 340 3 5 → False :=
  fun a0 a1 => G0 340 3 5 6 lt56 lt69 a0 (f47 h) a1

theorem c648 : E m 3 5 6 → ¬ W m 340 3 6 → False :=
  fun a0 a1 => G1 340 3 5 6 lt56 lt69 a0 (f47 h) a1

theorem c649 : E m 3 5 7 → ¬ W m 340 3 5 → False :=
  fun a0 a1 => G0 340 3 5 7 lt57 lt79 a0 (f47 h) a1

theorem c650 : E m 0 2 5 → W m 451 1 5 → False :=
  fun a0 a1 => G5 451 0 2 5 lt25 lt59 a0 a1 bitZero bitZero

theorem c651 : E m 0 3 4 → W m 451 1 4 → False :=
  fun a0 a1 => G5 451 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c652 : E m 0 3 5 → W m 451 1 5 → False :=
  fun a0 a1 => G5 451 0 3 5 lt35 lt59 a0 a1 bitZero bitZero

theorem c653 : E m 0 4 5 → W m 451 1 5 → False :=
  fun a0 a1 => G5 451 0 4 5 lt45 lt59 a0 a1 bitZero bitZero

theorem c654 : W m 451 1 5 → ¬ E m 0 0 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b29 (t := 0) (rises (r := 451) (i := 5) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c655 : E m 1 4 5 → W m 451 2 5 → ¬ W m 451 1 4 → ¬ W m 451 1 5 → False :=
  fun a0 a1 a2 a3 => G5 451 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c656 : ¬ W m 451 1 4 → W m 451 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b30 (t := 1) (rises (r := 451) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c657 : ¬ W m 451 1 5 → W m 451 2 5 → ¬ E m 1 0 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b29 (t := 1) (rises (r := 451) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c658 : E m 2 4 5 → W m 451 3 4 → ¬ W m 451 2 5 → False :=
  fun a0 a1 a2 => G1 451 2 4 5 lt45 lt59 a0 a1 a2

theorem c659 : ¬ W m 451 2 4 → W m 451 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b30 (t := 2) (rises (r := 451) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c660 : ¬ W m 451 2 5 → W m 451 3 5 → ¬ E m 2 0 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b29 (t := 2) (rises (r := 451) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c661 : E m 3 4 5 → ¬ W m 451 3 4 → False :=
  fun a0 a1 => G0 451 3 4 5 lt45 lt59 a0 (f48 h) a1

theorem c662 : E m 3 4 5 → ¬ W m 451 3 5 → False :=
  fun a0 a1 => G1 451 3 4 5 lt45 lt59 a0 (f48 h) a1

theorem c663 : ¬ W m 451 3 5 → ¬ E m 3 0 5 → ¬ E m 3 1 5 → ¬ E m 3 2 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b29 (t := 3) (rises (r := 451) (i := 5) (b := 0) (by decide) (by decide) a0 (f49 h)) a1 a2 a3 a4 a5

theorem c664 : E m 0 3 6 → ¬ W m 168 1 6 → False :=
  fun a0 a1 => G3 168 0 3 6 lt36 lt69 a0 a1 rfl

theorem c665 : E m 0 5 6 → W m 168 1 5 → False :=
  fun a0 a1 => G1 168 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c666 : E m 0 5 7 → ¬ W m 168 1 5 → False :=
  fun a0 a1 => G2 168 0 5 7 lt57 lt79 a0 a1 rfl rfl

theorem c667 : E m 0 5 7 → ¬ W m 168 1 7 → False :=
  fun a0 a1 => G3 168 0 5 7 lt57 lt79 a0 a1 rfl

theorem c668 : E m 0 5 8 → W m 168 1 5 → False :=
  fun a0 a1 => G1 168 0 5 8 lt58 lt89 a0 a1 bitZero

theorem c669 : E m 0 6 7 → W m 168 1 6 → False :=
  fun a0 a1 => G0 168 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c670 : E m 0 7 8 → W m 168 1 7 → False :=
  fun a0 a1 => G1 168 0 7 8 lt78 lt89 a0 a1 bitZero

theorem c671 : W m 168 1 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b23 (t := 0) (rises (r := 168) (i := 4) (b := 3) (by decide) (by decide) bitZero a0) a1

theorem c672 : E m 1 4 5 → ¬ W m 168 2 5 → W m 168 1 5 → False :=
  fun a0 a1 a2 => G4 168 1 4 5 lt45 lt59 a0 a1 a2

theorem c673 : E m 1 4 5 → W m 168 2 5 → ¬ W m 168 1 4 → ¬ W m 168 1 5 → False :=
  fun a0 a1 a2 a3 => G5 168 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c674 : E m 1 4 6 → W m 168 2 4 → ¬ W m 168 1 4 → False :=
  fun a0 a1 a2 => G0 168 1 4 6 lt46 lt69 a0 a1 a2

theorem c675 : E m 1 5 7 → W m 168 2 7 → ¬ W m 168 1 5 → ¬ W m 168 1 7 → False :=
  fun a0 a1 a2 a3 => G5 168 1 5 7 lt57 lt79 a0 a1 a2 a3

theorem c676 : E m 1 6 7 → ¬ W m 168 2 6 → W m 168 1 6 → W m 168 1 7 → False :=
  fun a0 a1 a2 a3 => G2 168 1 6 7 lt67 lt79 a0 a1 a2 a3

theorem c677 : E m 1 6 8 → W m 168 2 6 → ¬ W m 168 1 6 → False :=
  fun a0 a1 a2 => G0 168 1 6 8 lt68 lt89 a0 a1 a2

theorem c678 : E m 2 4 7 → W m 168 3 7 → ¬ W m 168 2 4 → ¬ W m 168 2 7 → False :=
  fun a0 a1 a2 a3 => G5 168 2 4 7 lt47 lt79 a0 a1 a2 a3

theorem c679 : E m 2 5 6 → ¬ W m 168 3 5 → W m 168 2 5 → W m 168 2 6 → False :=
  fun a0 a1 a2 a3 => G2 168 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c680 : E m 2 5 6 → W m 168 3 6 → ¬ W m 168 2 5 → ¬ W m 168 2 6 → False :=
  fun a0 a1 a2 a3 => G5 168 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c681 : E m 3 4 5 → W m 168 3 5 → False :=
  fun a0 a1 => G4 168 3 4 5 lt45 lt59 a0 (f50 h) a1

theorem c682 : E m 3 6 7 → ¬ W m 168 3 6 → False :=
  fun a0 a1 => G0 168 3 6 7 lt67 lt79 a0 (f51 h) a1

theorem c683 : E m 3 6 7 → ¬ W m 168 3 7 → False :=
  fun a0 a1 => G1 168 3 6 7 lt67 lt79 a0 (f51 h) a1

theorem c684 : E m 0 4 5 → ¬ W m 354 1 5 → False :=
  fun a0 a1 => G4 354 0 4 5 lt45 lt59 a0 a1 rfl

theorem c685 : E m 0 4 6 → W m 354 1 4 → False :=
  fun a0 a1 => G0 354 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c686 : E m 0 4 7 → W m 354 1 7 → False :=
  fun a0 a1 => G5 354 0 4 7 lt47 lt79 a0 a1 bitZero bitZero

theorem c687 : E m 0 5 6 → ¬ W m 354 1 5 → False :=
  fun a0 a1 => G2 354 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c688 : E m 0 5 7 → W m 354 1 5 → False :=
  fun a0 a1 => G1 354 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c689 : E m 0 5 7 → ¬ W m 354 1 7 → False :=
  fun a0 a1 => G3 354 0 5 7 lt57 lt79 a0 a1 rfl

theorem c690 : E m 0 6 7 → ¬ W m 354 1 7 → False :=
  fun a0 a1 => G3 354 0 6 7 lt67 lt79 a0 a1 rfl

theorem c691 : ¬ W m 354 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b7 (t := 0) (drops (r := 354) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c692 : ¬ W m 354 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b5 (t := 0) (drops (r := 354) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c693 : E m 1 4 5 → W m 354 2 5 → ¬ W m 354 1 4 → ¬ W m 354 1 5 → False :=
  fun a0 a1 a2 a3 => G5 354 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c694 : E m 1 5 6 → ¬ W m 354 2 5 → W m 354 1 5 → W m 354 1 6 → False :=
  fun a0 a1 a2 a3 => G2 354 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c695 : E m 1 5 6 → ¬ W m 354 2 6 → W m 354 1 5 → False :=
  fun a0 a1 a2 => G3 354 1 5 6 lt56 lt69 a0 a1 a2

theorem c696 : E m 1 5 7 → ¬ W m 354 2 7 → W m 354 1 5 → False :=
  fun a0 a1 a2 => G3 354 1 5 7 lt57 lt79 a0 a1 a2

theorem c697 : E m 1 6 7 → W m 354 2 6 → ¬ W m 354 1 7 → False :=
  fun a0 a1 a2 => G1 354 1 6 7 lt67 lt79 a0 a1 a2

theorem c698 : W m 354 1 7 → ¬ W m 354 2 7 → False :=
  fun a0 a1 => b33 (t := 1) (drops (r := 354) (i := 7) (b := 7) (by decide) (by decide) a0 a1)

theorem c699 : ¬ W m 354 1 7 → W m 354 2 7 → ¬ E m 1 1 7 → ¬ E m 1 2 7 → ¬ E m 1 3 7 → ¬ E m 1 4 7 → ¬ E m 1 5 7 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b34 (t := 1) (rises (r := 354) (i := 7) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c700 : E m 2 5 7 → W m 354 3 5 → ¬ W m 354 2 7 → False :=
  fun a0 a1 a2 => G1 354 2 5 7 lt57 lt79 a0 a1 a2

theorem c701 : E m 2 6 7 → W m 354 3 6 → ¬ W m 354 2 7 → False :=
  fun a0 a1 a2 => G1 354 2 6 7 lt67 lt79 a0 a1 a2

theorem c702 : W m 354 2 5 → ¬ W m 354 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → False :=
  fun a0 a1 a2 a3 => b7 (t := 2) (drops (r := 354) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c703 : ¬ W m 354 2 5 → W m 354 3 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b26 (t := 2) (rises (r := 354) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c704 : E m 3 5 6 → ¬ W m 354 3 5 → False :=
  fun a0 a1 => G0 354 3 5 6 lt56 lt69 a0 (f52 h) a1

theorem c705 : E m 3 5 6 → ¬ W m 354 3 6 → False :=
  fun a0 a1 => G1 354 3 5 6 lt56 lt69 a0 (f52 h) a1

theorem c706 : E m 0 4 6 → E m 1 4 5 → ¬ W m 368 2 4 → W m 354 2 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c30 h a0 ·)
    have u1 := yes (c269 h a0 ·)
    have u2 := (c685 h a0 ·)
    have u3 := (c276 h a1 a2 u1 ·)
    have u4 := yes (c693 h a1 a3 u2 ·)
    have u5 := yes (c272 h u3 u0 ·)
    exact c688 h u5 u4

theorem c707 : E m 0 5 6 → ¬ E m 1 5 7 → ¬ W m 96 2 5 → ¬ E m 1 4 5 → W m 440 2 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c351 h a0 ·)
    have u1 := yes (c410 h a0 ·)
    have u2 := yes (c363 h u0 a4 · a3)
    have u3 := (c358 h · a4 u0)
    have u4 := yes (c419 h u1 a2 u3 a1 ·)
    exact c72 h u2 u4

theorem c708 : E m 1 5 6 → ¬ E m 0 4 5 → ¬ E m 1 4 5 → W m 466 2 5 → W m 468 2 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c64 h · a0)
    have u1 := (c67 h · a0)
    have u2 := (c70 h · a0)
    have u3 := yes (c509 h · a3 u0 u1 u2 a2)
    have u4 := yes (c323 h · a4 u1 u2 a2)
    have u5 := (c505 h · u3)
    have u6 := (c506 h · u3)
    exact c321 h u4 u5 u6 a1

theorem c709 : E m 0 5 6 → ¬ E m 0 4 5 → ¬ E m 1 4 5 → W m 466 2 5 → W m 440 2 5 → W m 468 2 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c14 h · a0)
    have u1 := (c17 h · a0)
    have u2 := (c21 h · a0)
    have u3 := (c351 h a0 ·)
    have u4 := (c507 h · u0 u1 u2 a1)
    have u5 := (c321 h · u1 u2 a1)
    have u6 := yes (c363 h u3 a4 · a2)
    have u7 := yes (c322 h u6 a5 · u5)
    have u8 := yes (c508 h u6 a3 · u4)
    have u9 := yes (c320 h u7 ·)
    exact c504 h u9 u8

theorem c710 : ¬ W m 354 2 7 → W m 354 2 6 → W m 354 3 5 → W m 354 3 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c698 h · a0)
    have u1 := (c701 h · a3 a0)
    have u2 := (c700 h · a2 a0)
    have u3 := (c689 h · u0)
    have u4 := (c690 h · u0)
    have u5 := (c697 h · a1 u0)
    have u6 := yes (c161 h · u4)
    have u7 := (c172 h · u3 u4)
    have u8 := yes (c162 h u6 · u5)
    have u9 := yes (c164 h u8 · u1)
    have u10 := yes (c166 h u9 ·)
    have u11 := yes (c188 h u10 ·)
    have u12 := yes (c185 h · u11 u2 u1)
    have u13 := yes (c179 h u7 u12 · u5)
    have u14 := (c696 h u13 a0 ·)
    have u15 := (c687 h · u14)
    exact c691 h u14 u15 u3

theorem c711 : ¬ W m 354 1 5 → ¬ W m 416 3 5 → W m 336 3 7 → ¬ E m 1 6 7 → ¬ E m 2 6 7 → ¬ W m 464 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c684 h · a0)
    have u1 := (c687 h · a0)
    have u2 := yes (c147 h · u0)
    have u3 := (c332 h · u0)
    have u4 := yes (c153 h · u1)
    have u5 := yes (c691 h a0 u1 ·)
    have u6 := yes (c150 h u2 a5 ·)
    have u7 := (c330 h u5 ·)
    have u8 := (c59 h u6 ·)
    have u9 := (c73 h u6 ·)
    have u10 := (c74 h u6 ·)
    have u11 := (c334 h u6 · u3)
    have u12 := (c339 h u7 · u8 u10 a3)
    have u13 := yes (c155 h u4 · u9)
    have u14 := (c341 h · a2 u11 u12)
    have u15 := yes (c158 h u13 a1 ·)
    have u16 := yes (c345 h u12 a2 u14 · a4)
    exact c113 h u15 u16

theorem c712 : ¬ E m 3 5 6 → ¬ E m 2 5 6 → E m 1 6 7 → ¬ E m 0 6 7 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c83 h · a2)
    have u1 := (c159 h · a0)
    have u2 := yes (c190 h · a0)
    have u3 := (c158 h · u1 a1)
    have u4 := yes (c184 h · u2 a1)
    have u5 := (c155 h · u3 u0)
    have u6 := yes (c175 h a2 u4 ·)
    have u7 := yes (c153 h u5 ·)
    have u8 := yes (c172 h u6 · a3)
    exact c27 h u7 u8

theorem c713 : E m 2 4 6 → ¬ W m 352 2 6 → ¬ W m 440 1 6 → W m 192 1 6 → W m 440 3 4 → W m 416 2 5 → ¬ E m 1 6 7 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c115 h a0 ·)
    have u1 := (c116 h a0 ·)
    have u2 := (c117 h a0 ·)
    have u3 := yes (c367 h a0 a4 ·)
    have u4 := yes (c368 h a0 a4 ·)
    have u5 := yes (c158 h a5 · u0)
    have u6 := (c184 h a1 · u0)
    have u7 := (c357 h · u3 a2)
    have u8 := yes (c364 h a2 u4 · u7 a7)
    have u9 := yes (c159 h u5 ·)
    have u10 := (c187 h · u6)
    have u11 := (c79 h u8 ·)
    have u12 := (c140 h u9 ·)
    have u13 := yes (c262 h a3 · a6 u11)
    have u14 := (c265 h · u10 u12)
    exact c263 h u13 u14 u1 u2

theorem c714 : ¬ E m 3 4 5 → ¬ E m 3 4 6 → W m 440 3 4 → E m 0 4 5 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → E m 1 5 7 → ¬ E m 1 5 6 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c24 h a3 ·)
    have u1 := yes (c153 h · u0)
    have u2 := yes (c155 h u1 · a7)
    have u3 := yes (c191 h a3 ·)
    have u4 := (c20 h · a3)
    have u5 := (c6 h a3 ·)
    have u6 := (c3 h · a3)
    have u7 := (c91 h a6 ·)
    have u8 := (c74 h · a6)
    have u9 := (c71 h · a6)
    have u10 := (c210 h · a0 a1)
    have u11 := yes (c289 h · a0)
    have u12 := (c468 h · a0 a1)
    have u13 := yes (c286 h · u11 a8)
    have u14 := yes (c278 h a6 u13 ·)
    have u15 := yes (c274 h u14 a4 a5 ·)
    have u16 := (c29 h · u15)
    have u17 := (c169 h u15 ·)
    have u18 := yes (c256 h u15 ·)
    have u19 := yes (c448 h · u6 u4 u16)
    have u20 := (c353 h · u16 u5 u0)
    have u21 := (c178 h u17 · a7)
    have u22 := (c713 h · u21 u20 u18 a2 u2 u7 a7)
    have u23 := (c205 h · u10 a8 u22)
    have u24 := (c464 h · u12 a8 u22)
    have u25 := yes (c198 h u3 u23 u8 ·)
    have u26 := (c451 h · u24 u19)
    have u27 := (c77 h · u25)
    have u28 := (c357 h u25 · u20)
    have u29 := yes (c456 h u19 · u26 u9 u27)
    have u30 := yes (c372 h u28 a2 ·)
    exact c460 h u30 u12 u29

theorem c715 : E m 3 4 5 → ¬ W m 451 2 5 → W m 400 2 5 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c228 h a0 ·)
    have u1 := yes (c662 h a0 ·)
    have u2 := yes (c225 h a2 u0 ·)
    have u3 := (c98 h · u2)
    have u4 := (c101 h · u2)
    have u5 := (c104 h · u2)
    have u6 := (c107 h · u2)
    exact c660 h a1 u1 u3 u4 u5 u6 a3

theorem c716 : E m 3 4 6 → ¬ E m 0 5 7 → ¬ E m 2 4 5 → E m 1 5 7 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c74 h · a3)
    have u1 := (c126 h · a0)
    have u2 := (c136 h a0 ·)
    have u3 := (c137 h a0 ·)
    have u4 := (c138 h a0 ·)
    have u5 := (c152 h · u1)
    have u6 := yes (c211 h · u1)
    have u7 := yes (c484 h · u1)
    have u8 := (c229 h · u2)
    have u9 := (c444 h · u3 u4)
    have u10 := (c151 h · u5 a2)
    have u11 := yes (c206 h · u6 a2)
    have u12 := yes (c482 h · u7 a2)
    have u13 := (c150 h · u10 u0)
    have u14 := yes (c200 h · u11 u0)
    have u15 := yes (c476 h a3 u12 ·)
    have u16 := yes (c477 h a3 u12 ·)
    have u17 := yes (c147 h u13 ·)
    have u18 := (c192 h · u14)
    have u19 := (c472 h · u15)
    have u20 := (c474 h · u16)
    have u21 := yes (c212 h u17 ·)
    have u22 := yes (c431 h · u18 a1 u19)
    have u23 := yes (c432 h · u20)
    have u24 := yes (c219 h u21 · a4)
    have u25 := yes (c434 h a3 · u22 u23)
    have u26 := yes (c225 h u24 u8 ·)
    exact c438 h u26 u9 u25

theorem c717 : ¬ E m 3 4 5 → ¬ E m 0 5 7 → ¬ E m 2 4 5 → W m 440 3 4 → E m 1 5 7 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c716 h · a1 a2 a4 a5)
    have u1 := (c74 h · a4)
    have u2 := (c152 h · a0)
    have u3 := (c151 h · u2 a2)
    have u4 := (c150 h · u3 u1)
    have u5 := yes (c147 h u4 ·)
    have u6 := (c7 h u5 ·)
    exact c714 h a0 u0 a3 u5 u6 a1 a4 a5 a2

theorem c718 : E m 0 4 5 → E m 3 4 5 → ¬ E m 2 4 5 → E m 1 5 7 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c74 h · a3)
    have u1 := (c71 h · a3)
    have u2 := (c68 h · a3)
    have u3 := (c65 h · a3)
    have u4 := (c62 h · a3)
    have u5 := yes (c212 h a0 ·)
    have u6 := (c653 h a0 ·)
    have u7 := yes (c219 h u5 · a4)
    have u8 := (c657 h u6 · u4 u3 u2 u1 u0)
    exact c715 h a1 u8 u7 a2

theorem c719 : E m 2 5 6 → ¬ W m 451 2 5 → W m 451 3 5 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c98 h · a0)
    have u1 := (c101 h · a0)
    have u2 := (c104 h · a0)
    have u3 := (c107 h · a0)
    exact c660 h a1 a2 u0 u1 u2 u3 a3

theorem c720 : ¬ W m 304 2 7 → ¬ W m 168 2 7 → ¬ E m 2 5 7 → ¬ E m 2 3 4 → W m 320 2 6 → W m 400 1 4 → W m 304 3 6 → W m 451 3 4 → ¬ W m 400 3 4 → ¬ E m 2 4 5 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have u0 := (c307 h · a6 a0)
    have u1 := yes (c164 h a4 · u0)
    have u2 := yes (c166 h u1 ·)
    have u3 := yes (c313 h u2 ·)
    have u4 := yes (c683 h u2 ·)
    have u5 := yes (c310 h a0 u3 · a2 u0)
    have u6 := (c93 h · u5)
    have u7 := (c94 h · u5)
    have u8 := (c95 h · u5)
    have u9 := (c97 h · u5)
    have u10 := yes (c659 h · a7 u6 u7 u8 a3)
    have u11 := (c224 h · a8 a9 u9)
    have u12 := yes (c218 h a5 u11 a10 ·)
    have u13 := yes (c678 h u5 u4 · a1)
    have u14 := (c49 h · u12)
    have u15 := (c51 h · u12)
    have u16 := (c53 h · u12)
    have u17 := (c55 h · u12)
    have u18 := yes (c674 h u12 u13 ·)
    have u19 := yes (c656 h · u10 u14 u15 u16 u17)
    have u20 := yes (c671 h u18 ·)
    exact c651 h u20 u19

theorem c721 : ¬ E m 2 5 6 → ¬ E m 0 4 5 → ¬ W m 224 3 5 → W m 304 3 6 → W m 352 3 6 → ¬ W m 416 3 5 → W m 451 3 4 → W m 440 3 5 → ¬ W m 400 3 4 → ¬ E m 0 5 7 → ¬ E m 2 4 5 → E m 1 5 7 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    have u0 := (c91 h a11 ·)
    have u1 := (c74 h · a11)
    have u2 := (c71 h · a11)
    have u3 := (c158 h · a5 a0)
    have u4 := yes (c184 h · a4 a0)
    have u5 := (c155 h · u3 a12)
    have u6 := yes (c178 h · u4 a12)
    have u7 := yes (c153 h u5 ·)
    have u8 := (c169 h · u6)
    have u9 := (c30 h · u7)
    have u10 := (c292 h u7 ·)
    have u11 := (c351 h u7 ·)
    have u12 := yes (c392 h u7 ·)
    have u13 := (c665 h u7 ·)
    have u14 := yes (c161 h · u8)
    have u15 := yes (c213 h · a1 u9)
    have u16 := (c363 h u11 · u2 u1)
    have u17 := yes (c162 h u14 · u0)
    have u18 := yes (c373 h u16 a7 · a10)
    have u19 := (c92 h · u18)
    have u20 := (c108 h u18 ·)
    have u21 := (c109 h u18 ·)
    have u22 := (c406 h · a2 a0 u20 u21)
    have u23 := (c401 h a11 u22 u12 ·)
    have u24 := yes (c399 h u23 ·)
    have u25 := (c670 h u24 ·)
    have u26 := (c675 h a11 · u13 u25)
    have u27 := yes (c720 h · u26 u20 u19 u17 u15 a3 a6 a8 a10 u1)
    have u28 := (c40 h · u24)
    have u29 := yes (c300 h a11 u27 u10 ·)
    exact c296 h u29 u28 a9 u8

theorem c722 : ¬ E m 0 5 7 → ¬ E m 2 4 5 → W m 440 3 4 → E m 1 5 7 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c74 h · a3)
    have u1 := (c71 h · a3)
    have u2 := (c68 h · a3)
    have u3 := (c65 h · a3)
    have u4 := (c62 h · a3)
    have u5 := (c716 h · a0 a1 a3 a4)
    have u6 := yes (c717 h · a0 a1 a2 a3 a4)
    have u7 := (c132 h u6 ·)
    have u8 := (c133 h u6 ·)
    have u9 := (c134 h u6 ·)
    have u10 := (c227 h u6 ·)
    have u11 := yes (c327 h u6 ·)
    have u12 := yes (c376 h u6 ·)
    have u13 := yes (c661 h u6 ·)
    have u14 := yes (c662 h u6 ·)
    have u15 := (c159 h · u7)
    have u16 := yes (c190 h · u7)
    have u17 := yes (c315 h · u5 u7)
    have u18 := (c409 h · u7 u8 u9)
    have u19 := (c718 h · u6 a1 a3 a4)
    have u20 := yes (c721 h · u19 u18 u17 u16 u15 u13 u12 u10 a0 a1 a3 a4)
    have u21 := (c104 h · u20)
    have u22 := (c107 h · u20)
    have u23 := yes (c719 h u20 · u14 a1)
    have u24 := yes (c325 h · u11 u21 u22 a1)
    have u25 := yes (c657 h · u23 u4 u3 u2 u1 u0)
    have u26 := yes (c323 h · u24 u2 u1 u0)
    have u27 := (c650 h · u25)
    have u28 := (c652 h · u25)
    exact c321 h u26 u27 u28 u19

theorem c723 : ¬ E m 2 4 5 → W m 440 3 4 → E m 1 5 7 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c74 h · a2)
    have u1 := (c71 h · a2)
    have u2 := (c68 h · a2)
    have u3 := yes (c722 h · a0 a1 a2 a3)
    have u4 := (c27 h · u3)
    have u5 := (c270 h u3 ·)
    have u6 := (c624 h u3 ·)
    have u7 := yes (c153 h · u4)
    have u8 := (c281 h u5 · u0)
    have u9 := (c629 h u6 · u2 u1 u0)
    have u10 := yes (c155 h u7 · a3)
    have u11 := (c286 h u8 · a0)
    have u12 := (c287 h · u11)
    have u13 := yes (c289 h u11 ·)
    have u14 := (c159 h · u12)
    have u15 := yes (c634 h u13 ·)
    have u16 := yes (c158 h u10 u14 ·)
    exact c631 h u16 u15 u9

theorem c724 : E m 0 5 7 → ¬ W m 160 2 5 → E m 1 5 7 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c427 h a0 ·)
    have u1 := yes (c428 h a0 ·)
    exact c434 h a2 a1 u0 u1

theorem c725 : W m 160 1 5 → W m 440 3 4 → E m 1 5 7 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c723 h · a1 a2 a3)
    have u1 := (c112 h u0 ·)
    have u2 := (c111 h u0 ·)
    have u3 := (c110 h u0 ·)
    have u4 := (c74 h · a2)
    have u5 := (c71 h · a2)
    have u6 := yes (c365 h u0 a1 ·)
    have u7 := yes (c363 h · u6 u5 u4)
    have u8 := (c351 h · u7)
    have u9 := yes (c153 h · u8)
    have u10 := yes (c155 h u9 · a3)
    have u11 := yes (c158 h u10 · u3)
    have u12 := yes (c159 h u11 ·)
    have u13 := (c442 h u12 ·)
    have u14 := (c441 h · u13 u3 u2 u1)
    have u15 := (c724 h · u14 a2)
    have u16 := yes (c194 h · u8)
    have u17 := yes (c199 h u16 · a3)
    have u18 := (c136 h · u12)
    have u19 := (c132 h · u12)
    have u20 := (c210 h · u19 u18)
    have u21 := (c202 h u0 u20 · u17)
    have u22 := (c139 h u12 ·)
    have u23 := (c166 h · u22)
    have u24 := yes (c467 h u12 ·)
    have u25 := (c426 h u12 ·)
    have u26 := (c96 h u0 ·)
    have u27 := (c91 h a2 ·)
    have u28 := (c429 h · a0)
    have u29 := (c434 h a2 u14 a0 ·)
    have u30 := yes (c412 h · u8 u15 u28)
    have u31 := (c430 h · u29)
    have u32 := yes (c432 h u29 ·)
    have u33 := yes (c417 h a2 · u30)
    have u34 := yes (c161 h · u31)
    have u35 := (c48 h · u32)
    have u36 := yes (c162 h u34 · u27)
    have u37 := yes (c413 h · u31 u35)
    have u38 := yes (c164 h u36 u23 ·)
    have u39 := (c114 h · u38)
    have u40 := (c423 h u38 u25 · u33)
    have u41 := yes (c465 h · u24 u39 u26 u3)
    have u42 := yes (c420 h u37 u40 u27 ·)
    have u43 := (c79 h · u42)
    have u44 := (c82 h · u42)
    have u45 := yes (c458 h · u41 u43 u44 a3)
    have u46 := (c198 h · u21 u4 u44)
    have u47 := (c446 h · u45)
    have u48 := (c191 h · u46)
    exact c193 h u46 u48 u47

theorem c726 : W m 440 3 4 → E m 1 5 7 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c74 h · a1)
    have u1 := (c71 h · a1)
    have u2 := (c68 h · a1)
    have u3 := (c65 h · a1)
    have u4 := (c62 h · a1)
    have u5 := yes (c723 h · a0 a1 a2)
    have u6 := (c110 h u5 ·)
    have u7 := (c111 h u5 ·)
    have u8 := (c112 h u5 ·)
    have u9 := yes (c365 h u5 a0 ·)
    have u10 := yes (c363 h · u9 u1 u0)
    have u11 := (c351 h · u10)
    have u12 := yes (c153 h · u11)
    have u13 := yes (c155 h u12 · a2)
    have u14 := yes (c158 h u13 · u6)
    have u15 := yes (c159 h u14 ·)
    have u16 := (c442 h u15 ·)
    have u17 := (c441 h · u16 u6 u7 u8)
    have u18 := (c724 h · u17 a1)
    have u19 := (c725 h · a0 a1 a2)
    have u20 := yes (c431 h u19 u11 u18 ·)
    have u21 := (c13 h · u20)
    have u22 := (c16 h · u20)
    have u23 := (c19 h · u20)
    have u24 := (c23 h · u20)
    have u25 := (c26 h · u20)
    have u26 := (c602 h u20 ·)
    have u27 := (c589 h · u21 u22 u23 u24 u25)
    have u28 := (c613 h u26 · u1 u0)
    have u29 := (c592 h u27 · u4 u3 u2 u1 u0)
    have u30 := (c614 h u5 · u28)
    have u31 := (c594 h u5 · u29)
    have u32 := yes (c623 h u30 ·)
    exact c596 h u32 u31

theorem c727 : E m 0 5 8 → W m 471 3 4 → W m 240 3 5 → ¬ E m 1 4 5 → ¬ E m 1 3 5 → ¬ E m 1 2 5 → ¬ E m 1 1 5 → ¬ E m 1 0 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c13 h · a0)
    have u1 := (c16 h · a0)
    have u2 := (c19 h · a0)
    have u3 := (c23 h · a0)
    have u4 := (c26 h · a0)
    have u5 := (c472 h a0 ·)
    have u6 := (c589 h · u0 u1 u2 u3 u4)
    have u7 := (c479 h u5 · a3)
    have u8 := (c592 h u6 · a7 a6 a5 a4 a3)
    have u9 := yes (c482 h u7 a2 ·)
    exact c594 h u9 a1 u8

theorem c728 : E m 0 5 6 → W m 471 3 4 → W m 432 3 5 → ¬ E m 1 4 5 → ¬ E m 1 3 5 → ¬ E m 1 2 5 → ¬ E m 1 1 5 → ¬ E m 1 0 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c11 h · a0)
    have u1 := (c14 h · a0)
    have u2 := (c17 h · a0)
    have u3 := (c21 h · a0)
    have u4 := (c24 h · a0)
    have u5 := (c192 h a0 ·)
    have u6 := (c589 h · u0 u1 u2 u3 u4)
    have u7 := (c200 h u5 · a3)
    have u8 := (c592 h u6 · a7 a6 a5 a4 a3)
    have u9 := yes (c206 h u7 a2 ·)
    exact c594 h u9 a1 u8

theorem c729 : ¬ E m 0 4 5 → W m 96 1 5 → W m 160 1 5 → ¬ E m 0 5 7 → ¬ W m 320 3 6 → W m 340 3 6 → ¬ W m 160 3 5 → ¬ W m 96 3 5 → ¬ E m 2 5 6 → W m 467 3 4 → W m 471 3 4 → ¬ W m 464 3 4 → E m 1 5 7 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    have u0 := (c91 h a12 ·)
    have u1 := (c74 h · a12)
    have u2 := (c71 h · a12)
    have u3 := (c68 h · a12)
    have u4 := (c65 h · a12)
    have u5 := (c62 h · a12)
    have u6 := yes (c147 h · a0)
    have u7 := yes (c150 h u6 · u1)
    have u8 := yes (c151 h u7 a11 ·)
    have u9 := (c111 h u8 ·)
    have u10 := (c112 h u8 ·)
    have u11 := yes (c594 h u8 a10 ·)
    have u12 := yes (c599 h u8 a9 ·)
    have u13 := (c424 h · a7 a8 u9 u10)
    have u14 := (c441 h · a6 a8 u9 u10)
    have u15 := yes (c592 h · u11 u5 u4 u3 u2 u1)
    have u16 := yes (c598 h · u12 u5 u4 u3 u2 u1)
    have u17 := (c416 h a12 u13 a1 ·)
    have u18 := (c434 h a12 u14 a2 ·)
    have u19 := (c586 h · u15)
    have u20 := (c597 h · u16)
    have u21 := (c411 h · u17)
    have u22 := yes (c432 h u18 ·)
    have u23 := (c639 h · u20 u19 a0)
    have u24 := yes (c161 h · u21)
    have u25 := (c36 h · u22)
    have u26 := (c37 h · u22)
    have u27 := (c40 h · u22)
    have u28 := yes (c162 h u24 · u0)
    have u29 := (c640 h · u25 u26 u27 a3 u21)
    have u30 := yes (c164 h u28 a4 ·)
    have u31 := (c642 h a12 · u23 u29)
    exact c645 h u30 a5 u31

theorem c730 : E m 2 4 5 → E m 0 4 5 → W m 440 2 5 → ¬ W m 440 3 4 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c587 h a1 ·)
    have u1 := yes (c350 h a1 ·)
    have u2 := yes (c377 h a3 ·)
    have u3 := yes (c374 h u2 · a3)
    have u4 := yes (c371 h · u3)
    have u5 := yes (c360 h · u4)
    have u6 := yes (c596 h u2 ·)
    have u7 := (c366 h a0 a3 · a2)
    have u8 := yes (c593 h a0 u6 ·)
    have u9 := (c354 h · u7 u5)
    have u10 := yes (c361 h u1 u7 a4 ·)
    have u11 := (c49 h · u10)
    have u12 := (c51 h · u10)
    have u13 := (c53 h · u10)
    exact c591 h u0 u8 u11 u12 u13 u9

theorem c731 : ¬ E m 0 5 7 → ¬ W m 320 3 6 → W m 451 3 5 → W m 340 3 6 → ¬ W m 160 3 5 → ¬ W m 96 3 5 → ¬ E m 2 5 6 → W m 440 2 5 → ¬ W m 440 3 4 → E m 1 5 7 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c62 h · a9)
    have u1 := (c65 h · a9)
    have u2 := (c68 h · a9)
    have u3 := (c71 h · a9)
    have u4 := (c74 h · a9)
    have u5 := (c375 h · a8)
    have u6 := yes (c211 h · u5)
    have u7 := yes (c377 h a8 ·)
    have u8 := yes (c596 h u7 ·)
    have u9 := (c728 h · u8 u6 u4 u3 u2 u1 u0)
    have u10 := yes (c484 h · u5)
    have u11 := (c727 h · u8 u10 u4 u3 u2 u1 u0)
    have u12 := yes (c600 h u7 ·)
    have u13 := yes (c289 h · u5)
    have u14 := (c152 h · u5)
    have u15 := yes (c431 h · u9 a0 u11)
    have u16 := yes (c412 h · u9 a0 u11)
    have u17 := yes (c417 h a9 · u16)
    have u18 := yes (c729 h · u16 u15 a0 a1 a3 a4 a5 a6 u12 u8 u14 a9)
    have u19 := (c7 h u18 ·)
    have u20 := (c653 h u18 ·)
    have u21 := (c657 h u20 · u0 u1 u2 u3 u4)
    have u22 := (c730 h · u18 a7 a8 u4)
    have u23 := yes (c286 h · u13 u22)
    have u24 := yes (c278 h a9 u23 ·)
    have u25 := yes (c274 h u24 u19 a0 ·)
    have u26 := yes (c411 h u25 ·)
    have u27 := yes (c416 h a9 · u16 u26)
    have u28 := (c422 h · a5 u27 u17)
    have u29 := yes (c424 h u27 a5 a6 u28 ·)
    have u30 := (c100 h · u29)
    have u31 := (c103 h · u29)
    have u32 := (c106 h · u29)
    have u33 := (c109 h · u29)
    exact c660 h u21 a2 u30 u31 u32 u33 u22

theorem c732 : E m 0 5 7 → W m 471 3 4 → W m 368 3 5 → ¬ E m 1 4 5 → ¬ E m 1 3 5 → ¬ E m 1 2 5 → ¬ E m 1 1 5 → ¬ E m 1 0 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c12 h · a0)
    have u1 := (c15 h · a0)
    have u2 := (c18 h · a0)
    have u3 := (c22 h · a0)
    have u4 := (c25 h · a0)
    have u5 := (c270 h a0 ·)
    have u6 := (c589 h · u0 u1 u2 u3 u4)
    have u7 := (c281 h u5 · a3)
    have u8 := (c592 h u6 · a7 a6 a5 a4 a3)
    have u9 := yes (c286 h u7 a2 ·)
    exact c594 h u9 a1 u8

theorem c733 : ¬ E m 0 4 5 → W m 96 1 5 → W m 160 1 5 → ¬ E m 0 5 7 → W m 416 2 5 → W m 467 3 4 → W m 471 3 4 → ¬ W m 464 3 4 → E m 1 5 7 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c74 h · a8)
    have u1 := yes (c147 h · a0)
    have u2 := yes (c150 h u1 · u0)
    have u3 := yes (c151 h u2 a7 ·)
    have u4 := (c110 h u3 ·)
    have u5 := yes (c158 h a4 · u4)
    have u6 := yes (c159 h u5 ·)
    have u7 := (c139 h u6 ·)
    have u8 := (c425 h u6 ·)
    have u9 := (c442 h u6 ·)
    have u10 := yes (c648 h u6 ·)
    have u11 := (c166 h · u7)
    exact c729 h a0 a1 a2 a3 u11 u10 u9 u8 u4 a5 a6 a7 a8

theorem c734 : ¬ E m 2 5 6 → W m 440 2 5 → W m 416 2 5 → ¬ W m 440 3 4 → E m 1 5 7 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c375 h · a3)
    have u1 := (c152 h · u0)
    have u2 := yes (c377 h a3 ·)
    have u3 := yes (c596 h u2 ·)
    have u4 := yes (c600 h u2 ·)
    have u5 := (c62 h · a4)
    have u6 := (c65 h · a4)
    have u7 := (c68 h · a4)
    have u8 := (c71 h · a4)
    have u9 := (c74 h · a4)
    have u10 := yes (c289 h · u0)
    have u11 := (c732 h · u3 u10 u9 u8 u7 u6 u5)
    have u12 := yes (c484 h · u0)
    have u13 := (c727 h · u3 u12 u9 u8 u7 u6 u5)
    have u14 := yes (c211 h · u0)
    have u15 := (c728 h · u3 u14 u9 u8 u7 u6 u5)
    have u16 := yes (c431 h · u15 u11 u13)
    have u17 := yes (c412 h · u15 u11 u13)
    have u18 := yes (c733 h · u17 u16 u11 a2 u4 u3 u1 a4)
    have u19 := (c7 h u18 ·)
    have u20 := (c730 h · u18 a1 a3 u9)
    have u21 := yes (c286 h · u10 u20)
    have u22 := yes (c278 h a4 u21 ·)
    have u23 := yes (c274 h u22 u19 u11 ·)
    have u24 := (c160 h u23 ·)
    have u25 := (c163 h u24 ·)
    have u26 := (c165 h u25 ·)
    have u27 := (c122 h u2 ·)
    have u28 := yes (c158 h a2 · a0)
    have u29 := yes (c159 h u28 ·)
    have u30 := (c127 h · u29)
    have u31 := (c128 h · u29)
    have u32 := (c129 h · u29)
    have u33 := (c425 h u29 ·)
    have u34 := (c442 h u29 ·)
    have u35 := yes (c648 h u29 ·)
    have u36 := yes (c663 h · u30 u31 u32 u27 u0)
    exact c731 h u11 u26 u36 u35 u34 u33 a0 a1 a3 a4

theorem c735 : E m 1 5 7 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1
    have u0 := (c62 h · a0)
    have u1 := (c65 h · a0)
    have u2 := (c68 h · a0)
    have u3 := (c71 h · a0)
    have u4 := (c74 h · a0)
    have u5 := (c726 h · a0 a1)
    have u6 := (c375 h · u5)
    have u7 := yes (c377 h u5 ·)
    have u8 := (c152 h · u6)
    have u9 := yes (c211 h · u6)
    have u10 := yes (c289 h · u6)
    have u11 := yes (c484 h · u6)
    have u12 := (c122 h u7 ·)
    have u13 := yes (c374 h u7 · u5)
    have u14 := yes (c596 h u7 ·)
    have u15 := yes (c600 h u7 ·)
    have u16 := yes (c378 h · u12 u6)
    have u17 := yes (c469 h · u12 u6)
    have u18 := yes (c371 h · u13)
    have u19 := yes (c360 h · u18)
    have u20 := (c349 h · u19)
    have u21 := (c727 h · u14 u11 u4 u3 u2 u1 u0)
    have u22 := (c728 h · u14 u9 u4 u3 u2 u1 u0)
    have u23 := yes (c153 h · u22)
    have u24 := yes (c352 h · u22)
    have u25 := yes (c155 h u23 · a1)
    have u26 := yes (c362 h u24 · a1)
    have u27 := (c732 h · u14 u10 u4 u3 u2 u1 u0)
    have u28 := yes (c431 h · u22 u27 u21)
    have u29 := yes (c412 h · u22 u27 u21)
    have u30 := yes (c733 h · u29 u28 u27 u25 u15 u14 u8 a0)
    have u31 := (c6 h u30 ·)
    have u32 := (c445 h u30 ·)
    have u33 := (c450 h · u20 u31 u22)
    have u34 := (c353 h · u20 u31 u22)
    have u35 := (c355 h · u18 u34)
    have u36 := yes (c734 h · u26 u25 u5 a0)
    have u37 := yes (c370 h u36 u16 ·)
    have u38 := yes (c463 h u36 u17 ·)
    have u39 := yes (c364 h u34 u37 u35 · a1)
    exact c454 h u39 u38 u32 u33

theorem c736 : ¬ E m 1 4 5 → ¬ W m 304 2 6 → ¬ W m 432 2 4 → ¬ W m 464 2 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c150 h · a3 a0)
    have u1 := yes (c147 h u0 ·)
    have u2 := yes (c191 h u1 ·)
    have u3 := yes (c290 h u1 ·)
    have u4 := yes (c198 h u2 a2 a0 ·)
    exact c297 h u4 a1 u3

theorem c737 : ¬ E m 0 5 6 → ¬ E m 3 4 5 → E m 2 5 6 → ¬ E m 0 5 7 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c289 h · a1)
    have u1 := yes (c284 h a2 u0 ·)
    have u2 := (c110 h · a2)
    have u3 := (c152 h · a1)
    have u4 := (c151 h · u3 u2)
    have u5 := (c115 h · a2)
    have u6 := (c735 h · a4)
    have u7 := yes (c194 h · a0)
    have u8 := yes (c294 h · a0 a3)
    have u9 := yes (c232 h · a0 a3)
    have u10 := yes (c302 h u8 · a4 u6)
    have u11 := yes (c237 h u9 · a4 u6)
    have u12 := yes (c240 h a2 · u11)
    have u13 := (c246 h · u12)
    have u14 := yes (c248 h u12 ·)
    have u15 := (c137 h · u14)
    have u16 := (c141 h · u14)
    have u17 := (c553 h u14 ·)
    have u18 := (c210 h · a1 u15)
    have u19 := (c314 h · u13 u16)
    have u20 := (c550 h a2 u17 ·)
    have u21 := (c205 h · u18 u2 u5)
    have u22 := (c306 h a2 u19 u10 ·)
    have u23 := yes (c736 h · u22 u21 u4)
    have u24 := (c58 h u23 ·)
    have u25 := (c546 h u23 u20 ·)
    have u26 := (c196 h u23 u21 · u7)
    have u27 := yes (c282 h · u1 u24 a4)
    have u28 := (c542 h · u25)
    have u29 := yes (c193 h u26 u28 ·)
    have u30 := (c271 h · u27)
    have u31 := (c9 h u29 ·)
    have u32 := yes (c291 h u29 ·)
    have u33 := (c274 h · u31 a3 u30)
    have u34 := yes (c303 h u32 u22 ·)
    exact c279 h u34 u1 u33

theorem c738 : ¬ W m 424 3 5 → ¬ W m 440 2 4 → ¬ W m 424 2 4 → ¬ E m 3 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c469 h a0 · a3)
    have u1 := (c122 h · u0)
    have u2 := yes (c466 h u0 · a0)
    have u3 := yes (c377 h · u1)
    have u4 := (c459 h · u2 a2)
    exact c372 h a1 u3 u4

theorem c739 : ¬ E m 3 4 5 → E m 2 5 6 → ¬ E m 0 5 7 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c211 h · a0)
    have u1 := yes (c203 h a1 u0 ·)
    have u2 := yes (c737 h · a0 a1 a2 a3)
    have u3 := (c24 h · u2)
    have u4 := (c30 h · u2)
    have u5 := (c192 h u2 ·)
    have u6 := (c351 h u2 ·)
    have u7 := (c447 h u2 ·)
    have u8 := yes (c200 h u5 u1 ·)
    have u9 := (c452 h u8 · u7)
    have u10 := (c356 h u8 · u6)
    have u11 := yes (c738 h · u10 u9 a0)
    have u12 := yes (c462 h a1 u11 ·)
    have u13 := yes (c453 h u8 u12 · u7)
    have u14 := yes (c449 h u13 ·)
    have u15 := (c4 h u14 ·)
    have u16 := (c5 h u14 ·)
    have u17 := yes (c544 h · u3 u4 u15 u16)
    have u18 := yes (c380 h · u3 u4 u15)
    have u19 := yes (c545 h u8 · u17)
    have u20 := yes (c381 h u8 · u18)
    have u21 := yes (c550 h a1 · u19)
    have u22 := yes (c387 h a1 · u20)
    have u23 := (c553 h · u21)
    exact c391 h u22 u23

theorem c740 : E m 0 5 6 → ¬ E m 1 5 8 → W m 248 2 6 → ¬ W m 224 3 5 → ¬ W m 352 3 5 → E m 2 5 6 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c735 h · a6)
    have u1 := yes (c167 h a0 ·)
    have u2 := yes (c168 h a0 ·)
    have u3 := yes (c392 h a0 ·)
    have u4 := yes (c393 h a0 ·)
    have u5 := yes (c176 h u1 · a6 u0)
    have u6 := yes (c403 h u3 · a6 u0 a1)
    have u7 := (c180 h a5 a4 u5 ·)
    have u8 := (c405 h a5 a3 u6 ·)
    have u9 := yes (c177 h u2 u7 ·)
    have u10 := (c402 h u9 u8 u4 ·)
    have u11 := yes (c612 h u9 a2 ·)
    have u12 := yes (c399 h u10 ·)
    exact c605 h u12 u11

theorem c741 : E m 1 4 5 → E m 2 5 6 → ¬ E m 0 5 7 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c110 h · a1)
    have u1 := yes (c739 h · a1 a2 a3)
    have u2 := yes (c662 h u1 ·)
    have u3 := yes (c719 h a1 · u2 u0)
    have u4 := yes (c620 h u1 ·)
    have u5 := yes (c616 h a1 u4 ·)
    have u6 := (c133 h u1 ·)
    have u7 := (c132 h u1 ·)
    have u8 := (c134 h u1 ·)
    have u9 := (c409 h · u7 u6 u8)
    have u10 := (c189 h · u7 u6)
    have u11 := yes (c619 h u1 ·)
    have u12 := (c118 h a1 ·)
    have u13 := (c113 h a1 ·)
    have u14 := (c735 h · a3)
    have u15 := (c60 h a0 ·)
    have u16 := (c75 h a0 ·)
    have u17 := (c740 h · u16 u5 u9 u10 a1 a3)
    have u18 := yes (c232 h · u17 a2)
    have u19 := yes (c237 h u18 · a3 u14)
    have u20 := yes (c240 h a1 · u19)
    have u21 := yes (c248 h u20 ·)
    have u22 := (c142 h u21 ·)
    have u23 := yes (c188 h u21 ·)
    have u24 := (c319 h u21 ·)
    have u25 := yes (c540 h u21 ·)
    have u26 := (c553 h u21 ·)
    have u27 := yes (c682 h u21 ·)
    have u28 := (c146 h · u22)
    have u29 := yes (c185 h · u23 u13 u12)
    have u30 := (c318 h a1 u24 ·)
    have u31 := (c550 h a1 u26 ·)
    have u32 := (c317 h · u30 a3 u14 u16)
    have u33 := (c546 h a0 u31 ·)
    have u34 := yes (c316 h u32 u17 a2 ·)
    have u35 := (c542 h · u33)
    have u36 := (c13 h · u34)
    have u37 := (c16 h · u34)
    have u38 := (c19 h · u34)
    have u39 := (c23 h · u34)
    have u40 := (c47 h u34 ·)
    have u41 := (c516 h u34 ·)
    have u42 := (c602 h u34 ·)
    have u43 := (c668 h u34 ·)
    have u44 := (c654 h · u36 u37 u38 u39 u35)
    have u45 := yes (c143 h · u40)
    have u46 := (c608 h a0 · u42)
    have u47 := yes (c655 h a0 u3 · u44)
    have u48 := (c615 h · u11 u46)
    have u49 := (c651 h · u47)
    have u50 := yes (c536 h · u25 u48 u13 u12)
    have u51 := (c671 h · u49)
    have u52 := (c528 h · u50 u41)
    have u53 := (c673 h a0 · u51 u43)
    have u54 := yes (c144 h u45 · u52)
    have u55 := yes (c680 h a1 u27 u53 ·)
    have u56 := yes (c145 h u54 u28 ·)
    have u57 := yes (c533 h u56 u25 ·)
    have u58 := yes (c530 h u41 u57 u15 u16 · u52)
    have u59 := (c85 h · u58)
    have u60 := yes (c677 h u58 u55 ·)
    have u61 := yes (c179 h · u29 u14 u59)
    have u62 := (c669 h · u60)
    exact c172 h u61 a2 u62

theorem c742 : ¬ E m 0 4 5 → ¬ E m 0 4 7 → ¬ E m 0 4 6 → ¬ W m 304 2 6 → ¬ E m 1 4 5 → ¬ W m 400 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c213 h · a0 a2)
    have u1 := yes (c293 h · a0 a2 a1)
    have u2 := yes (c218 h u0 a5 a4 ·)
    exact c297 h u2 a3 u1

theorem c743 : ¬ E m 1 6 7 → ¬ E m 0 5 6 → E m 2 5 6 → ¬ E m 0 5 7 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c735 h · a4)
    have u1 := yes (c232 h · a1 a3)
    have u2 := yes (c237 h u1 · a4 u0)
    have u3 := yes (c240 h a2 · u2)
    have u4 := yes (c248 h u3 ·)
    have u5 := (c553 h u4 ·)
    have u6 := (c550 h a2 u5 ·)
    have u7 := (c118 h a2 ·)
    have u8 := (c113 h a2 ·)
    have u9 := yes (c408 h u4 ·)
    have u10 := yes (c407 h · u9 u8 u7)
    have u11 := yes (c188 h u4 ·)
    have u12 := yes (c185 h · u11 u8 u7)
    have u13 := yes (c739 h · a2 a3 a4)
    have u14 := (c312 h u13 ·)
    have u15 := yes (c294 h · a1 a3)
    have u16 := yes (c302 h u15 · a4 u0)
    have u17 := (c306 h a2 u14 u16 ·)
    have u18 := (c741 h · a2 a3 a4)
    have u19 := (c110 h · a2)
    have u20 := (c115 h · a2)
    have u21 := (c227 h u13 ·)
    have u22 := (c224 h · u21 u19 u20)
    have u23 := (c132 h u13 ·)
    have u24 := (c126 h u13 ·)
    have u25 := yes (c585 h · u24 u23)
    have u26 := yes (c179 h · u12 u0 a0)
    have u27 := (c303 h · u17 a0)
    have u28 := yes (c404 h · u10 u0 a0)
    have u29 := yes (c172 h u26 a3 ·)
    have u30 := (c291 h · u27)
    have u31 := (c396 h · u28)
    have u32 := (c35 h u29 ·)
    have u33 := (c39 h · u29)
    have u34 := (c561 h u29 ·)
    have u35 := yes (c742 h · u33 u30 u17 u18 u22)
    have u36 := (c8 h u35 ·)
    have u37 := (c26 h u35 ·)
    have u38 := yes (c290 h u35 ·)
    have u39 := yes (c542 h u35 ·)
    have u40 := (c565 h · u36 u37 u32 u31)
    have u41 := (c297 h · u17 u38)
    have u42 := yes (c548 h u39 u6 a4 u0 ·)
    have u43 := (c577 h u34 · u41 a4)
    have u44 := (c572 h u42 · u40)
    exact c580 h a2 u25 u44 u43

theorem c744 : ¬ E m 0 5 6 → E m 2 5 6 → ¬ E m 0 5 7 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c741 h · a1 a2 a3)
    have u1 := yes (c739 h · a1 a2 a3)
    have u2 := yes (c634 h u1 ·)
    have u3 := yes (c632 h a1 u2 ·)
    have u4 := yes (c620 h u1 ·)
    have u5 := yes (c616 h a1 u4 ·)
    have u6 := (c110 h · a1)
    have u7 := (c115 h · a1)
    have u8 := (c227 h u1 ·)
    have u9 := (c224 h · u8 u6 u7)
    have u10 := (c346 h u1 ·)
    have u11 := (c311 h u1 ·)
    have u12 := (c735 h · a3)
    have u13 := yes (c232 h · a0 a2)
    have u14 := yes (c237 h u13 · a3 u12)
    have u15 := yes (c240 h a1 · u14)
    have u16 := yes (c248 h u15 ·)
    have u17 := (c255 h u16 ·)
    have u18 := yes (c743 h · a0 a1 a2 a3)
    have u19 := (c81 h · u18)
    have u20 := (c89 h · u18)
    have u21 := yes (c628 h u18 u3 ·)
    have u22 := yes (c611 h u18 u5 ·)
    have u23 := (c218 h · u9 u0 u19)
    have u24 := (c625 h · u21)
    have u25 := (c604 h · u22)
    have u26 := yes (c249 h · u24 u25)
    have u27 := yes (c250 h u18 · u26)
    have u28 := yes (c253 h u27 u17 ·)
    have u29 := (c120 h · u28)
    have u30 := (c308 h · u11 u6 u7 u29)
    have u31 := (c343 h · u10 u6 u7 u29)
    have u32 := (c301 h · u30 u0 u19 u20)
    have u33 := (c338 h · u31 u0 u19 u20)
    have u34 := (c290 h · u32)
    have u35 := (c329 h · u33)
    exact c213 h u23 u34 u35

theorem c745 : E m 2 5 6 → ¬ E m 0 5 7 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c101 h · a0)
    have u1 := (c104 h · a0)
    have u2 := (c107 h · a0)
    have u3 := (c110 h · a0)
    have u4 := yes (c739 h · a0 a1 a2)
    have u5 := yes (c327 h u4 ·)
    have u6 := yes (c376 h u4 ·)
    have u7 := yes (c513 h u4 ·)
    have u8 := yes (c325 h · u5 u1 u2 u3)
    have u9 := yes (c369 h a0 u6 ·)
    have u10 := yes (c511 h · u7 u0 u1 u2 u3)
    have u11 := (c741 h · a0 a1 a2)
    have u12 := yes (c744 h · a0 a1 a2)
    have u13 := (c24 h · u12)
    exact c709 h u12 u13 u11 u10 u9 u8

theorem c746 : ¬ E m 2 4 5 → W m 352 2 5 → E m 0 5 6 → ¬ E m 0 4 5 → ¬ E m 1 4 5 → ¬ E m 2 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c192 h a2 ·)
    have u1 := (c200 h u0 · a4)
    have u2 := yes (c147 h · a3)
    have u3 := yes (c150 h u2 · a4)
    have u4 := yes (c151 h u3 · a0)
    have u5 := (c206 h u1 · a0)
    have u6 := yes (c152 h u4 ·)
    have u7 := (c208 h · u5)
    have u8 := (c133 h u6 ·)
    have u9 := yes (c327 h u6 ·)
    have u10 := yes (c376 h u6 ·)
    have u11 := yes (c513 h u6 ·)
    have u12 := (c189 h · u7 u8)
    have u13 := yes (c182 h a1 u12 a5 ·)
    have u14 := (c102 h · u13)
    have u15 := (c105 h · u13)
    have u16 := (c108 h · u13)
    have u17 := yes (c511 h · u11 u14 u15 u16 a0)
    have u18 := yes (c325 h · u9 u15 u16 a0)
    have u19 := yes (c373 h · u10 u16 a0)
    exact c709 h a2 a3 a4 u17 u19 u18

theorem c747 : E m 3 4 5 → W m 352 3 5 → False :=
  by
    intro a0 a1
    have u0 := (c132 h a0 ·)
    have u1 := (c133 h a0 ·)
    exact c189 h a1 u0 u1

theorem c748 : ¬ E m 3 5 6 → W m 352 3 5 → ¬ W m 352 1 7 → W m 288 1 6 → ¬ E m 0 6 7 → ¬ E m 2 5 6 → ¬ E m 1 5 7 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c190 h · a0)
    have u1 := (c712 h a0 a5 · a4)
    have u2 := yes (c189 h a1 a0 ·)
    have u3 := (c179 h a2 · a6 u1)
    have u4 := yes (c238 h a3 · u1)
    have u5 := (c141 h u2 ·)
    have u6 := (c181 h · u0 u3)
    have u7 := yes (c243 h u4 · u6)
    exact c248 h u7 u5

theorem c749 : E m 0 5 6 → ¬ E m 0 4 5 → ¬ E m 1 4 5 → ¬ E m 0 5 7 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c745 h · a3 a4)
    have u1 := (c735 h · a4)
    have u2 := (c33 h a0 ·)
    have u3 := yes (c167 h a0 ·)
    have u4 := yes (c231 h a0 ·)
    have u5 := yes (c410 h a0 ·)
    have u6 := (c172 h · a3 u2)
    have u7 := yes (c176 h u3 · a4 u1)
    have u8 := yes (c746 h · u7 a0 a1 a2 u0)
    have u9 := (c111 h u8 ·)
    have u10 := (c112 h u8 ·)
    have u11 := yes (c182 h u7 · u0 u9)
    have u12 := (c747 h · u11)
    have u13 := yes (c211 h · u12)
    have u14 := yes (c748 h · u11 u6 u4 u2 u0 u1)
    have u15 := (c425 h u14 ·)
    have u16 := (c424 h · u15 u0 u9 u10)
    have u17 := (c707 h a0 u1 u16 a2 ·)
    have u18 := yes (c419 h u5 u16 a4 u1 ·)
    have u19 := (c365 h u8 · u17)
    have u20 := (c63 h · u18)
    have u21 := (c66 h · u18)
    have u22 := (c69 h · u18)
    have u23 := (c72 h · u18)
    have u24 := yes (c377 h u19 ·)
    have u25 := (c728 h a0 · u13 a2 u23 u22 u21 u20)
    exact c596 h u24 u25

theorem c750 : ¬ E m 0 4 5 → ¬ E m 1 4 5 → ¬ E m 0 5 7 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c745 h · a2 a3)
    have u1 := (c735 h · a3)
    have u2 := yes (c147 h · a0)
    have u3 := yes (c150 h u2 · a1)
    have u4 := (c749 h · a0 a1 a2 a3)
    have u5 := yes (c153 h · u4)
    have u6 := yes (c232 h · u4 a2)
    have u7 := yes (c155 h u5 · a3)
    have u8 := yes (c237 h u6 · a3 u1)
    have u9 := yes (c158 h u7 · u0)
    have u10 := yes (c159 h u9 ·)
    have u11 := (c132 h · u10)
    have u12 := (c245 h u10 ·)
    have u13 := (c152 h · u11)
    have u14 := yes (c241 h u8 u12 u0 ·)
    have u15 := yes (c151 h u3 u13 ·)
    exact c111 h u15 u14

theorem c751 : E m 1 5 8 → W m 451 2 5 → ¬ W m 451 1 5 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c63 h · a0)
    have u1 := (c66 h · a0)
    have u2 := (c69 h · a0)
    have u3 := (c72 h · a0)
    exact c657 h a2 a1 u0 u1 u2 u3 a3

theorem c752 : ¬ E m 0 6 7 → ¬ W m 160 2 7 → ¬ W m 80 2 7 → ¬ W m 320 2 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c161 h · a0)
    have u1 := yes (c162 h u0 a3 ·)
    have u2 := (c496 h u1 a2 ·)
    have u3 := (c435 h u1 a1 ·)
    have u4 := yes (c491 h u2 a0 ·)
    have u5 := yes (c432 h u3 ·)
    exact c48 h u4 u5

theorem c753 : ¬ E m 1 4 5 → ¬ E m 0 5 7 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c745 h · a1 a2)
    have u1 := (c735 h · a2)
    have u2 := yes (c750 h · a0 a1 a2)
    have u3 := (c24 h u2 ·)
    have u4 := (c26 h u2 ·)
    have u5 := yes (c212 h u2 ·)
    have u6 := yes (c379 h u2 ·)
    have u7 := yes (c485 h u2 ·)
    have u8 := (c653 h u2 ·)
    have u9 := yes (c232 h · u3 a1)
    have u10 := yes (c431 h · u3 a1 u4)
    have u11 := yes (c412 h · u3 a1 u4)
    have u12 := yes (c219 h u5 · a2)
    have u13 := yes (c384 h u6 · a2 u1)
    have u14 := yes (c237 h u9 · a2 u1)
    have u15 := yes (c225 h u12 · u0)
    have u16 := (c228 h · u15)
    have u17 := yes (c229 h u15 ·)
    have u18 := (c127 h · u17)
    have u19 := (c128 h · u17)
    have u20 := (c129 h · u17)
    have u21 := (c130 h · u17)
    have u22 := (c139 h u17 ·)
    have u23 := (c245 h u17 ·)
    have u24 := (c390 h u17 ·)
    have u25 := (c425 h u17 ·)
    have u26 := (c442 h u17 ·)
    have u27 := (c502 h u17 ·)
    have u28 := yes (c663 h · u18 u19 u20 u21 u16)
    have u29 := (c166 h · u22)
    have u30 := yes (c266 h · u22)
    have u31 := yes (c241 h u14 u23 u0 ·)
    have u32 := (c386 h · u24 u13)
    have u33 := (c99 h · u31)
    have u34 := (c102 h · u31)
    have u35 := (c105 h · u31)
    have u36 := (c108 h · u31)
    have u37 := (c121 h u31 ·)
    have u38 := yes (c660 h · u28 u33 u34 u35 u36 u32)
    have u39 := (c164 h · u29 u37)
    have u40 := yes (c264 h · u30 u37)
    have u41 := (c751 h · u38 u8 a0)
    have u42 := yes (c498 h u7 · a2 u1 u41)
    have u43 := yes (c419 h u11 · a2 u1 u41)
    have u44 := yes (c436 h u10 · a2 u1 u41)
    have u45 := (c500 h u31 u27 u42 ·)
    have u46 := (c422 h u31 u25 u43 ·)
    have u47 := (c439 h u31 u26 u44 ·)
    have u48 := yes (c752 h · u47 u45 u39)
    have u49 := (c35 h u48 ·)
    have u50 := (c43 h u48 ·)
    have u51 := yes (c411 h u48 ·)
    have u52 := (c259 h · u49 u50)
    have u53 := yes (c421 h u51 u46 ·)
    exact c261 h u53 u40 u52

theorem c754 : E m 0 6 7 → E m 2 5 7 → ¬ E m 0 5 7 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c121 h a1 ·)
    have u1 := yes (c753 h · a2 a3)
    have u2 := (c75 h u1 ·)
    have u3 := (c745 h · a2 a3)
    have u4 := (c735 h · a3)
    have u5 := (c31 h · a0)
    have u6 := (c33 h · a0)
    have u7 := (c35 h a0 ·)
    have u8 := (c39 h · a0)
    have u9 := (c43 h a0 ·)
    have u10 := (c169 h a0 ·)
    have u11 := yes (c411 h a0 ·)
    have u12 := yes (c487 h a0 ·)
    have u13 := (c259 h · u7 u9)
    have u14 := (c178 h u10 · a3)
    have u15 := (c184 h u14 · u3)
    have u16 := (c187 h · u15)
    have u17 := yes (c190 h u15 ·)
    have u18 := yes (c266 h · u16)
    have u19 := (c425 h u17 ·)
    have u20 := (c502 h u17 ·)
    have u21 := yes (c264 h · u18 u0)
    have u22 := (c261 h · u21 u13)
    have u23 := yes (c499 h u12 · u22)
    have u24 := yes (c421 h u11 · u22)
    have u25 := (c500 h a1 u20 · u23)
    have u26 := (c422 h a1 u19 · u24)
    have u27 := (c493 h u1 u25 ·)
    have u28 := (c494 h u1 u25 ·)
    have u29 := (c419 h · u26 a3 u4 u2)
    have u30 := (c485 h · u28)
    have u31 := yes (c412 h u29 u6 a2 ·)
    have u32 := yes (c489 h u27 u30 u5 u8 ·)
    exact c44 h u32 u31

theorem c755 : ¬ W m 80 2 5 → W m 192 1 7 → ¬ E m 0 6 8 → E m 2 5 7 → ¬ E m 0 5 7 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c754 h · a3 a4 a5)
    have u1 := yes (c413 h · u0 a2)
    have u2 := yes (c257 h · u0 a2)
    have u3 := yes (c161 h · u0)
    have u4 := (c121 h a3 ·)
    have u5 := yes (c753 h · a4 a5)
    have u6 := (c75 h u5 ·)
    have u7 := (c58 h u5 ·)
    have u8 := (c745 h · a4 a5)
    have u9 := (c735 h · a5)
    have u10 := (c493 h u5 a0 ·)
    have u11 := (c494 h u5 a0 ·)
    have u12 := (c486 h · u10)
    have u13 := (c485 h · u11)
    have u14 := yes (c213 h · u13 u12)
    have u15 := yes (c216 h u5 · u14)
    have u16 := yes (c225 h u15 · u8)
    have u17 := yes (c229 h u16 ·)
    have u18 := (c139 h u17 ·)
    have u19 := (c140 h u17 ·)
    have u20 := yes (c209 h u17 ·)
    have u21 := (c425 h u17 ·)
    have u22 := (c166 h · u18)
    have u23 := (c265 h · u18 u19)
    have u24 := (c164 h · u22 u4)
    have u25 := yes (c162 h u3 u24 ·)
    have u26 := yes (c418 h u25 · u1)
    have u27 := yes (c260 h u25 · u2 a1)
    have u28 := (c422 h a3 u21 · u26)
    have u29 := yes (c263 h u27 u23 u4 ·)
    have u30 := (c419 h · u28 a5 u9 u6)
    have u31 := (c117 h · u29)
    have u32 := (c410 h · u30)
    have u33 := yes (c207 h · u20 u31 u8)
    have u34 := (c195 h · u12 u32)
    exact c201 h u34 u33 u7 a5

theorem c756 : E m 3 6 7 → E m 2 5 7 → ¬ E m 0 5 7 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c753 h · a2 a3)
    have u1 := (c745 h · a2 a3)
    have u2 := (c139 h · a0)
    have u3 := (c554 h a0 ·)
    have u4 := (c159 h · u2)
    have u5 := (c229 h · u2)
    have u6 := (c552 h a1 u3 ·)
    have u7 := (c158 h · u4 u1)
    have u8 := (c225 h · u5 u1)
    have u9 := (c546 h u0 u6 ·)
    have u10 := (c155 h · u7 a3)
    have u11 := (c216 h u0 u8 ·)
    have u12 := (c542 h · u9)
    have u13 := yes (c153 h u10 ·)
    have u14 := yes (c213 h u11 u12 ·)
    exact c30 h u14 u13

theorem c757 : ¬ E m 0 6 8 → E m 2 5 7 → ¬ E m 0 5 7 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c754 h · a1 a2 a3)
    have u1 := (c745 h · a2 a3)
    have u2 := yes (c161 h · u0)
    have u3 := (c121 h a1 ·)
    have u4 := (c756 h · a1 a2 a3)
    have u5 := (c166 h · u4)
    have u6 := (c164 h · u5 u3)
    have u7 := yes (c162 h u2 u6 ·)
    have u8 := yes (c712 h · u1 u7 u0)
    have u9 := (c502 h u8 ·)
    have u10 := (c425 h u8 ·)
    have u11 := yes (c753 h · a2 a3)
    have u12 := (c75 h u11 ·)
    have u13 := (c735 h · a3)
    have u14 := yes (c413 h · u0 a0)
    have u15 := yes (c491 h · u0 a0)
    have u16 := yes (c496 h u7 · u15)
    have u17 := yes (c418 h u7 · u14)
    have u18 := (c500 h a1 u9 · u16)
    have u19 := (c422 h a1 u10 · u17)
    have u20 := (c755 h u18 · a0 a1 a2 a3)
    have u21 := (c419 h · u19 a3 u13 u12)
    have u22 := yes (c258 h u20 ·)
    have u23 := (c410 h · u21)
    have u24 := yes (c412 h u21 u23 a2 ·)
    exact c47 h u24 u22

theorem c758 : E m 2 5 7 → ¬ E m 0 5 7 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c753 h · a1 a2)
    have u1 := (c75 h u0 ·)
    have u2 := (c745 h · a1 a2)
    have u3 := (c735 h · a2)
    have u4 := (c121 h a0 ·)
    have u5 := (c754 h · a0 a1 a2)
    have u6 := yes (c161 h · u5)
    have u7 := (c756 h · a0 a1 a2)
    have u8 := (c166 h · u7)
    have u9 := (c164 h · u8 u4)
    have u10 := yes (c162 h u6 u9 ·)
    have u11 := yes (c712 h · u2 u10 u5)
    have u12 := (c442 h u11 ·)
    have u13 := yes (c757 h · a0 a1 a2)
    have u14 := (c34 h · u13)
    have u15 := (c46 h · u13)
    have u16 := (c48 h u13 ·)
    have u17 := yes (c431 h · u14 a1 u15)
    have u18 := yes (c432 h · u16)
    have u19 := yes (c436 h u17 · a2 u3 u1)
    have u20 := yes (c435 h u10 · u18)
    exact c439 h a0 u12 u19 u20

theorem c759 : ¬ E m 0 5 6 → ¬ E m 0 5 7 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c758 h · a1 a2)
    have u1 := (c745 h · a1 a2)
    have u2 := (c735 h · a2)
    have u3 := yes (c153 h · a0)
    have u4 := yes (c232 h · a0 a1)
    have u5 := yes (c155 h u3 · a2)
    have u6 := yes (c237 h u4 · a2 u2)
    have u7 := yes (c158 h u5 · u1)
    have u8 := yes (c241 h u6 · u1 u0)
    have u9 := yes (c159 h u7 ·)
    exact c245 h u9 u8

theorem c760 : ¬ E m 0 5 7 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1
    have u0 := (c735 h · a1)
    have u1 := (c745 h · a0 a1)
    have u2 := yes (c753 h · a0 a1)
    have u3 := (c75 h u2 ·)
    have u4 := (c758 h · a0 a1)
    have u5 := yes (c759 h · a0 a1)
    have u6 := (c24 h · u5)
    have u7 := (c30 h · u5)
    have u8 := (c33 h u5 ·)
    have u9 := yes (c167 h u5 ·)
    have u10 := yes (c231 h u5 ·)
    have u11 := yes (c410 h u5 ·)
    have u12 := (c637 h u5 ·)
    have u13 := (c172 h · a0 u8)
    have u14 := yes (c176 h u9 · a1 u0)
    have u15 := yes (c419 h u11 · a1 u0 u3)
    have u16 := yes (c182 h u14 · u1 u4)
    have u17 := yes (c748 h · u16 u13 u10 u8 u1 u0)
    have u18 := (c390 h u17 ·)
    have u19 := (c425 h u17 ·)
    have u20 := yes (c647 h u17 ·)
    have u21 := (c389 h · u18 u1 u4)
    have u22 := yes (c424 h u15 u19 u1 u4 ·)
    have u23 := (c381 h u2 u21 ·)
    have u24 := (c106 h · u22)
    have u25 := (c109 h · u22)
    have u26 := (c112 h · u22)
    have u27 := yes (c380 h u23 u6 u7 ·)
    have u28 := yes (c646 h · u20 u24 u25 u26)
    have u29 := (c636 h u27 ·)
    exact c641 h u2 u28 u29 u12

theorem c761 : E m 2 5 8 → ¬ W m 272 2 5 → W m 354 3 5 → W m 368 3 5 → E m 0 5 7 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c270 h a4 ·)
    have u1 := (c38 h · a4)
    have u2 := (c25 h · a4)
    have u3 := (c103 h · a0)
    have u4 := (c106 h · a0)
    have u5 := (c109 h · a0)
    have u6 := (c112 h · a0)
    have u7 := yes (c703 h · a2 u3 u4 u5 u6)
    have u8 := yes (c286 h · a3 u6)
    have u9 := yes (c281 h u0 u8 ·)
    have u10 := (c275 h u9 · u0)
    have u11 := (c381 h u9 a1 ·)
    have u12 := (c706 h · u9 u10 u7)
    exact c380 h u11 u2 u12 u1

theorem c762 : ¬ E m 2 5 6 → ¬ E m 2 5 7 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c760 h · a2)
    have u1 := (c27 h · u0)
    have u2 := yes (c153 h · u1)
    have u3 := yes (c155 h u2 · a2)
    have u4 := (c624 h u0 ·)
    have u5 := yes (c427 h u0 ·)
    have u6 := (c270 h u0 ·)
    have u7 := (c735 h · a2)
    have u8 := yes (c158 h u3 · a0)
    have u9 := yes (c159 h u8 ·)
    have u10 := yes (c287 h u9 ·)
    have u11 := (c390 h u9 ·)
    have u12 := (c442 h u9 ·)
    have u13 := yes (c704 h u9 ·)
    have u14 := (c389 h · u11 a0 a1)
    have u15 := (c761 h · u14 u13 u10 u0)
    have u16 := (c441 h · u12 a0 a1 u15)
    have u17 := yes (c436 h u5 u16 a2 u7 ·)
    have u18 := (c63 h · u17)
    have u19 := (c66 h · u17)
    have u20 := (c69 h · u17)
    have u21 := (c72 h · u17)
    have u22 := (c75 h · u17)
    have u23 := (c281 h u6 · u22)
    have u24 := (c629 h u4 · u20 u21 u22)
    have u25 := (c732 h u0 · u10 u22 u21 u20 u19 u18)
    have u26 := yes (c286 h u23 u10 ·)
    have u27 := (c630 h u26 · u24)
    have u28 := (c595 h · u25)
    have u29 := (c596 h · u25)
    exact c635 h u27 u28 u29

theorem c763 : E m 3 5 6 → E m 2 5 6 → E m 0 5 7 → False :=
  by
    intro a0 a1 a2
    have u0 := (c118 h a1 ·)
    have u1 := (c41 h a2 ·)
    have u2 := yes (c161 h · u1)
    have u3 := (c638 h a2 ·)
    have u4 := (c139 h a0 ·)
    have u5 := yes (c647 h a0 ·)
    have u6 := (c166 h · u4)
    have u7 := yes (c644 h a1 u5 ·)
    have u8 := (c164 h · u6 u0)
    have u9 := (c643 h · u7 u3)
    exact c162 h u2 u8 u9

theorem c764 : ¬ E m 0 4 6 → ¬ W m 176 2 6 → W m 400 2 6 → ¬ W m 64 2 6 → ¬ E m 1 6 7 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c760 h · a5)
    have u1 := (c41 h u0 ·)
    have u2 := (c38 h · u0)
    have u3 := (c27 h · u0)
    have u4 := (c25 h · u0)
    have u5 := (c215 h · a0 u3)
    have u6 := yes (c221 h u5 a2 · a5)
    have u7 := (c82 h u6 ·)
    have u8 := (c567 h u6 a1 ·)
    have u9 := (c251 h · a3 a4 u7)
    have u10 := yes (c562 h u8 u4 a0 u2 ·)
    have u11 := yes (c249 h u9 u1 ·)
    exact c45 h u10 u11

theorem c765 : ¬ E m 1 6 7 → E m 2 5 6 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c760 h · a2)
    have u1 := (c763 h · a1 u0)
    have u2 := (c27 h · u0)
    have u3 := (c154 h · u2)
    have u4 := (c156 h u3 · a2)
    have u5 := (c157 h a1 · u4)
    have u6 := (c119 h a1 ·)
    have u7 := (c118 h a1 ·)
    have u8 := (c110 h · a1)
    have u9 := (c41 h u0 ·)
    have u10 := yes (c161 h · u9)
    have u11 := (c25 h · u0)
    have u12 := (c214 h · u11)
    have u13 := (c148 h · u11)
    have u14 := (c22 h · u0)
    have u15 := (c12 h · u0)
    have u16 := (c18 h · u0)
    have u17 := (c15 h · u0)
    have u18 := (c654 h · u15 u17 u16 u14 u11)
    have u19 := (c688 h u0 ·)
    have u20 := yes (c558 h u0 ·)
    have u21 := (c515 h u0 ·)
    have u22 := (c42 h u0 ·)
    have u23 := (c28 h u0 ·)
    have u24 := (c735 h · a2)
    have u25 := yes (c162 h u10 · a0)
    have u26 := yes (c164 h u25 · u7)
    have u27 := yes (c166 h u26 ·)
    have u28 := (c137 h · u27)
    have u29 := (c254 h u27 ·)
    have u30 := yes (c348 h u27 ·)
    have u31 := yes (c539 h u27 ·)
    have u32 := (c553 h u27 ·)
    have u33 := yes (c230 h · u28 u1)
    have u34 := (c252 h · u29 u7 u6)
    have u35 := yes (c711 h u19 u5 u30 a0 u7 ·)
    have u36 := (c551 h a1 u32 ·)
    have u37 := (c149 h · u35 u13)
    have u38 := yes (c151 h u35 · u8)
    have u39 := (c529 h u21 · u37)
    have u40 := (c220 h u12 · u37)
    have u41 := yes (c152 h u38 ·)
    have u42 := yes (c532 h a1 u31 u39 ·)
    have u43 := yes (c223 h a1 u33 u40 ·)
    have u44 := (c583 h u41 ·)
    have u45 := yes (c662 h u41 ·)
    have u46 := yes (c719 h a1 · u45 u8)
    have u47 := (c751 h · u46 u18 u37)
    have u48 := yes (c575 h u20 · a2 u24 u47)
    have u49 := (c579 h a1 u44 u48 ·)
    have u50 := yes (c764 h · u49 u43 u34 a0 a2)
    have u51 := (c10 h u50 ·)
    have u52 := (c32 h u50 ·)
    have u53 := yes (c543 h u50 ·)
    have u54 := (c522 h · u51 u23 u52 u22)
    have u55 := yes (c549 h u53 u36 a0 ·)
    exact c527 h u55 u42 u54

theorem c766 : W m 176 3 5 → ¬ W m 424 3 5 → ¬ E m 3 5 7 → ¬ E m 3 5 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c583 h · a0)
    have u1 := yes (c584 h a0 a3 a2 ·)
    have u2 := yes (c469 h a1 · u0)
    exact c131 h u2 u1

theorem c767 : ¬ W m 176 2 5 → E m 2 5 6 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c110 h · a1)
    have u1 := yes (c760 h · a2)
    have u2 := (c25 h · u1)
    have u3 := (c22 h · u1)
    have u4 := (c12 h · u1)
    have u5 := (c18 h · u1)
    have u6 := (c15 h · u1)
    have u7 := (c654 h · u4 u6 u5 u3 u2)
    have u8 := yes (c558 h u1 ·)
    have u9 := (c270 h u1 ·)
    have u10 := (c735 h · a2)
    have u11 := (c566 h · a0 u8)
    have u12 := yes (c575 h u8 a0 a2 u10 ·)
    have u13 := (c281 h u9 · u11)
    have u14 := (c751 h u12 · u7 u11)
    have u15 := (c286 h u13 · u0)
    have u16 := (c719 h a1 u14 · u0)
    have u17 := yes (c289 h u15 ·)
    exact c662 h u17 u16

theorem c768 : W m 176 2 6 → E m 2 5 6 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c767 h · a1 a2)
    have u1 := yes (c760 h · a2)
    have u2 := (c638 h u1 ·)
    have u3 := yes (c765 h · a1 a2)
    have u4 := (c643 h u3 · u2)
    have u5 := (c644 h a1 · u4)
    have u6 := (c649 h · u5)
    have u7 := (c81 h · u3)
    have u8 := (c78 h · u3)
    have u9 := (c763 h · a1 u1)
    have u10 := (c27 h · u1)
    have u11 := yes (c573 h u3 a0 ·)
    have u12 := yes (c579 h a1 · u0 a0)
    have u13 := yes (c564 h u11 · u10)
    have u14 := yes (c766 h u12 · u6 u9)
    have u15 := (c446 h u13 ·)
    have u16 := yes (c463 h a1 u14 ·)
    exact c458 h u15 u16 u8 u7 a2

theorem c769 : E m 2 5 6 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1
    have u0 := yes (c760 h · a1)
    have u1 := yes (c667 h u0 ·)
    have u2 := yes (c666 h u0 ·)
    have u3 := yes (c559 h u0 ·)
    have u4 := (c38 h · u0)
    have u5 := (c27 h · u0)
    have u6 := (c25 h · u0)
    have u7 := (c110 h · a0)
    have u8 := (c115 h · a0)
    have u9 := yes (c765 h · a0 a1)
    have u10 := (c78 h · u9)
    have u11 := (c81 h · u9)
    have u12 := (c768 h · a0 a1)
    have u13 := (c574 h u9 u12 · u3)
    have u14 := (c556 h · u13)
    have u15 := (c195 h · u14 u5)
    have u16 := (c295 h · u14 u5)
    have u17 := (c201 h u15 · u11 a1)
    have u18 := (c304 h u16 · u11 a1)
    have u19 := (c204 h a0 · u17)
    have u20 := yes (c211 h u19 ·)
    have u21 := (c227 h u20 ·)
    have u22 := yes (c376 h u20 ·)
    have u23 := (c681 h u20 ·)
    have u24 := (c224 h · u21 u7 u8)
    have u25 := yes (c370 h a0 u22 ·)
    have u26 := yes (c742 h u6 u4 u14 u18 · u24)
    have u27 := yes (c364 h · u25 u10 u11 a1)
    have u28 := yes (c672 h u26 · u2)
    have u29 := yes (c353 h u27 · u14 u5)
    have u30 := (c679 h a0 u23 u28 ·)
    have u31 := yes (c664 h u29 ·)
    exact c676 h u9 u30 u31 u1

theorem c770 : ¬ E m 1 5 6 → False :=
  by
    intro a0
    have u0 := (c735 h · a0)
    have u1 := yes (c760 h · a0)
    have u2 := (c27 h · u1)
    have u3 := (c41 h u1 ·)
    have u4 := (c270 h u1 ·)
    have u5 := yes (c427 h u1 ·)
    have u6 := yes (c428 h u1 ·)
    have u7 := yes (c153 h · u2)
    have u8 := yes (c161 h · u3)
    have u9 := yes (c155 h u7 · a0)
    have u10 := (c769 h · a0)
    have u11 := yes (c158 h u9 · u10)
    have u12 := yes (c762 h u10 · a0)
    have u13 := yes (c159 h u11 ·)
    have u14 := (c121 h u12 ·)
    have u15 := (c139 h u13 ·)
    have u16 := yes (c287 h u13 ·)
    have u17 := (c442 h u13 ·)
    have u18 := (c166 h · u15)
    have u19 := yes (c285 h u12 u16 ·)
    have u20 := (c164 h · u18 u14)
    have u21 := yes (c281 h u4 u19 ·)
    have u22 := yes (c162 h u8 u20 ·)
    have u23 := (c75 h u21 ·)
    have u24 := yes (c435 h u22 · u6)
    have u25 := yes (c436 h u5 · a0 u0 u23)
    exact c439 h u12 u17 u25 u24

theorem c771 : E m 1 0 5 → False :=
  by
    intro a0
    have u0 := yes (c770 h ·)
    exact c61 h a0 u0

theorem c772 : E m 1 1 5 → False :=
  by
    intro a0
    have u0 := yes (c770 h ·)
    exact c64 h a0 u0

theorem c773 : E m 1 2 5 → False :=
  by
    intro a0
    have u0 := yes (c770 h ·)
    exact c67 h a0 u0

theorem c774 : E m 1 3 5 → False :=
  by
    intro a0
    have u0 := yes (c770 h ·)
    exact c70 h a0 u0

theorem c775 : E m 1 4 5 → False :=
  by
    intro a0
    have u0 := yes (c770 h ·)
    exact c73 h a0 u0

theorem c776 : E m 1 5 7 → False :=
  by
    intro a0
    have u0 := yes (c770 h ·)
    exact c76 h u0 a0

theorem c777 : E m 1 4 6 → False :=
  by
    intro a0
    have u0 := yes (c770 h ·)
    exact c80 h a0 u0

theorem c778 : E m 1 6 7 → False :=
  by
    intro a0
    have u0 := yes (c770 h ·)
    exact c83 h u0 a0

theorem c779 : E m 1 6 8 → False :=
  by
    intro a0
    have u0 := yes (c770 h ·)
    exact c84 h u0 a0

theorem c780 : E m 2 5 7 → E m 0 5 8 → False :=
  by
    intro a0 a1
    have u0 := (c774 h ·)
    have u1 := (c775 h ·)
    have u2 := (c602 h a1 ·)
    have u3 := (c613 h u2 · u0 u1)
    have u4 := (c472 h a1 ·)
    have u5 := (c479 h u4 · u1)
    have u6 := (c481 h a0 · u5)
    have u7 := (c617 h a0 · u3)
    have u8 := yes (c484 h u6 ·)
    exact c620 h u8 u7

theorem c781 : E m 3 4 5 → ¬ W m 176 2 6 → ¬ E m 2 5 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c778 h ·)
    have u1 := (c779 h ·)
    have u2 := yes (c770 h ·)
    have u3 := (c777 h ·)
    have u4 := (c775 h ·)
    have u5 := (c570 h u2 a1 ·)
    have u6 := (c558 h · u5)
    have u7 := (c576 h · a1 u0 u1)
    have u8 := (c557 h · u7)
    have u9 := yes (c563 h u5 u8 u6 ·)
    have u10 := (c780 h · u9)
    have u11 := (c47 h u9 ·)
    have u12 := yes (c521 h · u11)
    have u13 := (c44 h · u9)
    have u14 := yes (c294 h · u8 u6)
    have u15 := yes (c299 h u2 · u14)
    have u16 := (c556 h · u7)
    have u17 := (c215 h · u16 u8)
    have u18 := (c555 h · u5)
    have u19 := (c214 h · u18)
    have u20 := (c217 h u2 · u19 u17)
    have u21 := yes (c170 h · u8 u6)
    have u22 := (c126 h a0 ·)
    have u23 := (c132 h a0 ·)
    have u24 := (c311 h a0 ·)
    have u25 := (c537 h a0 ·)
    have u26 := (c747 h a0 ·)
    have u27 := yes (c230 h · u22 u23)
    have u28 := (c182 h · u26 a2 u10)
    have u29 := yes (c226 h u20 u27 · a2)
    have u30 := (c173 h u2 u28 u21 ·)
    have u31 := (c305 h u29 u24 · u15)
    have u32 := yes (c171 h u30 ·)
    have u33 := (c39 h · u32)
    have u34 := yes (c517 h u32 ·)
    have u35 := yes (c293 h · u18 u16 u33)
    have u36 := yes (c519 h · u18 u16 u33 u13)
    have u37 := yes (c525 h u2 · u34)
    have u38 := yes (c301 h u35 u31 u4 u3 ·)
    have u39 := (c531 h u29 u25 · u37)
    exact c523 h u38 u39 u36 u12

theorem c782 : ¬ W m 176 2 6 → ¬ E m 2 5 6 → False :=
  by
    intro a0 a1
    have u0 := yes (c770 h ·)
    have u1 := (c779 h ·)
    have u2 := (c778 h ·)
    have u3 := (c771 h ·)
    have u4 := (c772 h ·)
    have u5 := (c773 h ·)
    have u6 := (c775 h ·)
    have u7 := (c774 h ·)
    have u8 := (c570 h u0 a0 ·)
    have u9 := (c576 h · a0 u2 u1)
    have u10 := (c555 h · u8)
    have u11 := (c558 h · u8)
    have u12 := (c557 h · u9)
    have u13 := yes (c147 h · u10)
    have u14 := yes (c563 h u8 u12 u11 ·)
    have u15 := yes (c150 h u13 · u6)
    have u16 := (c602 h u14 ·)
    have u17 := (c613 h u16 · u7 u6)
    have u18 := (c781 h · a0 a1)
    have u19 := (c152 h · u18)
    have u20 := yes (c484 h · u18)
    have u21 := yes (c151 h u15 u19 ·)
    have u22 := (c727 h u14 · u20 u6 u7 u5 u4 u3)
    have u23 := (c614 h u21 · u17)
    have u24 := (c596 h · u22)
    exact c623 h u23 u24

theorem c783 : E m 0 5 8 → E m 2 4 5 → W m 240 3 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c771 h ·)
    have u1 := (c772 h ·)
    have u2 := (c773 h ·)
    have u3 := (c775 h ·)
    have u4 := (c774 h ·)
    have u5 := (c602 h a0 ·)
    have u6 := (c727 h a0 · a2 u3 u4 u2 u1 u0)
    have u7 := (c613 h u5 · u4 u3)
    have u8 := (c596 h · u6)
    have u9 := (c614 h a1 · u7)
    exact c623 h u9 u8

theorem c784 : ¬ W m 248 2 5 → W m 160 2 6 → W m 248 1 5 → ¬ E m 0 5 7 → ¬ E m 0 5 6 → E m 2 4 5 → ¬ W m 80 1 5 → ¬ W m 400 1 5 → ¬ E m 2 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := yes (c770 h ·)
    have u1 := (c776 h ·)
    have u2 := (c778 h ·)
    have u3 := yes (c691 h · a4 a3)
    have u4 := yes (c695 h u0 · u3)
    have u5 := yes (c170 h · a4 a3)
    have u6 := yes (c174 h u0 · u5)
    have u7 := (c111 h a5 ·)
    have u8 := (c96 h a5 ·)
    have u9 := (c610 h u0 a0 a2 ·)
    have u10 := (c614 h a5 · a0)
    have u11 := (c601 h · u9)
    have u12 := (c603 h · u9)
    have u13 := (c621 h · u10)
    have u14 := (c622 h · u10)
    have u15 := (c215 h · u11 a4)
    have u16 := yes (c171 h · u12)
    have u17 := yes (c692 h · u12)
    have u18 := yes (c607 h u9 u12 ·)
    have u19 := (c217 h u0 · a7 u15)
    have u20 := yes (c173 h u0 · u5 u16)
    have u21 := yes (c694 h u0 · u3 u17)
    have u22 := (c48 h u18 ·)
    have u23 := (c488 h u18 ·)
    have u24 := (c226 h u19 · u8 a8)
    have u25 := yes (c182 h u20 · a8 u7)
    have u26 := yes (c702 h u21 · a8 u7)
    have u27 := yes (c432 h · u22)
    have u28 := (c495 h u0 · a6 u23)
    have u29 := yes (c230 h u24 u13 ·)
    have u30 := (c186 h u29 u25 ·)
    have u31 := (c135 h u29 ·)
    have u32 := (c139 h u29 ·)
    have u33 := (c443 h u29 ·)
    have u34 := yes (c705 h u29 ·)
    have u35 := yes (c183 h u6 u30 ·)
    have u36 := yes (c503 h · u14 u31 u32)
    have u37 := yes (c710 h · u4 u26 u34)
    have u38 := yes (c501 h u35 u36 u28 ·)
    have u39 := (c440 h u35 u33 a1 ·)
    have u40 := yes (c437 h u27 u39 ·)
    have u41 := (c86 h · u40)
    have u42 := (c87 h · u40)
    have u43 := (c88 h · u40)
    have u44 := (c90 h · u40)
    have u45 := yes (c497 h u40 u38 ·)
    have u46 := yes (c699 h · u37 u41 u42 u43 u44 u1 u2)
    have u47 := yes (c492 h u45 · a3 u12)
    exact c686 h u47 u46

theorem c785 : ¬ E m 3 5 6 → W m 304 1 5 → ¬ E m 0 5 7 → ¬ W m 288 3 5 → E m 2 4 5 → ¬ E m 0 4 5 → ¬ E m 2 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c777 h ·)
    have u1 := (c775 h ·)
    have u2 := yes (c770 h ·)
    have u3 := (c776 h ·)
    have u4 := (c778 h ·)
    have u5 := (c111 h a4 ·)
    have u6 := yes (c190 h · a0)
    have u7 := (c229 h · a0)
    have u8 := (c222 h a4 u7 ·)
    have u9 := (c218 h · u8 u1 u0)
    have u10 := yes (c213 h u9 a5 ·)
    have u11 := (c31 h u10 ·)
    have u12 := yes (c291 h u10 ·)
    have u13 := (c172 h · a2 u11)
    have u14 := (c234 h · a2 u11)
    have u15 := yes (c298 h u2 · a1 u12)
    have u16 := (c179 h u13 · u3 u4)
    have u17 := (c239 h u14 · u3 u4)
    have u18 := yes (c309 h u15 · a6 u5)
    have u19 := (c181 h · u6 u16)
    have u20 := yes (c314 h u18 a0 ·)
    have u21 := (c244 h u17 · u5 u19)
    exact c247 h u20 a3 u21

theorem c786 : ¬ E m 0 5 7 → ¬ E m 0 5 6 → ¬ E m 0 5 8 → E m 2 4 5 → ¬ E m 0 4 5 → ¬ E m 2 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c770 h ·)
    have u1 := (c775 h ·)
    have u2 := (c777 h ·)
    have u3 := (c233 h · a1)
    have u4 := (c235 h u0 · u3)
    have u5 := (c242 h u4 ·)
    have u6 := (c112 h a3 ·)
    have u7 := (c111 h a3 ·)
    have u8 := (c490 h · a4)
    have u9 := (c214 h · a4)
    have u10 := yes (c294 h · a1 a0)
    have u11 := yes (c232 h · a1 a0)
    have u12 := yes (c431 h · a1 a0 a2)
    have u13 := yes (c606 h · a1 a0 a2)
    have u14 := yes (c412 h · a1 a0 a2)
    have u15 := yes (c236 h u0 · u11)
    have u16 := yes (c433 h u0 · u12)
    have u17 := yes (c415 h u0 · u14)
    have u18 := yes (c784 h · u16 u13 a0 a1 a3 u8 u9 a5)
    have u19 := yes (c609 h u0 u18 ·)
    have u20 := (c604 h · u19)
    have u21 := yes (c785 h · u10 a0 u5 a3 a4 a5)
    have u22 := (c246 h u21 ·)
    have u23 := (c390 h u21 ·)
    have u24 := (c425 h u21 ·)
    have u25 := (c426 h u21 ·)
    have u26 := yes (c243 h u15 u22 ·)
    have u27 := (c385 h a3 u23 ·)
    have u28 := (c424 h · u24 a5 u7 u6)
    have u29 := (c423 h u26 u25 u17 ·)
    have u30 := (c414 h u0 u28 u14 ·)
    have u31 := yes (c413 h u30 · u20)
    have u32 := (c31 h · u31)
    have u33 := (c39 h · u31)
    have u34 := yes (c411 h u31 ·)
    have u35 := yes (c380 h · a4 u32 u33)
    have u36 := yes (c421 h u34 u29 ·)
    have u37 := yes (c383 h u35 u27 u1 u2 ·)
    exact c90 h u37 u36

theorem c787 : E m 0 5 7 → E m 2 4 5 → W m 368 3 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c771 h ·)
    have u1 := (c772 h ·)
    have u2 := (c773 h ·)
    have u3 := (c774 h ·)
    have u4 := (c775 h ·)
    have u5 := yes (c770 h ·)
    have u6 := (c624 h a0 ·)
    have u7 := (c732 h a0 · a2 u4 u3 u2 u1 u0)
    have u8 := (c626 h u5 · u6)
    have u9 := (c595 h · u7)
    have u10 := (c596 h · u7)
    have u11 := (c630 h a1 · u8)
    exact c635 h u11 u9 u10

theorem c788 : ¬ E m 0 4 5 → ¬ E m 3 4 5 → ¬ E m 2 5 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c771 h ·)
    have u1 := (c772 h ·)
    have u2 := (c774 h ·)
    have u3 := (c775 h ·)
    have u4 := (c773 h ·)
    have u5 := yes (c770 h ·)
    have u6 := yes (c484 h · a1)
    have u7 := yes (c289 h · a1)
    have u8 := yes (c211 h · a1)
    have u9 := (c152 h · a1)
    have u10 := yes (c147 h · a0)
    have u11 := yes (c150 h u10 · u3)
    have u12 := yes (c151 h u11 u9 ·)
    have u13 := (c783 h · u12 u6)
    have u14 := (c787 h · u12 u7)
    have u15 := yes (c786 h u14 · u13 u12 a0 a2)
    have u16 := (c351 h u15 ·)
    have u17 := (c728 h u15 · u8 u3 u2 u4 u1 u0)
    have u18 := (c358 h u5 · u16)
    have u19 := (c596 h · u17)
    have u20 := (c365 h u12 · u18)
    exact c377 h u20 u19

theorem c789 : ¬ E m 3 3 4 → ¬ E m 3 4 5 → ¬ E m 2 5 6 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c770 h ·)
    have u1 := (c776 h ·)
    have u2 := (c778 h ·)
    have u3 := yes (c211 h · a1)
    have u4 := yes (c788 h · a1 a2)
    have u5 := (c24 h u4 ·)
    have u6 := (c6 h u4 ·)
    have u7 := (c195 h · u6 u5)
    have u8 := (c197 h u0 · u7)
    have u9 := yes (c206 h u8 u3 ·)
    have u10 := (c112 h u9 ·)
    have u11 := (c111 h u9 ·)
    have u12 := (c233 h · u5)
    have u13 := (c235 h u0 · u12)
    have u14 := (c242 h u13 ·)
    have u15 := yes (c328 h u4 ·)
    have u16 := yes (c336 h u0 · u15)
    have u17 := (c26 h u4 ·)
    have u18 := (c25 h u4 ·)
    have u19 := yes (c412 h · u5 u18 u17)
    have u20 := yes (c170 h · u5 u18)
    have u21 := yes (c377 h · a0)
    have u22 := yes (c623 h · a0)
    have u23 := yes (c365 h u9 u21 ·)
    have u24 := yes (c614 h u9 u22 ·)
    have u25 := yes (c359 h u0 u23 ·)
    have u26 := yes (c609 h u0 u24 ·)
    have u27 := yes (c353 h u25 · u6 u5)
    have u28 := (c604 h · u26)
    have u29 := (c29 h u27 ·)
    have u30 := yes (c413 h · u29 u28)
    have u31 := yes (c171 h · u29)
    have u32 := yes (c333 h · u29)
    have u33 := (c234 h · u18 u29)
    have u34 := yes (c414 h u0 · u19 u30)
    have u35 := yes (c173 h u0 · u20 u31)
    have u36 := yes (c335 h u0 · u15 u32)
    have u37 := (c239 h u33 · u1 u2)
    have u38 := yes (c424 h u34 · a2 u11 u10)
    have u39 := yes (c182 h u35 · a2 u11)
    have u40 := yes (c344 h u36 · a2 u11)
    have u41 := (c425 h · u38)
    have u42 := yes (c189 h u39 u41 ·)
    have u43 := (c347 h u42 u40 ·)
    have u44 := yes (c247 h u42 u14 ·)
    have u45 := (c342 h · u43 u16)
    exact c244 h u37 u44 u11 u45

theorem c790 : E m 0 3 6 → W m 471 2 4 → ¬ W m 368 3 4 → E m 2 4 5 → ¬ W m 471 1 4 → W m 368 1 5 → W m 368 1 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c770 h ·)
    have u1 := (c775 h ·)
    have u2 := (c777 h ·)
    have u3 := (c0 h · a0)
    have u4 := (c1 h · a0)
    have u5 := (c2 h · a0)
    have u6 := (c29 h a0 ·)
    have u7 := (c588 h · u3 u4 u5)
    have u8 := yes (c273 h · u6)
    have u9 := (c590 h · a1 u7 a4)
    have u10 := yes (c277 h u0 · a5 u8)
    have u11 := (c283 h a3 a2 · u10)
    have u12 := yes (c280 h a6 u11 u1 u2 ·)
    have u13 := (c50 h · u12)
    have u14 := (c52 h · u12)
    have u15 := (c54 h · u12)
    exact c591 h a4 a1 u13 u14 u15 u9

theorem c791 : ¬ E m 3 4 5 → ¬ E m 2 5 6 → False :=
  by
    intro a0 a1
    have u0 := (c777 h ·)
    have u1 := (c775 h ·)
    have u2 := yes (c770 h ·)
    have u3 := yes (c211 h · a0)
    have u4 := yes (c788 h · a0 a1)
    have u5 := (c6 h u4 ·)
    have u6 := (c24 h u4 ·)
    have u7 := yes (c267 h u4 ·)
    have u8 := yes (c268 h u4 ·)
    have u9 := (c445 h u4 ·)
    have u10 := yes (c470 h u4 ·)
    have u11 := yes (c471 h u4 ·)
    have u12 := (c587 h u4 ·)
    have u13 := (c195 h · u5 u6)
    have u14 := (c197 h u2 · u13)
    have u15 := yes (c206 h u14 u3 ·)
    have u16 := yes (c789 h · a0 a1)
    have u17 := (c122 h u16 ·)
    have u18 := (c123 h u16 ·)
    have u19 := (c124 h u16 ·)
    have u20 := (c125 h u16 ·)
    have u21 := yes (c596 h u16 ·)
    have u22 := yes (c469 h · u17 a0)
    have u23 := (c288 h · a0 u18 u19)
    have u24 := (c483 h · a0 u18 u19 u20)
    have u25 := yes (c593 h u15 u21 ·)
    have u26 := (c790 h · u25 u23 u15 u12 u8 u7)
    have u27 := (c450 h · u26 u5 u6)
    have u28 := (c455 h u2 · u27)
    have u29 := yes (c461 h u15 u22 · u28)
    have u30 := yes (c457 h u9 u29 ·)
    have u31 := (c56 h u30 ·)
    have u32 := (c57 h u30 ·)
    have u33 := yes (c280 h u7 · u1 u0 u31)
    have u34 := yes (c478 h u10 · u1 u0 u31 u32)
    have u35 := (c283 h u15 u23 u33 ·)
    have u36 := (c480 h u15 u24 u34 ·)
    have u37 := (c277 h u2 u35 u8 ·)
    have u38 := (c475 h u2 u36 u11 ·)
    have u39 := yes (c273 h u37 ·)
    exact c473 h u39 u38

theorem c792 : E m 2 4 5 → E m 3 4 5 → False :=
  by
    intro a0 a1
    have u0 := (c773 h ·)
    have u1 := (c772 h ·)
    have u2 := (c771 h ·)
    have u3 := (c774 h ·)
    have u4 := (c775 h ·)
    have u5 := yes (c770 h ·)
    have u6 := yes (c661 h a1 ·)
    have u7 := yes (c512 h a1 ·)
    have u8 := yes (c326 h a1 ·)
    have u9 := yes (c658 h a0 u6 ·)
    have u10 := yes (c324 h a0 u8 ·)
    have u11 := yes (c510 h a0 u7 ·)
    have u12 := yes (c657 h · u9 u2 u1 u0 u3 u4)
    have u13 := yes (c708 h u5 · u4 u11 u10)
    exact c653 h u13 u12

theorem c793 : E m 0 6 7 → E m 0 4 5 → ¬ E m 0 5 6 → ¬ E m 2 5 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c770 h ·)
    have u1 := yes (c514 h a1 ·)
    have u2 := (c6 h a1 ·)
    have u3 := yes (c791 h · a3)
    have u4 := (c792 h · u3)
    have u5 := yes (c634 h u3 ·)
    have u6 := (c538 h u3 ·)
    have u7 := yes (c376 h u3 ·)
    have u8 := (c29 h · a0)
    have u9 := yes (c517 h a0 ·)
    have u10 := (c625 h a0 ·)
    have u11 := (c353 h · u8 u2 a2)
    have u12 := yes (c524 h u0 · u1 u9)
    have u13 := (c627 h u0 · u10)
    have u14 := (c359 h u0 · u11)
    have u15 := (c633 h · u5 u13)
    have u16 := yes (c373 h u14 u7 · u4)
    have u17 := yes (c534 h u12 u6 a3 u15 ·)
    exact c109 h u16 u17

theorem c794 : E m 0 4 5 → ¬ E m 0 5 6 → ¬ E m 2 5 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c773 h ·)
    have u1 := (c772 h ·)
    have u2 := (c775 h ·)
    have u3 := (c771 h ·)
    have u4 := (c774 h ·)
    have u5 := yes (c770 h ·)
    have u6 := yes (c791 h · a2)
    have u7 := (c792 h · u6)
    have u8 := (c747 h u6 ·)
    have u9 := yes (c662 h u6 ·)
    have u10 := (c25 h a0 ·)
    have u11 := (c653 h a0 ·)
    have u12 := yes (c170 h · a1 u10)
    have u13 := (c657 h u11 · u3 u1 u0 u4 u2)
    have u14 := (c793 h · a0 a1 a2)
    have u15 := yes (c171 h · u14)
    have u16 := yes (c173 h u5 · u12 u15)
    have u17 := yes (c182 h u16 u8 a2 ·)
    have u18 := (c99 h · u17)
    have u19 := (c102 h · u17)
    have u20 := (c105 h · u17)
    have u21 := (c108 h · u17)
    exact c660 h u13 u9 u18 u19 u20 u21 u7

theorem c795 : E m 2 5 7 → ¬ E m 0 4 5 → E m 3 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c775 h ·)
    have u1 := yes (c770 h ·)
    have u2 := (c792 h · a2)
    have u3 := yes (c513 h a2 ·)
    have u4 := yes (c327 h a2 ·)
    have u5 := (c102 h · a0)
    have u6 := (c105 h · a0)
    have u7 := (c108 h · a0)
    have u8 := yes (c511 h · u3 u5 u6 u7 u2)
    have u9 := yes (c325 h · u4 u6 u7 u2)
    exact c708 h u1 a1 u0 u8 u9

theorem c796 : ¬ E m 2 3 5 → ¬ W m 468 2 5 → W m 224 1 5 → ¬ E m 0 6 7 → ¬ E m 2 5 7 → ¬ E m 2 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c770 h ·)
    have u1 := yes (c791 h · a5)
    have u2 := (c792 h · u1)
    have u3 := (c133 h u1 ·)
    have u4 := (c132 h u1 ·)
    have u5 := (c134 h u1 ·)
    have u6 := (c409 h · u4 u3 u5)
    have u7 := yes (c620 h u1 ·)
    have u8 := yes (c327 h u1 ·)
    have u9 := yes (c325 h a1 u8 · a0 u2)
    have u10 := yes (c618 h · u7 a0 u2)
    have u11 := (c106 h u9 ·)
    have u12 := yes (c609 h u0 u10 ·)
    have u13 := (c406 h · u6 a5 a4 u11)
    have u14 := (c604 h · u12)
    have u15 := (c400 h u0 u13 a2 ·)
    exact c398 h u15 a3 u14

theorem c797 : ¬ E m 0 6 7 → ¬ E m 0 5 6 → ¬ E m 2 5 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c774 h ·)
    have u1 := (c773 h ·)
    have u2 := yes (c770 h ·)
    have u3 := (c777 h ·)
    have u4 := (c775 h ·)
    have u5 := yes (c791 h · a2)
    have u6 := (c747 h u5 ·)
    have u7 := (c794 h · a1 a2)
    have u8 := (c795 h · u7 u5)
    have u9 := (c182 h · u6 a2 u8)
    have u10 := (c520 h · u7)
    have u11 := (c133 h u5 ·)
    have u12 := (c132 h u5 ·)
    have u13 := (c134 h u5 ·)
    have u14 := (c409 h · u12 u11 u13)
    have u15 := (c126 h u5 ·)
    have u16 := yes (c541 h · u15 u12)
    have u17 := (c583 h u5 ·)
    have u18 := (c582 h u5 ·)
    have u19 := (c346 h u5 ·)
    have u20 := yes (c782 h · a2)
    have u21 := yes (c171 h · a0)
    have u22 := yes (c333 h · a0)
    have u23 := yes (c337 h u2 · u22)
    have u24 := (c173 h u2 u9 · u21)
    have u25 := yes (c170 h u24 a1 ·)
    have u26 := (c18 h · u25)
    have u27 := (c22 h · u25)
    have u28 := (c38 h · u25)
    have u29 := yes (c394 h u25 ·)
    have u30 := yes (c558 h u25 ·)
    have u31 := yes (c559 h u25 ·)
    have u32 := (c321 h · u26 u27 u7)
    have u33 := (c323 h u32 · u1 u0 u4)
    have u34 := yes (c796 h · u33 u29 a0 u8 a2)
    have u35 := (c109 h u34 ·)
    have u36 := (c406 h · u14 a2 u8 u35)
    have u37 := (c581 h · u17 a2 u8 u35)
    have u38 := (c400 h u2 u36 u29 ·)
    have u39 := (c569 h u2 u37 u30 ·)
    have u40 := yes (c398 h u38 a0 ·)
    have u41 := (c556 h · u39)
    have u42 := (c45 h · u40)
    have u43 := (c518 h u40 ·)
    have u44 := yes (c331 h · u7 u41 u28)
    have u45 := yes (c562 h · u7 u41 u28 u42)
    have u46 := (c526 h u2 · u10 u43)
    have u47 := yes (c535 h u46 u16 · a2)
    have u48 := (c578 h u47 u18 · u20)
    have u49 := (c340 h u47 u19 · u23)
    have u50 := (c568 h · u48 u45 u31)
    exact c338 h u44 u49 u4 u3 u50

theorem c798 : ¬ E m 0 5 6 → ¬ E m 2 5 6 → False :=
  by
    intro a0 a1
    have u0 := yes (c770 h ·)
    have u1 := yes (c791 h · a1)
    have u2 := (c792 h · u1)
    have u3 := (c133 h u1 ·)
    have u4 := (c132 h u1 ·)
    have u5 := (c134 h u1 ·)
    have u6 := (c409 h · u4 u3 u5)
    have u7 := yes (c376 h u1 ·)
    have u8 := yes (c782 h · a1)
    have u9 := (c794 h · a0 a1)
    have u10 := (c795 h · u9 u1)
    have u11 := yes (c797 h · a0 a1)
    have u12 := (c29 h · u11)
    have u13 := (c31 h · u11)
    have u14 := (c41 h · u11)
    have u15 := yes (c395 h u11 ·)
    have u16 := (c561 h u11 ·)
    have u17 := (c353 h · u12 u13 a0)
    have u18 := yes (c571 h u0 u8 · u16)
    have u19 := (c359 h u0 · u17)
    have u20 := (c560 h · u18)
    have u21 := yes (c373 h u19 u7 · u2)
    have u22 := yes (c397 h · a0 u14 u20)
    have u23 := (c109 h u21 ·)
    have u24 := yes (c400 h u0 · u22 u15)
    exact c406 h u24 u6 a1 u10 u23

theorem c799 : ¬ E m 2 5 6 → False :=
  by
    intro a0
    have u0 := (c775 h ·)
    have u1 := yes (c770 h ·)
    have u2 := yes (c791 h · a0)
    have u3 := (c792 h · u2)
    have u4 := yes (c798 h · a0)
    have u5 := (c24 h · u4)
    have u6 := yes (c167 h u4 ·)
    have u7 := yes (c168 h u4 ·)
    have u8 := (c746 h u3 · u4 u5 u0 a0)
    exact c173 h u1 u8 u6 u7

theorem c800 : E m 2 1 5 → False :=
  by
    intro a0
    have u0 := yes (c799 h ·)
    exact c101 h a0 u0

theorem c801 : E m 2 2 5 → False :=
  by
    intro a0
    have u0 := yes (c799 h ·)
    exact c104 h a0 u0

theorem c802 : E m 2 3 5 → False :=
  by
    intro a0
    have u0 := yes (c799 h ·)
    exact c107 h a0 u0

theorem c803 : E m 2 4 5 → False :=
  by
    intro a0
    have u0 := yes (c799 h ·)
    exact c110 h a0 u0

theorem c804 : ¬ E m 0 4 5 → False :=
  by
    intro a0
    have u0 := (c803 h ·)
    have u1 := (c802 h ·)
    have u2 := (c801 h ·)
    have u3 := (c800 h ·)
    have u4 := (c775 h ·)
    have u5 := yes (c770 h ·)
    have u6 := yes (c147 h · a0)
    have u7 := yes (c150 h u6 · u4)
    have u8 := yes (c151 h u7 · u0)
    have u9 := yes (c152 h u8 ·)
    have u10 := yes (c327 h u9 ·)
    have u11 := yes (c513 h u9 ·)
    have u12 := yes (c325 h · u10 u2 u1 u0)
    have u13 := yes (c511 h · u11 u3 u2 u1 u0)
    exact c708 h u5 a0 u4 u13 u12

theorem c805 : ¬ W m 272 1 5 → False :=
  by
    intro a0
    have u0 := yes (c804 h ·)
    exact c379 h u0 a0

theorem c806 : ¬ W m 16 1 5 → False :=
  by
    intro a0
    have u0 := yes (c804 h ·)
    exact c542 h u0 a0

theorem c807 : ¬ W m 272 2 6 → False :=
  by
    intro a0
    have u0 := yes (c805 h ·)
    have u1 := yes (c770 h ·)
    exact c382 h u1 a0 u0

theorem c808 : ¬ W m 16 2 6 → False :=
  by
    intro a0
    have u0 := yes (c806 h ·)
    have u1 := yes (c770 h ·)
    exact c547 h u1 a0 u0

theorem c809 : ¬ W m 272 3 6 → False :=
  by
    intro a0
    have u0 := yes (c807 h ·)
    have u1 := yes (c799 h ·)
    exact c388 h u1 a0 u0

theorem c810 : ¬ W m 16 3 6 → False :=
  by
    intro a0
    have u0 := yes (c808 h ·)
    have u1 := yes (c799 h ·)
    exact c551 h u1 a0 u0

theorem c811 : ¬ E m 3 6 7 → False :=
  by
    intro a0
    have u0 := yes (c809 h ·)
    exact c391 h u0 a0

theorem c812 : False :=
  by
    have u0 := yes (c811 h ·)
    have u1 := yes (c810 h ·)
    exact c553 h u0 u1

end DepthNineCase21

theorem Bounds.d9_prefix_21 : Bounds.d9_prefix_21.Statement := fun _ => DepthNineCase21.c812
