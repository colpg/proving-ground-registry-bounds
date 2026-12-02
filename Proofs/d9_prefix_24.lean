import Bounds.DepthNineStatements
open NinePrefix
namespace DepthNineCase24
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

private theorem finalYes {m : Layers} (h : (CompletesAt 24) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 24 x = r) (hi : i < 9) (one : outputOne x i) : W m r 4 i := by
  subst r
  exact (h x hx i hi).mpr one

private theorem finalNo {m : Layers} (h : (CompletesAt 24) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 24 x = r) (hi : i < 9) (zero : ¬ outputOne x i) : ¬ W m r 4 i := by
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
private theorem f0 (h : (CompletesAt 24) m) : ¬ W m 322 4 5 :=
  finalNo h (x := 261) (by decide) (by decide) (by decide) (by decide)

private theorem f1 (h : (CompletesAt 24) m) : W m 471 4 2 :=
  finalYes h (x := 471) (by decide) (by decide) (by decide) (by decide)

private theorem f2 (h : (CompletesAt 24) m) : W m 471 4 3 :=
  finalYes h (x := 471) (by decide) (by decide) (by decide) (by decide)

private theorem f3 (h : (CompletesAt 24) m) : W m 387 4 5 :=
  finalYes h (x := 387) (by decide) (by decide) (by decide) (by decide)

private theorem f4 (h : (CompletesAt 24) m) : W m 427 4 3 :=
  finalYes h (x := 427) (by decide) (by decide) (by decide) (by decide)

private theorem f5 (h : (CompletesAt 24) m) : W m 427 4 4 :=
  finalYes h (x := 427) (by decide) (by decide) (by decide) (by decide)

private theorem f6 (h : (CompletesAt 24) m) : ¬ W m 306 4 4 :=
  finalNo h (x := 281) (by decide) (by decide) (by decide) (by decide)

private theorem f7 (h : (CompletesAt 24) m) : W m 306 4 5 :=
  finalYes h (x := 281) (by decide) (by decide) (by decide) (by decide)

private theorem f8 (h : (CompletesAt 24) m) : ¬ W m 416 4 5 :=
  finalNo h (x := 11) (by decide) (by decide) (by decide) (by decide)

private theorem f9 (h : (CompletesAt 24) m) : ¬ W m 288 4 6 :=
  finalNo h (x := 9) (by decide) (by decide) (by decide) (by decide)

private theorem f10 (h : (CompletesAt 24) m) : W m 474 4 3 :=
  finalYes h (x := 190) (by decide) (by decide) (by decide) (by decide)

private theorem f11 (h : (CompletesAt 24) m) : ¬ W m 272 4 6 :=
  finalNo h (x := 17) (by decide) (by decide) (by decide) (by decide)

private theorem f12 (h : (CompletesAt 24) m) : ¬ W m 290 4 5 :=
  finalNo h (x := 265) (by decide) (by decide) (by decide) (by decide)

private theorem f13 (h : (CompletesAt 24) m) : W m 440 4 4 :=
  finalYes h (x := 59) (by decide) (by decide) (by decide) (by decide)

private theorem f14 (h : (CompletesAt 24) m) : W m 440 4 5 :=
  finalYes h (x := 59) (by decide) (by decide) (by decide) (by decide)

private theorem f15 (h : (CompletesAt 24) m) : ¬ W m 16 4 7 :=
  finalNo h (x := 16) (by decide) (by decide) (by decide) (by decide)

private theorem f16 (h : (CompletesAt 24) m) : W m 466 4 4 :=
  finalYes h (x := 151) (by decide) (by decide) (by decide) (by decide)

private theorem f17 (h : (CompletesAt 24) m) : W m 443 4 2 :=
  finalYes h (x := 443) (by decide) (by decide) (by decide) (by decide)

private theorem f18 (h : (CompletesAt 24) m) : W m 214 4 4 :=
  finalYes h (x := 214) (by decide) (by decide) (by decide) (by decide)

private theorem f19 (h : (CompletesAt 24) m) : W m 214 4 5 :=
  finalYes h (x := 214) (by decide) (by decide) (by decide) (by decide)

private theorem f20 (h : (CompletesAt 24) m) : ¬ W m 488 4 3 :=
  finalNo h (x := 47) (by decide) (by decide) (by decide) (by decide)

private theorem f21 (h : (CompletesAt 24) m) : ¬ W m 456 4 4 :=
  finalNo h (x := 46) (by decide) (by decide) (by decide) (by decide)

private theorem f22 (h : (CompletesAt 24) m) : W m 456 4 5 :=
  finalYes h (x := 46) (by decide) (by decide) (by decide) (by decide)

private theorem f23 (h : (CompletesAt 24) m) : W m 434 4 4 :=
  finalYes h (x := 155) (by decide) (by decide) (by decide) (by decide)

private theorem f24 (h : (CompletesAt 24) m) : W m 419 4 4 :=
  finalYes h (x := 395) (by decide) (by decide) (by decide) (by decide)

private theorem f25 (h : (CompletesAt 24) m) : W m 419 4 5 :=
  finalYes h (x := 395) (by decide) (by decide) (by decide) (by decide)

private theorem f26 (h : (CompletesAt 24) m) : W m 402 4 5 :=
  finalYes h (x := 147) (by decide) (by decide) (by decide) (by decide)

private theorem f27 (h : (CompletesAt 24) m) : ¬ W m 402 4 4 :=
  finalNo h (x := 147) (by decide) (by decide) (by decide) (by decide)

private theorem f28 (h : (CompletesAt 24) m) : W m 468 4 4 :=
  finalYes h (x := 87) (by decide) (by decide) (by decide) (by decide)

private theorem f29 (h : (CompletesAt 24) m) : ¬ W m 400 4 5 :=
  finalNo h (x := 19) (by decide) (by decide) (by decide) (by decide)

private theorem f30 (h : (CompletesAt 24) m) : W m 400 4 6 :=
  finalYes h (x := 19) (by decide) (by decide) (by decide) (by decide)

private theorem f31 (h : (CompletesAt 24) m) : W m 472 4 4 :=
  finalYes h (x := 62) (by decide) (by decide) (by decide) (by decide)

private theorem f32 (h : (CompletesAt 24) m) : ¬ W m 144 4 6 :=
  finalNo h (x := 18) (by decide) (by decide) (by decide) (by decide)

private theorem f33 (h : (CompletesAt 24) m) : W m 458 4 4 :=
  finalYes h (x := 174) (by decide) (by decide) (by decide) (by decide)

private theorem f34 (h : (CompletesAt 24) m) : W m 458 4 5 :=
  finalYes h (x := 174) (by decide) (by decide) (by decide) (by decide)

private theorem f35 (h : (CompletesAt 24) m) : ¬ W m 500 4 2 :=
  finalNo h (x := 95) (by decide) (by decide) (by decide) (by decide)

private theorem f36 (h : (CompletesAt 24) m) : ¬ W m 336 4 5 :=
  finalNo h (x := 21) (by decide) (by decide) (by decide) (by decide)

private theorem f37 (h : (CompletesAt 24) m) : ¬ W m 432 4 4 :=
  finalNo h (x := 27) (by decide) (by decide) (by decide) (by decide)

private theorem f38 (h : (CompletesAt 24) m) : W m 432 4 5 :=
  finalYes h (x := 27) (by decide) (by decide) (by decide) (by decide)

private theorem f39 (h : (CompletesAt 24) m) : W m 467 4 4 :=
  finalYes h (x := 407) (by decide) (by decide) (by decide) (by decide)

private theorem f40 (h : (CompletesAt 24) m) : W m 467 4 5 :=
  finalYes h (x := 407) (by decide) (by decide) (by decide) (by decide)

private theorem f41 (h : (CompletesAt 24) m) : ¬ W m 304 4 5 :=
  finalNo h (x := 25) (by decide) (by decide) (by decide) (by decide)

private theorem f42 (h : (CompletesAt 24) m) : ¬ W m 130 4 6 :=
  finalNo h (x := 130) (by decide) (by decide) (by decide) (by decide)

private theorem f43 (h : (CompletesAt 24) m) : ¬ W m 392 4 5 :=
  finalNo h (x := 42) (by decide) (by decide) (by decide) (by decide)

private theorem f44 (h : (CompletesAt 24) m) : W m 424 4 5 :=
  finalYes h (x := 43) (by decide) (by decide) (by decide) (by decide)

private theorem f45 (h : (CompletesAt 24) m) : ¬ W m 424 4 4 :=
  finalNo h (x := 43) (by decide) (by decide) (by decide) (by decide)

private theorem f46 (h : (CompletesAt 24) m) : W m 450 4 5 :=
  finalYes h (x := 135) (by decide) (by decide) (by decide) (by decide)

private theorem f47 (h : (CompletesAt 24) m) : ¬ W m 80 4 6 :=
  finalNo h (x := 20) (by decide) (by decide) (by decide) (by decide)

private theorem f48 (h : (CompletesAt 24) m) : W m 408 4 5 :=
  finalYes h (x := 58) (by decide) (by decide) (by decide) (by decide)

private theorem f49 (h : (CompletesAt 24) m) : W m 476 4 3 :=
  finalYes h (x := 126) (by decide) (by decide) (by decide) (by decide)

private theorem f50 (h : (CompletesAt 24) m) : W m 476 4 4 :=
  finalYes h (x := 126) (by decide) (by decide) (by decide) (by decide)

private theorem f51 (h : (CompletesAt 24) m) : W m 476 4 5 :=
  finalYes h (x := 126) (by decide) (by decide) (by decide) (by decide)

private theorem f52 (h : (CompletesAt 24) m) : ¬ W m 464 4 4 :=
  finalNo h (x := 23) (by decide) (by decide) (by decide) (by decide)

private theorem f53 (h : (CompletesAt 24) m) : W m 368 4 5 :=
  finalYes h (x := 29) (by decide) (by decide) (by decide) (by decide)

private theorem f54 (h : (CompletesAt 24) m) : ¬ W m 368 4 4 :=
  finalNo h (x := 29) (by decide) (by decide) (by decide) (by decide)

private theorem f55 (h : (CompletesAt 24) m) : ¬ W m 352 4 5 :=
  finalNo h (x := 13) (by decide) (by decide) (by decide) (by decide)

private theorem f56 (h : (CompletesAt 24) m) : W m 352 4 6 :=
  finalYes h (x := 13) (by decide) (by decide) (by decide) (by decide)

private theorem f57 (h : (CompletesAt 24) m) : W m 352 4 7 :=
  finalYes h (x := 13) (by decide) (by decide) (by decide) (by decide)

private theorem b0 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 7) (a7 : ¬ E m t 6 7) : False := by
  have h7 : m.partner t 6 ≠ 7 := fun v => a7 ((edge m (by decide : 6 < 9)).mpr v)
  omega

private theorem b1 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 7) (a6 : ¬ E m t 5 6) (a7 : ¬ E m t 5 7) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  have h7 : m.partner t 5 ≠ 7 := fun v => a7 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b2 {t : Nat} (lim : 0 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a0 : ¬ E m t 0 5) (a1 : ¬ E m t 1 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h0 : m.partner t 5 ≠ 0 := fun v => a0 ((show E m t 5 0 from (edge m (by decide : 5 < 9)).mpr v))
  have h1 : m.partner t 5 ≠ 1 := fun v => a1 ((show E m t 5 1 from (edge m (by decide : 5 < 9)).mpr v))
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b3 {t : Nat} (lim : 0 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a0 : ¬ E m t 0 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h0 : m.partner t 4 ≠ 0 := fun v => a0 ((show E m t 4 0 from (edge m (by decide : 4 < 9)).mpr v))
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b4 {t : Nat} (lim : 0 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a0 : ¬ E m t 0 6) (a1 : ¬ E m t 1 6) (a2 : ¬ E m t 2 6) (a3 : ¬ E m t 3 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h0 : m.partner t 6 ≠ 0 := fun v => a0 ((show E m t 6 0 from (edge m (by decide : 6 < 9)).mpr v))
  have h1 : m.partner t 6 ≠ 1 := fun v => a1 ((show E m t 6 1 from (edge m (by decide : 6 < 9)).mpr v))
  have h2 : m.partner t 6 ≠ 2 := fun v => a2 ((show E m t 6 2 from (edge m (by decide : 6 < 9)).mpr v))
  have h3 : m.partner t 6 ≠ 3 := fun v => a3 ((show E m t 6 3 from (edge m (by decide : 6 < 9)).mpr v))
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b5 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 6) (a6 : ¬ E m t 5 6) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b6 {t : Nat} (lim : 5 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a5 : ¬ E m t 5 6) : False := by
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b7 {t : Nat} (lim : 1 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a1 : ¬ E m t 1 2) : False := by
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b8 {t : Nat} (lim : 1 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a1 : ¬ E m t 1 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h1 : m.partner t 5 ≠ 1 := fun v => a1 ((show E m t 5 1 from (edge m (by decide : 5 < 9)).mpr v))
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b9 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 7) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b10 {t : Nat} (lim : 3 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a3 : ¬ E m t 3 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h3 : m.partner t 6 ≠ 3 := fun v => a3 ((show E m t 6 3 from (edge m (by decide : 6 < 9)).mpr v))
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b11 {t : Nat} (lim : 3 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a3 : ¬ E m t 3 4) : False := by
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b12 {t : Nat} (lim : 3 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b13 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 8) (a7 : ¬ E m t 6 7) (a8 : ¬ E m t 6 8) : False := by
  have h7 : m.partner t 6 ≠ 7 := fun v => a7 ((edge m (by decide : 6 < 9)).mpr v)
  have h8 : m.partner t 6 ≠ 8 := fun v => a8 ((edge m (by decide : 6 < 9)).mpr v)
  omega

private theorem b14 {t : Nat} (lim : 1 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b15 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 4) (a4 : ¬ E m t 3 4) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b16 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 5) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b17 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 5) (a5 : ¬ E m t 4 5) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b18 {t : Nat} (lim : 1 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a1 : ¬ E m t 1 6) (a2 : ¬ E m t 2 6) (a3 : ¬ E m t 3 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h1 : m.partner t 6 ≠ 1 := fun v => a1 ((show E m t 6 1 from (edge m (by decide : 6 < 9)).mpr v))
  have h2 : m.partner t 6 ≠ 2 := fun v => a2 ((show E m t 6 2 from (edge m (by decide : 6 < 9)).mpr v))
  have h3 : m.partner t 6 ≠ 3 := fun v => a3 ((show E m t 6 3 from (edge m (by decide : 6 < 9)).mpr v))
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b19 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 6) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b20 {t : Nat} (lim : 2 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a2 : ¬ E m t 2 3) : False := by
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b21 {t : Nat} (lim : 2 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b22 {t : Nat} (lim : 2 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b23 {t : Nat} (lim : 4 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a4 : ¬ E m t 4 5) : False := by
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b24 {t : Nat} (lim : 4 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b25 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 8) (a6 : ¬ E m t 5 6) (a7 : ¬ E m t 5 7) (a8 : ¬ E m t 5 8) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  have h7 : m.partner t 5 ≠ 7 := fun v => a7 ((edge m (by decide : 5 < 9)).mpr v)
  have h8 : m.partner t 5 ≠ 8 := fun v => a8 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b26 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 3) (a3 : ¬ E m t 2 3) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b27 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 6) : False := by
  omega

private theorem b28 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 6) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b29 {t : Nat} (lim : 1 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b30 {t : Nat} (lim : 4 ≤ m.partner t 7 ∧ m.partner t 7 < 7) (a4 : ¬ E m t 4 7) (a5 : ¬ E m t 5 7) (a6 : ¬ E m t 6 7) : False := by
  have h4 : m.partner t 7 ≠ 4 := fun v => a4 ((show E m t 7 4 from (edge m (by decide : 7 < 9)).mpr v))
  have h5 : m.partner t 7 ≠ 5 := fun v => a5 ((show E m t 7 5 from (edge m (by decide : 7 < 9)).mpr v))
  have h6 : m.partner t 7 ≠ 6 := fun v => a6 ((show E m t 7 6 from (edge m (by decide : 7 < 9)).mpr v))
  omega

private theorem b31 {t : Nat} (lim : 5 ≤ m.partner t 7 ∧ m.partner t 7 < 7) (a5 : ¬ E m t 5 7) (a6 : ¬ E m t 6 7) : False := by
  have h5 : m.partner t 7 ≠ 5 := fun v => a5 ((show E m t 7 5 from (edge m (by decide : 7 < 9)).mpr v))
  have h6 : m.partner t 7 ≠ 6 := fun v => a6 ((show E m t 7 6 from (edge m (by decide : 7 < 9)).mpr v))
  omega

private theorem b32 {t : Nat} (lim : 5 ≤ m.partner t 5 ∧ m.partner t 5 < 5) : False := by
  omega

private theorem b33 {t : Nat} (lim : 7 < m.partner t 7 ∧ m.partner t 7 ≤ 7) : False := by
  omega

variable (h : (CompletesAt 24) m)
include h

theorem c0 : E m 0 3 4 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 4 5 0 lt39 (by decide) a0 a1

theorem c1 : E m 0 3 4 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 4 6 0 lt39 (by decide) a0 a1

theorem c2 : E m 0 3 5 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 5 6 0 lt39 (by decide) a0 a1

theorem c3 : E m 0 0 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 0 7 0 lt49 (by decide) a0 a1

theorem c4 : E m 0 1 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 1 7 0 lt49 (by decide) a0 a1

theorem c5 : E m 0 2 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 2 7 0 lt49 (by decide) a0 a1

theorem c6 : E m 0 3 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 3 5 0 lt49 (by decide) a0 a1

theorem c7 : E m 0 3 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 3 6 0 lt49 (by decide) a0 a1

theorem c8 : E m 0 3 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 3 7 0 lt49 (by decide) a0 a1

theorem c9 : E m 0 4 5 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 5 6 0 lt49 (by decide) a0 a1

theorem c10 : E m 0 4 5 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 5 7 0 lt49 (by decide) a0 a1

theorem c11 : E m 0 0 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 0 6 0 lt59 (by decide) a0 a1

theorem c12 : E m 0 0 5 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 0 7 0 lt59 (by decide) a0 a1

theorem c13 : E m 0 1 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 1 6 0 lt59 (by decide) a0 a1

theorem c14 : E m 0 1 5 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 1 7 0 lt59 (by decide) a0 a1

theorem c15 : E m 0 2 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 2 6 0 lt59 (by decide) a0 a1

theorem c16 : E m 0 2 5 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 2 7 0 lt59 (by decide) a0 a1

theorem c17 : E m 0 3 5 → E m 0 4 5 → False :=
  fun a0 a1 => X 5 3 4 0 lt59 (by decide) a0 a1

theorem c18 : E m 0 3 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 3 6 0 lt59 (by decide) a0 a1

theorem c19 : E m 0 3 5 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 3 7 0 lt59 (by decide) a0 a1

theorem c20 : E m 0 4 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 4 6 0 lt59 (by decide) a0 a1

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

theorem c26 : E m 0 3 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 3 7 0 lt69 (by decide) a0 a1

theorem c27 : E m 0 4 6 → E m 0 5 6 → False :=
  fun a0 a1 => X 6 4 5 0 lt69 (by decide) a0 a1

theorem c28 : E m 0 4 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 4 7 0 lt69 (by decide) a0 a1

theorem c29 : E m 0 5 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 5 7 0 lt69 (by decide) a0 a1

theorem c30 : E m 0 4 7 → E m 0 5 7 → False :=
  fun a0 a1 => X 7 4 5 0 lt79 (by decide) a0 a1

theorem c31 : E m 0 4 7 → E m 0 6 7 → False :=
  fun a0 a1 => X 7 4 6 0 lt79 (by decide) a0 a1

theorem c32 : E m 0 5 7 → E m 0 6 7 → False :=
  fun a0 a1 => X 7 5 6 0 lt79 (by decide) a0 a1

theorem c33 : E m 1 2 3 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 2 5 1 lt39 (by decide) a0 a1

theorem c34 : E m 1 3 4 → E m 1 3 6 → False :=
  fun a0 a1 => X 3 4 6 1 lt39 (by decide) a0 a1

theorem c35 : E m 1 3 5 → E m 1 3 6 → False :=
  fun a0 a1 => X 3 5 6 1 lt39 (by decide) a0 a1

theorem c36 : E m 1 0 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 0 6 1 lt49 (by decide) a0 a1

theorem c37 : E m 1 0 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 0 7 1 lt49 (by decide) a0 a1

theorem c38 : E m 1 1 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 1 6 1 lt49 (by decide) a0 a1

theorem c39 : E m 1 1 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 1 7 1 lt49 (by decide) a0 a1

theorem c40 : E m 1 2 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 2 6 1 lt49 (by decide) a0 a1

theorem c41 : E m 1 2 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 2 7 1 lt49 (by decide) a0 a1

theorem c42 : E m 1 3 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 3 5 1 lt49 (by decide) a0 a1

theorem c43 : E m 1 3 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 3 6 1 lt49 (by decide) a0 a1

theorem c44 : E m 1 3 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 3 7 1 lt49 (by decide) a0 a1

theorem c45 : E m 1 4 5 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 5 6 1 lt49 (by decide) a0 a1

theorem c46 : E m 1 4 5 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 5 7 1 lt49 (by decide) a0 a1

theorem c47 : E m 1 4 6 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 6 7 1 lt49 (by decide) a0 a1

theorem c48 : E m 1 0 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 0 6 1 lt59 (by decide) a0 a1

theorem c49 : E m 1 0 5 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 0 7 1 lt59 (by decide) a0 a1

theorem c50 : E m 1 1 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 1 6 1 lt59 (by decide) a0 a1

theorem c51 : E m 1 1 5 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 1 7 1 lt59 (by decide) a0 a1

theorem c52 : E m 1 2 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 2 6 1 lt59 (by decide) a0 a1

theorem c53 : E m 1 2 5 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 2 7 1 lt59 (by decide) a0 a1

theorem c54 : E m 1 3 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 3 6 1 lt59 (by decide) a0 a1

theorem c55 : E m 1 3 5 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 3 7 1 lt59 (by decide) a0 a1

theorem c56 : E m 1 4 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 4 6 1 lt59 (by decide) a0 a1

theorem c57 : E m 1 4 5 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 4 7 1 lt59 (by decide) a0 a1

theorem c58 : E m 1 5 6 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 6 7 1 lt59 (by decide) a0 a1

theorem c59 : E m 1 0 6 → E m 1 6 7 → False :=
  fun a0 a1 => X 6 0 7 1 lt69 (by decide) a0 a1

theorem c60 : E m 1 0 6 → E m 1 6 8 → False :=
  fun a0 a1 => X 6 0 8 1 lt69 (by decide) a0 a1

theorem c61 : E m 1 1 6 → E m 1 6 7 → False :=
  fun a0 a1 => X 6 1 7 1 lt69 (by decide) a0 a1

theorem c62 : E m 1 1 6 → E m 1 6 8 → False :=
  fun a0 a1 => X 6 1 8 1 lt69 (by decide) a0 a1

theorem c63 : E m 1 2 6 → E m 1 6 7 → False :=
  fun a0 a1 => X 6 2 7 1 lt69 (by decide) a0 a1

theorem c64 : E m 1 2 6 → E m 1 6 8 → False :=
  fun a0 a1 => X 6 2 8 1 lt69 (by decide) a0 a1

theorem c65 : E m 1 3 6 → E m 1 5 6 → False :=
  fun a0 a1 => X 6 3 5 1 lt69 (by decide) a0 a1

theorem c66 : E m 1 3 6 → E m 1 6 7 → False :=
  fun a0 a1 => X 6 3 7 1 lt69 (by decide) a0 a1

theorem c67 : E m 1 3 6 → E m 1 6 8 → False :=
  fun a0 a1 => X 6 3 8 1 lt69 (by decide) a0 a1

theorem c68 : E m 1 4 6 → E m 1 5 6 → False :=
  fun a0 a1 => X 6 4 5 1 lt69 (by decide) a0 a1

theorem c69 : E m 1 4 6 → E m 1 6 7 → False :=
  fun a0 a1 => X 6 4 7 1 lt69 (by decide) a0 a1

theorem c70 : E m 1 5 6 → E m 1 6 7 → False :=
  fun a0 a1 => X 6 5 7 1 lt69 (by decide) a0 a1

theorem c71 : E m 1 5 7 → E m 1 6 7 → False :=
  fun a0 a1 => X 7 5 6 1 lt79 (by decide) a0 a1

theorem c72 : E m 2 3 4 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 4 5 2 lt39 (by decide) a0 a1

theorem c73 : E m 2 0 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 0 6 2 lt49 (by decide) a0 a1

theorem c74 : E m 2 1 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 1 6 2 lt49 (by decide) a0 a1

theorem c75 : E m 2 2 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 2 6 2 lt49 (by decide) a0 a1

theorem c76 : E m 2 3 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 3 5 2 lt49 (by decide) a0 a1

theorem c77 : E m 2 3 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 3 6 2 lt49 (by decide) a0 a1

theorem c78 : E m 2 4 5 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 5 6 2 lt49 (by decide) a0 a1

theorem c79 : E m 2 0 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 0 6 2 lt59 (by decide) a0 a1

theorem c80 : E m 2 0 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 0 7 2 lt59 (by decide) a0 a1

theorem c81 : E m 2 1 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 1 6 2 lt59 (by decide) a0 a1

theorem c82 : E m 2 1 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 1 7 2 lt59 (by decide) a0 a1

theorem c83 : E m 2 2 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 2 6 2 lt59 (by decide) a0 a1

theorem c84 : E m 2 2 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 2 7 2 lt59 (by decide) a0 a1

theorem c85 : E m 2 3 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 3 6 2 lt59 (by decide) a0 a1

theorem c86 : E m 2 3 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 3 7 2 lt59 (by decide) a0 a1

theorem c87 : E m 2 3 5 → E m 2 5 8 → False :=
  fun a0 a1 => X 5 3 8 2 lt59 (by decide) a0 a1

theorem c88 : E m 2 4 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 4 6 2 lt59 (by decide) a0 a1

theorem c89 : E m 2 4 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 4 7 2 lt59 (by decide) a0 a1

theorem c90 : E m 2 5 6 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 6 7 2 lt59 (by decide) a0 a1

theorem c91 : E m 2 0 6 → E m 2 6 7 → False :=
  fun a0 a1 => X 6 0 7 2 lt69 (by decide) a0 a1

theorem c92 : E m 2 1 6 → E m 2 6 7 → False :=
  fun a0 a1 => X 6 1 7 2 lt69 (by decide) a0 a1

theorem c93 : E m 2 2 6 → E m 2 6 7 → False :=
  fun a0 a1 => X 6 2 7 2 lt69 (by decide) a0 a1

theorem c94 : E m 2 3 6 → E m 2 6 7 → False :=
  fun a0 a1 => X 6 3 7 2 lt69 (by decide) a0 a1

theorem c95 : E m 2 3 6 → E m 2 6 8 → False :=
  fun a0 a1 => X 6 3 8 2 lt69 (by decide) a0 a1

theorem c96 : E m 2 4 6 → E m 2 5 6 → False :=
  fun a0 a1 => X 6 4 5 2 lt69 (by decide) a0 a1

theorem c97 : E m 2 4 6 → E m 2 6 7 → False :=
  fun a0 a1 => X 6 4 7 2 lt69 (by decide) a0 a1

theorem c98 : E m 2 5 6 → E m 2 6 7 → False :=
  fun a0 a1 => X 6 5 7 2 lt69 (by decide) a0 a1

theorem c99 : E m 2 5 7 → E m 2 6 7 → False :=
  fun a0 a1 => X 7 5 6 2 lt79 (by decide) a0 a1

theorem c100 : E m 3 2 3 → E m 3 3 4 → False :=
  fun a0 a1 => X 3 2 4 3 lt39 (by decide) a0 a1

theorem c101 : E m 3 3 4 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 4 5 3 lt39 (by decide) a0 a1

theorem c102 : E m 3 3 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 3 5 3 lt49 (by decide) a0 a1

theorem c103 : E m 3 3 4 → E m 3 4 7 → False :=
  fun a0 a1 => X 4 3 7 3 lt49 (by decide) a0 a1

theorem c104 : E m 3 0 5 → E m 3 5 7 → False :=
  fun a0 a1 => X 5 0 7 3 lt59 (by decide) a0 a1

theorem c105 : E m 3 1 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 1 6 3 lt59 (by decide) a0 a1

theorem c106 : E m 3 1 5 → E m 3 5 7 → False :=
  fun a0 a1 => X 5 1 7 3 lt59 (by decide) a0 a1

theorem c107 : E m 3 2 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 2 6 3 lt59 (by decide) a0 a1

theorem c108 : E m 3 2 5 → E m 3 5 7 → False :=
  fun a0 a1 => X 5 2 7 3 lt59 (by decide) a0 a1

theorem c109 : E m 3 3 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 3 6 3 lt59 (by decide) a0 a1

theorem c110 : E m 3 3 5 → E m 3 5 7 → False :=
  fun a0 a1 => X 5 3 7 3 lt59 (by decide) a0 a1

theorem c111 : E m 3 4 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 4 6 3 lt59 (by decide) a0 a1

theorem c112 : E m 3 4 5 → E m 3 5 7 → False :=
  fun a0 a1 => X 5 4 7 3 lt59 (by decide) a0 a1

theorem c113 : E m 3 5 6 → E m 3 5 7 → False :=
  fun a0 a1 => X 5 6 7 3 lt59 (by decide) a0 a1

theorem c114 : E m 3 4 6 → E m 3 5 6 → False :=
  fun a0 a1 => X 6 4 5 3 lt69 (by decide) a0 a1

theorem c115 : E m 3 5 7 → E m 3 6 7 → False :=
  fun a0 a1 => X 7 5 6 3 lt79 (by decide) a0 a1

theorem c116 : E m 0 1 3 → ¬ W m 322 1 3 → False :=
  fun a0 a1 => G3 322 0 1 3 lt13 lt39 a0 a1 rfl

theorem c117 : E m 0 1 4 → ¬ W m 322 1 4 → False :=
  fun a0 a1 => G3 322 0 1 4 lt14 lt49 a0 a1 rfl

theorem c118 : ¬ W m 322 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b0 (t := 0) (drops (r := 322) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c119 : E m 1 3 5 → ¬ W m 322 2 5 → W m 322 1 3 → False :=
  fun a0 a1 a2 => G3 322 1 3 5 lt35 lt59 a0 a1 a2

theorem c120 : E m 1 4 6 → ¬ W m 322 2 4 → W m 322 1 4 → W m 322 1 6 → False :=
  fun a0 a1 a2 a3 => G2 322 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c121 : W m 322 1 6 → ¬ W m 322 2 6 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 => b0 (t := 1) (drops (r := 322) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c122 : E m 2 4 5 → ¬ W m 322 3 5 → W m 322 2 4 → False :=
  fun a0 a1 a2 => G3 322 2 4 5 lt45 lt59 a0 a1 a2

theorem c123 : E m 2 5 6 → ¬ W m 322 3 5 → W m 322 2 5 → W m 322 2 6 → False :=
  fun a0 a1 a2 a3 => G2 322 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c124 : W m 322 2 6 → ¬ W m 322 3 6 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 => b0 (t := 2) (drops (r := 322) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c125 : E m 3 5 6 → W m 322 3 5 → W m 322 3 6 → False :=
  fun a0 a1 a2 => G2 322 3 5 6 lt56 lt69 a0 (f0 h) a1 a2

theorem c126 : W m 322 3 5 → ¬ E m 3 5 6 → ¬ E m 3 5 7 → False :=
  fun a0 a1 a2 => b1 (t := 3) (drops (r := 322) (i := 5) (b := 7) (by decide) (by decide) a0 (f0 h)) a1 a2

theorem c127 : E m 0 3 5 → W m 471 1 5 → False :=
  fun a0 a1 => G5 471 0 3 5 lt35 lt59 a0 a1 bitZero bitZero

theorem c128 : E m 0 4 5 → W m 471 1 4 → False :=
  fun a0 a1 => G1 471 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c129 : W m 471 1 5 → ¬ E m 0 0 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b2 (t := 0) (rises (r := 471) (i := 5) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c130 : E m 1 4 5 → W m 471 2 4 → ¬ W m 471 1 5 → False :=
  fun a0 a1 a2 => G1 471 1 4 5 lt45 lt59 a0 a1 a2

theorem c131 : ¬ W m 471 1 4 → W m 471 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b3 (t := 1) (rises (r := 471) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c132 : ¬ W m 471 1 5 → W m 471 2 5 → ¬ E m 1 0 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b2 (t := 1) (rises (r := 471) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c133 : E m 2 3 4 → W m 471 3 3 → ¬ W m 471 2 4 → False :=
  fun a0 a1 a2 => G1 471 2 3 4 lt34 lt49 a0 a1 a2

theorem c134 : E m 2 3 5 → W m 471 3 3 → ¬ W m 471 2 5 → False :=
  fun a0 a1 a2 => G1 471 2 3 5 lt35 lt59 a0 a1 a2

theorem c135 : E m 2 4 5 → W m 471 3 4 → ¬ W m 471 2 5 → False :=
  fun a0 a1 a2 => G1 471 2 4 5 lt45 lt59 a0 a1 a2

theorem c136 : ¬ W m 471 2 4 → W m 471 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b3 (t := 2) (rises (r := 471) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c137 : E m 3 2 3 → ¬ W m 471 3 3 → False :=
  fun a0 a1 => G1 471 3 2 3 lt23 lt39 a0 (f1 h) a1

theorem c138 : E m 3 2 4 → ¬ W m 471 3 4 → False :=
  fun a0 a1 => G1 471 3 2 4 lt24 lt49 a0 (f1 h) a1

theorem c139 : E m 3 3 4 → ¬ W m 471 3 4 → False :=
  fun a0 a1 => G1 471 3 3 4 lt34 lt49 a0 (f2 h) a1

theorem c140 : E m 3 3 5 → ¬ W m 471 3 3 → False :=
  fun a0 a1 => G0 471 3 3 5 lt35 lt59 a0 (f2 h) a1

theorem c141 : E m 0 2 3 → W m 387 1 3 → False :=
  fun a0 a1 => G5 387 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c142 : E m 0 2 5 → W m 387 1 5 → False :=
  fun a0 a1 => G5 387 0 2 5 lt25 lt59 a0 a1 bitZero bitZero

theorem c143 : E m 0 3 4 → W m 387 1 3 → False :=
  fun a0 a1 => G0 387 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c144 : E m 0 3 4 → W m 387 1 4 → False :=
  fun a0 a1 => G5 387 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c145 : E m 0 3 5 → W m 387 1 5 → False :=
  fun a0 a1 => G5 387 0 3 5 lt35 lt59 a0 a1 bitZero bitZero

theorem c146 : E m 0 3 6 → W m 387 1 3 → False :=
  fun a0 a1 => G0 387 0 3 6 lt36 lt69 a0 a1 bitZero

theorem c147 : E m 0 3 6 → W m 387 1 6 → False :=
  fun a0 a1 => G5 387 0 3 6 lt36 lt69 a0 a1 bitZero bitZero

theorem c148 : E m 0 4 5 → W m 387 1 4 → False :=
  fun a0 a1 => G0 387 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c149 : E m 0 4 5 → W m 387 1 5 → False :=
  fun a0 a1 => G5 387 0 4 5 lt45 lt59 a0 a1 bitZero bitZero

theorem c150 : E m 0 4 6 → W m 387 1 4 → False :=
  fun a0 a1 => G0 387 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c151 : E m 0 4 6 → W m 387 1 6 → False :=
  fun a0 a1 => G5 387 0 4 6 lt46 lt69 a0 a1 bitZero bitZero

theorem c152 : E m 0 5 6 → W m 387 1 5 → False :=
  fun a0 a1 => G0 387 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c153 : E m 0 5 6 → W m 387 1 6 → False :=
  fun a0 a1 => G5 387 0 5 6 lt56 lt69 a0 a1 bitZero bitZero

theorem c154 : W m 387 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b3 (t := 0) (rises (r := 387) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c155 : W m 387 1 5 → ¬ E m 0 0 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b2 (t := 0) (rises (r := 387) (i := 5) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c156 : W m 387 1 6 → ¬ E m 0 0 6 → ¬ E m 0 1 6 → ¬ E m 0 2 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b4 (t := 0) (rises (r := 387) (i := 6) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5 a6

theorem c157 : E m 1 3 5 → W m 387 2 5 → ¬ W m 387 1 3 → ¬ W m 387 1 5 → False :=
  fun a0 a1 a2 a3 => G5 387 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c158 : E m 1 3 6 → W m 387 2 3 → ¬ W m 387 1 6 → False :=
  fun a0 a1 a2 => G1 387 1 3 6 lt36 lt69 a0 a1 a2

theorem c159 : E m 1 4 5 → W m 387 2 5 → ¬ W m 387 1 4 → ¬ W m 387 1 5 → False :=
  fun a0 a1 a2 a3 => G5 387 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c160 : E m 1 4 6 → W m 387 2 4 → ¬ W m 387 1 4 → False :=
  fun a0 a1 a2 => G0 387 1 4 6 lt46 lt69 a0 a1 a2

theorem c161 : E m 1 4 6 → W m 387 2 4 → ¬ W m 387 1 6 → False :=
  fun a0 a1 a2 => G1 387 1 4 6 lt46 lt69 a0 a1 a2

theorem c162 : E m 1 4 6 → W m 387 2 6 → ¬ W m 387 1 4 → ¬ W m 387 1 6 → False :=
  fun a0 a1 a2 a3 => G5 387 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c163 : E m 1 5 6 → W m 387 2 6 → ¬ W m 387 1 5 → ¬ W m 387 1 6 → False :=
  fun a0 a1 a2 a3 => G5 387 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c164 : ¬ W m 387 1 5 → W m 387 2 5 → ¬ E m 1 0 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b2 (t := 1) (rises (r := 387) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c165 : E m 2 3 5 → W m 387 3 5 → ¬ W m 387 2 3 → ¬ W m 387 2 5 → False :=
  fun a0 a1 a2 a3 => G5 387 2 3 5 lt35 lt59 a0 a1 a2 a3

theorem c166 : E m 2 4 5 → W m 387 3 5 → ¬ W m 387 2 4 → ¬ W m 387 2 5 → False :=
  fun a0 a1 a2 a3 => G5 387 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c167 : E m 2 5 6 → W m 387 3 5 → ¬ W m 387 2 5 → False :=
  fun a0 a1 a2 => G0 387 2 5 6 lt56 lt69 a0 a1 a2

theorem c168 : ¬ W m 387 2 5 → W m 387 3 5 → ¬ E m 2 0 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b2 (t := 2) (rises (r := 387) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c169 : ¬ W m 387 2 6 → W m 387 3 6 → ¬ E m 2 0 6 → ¬ E m 2 1 6 → ¬ E m 2 2 6 → ¬ E m 2 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b4 (t := 2) (rises (r := 387) (i := 6) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c170 : E m 3 5 6 → ¬ W m 387 3 5 → False :=
  fun a0 a1 => G0 387 3 5 6 lt56 lt69 a0 (f3 h) a1

theorem c171 : E m 3 5 6 → ¬ W m 387 3 6 → False :=
  fun a0 a1 => G1 387 3 5 6 lt56 lt69 a0 (f3 h) a1

theorem c172 : ¬ W m 387 3 5 → ¬ E m 3 0 5 → ¬ E m 3 1 5 → ¬ E m 3 2 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b2 (t := 3) (rises (r := 387) (i := 5) (b := 0) (by decide) (by decide) a0 (f3 h)) a1 a2 a3 a4 a5

theorem c173 : E m 0 4 5 → W m 427 1 4 → False :=
  fun a0 a1 => G0 427 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c174 : E m 0 4 6 → W m 427 1 6 → False :=
  fun a0 a1 => G5 427 0 4 6 lt46 lt69 a0 a1 bitZero bitZero

theorem c175 : E m 0 5 6 → W m 427 1 5 → False :=
  fun a0 a1 => G1 427 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c176 : W m 427 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b3 (t := 0) (rises (r := 427) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c177 : W m 427 1 6 → ¬ E m 0 0 6 → ¬ E m 0 1 6 → ¬ E m 0 2 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b4 (t := 0) (rises (r := 427) (i := 6) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5 a6

theorem c178 : E m 1 3 4 → W m 427 2 3 → ¬ W m 427 1 4 → False :=
  fun a0 a1 a2 => G1 427 1 3 4 lt34 lt49 a0 a1 a2

theorem c179 : E m 1 3 6 → W m 427 2 3 → ¬ W m 427 1 6 → False :=
  fun a0 a1 a2 => G1 427 1 3 6 lt36 lt69 a0 a1 a2

theorem c180 : E m 1 4 6 → W m 427 2 6 → ¬ W m 427 1 4 → ¬ W m 427 1 6 → False :=
  fun a0 a1 a2 a3 => G5 427 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c181 : E m 1 5 6 → W m 427 2 5 → ¬ W m 427 1 5 → False :=
  fun a0 a1 a2 => G0 427 1 5 6 lt56 lt69 a0 a1 a2

theorem c182 : E m 1 5 6 → W m 427 2 5 → ¬ W m 427 1 6 → False :=
  fun a0 a1 a2 => G1 427 1 5 6 lt56 lt69 a0 a1 a2

theorem c183 : ¬ W m 427 1 4 → W m 427 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b3 (t := 1) (rises (r := 427) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c184 : ¬ W m 427 1 6 → W m 427 2 6 → ¬ E m 1 0 6 → ¬ E m 1 1 6 → ¬ E m 1 2 6 → ¬ E m 1 3 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b4 (t := 1) (rises (r := 427) (i := 6) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c185 : E m 2 3 5 → W m 427 3 3 → ¬ W m 427 2 3 → False :=
  fun a0 a1 a2 => G0 427 2 3 5 lt35 lt59 a0 a1 a2

theorem c186 : E m 2 3 5 → W m 427 3 5 → ¬ W m 427 2 3 → ¬ W m 427 2 5 → False :=
  fun a0 a1 a2 a3 => G5 427 2 3 5 lt35 lt59 a0 a1 a2 a3

theorem c187 : E m 2 4 5 → W m 427 3 4 → ¬ W m 427 2 4 → False :=
  fun a0 a1 a2 => G0 427 2 4 5 lt45 lt59 a0 a1 a2

theorem c188 : E m 2 4 5 → W m 427 3 4 → ¬ W m 427 2 5 → False :=
  fun a0 a1 a2 => G1 427 2 4 5 lt45 lt59 a0 a1 a2

theorem c189 : E m 2 5 6 → W m 427 3 5 → ¬ W m 427 2 5 → False :=
  fun a0 a1 a2 => G0 427 2 5 6 lt56 lt69 a0 a1 a2

theorem c190 : E m 2 5 6 → W m 427 3 5 → ¬ W m 427 2 6 → False :=
  fun a0 a1 a2 => G1 427 2 5 6 lt56 lt69 a0 a1 a2

theorem c191 : ¬ W m 427 2 5 → W m 427 3 5 → ¬ E m 2 0 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b2 (t := 2) (rises (r := 427) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c192 : E m 3 3 4 → ¬ W m 427 3 3 → False :=
  fun a0 a1 => G0 427 3 3 4 lt34 lt49 a0 (f4 h) a1

theorem c193 : E m 3 3 4 → ¬ W m 427 3 4 → False :=
  fun a0 a1 => G1 427 3 3 4 lt34 lt49 a0 (f4 h) a1

theorem c194 : E m 3 3 5 → ¬ W m 427 3 5 → False :=
  fun a0 a1 => G1 427 3 3 5 lt35 lt59 a0 (f4 h) a1

theorem c195 : E m 3 4 5 → ¬ W m 427 3 5 → False :=
  fun a0 a1 => G1 427 3 4 5 lt45 lt59 a0 (f5 h) a1

theorem c196 : E m 0 1 3 → ¬ W m 306 1 3 → False :=
  fun a0 a1 => G3 306 0 1 3 lt13 lt39 a0 a1 rfl

theorem c197 : E m 0 4 7 → W m 306 1 4 → False :=
  fun a0 a1 => G1 306 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c198 : E m 0 5 6 → W m 306 1 5 → False :=
  fun a0 a1 => G1 306 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c199 : E m 0 6 7 → W m 306 1 7 → False :=
  fun a0 a1 => G5 306 0 6 7 lt67 lt79 a0 a1 bitZero bitZero

theorem c200 : ¬ W m 306 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b1 (t := 0) (drops (r := 306) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c201 : E m 1 3 5 → ¬ W m 306 2 3 → W m 306 1 3 → W m 306 1 5 → False :=
  fun a0 a1 a2 a3 => G2 306 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c202 : E m 1 4 5 → W m 306 2 4 → ¬ W m 306 1 5 → False :=
  fun a0 a1 a2 => G1 306 1 4 5 lt45 lt59 a0 a1 a2

theorem c203 : E m 1 4 5 → W m 306 2 5 → ¬ W m 306 1 4 → ¬ W m 306 1 5 → False :=
  fun a0 a1 a2 a3 => G5 306 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c204 : E m 1 5 7 → W m 306 2 5 → ¬ W m 306 1 7 → False :=
  fun a0 a1 a2 => G1 306 1 5 7 lt57 lt79 a0 a1 a2

theorem c205 : E m 2 2 3 → ¬ W m 306 3 3 → W m 306 2 3 → False :=
  fun a0 a1 a2 => G4 306 2 2 3 lt23 lt39 a0 a1 a2

theorem c206 : E m 2 4 5 → W m 306 3 5 → ¬ W m 306 2 4 → ¬ W m 306 2 5 → False :=
  fun a0 a1 a2 a3 => G5 306 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c207 : E m 2 5 6 → W m 306 3 5 → ¬ W m 306 2 5 → False :=
  fun a0 a1 a2 => G0 306 2 5 6 lt56 lt69 a0 a1 a2

theorem c208 : E m 3 3 4 → W m 306 3 3 → False :=
  fun a0 a1 => G3 306 3 3 4 lt34 lt49 a0 (f6 h) a1

theorem c209 : E m 3 5 6 → ¬ W m 306 3 5 → False :=
  fun a0 a1 => G0 306 3 5 6 lt56 lt69 a0 (f7 h) a1

theorem c210 : ¬ W m 416 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b5 (t := 0) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c211 : W m 416 1 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b6 (t := 0) (rises (r := 416) (i := 6) (b := 5) (by decide) (by decide) bitZero a0) a1

theorem c212 : E m 1 5 6 → W m 416 2 5 → ¬ W m 416 1 6 → False :=
  fun a0 a1 a2 => G1 416 1 5 6 lt56 lt69 a0 a1 a2

theorem c213 : W m 416 1 5 → ¬ W m 416 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b5 (t := 1) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c214 : W m 416 2 5 → ¬ W m 416 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b5 (t := 2) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c215 : W m 416 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b5 (t := 3) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 (f8 h)) a1

theorem c216 : E m 0 5 6 → ¬ W m 288 1 6 → False :=
  fun a0 a1 => G3 288 0 5 6 lt56 lt69 a0 a1 rfl

theorem c217 : ¬ W m 288 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b1 (t := 0) (drops (r := 288) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c218 : E m 1 5 6 → ¬ W m 288 2 6 → W m 288 1 5 → False :=
  fun a0 a1 a2 => G3 288 1 5 6 lt56 lt69 a0 a1 a2

theorem c219 : E m 1 5 6 → ¬ W m 288 2 6 → W m 288 1 6 → False :=
  fun a0 a1 a2 => G4 288 1 5 6 lt56 lt69 a0 a1 a2

theorem c220 : W m 288 1 5 → ¬ W m 288 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → False :=
  fun a0 a1 a2 a3 => b1 (t := 1) (drops (r := 288) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c221 : W m 288 1 6 → ¬ W m 288 2 6 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 => b0 (t := 1) (drops (r := 288) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c222 : E m 2 5 6 → ¬ W m 288 3 6 → W m 288 2 5 → False :=
  fun a0 a1 a2 => G3 288 2 5 6 lt56 lt69 a0 a1 a2

theorem c223 : E m 2 5 6 → ¬ W m 288 3 6 → W m 288 2 6 → False :=
  fun a0 a1 a2 => G4 288 2 5 6 lt56 lt69 a0 a1 a2

theorem c224 : W m 288 2 5 → ¬ W m 288 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → False :=
  fun a0 a1 a2 a3 => b1 (t := 2) (drops (r := 288) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c225 : W m 288 2 6 → ¬ W m 288 3 6 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 => b0 (t := 2) (drops (r := 288) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c226 : E m 3 5 6 → W m 288 3 5 → False :=
  fun a0 a1 => G3 288 3 5 6 lt56 lt69 a0 (f9 h) a1

theorem c227 : E m 3 5 6 → W m 288 3 6 → False :=
  fun a0 a1 => G4 288 3 5 6 lt56 lt69 a0 (f9 h) a1

theorem c228 : W m 288 3 6 → ¬ E m 3 6 7 → False :=
  fun a0 a1 => b0 (t := 3) (drops (r := 288) (i := 6) (b := 7) (by decide) (by decide) a0 (f9 h)) a1

theorem c229 : W m 474 1 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b7 (t := 0) (rises (r := 474) (i := 2) (b := 1) (by decide) (by decide) bitZero a0) a1

theorem c230 : W m 474 1 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b8 (t := 0) (rises (r := 474) (i := 5) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c231 : E m 1 2 5 → W m 474 2 5 → ¬ W m 474 1 2 → ¬ W m 474 1 5 → False :=
  fun a0 a1 a2 a3 => G5 474 1 2 5 lt25 lt59 a0 a1 a2 a3

theorem c232 : E m 2 4 5 → W m 474 3 4 → ¬ W m 474 2 5 → False :=
  fun a0 a1 a2 => G1 474 2 4 5 lt45 lt59 a0 a1 a2

theorem c233 : E m 3 3 4 → ¬ W m 474 3 4 → False :=
  fun a0 a1 => G1 474 3 3 4 lt34 lt49 a0 (f10 h) a1

theorem c234 : E m 0 4 5 → ¬ W m 272 1 5 → False :=
  fun a0 a1 => G3 272 0 4 5 lt45 lt59 a0 a1 rfl

theorem c235 : E m 0 4 6 → ¬ W m 272 1 6 → False :=
  fun a0 a1 => G3 272 0 4 6 lt46 lt69 a0 a1 rfl

theorem c236 : ¬ W m 272 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b9 (t := 0) (drops (r := 272) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c237 : E m 1 4 5 → ¬ W m 272 2 5 → W m 272 1 4 → False :=
  fun a0 a1 a2 => G3 272 1 4 5 lt45 lt59 a0 a1 a2

theorem c238 : E m 1 4 6 → ¬ W m 272 2 6 → W m 272 1 4 → False :=
  fun a0 a1 a2 => G3 272 1 4 6 lt46 lt69 a0 a1 a2

theorem c239 : E m 1 4 6 → ¬ W m 272 2 6 → W m 272 1 6 → False :=
  fun a0 a1 a2 => G4 272 1 4 6 lt46 lt69 a0 a1 a2

theorem c240 : E m 1 5 6 → ¬ W m 272 2 6 → W m 272 1 6 → False :=
  fun a0 a1 a2 => G4 272 1 5 6 lt56 lt69 a0 a1 a2

theorem c241 : W m 272 1 5 → ¬ W m 272 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → False :=
  fun a0 a1 a2 a3 => b1 (t := 1) (drops (r := 272) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c242 : W m 272 1 6 → ¬ W m 272 2 6 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 => b0 (t := 1) (drops (r := 272) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c243 : E m 2 5 6 → ¬ W m 272 3 6 → W m 272 2 6 → False :=
  fun a0 a1 a2 => G4 272 2 5 6 lt56 lt69 a0 a1 a2

theorem c244 : W m 272 2 5 → ¬ W m 272 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → False :=
  fun a0 a1 a2 a3 => b1 (t := 2) (drops (r := 272) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c245 : W m 272 2 6 → ¬ W m 272 3 6 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 => b0 (t := 2) (drops (r := 272) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c246 : E m 3 5 6 → W m 272 3 5 → False :=
  fun a0 a1 => G3 272 3 5 6 lt56 lt69 a0 (f11 h) a1

theorem c247 : E m 3 5 6 → W m 272 3 6 → False :=
  fun a0 a1 => G4 272 3 5 6 lt56 lt69 a0 (f11 h) a1

theorem c248 : W m 272 3 6 → ¬ E m 3 6 7 → False :=
  fun a0 a1 => b0 (t := 3) (drops (r := 272) (i := 6) (b := 7) (by decide) (by decide) a0 (f11 h)) a1

theorem c249 : E m 0 1 3 → ¬ W m 290 1 3 → False :=
  fun a0 a1 => G3 290 0 1 3 lt13 lt39 a0 a1 rfl

theorem c250 : E m 0 5 6 → ¬ W m 290 1 6 → False :=
  fun a0 a1 => G3 290 0 5 6 lt56 lt69 a0 a1 rfl

theorem c251 : E m 0 6 7 → W m 290 1 6 → False :=
  fun a0 a1 => G0 290 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c252 : ¬ W m 290 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b1 (t := 0) (drops (r := 290) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c253 : E m 1 3 5 → ¬ W m 290 2 5 → W m 290 1 5 → False :=
  fun a0 a1 a2 => G4 290 1 3 5 lt35 lt59 a0 a1 a2

theorem c254 : E m 1 3 6 → ¬ W m 290 2 6 → W m 290 1 3 → False :=
  fun a0 a1 a2 => G3 290 1 3 6 lt36 lt69 a0 a1 a2

theorem c255 : E m 1 4 5 → ¬ W m 290 2 5 → W m 290 1 5 → False :=
  fun a0 a1 a2 => G4 290 1 4 5 lt45 lt59 a0 a1 a2

theorem c256 : E m 1 5 6 → W m 290 2 5 → ¬ W m 290 1 6 → False :=
  fun a0 a1 a2 => G1 290 1 5 6 lt56 lt69 a0 a1 a2

theorem c257 : W m 290 1 5 → ¬ W m 290 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → False :=
  fun a0 a1 a2 a3 => b1 (t := 1) (drops (r := 290) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c258 : W m 290 1 6 → ¬ W m 290 2 6 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 => b0 (t := 1) (drops (r := 290) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c259 : E m 2 5 6 → ¬ W m 290 3 5 → W m 290 2 5 → W m 290 2 6 → False :=
  fun a0 a1 a2 a3 => G2 290 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c260 : E m 2 6 7 → ¬ W m 290 3 7 → W m 290 2 6 → False :=
  fun a0 a1 a2 => G3 290 2 6 7 lt67 lt79 a0 a1 a2

theorem c261 : W m 290 2 5 → ¬ W m 290 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → False :=
  fun a0 a1 a2 a3 => b1 (t := 2) (drops (r := 290) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c262 : E m 3 5 7 → W m 290 3 5 → W m 290 3 7 → False :=
  fun a0 a1 a2 => G2 290 3 5 7 lt57 lt79 a0 (f12 h) a1 a2

theorem c263 : W m 290 3 5 → ¬ E m 3 5 6 → ¬ E m 3 5 7 → False :=
  fun a0 a1 a2 => b1 (t := 3) (drops (r := 290) (i := 5) (b := 7) (by decide) (by decide) a0 (f12 h)) a1 a2

theorem c264 : E m 0 3 6 → ¬ W m 440 1 6 → False :=
  fun a0 a1 => G3 440 0 3 6 lt36 lt69 a0 a1 rfl

theorem c265 : E m 0 4 5 → ¬ W m 440 1 5 → False :=
  fun a0 a1 => G3 440 0 4 5 lt45 lt59 a0 a1 rfl

theorem c266 : E m 0 4 6 → W m 440 1 4 → False :=
  fun a0 a1 => G1 440 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c267 : E m 0 4 6 → ¬ W m 440 1 6 → False :=
  fun a0 a1 => G3 440 0 4 6 lt46 lt69 a0 a1 rfl

theorem c268 : E m 0 5 6 → W m 440 1 5 → False :=
  fun a0 a1 => G1 440 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c269 : ¬ W m 440 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b5 (t := 0) (drops (r := 440) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c270 : W m 440 1 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 => b10 (t := 0) (rises (r := 440) (i := 6) (b := 3) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c271 : E m 1 4 5 → W m 440 2 4 → ¬ W m 440 1 5 → False :=
  fun a0 a1 a2 => G1 440 1 4 5 lt45 lt59 a0 a1 a2

theorem c272 : E m 1 4 6 → W m 440 2 4 → ¬ W m 440 1 6 → False :=
  fun a0 a1 a2 => G1 440 1 4 6 lt46 lt69 a0 a1 a2

theorem c273 : E m 1 5 6 → W m 440 2 5 → ¬ W m 440 1 5 → False :=
  fun a0 a1 a2 => G0 440 1 5 6 lt56 lt69 a0 a1 a2

theorem c274 : E m 1 5 6 → W m 440 2 5 → ¬ W m 440 1 6 → False :=
  fun a0 a1 a2 => G1 440 1 5 6 lt56 lt69 a0 a1 a2

theorem c275 : E m 1 5 6 → ¬ W m 440 2 5 → W m 440 1 5 → W m 440 1 6 → False :=
  fun a0 a1 a2 a3 => G2 440 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c276 : ¬ W m 440 1 4 → W m 440 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b11 (t := 1) (rises (r := 440) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c277 : W m 440 1 5 → ¬ W m 440 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b5 (t := 1) (drops (r := 440) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c278 : ¬ W m 440 1 5 → W m 440 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 => b12 (t := 1) (rises (r := 440) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c279 : ¬ W m 440 1 6 → W m 440 2 6 → ¬ E m 1 3 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 1) (rises (r := 440) (i := 6) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c280 : E m 2 4 5 → W m 440 3 4 → ¬ W m 440 2 5 → False :=
  fun a0 a1 a2 => G1 440 2 4 5 lt45 lt59 a0 a1 a2

theorem c281 : E m 2 5 6 → W m 440 3 5 → ¬ W m 440 2 5 → False :=
  fun a0 a1 a2 => G0 440 2 5 6 lt56 lt69 a0 a1 a2

theorem c282 : E m 2 5 6 → W m 440 3 5 → ¬ W m 440 2 6 → False :=
  fun a0 a1 a2 => G1 440 2 5 6 lt56 lt69 a0 a1 a2

theorem c283 : ¬ W m 440 2 4 → W m 440 3 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b11 (t := 2) (rises (r := 440) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c284 : ¬ W m 440 2 5 → W m 440 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b12 (t := 2) (rises (r := 440) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c285 : E m 3 4 5 → ¬ W m 440 3 4 → False :=
  fun a0 a1 => G0 440 3 4 5 lt45 lt59 a0 (f13 h) a1

theorem c286 : E m 3 4 5 → ¬ W m 440 3 5 → False :=
  fun a0 a1 => G1 440 3 4 5 lt45 lt59 a0 (f13 h) a1

theorem c287 : ¬ W m 440 3 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b11 (t := 3) (rises (r := 440) (i := 4) (b := 3) (by decide) (by decide) a0 (f13 h)) a1

theorem c288 : ¬ W m 440 3 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 => b12 (t := 3) (rises (r := 440) (i := 5) (b := 3) (by decide) (by decide) a0 (f14 h)) a1 a2

theorem c289 : E m 0 4 6 → ¬ W m 16 1 6 → False :=
  fun a0 a1 => G3 16 0 4 6 lt46 lt69 a0 a1 rfl

theorem c290 : E m 1 4 6 → ¬ W m 16 2 6 → W m 16 1 6 → False :=
  fun a0 a1 a2 => G4 16 1 4 6 lt46 lt69 a0 a1 a2

theorem c291 : W m 16 1 6 → ¬ W m 16 2 6 → ¬ E m 1 6 7 → ¬ E m 1 6 8 → False :=
  fun a0 a1 a2 a3 => b13 (t := 1) (drops (r := 16) (i := 6) (b := 8) (by decide) (by decide) a0 a1) a2 a3

theorem c292 : E m 2 5 6 → ¬ W m 16 3 6 → W m 16 2 6 → False :=
  fun a0 a1 a2 => G4 16 2 5 6 lt56 lt69 a0 a1 a2

theorem c293 : E m 3 6 7 → W m 16 3 6 → False :=
  fun a0 a1 => G3 16 3 6 7 lt67 lt79 a0 (f15 h) a1

theorem c294 : E m 0 2 3 → W m 466 1 3 → False :=
  fun a0 a1 => G5 466 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c295 : W m 466 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b14 (t := 0) (rises (r := 466) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c296 : W m 466 1 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b8 (t := 0) (rises (r := 466) (i := 5) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c297 : E m 1 3 5 → W m 466 2 5 → ¬ W m 466 1 3 → ¬ W m 466 1 5 → False :=
  fun a0 a1 a2 a3 => G5 466 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c298 : ¬ W m 466 2 5 → W m 466 3 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b8 (t := 2) (rises (r := 466) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c299 : E m 3 4 5 → ¬ W m 466 3 5 → False :=
  fun a0 a1 => G1 466 3 4 5 lt45 lt59 a0 (f16 h) a1

theorem c300 : E m 0 5 6 → W m 443 1 5 → False :=
  fun a0 a1 => G1 443 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c301 : ¬ W m 443 1 5 → W m 443 2 5 → ¬ E m 1 0 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b2 (t := 1) (rises (r := 443) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c302 : E m 2 3 5 → W m 443 3 3 → ¬ W m 443 2 5 → False :=
  fun a0 a1 a2 => G1 443 2 3 5 lt35 lt59 a0 a1 a2

theorem c303 : E m 3 2 3 → ¬ W m 443 3 3 → False :=
  fun a0 a1 => G1 443 3 2 3 lt23 lt39 a0 (f17 h) a1

theorem c304 : E m 0 3 5 → W m 214 1 5 → False :=
  fun a0 a1 => G5 214 0 3 5 lt35 lt59 a0 a1 bitZero bitZero

theorem c305 : E m 0 5 6 → W m 214 1 5 → False :=
  fun a0 a1 => G0 214 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c306 : E m 1 5 7 → W m 214 2 5 → ¬ W m 214 1 5 → False :=
  fun a0 a1 a2 => G0 214 1 5 7 lt57 lt79 a0 a1 a2

theorem c307 : E m 2 5 6 → W m 214 3 5 → ¬ W m 214 2 5 → False :=
  fun a0 a1 a2 => G0 214 2 5 6 lt56 lt69 a0 a1 a2

theorem c308 : ¬ W m 214 2 5 → W m 214 3 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b8 (t := 2) (rises (r := 214) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c309 : E m 3 4 5 → ¬ W m 214 3 5 → False :=
  fun a0 a1 => G1 214 3 4 5 lt45 lt59 a0 (f18 h) a1

theorem c310 : E m 3 5 7 → ¬ W m 214 3 5 → False :=
  fun a0 a1 => G0 214 3 5 7 lt57 lt79 a0 (f19 h) a1

theorem c311 : ¬ W m 488 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b15 (t := 0) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c312 : W m 488 1 3 → ¬ W m 488 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b15 (t := 1) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c313 : W m 488 2 3 → ¬ W m 488 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b15 (t := 2) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c314 : W m 488 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b15 (t := 3) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 (f20 h)) a1

theorem c315 : E m 0 3 4 → ¬ W m 456 1 4 → False :=
  fun a0 a1 => G3 456 0 3 4 lt34 lt49 a0 a1 rfl

theorem c316 : E m 0 4 5 → W m 456 1 5 → False :=
  fun a0 a1 => G5 456 0 4 5 lt45 lt59 a0 a1 bitZero bitZero

theorem c317 : ¬ W m 456 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → False :=
  fun a0 a1 a2 => b16 (t := 0) (drops (r := 456) (i := 3) (b := 5) (by decide) (by decide) rfl a0) a1 a2

theorem c318 : W m 456 1 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b11 (t := 0) (rises (r := 456) (i := 4) (b := 3) (by decide) (by decide) bitZero a0) a1

theorem c319 : W m 456 1 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 => b12 (t := 0) (rises (r := 456) (i := 5) (b := 3) (by decide) (by decide) bitZero a0) a1 a2

theorem c320 : E m 1 3 4 → ¬ W m 456 2 4 → W m 456 1 3 → False :=
  fun a0 a1 a2 => G3 456 1 3 4 lt34 lt49 a0 a1 a2

theorem c321 : E m 1 4 5 → W m 456 2 5 → ¬ W m 456 1 4 → ¬ W m 456 1 5 → False :=
  fun a0 a1 a2 a3 => G5 456 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c322 : W m 456 1 3 → ¬ W m 456 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b16 (t := 1) (drops (r := 456) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c323 : W m 456 1 4 → ¬ W m 456 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b17 (t := 1) (drops (r := 456) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c324 : ¬ W m 456 1 4 → W m 456 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b11 (t := 1) (rises (r := 456) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c325 : ¬ W m 456 1 5 → W m 456 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 => b12 (t := 1) (rises (r := 456) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c326 : E m 2 3 4 → ¬ W m 456 3 4 → W m 456 2 3 → False :=
  fun a0 a1 a2 => G3 456 2 3 4 lt34 lt49 a0 a1 a2

theorem c327 : E m 2 4 5 → W m 456 3 5 → ¬ W m 456 2 4 → ¬ W m 456 2 5 → False :=
  fun a0 a1 a2 a3 => G5 456 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c328 : W m 456 2 3 → ¬ W m 456 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b16 (t := 2) (drops (r := 456) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c329 : W m 456 2 4 → ¬ W m 456 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b17 (t := 2) (drops (r := 456) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c330 : ¬ W m 456 2 5 → W m 456 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b12 (t := 2) (rises (r := 456) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c331 : E m 3 3 4 → W m 456 3 3 → False :=
  fun a0 a1 => G3 456 3 3 4 lt34 lt49 a0 (f21 h) a1

theorem c332 : W m 456 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b17 (t := 3) (drops (r := 456) (i := 4) (b := 5) (by decide) (by decide) a0 (f21 h)) a1

theorem c333 : ¬ W m 456 3 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 => b12 (t := 3) (rises (r := 456) (i := 5) (b := 3) (by decide) (by decide) a0 (f22 h)) a1 a2

theorem c334 : E m 0 2 3 → W m 434 1 3 → False :=
  fun a0 a1 => G5 434 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c335 : E m 0 3 6 → W m 434 1 6 → False :=
  fun a0 a1 => G5 434 0 3 6 lt36 lt69 a0 a1 bitZero bitZero

theorem c336 : W m 434 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b14 (t := 0) (rises (r := 434) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c337 : W m 434 1 6 → ¬ E m 0 1 6 → ¬ E m 0 2 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b18 (t := 0) (rises (r := 434) (i := 6) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c338 : E m 1 3 6 → W m 434 2 6 → ¬ W m 434 1 3 → ¬ W m 434 1 6 → False :=
  fun a0 a1 a2 a3 => G5 434 1 3 6 lt36 lt69 a0 a1 a2 a3

theorem c339 : E m 1 5 6 → W m 434 2 5 → ¬ W m 434 1 6 → False :=
  fun a0 a1 a2 => G1 434 1 5 6 lt56 lt69 a0 a1 a2

theorem c340 : ¬ W m 434 1 6 → W m 434 2 6 → ¬ E m 1 1 6 → ¬ E m 1 2 6 → ¬ E m 1 3 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b18 (t := 1) (rises (r := 434) (i := 6) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c341 : E m 2 5 6 → W m 434 3 5 → ¬ W m 434 2 6 → False :=
  fun a0 a1 a2 => G1 434 2 5 6 lt56 lt69 a0 a1 a2

theorem c342 : ¬ W m 434 2 5 → W m 434 3 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b8 (t := 2) (rises (r := 434) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c343 : E m 3 4 5 → ¬ W m 434 3 5 → False :=
  fun a0 a1 => G1 434 3 4 5 lt45 lt59 a0 (f23 h) a1

theorem c344 : E m 0 3 4 → W m 419 1 4 → False :=
  fun a0 a1 => G5 419 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c345 : E m 0 3 5 → W m 419 1 3 → False :=
  fun a0 a1 => G0 419 0 3 5 lt35 lt59 a0 a1 bitZero

theorem c346 : E m 0 4 6 → W m 419 1 6 → False :=
  fun a0 a1 => G5 419 0 4 6 lt46 lt69 a0 a1 bitZero bitZero

theorem c347 : E m 1 3 6 → W m 419 2 6 → ¬ W m 419 1 3 → ¬ W m 419 1 6 → False :=
  fun a0 a1 a2 a3 => G5 419 1 3 6 lt36 lt69 a0 a1 a2 a3

theorem c348 : ¬ W m 419 1 4 → W m 419 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b3 (t := 1) (rises (r := 419) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c349 : E m 2 4 6 → W m 419 3 4 → ¬ W m 419 2 4 → False :=
  fun a0 a1 a2 => G0 419 2 4 6 lt46 lt69 a0 a1 a2

theorem c350 : ¬ W m 419 2 6 → W m 419 3 6 → ¬ E m 2 0 6 → ¬ E m 2 1 6 → ¬ E m 2 2 6 → ¬ E m 2 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b4 (t := 2) (rises (r := 419) (i := 6) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c351 : E m 3 4 5 → ¬ W m 419 3 4 → False :=
  fun a0 a1 => G0 419 3 4 5 lt45 lt59 a0 (f24 h) a1

theorem c352 : E m 3 5 6 → ¬ W m 419 3 6 → False :=
  fun a0 a1 => G1 419 3 5 6 lt56 lt69 a0 (f25 h) a1

theorem c353 : E m 0 1 2 → ¬ W m 402 1 2 → False :=
  fun a0 a1 => G3 402 0 1 2 lt12 lt29 a0 a1 rfl

theorem c354 : E m 0 5 6 → W m 402 1 5 → False :=
  fun a0 a1 => G0 402 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c355 : E m 0 5 6 → W m 402 1 6 → False :=
  fun a0 a1 => G5 402 0 5 6 lt56 lt69 a0 a1 bitZero bitZero

theorem c356 : W m 402 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b14 (t := 0) (rises (r := 402) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c357 : ¬ W m 402 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b19 (t := 0) (drops (r := 402) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c358 : E m 1 2 5 → ¬ W m 402 2 5 → W m 402 1 2 → False :=
  fun a0 a1 a2 => G3 402 1 2 5 lt25 lt59 a0 a1 a2

theorem c359 : E m 1 3 5 → W m 402 2 5 → ¬ W m 402 1 3 → ¬ W m 402 1 5 → False :=
  fun a0 a1 a2 a3 => G5 402 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c360 : E m 1 4 6 → W m 402 2 4 → ¬ W m 402 1 6 → False :=
  fun a0 a1 a2 => G1 402 1 4 6 lt46 lt69 a0 a1 a2

theorem c361 : W m 402 1 4 → ¬ W m 402 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b19 (t := 1) (drops (r := 402) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c362 : E m 2 4 5 → ¬ W m 402 3 4 → W m 402 2 4 → W m 402 2 5 → False :=
  fun a0 a1 a2 a3 => G2 402 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c363 : E m 2 4 5 → W m 402 3 5 → ¬ W m 402 2 4 → ¬ W m 402 2 5 → False :=
  fun a0 a1 a2 a3 => G5 402 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c364 : E m 3 5 6 → ¬ W m 402 3 5 → False :=
  fun a0 a1 => G0 402 3 5 6 lt56 lt69 a0 (f26 h) a1

theorem c365 : W m 402 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b19 (t := 3) (drops (r := 402) (i := 4) (b := 6) (by decide) (by decide) a0 (f27 h)) a1 a2

theorem c366 : W m 468 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b20 (t := 0) (rises (r := 468) (i := 3) (b := 2) (by decide) (by decide) bitZero a0) a1

theorem c367 : W m 468 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 => b21 (t := 0) (rises (r := 468) (i := 5) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c368 : E m 1 3 5 → W m 468 2 5 → ¬ W m 468 1 3 → ¬ W m 468 1 5 → False :=
  fun a0 a1 a2 a3 => G5 468 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c369 : ¬ W m 468 1 5 → W m 468 2 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b21 (t := 1) (rises (r := 468) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c370 : E m 2 4 5 → W m 468 3 4 → ¬ W m 468 2 5 → False :=
  fun a0 a1 a2 => G1 468 2 4 5 lt45 lt59 a0 a1 a2

theorem c371 : ¬ W m 468 2 5 → W m 468 3 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b21 (t := 2) (rises (r := 468) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c372 : E m 3 4 5 → ¬ W m 468 3 5 → False :=
  fun a0 a1 => G1 468 3 4 5 lt45 lt59 a0 (f28 h) a1

theorem c373 : ¬ W m 468 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b22 (t := 3) (rises (r := 468) (i := 4) (b := 2) (by decide) (by decide) a0 (f28 h)) a1 a2

theorem c374 : E m 0 4 5 → ¬ W m 400 1 5 → False :=
  fun a0 a1 => G3 400 0 4 5 lt45 lt59 a0 a1 rfl

theorem c375 : E m 0 5 6 → W m 400 1 5 → False :=
  fun a0 a1 => G0 400 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c376 : E m 0 5 6 → W m 400 1 6 → False :=
  fun a0 a1 => G5 400 0 5 6 lt56 lt69 a0 a1 bitZero bitZero

theorem c377 : ¬ W m 400 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b19 (t := 0) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c378 : E m 1 4 5 → ¬ W m 400 2 5 → W m 400 1 4 → False :=
  fun a0 a1 a2 => G3 400 1 4 5 lt45 lt59 a0 a1 a2

theorem c379 : W m 400 1 4 → ¬ W m 400 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b19 (t := 1) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c380 : W m 400 1 5 → ¬ W m 400 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b5 (t := 1) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c381 : ¬ W m 400 1 5 → W m 400 2 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b23 (t := 1) (rises (r := 400) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c382 : ¬ W m 400 1 6 → W m 400 2 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 => b24 (t := 1) (rises (r := 400) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c383 : E m 2 4 5 → ¬ W m 400 3 5 → W m 400 2 4 → False :=
  fun a0 a1 a2 => G3 400 2 4 5 lt45 lt59 a0 a1 a2

theorem c384 : E m 2 5 6 → W m 400 3 6 → ¬ W m 400 2 5 → ¬ W m 400 2 6 → False :=
  fun a0 a1 a2 a3 => G5 400 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c385 : W m 400 2 4 → ¬ W m 400 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b19 (t := 2) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c386 : W m 400 2 5 → ¬ W m 400 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b5 (t := 2) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c387 : ¬ W m 400 2 5 → W m 400 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b23 (t := 2) (rises (r := 400) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c388 : ¬ W m 400 2 6 → W m 400 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 => b24 (t := 2) (rises (r := 400) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c389 : E m 3 4 5 → W m 400 3 4 → False :=
  fun a0 a1 => G3 400 3 4 5 lt45 lt59 a0 (f29 h) a1

theorem c390 : E m 3 5 6 → ¬ W m 400 3 5 → ¬ W m 400 3 6 → False :=
  fun a0 a1 a2 => G5 400 3 5 6 lt56 lt69 a0 (f30 h) a1 a2

theorem c391 : W m 400 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b5 (t := 3) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 (f29 h)) a1

theorem c392 : ¬ W m 400 3 6 → ¬ E m 3 4 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 a2 => b24 (t := 3) (rises (r := 400) (i := 6) (b := 4) (by decide) (by decide) a0 (f30 h)) a1 a2

theorem c393 : E m 0 3 5 → ¬ W m 472 1 5 → False :=
  fun a0 a1 => G3 472 0 3 5 lt35 lt59 a0 a1 rfl

theorem c394 : E m 0 4 5 → ¬ W m 472 1 5 → False :=
  fun a0 a1 => G3 472 0 4 5 lt45 lt59 a0 a1 rfl

theorem c395 : W m 472 1 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 => b12 (t := 0) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) bitZero a0) a1 a2

theorem c396 : E m 1 4 5 → W m 472 2 4 → ¬ W m 472 1 5 → False :=
  fun a0 a1 a2 => G1 472 1 4 5 lt45 lt59 a0 a1 a2

theorem c397 : ¬ W m 472 1 5 → W m 472 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 => b12 (t := 1) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c398 : E m 2 4 5 → W m 472 3 4 → ¬ W m 472 2 5 → False :=
  fun a0 a1 a2 => G1 472 2 4 5 lt45 lt59 a0 a1 a2

theorem c399 : ¬ W m 472 2 4 → W m 472 3 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b11 (t := 2) (rises (r := 472) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c400 : ¬ W m 472 2 5 → W m 472 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b12 (t := 2) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c401 : E m 3 4 5 → ¬ W m 472 3 5 → False :=
  fun a0 a1 => G1 472 3 4 5 lt45 lt59 a0 (f31 h) a1

theorem c402 : ¬ W m 472 3 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b11 (t := 3) (rises (r := 472) (i := 4) (b := 3) (by decide) (by decide) a0 (f31 h)) a1

theorem c403 : E m 0 4 5 → ¬ W m 144 1 5 → False :=
  fun a0 a1 => G3 144 0 4 5 lt45 lt59 a0 a1 rfl

theorem c404 : E m 0 4 6 → ¬ W m 144 1 6 → False :=
  fun a0 a1 => G3 144 0 4 6 lt46 lt69 a0 a1 rfl

theorem c405 : E m 0 5 7 → ¬ W m 144 1 7 → False :=
  fun a0 a1 => G4 144 0 5 7 lt57 lt79 a0 a1 rfl

theorem c406 : E m 0 6 7 → ¬ W m 144 1 7 → False :=
  fun a0 a1 => G4 144 0 6 7 lt67 lt79 a0 a1 rfl

theorem c407 : E m 1 5 7 → ¬ W m 144 2 5 → W m 144 1 5 → W m 144 1 7 → False :=
  fun a0 a1 a2 a3 => G2 144 1 5 7 lt57 lt79 a0 a1 a2 a3

theorem c408 : E m 1 6 7 → ¬ W m 144 2 6 → W m 144 1 6 → W m 144 1 7 → False :=
  fun a0 a1 a2 a3 => G2 144 1 6 7 lt67 lt79 a0 a1 a2 a3

theorem c409 : E m 2 4 6 → ¬ W m 144 3 6 → W m 144 2 6 → False :=
  fun a0 a1 a2 => G4 144 2 4 6 lt46 lt69 a0 a1 a2

theorem c410 : W m 144 2 5 → ¬ W m 144 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → ¬ E m 2 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b25 (t := 2) (drops (r := 144) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c411 : W m 144 2 6 → ¬ W m 144 3 6 → ¬ E m 2 6 7 → ¬ E m 2 6 8 → False :=
  fun a0 a1 a2 a3 => b13 (t := 2) (drops (r := 144) (i := 6) (b := 8) (by decide) (by decide) a0 a1) a2 a3

theorem c412 : E m 3 5 6 → W m 144 3 5 → False :=
  fun a0 a1 => G3 144 3 5 6 lt56 lt69 a0 (f32 h) a1

theorem c413 : E m 3 5 6 → W m 144 3 6 → False :=
  fun a0 a1 => G4 144 3 5 6 lt56 lt69 a0 (f32 h) a1

theorem c414 : E m 0 4 5 → W m 458 1 5 → False :=
  fun a0 a1 => G5 458 0 4 5 lt45 lt59 a0 a1 bitZero bitZero

theorem c415 : ¬ W m 458 1 5 → W m 458 2 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b8 (t := 1) (rises (r := 458) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c416 : ¬ W m 458 2 5 → W m 458 3 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b8 (t := 2) (rises (r := 458) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c417 : E m 3 4 5 → ¬ W m 458 3 5 → False :=
  fun a0 a1 => G1 458 3 4 5 lt45 lt59 a0 (f33 h) a1

theorem c418 : ¬ W m 458 3 5 → ¬ E m 3 1 5 → ¬ E m 3 2 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b8 (t := 3) (rises (r := 458) (i := 5) (b := 1) (by decide) (by decide) a0 (f34 h)) a1 a2 a3 a4

theorem c419 : ¬ W m 500 1 2 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b26 (t := 0) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) rfl a0) a1

theorem c420 : W m 500 1 2 → ¬ W m 500 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b26 (t := 1) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c421 : W m 500 2 2 → ¬ W m 500 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b26 (t := 2) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c422 : W m 500 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b26 (t := 3) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 (f35 h)) a1

theorem c423 : E m 0 4 5 → ¬ W m 336 1 5 → False :=
  fun a0 a1 => G3 336 0 4 5 lt45 lt59 a0 a1 rfl

theorem c424 : E m 0 4 6 → ¬ W m 336 1 4 → False :=
  fun a0 a1 => G2 336 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c425 : E m 0 4 6 → ¬ W m 336 1 6 → False :=
  fun a0 a1 => G3 336 0 4 6 lt46 lt69 a0 a1 rfl

theorem c426 : ¬ W m 336 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b9 (t := 0) (drops (r := 336) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c427 : ¬ W m 336 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b0 (t := 0) (drops (r := 336) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c428 : E m 1 4 5 → ¬ W m 336 2 5 → W m 336 1 4 → False :=
  fun a0 a1 a2 => G3 336 1 4 5 lt45 lt59 a0 a1 a2

theorem c429 : W m 336 1 5 → ¬ W m 336 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → False :=
  fun a0 a1 a2 a3 => b1 (t := 1) (drops (r := 336) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c430 : W m 336 1 6 → ¬ W m 336 2 6 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 => b0 (t := 1) (drops (r := 336) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c431 : E m 2 5 6 → ¬ W m 336 3 5 → W m 336 2 5 → W m 336 2 6 → False :=
  fun a0 a1 a2 a3 => G2 336 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c432 : W m 336 2 6 → ¬ W m 336 3 6 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 => b0 (t := 2) (drops (r := 336) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c433 : E m 3 5 6 → W m 336 3 5 → W m 336 3 6 → False :=
  fun a0 a1 a2 => G2 336 3 5 6 lt56 lt69 a0 (f36 h) a1 a2

theorem c434 : W m 336 3 5 → ¬ E m 3 5 6 → ¬ E m 3 5 7 → False :=
  fun a0 a1 a2 => b1 (t := 3) (drops (r := 336) (i := 5) (b := 7) (by decide) (by decide) a0 (f36 h)) a1 a2

theorem c435 : E m 0 5 6 → W m 432 1 5 → False :=
  fun a0 a1 => G1 432 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c436 : E m 0 5 6 → ¬ W m 432 1 6 → False :=
  fun a0 a1 => G3 432 0 5 6 lt56 lt69 a0 a1 rfl

theorem c437 : ¬ W m 432 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b19 (t := 0) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c438 : W m 432 1 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 => b24 (t := 0) (rises (r := 432) (i := 6) (b := 4) (by decide) (by decide) bitZero a0) a1 a2

theorem c439 : E m 1 5 6 → W m 432 2 5 → ¬ W m 432 1 6 → False :=
  fun a0 a1 a2 => G1 432 1 5 6 lt56 lt69 a0 a1 a2

theorem c440 : W m 432 1 4 → ¬ W m 432 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b19 (t := 1) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c441 : ¬ W m 432 1 5 → W m 432 2 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b23 (t := 1) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c442 : W m 432 1 6 → ¬ W m 432 2 6 → False :=
  fun a0 a1 => b27 (t := 1) (drops (r := 432) (i := 6) (b := 6) (by decide) (by decide) a0 a1)

theorem c443 : ¬ W m 432 1 6 → W m 432 2 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 => b24 (t := 1) (rises (r := 432) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c444 : E m 2 5 6 → W m 432 3 5 → ¬ W m 432 2 5 → False :=
  fun a0 a1 a2 => G0 432 2 5 6 lt56 lt69 a0 a1 a2

theorem c445 : E m 2 5 6 → W m 432 3 5 → ¬ W m 432 2 6 → False :=
  fun a0 a1 a2 => G1 432 2 5 6 lt56 lt69 a0 a1 a2

theorem c446 : W m 432 2 4 → ¬ W m 432 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b19 (t := 2) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c447 : ¬ W m 432 2 5 → W m 432 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b23 (t := 2) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c448 : W m 432 2 6 → ¬ W m 432 3 6 → False :=
  fun a0 a1 => b27 (t := 2) (drops (r := 432) (i := 6) (b := 6) (by decide) (by decide) a0 a1)

theorem c449 : ¬ W m 432 2 6 → W m 432 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 => b24 (t := 2) (rises (r := 432) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c450 : E m 3 4 6 → W m 432 3 4 → W m 432 3 6 → False :=
  fun a0 a1 a2 => G2 432 3 4 6 lt46 lt69 a0 (f37 h) a1 a2

theorem c451 : E m 3 5 6 → ¬ W m 432 3 5 → False :=
  fun a0 a1 => G0 432 3 5 6 lt56 lt69 a0 (f38 h) a1

theorem c452 : E m 3 5 6 → ¬ W m 432 3 6 → False :=
  fun a0 a1 => G1 432 3 5 6 lt56 lt69 a0 (f38 h) a1

theorem c453 : ¬ W m 432 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b23 (t := 3) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 (f38 h)) a1

theorem c454 : E m 0 2 5 → W m 467 1 5 → False :=
  fun a0 a1 => G5 467 0 2 5 lt25 lt59 a0 a1 bitZero bitZero

theorem c455 : ¬ W m 467 1 5 → W m 467 2 5 → ¬ E m 1 0 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b2 (t := 1) (rises (r := 467) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c456 : ¬ W m 467 2 5 → W m 467 3 5 → ¬ E m 2 0 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b2 (t := 2) (rises (r := 467) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c457 : E m 3 4 5 → ¬ W m 467 3 5 → False :=
  fun a0 a1 => G1 467 3 4 5 lt45 lt59 a0 (f39 h) a1

theorem c458 : ¬ W m 467 3 5 → ¬ E m 3 0 5 → ¬ E m 3 1 5 → ¬ E m 3 2 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b2 (t := 3) (rises (r := 467) (i := 5) (b := 0) (by decide) (by decide) a0 (f40 h)) a1 a2 a3 a4 a5

theorem c459 : ¬ W m 304 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b9 (t := 0) (drops (r := 304) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c460 : ¬ W m 304 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b1 (t := 0) (drops (r := 304) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c461 : E m 1 4 6 → ¬ W m 304 2 6 → W m 304 1 4 → False :=
  fun a0 a1 a2 => G3 304 1 4 6 lt46 lt69 a0 a1 a2

theorem c462 : E m 1 5 6 → ¬ W m 304 2 6 → W m 304 1 5 → False :=
  fun a0 a1 a2 => G3 304 1 5 6 lt56 lt69 a0 a1 a2

theorem c463 : W m 304 1 4 → ¬ W m 304 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b9 (t := 1) (drops (r := 304) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c464 : W m 304 1 5 → ¬ W m 304 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → False :=
  fun a0 a1 a2 a3 => b1 (t := 1) (drops (r := 304) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c465 : E m 2 4 6 → ¬ W m 304 3 4 → W m 304 2 4 → W m 304 2 6 → False :=
  fun a0 a1 a2 a3 => G2 304 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c466 : E m 2 5 6 → ¬ W m 304 3 5 → W m 304 2 5 → W m 304 2 6 → False :=
  fun a0 a1 a2 a3 => G2 304 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c467 : E m 3 4 5 → W m 304 3 4 → False :=
  fun a0 a1 => G3 304 3 4 5 lt45 lt59 a0 (f41 h) a1

theorem c468 : W m 304 3 5 → ¬ E m 3 5 6 → ¬ E m 3 5 7 → False :=
  fun a0 a1 a2 => b1 (t := 3) (drops (r := 304) (i := 5) (b := 7) (by decide) (by decide) a0 (f41 h)) a1 a2

theorem c469 : E m 0 1 3 → ¬ W m 130 1 3 → False :=
  fun a0 a1 => G3 130 0 1 3 lt13 lt39 a0 a1 rfl

theorem c470 : E m 0 1 5 → ¬ W m 130 1 5 → False :=
  fun a0 a1 => G3 130 0 1 5 lt15 lt59 a0 a1 rfl

theorem c471 : E m 1 3 5 → ¬ W m 130 2 5 → W m 130 1 3 → False :=
  fun a0 a1 a2 => G3 130 1 3 5 lt35 lt59 a0 a1 a2

theorem c472 : E m 1 3 5 → ¬ W m 130 2 5 → W m 130 1 5 → False :=
  fun a0 a1 a2 => G4 130 1 3 5 lt35 lt59 a0 a1 a2

theorem c473 : E m 2 4 5 → ¬ W m 130 3 5 → W m 130 2 5 → False :=
  fun a0 a1 a2 => G4 130 2 4 5 lt45 lt59 a0 a1 a2

theorem c474 : E m 3 5 6 → W m 130 3 5 → False :=
  fun a0 a1 => G3 130 3 5 6 lt56 lt69 a0 (f42 h) a1

theorem c475 : E m 0 3 5 → ¬ W m 392 1 5 → False :=
  fun a0 a1 => G3 392 0 3 5 lt35 lt59 a0 a1 rfl

theorem c476 : ¬ W m 392 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → False :=
  fun a0 a1 a2 a3 => b28 (t := 0) (drops (r := 392) (i := 3) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c477 : W m 392 1 3 → ¬ W m 392 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b28 (t := 1) (drops (r := 392) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c478 : W m 392 1 5 → ¬ W m 392 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b5 (t := 1) (drops (r := 392) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c479 : E m 2 3 5 → ¬ W m 392 3 5 → W m 392 2 3 → False :=
  fun a0 a1 a2 => G3 392 2 3 5 lt35 lt59 a0 a1 a2

theorem c480 : W m 392 2 5 → ¬ W m 392 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b5 (t := 2) (drops (r := 392) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c481 : W m 392 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b5 (t := 3) (drops (r := 392) (i := 5) (b := 6) (by decide) (by decide) a0 (f43 h)) a1

theorem c482 : E m 0 3 4 → ¬ W m 424 1 4 → False :=
  fun a0 a1 => G3 424 0 3 4 lt34 lt49 a0 a1 rfl

theorem c483 : E m 0 3 6 → ¬ W m 424 1 6 → False :=
  fun a0 a1 => G3 424 0 3 6 lt36 lt69 a0 a1 rfl

theorem c484 : E m 0 4 5 → W m 424 1 4 → False :=
  fun a0 a1 => G0 424 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c485 : E m 0 4 6 → W m 424 1 6 → False :=
  fun a0 a1 => G5 424 0 4 6 lt46 lt69 a0 a1 bitZero bitZero

theorem c486 : E m 0 5 6 → ¬ W m 424 1 6 → False :=
  fun a0 a1 => G3 424 0 5 6 lt56 lt69 a0 a1 rfl

theorem c487 : ¬ W m 424 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → False :=
  fun a0 a1 a2 a3 => b28 (t := 0) (drops (r := 424) (i := 3) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c488 : W m 424 1 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b11 (t := 0) (rises (r := 424) (i := 4) (b := 3) (by decide) (by decide) bitZero a0) a1

theorem c489 : ¬ W m 424 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b5 (t := 0) (drops (r := 424) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c490 : W m 424 1 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 => b10 (t := 0) (rises (r := 424) (i := 6) (b := 3) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c491 : E m 1 3 5 → ¬ W m 424 2 3 → W m 424 1 3 → W m 424 1 5 → False :=
  fun a0 a1 a2 a3 => G2 424 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c492 : E m 1 4 5 → ¬ W m 424 2 4 → W m 424 1 4 → W m 424 1 5 → False :=
  fun a0 a1 a2 a3 => G2 424 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c493 : E m 1 4 6 → W m 424 2 6 → ¬ W m 424 1 4 → ¬ W m 424 1 6 → False :=
  fun a0 a1 a2 a3 => G5 424 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c494 : E m 1 5 6 → W m 424 2 5 → ¬ W m 424 1 6 → False :=
  fun a0 a1 a2 => G1 424 1 5 6 lt56 lt69 a0 a1 a2

theorem c495 : ¬ W m 424 1 4 → W m 424 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b11 (t := 1) (rises (r := 424) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c496 : ¬ W m 424 1 6 → W m 424 2 6 → ¬ E m 1 3 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 1) (rises (r := 424) (i := 6) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c497 : E m 2 3 4 → ¬ W m 424 3 4 → W m 424 2 3 → False :=
  fun a0 a1 a2 => G3 424 2 3 4 lt34 lt49 a0 a1 a2

theorem c498 : E m 2 3 4 → ¬ W m 424 3 4 → W m 424 2 4 → False :=
  fun a0 a1 a2 => G4 424 2 3 4 lt34 lt49 a0 a1 a2

theorem c499 : E m 2 4 5 → W m 424 3 5 → ¬ W m 424 2 4 → ¬ W m 424 2 5 → False :=
  fun a0 a1 a2 a3 => G5 424 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c500 : E m 2 5 6 → W m 424 3 5 → ¬ W m 424 2 6 → False :=
  fun a0 a1 a2 => G1 424 2 5 6 lt56 lt69 a0 a1 a2

theorem c501 : ¬ W m 424 2 5 → W m 424 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b12 (t := 2) (rises (r := 424) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c502 : ¬ W m 424 2 6 → W m 424 3 6 → ¬ E m 2 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 2) (rises (r := 424) (i := 6) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c503 : E m 3 5 6 → ¬ W m 424 3 5 → False :=
  fun a0 a1 => G0 424 3 5 6 lt56 lt69 a0 (f44 h) a1

theorem c504 : E m 3 5 6 → ¬ W m 424 3 6 → False :=
  fun a0 a1 => G1 424 3 5 6 lt56 lt69 a0 (f44 h) a1

theorem c505 : W m 424 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b19 (t := 3) (drops (r := 424) (i := 4) (b := 6) (by decide) (by decide) a0 (f45 h)) a1 a2

theorem c506 : ¬ W m 424 3 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 => b12 (t := 3) (rises (r := 424) (i := 5) (b := 3) (by decide) (by decide) a0 (f44 h)) a1 a2

theorem c507 : E m 0 3 4 → W m 450 1 3 → False :=
  fun a0 a1 => G0 450 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c508 : E m 0 3 4 → W m 450 1 4 → False :=
  fun a0 a1 => G5 450 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c509 : E m 0 4 5 → W m 450 1 5 → False :=
  fun a0 a1 => G5 450 0 4 5 lt45 lt59 a0 a1 bitZero bitZero

theorem c510 : W m 450 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b14 (t := 0) (rises (r := 450) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c511 : W m 450 1 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b8 (t := 0) (rises (r := 450) (i := 5) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c512 : E m 1 3 5 → W m 450 2 5 → ¬ W m 450 1 3 → ¬ W m 450 1 5 → False :=
  fun a0 a1 a2 a3 => G5 450 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c513 : ¬ W m 450 1 4 → W m 450 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b29 (t := 1) (rises (r := 450) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c514 : E m 2 4 5 → W m 450 3 5 → ¬ W m 450 2 4 → ¬ W m 450 2 5 → False :=
  fun a0 a1 a2 a3 => G5 450 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c515 : ¬ W m 450 2 5 → W m 450 3 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b8 (t := 2) (rises (r := 450) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c516 : ¬ W m 450 3 5 → ¬ E m 3 1 5 → ¬ E m 3 2 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b8 (t := 3) (rises (r := 450) (i := 5) (b := 1) (by decide) (by decide) a0 (f46 h)) a1 a2 a3 a4

theorem c517 : E m 0 4 7 → ¬ W m 80 1 7 → False :=
  fun a0 a1 => G3 80 0 4 7 lt47 lt79 a0 a1 rfl

theorem c518 : E m 0 5 6 → ¬ W m 80 1 6 → False :=
  fun a0 a1 => G4 80 0 5 6 lt56 lt69 a0 a1 rfl

theorem c519 : E m 1 6 7 → ¬ W m 80 2 6 → W m 80 1 6 → W m 80 1 7 → False :=
  fun a0 a1 a2 a3 => G2 80 1 6 7 lt67 lt79 a0 a1 a2 a3

theorem c520 : W m 80 2 6 → ¬ W m 80 3 6 → ¬ E m 2 6 7 → ¬ E m 2 6 8 → False :=
  fun a0 a1 a2 a3 => b13 (t := 2) (drops (r := 80) (i := 6) (b := 8) (by decide) (by decide) a0 a1) a2 a3

theorem c521 : E m 3 5 6 → W m 80 3 6 → False :=
  fun a0 a1 => G4 80 3 5 6 lt56 lt69 a0 (f47 h) a1

theorem c522 : E m 0 4 6 → W m 408 1 4 → False :=
  fun a0 a1 => G1 408 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c523 : E m 0 5 6 → W m 408 1 5 → False :=
  fun a0 a1 => G0 408 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c524 : E m 0 5 6 → W m 408 1 6 → False :=
  fun a0 a1 => G5 408 0 5 6 lt56 lt69 a0 a1 bitZero bitZero

theorem c525 : W m 408 1 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 => b12 (t := 0) (rises (r := 408) (i := 5) (b := 3) (by decide) (by decide) bitZero a0) a1 a2

theorem c526 : W m 408 1 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 => b10 (t := 0) (rises (r := 408) (i := 6) (b := 3) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c527 : E m 1 3 5 → W m 408 2 3 → ¬ W m 408 1 5 → False :=
  fun a0 a1 a2 => G1 408 1 3 5 lt35 lt59 a0 a1 a2

theorem c528 : E m 1 4 5 → W m 408 2 4 → ¬ W m 408 1 5 → False :=
  fun a0 a1 a2 => G1 408 1 4 5 lt45 lt59 a0 a1 a2

theorem c529 : E m 1 4 5 → W m 408 2 5 → ¬ W m 408 1 4 → ¬ W m 408 1 5 → False :=
  fun a0 a1 a2 a3 => G5 408 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c530 : E m 1 4 6 → W m 408 2 4 → ¬ W m 408 1 6 → False :=
  fun a0 a1 a2 => G1 408 1 4 6 lt46 lt69 a0 a1 a2

theorem c531 : E m 1 5 6 → W m 408 2 6 → ¬ W m 408 1 5 → ¬ W m 408 1 6 → False :=
  fun a0 a1 a2 a3 => G5 408 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c532 : ¬ W m 408 1 5 → W m 408 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 => b12 (t := 1) (rises (r := 408) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c533 : ¬ W m 408 1 6 → W m 408 2 6 → ¬ E m 1 3 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 1) (rises (r := 408) (i := 6) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c534 : E m 2 3 6 → W m 408 3 6 → ¬ W m 408 2 3 → ¬ W m 408 2 6 → False :=
  fun a0 a1 a2 a3 => G5 408 2 3 6 lt36 lt69 a0 a1 a2 a3

theorem c535 : E m 2 4 5 → W m 408 3 5 → ¬ W m 408 2 4 → ¬ W m 408 2 5 → False :=
  fun a0 a1 a2 a3 => G5 408 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c536 : E m 2 4 6 → W m 408 3 6 → ¬ W m 408 2 4 → ¬ W m 408 2 6 → False :=
  fun a0 a1 a2 a3 => G5 408 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c537 : E m 2 5 6 → W m 408 3 5 → ¬ W m 408 2 6 → False :=
  fun a0 a1 a2 => G1 408 2 5 6 lt56 lt69 a0 a1 a2

theorem c538 : ¬ W m 408 2 5 → W m 408 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b12 (t := 2) (rises (r := 408) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c539 : ¬ W m 408 2 6 → W m 408 3 6 → ¬ E m 2 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 2) (rises (r := 408) (i := 6) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c540 : E m 3 5 6 → ¬ W m 408 3 5 → False :=
  fun a0 a1 => G0 408 3 5 6 lt56 lt69 a0 (f48 h) a1

theorem c541 : E m 3 5 6 → ¬ W m 408 3 6 → False :=
  fun a0 a1 => G1 408 3 5 6 lt56 lt69 a0 (f48 h) a1

theorem c542 : ¬ W m 408 3 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 => b12 (t := 3) (rises (r := 408) (i := 5) (b := 3) (by decide) (by decide) a0 (f48 h)) a1 a2

theorem c543 : W m 476 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 => b21 (t := 0) (rises (r := 476) (i := 5) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c544 : E m 1 4 5 → W m 476 2 4 → ¬ W m 476 1 5 → False :=
  fun a0 a1 a2 => G1 476 1 4 5 lt45 lt59 a0 a1 a2

theorem c545 : ¬ W m 476 1 5 → W m 476 2 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b21 (t := 1) (rises (r := 476) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c546 : E m 2 3 4 → W m 476 3 3 → ¬ W m 476 2 4 → False :=
  fun a0 a1 a2 => G1 476 2 3 4 lt34 lt49 a0 a1 a2

theorem c547 : E m 2 3 5 → W m 476 3 3 → ¬ W m 476 2 5 → False :=
  fun a0 a1 a2 => G1 476 2 3 5 lt35 lt59 a0 a1 a2

theorem c548 : E m 2 4 5 → W m 476 3 4 → ¬ W m 476 2 5 → False :=
  fun a0 a1 a2 => G1 476 2 4 5 lt45 lt59 a0 a1 a2

theorem c549 : ¬ W m 476 2 4 → W m 476 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b22 (t := 2) (rises (r := 476) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c550 : ¬ W m 476 2 5 → W m 476 3 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b21 (t := 2) (rises (r := 476) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c551 : E m 3 3 4 → ¬ W m 476 3 4 → False :=
  fun a0 a1 => G1 476 3 3 4 lt34 lt49 a0 (f49 h) a1

theorem c552 : E m 3 4 5 → ¬ W m 476 3 5 → False :=
  fun a0 a1 => G1 476 3 4 5 lt45 lt59 a0 (f50 h) a1

theorem c553 : ¬ W m 476 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b20 (t := 3) (rises (r := 476) (i := 3) (b := 2) (by decide) (by decide) a0 (f49 h)) a1

theorem c554 : ¬ W m 476 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b22 (t := 3) (rises (r := 476) (i := 4) (b := 2) (by decide) (by decide) a0 (f50 h)) a1 a2

theorem c555 : ¬ W m 476 3 5 → ¬ E m 3 2 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 a3 => b21 (t := 3) (rises (r := 476) (i := 5) (b := 2) (by decide) (by decide) a0 (f51 h)) a1 a2 a3

theorem c556 : ¬ W m 464 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b17 (t := 0) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c557 : W m 464 1 4 → ¬ W m 464 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b17 (t := 1) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c558 : W m 464 2 4 → ¬ W m 464 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b17 (t := 2) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c559 : W m 464 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b17 (t := 3) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 (f52 h)) a1

theorem c560 : E m 0 4 5 → ¬ W m 368 1 4 → False :=
  fun a0 a1 => G2 368 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c561 : E m 0 5 7 → W m 368 1 5 → False :=
  fun a0 a1 => G1 368 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c562 : E m 0 6 7 → W m 368 1 6 → False :=
  fun a0 a1 => G1 368 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c563 : ¬ W m 368 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b1 (t := 0) (drops (r := 368) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c564 : ¬ W m 368 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b0 (t := 0) (drops (r := 368) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c565 : W m 368 1 7 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 a3 => b30 (t := 0) (rises (r := 368) (i := 7) (b := 4) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c566 : E m 1 5 6 → W m 368 2 5 → ¬ W m 368 1 6 → False :=
  fun a0 a1 a2 => G1 368 1 5 6 lt56 lt69 a0 a1 a2

theorem c567 : E m 1 5 6 → ¬ W m 368 2 5 → W m 368 1 5 → W m 368 1 6 → False :=
  fun a0 a1 a2 a3 => G2 368 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c568 : E m 1 5 7 → W m 368 2 5 → ¬ W m 368 1 7 → False :=
  fun a0 a1 a2 => G1 368 1 5 7 lt57 lt79 a0 a1 a2

theorem c569 : E m 1 6 7 → W m 368 2 6 → ¬ W m 368 1 7 → False :=
  fun a0 a1 a2 => G1 368 1 6 7 lt67 lt79 a0 a1 a2

theorem c570 : W m 368 1 4 → ¬ W m 368 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b9 (t := 1) (drops (r := 368) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c571 : ¬ W m 368 1 5 → W m 368 2 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b23 (t := 1) (rises (r := 368) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c572 : ¬ W m 368 1 6 → W m 368 2 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 => b24 (t := 1) (rises (r := 368) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c573 : ¬ W m 368 1 7 → W m 368 2 7 → ¬ E m 1 4 7 → ¬ E m 1 5 7 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 a3 a4 => b30 (t := 1) (rises (r := 368) (i := 7) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c574 : E m 2 4 5 → ¬ W m 368 3 4 → W m 368 2 4 → W m 368 2 5 → False :=
  fun a0 a1 a2 a3 => G2 368 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c575 : E m 2 5 6 → W m 368 3 5 → ¬ W m 368 2 5 → False :=
  fun a0 a1 a2 => G0 368 2 5 6 lt56 lt69 a0 a1 a2

theorem c576 : E m 2 5 6 → W m 368 3 5 → ¬ W m 368 2 6 → False :=
  fun a0 a1 a2 => G1 368 2 5 6 lt56 lt69 a0 a1 a2

theorem c577 : E m 2 5 7 → W m 368 3 5 → ¬ W m 368 2 7 → False :=
  fun a0 a1 a2 => G1 368 2 5 7 lt57 lt79 a0 a1 a2

theorem c578 : ¬ W m 368 2 5 → W m 368 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b23 (t := 2) (rises (r := 368) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c579 : ¬ W m 368 2 6 → W m 368 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 => b24 (t := 2) (rises (r := 368) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c580 : E m 3 5 6 → ¬ W m 368 3 5 → False :=
  fun a0 a1 => G0 368 3 5 6 lt56 lt69 a0 (f53 h) a1

theorem c581 : E m 3 5 6 → ¬ W m 368 3 6 → False :=
  fun a0 a1 => G1 368 3 5 6 lt56 lt69 a0 (f53 h) a1

theorem c582 : E m 3 5 7 → ¬ W m 368 3 5 → False :=
  fun a0 a1 => G0 368 3 5 7 lt57 lt79 a0 (f53 h) a1

theorem c583 : W m 368 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → ¬ E m 3 4 7 → False :=
  fun a0 a1 a2 a3 => b9 (t := 3) (drops (r := 368) (i := 4) (b := 7) (by decide) (by decide) a0 (f54 h)) a1 a2 a3

theorem c584 : ¬ W m 368 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b23 (t := 3) (rises (r := 368) (i := 5) (b := 4) (by decide) (by decide) a0 (f53 h)) a1

theorem c585 : E m 0 5 6 → ¬ W m 352 1 5 → False :=
  fun a0 a1 => G2 352 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c586 : E m 0 5 6 → ¬ W m 352 1 6 → False :=
  fun a0 a1 => G3 352 0 5 6 lt56 lt69 a0 a1 rfl

theorem c587 : E m 0 5 7 → W m 352 1 5 → False :=
  fun a0 a1 => G1 352 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c588 : E m 0 6 7 → W m 352 1 6 → False :=
  fun a0 a1 => G1 352 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c589 : ¬ W m 352 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b1 (t := 0) (drops (r := 352) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c590 : ¬ W m 352 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b0 (t := 0) (drops (r := 352) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c591 : W m 352 1 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 => b31 (t := 0) (rises (r := 352) (i := 7) (b := 5) (by decide) (by decide) bitZero a0) a1 a2

theorem c592 : E m 1 5 6 → W m 352 2 5 → ¬ W m 352 1 6 → False :=
  fun a0 a1 a2 => G1 352 1 5 6 lt56 lt69 a0 a1 a2

theorem c593 : E m 1 5 6 → ¬ W m 352 2 5 → W m 352 1 5 → W m 352 1 6 → False :=
  fun a0 a1 a2 a3 => G2 352 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c594 : E m 1 5 6 → ¬ W m 352 2 6 → W m 352 1 5 → False :=
  fun a0 a1 a2 => G3 352 1 5 6 lt56 lt69 a0 a1 a2

theorem c595 : E m 1 5 7 → W m 352 2 5 → ¬ W m 352 1 7 → False :=
  fun a0 a1 a2 => G1 352 1 5 7 lt57 lt79 a0 a1 a2

theorem c596 : E m 1 5 7 → ¬ W m 352 2 7 → W m 352 1 5 → False :=
  fun a0 a1 a2 => G3 352 1 5 7 lt57 lt79 a0 a1 a2

theorem c597 : E m 1 6 7 → W m 352 2 6 → ¬ W m 352 1 7 → False :=
  fun a0 a1 a2 => G1 352 1 6 7 lt67 lt79 a0 a1 a2

theorem c598 : E m 1 6 7 → ¬ W m 352 2 7 → W m 352 1 6 → False :=
  fun a0 a1 a2 => G3 352 1 6 7 lt67 lt79 a0 a1 a2

theorem c599 : W m 352 1 5 → ¬ W m 352 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → False :=
  fun a0 a1 a2 a3 => b1 (t := 1) (drops (r := 352) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c600 : ¬ W m 352 1 5 → W m 352 2 5 → False :=
  fun a0 a1 => b32 (t := 1) (rises (r := 352) (i := 5) (b := 5) (by decide) (by decide) a0 a1)

theorem c601 : W m 352 1 6 → ¬ W m 352 2 6 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 => b0 (t := 1) (drops (r := 352) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c602 : ¬ W m 352 1 6 → W m 352 2 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b6 (t := 1) (rises (r := 352) (i := 6) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c603 : ¬ W m 352 1 7 → W m 352 2 7 → ¬ E m 1 5 7 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 a3 => b31 (t := 1) (rises (r := 352) (i := 7) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c604 : E m 2 5 6 → ¬ W m 352 3 5 → W m 352 2 5 → W m 352 2 6 → False :=
  fun a0 a1 a2 a3 => G2 352 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c605 : E m 2 5 6 → ¬ W m 352 3 6 → W m 352 2 5 → False :=
  fun a0 a1 a2 => G3 352 2 5 6 lt56 lt69 a0 a1 a2

theorem c606 : E m 2 5 6 → W m 352 3 6 → ¬ W m 352 2 5 → ¬ W m 352 2 6 → False :=
  fun a0 a1 a2 a3 => G5 352 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c607 : E m 2 5 7 → W m 352 3 5 → ¬ W m 352 2 7 → False :=
  fun a0 a1 a2 => G1 352 2 5 7 lt57 lt79 a0 a1 a2

theorem c608 : E m 2 5 7 → ¬ W m 352 3 5 → W m 352 2 5 → W m 352 2 7 → False :=
  fun a0 a1 a2 a3 => G2 352 2 5 7 lt57 lt79 a0 a1 a2 a3

theorem c609 : E m 2 6 7 → W m 352 3 6 → ¬ W m 352 2 6 → False :=
  fun a0 a1 a2 => G0 352 2 6 7 lt67 lt79 a0 a1 a2

theorem c610 : E m 2 6 7 → W m 352 3 6 → ¬ W m 352 2 7 → False :=
  fun a0 a1 a2 => G1 352 2 6 7 lt67 lt79 a0 a1 a2

theorem c611 : W m 352 2 5 → ¬ W m 352 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → False :=
  fun a0 a1 a2 a3 => b1 (t := 2) (drops (r := 352) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c612 : ¬ W m 352 2 5 → W m 352 3 5 → False :=
  fun a0 a1 => b32 (t := 2) (rises (r := 352) (i := 5) (b := 5) (by decide) (by decide) a0 a1)

theorem c613 : W m 352 2 6 → ¬ W m 352 3 6 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 => b0 (t := 2) (drops (r := 352) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c614 : ¬ W m 352 2 6 → W m 352 3 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b6 (t := 2) (rises (r := 352) (i := 6) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c615 : W m 352 2 7 → ¬ W m 352 3 7 → False :=
  fun a0 a1 => b33 (t := 2) (drops (r := 352) (i := 7) (b := 7) (by decide) (by decide) a0 a1)

theorem c616 : ¬ W m 352 2 7 → W m 352 3 7 → ¬ E m 2 5 7 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 a3 => b31 (t := 2) (rises (r := 352) (i := 7) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c617 : E m 3 5 6 → W m 352 3 5 → W m 352 3 6 → False :=
  fun a0 a1 a2 => G2 352 3 5 6 lt56 lt69 a0 (f55 h) a1 a2

theorem c618 : E m 3 5 6 → ¬ W m 352 3 5 → ¬ W m 352 3 6 → False :=
  fun a0 a1 a2 => G5 352 3 5 6 lt56 lt69 a0 (f56 h) a1 a2

theorem c619 : E m 3 5 7 → W m 352 3 5 → W m 352 3 7 → False :=
  fun a0 a1 a2 => G2 352 3 5 7 lt57 lt79 a0 (f55 h) a1 a2

theorem c620 : E m 3 6 7 → ¬ W m 352 3 7 → False :=
  fun a0 a1 => G1 352 3 6 7 lt67 lt79 a0 (f56 h) a1

theorem c621 : W m 352 3 5 → ¬ E m 3 5 6 → ¬ E m 3 5 7 → False :=
  fun a0 a1 a2 => b1 (t := 3) (drops (r := 352) (i := 5) (b := 7) (by decide) (by decide) a0 (f55 h)) a1 a2

theorem c622 : ¬ W m 352 3 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b6 (t := 3) (rises (r := 352) (i := 6) (b := 5) (by decide) (by decide) a0 (f56 h)) a1

theorem c623 : ¬ W m 352 3 7 → ¬ E m 3 5 7 → ¬ E m 3 6 7 → False :=
  fun a0 a1 a2 => b31 (t := 3) (rises (r := 352) (i := 7) (b := 5) (by decide) (by decide) a0 (f57 h)) a1 a2

theorem c624 : W m 352 3 5 → W m 352 3 6 → W m 352 3 7 → False :=
  by
    intro a0 a1 a2
    have u0 := (c617 h · a0 a1)
    have u1 := (c619 h · a0 a2)
    exact c621 h a0 u0 u1

theorem c625 : W m 352 2 5 → W m 352 2 6 → W m 352 2 7 → ¬ W m 352 3 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c604 h · a3 a0 a1)
    have u1 := (c608 h · a3 a0 a2)
    exact c611 h a0 a3 u0 u1

theorem c626 : E m 2 4 5 → ¬ W m 471 2 5 → ¬ W m 468 2 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c135 h a0 · a1)
    have u1 := (c370 h a0 · a2)
    have u2 := (c138 h · u0)
    have u3 := (c139 h · u0)
    exact c373 h u1 u2 u3

theorem c627 : E m 0 5 7 → ¬ W m 416 2 5 → False :=
  by
    intro a0 a1
    have u0 := (c12 h · a0)
    have u1 := (c14 h · a0)
    have u2 := (c16 h · a0)
    have u3 := (c19 h · a0)
    have u4 := (c21 h · a0)
    have u5 := (c22 h · a0)
    have u6 := yes (c556 h · u4)
    have u7 := (c367 h · u2 u3 u4)
    have u8 := (c543 h · u2 u3 u4)
    have u9 := (c129 h · u0 u1 u2 u3 u4)
    have u10 := (c395 h · u3 u4)
    have u11 := yes (c210 h · u5)
    have u12 := yes (c213 h u11 a1 ·)
    have u13 := (c48 h · u12)
    have u14 := (c50 h · u12)
    have u15 := (c52 h · u12)
    have u16 := (c54 h · u12)
    have u17 := (c56 h · u12)
    have u18 := yes (c557 h u6 · u17)
    have u19 := (c397 h u10 · u16 u17)
    have u20 := (c369 h u7 · u15 u16 u17)
    have u21 := (c545 h u8 · u15 u16 u17)
    have u22 := (c132 h u9 · u13 u14 u15 u16 u17)
    have u23 := (c626 h · u22 u20)
    have u24 := yes (c558 h u18 · u23)
    have u25 := yes (c559 h u24 ·)
    have u26 := yes (c401 h u25 ·)
    have u27 := yes (c400 h u19 u26 · u23)
    have u28 := (c134 h u27 · u22)
    have u29 := (c547 h u27 · u21)
    have u30 := (c137 h · u28)
    exact c553 h u29 u30

theorem c628 : ¬ E m 0 4 5 → W m 304 2 6 → ¬ E m 1 4 6 → ¬ E m 1 4 5 → ¬ W m 440 2 5 → ¬ E m 0 4 7 → ¬ E m 0 4 6 → ¬ W m 400 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := yes (c556 h · a0)
    have u1 := yes (c377 h · a0 a6)
    have u2 := yes (c459 h · a0 a6 a5)
    have u3 := yes (c557 h u0 · a3)
    have u4 := yes (c379 h u1 · a3 a2)
    have u5 := (c383 h · a7 u4)
    have u6 := yes (c558 h u3 · u5)
    have u7 := yes (c559 h u6 ·)
    have u8 := (c102 h · u7)
    have u9 := yes (c286 h u7 ·)
    have u10 := yes (c351 h u7 ·)
    have u11 := (c389 h u7 ·)
    have u12 := (c467 h u7 ·)
    have u13 := (c314 h · u8)
    have u14 := yes (c284 h a4 u9 · u5)
    have u15 := yes (c385 h u4 u11 u5 ·)
    have u16 := (c72 h · u14)
    have u17 := yes (c349 h u15 u10 ·)
    have u18 := (c465 h u15 u12 · a1)
    have u19 := (c313 h · u13 u16)
    have u20 := yes (c463 h u2 u18 a3 a2 ·)
    have u21 := (c37 h · u20)
    have u22 := (c39 h · u20)
    have u23 := (c41 h · u20)
    have u24 := (c44 h · u20)
    have u25 := (c312 h · u19 u24)
    have u26 := yes (c348 h · u17 u21 u22 u23 u24)
    have u27 := yes (c311 h u25 ·)
    exact c344 h u27 u26

theorem c629 : ¬ E m 2 4 5 → W m 392 1 3 → ¬ W m 427 1 4 → ¬ W m 368 2 5 → ¬ E m 1 3 6 → ¬ E m 1 3 5 → ¬ W m 440 2 5 → ¬ W m 427 2 5 → ¬ W m 392 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c578 h a3 · a0)
    have u1 := yes (c584 h u0 ·)
    have u2 := yes (c195 h u1 ·)
    have u3 := yes (c286 h u1 ·)
    have u4 := yes (c284 h a6 u3 · a0)
    have u5 := (c479 h u4 a8 ·)
    have u6 := yes (c186 h u4 u2 · a7)
    have u7 := yes (c477 h a1 u5 · a5 a4)
    exact c178 h u7 u6 a2

theorem c630 : W m 392 1 3 → ¬ W m 427 1 4 → ¬ W m 392 3 5 → ¬ W m 368 2 5 → ¬ E m 1 3 6 → ¬ E m 1 3 5 → ¬ W m 440 2 5 → ¬ W m 427 2 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := yes (c629 h · a0 a1 a3 a4 a5 a6 a7 a2)
    have u1 := (c188 h u0 · a7)
    have u2 := (c280 h u0 · a6)
    have u3 := (c193 h · u1)
    exact c287 h u2 u3

theorem c631 : E m 0 6 7 → ¬ E m 0 5 7 → ¬ W m 290 2 5 → W m 352 2 6 → ¬ E m 3 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c481 h · a4)
    have u1 := (c391 h · a4)
    have u2 := (c23 h · a0)
    have u3 := (c24 h · a0)
    have u4 := (c25 h · a0)
    have u5 := (c26 h · a0)
    have u6 := (c28 h · a0)
    have u7 := (c29 h · a0)
    have u8 := (c31 h · a0)
    have u9 := (c562 h a0 ·)
    have u10 := (c588 h a0 ·)
    have u11 := (c177 h · u2 u3 u4 u5 u6 u7)
    have u12 := (c270 h · u5 u6 u7)
    have u13 := yes (c252 h · u7 a1)
    have u14 := yes (c460 h · u7 a1)
    have u15 := yes (c602 h u10 a3 ·)
    have u16 := (c182 h u15 · u11)
    have u17 := (c274 h u15 · u12)
    have u18 := (c253 h · a2 u13)
    have u19 := (c255 h · a2 u13)
    have u20 := (c65 h · u15)
    have u21 := (c68 h · u15)
    have u22 := yes (c462 h u15 · u14)
    have u23 := (c566 h u15 · u9)
    have u24 := yes (c628 h · u22 u21 u19 u17 u8 u6 u1)
    have u25 := (c6 h · u24)
    have u26 := (c17 h · u24)
    have u27 := (c173 h u24 ·)
    have u28 := yes (c476 h · u25 u26 u5)
    exact c630 h u28 u27 u0 u23 u20 u18 u17 u16

theorem c632 : ¬ E m 2 5 6 → ¬ E m 2 5 7 → W m 352 2 6 → W m 352 2 7 → ¬ W m 290 3 5 → ¬ E m 3 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c481 h · a5)
    have u1 := (c391 h · a5)
    have u2 := (c215 h · a5)
    have u3 := (c386 h · u1 a0)
    have u4 := (c214 h · u2 a0)
    have u5 := (c480 h · u0 a0)
    have u6 := (c261 h · a4 a0 a1)
    have u7 := (c627 h · u4)
    have u8 := (c631 h · u7 u6 a2 a5)
    have u9 := (c591 h · u7 u8)
    have u10 := (c597 h · a2 u9)
    have u11 := yes (c603 h u9 a3 · u10)
    have u12 := (c49 h · u11)
    have u13 := (c51 h · u11)
    have u14 := (c53 h · u11)
    have u15 := (c55 h · u11)
    have u16 := (c57 h · u11)
    have u17 := (c58 h · u11)
    have u18 := (c213 h · u4 u17)
    have u19 := (c380 h · u3 u17)
    have u20 := (c478 h · u5 u17)
    have u21 := yes (c210 h u18 ·)
    have u22 := (c374 h · u19)
    have u23 := (c475 h · u20)
    have u24 := (c11 h · u21)
    have u25 := (c13 h · u21)
    have u26 := (c15 h · u21)
    have u27 := (c268 h u21 ·)
    have u28 := (c300 h u21 ·)
    have u29 := yes (c556 h · u22)
    have u30 := (c367 h · u26 u23 u22)
    have u31 := (c543 h · u26 u23 u22)
    have u32 := (c129 h · u24 u25 u26 u23 u22)
    have u33 := (c278 h u27 · u15 u16)
    have u34 := (c301 h u28 · u12 u13 u14 u15 u16)
    have u35 := yes (c557 h u29 · u16)
    have u36 := (c369 h u30 · u14 u15 u16)
    have u37 := (c545 h u31 · u14 u15 u16)
    have u38 := (c132 h u32 · u12 u13 u14 u15 u16)
    have u39 := (c626 h · u38 u36)
    have u40 := yes (c558 h u35 · u39)
    have u41 := yes (c559 h u40 ·)
    have u42 := yes (c286 h u41 ·)
    have u43 := yes (c284 h u33 u42 · u39)
    have u44 := (c302 h u43 · u34)
    have u45 := (c547 h u43 · u37)
    have u46 := (c303 h · u44)
    exact c553 h u45 u46

theorem c633 : ¬ E m 1 5 6 → ¬ W m 464 2 4 → ¬ W m 440 2 5 → ¬ W m 352 2 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c277 h · a2 a0)
    have u1 := (c265 h · u0)
    have u2 := yes (c269 h u0 ·)
    have u3 := yes (c556 h · u1)
    have u4 := yes (c585 h u2 ·)
    have u5 := yes (c557 h u3 a1 ·)
    have u6 := yes (c599 h u4 a3 a0 ·)
    exact c57 h u5 u6

theorem c634 : ¬ W m 440 2 5 → E m 2 5 6 → ¬ W m 352 2 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c88 h · a1)
    have u1 := (c281 h a1 · a0)
    have u2 := (c286 h · u1)
    have u3 := yes (c453 h · u2)
    have u4 := (c559 h · u2)
    have u5 := yes (c288 h u1 · u2)
    have u6 := yes (c447 h · u3 u0)
    have u7 := (c558 h · u4 u0)
    have u8 := yes (c194 h u5 ·)
    have u9 := yes (c189 h a1 u8 ·)
    have u10 := yes (c633 h · u7 a0 a2)
    have u11 := yes (c181 h u10 u9 ·)
    have u12 := yes (c439 h u10 u6 ·)
    have u13 := yes (c182 h u10 u9 ·)
    have u14 := (c175 h · u11)
    have u15 := yes (c438 h u12 · u14)
    exact c174 h u15 u13

theorem c635 : E m 1 5 6 → W m 440 2 5 → W m 352 2 7 → False :=
  by
    intro a0 a1 a2
    have u0 := (c58 h a0 ·)
    have u1 := (c70 h a0 ·)
    have u2 := yes (c273 h a0 a1 ·)
    have u3 := yes (c274 h a0 a1 ·)
    have u4 := yes (c603 h · a2 u0 u1)
    have u5 := (c268 h · u2)
    have u6 := (c211 h · u5)
    have u7 := (c212 h a0 · u6)
    have u8 := (c627 h · u7)
    have u9 := yes (c591 h u4 u8 ·)
    have u10 := (c26 h · u9)
    have u11 := (c28 h · u9)
    exact c270 h u3 u10 u11 u5

theorem c636 : ¬ E m 1 6 7 → W m 336 1 4 → ¬ W m 472 1 5 → ¬ W m 466 1 5 → ¬ W m 368 1 5 → W m 336 1 6 → W m 322 1 6 → E m 2 5 6 → ¬ W m 336 3 5 → ¬ W m 322 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c88 h · a7)
    have u1 := (c85 h · a7)
    have u2 := (c83 h · a7)
    have u3 := (c81 h · a7)
    have u4 := yes (c121 h a6 · a0)
    have u5 := yes (c430 h a5 · a0)
    have u6 := (c123 h a7 a9 · u4)
    have u7 := (c431 h a7 a8 · u5)
    have u8 := (c428 h · u7 a1)
    have u9 := (c571 h a4 · u8)
    have u10 := (c575 h a7 · u9)
    have u11 := yes (c584 h u10 ·)
    have u12 := yes (c299 h u11 ·)
    have u13 := yes (c401 h u11 ·)
    have u14 := yes (c298 h · u12 u3 u2 u1 u0)
    have u15 := yes (c400 h · u13 u1 u0)
    have u16 := yes (c397 h a2 u15 · u8)
    have u17 := (c119 h u16 u6 ·)
    have u18 := yes (c297 h u16 u14 · a3)
    have u19 := (c116 h · u17)
    have u20 := (c294 h · u18)
    exact c295 h u18 u19 u20

theorem c637 : E m 1 6 7 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → ¬ E m 1 5 6 → E m 2 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c438 h · a1 a2)
    have u1 := (c61 h · a0)
    have u2 := (c63 h · a0)
    have u3 := (c66 h · a0)
    have u4 := (c69 h · a0)
    have u5 := (c443 h u0 · u4 a3)
    have u6 := (c445 h a4 · u5)
    have u7 := yes (c453 h u6 ·)
    have u8 := yes (c286 h u7 ·)
    have u9 := yes (c343 h u7 ·)
    have u10 := yes (c282 h a4 u8 ·)
    have u11 := yes (c341 h a4 u9 ·)
    have u12 := yes (c279 h · u10 u3 u4 a3)
    have u13 := yes (c340 h · u11 u1 u2 u3 u4 a3)
    have u14 := yes (c270 h u12 · a1 a2)
    exact c335 h u14 u13

theorem c638 : ¬ W m 368 1 5 → ¬ W m 472 1 5 → ¬ E m 1 6 7 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → W m 336 1 6 → W m 322 1 6 → E m 2 5 6 → ¬ W m 336 3 5 → ¬ W m 322 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c394 h · a1)
    have u1 := (c393 h · a1)
    have u2 := yes (c563 h a0 a4 ·)
    have u3 := (c14 h · u2)
    have u4 := (c16 h · u2)
    have u5 := (c30 h · u2)
    have u6 := (c296 h · u3 u4 u1 u0)
    have u7 := yes (c426 h · u0 a3 u5)
    exact c636 h a2 u7 a1 u6 a0 a5 a6 a7 a8 a9

theorem c639 : ¬ W m 472 1 5 → W m 472 2 5 → ¬ E m 1 6 7 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → ¬ E m 0 6 7 → E m 2 5 6 → W m 352 2 7 → ¬ W m 336 3 5 → ¬ W m 322 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := yes (c427 h · a5)
    have u1 := yes (c118 h · a5)
    have u2 := yes (c638 h · a0 a2 a3 a4 u0 u1 a6 a8 a9)
    have u3 := (c561 h · u2)
    have u4 := (c591 h · u3 a5)
    have u5 := yes (c603 h u4 a7 · a2)
    have u6 := (c55 h · u5)
    have u7 := (c57 h · u5)
    exact c397 h a0 a1 u6 u7

theorem c640 : E m 1 5 7 → W m 476 2 5 → W m 467 2 5 → W m 458 2 5 → W m 214 2 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c49 h · a0)
    have u1 := (c51 h · a0)
    have u2 := (c53 h · a0)
    have u3 := (c55 h · a0)
    have u4 := (c57 h · a0)
    have u5 := yes (c306 h a0 a4 ·)
    have u6 := yes (c455 h · a2 u0 u1 u2 u3 u4)
    have u7 := yes (c415 h · a3 u1 u2 u3 u4)
    have u8 := yes (c545 h · a1 u2 u3 u4)
    have u9 := (c304 h · u5)
    have u10 := (c454 h · u6)
    have u11 := (c414 h · u7)
    exact c543 h u8 u10 u9 u11

theorem c641 : E m 3 4 5 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → ¬ E m 0 6 7 → E m 2 5 6 → ¬ W m 352 2 5 → W m 352 2 7 → ¬ W m 336 3 5 → ¬ W m 322 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := yes (c427 h · a3)
    have u1 := yes (c634 h · a4 a5)
    have u2 := (c635 h · u1 a6)
    have u3 := (c637 h · a1 a2 u2 a4)
    have u4 := yes (c430 h u0 · u3)
    have u5 := (c431 h a4 a7 · u4)
    have u6 := (c88 h · a4)
    have u7 := (c85 h · a4)
    have u8 := (c83 h · a4)
    have u9 := (c81 h · a4)
    have u10 := (c79 h · a4)
    have u11 := yes (c309 h a0 ·)
    have u12 := yes (c401 h a0 ·)
    have u13 := yes (c417 h a0 ·)
    have u14 := yes (c457 h a0 ·)
    have u15 := yes (c552 h a0 ·)
    have u16 := yes (c307 h a4 u11 ·)
    have u17 := yes (c400 h · u12 u7 u6)
    have u18 := yes (c416 h · u13 u9 u8 u7 u6)
    have u19 := yes (c456 h · u14 u10 u9 u8 u7 u6)
    have u20 := yes (c550 h · u15 u8 u7 u6)
    have u21 := yes (c639 h · u17 u3 a1 a2 a3 a4 a6 a7 a8)
    have u22 := (c640 h · u20 u19 u18 u16)
    have u23 := (c599 h · a5 u2 u22)
    have u24 := (c429 h · u5 u2 u22)
    have u25 := yes (c589 h u23 a2 ·)
    have u26 := (c423 h · u24)
    have u27 := (c19 h · u25)
    exact c395 h u21 u27 u26

theorem c642 : ¬ E m 0 4 6 → ¬ E m 0 5 6 → ¬ E m 0 6 7 → E m 2 5 6 → ¬ W m 352 2 5 → W m 352 2 7 → ¬ W m 336 3 5 → ¬ W m 322 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := yes (c634 h · a3 a4)
    have u1 := (c635 h · u0 a5)
    have u2 := (c88 h · a3)
    have u3 := (c438 h · a0 a1)
    have u4 := (c637 h · a0 a1 u1 a3)
    have u5 := (c641 h · a0 a1 a2 a3 a4 a5 a6 a7)
    have u6 := yes (c453 h · u5)
    have u7 := (c559 h · u5)
    have u8 := yes (c584 h · u5)
    have u9 := yes (c445 h a3 u6 ·)
    have u10 := (c558 h · u7 u2)
    have u11 := yes (c578 h · u8 u2)
    have u12 := yes (c443 h u3 u9 · u1)
    have u13 := (c45 h · u12)
    have u14 := yes (c571 h · u11 u13)
    have u15 := (c557 h · u10 u13)
    have u16 := (c561 h · u14)
    have u17 := yes (c556 h u15 ·)
    have u18 := (c591 h · u16 a2)
    have u19 := (c10 h u17 ·)
    have u20 := yes (c603 h u18 a5 · u4)
    have u21 := (c565 h · u19 u16 a2)
    exact c568 h u20 u11 u21

theorem c643 : ¬ E m 1 6 7 → E m 0 4 6 → W m 336 1 6 → ¬ E m 1 5 6 → E m 2 5 6 → ¬ W m 336 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c9 h · a1)
    have u1 := yes (c556 h · u0)
    have u2 := yes (c424 h a1 ·)
    have u3 := yes (c289 h a1 ·)
    have u4 := yes (c235 h a1 ·)
    have u5 := (c174 h a1 ·)
    have u6 := (c88 h · a4)
    have u7 := yes (c430 h a2 · a0)
    have u8 := yes (c242 h u4 · a0)
    have u9 := (c431 h a4 a5 · u7)
    have u10 := yes (c243 h a4 · u8)
    have u11 := (c428 h · u9 u2)
    have u12 := yes (c248 h u10 ·)
    have u13 := yes (c557 h u1 · u11)
    have u14 := (c293 h u12 ·)
    have u15 := yes (c558 h u13 · u6)
    have u16 := (c292 h a4 u14 ·)
    have u17 := yes (c559 h u15 ·)
    have u18 := (c290 h · u16 u3)
    have u19 := yes (c291 h u3 u16 a0 ·)
    have u20 := yes (c195 h u17 ·)
    have u21 := (c60 h · u19)
    have u22 := (c62 h · u19)
    have u23 := (c64 h · u19)
    have u24 := (c67 h · u19)
    have u25 := yes (c190 h a4 u20 ·)
    exact c184 h u5 u25 u21 u22 u23 u24 u18 a3

theorem c644 : E m 0 4 6 → W m 336 1 6 → ¬ E m 1 5 6 → E m 2 5 6 → ¬ W m 336 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c174 h a0 ·)
    have u1 := (c485 h a0 ·)
    have u2 := yes (c643 h · a0 a1 a2 a3 a4)
    have u3 := (c59 h · u2)
    have u4 := (c61 h · u2)
    have u5 := (c63 h · u2)
    have u6 := (c66 h · u2)
    have u7 := (c69 h · u2)
    have u8 := (c184 h u0 · u3 u4 u5 u6 u7 a2)
    have u9 := (c496 h u1 · u6 u7 a2)
    have u10 := (c190 h a3 · u8)
    have u11 := (c500 h a3 · u9)
    have u12 := (c194 h · u10)
    have u13 := (c195 h · u10)
    exact c506 h u11 u12 u13

theorem c645 : E m 2 5 6 → ¬ W m 352 2 5 → W m 352 2 6 → W m 352 2 7 → ¬ W m 336 3 5 → ¬ W m 322 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c634 h · a0 a1)
    have u1 := (c635 h · u0 a3)
    have u2 := yes (c602 h · a2 u1)
    have u3 := (c588 h · u2)
    have u4 := yes (c427 h · u3)
    have u5 := (c644 h · u4 u1 a0 a4)
    have u6 := yes (c642 h u5 · u3 a0 a1 a3 a4 a5)
    have u7 := (c268 h u6 ·)
    have u8 := yes (c585 h u6 ·)
    have u9 := yes (c599 h u8 a1 u1 ·)
    have u10 := (c55 h · u9)
    have u11 := (c57 h · u9)
    exact c278 h u7 u0 u10 u11

theorem c646 : ¬ E m 1 5 6 → ¬ E m 0 4 6 → ¬ E m 2 4 5 → ¬ E m 2 3 5 → ¬ E m 2 2 5 → ¬ E m 2 1 5 → ¬ W m 416 2 5 → ¬ W m 400 2 5 → W m 352 2 6 → W m 352 2 7 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c627 h · a6)
    have u1 := yes (c602 h · a8 a0)
    have u2 := (c380 h · a7 a0)
    have u3 := (c213 h · a6 a0)
    have u4 := (c588 h · u1)
    have u5 := (c374 h · u2)
    have u6 := yes (c210 h u3 ·)
    have u7 := (c591 h · u0 u4)
    have u8 := yes (c556 h · u5)
    have u9 := yes (c377 h · u5 a1)
    have u10 := (c305 h u6 ·)
    have u11 := (c597 h · a8 u7)
    have u12 := yes (c603 h u7 a9 · u11)
    have u13 := (c378 h · a7 u9)
    have u14 := (c306 h u12 · u10)
    have u15 := yes (c557 h u8 · u13)
    have u16 := (c308 h u14 · a5 a4 a3 a2)
    have u17 := yes (c558 h u15 · a2)
    have u18 := (c309 h · u16)
    exact c559 h u17 u18

theorem c647 : E m 1 5 6 → ¬ E m 0 5 7 → W m 352 2 6 → W m 352 2 7 → ¬ E m 3 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c58 h a0 ·)
    have u1 := (c70 h a0 ·)
    have u2 := yes (c603 h · a3 u0 u1)
    have u3 := yes (c591 h u2 a1 ·)
    have u4 := (c251 h u3 ·)
    have u5 := yes (c631 h u3 a1 · a2 a4)
    exact c256 h a0 u5 u4

theorem c648 : W m 352 2 6 → W m 352 2 7 → ¬ W m 336 3 5 → ¬ W m 290 3 5 → ¬ W m 322 3 5 → ¬ E m 3 5 6 → ¬ W m 352 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c391 h · a5)
    have u1 := (c215 h · a5)
    have u2 := (c625 h · a0 a1 a6)
    have u3 := (c645 h · u2 a0 a1 a2 a4)
    have u4 := (c386 h · u0 u3)
    have u5 := (c214 h · u1 u3)
    have u6 := yes (c632 h u3 · a0 a1 a3 a5)
    have u7 := (c627 h · u5)
    have u8 := (c82 h · u6)
    have u9 := (c84 h · u6)
    have u10 := (c86 h · u6)
    have u11 := (c89 h · u6)
    have u12 := (c647 h · u7 a0 a1 a5)
    have u13 := (c213 h · u5 u12)
    have u14 := yes (c646 h u12 · u11 u10 u9 u8 u5 u4 a0 a1)
    have u15 := yes (c210 h u13 ·)
    exact c27 h u14 u15

theorem c649 : E m 0 4 6 → ¬ E m 1 5 6 → E m 2 5 6 → ¬ W m 336 3 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c425 h a0 ·)
    exact c644 h a0 u0 a1 a2 a3

theorem c650 : ¬ W m 400 2 5 → W m 432 3 6 → ¬ W m 400 2 6 → W m 432 1 4 → W m 400 1 4 → ¬ E m 1 4 6 → E m 2 5 6 → ¬ E m 3 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c96 h · a6)
    have u1 := (c88 h · a6)
    have u2 := (c378 h · a0 a4)
    have u3 := (c384 h a6 · a0 a2)
    have u4 := yes (c440 h a3 · u2 a5)
    have u5 := yes (c392 h u3 · a7)
    have u6 := yes (c446 h u4 · u1 u0)
    exact c450 h u5 u6 a1

theorem c651 : E m 3 3 5 → ¬ W m 440 2 4 → ¬ W m 471 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c101 h · a0)
    have u1 := yes (c140 h a0 ·)
    have u2 := yes (c287 h · u0)
    have u3 := (c133 h · u1 a2)
    exact c283 h a1 u2 u3

theorem c652 : E m 1 6 7 → ¬ E m 0 4 6 → ¬ E m 1 5 6 → E m 2 5 6 → ¬ E m 3 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c66 h · a0)
    have u1 := (c69 h · a0)
    have u2 := yes (c637 h a0 a1 · a2 a3)
    have u3 := (c11 h · u2)
    have u4 := (c13 h · u2)
    have u5 := (c15 h · u2)
    have u6 := (c18 h · u2)
    have u7 := (c20 h · u2)
    have u8 := (c268 h u2 ·)
    have u9 := (c375 h u2 ·)
    have u10 := (c376 h u2 ·)
    have u11 := yes (c436 h u2 ·)
    have u12 := (c524 h u2 ·)
    have u13 := (c129 h · u3 u4 u5 u6 u7)
    have u14 := (c543 h · u5 u6 u7)
    have u15 := yes (c377 h · u7 a1)
    have u16 := yes (c437 h · u7 a1)
    have u17 := (c382 h u10 · u1 a2)
    have u18 := yes (c442 h u11 ·)
    have u19 := (c533 h u12 · u0 u1 a2)
    have u20 := yes (c448 h u18 ·)
    have u21 := (c537 h a3 · u19)
    have u22 := yes (c650 h · u20 u17 u16 u15 u1 a3 a4)
    have u23 := yes (c381 h u9 u22 ·)
    have u24 := (c130 h u23 · u13)
    have u25 := (c271 h u23 · u8)
    have u26 := (c544 h u23 · u14)
    have u27 := (c651 h · u25 u24)
    have u28 := yes (c542 h u21 u27 ·)
    have u29 := yes (c285 h u28 ·)
    have u30 := yes (c283 h u25 u29 ·)
    have u31 := (c133 h u30 · u24)
    have u32 := (c546 h u30 · u26)
    have u33 := (c137 h · u31)
    exact c553 h u32 u33

theorem c653 : E m 1 4 5 → ¬ W m 440 1 6 → ¬ W m 434 1 6 → ¬ W m 368 1 6 → W m 290 1 5 → ¬ E m 1 5 6 → E m 2 5 6 → ¬ W m 290 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c45 h a0 ·)
    have u1 := yes (c255 h a0 · a4)
    have u2 := (c572 h a3 · u0 a5)
    have u3 := (c259 h a6 a7 u1 ·)
    have u4 := (c576 h a6 · u2)
    have u5 := yes (c584 h u4 ·)
    have u6 := yes (c286 h u5 ·)
    have u7 := yes (c343 h u5 ·)
    have u8 := yes (c282 h a6 u6 ·)
    have u9 := yes (c341 h a6 u7 ·)
    have u10 := yes (c279 h a1 u8 · u0 a5)
    have u11 := (c254 h u10 u3 ·)
    have u12 := yes (c338 h u10 u9 · a2)
    have u13 := (c249 h · u11)
    have u14 := (c334 h · u12)
    exact c336 h u12 u13 u14

theorem c654 : E m 1 3 6 → ¬ W m 290 2 6 → W m 434 2 6 → ¬ W m 434 1 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c254 h a0 a1 ·)
    have u1 := yes (c338 h a0 a2 · a3)
    have u2 := (c249 h · u0)
    have u3 := (c334 h · u1)
    exact c336 h u1 u2 u3

theorem c655 : E m 3 4 5 → ¬ W m 440 1 6 → ¬ W m 434 1 6 → ¬ W m 427 1 6 → ¬ E m 0 4 7 → W m 304 1 5 → W m 290 1 5 → ¬ E m 0 4 6 → ¬ E m 1 5 6 → E m 2 5 6 → ¬ W m 304 3 5 → ¬ W m 290 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    have u0 := (c88 h · a9)
    have u1 := (c85 h · a9)
    have u2 := (c83 h · a9)
    have u3 := (c81 h · a9)
    have u4 := (c79 h · a9)
    have u5 := yes (c195 h a0 ·)
    have u6 := yes (c286 h a0 ·)
    have u7 := yes (c309 h a0 ·)
    have u8 := yes (c343 h a0 ·)
    have u9 := yes (c417 h a0 ·)
    have u10 := yes (c457 h a0 ·)
    have u11 := yes (c552 h a0 ·)
    have u12 := yes (c190 h a9 u5 ·)
    have u13 := yes (c282 h a9 u6 ·)
    have u14 := yes (c307 h a9 u7 ·)
    have u15 := yes (c341 h a9 u8 ·)
    have u16 := yes (c416 h · u9 u3 u2 u1 u0)
    have u17 := yes (c456 h · u10 u4 u3 u2 u1 u0)
    have u18 := yes (c550 h · u11 u2 u1 u0)
    have u19 := (c640 h · u18 u17 u16 u14)
    have u20 := yes (c257 h a6 · a8 u19)
    have u21 := yes (c464 h a5 · a8 u19)
    have u22 := (c259 h a9 a11 u20 ·)
    have u23 := (c466 h a9 a10 u21 ·)
    have u24 := (c654 h · u22 u15 a2)
    have u25 := yes (c279 h a1 u13 u24 · a8)
    have u26 := yes (c180 h u25 u12 · a3)
    have u27 := (c461 h u25 u23 ·)
    have u28 := (c173 h · u26)
    exact c459 h u27 u28 a7 a4

theorem c656 : ¬ W m 352 2 6 → ¬ W m 304 3 5 → ¬ W m 336 3 5 → ¬ W m 290 3 5 → ¬ E m 3 5 6 → W m 352 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c614 h a0 a5 ·)
    have u1 := (c88 h · u0)
    have u2 := yes (c606 h u0 a5 · a0)
    have u3 := yes (c600 h · u2)
    have u4 := (c587 h · u3)
    have u5 := (c594 h · a0 u3)
    have u6 := (c649 h · u5 u0 a2)
    have u7 := (c652 h · u6 u5 u0 a4)
    have u8 := (c601 h · a0 u7)
    have u9 := (c586 h · u8)
    have u10 := yes (c590 h u8 ·)
    have u11 := (c438 h · u6 u9)
    have u12 := yes (c252 h · u9 u4)
    have u13 := yes (c460 h · u9 u4)
    have u14 := (c23 h · u10)
    have u15 := (c24 h · u10)
    have u16 := (c25 h · u10)
    have u17 := (c26 h · u10)
    have u18 := (c31 h · u10)
    have u19 := (c562 h u10 ·)
    have u20 := (c177 h · u14 u15 u16 u17 u6 u9)
    have u21 := (c337 h · u15 u16 u17 u6 u9)
    have u22 := (c270 h · u17 u6 u9)
    have u23 := (c490 h · u17 u6 u9)
    have u24 := (c653 h · u22 u21 u19 u12 u5 u0 a3)
    have u25 := (c655 h · u22 u21 u20 u18 u13 u12 u6 u5 u0 a1 a3)
    have u26 := (c332 h · u25)
    have u27 := yes (c453 h · u25)
    have u28 := (c559 h · u25)
    have u29 := (c329 h · u26 u1)
    have u30 := yes (c445 h u0 u27 ·)
    have u31 := (c558 h · u28 u1)
    have u32 := (c323 h · u29 u24)
    have u33 := yes (c443 h u11 u30 · u5)
    have u34 := (c557 h · u31 u24)
    have u35 := (c315 h · u32)
    have u36 := (c36 h · u33)
    have u37 := (c38 h · u33)
    have u38 := (c40 h · u33)
    have u39 := (c43 h · u33)
    have u40 := (c272 h u33 · u22)
    have u41 := yes (c556 h u34 ·)
    have u42 := (c488 h · u35)
    have u43 := (c128 h u41 ·)
    have u44 := (c493 h u33 · u42 u23)
    have u45 := (c131 h u43 · u36 u37 u38 u39)
    have u46 := (c500 h u0 · u44)
    have u47 := (c651 h · u40 u45)
    exact c506 h u46 u47 u25

theorem c657 : ¬ E m 1 5 6 → ¬ E m 0 4 6 → ¬ W m 392 2 5 → ¬ W m 416 2 5 → ¬ W m 400 2 5 → ¬ E m 2 4 5 → ¬ E m 2 3 5 → ¬ E m 2 2 5 → ¬ E m 2 1 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c380 h · a4 a0)
    have u1 := (c213 h · a3 a0)
    have u2 := (c478 h · a2 a0)
    have u3 := (c374 h · u0)
    have u4 := yes (c210 h u1 ·)
    have u5 := (c475 h · u2)
    have u6 := yes (c377 h · u3 a1)
    have u7 := (c13 h · u4)
    have u8 := (c15 h · u4)
    have u9 := (c268 h u4 ·)
    have u10 := (c435 h u4 ·)
    have u11 := (c378 h · a4 u6)
    have u12 := (c296 h · u7 u8 u5 u3)
    have u13 := (c367 h · u8 u5 u3)
    have u14 := (c441 h u10 · u11)
    have u15 := (c447 h u14 · a5)
    have u16 := yes (c453 h u15 ·)
    have u17 := yes (c286 h u16 ·)
    have u18 := yes (c299 h u16 ·)
    have u19 := yes (c372 h u16 ·)
    have u20 := yes (c284 h · u17 a6 a5)
    have u21 := yes (c298 h · u18 a8 a7 a6 a5)
    have u22 := yes (c371 h · u19 a7 a6 a5)
    have u23 := yes (c278 h u9 u20 · u11)
    have u24 := yes (c297 h u23 u21 · u12)
    have u25 := yes (c368 h u23 u22 · u13)
    have u26 := (c294 h · u24)
    exact c366 h u25 u26

theorem c658 : E m 0 5 6 → E m 1 5 6 → E m 2 5 7 → False :=
  by
    intro a0 a1 a2
    have u0 := (c89 h · a2)
    have u1 := (c86 h · a2)
    have u2 := (c84 h · a2)
    have u3 := (c82 h · a2)
    have u4 := (c80 h · a2)
    have u5 := (c175 h a0 ·)
    have u6 := (c268 h a0 ·)
    have u7 := (c181 h a1 · u5)
    have u8 := (c273 h a1 · u6)
    have u9 := (c191 h u7 · u4 u3 u2 u1 u0)
    have u10 := (c284 h u8 · u1 u0)
    have u11 := (c194 h · u9)
    have u12 := (c195 h · u9)
    exact c288 h u10 u11 u12

theorem c659 : ¬ E m 0 4 6 → ¬ W m 392 2 5 → ¬ W m 416 2 5 → ¬ W m 400 2 5 → E m 2 5 7 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c89 h · a4)
    have u1 := (c86 h · a4)
    have u2 := (c84 h · a4)
    have u3 := (c82 h · a4)
    have u4 := yes (c657 h · a0 a1 a2 a3 u0 u1 u2 u3)
    have u5 := (c658 h · u4 a4)
    have u6 := (c438 h · a0 u5)
    have u7 := (c439 h u4 · u6)
    have u8 := (c447 h u7 · u0)
    have u9 := yes (c453 h u8 ·)
    have u10 := yes (c286 h u9 ·)
    have u11 := yes (c343 h u9 ·)
    have u12 := yes (c284 h · u10 u1 u0)
    have u13 := yes (c342 h · u11 u3 u2 u1 u0)
    have u14 := yes (c274 h u4 u12 ·)
    have u15 := yes (c339 h u4 u13 ·)
    have u16 := yes (c270 h u14 · a0 u5)
    exact c335 h u16 u15

theorem c660 : ¬ E m 3 5 6 → ¬ E m 3 5 7 → W m 352 3 6 → W m 352 3 7 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c624 h · a2 a3)
    have u1 := (c126 h · a0 a1)
    have u2 := (c215 h · a0)
    have u3 := (c263 h · a0 a1)
    have u4 := (c391 h · a0)
    have u5 := (c434 h · a0 a1)
    have u6 := (c468 h · a0 a1)
    have u7 := (c481 h · a0)
    have u8 := yes (c656 h · u6 u5 u3 a0 a2)
    have u9 := (c648 h u8 · u5 u3 u1 a0 u0)
    have u10 := (c610 h · a2 u9)
    have u11 := yes (c616 h u9 a3 · u10)
    have u12 := (c80 h · u11)
    have u13 := (c82 h · u11)
    have u14 := (c84 h · u11)
    have u15 := (c86 h · u11)
    have u16 := (c89 h · u11)
    have u17 := (c90 h · u11)
    have u18 := (c386 h · u4 u17)
    have u19 := (c214 h · u2 u17)
    have u20 := (c480 h · u7 u17)
    have u21 := yes (c659 h · u20 u19 u18 u11)
    have u22 := (c27 h u21 ·)
    have u23 := (c174 h u21 ·)
    have u24 := (c485 h u21 ·)
    have u25 := yes (c210 h · u22)
    have u26 := yes (c213 h u25 u19 ·)
    have u27 := (c182 h u26 · u23)
    have u28 := (c494 h u26 · u24)
    have u29 := (c191 h u27 · u12 u13 u14 u15 u16)
    have u30 := (c501 h u28 · u15 u16)
    have u31 := (c194 h · u29)
    have u32 := (c195 h · u29)
    exact c506 h u30 u31 u32

theorem c661 : E m 1 5 6 → E m 0 4 6 → ¬ W m 272 3 6 → W m 352 3 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c27 h a1 ·)
    have u1 := yes (c269 h · u0)
    have u2 := yes (c267 h a1 ·)
    have u3 := yes (c235 h a1 ·)
    have u4 := yes (c240 h a0 · u3)
    have u5 := yes (c275 h a0 · u1 u2)
    have u6 := yes (c245 h u4 a2 ·)
    have u7 := (c635 h a0 u5 ·)
    exact c610 h u6 a3 u7

theorem c662 : ¬ W m 352 2 7 → E m 0 4 6 → ¬ W m 272 3 6 → W m 352 3 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c28 h a1 ·)
    have u1 := yes (c590 h · u0)
    have u2 := yes (c235 h a1 ·)
    have u3 := (c610 h · a3 a0)
    have u4 := (c598 h · a0 u1)
    have u5 := (c245 h · a2 u3)
    exact c242 h u2 u5 u4

theorem c663 : ¬ E m 2 6 7 → E m 0 4 6 → E m 3 5 6 → W m 352 3 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c247 h a2 ·)
    have u1 := (c661 h · a1 u0 a3)
    have u2 := (c485 h a1 ·)
    have u3 := yes (c404 h a1 ·)
    have u4 := yes (c235 h a1 ·)
    have u5 := (c28 h a1 ·)
    have u6 := yes (c504 h a2 ·)
    have u7 := yes (c503 h a2 ·)
    have u8 := (c413 h a2 ·)
    have u9 := (c245 h · u0 a0)
    have u10 := yes (c242 h u4 u9 ·)
    have u11 := (c239 h · u9 u4)
    have u12 := (c66 h · u10)
    have u13 := (c496 h u2 · u12 u11 u1)
    have u14 := (c500 h · u7 u13)
    have u15 := yes (c614 h · a3 u14)
    have u16 := yes (c597 h u10 u15 ·)
    have u17 := yes (c591 h u16 · u5)
    have u18 := yes (c405 h u17 ·)
    have u19 := yes (c408 h u10 · u3 u18)
    have u20 := (c409 h · u8 u19)
    have u21 := yes (c411 h u19 u8 a0 ·)
    have u22 := yes (c502 h u13 u6 · u20 u14)
    exact c95 h u22 u21

theorem c664 : E m 0 4 6 → E m 3 5 6 → W m 352 3 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c111 h · a1)
    have u1 := (c332 h · u0)
    have u2 := yes (c504 h a1 ·)
    have u3 := yes (c352 h a1 ·)
    have u4 := (c247 h a1 ·)
    have u5 := yes (c171 h a1 ·)
    have u6 := (c7 h · a0)
    have u7 := (c150 h a0 ·)
    have u8 := (c151 h a0 ·)
    have u9 := (c174 h a0 ·)
    have u10 := (c266 h a0 ·)
    have u11 := (c346 h a0 ·)
    have u12 := (c485 h a0 ·)
    have u13 := (c661 h · a0 u4 a2)
    have u14 := yes (c663 h · a0 a1 a2)
    have u15 := (c91 h · u14)
    have u16 := (c92 h · u14)
    have u17 := (c93 h · u14)
    have u18 := (c94 h · u14)
    have u19 := (c97 h · u14)
    have u20 := (c98 h · u14)
    have u21 := yes (c169 h · u5 u15 u16 u17 u18 u19 u20)
    have u22 := yes (c350 h · u3 u15 u16 u17 u18 u19 u20)
    have u23 := yes (c502 h · u2 u18 u19 u20)
    have u24 := (c162 h · u21 u7 u8)
    have u25 := yes (c496 h u12 u23 · u24 u13)
    have u26 := (c34 h · u25)
    have u27 := (c35 h · u25)
    have u28 := (c179 h u25 · u9)
    have u29 := yes (c347 h u25 u22 · u11)
    have u30 := (c276 h u10 · u26)
    have u31 := (c345 h · u29)
    have u32 := yes (c317 h · u6 u31)
    have u33 := yes (c322 h u32 · u26 u27)
    have u34 := (c326 h · u1 u33)
    have u35 := (c283 h u30 · u34)
    have u36 := yes (c287 h u35 ·)
    have u37 := yes (c192 h u36 ·)
    have u38 := (c331 h u36 ·)
    have u39 := (c185 h · u37 u28)
    exact c328 h u33 u38 u34 u39

theorem c665 : ¬ W m 424 1 6 → ¬ E m 1 5 6 → W m 432 2 6 → W m 424 2 6 → ¬ E m 0 4 6 → ¬ W m 464 3 4 → W m 450 3 5 → W m 408 3 5 → ¬ W m 130 3 5 → W m 387 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c483 h · a0)
    have u1 := (c486 h · a0)
    have u2 := (c526 h · u0 a4 u1)
    have u3 := (c438 h · a4 u1)
    have u4 := yes (c443 h u3 a2 · a1)
    have u5 := (c38 h · u4)
    have u6 := (c40 h · u4)
    have u7 := (c43 h · u4)
    have u8 := (c45 h · u4)
    have u9 := (c530 h u4 · u2)
    have u10 := yes (c493 h u4 a3 · a0)
    have u11 := (c484 h · u10)
    have u12 := yes (c488 h u10 ·)
    have u13 := yes (c556 h · u11)
    have u14 := (c0 h u12 ·)
    have u15 := (c143 h u12 ·)
    have u16 := (c144 h u12 ·)
    have u17 := (c507 h u12 ·)
    have u18 := (c508 h u12 ·)
    have u19 := yes (c557 h u13 · u8)
    have u20 := (c525 h · u14 u11)
    have u21 := (c160 h u4 · u16)
    have u22 := (c513 h u18 · u5 u6 u7)
    have u23 := yes (c558 h u19 a5 ·)
    have u24 := (c473 h u23 a8 ·)
    have u25 := yes (c166 h u23 a9 u21 ·)
    have u26 := yes (c535 h u23 a7 u9 ·)
    have u27 := yes (c514 h u23 a6 u22 ·)
    have u28 := yes (c532 h u20 u26 · u8)
    have u29 := (c472 h u28 u24 ·)
    have u30 := yes (c157 h u28 u25 u15 ·)
    have u31 := yes (c512 h u28 u27 u17 ·)
    have u32 := (c470 h · u29)
    have u33 := (c142 h · u30)
    exact c511 h u31 u32 u33 u14 u11

theorem c666 : E m 1 3 5 → ¬ E m 0 3 5 → E m 1 4 6 → W m 424 1 6 → ¬ E m 0 6 7 → ¬ E m 1 5 6 → ¬ W m 352 2 5 → ¬ W m 272 2 5 → W m 352 2 7 → ¬ E m 0 4 6 → W m 368 3 5 → W m 387 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    have u0 := (c69 h a2 ·)
    have u1 := (c45 h · a2)
    have u2 := (c55 h a0 ·)
    have u3 := yes (c603 h · a8 u2 u0)
    have u4 := (c599 h · a6 a5 u2)
    have u5 := (c241 h · a7 a5 u2)
    have u6 := yes (c591 h u3 · a4)
    have u7 := (c585 h · u4)
    have u8 := (c234 h · u5)
    have u9 := (c12 h · u6)
    have u10 := (c14 h · u6)
    have u11 := (c16 h · u6)
    have u12 := (c561 h u6 ·)
    have u13 := yes (c490 h a3 · a9 u7)
    have u14 := (c155 h · u9 u10 u11 a1 u8)
    have u15 := (c571 h u12 · u1)
    have u16 := (c146 h u13 ·)
    have u17 := (c147 h u13 ·)
    have u18 := (c157 h a0 · u16 u14)
    have u19 := yes (c578 h u15 a10 ·)
    have u20 := (c161 h a2 · u17)
    exact c166 h u19 a11 u20 u18

theorem c667 : E m 0 3 6 → ¬ E m 1 3 5 → ¬ E m 0 3 5 → E m 1 4 6 → W m 387 2 6 → E m 3 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c45 h · a3)
    have u1 := (c43 h · a3)
    have u2 := (c111 h · a5)
    have u3 := (c559 h · u2)
    have u4 := (c109 h · a5)
    have u5 := yes (c333 h · u4 u2)
    have u6 := (c1 h · a0)
    have u7 := (c147 h a0 ·)
    have u8 := (c318 h · u6)
    have u9 := yes (c162 h a3 a4 · u7)
    have u10 := (c324 h u8 · u1)
    have u11 := (c148 h · u9)
    have u12 := yes (c556 h · u11)
    have u13 := (c319 h · a2 u11)
    have u14 := yes (c557 h u12 · u0)
    have u15 := (c325 h u13 · a1 u0)
    have u16 := yes (c558 h u14 u3 ·)
    exact c327 h u16 u5 u10 u15

theorem c668 : ¬ E m 0 3 5 → E m 1 4 6 → W m 424 1 6 → ¬ E m 0 6 7 → ¬ E m 1 5 6 → ¬ W m 352 2 5 → ¬ W m 272 2 5 → W m 387 2 6 → W m 352 2 7 → ¬ E m 0 4 6 → E m 3 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have u0 := (c45 h · a1)
    have u1 := yes (c580 h a10 ·)
    have u2 := yes (c540 h a10 ·)
    have u3 := yes (c451 h a10 ·)
    have u4 := yes (c170 h a10 ·)
    have u5 := (c666 h · a0 a1 a2 a3 a4 a5 a6 a8 a9 u1 u4)
    have u6 := (c667 h · u5 a0 a1 a7 a10)
    have u7 := yes (c490 h a2 u6 a9 ·)
    have u8 := (c435 h u7 ·)
    have u9 := (c523 h u7 ·)
    have u10 := (c524 h u7 ·)
    have u11 := (c441 h u8 · u0)
    have u12 := (c532 h u9 · u5 u0)
    have u13 := (c530 h a1 · u10)
    have u14 := yes (c447 h u11 u3 ·)
    exact c535 h u14 u2 u13 u12

theorem c669 : E m 0 3 5 → W m 424 1 6 → ¬ E m 0 4 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c2 h a0 ·)
    have u1 := (c18 h a0 ·)
    exact c490 h a1 u0 a2 u1

theorem c670 : ¬ E m 1 5 6 → ¬ W m 352 2 5 → ¬ W m 272 2 5 → W m 424 2 6 → W m 408 2 6 → W m 387 2 6 → W m 352 2 7 → W m 352 2 6 → ¬ E m 2 5 6 → ¬ E m 2 4 6 → ¬ E m 0 4 6 → E m 3 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    have u0 := yes (c452 h a11 ·)
    have u1 := yes (c449 h · u0 a9 a8)
    have u2 := (c111 h · a11)
    have u3 := (c559 h · u2)
    have u4 := (c109 h · a11)
    have u5 := (c107 h · a11)
    have u6 := (c105 h · a11)
    have u7 := yes (c516 h · u6 u5 u4 u2)
    have u8 := yes (c540 h a11 ·)
    have u9 := (c474 h a11 ·)
    have u10 := yes (c170 h a11 ·)
    have u11 := yes (c602 h · a7 a0)
    have u12 := (c588 h · u11)
    have u13 := yes (c665 h · a0 u1 a3 a10 u3 u7 u8 u9 u10)
    have u14 := (c669 h · u13 a10)
    have u15 := (c668 h u14 · u13 u12 a0 a1 a2 a5 a6 a10 a11)
    have u16 := yes (c443 h · u1 u15 a0)
    have u17 := yes (c438 h u16 a10 ·)
    have u18 := (c11 h · u17)
    have u19 := (c13 h · u17)
    have u20 := (c15 h · u17)
    have u21 := (c20 h · u17)
    have u22 := (c375 h u17 ·)
    have u23 := (c376 h u17 ·)
    have u24 := (c524 h u17 ·)
    have u25 := yes (c585 h u17 ·)
    have u26 := (c129 h · u18 u19 u20 u14 u21)
    have u27 := (c367 h · u20 u14 u21)
    have u28 := (c382 h u23 · u15 a0)
    have u29 := yes (c533 h u24 a4 · u15 a0)
    have u30 := yes (c599 h u25 a1 a0 ·)
    have u31 := (c388 h u28 · a9 a8)
    have u32 := (c35 h · u29)
    have u33 := (c49 h · u30)
    have u34 := (c51 h · u30)
    have u35 := (c53 h · u30)
    have u36 := (c57 h · u30)
    have u37 := yes (c390 h a11 · u31)
    have u38 := (c132 h u26 · u33 u34 u35 u32 u36)
    have u39 := (c369 h u27 · u35 u32 u36)
    have u40 := (c381 h u22 · u36)
    have u41 := yes (c387 h u40 u37 ·)
    exact c626 h u41 u38 u39

theorem c671 : E m 0 5 6 → W m 352 1 7 → False :=
  by
    intro a0 a1
    have u0 := (c22 h a0 ·)
    have u1 := (c29 h a0 ·)
    exact c591 h a1 u0 u1

theorem c672 : E m 2 6 7 → E m 3 5 6 → ¬ W m 352 3 5 → W m 352 3 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c664 h · a1 a3)
    have u1 := yes (c541 h a1 ·)
    have u2 := yes (c504 h a1 ·)
    have u3 := yes (c451 h a1 ·)
    have u4 := (c246 h a1 ·)
    have u5 := yes (c171 h a1 ·)
    have u6 := (c91 h · a0)
    have u7 := (c92 h · a0)
    have u8 := (c93 h · a0)
    have u9 := (c94 h · a0)
    have u10 := (c97 h · a0)
    have u11 := (c98 h · a0)
    have u12 := (c99 h · a0)
    have u13 := yes (c609 h a0 a3 ·)
    have u14 := yes (c610 h a0 a3 ·)
    have u15 := yes (c169 h · u5 u6 u7 u8 u9 u10 u11)
    have u16 := yes (c539 h · u1 u9 u10 u11)
    have u17 := yes (c502 h · u2 u9 u10 u11)
    have u18 := (c244 h · u4 u11 u12)
    have u19 := (c611 h · a2 u11 u12)
    have u20 := yes (c670 h · u19 u18 u17 u16 u15 u14 u13 u11 u10 u0 a1)
    have u21 := (c58 h u20 ·)
    have u22 := (c70 h u20 ·)
    have u23 := (c635 h u20 · u14)
    have u24 := yes (c603 h · u14 u21 u22)
    have u25 := (c671 h · u24)
    have u26 := (c211 h · u25)
    have u27 := yes (c269 h · u25)
    have u28 := (c438 h · u0 u25)
    have u29 := (c212 h u20 · u26)
    have u30 := (c275 h u20 u23 u27 ·)
    have u31 := (c439 h u20 · u28)
    have u32 := (c264 h · u30)
    have u33 := (c627 h · u29)
    have u34 := yes (c447 h u31 u3 ·)
    have u35 := yes (c591 h u24 u33 ·)
    have u36 := (c280 h u34 · u23)
    have u37 := (c23 h · u35)
    have u38 := (c24 h · u35)
    have u39 := (c25 h · u35)
    have u40 := yes (c287 h u36 ·)
    have u41 := (c177 h · u37 u38 u39 u32 u0 u25)
    have u42 := yes (c193 h u40 ·)
    have u43 := (c182 h u20 · u41)
    exact c188 h u34 u42 u43

theorem c673 : E m 0 6 7 → ¬ E m 0 5 6 → ¬ W m 288 2 6 → ¬ W m 288 3 6 → W m 306 3 5 → W m 352 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c32 h · a0)
    have u1 := (c199 h a0 ·)
    have u2 := (c588 h a0 ·)
    have u3 := yes (c217 h · a1 u0)
    have u4 := (c218 h · a2 u3)
    have u5 := (c602 h u2 · u4)
    have u6 := yes (c614 h u5 a5 ·)
    have u7 := yes (c207 h u6 a4 ·)
    have u8 := (c222 h u6 a3 ·)
    have u9 := (c204 h · u7 u1)
    exact c220 h u3 u8 u4 u9

theorem c674 : E m 1 4 7 → ¬ W m 464 2 4 → ¬ W m 456 2 4 → ¬ E m 2 5 6 → ¬ E m 1 5 6 → ¬ W m 432 1 6 → W m 432 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c37 h · a0)
    have u1 := (c39 h · a0)
    have u2 := (c41 h · a0)
    have u3 := (c44 h · a0)
    have u4 := (c46 h · a0)
    have u5 := (c47 h · a0)
    have u6 := (c323 h · a2 u4)
    have u7 := (c557 h · a1 u4)
    have u8 := (c443 h a5 · u5 a4)
    have u9 := (c315 h · u6)
    have u10 := yes (c556 h u7 ·)
    have u11 := yes (c449 h u8 a6 · a3)
    have u12 := yes (c311 h · u9)
    have u13 := (c128 h u10 ·)
    have u14 := (c73 h · u11)
    have u15 := (c74 h · u11)
    have u16 := (c75 h · u11)
    have u17 := (c77 h · u11)
    have u18 := yes (c312 h u12 · u3)
    have u19 := (c131 h u13 · u0 u1 u2 u3)
    have u20 := yes (c313 h u18 · u17)
    have u21 := (c136 h u19 · u14 u15 u16 u17)
    have u22 := yes (c314 h u20 ·)
    exact c139 h u22 u21

theorem c675 : ¬ E m 0 5 7 → ¬ E m 1 5 7 → ¬ E m 0 5 6 → E m 3 5 6 → ¬ W m 352 3 5 → W m 352 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c209 h a3 ·)
    have u1 := (c227 h a3 ·)
    have u2 := (c672 h · a3 a4 a5)
    have u3 := (c225 h · u1 u2)
    have u4 := (c673 h · a2 u3 u1 u0 a5)
    have u5 := (c664 h · a3 a5)
    have u6 := (c438 h · u5 a2)
    have u7 := (c111 h · a3)
    have u8 := (c559 h · u7)
    have u9 := (c332 h · u7)
    have u10 := (c109 h · a3)
    have u11 := yes (c333 h · u10 u7)
    have u12 := yes (c580 h a3 ·)
    have u13 := yes (c452 h a3 ·)
    have u14 := yes (c170 h a3 ·)
    have u15 := yes (c217 h · a2 a0)
    have u16 := yes (c589 h · a2 a0)
    have u17 := (c591 h · a0 u4)
    have u18 := (c218 h · u3 u15)
    have u19 := yes (c220 h u15 · u18 a1)
    have u20 := yes (c599 h u16 · u18 a1)
    have u21 := (c222 h · u1 u19)
    have u22 := yes (c611 h u20 a4 u21 ·)
    have u23 := yes (c614 h · a5 u21)
    have u24 := (c80 h · u22)
    have u25 := (c82 h · u22)
    have u26 := (c84 h · u22)
    have u27 := (c86 h · u22)
    have u28 := (c89 h · u22)
    have u29 := yes (c577 h u22 u12 ·)
    have u30 := (c597 h · u23 u17)
    have u31 := yes (c168 h · u14 u24 u25 u26 u27 u28)
    have u32 := yes (c330 h · u11 u27 u28)
    have u33 := (c329 h · u9 u28)
    have u34 := (c558 h · u8 u28)
    have u35 := (c674 h · u34 u33 u21 u18 u6 u13)
    have u36 := yes (c573 h · u29 u35 a1 u30)
    have u37 := yes (c565 h u36 · a0 u4)
    have u38 := (c3 h · u37)
    have u39 := (c4 h · u37)
    have u40 := (c5 h · u37)
    have u41 := (c8 h · u37)
    have u42 := (c10 h · u37)
    have u43 := (c154 h · u38 u39 u40 u41)
    have u44 := (c318 h · u41)
    have u45 := yes (c556 h · u42)
    have u46 := yes (c557 h u45 u34 ·)
    have u47 := yes (c159 h u46 u31 u43 ·)
    have u48 := yes (c321 h u46 u32 u44 ·)
    have u49 := (c145 h · u47)
    exact c319 h u48 u49 u42

theorem c676 : E m 0 5 7 → ¬ E m 0 5 6 → ¬ W m 272 2 6 → ¬ E m 0 4 6 → W m 368 3 5 → W m 432 3 6 → W m 432 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c438 h · a3 a1)
    have u1 := (c211 h · a1)
    have u2 := (c12 h · a0)
    have u3 := (c14 h · a0)
    have u4 := (c16 h · a0)
    have u5 := (c19 h · a0)
    have u6 := (c21 h · a0)
    have u7 := (c30 h · a0)
    have u8 := (c561 h a0 ·)
    have u9 := yes (c627 h a0 ·)
    have u10 := (c129 h · u2 u3 u4 u5 u6)
    have u11 := (c543 h · u4 u5 u6)
    have u12 := yes (c236 h · u6 a3 u7)
    have u13 := (c212 h · u9 u1)
    have u14 := (c238 h · a2 u12)
    have u15 := (c443 h u0 · u14 u13)
    have u16 := (c445 h · a6 u15)
    have u17 := yes (c449 h u15 a5 · u16)
    have u18 := (c73 h · u17)
    have u19 := (c74 h · u17)
    have u20 := (c75 h · u17)
    have u21 := (c77 h · u17)
    have u22 := (c78 h · u17)
    have u23 := yes (c578 h · a4 u22)
    have u24 := yes (c571 h u8 u23 ·)
    have u25 := (c130 h u24 · u10)
    have u26 := (c544 h u24 · u11)
    have u27 := (c136 h u25 · u18 u19 u20 u21)
    have u28 := (c549 h u26 · u20 u21)
    have u29 := (c138 h · u27)
    have u30 := (c139 h · u27)
    exact c554 h u28 u29 u30

theorem c677 : ¬ E m 2 4 5 → E m 1 5 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → E m 3 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c57 h · a1)
    have u1 := (c111 h · a4)
    have u2 := (c559 h · u1)
    have u3 := yes (c580 h a4 ·)
    have u4 := yes (c578 h · u3 a0)
    have u5 := (c558 h · u2 a0)
    have u6 := yes (c568 h a1 u4 ·)
    have u7 := (c557 h · u5 u0)
    have u8 := yes (c565 h u6 · a2 a3)
    have u9 := yes (c556 h u7 ·)
    exact c10 h u9 u8

theorem c678 : E m 0 4 5 → E m 1 4 6 → E m 2 4 5 → ¬ E m 1 4 5 → ¬ E m 1 3 5 → ¬ E m 1 2 5 → ¬ E m 1 1 5 → ¬ E m 1 0 5 → W m 387 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c148 h a0 ·)
    have u1 := (c149 h a0 ·)
    have u2 := (c160 h a1 · u0)
    have u3 := (c164 h u1 · a7 a6 a5 a4 a3)
    exact c166 h a2 a8 u2 u3

theorem c679 : ¬ E m 0 5 6 → E m 3 5 6 → ¬ W m 352 3 5 → W m 352 3 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c247 h a1 ·)
    have u1 := (c672 h · a1 a2 a3)
    have u2 := (c245 h · u0 u1)
    have u3 := (c227 h a1 ·)
    have u4 := (c225 h · u3 u1)
    have u5 := (c664 h · a1 a3)
    have u6 := yes (c580 h a1 ·)
    have u7 := yes (c452 h a1 ·)
    have u8 := yes (c451 h a1 ·)
    have u9 := yes (c209 h a1 ·)
    have u10 := yes (c170 h a1 ·)
    have u11 := (c438 h · u5 a0)
    have u12 := (c673 h · a0 u4 u3 u9 a3)
    have u13 := yes (c118 h · u12)
    have u14 := yes (c427 h · u12)
    have u15 := (c676 h · a0 u2 u5 u6 u7 u8)
    have u16 := yes (c217 h · a0 u15)
    have u17 := yes (c589 h · a0 u15)
    have u18 := (c591 h · u15 u12)
    have u19 := yes (c675 h u15 · a0 a1 a2 a3)
    have u20 := (c218 h · u4 u16)
    have u21 := (c49 h · u19)
    have u22 := (c51 h · u19)
    have u23 := (c53 h · u19)
    have u24 := (c55 h · u19)
    have u25 := (c57 h · u19)
    have u26 := (c71 h u19 ·)
    have u27 := (c595 h u19 · u18)
    have u28 := yes (c596 h u19 · u17)
    have u29 := yes (c121 h u13 · u26)
    have u30 := yes (c430 h u14 · u26)
    have u31 := yes (c124 h u29 · u1)
    have u32 := yes (c432 h u30 · u1)
    have u33 := (c125 h a1 · u31)
    have u34 := (c433 h a1 · u32)
    have u35 := (c642 h u5 a0 u12 · u27 u28 u34 u33)
    have u36 := yes (c677 h · u19 u15 u12 a1)
    have u37 := (c76 h · u36)
    have u38 := (c78 h u36 ·)
    have u39 := (c122 h u36 u33 ·)
    have u40 := yes (c449 h · u7 u38 u35)
    have u41 := yes (c443 h u11 u40 · u20)
    have u42 := (c36 h · u41)
    have u43 := (c38 h · u41)
    have u44 := (c40 h · u41)
    have u45 := (c43 h · u41)
    have u46 := (c238 h u41 u2 ·)
    have u47 := (c120 h u41 u39 · u13)
    have u48 := (c117 h · u47)
    have u49 := (c678 h · u41 u36 u25 u24 u23 u22 u21 u10)
    have u50 := yes (c236 h u46 u49 u5 ·)
    have u51 := (c3 h · u50)
    have u52 := (c5 h · u50)
    have u53 := (c8 h · u50)
    have u54 := (c176 h · u51 u48 u52 u53)
    have u55 := yes (c311 h · u53)
    have u56 := (c183 h u54 · u42 u43 u44 u45)
    have u57 := yes (c312 h u55 · u45)
    have u58 := (c187 h u36 · u56)
    have u59 := yes (c313 h u57 · u37)
    have u60 := (c193 h · u58)
    exact c314 h u59 u60

theorem c680 : E m 3 5 6 → ¬ W m 352 3 5 → W m 352 3 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c227 h a0 ·)
    have u1 := yes (c540 h a0 ·)
    have u2 := (c672 h · a0 a1 a2)
    have u3 := (c225 h · u0 u2)
    have u4 := yes (c679 h · a0 a1 a2)
    have u5 := yes (c216 h u4 ·)
    have u6 := (c524 h u4 ·)
    have u7 := (c671 h u4 ·)
    have u8 := (c219 h · u3 u5)
    have u9 := yes (c221 h u5 u3 ·)
    have u10 := (c66 h · u9)
    have u11 := (c69 h · u9)
    have u12 := (c597 h u9 · u7)
    have u13 := (c533 h u6 · u10 u11 u8)
    have u14 := yes (c614 h u12 a2 ·)
    exact c537 h u14 u1 u13

theorem c681 : E m 1 6 7 → E m 0 5 6 → ¬ E m 1 5 6 → ¬ E m 3 5 6 → W m 352 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c671 h a1 ·)
    have u1 := (c27 h · a1)
    have u2 := (c652 h a0 u1 a2 · a3)
    have u3 := (c597 h a0 · u0)
    exact c614 h u3 a4 u2

theorem c682 : E m 0 5 6 → ¬ E m 1 5 6 → E m 3 5 7 → ¬ E m 3 5 6 → W m 352 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c115 h a2 ·)
    have u1 := (c228 h · u0)
    have u2 := yes (c216 h a0 ·)
    have u3 := yes (c250 h a0 ·)
    have u4 := yes (c586 h a0 ·)
    have u5 := (c681 h · a0 a1 a3 a4)
    have u6 := yes (c601 h u4 · u5)
    have u7 := yes (c221 h u2 · u5)
    have u8 := yes (c258 h u3 · u5)
    have u9 := (c223 h · u1 u7)
    have u10 := yes (c225 h u7 u1 ·)
    have u11 := yes (c260 h u10 · u8)
    have u12 := (c99 h · u10)
    have u13 := yes (c610 h u10 a4 ·)
    have u14 := (c262 h a2 · u11)
    exact c632 h u9 u12 u6 u13 u14 a3

theorem c683 : ¬ E m 1 4 6 → W m 424 2 6 → W m 432 2 6 → ¬ W m 272 2 6 → ¬ E m 0 5 6 → ¬ E m 1 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c443 h · a2 a0 a5)
    have u1 := yes (c438 h u0 · a4)
    have u2 := yes (c235 h u1 ·)
    have u3 := (c485 h u1 ·)
    have u4 := yes (c242 h u2 a3 ·)
    have u5 := yes (c496 h u3 a1 · a0 a5)
    exact c66 h u5 u4

theorem c684 : ¬ E m 1 5 6 → E m 3 5 7 → ¬ E m 3 5 6 → W m 352 3 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c115 h a1 ·)
    have u1 := (c248 h · u0)
    have u2 := (c228 h · u0)
    have u3 := (c112 h · a1)
    have u4 := yes (c453 h · u3)
    have u5 := (c110 h · a1)
    have u6 := yes (c506 h · u5 u3)
    have u7 := (c108 h · a1)
    have u8 := yes (c555 h · u7 u5 u3)
    have u9 := (c104 h · a1)
    have u10 := (c106 h · a1)
    have u11 := yes (c458 h · u9 u10 u7 u5 u3)
    have u12 := yes (c418 h · u10 u7 u5 u3)
    have u13 := yes (c582 h a1 ·)
    have u14 := yes (c310 h a1 ·)
    have u15 := (c215 h · a2)
    have u16 := (c682 h · a0 a1 a2 a3)
    have u17 := yes (c210 h · u16)
    have u18 := yes (c213 h u17 · a0)
    have u19 := yes (c214 h u18 u15 ·)
    have u20 := (c79 h · u19)
    have u21 := (c81 h · u19)
    have u22 := (c83 h · u19)
    have u23 := (c85 h · u19)
    have u24 := (c88 h · u19)
    have u25 := (c222 h u19 u2 ·)
    have u26 := (c243 h u19 u1 ·)
    have u27 := yes (c307 h u19 u14 ·)
    have u28 := yes (c445 h u19 u4 ·)
    have u29 := yes (c500 h u19 u6 ·)
    have u30 := yes (c575 h u19 u13 ·)
    have u31 := yes (c456 h · u11 u20 u21 u22 u23 u24)
    have u32 := yes (c416 h · u12 u21 u22 u23 u24)
    have u33 := yes (c550 h · u8 u22 u23 u24)
    have u34 := (c640 h · u33 u31 u32 u27)
    have u35 := (c220 h · u25 a0 u34)
    have u36 := yes (c217 h u35 u16 ·)
    have u37 := (c561 h u36 ·)
    have u38 := yes (c683 h · u29 u28 u26 u16 a0)
    have u39 := yes (c571 h u37 u30 ·)
    exact c45 h u39 u38

theorem c685 : ¬ E m 0 5 6 → ¬ E m 0 4 6 → E m 1 5 6 → ¬ W m 288 3 6 → W m 432 3 5 → ¬ E m 3 5 6 → W m 352 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c211 h · a0)
    have u1 := (c438 h · a1 a0)
    have u2 := (c212 h a2 · u0)
    have u3 := (c439 h a2 · u1)
    have u4 := (c627 h · u2)
    have u5 := (c444 h · a4 u3)
    have u6 := yes (c217 h · a0 u4)
    have u7 := yes (c614 h · a6 u5)
    have u8 := yes (c218 h a2 · u6)
    have u9 := (c647 h a2 u4 u7 · a5)
    have u10 := yes (c225 h u8 a3 ·)
    exact c610 h u10 a6 u9

theorem c686 : W m 352 3 6 → W m 352 3 7 → False :=
  by
    intro a0 a1
    have u0 := (c624 h · a0 a1)
    have u1 := (c680 h · u0 a0)
    have u2 := yes (c660 h u1 · a0 a1)
    have u3 := (c104 h · u2)
    have u4 := (c106 h · u2)
    have u5 := (c108 h · u2)
    have u6 := (c110 h · u2)
    have u7 := (c112 h · u2)
    have u8 := (c115 h u2 ·)
    have u9 := yes (c172 h · u3 u4 u5 u6 u7)
    have u10 := yes (c453 h · u7)
    have u11 := (c228 h · u8)
    have u12 := (c248 h · u8)
    have u13 := yes (c684 h · u2 u1 a0)
    have u14 := (c48 h · u13)
    have u15 := (c50 h · u13)
    have u16 := (c52 h · u13)
    have u17 := (c54 h · u13)
    have u18 := (c56 h · u13)
    have u19 := (c661 h u13 · u12 a0)
    have u20 := yes (c685 h · u19 u13 u11 u10 u1 a0)
    have u21 := (c152 h u20 ·)
    have u22 := yes (c585 h u20 ·)
    have u23 := yes (c586 h u20 ·)
    have u24 := (c658 h u20 u13 ·)
    have u25 := (c164 h u21 · u14 u15 u16 u17 u18)
    have u26 := yes (c593 h u13 · u22 u23)
    have u27 := (c167 h · u9 u25)
    exact c611 h u26 u0 u27 u24

theorem c687 : E m 0 5 6 → W m 387 2 6 → E m 1 5 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c152 h a0 ·)
    have u1 := (c153 h a0 ·)
    exact c163 h a2 a1 u0 u1

theorem c688 : W m 387 1 6 → W m 368 2 5 → ¬ E m 0 5 6 → W m 408 2 6 → E m 1 5 6 → E m 3 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c68 h · a4)
    have u1 := (c56 h · a4)
    have u2 := (c54 h · a4)
    have u3 := (c52 h · a4)
    have u4 := (c50 h · a4)
    have u5 := (c48 h · a4)
    have u6 := yes (c503 h a5 ·)
    have u7 := yes (c451 h a5 ·)
    have u8 := (c114 h · a5)
    have u9 := (c111 h · a5)
    have u10 := (c147 h · a0)
    have u11 := (c151 h · a0)
    have u12 := (c490 h · u10 u11 a2)
    have u13 := (c526 h · u10 u11 a2)
    have u14 := (c270 h · u10 u11 a2)
    have u15 := (c438 h · u11 a2)
    have u16 := (c494 h a4 · u12)
    have u17 := yes (c531 h a4 a3 · u13)
    have u18 := (c274 h a4 · u14)
    have u19 := (c439 h a4 · u15)
    have u20 := yes (c447 h u19 u7 ·)
    have u21 := (c280 h u20 · u18)
    have u22 := yes (c499 h u20 u6 · u16)
    have u23 := yes (c287 h u21 ·)
    have u24 := (c103 h u23 ·)
    have u25 := yes (c139 h u23 ·)
    have u26 := (c583 h · u9 u8 u24)
    have u27 := yes (c135 h u20 u25 ·)
    have u28 := (c574 h u20 u26 · a1)
    have u29 := yes (c132 h · u27 u5 u4 u3 u2 u1)
    have u30 := (c127 h · u29)
    have u31 := yes (c525 h u17 u30 ·)
    have u32 := (c484 h u31 ·)
    have u33 := yes (c560 h u31 ·)
    have u34 := yes (c495 h u32 u22 ·)
    have u35 := yes (c570 h u33 u28 u1 u0 ·)
    exact c44 h u34 u35

theorem c689 : E m 1 5 6 → ¬ W m 352 3 6 → False :=
  by
    intro a0 a1
    have u0 := yes (c622 h a1 ·)
    have u1 := yes (c618 h u0 · a1)
    have u2 := yes (c612 h · u1)
    have u3 := yes (c600 h · u2)
    have u4 := (c587 h · u3)
    have u5 := (c605 h · a1 u2)
    have u6 := (c111 h · u0)
    have u7 := (c559 h · u6)
    have u8 := yes (c541 h u0 ·)
    have u9 := yes (c171 h u0 ·)
    have u10 := (c52 h · a0)
    have u11 := (c54 h · a0)
    have u12 := (c56 h · a0)
    have u13 := yes (c592 h a0 u2 ·)
    have u14 := yes (c594 h a0 · u3)
    have u15 := (c588 h · u13)
    have u16 := yes (c613 h u14 a1 ·)
    have u17 := yes (c564 h · u15)
    have u18 := (c91 h · u16)
    have u19 := (c92 h · u16)
    have u20 := (c93 h · u16)
    have u21 := (c94 h · u16)
    have u22 := (c97 h · u16)
    have u23 := yes (c169 h · u9 u18 u19 u20 u21 u22 u5)
    have u24 := yes (c539 h · u8 u21 u22 u5)
    have u25 := (c687 h · u23 a0)
    have u26 := yes (c563 h · u25 u4)
    have u27 := yes (c567 h a0 · u26 u17)
    have u28 := (c688 h · u27 u25 u24 a0 u0)
    have u29 := yes (c163 h a0 u23 · u28)
    have u30 := (c142 h · u29)
    have u31 := (c145 h · u29)
    have u32 := (c149 h · u29)
    have u33 := (c395 h · u31 u32)
    have u34 := yes (c556 h · u32)
    have u35 := (c543 h · u30 u31 u32)
    have u36 := (c397 h u33 · u11 u12)
    have u37 := yes (c557 h u34 · u12)
    have u38 := (c545 h u35 · u10 u11 u12)
    have u39 := yes (c558 h u37 u7 ·)
    have u40 := (c548 h u39 · u38)
    have u41 := (c398 h u39 · u36)
    have u42 := (c551 h · u40)
    exact c402 h u41 u42

theorem c690 : ¬ E m 1 4 5 → W m 387 1 5 → W m 288 1 5 → ¬ W m 352 3 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c145 h · a1)
    have u1 := (c142 h · a1)
    have u2 := (c149 h · a1)
    have u3 := (c543 h · u1 u0 u2)
    have u4 := yes (c556 h · u2)
    have u5 := (c395 h · u0 u2)
    have u6 := (c689 h · a3)
    have u7 := yes (c622 h a3 ·)
    have u8 := yes (c618 h u7 · a3)
    have u9 := yes (c612 h · u8)
    have u10 := (c605 h · a3 u9)
    have u11 := (c111 h · u7)
    have u12 := (c559 h · u11)
    have u13 := (c226 h u7 ·)
    have u14 := yes (c557 h u4 · a0)
    have u15 := yes (c558 h u14 u12 ·)
    have u16 := (c89 h u15 ·)
    have u17 := (c224 h · u13 u10 u16)
    have u18 := yes (c220 h a2 u17 u6 ·)
    have u19 := (c53 h · u18)
    have u20 := (c55 h · u18)
    have u21 := (c545 h u3 · u19 u20 a0)
    have u22 := (c397 h u5 · u20 a0)
    have u23 := (c548 h u15 · u21)
    have u24 := (c398 h u15 · u22)
    have u25 := (c551 h · u23)
    exact c402 h u24 u25

theorem c691 : W m 387 1 5 → ¬ E m 0 5 6 → ¬ W m 352 3 6 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c622 h a2 ·)
    have u1 := yes (c618 h u0 · a2)
    have u2 := yes (c612 h · u1)
    have u3 := yes (c600 h · u2)
    have u4 := (c587 h · u3)
    have u5 := yes (c217 h · a1 u4)
    have u6 := yes (c489 h · a1)
    have u7 := (c689 h · a2)
    have u8 := (c605 h · a2 u2)
    have u9 := (c111 h · u0)
    have u10 := (c114 h · u0)
    have u11 := (c505 h · u9 u10)
    have u12 := (c109 h · u0)
    have u13 := yes (c333 h · u12 u9)
    have u14 := yes (c540 h u0 ·)
    have u15 := yes (c452 h u0 ·)
    have u16 := (c226 h u0 ·)
    have u17 := (c142 h · a0)
    have u18 := (c145 h · a0)
    have u19 := (c149 h · a0)
    have u20 := (c319 h · u18 u19)
    have u21 := (c395 h · u18 u19)
    have u22 := (c525 h · u18 u19)
    have u23 := (c543 h · u17 u18 u19)
    have u24 := yes (c690 h · a0 u5 a2)
    have u25 := (c45 h u24 ·)
    have u26 := (c57 h u24 ·)
    have u27 := (c544 h u24 · u23)
    have u28 := (c396 h u24 · u21)
    have u29 := yes (c220 h u5 · u7 u26)
    have u30 := yes (c224 h u29 u16 u8 ·)
    have u31 := (c86 h · u30)
    have u32 := (c89 h · u30)
    have u33 := yes (c538 h · u14 u31 u32)
    have u34 := yes (c330 h · u13 u31 u32)
    have u35 := yes (c529 h u24 u33 · u22)
    have u36 := yes (c321 h u24 u34 · u20)
    have u37 := (c522 h · u35)
    have u38 := yes (c318 h u36 ·)
    have u39 := (c438 h · u37 a1)
    have u40 := yes (c482 h u38 ·)
    have u41 := (c443 h u39 · u25 u7)
    have u42 := yes (c492 h u24 · u40 u6)
    have u43 := yes (c449 h u41 u15 · u8)
    have u44 := (c498 h · u11 u42)
    have u45 := (c75 h · u43)
    have u46 := (c399 h u28 · u44)
    have u47 := (c549 h u27 · u45 u44)
    have u48 := yes (c402 h u46 ·)
    exact c551 h u48 u47

theorem c692 : E m 1 4 5 → ¬ E m 0 5 6 → ¬ W m 352 3 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c691 h · a1 a2)
    have u1 := yes (c622 h a2 ·)
    have u2 := yes (c618 h u1 · a2)
    have u3 := yes (c612 h · u2)
    have u4 := yes (c600 h · u3)
    have u5 := (c587 h · u4)
    have u6 := yes (c217 h · a1 u5)
    have u7 := (c689 h · a2)
    have u8 := (c605 h · a2 u3)
    have u9 := (c111 h · u1)
    have u10 := (c109 h · u1)
    have u11 := yes (c333 h · u10 u9)
    have u12 := yes (c452 h u1 ·)
    have u13 := (c226 h u1 ·)
    have u14 := yes (c170 h u1 ·)
    have u15 := (c42 h · a0)
    have u16 := (c45 h a0 ·)
    have u17 := (c57 h a0 ·)
    have u18 := yes (c220 h u6 · u7 u17)
    have u19 := yes (c224 h u18 u13 u8 ·)
    have u20 := (c80 h · u19)
    have u21 := (c82 h · u19)
    have u22 := (c84 h · u19)
    have u23 := (c86 h · u19)
    have u24 := (c89 h · u19)
    have u25 := yes (c168 h · u14 u20 u21 u22 u23 u24)
    have u26 := yes (c330 h · u11 u23 u24)
    have u27 := yes (c159 h a0 u25 · u0)
    have u28 := (c144 h · u27)
    have u29 := (c148 h · u27)
    have u30 := (c150 h · u27)
    have u31 := yes (c311 h · u28)
    have u32 := (c318 h · u28)
    have u33 := (c438 h · u30 a1)
    have u34 := yes (c312 h u31 · u15)
    have u35 := yes (c321 h a0 u26 u32 ·)
    have u36 := (c443 h u33 · u16 u7)
    have u37 := yes (c319 h u35 · u29)
    have u38 := yes (c449 h u36 u12 · u8)
    have u39 := (c127 h u37 ·)
    have u40 := (c73 h · u38)
    have u41 := (c74 h · u38)
    have u42 := (c75 h · u38)
    have u43 := (c77 h · u38)
    have u44 := (c130 h a0 · u39)
    have u45 := yes (c313 h u34 · u43)
    have u46 := (c136 h u44 · u40 u41 u42 u43)
    have u47 := yes (c314 h u45 ·)
    exact c139 h u47 u46

theorem c693 : E m 2 5 7 → E m 3 3 4 → ¬ E m 2 4 5 → ¬ E m 1 4 5 → ¬ W m 387 1 5 → W m 306 1 5 → E m 3 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c100 h · a1)
    have u1 := (c422 h · u0)
    have u2 := (c208 h a1 ·)
    have u3 := (c111 h · a6)
    have u4 := (c559 h · u3)
    have u5 := (c558 h · u4 a2)
    have u6 := (c557 h · u5 a3)
    have u7 := yes (c556 h u6 ·)
    have u8 := (c509 h u7 ·)
    have u9 := (c316 h u7 ·)
    have u10 := (c109 h · a6)
    have u11 := yes (c333 h · u10 u3)
    have u12 := (c107 h · a6)
    have u13 := (c105 h · a6)
    have u14 := yes (c516 h · u13 u12 u10 u3)
    have u15 := yes (c170 h a6 ·)
    have u16 := (c80 h · a0)
    have u17 := (c82 h · a0)
    have u18 := (c84 h · a0)
    have u19 := (c86 h · a0)
    have u20 := yes (c515 h · u14 u17 u18 u19 a2)
    have u21 := yes (c168 h · u15 u16 u17 u18 u19 a2)
    have u22 := yes (c330 h · u11 u19 a2)
    have u23 := yes (c325 h u9 u22 · a3)
    have u24 := (c33 h · u23)
    have u25 := yes (c157 h u23 u21 · a4)
    have u26 := yes (c512 h u23 u20 · u8)
    have u27 := (c141 h · u25)
    have u28 := yes (c510 h u26 · u27)
    have u29 := yes (c419 h · u27)
    have u30 := yes (c196 h u28 ·)
    have u31 := yes (c420 h u29 · u24)
    have u32 := yes (c201 h u23 · u30 a5)
    have u33 := yes (c421 h u31 u1 ·)
    exact c205 h u33 u2 u32

theorem c694 : ¬ E m 2 5 7 → ¬ E m 2 4 5 → ¬ E m 0 5 6 → ¬ W m 352 3 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c692 h · a2 a3)
    have u1 := yes (c622 h a3 ·)
    have u2 := (c111 h · u1)
    have u3 := (c559 h · u2)
    have u4 := (c558 h · u3 a1)
    have u5 := (c557 h · u4 u0)
    have u6 := yes (c556 h u5 ·)
    have u7 := yes (c403 h u6 ·)
    have u8 := (c316 h u6 ·)
    have u9 := yes (c618 h u1 · a3)
    have u10 := yes (c612 h · u9)
    have u11 := yes (c600 h · u10)
    have u12 := (c587 h · u11)
    have u13 := yes (c217 h · a2 u12)
    have u14 := (c689 h · a3)
    have u15 := (c605 h · a3 u10)
    have u16 := (c109 h · u1)
    have u17 := yes (c333 h · u16 u2)
    have u18 := (c412 h u1 ·)
    have u19 := (c226 h u1 ·)
    have u20 := (c224 h · u19 u15 a0)
    have u21 := yes (c220 h u13 u20 u14 ·)
    have u22 := (c55 h · u21)
    have u23 := yes (c677 h a1 u21 u12 · u1)
    have u24 := (c325 h u8 · u22 u0)
    have u25 := yes (c406 h u23 ·)
    have u26 := yes (c330 h u24 u17 · a1)
    have u27 := yes (c407 h u21 · u7 u25)
    have u28 := (c87 h u26 ·)
    exact c410 h u27 u18 u15 a0 u28

theorem c695 : ¬ E m 2 4 5 → ¬ E m 0 5 6 → ¬ W m 352 3 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c692 h · a1 a2)
    have u1 := (c691 h · a1 a2)
    have u2 := yes (c622 h a2 ·)
    have u3 := yes (c618 h u2 · a2)
    have u4 := yes (c612 h · u3)
    have u5 := yes (c600 h · u4)
    have u6 := (c587 h · u5)
    have u7 := yes (c200 h · a1 u6)
    have u8 := yes (c489 h · a1)
    have u9 := (c111 h · u2)
    have u10 := (c114 h · u2)
    have u11 := (c505 h · u9 u10)
    have u12 := (c559 h · u9)
    have u13 := (c332 h · u9)
    have u14 := (c109 h · u2)
    have u15 := yes (c333 h · u14 u9)
    have u16 := yes (c170 h u2 ·)
    have u17 := (c329 h · u13 a0)
    have u18 := (c558 h · u12 a0)
    have u19 := (c323 h · u17 u0)
    have u20 := (c557 h · u18 u0)
    have u21 := (c315 h · u19)
    have u22 := yes (c556 h u20 ·)
    have u23 := yes (c311 h · u21)
    have u24 := (c17 h · u22)
    have u25 := (c316 h u22 ·)
    have u26 := yes (c317 h · u21 u24)
    have u27 := (c320 h · u17 u26)
    have u28 := yes (c312 h u23 · u27)
    have u29 := yes (c694 h · a0 a1 a2)
    have u30 := (c80 h · u29)
    have u31 := (c82 h · u29)
    have u32 := (c84 h · u29)
    have u33 := (c86 h · u29)
    have u34 := (c693 h u29 · a0 u0 u1 u7 u2)
    have u35 := yes (c168 h · u16 u30 u31 u32 u33 a0)
    have u36 := yes (c330 h · u15 u33 a0)
    have u37 := (c314 h · u34)
    have u38 := yes (c325 h u25 u36 · u0)
    have u39 := yes (c313 h u28 u37 ·)
    have u40 := yes (c157 h u38 u35 · u1)
    have u41 := (c497 h u39 u11 ·)
    have u42 := (c146 h · u40)
    have u43 := (c491 h u38 u41 · u8)
    exact c487 h u43 u21 u24 u42

theorem c696 : ¬ E m 0 5 6 → ¬ W m 352 3 6 → False :=
  by
    intro a0 a1
    have u0 := (c689 h · a1)
    have u1 := yes (c622 h a1 ·)
    have u2 := yes (c618 h u1 · a1)
    have u3 := yes (c612 h · u2)
    have u4 := yes (c600 h · u3)
    have u5 := (c587 h · u4)
    have u6 := (c605 h · a1 u3)
    have u7 := yes (c581 h u1 ·)
    have u8 := (c226 h u1 ·)
    have u9 := yes (c170 h u1 ·)
    have u10 := yes (c217 h · a0 u5)
    have u11 := (c691 h · a0 a1)
    have u12 := (c692 h · a0 a1)
    have u13 := yes (c695 h · a0 a1)
    have u14 := (c78 h u13 ·)
    have u15 := (c89 h u13 ·)
    have u16 := yes (c579 h · u7 u14 u6)
    have u17 := (c224 h · u8 u6 u15)
    have u18 := yes (c220 h u10 u17 u0 ·)
    have u19 := (c49 h · u18)
    have u20 := (c51 h · u18)
    have u21 := (c53 h · u18)
    have u22 := (c55 h · u18)
    have u23 := yes (c595 h u18 u3 ·)
    have u24 := (c164 h u11 · u19 u20 u21 u22 u12)
    have u25 := yes (c591 h u23 u5 ·)
    have u26 := yes (c166 h u13 u9 · u24)
    have u27 := (c23 h · u25)
    have u28 := (c24 h · u25)
    have u29 := (c25 h · u25)
    have u30 := (c26 h · u25)
    have u31 := (c28 h · u25)
    have u32 := (c562 h u25 ·)
    have u33 := (c156 h · u27 u28 u29 u30 u31 a0)
    have u34 := yes (c572 h u32 u16 · u0)
    exact c161 h u34 u26 u33

theorem c697 : ¬ E m 1 3 5 → ¬ E m 1 4 5 → ¬ W m 352 3 6 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c622 h a2 ·)
    have u1 := yes (c451 h u0 ·)
    have u2 := yes (c696 h · a2)
    have u3 := (c435 h u2 ·)
    have u4 := (c441 h u3 · a1)
    have u5 := yes (c447 h u4 u1 ·)
    have u6 := (c27 h · u2)
    have u7 := (c20 h · u2)
    have u8 := yes (c357 h · u7 u6)
    have u9 := (c13 h · u2)
    have u10 := (c18 h · u2)
    have u11 := (c15 h · u2)
    have u12 := (c230 h · u9 u11 u10 u7)
    have u13 := (c543 h · u11 u10 u7)
    have u14 := (c524 h u2 ·)
    have u15 := (c523 h u2 ·)
    have u16 := (c268 h u2 ·)
    have u17 := (c111 h · u0)
    have u18 := (c114 h · u0)
    have u19 := (c365 h · u17 u18)
    have u20 := yes (c540 h u0 ·)
    have u21 := (c278 h u16 · a0 a1)
    have u22 := (c532 h u15 · a0 a1)
    have u23 := (c280 h u5 · u21)
    have u24 := yes (c535 h u5 u20 · u22)
    have u25 := yes (c287 h u23 ·)
    have u26 := (c530 h · u24 u14)
    have u27 := yes (c233 h u25 ·)
    have u28 := yes (c551 h u25 ·)
    have u29 := yes (c361 h u8 · a1 u26)
    have u30 := yes (c232 h u5 u27 ·)
    have u31 := yes (c548 h u5 u28 ·)
    have u32 := (c362 h u5 u19 u29 ·)
    have u33 := yes (c545 h u13 u31 · a0 a1)
    have u34 := yes (c231 h u33 u30 · u12)
    have u35 := (c358 h u33 u32 ·)
    have u36 := yes (c229 h u34 ·)
    exact c353 h u36 u35

theorem c698 : ¬ W m 408 2 6 → ¬ E m 1 4 5 → ¬ W m 352 3 6 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c696 h · a2)
    have u1 := (c523 h u0 ·)
    have u2 := yes (c697 h · a1 a2)
    have u3 := (c527 h u2 · u1)
    have u4 := yes (c622 h a2 ·)
    have u5 := yes (c451 h u4 ·)
    have u6 := (c435 h u0 ·)
    have u7 := (c441 h u6 · a1)
    have u8 := yes (c447 h u7 u5 ·)
    have u9 := (c78 h u8 ·)
    have u10 := yes (c618 h u4 · a2)
    have u11 := yes (c612 h · u10)
    have u12 := (c605 h · a2 u11)
    have u13 := yes (c541 h u4 ·)
    have u14 := yes (c539 h a0 u13 · u9 u12)
    exact c534 h u14 u13 u3 a0

theorem c699 : ¬ E m 1 4 5 → ¬ W m 352 3 6 → False :=
  by
    intro a0 a1
    have u0 := yes (c696 h · a1)
    have u1 := (c524 h u0 ·)
    have u2 := (c435 h u0 ·)
    have u3 := (c355 h u0 ·)
    have u4 := (c354 h u0 ·)
    have u5 := (c153 h u0 ·)
    have u6 := (c152 h u0 ·)
    have u7 := (c689 h · a1)
    have u8 := yes (c622 h a1 ·)
    have u9 := (c474 h u8 ·)
    have u10 := yes (c451 h u8 ·)
    have u11 := yes (c364 h u8 ·)
    have u12 := yes (c170 h u8 ·)
    have u13 := (c441 h u2 · a0)
    have u14 := yes (c447 h u13 u10 ·)
    have u15 := (c473 h u14 u9 ·)
    have u16 := yes (c697 h · a0 a1)
    have u17 := (c35 h u16 ·)
    have u18 := (c471 h u16 u15 ·)
    have u19 := (c469 h · u18)
    have u20 := yes (c698 h · a0 a1)
    have u21 := yes (c533 h u1 u20 u17 · u7)
    have u22 := (c161 h u21 · u5)
    have u23 := (c360 h u21 · u3)
    have u24 := yes (c166 h u14 u12 u22 ·)
    have u25 := yes (c363 h u14 u11 u23 ·)
    have u26 := yes (c157 h u16 u24 · u6)
    have u27 := yes (c359 h u16 u25 · u4)
    have u28 := (c141 h · u26)
    exact c356 h u27 u19 u28

theorem c700 : E m 1 3 6 → ¬ W m 352 3 6 → False :=
  by
    intro a0 a1
    have u0 := yes (c696 h · a1)
    have u1 := (c198 h u0 ·)
    have u2 := yes (c699 h · a1)
    have u3 := (c202 h u2 · u1)
    have u4 := yes (c622 h a1 ·)
    have u5 := yes (c618 h u4 · a1)
    have u6 := yes (c612 h · u5)
    have u7 := (c671 h u0 ·)
    have u8 := (c595 h · u6 u7)
    have u9 := (c20 h · u0)
    have u10 := (c18 h · u0)
    have u11 := (c319 h · u10 u9)
    have u12 := (c153 h u0 ·)
    have u13 := (c152 h u0 ·)
    have u14 := (c27 h · u0)
    have u15 := (c605 h · a1 u6)
    have u16 := (c111 h · u4)
    have u17 := (c109 h · u4)
    have u18 := yes (c333 h · u17 u16)
    have u19 := (c246 h u4 ·)
    have u20 := yes (c209 h u4 ·)
    have u21 := yes (c170 h u4 ·)
    have u22 := (c66 h a0 ·)
    have u23 := (c158 h a0 · u12)
    have u24 := (c603 h u7 · u8 u22)
    have u25 := (c607 h · u5 u24)
    have u26 := (c244 h · u19 u15 u25)
    have u27 := (c237 h u2 u26 ·)
    have u28 := yes (c236 h u27 u9 u14 ·)
    have u29 := (c3 h · u28)
    have u30 := (c4 h · u28)
    have u31 := (c5 h · u28)
    have u32 := (c8 h · u28)
    have u33 := (c197 h u28 ·)
    have u34 := (c154 h · u29 u30 u31 u32)
    have u35 := (c318 h · u32)
    have u36 := (c203 h u2 · u33 u1)
    have u37 := (c159 h u2 · u34 u13)
    have u38 := (c321 h u2 · u35 u11)
    have u39 := (c206 h · u20 u3 u36)
    have u40 := (c165 h · u21 u23 u37)
    exact c330 h u38 u18 u40 u39

theorem c701 : ¬ W m 352 3 6 → False :=
  by
    intro a0
    have u0 := yes (c622 h a0 ·)
    have u1 := (c521 h u0 ·)
    have u2 := yes (c541 h u0 ·)
    have u3 := yes (c581 h u0 ·)
    have u4 := yes (c618 h u0 · a0)
    have u5 := yes (c612 h · u4)
    have u6 := yes (c600 h · u5)
    have u7 := (c605 h · a0 u5)
    have u8 := (c587 h · u6)
    have u9 := (c689 h · a0)
    have u10 := yes (c696 h · a0)
    have u11 := (c29 h u10 ·)
    have u12 := yes (c518 h u10 ·)
    have u13 := (c523 h u10 ·)
    have u14 := (c524 h u10 ·)
    have u15 := yes (c586 h u10 ·)
    have u16 := yes (c699 h · a0)
    have u17 := (c45 h u16 ·)
    have u18 := (c528 h u16 · u13)
    have u19 := (c700 h · a0)
    have u20 := (c533 h u14 · u19 u17 u9)
    have u21 := (c536 h · u2 u18 u20)
    have u22 := yes (c539 h u20 u2 · u21 u7)
    have u23 := yes (c579 h · u3 u21 u7)
    have u24 := (c94 h u22 ·)
    have u25 := (c95 h u22 ·)
    have u26 := (c613 h · a0 u24)
    have u27 := (c520 h · u1 u24 u25)
    have u28 := yes (c601 h u15 u26 ·)
    have u29 := (c519 h u28 u27 u12 ·)
    have u30 := yes (c569 h u28 u23 ·)
    have u31 := (c517 h · u29)
    exact c565 h u30 u31 u8 u11

theorem c702 : W m 352 3 7 → False :=
  by
    intro a0
    have u0 := yes (c701 h ·)
    exact c686 h u0 a0

theorem c703 : W m 352 2 7 → False :=
  by
    intro a0
    have u0 := (c702 h ·)
    exact c615 h a0 u0

theorem c704 : E m 3 6 7 → False :=
  by
    intro a0
    have u0 := (c702 h ·)
    exact c620 h a0 u0

theorem c705 : ¬ E m 3 5 7 → False :=
  by
    intro a0
    have u0 := (c702 h ·)
    have u1 := (c704 h ·)
    exact c623 h u0 a0 u1

theorem c706 : E m 2 6 7 → False :=
  by
    intro a0
    have u0 := (c703 h ·)
    have u1 := yes (c701 h ·)
    exact c610 h a0 u1 u0

theorem c707 : W m 288 3 6 → False :=
  by
    intro a0
    have u0 := (c704 h ·)
    exact c228 h a0 u0

theorem c708 : W m 272 3 6 → False :=
  by
    intro a0
    have u0 := (c704 h ·)
    exact c248 h a0 u0

theorem c709 : E m 3 4 5 → False :=
  by
    intro a0
    have u0 := yes (c705 h ·)
    exact c112 h a0 u0

theorem c710 : E m 3 5 6 → False :=
  by
    intro a0
    have u0 := yes (c705 h ·)
    exact c113 h a0 u0

theorem c711 : ¬ E m 1 5 6 → False :=
  by
    intro a0
    have u0 := yes (c705 h ·)
    have u1 := (c710 h ·)
    have u2 := yes (c701 h ·)
    exact c684 h a0 u0 u1 u2

theorem c712 : W m 288 2 6 → False :=
  by
    intro a0
    have u0 := (c706 h ·)
    have u1 := (c707 h ·)
    exact c225 h a0 u1 u0

theorem c713 : E m 0 4 6 → False :=
  by
    intro a0
    have u0 := (c708 h ·)
    have u1 := (c703 h ·)
    have u2 := yes (c701 h ·)
    exact c662 h u1 a0 u0 u2

theorem c714 : ¬ W m 432 3 5 → False :=
  by
    intro a0
    have u0 := (c709 h ·)
    exact c453 h a0 u0

theorem c715 : W m 288 1 6 → False :=
  by
    intro a0
    have u0 := (c712 h ·)
    have u1 := yes (c711 h ·)
    exact c219 h u1 u0 a0

theorem c716 : ¬ E m 0 5 6 → False :=
  by
    intro a0
    have u0 := (c713 h ·)
    have u1 := yes (c711 h ·)
    have u2 := (c707 h ·)
    have u3 := yes (c714 h ·)
    have u4 := (c710 h ·)
    have u5 := yes (c701 h ·)
    exact c685 h a0 u0 u1 u2 u3 u4 u5

theorem c717 : False :=
  by
    have u0 := yes (c716 h ·)
    have u1 := (c715 h ·)
    exact c216 h u0 u1

end DepthNineCase24

theorem Bounds.d9_prefix_24 : Bounds.d9_prefix_24.Statement := fun _ => DepthNineCase24.c717
