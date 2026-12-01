import Bounds.DepthNineStatements
open NinePrefix
namespace DepthNineCase34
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

private theorem finalYes {m : Layers} (h : (CompletesAt 34) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 34 x = r) (hi : i < 9) (one : outputOne x i) : W m r 4 i := by
  subst r
  exact (h x hx i hi).mpr one

private theorem finalNo {m : Layers} (h : (CompletesAt 34) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 34 x = r) (hi : i < 9) (zero : ¬ outputOne x i) : ¬ W m r 4 i := by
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
private theorem f0 (h : (CompletesAt 34) m) : ¬ W m 464 4 4 :=
  finalNo h (x := 23) (by decide) (by decide) (by decide) (by decide)

private theorem f1 (h : (CompletesAt 34) m) : ¬ W m 416 4 5 :=
  finalNo h (x := 11) (by decide) (by decide) (by decide) (by decide)

private theorem f2 (h : (CompletesAt 34) m) : ¬ W m 488 4 3 :=
  finalNo h (x := 47) (by decide) (by decide) (by decide) (by decide)

private theorem f3 (h : (CompletesAt 34) m) : W m 432 4 5 :=
  finalYes h (x := 27) (by decide) (by decide) (by decide) (by decide)

private theorem f4 (h : (CompletesAt 34) m) : ¬ W m 432 4 4 :=
  finalNo h (x := 27) (by decide) (by decide) (by decide) (by decide)

private theorem f5 (h : (CompletesAt 34) m) : ¬ W m 492 4 2 :=
  finalNo h (x := 111) (by decide) (by decide) (by decide) (by decide)

private theorem f6 (h : (CompletesAt 34) m) : W m 492 4 3 :=
  finalYes h (x := 111) (by decide) (by decide) (by decide) (by decide)

private theorem f7 (h : (CompletesAt 34) m) : ¬ W m 400 4 5 :=
  finalNo h (x := 19) (by decide) (by decide) (by decide) (by decide)

private theorem f8 (h : (CompletesAt 34) m) : W m 400 4 6 :=
  finalYes h (x := 19) (by decide) (by decide) (by decide) (by decide)

private theorem f9 (h : (CompletesAt 34) m) : ¬ W m 484 4 3 :=
  finalNo h (x := 79) (by decide) (by decide) (by decide) (by decide)

private theorem f10 (h : (CompletesAt 34) m) : W m 484 4 4 :=
  finalYes h (x := 79) (by decide) (by decide) (by decide) (by decide)

private theorem f11 (h : (CompletesAt 34) m) : ¬ W m 272 4 6 :=
  finalNo h (x := 17) (by decide) (by decide) (by decide) (by decide)

private theorem f12 (h : (CompletesAt 34) m) : ¬ W m 452 4 4 :=
  finalNo h (x := 71) (by decide) (by decide) (by decide) (by decide)

private theorem f13 (h : (CompletesAt 34) m) : W m 452 4 5 :=
  finalYes h (x := 71) (by decide) (by decide) (by decide) (by decide)

private theorem f14 (h : (CompletesAt 34) m) : W m 494 4 2 :=
  finalYes h (x := 239) (by decide) (by decide) (by decide) (by decide)

private theorem f15 (h : (CompletesAt 34) m) : W m 482 4 4 :=
  finalYes h (x := 143) (by decide) (by decide) (by decide) (by decide)

private theorem f16 (h : (CompletesAt 34) m) : ¬ W m 336 4 5 :=
  finalNo h (x := 21) (by decide) (by decide) (by decide) (by decide)

private theorem f17 (h : (CompletesAt 34) m) : W m 336 4 6 :=
  finalYes h (x := 21) (by decide) (by decide) (by decide) (by decide)

private theorem f18 (h : (CompletesAt 34) m) : W m 368 4 5 :=
  finalYes h (x := 29) (by decide) (by decide) (by decide) (by decide)

private theorem f19 (h : (CompletesAt 34) m) : ¬ W m 368 4 4 :=
  finalNo h (x := 29) (by decide) (by decide) (by decide) (by decide)

private theorem f20 (h : (CompletesAt 34) m) : W m 424 4 5 :=
  finalYes h (x := 43) (by decide) (by decide) (by decide) (by decide)

private theorem f21 (h : (CompletesAt 34) m) : W m 468 4 4 :=
  finalYes h (x := 87) (by decide) (by decide) (by decide) (by decide)

private theorem f22 (h : (CompletesAt 34) m) : ¬ W m 468 4 3 :=
  finalNo h (x := 87) (by decide) (by decide) (by decide) (by decide)

private theorem f23 (h : (CompletesAt 34) m) : W m 486 4 3 :=
  finalYes h (x := 207) (by decide) (by decide) (by decide) (by decide)

private theorem f24 (h : (CompletesAt 34) m) : ¬ W m 304 4 5 :=
  finalNo h (x := 25) (by decide) (by decide) (by decide) (by decide)

private theorem f25 (h : (CompletesAt 34) m) : W m 490 4 3 :=
  finalYes h (x := 175) (by decide) (by decide) (by decide) (by decide)

private theorem f26 (h : (CompletesAt 34) m) : W m 440 4 4 :=
  finalYes h (x := 59) (by decide) (by decide) (by decide) (by decide)

private theorem f27 (h : (CompletesAt 34) m) : ¬ W m 48 4 6 :=
  finalNo h (x := 24) (by decide) (by decide) (by decide) (by decide)

private theorem f28 (h : (CompletesAt 34) m) : ¬ W m 80 4 6 :=
  finalNo h (x := 20) (by decide) (by decide) (by decide) (by decide)

private theorem f29 (h : (CompletesAt 34) m) : ¬ W m 16 4 7 :=
  finalNo h (x := 16) (by decide) (by decide) (by decide) (by decide)

private theorem f30 (h : (CompletesAt 34) m) : ¬ W m 240 4 4 :=
  finalNo h (x := 30) (by decide) (by decide) (by decide) (by decide)

private theorem f31 (h : (CompletesAt 34) m) : ¬ W m 208 4 5 :=
  finalNo h (x := 22) (by decide) (by decide) (by decide) (by decide)

private theorem f32 (h : (CompletesAt 34) m) : ¬ W m 144 4 6 :=
  finalNo h (x := 18) (by decide) (by decide) (by decide) (by decide)

private theorem b0 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 5) (a5 : ¬ E m t 4 5) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b1 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 6) (a6 : ¬ E m t 5 6) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b2 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 4) (a4 : ¬ E m t 3 4) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b3 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 6) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b4 {t : Nat} (lim : 4 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b5 {t : Nat} (lim : 4 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a4 : ¬ E m t 4 5) : False := by
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b6 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 4) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b7 {t : Nat} (lim : 2 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b8 {t : Nat} (lim : 2 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a2 : ¬ E m t 2 3) : False := by
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b9 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 4) : False := by
  omega

private theorem b10 {t : Nat} (lim : 4 ≤ m.partner t 4 ∧ m.partner t 4 < 4) : False := by
  omega

private theorem b11 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 7) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b12 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 7) (a7 : ¬ E m t 6 7) : False := by
  have h7 : m.partner t 6 ≠ 7 := fun v => a7 ((edge m (by decide : 6 < 9)).mpr v)
  omega

private theorem b13 {t : Nat} (lim : 7 < m.partner t 7 ∧ m.partner t 7 ≤ 7) : False := by
  omega

private theorem b14 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 5) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b15 {t : Nat} (lim : 2 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b16 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 5) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b17 {t : Nat} (lim : 1 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b18 {t : Nat} (lim : 4 ≤ m.partner t 7 ∧ m.partner t 7 < 7) (a4 : ¬ E m t 4 7) (a5 : ¬ E m t 5 7) (a6 : ¬ E m t 6 7) : False := by
  have h4 : m.partner t 7 ≠ 4 := fun v => a4 ((show E m t 7 4 from (edge m (by decide : 7 < 9)).mpr v))
  have h5 : m.partner t 7 ≠ 5 := fun v => a5 ((show E m t 7 5 from (edge m (by decide : 7 < 9)).mpr v))
  have h6 : m.partner t 7 ≠ 6 := fun v => a6 ((show E m t 7 6 from (edge m (by decide : 7 < 9)).mpr v))
  omega

private theorem b19 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 7) (a6 : ¬ E m t 5 6) (a7 : ¬ E m t 5 7) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  have h7 : m.partner t 5 ≠ 7 := fun v => a7 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b20 {t : Nat} (lim : 3 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a3 : ¬ E m t 3 4) : False := by
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b21 {t : Nat} (lim : 3 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a3 : ¬ E m t 3 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h3 : m.partner t 6 ≠ 3 := fun v => a3 ((show E m t 6 3 from (edge m (by decide : 6 < 9)).mpr v))
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b22 {t : Nat} (lim : 3 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b23 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 8) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) (a8 : ¬ E m t 4 8) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  have h8 : m.partner t 4 ≠ 8 := fun v => a8 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b24 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 8) (a6 : ¬ E m t 5 6) (a7 : ¬ E m t 5 7) (a8 : ¬ E m t 5 8) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  have h7 : m.partner t 5 ≠ 7 := fun v => a7 ((edge m (by decide : 5 < 9)).mpr v)
  have h8 : m.partner t 5 ≠ 8 := fun v => a8 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b25 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 8) (a7 : ¬ E m t 6 7) (a8 : ¬ E m t 6 8) : False := by
  have h7 : m.partner t 6 ≠ 7 := fun v => a7 ((edge m (by decide : 6 < 9)).mpr v)
  have h8 : m.partner t 6 ≠ 8 := fun v => a8 ((edge m (by decide : 6 < 9)).mpr v)
  omega

variable (h : (CompletesAt 34) m)
include h

theorem c0 : E m 0 2 3 → E m 0 3 4 → False :=
  fun a0 a1 => X 3 2 4 0 lt39 (by decide) a0 a1

theorem c1 : E m 0 3 4 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 4 6 0 lt39 (by decide) a0 a1

theorem c2 : E m 0 1 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 1 5 0 lt49 (by decide) a0 a1

theorem c3 : E m 0 1 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 1 6 0 lt49 (by decide) a0 a1

theorem c4 : E m 0 1 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 1 7 0 lt49 (by decide) a0 a1

theorem c5 : E m 0 1 4 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 1 8 0 lt49 (by decide) a0 a1

theorem c6 : E m 0 2 4 → E m 0 3 4 → False :=
  fun a0 a1 => X 4 2 3 0 lt49 (by decide) a0 a1

theorem c7 : E m 0 2 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 2 5 0 lt49 (by decide) a0 a1

theorem c8 : E m 0 2 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 2 6 0 lt49 (by decide) a0 a1

theorem c9 : E m 0 2 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 2 7 0 lt49 (by decide) a0 a1

theorem c10 : E m 0 2 4 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 2 8 0 lt49 (by decide) a0 a1

theorem c11 : E m 0 3 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 3 5 0 lt49 (by decide) a0 a1

theorem c12 : E m 0 3 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 3 6 0 lt49 (by decide) a0 a1

theorem c13 : E m 0 3 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 3 7 0 lt49 (by decide) a0 a1

theorem c14 : E m 0 3 4 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 3 8 0 lt49 (by decide) a0 a1

theorem c15 : E m 0 4 5 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 5 6 0 lt49 (by decide) a0 a1

theorem c16 : E m 0 4 6 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 6 7 0 lt49 (by decide) a0 a1

theorem c17 : E m 0 2 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 2 6 0 lt59 (by decide) a0 a1

theorem c18 : E m 0 2 5 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 2 7 0 lt59 (by decide) a0 a1

theorem c19 : E m 0 3 5 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 3 7 0 lt59 (by decide) a0 a1

theorem c20 : E m 0 4 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 4 6 0 lt59 (by decide) a0 a1

theorem c21 : E m 0 5 6 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 6 7 0 lt59 (by decide) a0 a1

theorem c22 : E m 0 3 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 3 7 0 lt69 (by decide) a0 a1

theorem c23 : E m 0 4 6 → E m 0 5 6 → False :=
  fun a0 a1 => X 6 4 5 0 lt69 (by decide) a0 a1

theorem c24 : E m 0 4 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 4 7 0 lt69 (by decide) a0 a1

theorem c25 : E m 0 5 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 5 7 0 lt69 (by decide) a0 a1

theorem c26 : E m 0 5 7 → E m 0 6 7 → False :=
  fun a0 a1 => X 7 5 6 0 lt79 (by decide) a0 a1

theorem c27 : E m 1 1 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 1 5 1 lt49 (by decide) a0 a1

theorem c28 : E m 1 1 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 1 6 1 lt49 (by decide) a0 a1

theorem c29 : E m 1 1 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 1 7 1 lt49 (by decide) a0 a1

theorem c30 : E m 1 1 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 1 8 1 lt49 (by decide) a0 a1

theorem c31 : E m 1 2 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 2 5 1 lt49 (by decide) a0 a1

theorem c32 : E m 1 2 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 2 6 1 lt49 (by decide) a0 a1

theorem c33 : E m 1 2 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 2 7 1 lt49 (by decide) a0 a1

theorem c34 : E m 1 2 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 2 8 1 lt49 (by decide) a0 a1

theorem c35 : E m 1 3 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 3 5 1 lt49 (by decide) a0 a1

theorem c36 : E m 1 3 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 3 6 1 lt49 (by decide) a0 a1

theorem c37 : E m 1 3 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 3 7 1 lt49 (by decide) a0 a1

theorem c38 : E m 1 3 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 3 8 1 lt49 (by decide) a0 a1

theorem c39 : E m 1 4 5 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 5 6 1 lt49 (by decide) a0 a1

theorem c40 : E m 1 4 5 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 5 7 1 lt49 (by decide) a0 a1

theorem c41 : E m 1 3 5 → E m 1 4 5 → False :=
  fun a0 a1 => X 5 3 4 1 lt59 (by decide) a0 a1

theorem c42 : E m 1 4 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 4 6 1 lt59 (by decide) a0 a1

theorem c43 : E m 1 4 5 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 4 7 1 lt59 (by decide) a0 a1

theorem c44 : E m 1 3 6 → E m 1 6 7 → False :=
  fun a0 a1 => X 6 3 7 1 lt69 (by decide) a0 a1

theorem c45 : E m 2 2 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 2 4 2 lt39 (by decide) a0 a1

theorem c46 : E m 2 3 4 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 4 5 2 lt39 (by decide) a0 a1

theorem c47 : E m 2 1 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 1 5 2 lt49 (by decide) a0 a1

theorem c48 : E m 2 1 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 1 6 2 lt49 (by decide) a0 a1

theorem c49 : E m 2 1 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 1 7 2 lt49 (by decide) a0 a1

theorem c50 : E m 2 2 4 → E m 2 3 4 → False :=
  fun a0 a1 => X 4 2 3 2 lt49 (by decide) a0 a1

theorem c51 : E m 2 2 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 2 5 2 lt49 (by decide) a0 a1

theorem c52 : E m 2 2 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 2 6 2 lt49 (by decide) a0 a1

theorem c53 : E m 2 2 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 2 7 2 lt49 (by decide) a0 a1

theorem c54 : E m 2 2 4 → E m 2 4 8 → False :=
  fun a0 a1 => X 4 2 8 2 lt49 (by decide) a0 a1

theorem c55 : E m 2 3 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 3 5 2 lt49 (by decide) a0 a1

theorem c56 : E m 2 3 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 3 6 2 lt49 (by decide) a0 a1

theorem c57 : E m 2 3 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 3 7 2 lt49 (by decide) a0 a1

theorem c58 : E m 2 3 4 → E m 2 4 8 → False :=
  fun a0 a1 => X 4 3 8 2 lt49 (by decide) a0 a1

theorem c59 : E m 2 4 5 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 5 6 2 lt49 (by decide) a0 a1

theorem c60 : E m 2 2 5 → E m 2 5 8 → False :=
  fun a0 a1 => X 5 2 8 2 lt59 (by decide) a0 a1

theorem c61 : E m 2 3 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 3 6 2 lt59 (by decide) a0 a1

theorem c62 : E m 2 3 5 → E m 2 5 8 → False :=
  fun a0 a1 => X 5 3 8 2 lt59 (by decide) a0 a1

theorem c63 : E m 2 4 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 4 6 2 lt59 (by decide) a0 a1

theorem c64 : E m 2 3 6 → E m 2 6 7 → False :=
  fun a0 a1 => X 6 3 7 2 lt69 (by decide) a0 a1

theorem c65 : E m 2 4 6 → E m 2 5 6 → False :=
  fun a0 a1 => X 6 4 5 2 lt69 (by decide) a0 a1

theorem c66 : E m 2 5 7 → E m 2 6 7 → False :=
  fun a0 a1 => X 7 5 6 2 lt79 (by decide) a0 a1

theorem c67 : E m 2 5 8 → E m 2 6 8 → False :=
  fun a0 a1 => X 8 5 6 2 lt89 (by decide) a0 a1

theorem c68 : E m 3 2 3 → E m 3 2 4 → False :=
  fun a0 a1 => X 2 3 4 3 lt29 (by decide) a0 a1

theorem c69 : E m 3 3 4 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 4 5 3 lt39 (by decide) a0 a1

theorem c70 : E m 3 1 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 1 5 3 lt49 (by decide) a0 a1

theorem c71 : E m 3 2 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 2 5 3 lt49 (by decide) a0 a1

theorem c72 : E m 3 3 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 3 5 3 lt49 (by decide) a0 a1

theorem c73 : E m 3 3 4 → E m 3 4 6 → False :=
  fun a0 a1 => X 4 3 6 3 lt49 (by decide) a0 a1

theorem c74 : E m 3 3 4 → E m 3 4 7 → False :=
  fun a0 a1 => X 4 3 7 3 lt49 (by decide) a0 a1

theorem c75 : E m 3 3 4 → E m 3 4 8 → False :=
  fun a0 a1 => X 4 3 8 3 lt49 (by decide) a0 a1

theorem c76 : E m 3 4 5 → E m 3 4 6 → False :=
  fun a0 a1 => X 4 5 6 3 lt49 (by decide) a0 a1

theorem c77 : E m 3 2 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 2 6 3 lt59 (by decide) a0 a1

theorem c78 : E m 3 3 5 → E m 3 4 5 → False :=
  fun a0 a1 => X 5 3 4 3 lt59 (by decide) a0 a1

theorem c79 : E m 3 3 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 3 6 3 lt59 (by decide) a0 a1

theorem c80 : E m 3 4 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 4 6 3 lt59 (by decide) a0 a1

theorem c81 : E m 3 5 7 → E m 3 6 7 → False :=
  fun a0 a1 => X 7 5 6 3 lt79 (by decide) a0 a1

theorem c82 : ¬ W m 464 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b0 (t := 0) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c83 : W m 464 1 4 → ¬ W m 464 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b0 (t := 1) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c84 : W m 464 2 4 → ¬ W m 464 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b0 (t := 2) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c85 : W m 464 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b0 (t := 3) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 (f0 h)) a1

theorem c86 : ¬ W m 416 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b1 (t := 0) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c87 : W m 416 1 5 → ¬ W m 416 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b1 (t := 1) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c88 : W m 416 2 5 → ¬ W m 416 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b1 (t := 2) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c89 : W m 416 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b1 (t := 3) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 (f1 h)) a1

theorem c90 : ¬ W m 488 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b2 (t := 0) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c91 : W m 488 1 3 → ¬ W m 488 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b2 (t := 1) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c92 : W m 488 2 3 → ¬ W m 488 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b2 (t := 2) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c93 : W m 488 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b2 (t := 3) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 (f2 h)) a1

theorem c94 : E m 0 4 5 → ¬ W m 432 1 4 → False :=
  fun a0 a1 => G2 432 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c95 : E m 0 4 5 → ¬ W m 432 1 5 → False :=
  fun a0 a1 => G3 432 0 4 5 lt45 lt59 a0 a1 rfl

theorem c96 : ¬ W m 432 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b3 (t := 0) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c97 : ¬ W m 432 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b1 (t := 0) (drops (r := 432) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c98 : W m 432 1 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 => b4 (t := 0) (rises (r := 432) (i := 6) (b := 4) (by decide) (by decide) bitZero a0) a1 a2

theorem c99 : E m 1 4 5 → ¬ W m 432 2 4 → W m 432 1 4 → W m 432 1 5 → False :=
  fun a0 a1 a2 a3 => G2 432 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c100 : E m 1 5 6 → W m 432 2 5 → ¬ W m 432 1 6 → False :=
  fun a0 a1 a2 => G1 432 1 5 6 lt56 lt69 a0 a1 a2

theorem c101 : W m 432 1 4 → ¬ W m 432 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b3 (t := 1) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c102 : W m 432 1 5 → ¬ W m 432 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b1 (t := 1) (drops (r := 432) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c103 : ¬ W m 432 1 6 → W m 432 2 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 => b4 (t := 1) (rises (r := 432) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c104 : E m 2 4 5 → ¬ W m 432 3 4 → W m 432 2 4 → W m 432 2 5 → False :=
  fun a0 a1 a2 a3 => G2 432 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c105 : E m 2 5 6 → W m 432 3 5 → ¬ W m 432 2 6 → False :=
  fun a0 a1 a2 => G1 432 2 5 6 lt56 lt69 a0 a1 a2

theorem c106 : W m 432 2 4 → ¬ W m 432 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b3 (t := 2) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c107 : ¬ W m 432 2 5 → W m 432 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b5 (t := 2) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c108 : ¬ W m 432 2 6 → W m 432 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 => b4 (t := 2) (rises (r := 432) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c109 : E m 3 5 6 → ¬ W m 432 3 5 → False :=
  fun a0 a1 => G0 432 3 5 6 lt56 lt69 a0 (f3 h) a1

theorem c110 : E m 3 5 6 → ¬ W m 432 3 6 → False :=
  fun a0 a1 => G1 432 3 5 6 lt56 lt69 a0 (f3 h) a1

theorem c111 : W m 432 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b3 (t := 3) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 (f4 h)) a1 a2

theorem c112 : ¬ W m 432 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b5 (t := 3) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 (f3 h)) a1

theorem c113 : E m 0 3 4 → W m 492 1 3 → False :=
  fun a0 a1 => G1 492 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c114 : E m 0 3 4 → ¬ W m 492 1 4 → False :=
  fun a0 a1 => G3 492 0 3 4 lt34 lt49 a0 a1 rfl

theorem c115 : ¬ W m 492 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b6 (t := 0) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c116 : W m 492 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b7 (t := 0) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c117 : E m 1 3 4 → W m 492 2 3 → ¬ W m 492 1 4 → False :=
  fun a0 a1 a2 => G1 492 1 3 4 lt34 lt49 a0 a1 a2

theorem c118 : W m 492 1 2 → ¬ W m 492 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b6 (t := 1) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c119 : ¬ W m 492 1 3 → W m 492 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b8 (t := 1) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c120 : W m 492 1 4 → ¬ W m 492 2 4 → False :=
  fun a0 a1 => b9 (t := 1) (drops (r := 492) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c121 : ¬ W m 492 1 4 → W m 492 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b7 (t := 1) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c122 : E m 2 3 4 → W m 492 3 3 → ¬ W m 492 2 3 → False :=
  fun a0 a1 a2 => G0 492 2 3 4 lt34 lt49 a0 a1 a2

theorem c123 : E m 2 3 4 → W m 492 3 3 → ¬ W m 492 2 4 → False :=
  fun a0 a1 a2 => G1 492 2 3 4 lt34 lt49 a0 a1 a2

theorem c124 : W m 492 2 2 → ¬ W m 492 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b6 (t := 2) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c125 : ¬ W m 492 2 3 → W m 492 3 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b8 (t := 2) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c126 : W m 492 2 4 → ¬ W m 492 3 4 → False :=
  fun a0 a1 => b9 (t := 2) (drops (r := 492) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c127 : ¬ W m 492 2 4 → W m 492 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b7 (t := 2) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c128 : E m 3 2 4 → W m 492 3 2 → W m 492 3 4 → False :=
  fun a0 a1 a2 => G2 492 3 2 4 lt24 lt49 a0 (f5 h) a1 a2

theorem c129 : E m 3 3 4 → ¬ W m 492 3 4 → False :=
  fun a0 a1 => G1 492 3 3 4 lt34 lt49 a0 (f6 h) a1

theorem c130 : W m 492 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → False :=
  fun a0 a1 a2 => b6 (t := 3) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 (f5 h)) a1 a2

theorem c131 : ¬ W m 492 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b8 (t := 3) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 (f6 h)) a1

theorem c132 : E m 0 4 5 → W m 400 1 4 → False :=
  fun a0 a1 => G1 400 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c133 : E m 0 4 5 → ¬ W m 400 1 5 → False :=
  fun a0 a1 => G3 400 0 4 5 lt45 lt59 a0 a1 rfl

theorem c134 : ¬ W m 400 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b3 (t := 0) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c135 : W m 400 1 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 => b4 (t := 0) (rises (r := 400) (i := 6) (b := 4) (by decide) (by decide) bitZero a0) a1 a2

theorem c136 : E m 1 4 5 → ¬ W m 400 2 5 → W m 400 1 4 → False :=
  fun a0 a1 a2 => G3 400 1 4 5 lt45 lt59 a0 a1 a2

theorem c137 : W m 400 1 4 → ¬ W m 400 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b3 (t := 1) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c138 : ¬ W m 400 1 4 → W m 400 2 4 → False :=
  fun a0 a1 => b10 (t := 1) (rises (r := 400) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c139 : W m 400 1 5 → ¬ W m 400 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b1 (t := 1) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c140 : ¬ W m 400 1 6 → W m 400 2 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 => b4 (t := 1) (rises (r := 400) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c141 : E m 2 4 5 → ¬ W m 400 3 5 → W m 400 2 4 → False :=
  fun a0 a1 a2 => G3 400 2 4 5 lt45 lt59 a0 a1 a2

theorem c142 : E m 2 4 6 → W m 400 3 6 → ¬ W m 400 2 4 → ¬ W m 400 2 6 → False :=
  fun a0 a1 a2 a3 => G5 400 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c143 : W m 400 2 4 → ¬ W m 400 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b3 (t := 2) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c144 : W m 400 2 5 → ¬ W m 400 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b1 (t := 2) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c145 : E m 3 4 5 → W m 400 3 4 → False :=
  fun a0 a1 => G3 400 3 4 5 lt45 lt59 a0 (f7 h) a1

theorem c146 : E m 3 4 5 → W m 400 3 5 → False :=
  fun a0 a1 => G4 400 3 4 5 lt45 lt59 a0 (f7 h) a1

theorem c147 : W m 400 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b1 (t := 3) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 (f7 h)) a1

theorem c148 : ¬ W m 400 3 6 → ¬ E m 3 4 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 a2 => b4 (t := 3) (rises (r := 400) (i := 6) (b := 4) (by decide) (by decide) a0 (f8 h)) a1 a2

theorem c149 : E m 0 3 4 → W m 484 1 4 → False :=
  fun a0 a1 => G5 484 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c150 : ¬ W m 484 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b6 (t := 0) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c151 : W m 484 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b8 (t := 0) (rises (r := 484) (i := 3) (b := 2) (by decide) (by decide) bitZero a0) a1

theorem c152 : W m 484 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b7 (t := 0) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c153 : E m 1 2 3 → ¬ W m 484 2 3 → W m 484 1 2 → False :=
  fun a0 a1 a2 => G3 484 1 2 3 lt23 lt39 a0 a1 a2

theorem c154 : E m 1 3 4 → W m 484 2 4 → ¬ W m 484 1 3 → ¬ W m 484 1 4 → False :=
  fun a0 a1 a2 a3 => G5 484 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c155 : W m 484 1 2 → ¬ W m 484 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b6 (t := 1) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c156 : ¬ W m 484 1 4 → W m 484 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b7 (t := 1) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c157 : E m 2 2 3 → W m 484 3 2 → ¬ W m 484 2 3 → False :=
  fun a0 a1 a2 => G1 484 2 2 3 lt23 lt39 a0 a1 a2

theorem c158 : W m 484 2 2 → ¬ W m 484 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b6 (t := 2) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c159 : W m 484 2 3 → ¬ W m 484 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b2 (t := 2) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c160 : ¬ W m 484 2 4 → W m 484 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b7 (t := 2) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c161 : E m 3 2 3 → W m 484 3 2 → False :=
  fun a0 a1 => G3 484 3 2 3 lt23 lt39 a0 (f9 h) a1

theorem c162 : E m 3 2 4 → ¬ W m 484 3 2 → ¬ W m 484 3 4 → False :=
  fun a0 a1 a2 => G5 484 3 2 4 lt24 lt49 a0 (f10 h) a1 a2

theorem c163 : W m 484 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b2 (t := 3) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 (f9 h)) a1

theorem c164 : ¬ W m 484 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b7 (t := 3) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 (f10 h)) a1 a2

theorem c165 : E m 0 4 5 → ¬ W m 272 1 5 → False :=
  fun a0 a1 => G3 272 0 4 5 lt45 lt59 a0 a1 rfl

theorem c166 : E m 0 4 6 → ¬ W m 272 1 6 → False :=
  fun a0 a1 => G3 272 0 4 6 lt46 lt69 a0 a1 rfl

theorem c167 : ¬ W m 272 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b11 (t := 0) (drops (r := 272) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c168 : E m 1 4 5 → ¬ W m 272 2 5 → W m 272 1 4 → False :=
  fun a0 a1 a2 => G3 272 1 4 5 lt45 lt59 a0 a1 a2

theorem c169 : E m 1 5 6 → ¬ W m 272 2 6 → W m 272 1 5 → False :=
  fun a0 a1 a2 => G3 272 1 5 6 lt56 lt69 a0 a1 a2

theorem c170 : E m 1 5 6 → ¬ W m 272 2 6 → W m 272 1 6 → False :=
  fun a0 a1 a2 => G4 272 1 5 6 lt56 lt69 a0 a1 a2

theorem c171 : E m 1 6 7 → ¬ W m 272 2 7 → W m 272 1 6 → False :=
  fun a0 a1 a2 => G3 272 1 6 7 lt67 lt79 a0 a1 a2

theorem c172 : W m 272 1 4 → ¬ W m 272 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b11 (t := 1) (drops (r := 272) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c173 : W m 272 1 6 → ¬ W m 272 2 6 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 => b12 (t := 1) (drops (r := 272) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c174 : E m 2 4 5 → ¬ W m 272 3 5 → W m 272 2 4 → False :=
  fun a0 a1 a2 => G3 272 2 4 5 lt45 lt59 a0 a1 a2

theorem c175 : E m 2 4 6 → ¬ W m 272 3 6 → W m 272 2 4 → False :=
  fun a0 a1 a2 => G3 272 2 4 6 lt46 lt69 a0 a1 a2

theorem c176 : E m 2 5 6 → ¬ W m 272 3 6 → W m 272 2 5 → False :=
  fun a0 a1 a2 => G3 272 2 5 6 lt56 lt69 a0 a1 a2

theorem c177 : E m 2 5 6 → ¬ W m 272 3 6 → W m 272 2 6 → False :=
  fun a0 a1 a2 => G4 272 2 5 6 lt56 lt69 a0 a1 a2

theorem c178 : W m 272 2 6 → ¬ W m 272 3 6 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 => b12 (t := 2) (drops (r := 272) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c179 : W m 272 2 7 → ¬ W m 272 3 7 → False :=
  fun a0 a1 => b13 (t := 2) (drops (r := 272) (i := 7) (b := 7) (by decide) (by decide) a0 a1)

theorem c180 : E m 3 5 6 → W m 272 3 5 → False :=
  fun a0 a1 => G3 272 3 5 6 lt56 lt69 a0 (f11 h) a1

theorem c181 : E m 3 5 6 → W m 272 3 6 → False :=
  fun a0 a1 => G4 272 3 5 6 lt56 lt69 a0 (f11 h) a1

theorem c182 : E m 3 6 7 → W m 272 3 6 → W m 272 3 7 → False :=
  fun a0 a1 a2 => G2 272 3 6 7 lt67 lt79 a0 (f11 h) a1 a2

theorem c183 : W m 272 3 6 → ¬ E m 3 6 7 → False :=
  fun a0 a1 => b12 (t := 3) (drops (r := 272) (i := 6) (b := 7) (by decide) (by decide) a0 (f11 h)) a1

theorem c184 : E m 0 2 3 → ¬ W m 452 1 3 → False :=
  fun a0 a1 => G3 452 0 2 3 lt23 lt39 a0 a1 rfl

theorem c185 : ¬ W m 452 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → False :=
  fun a0 a1 a2 a3 => b14 (t := 0) (drops (r := 452) (i := 2) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c186 : W m 452 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b7 (t := 0) (rises (r := 452) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c187 : W m 452 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 => b15 (t := 0) (rises (r := 452) (i := 5) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c188 : E m 1 2 3 → ¬ W m 452 2 3 → W m 452 1 2 → False :=
  fun a0 a1 a2 => G3 452 1 2 3 lt23 lt39 a0 a1 a2

theorem c189 : E m 1 4 5 → W m 452 2 5 → ¬ W m 452 1 4 → ¬ W m 452 1 5 → False :=
  fun a0 a1 a2 a3 => G5 452 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c190 : W m 452 1 3 → ¬ W m 452 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b16 (t := 1) (drops (r := 452) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c191 : E m 2 3 4 → ¬ W m 452 3 4 → W m 452 2 3 → False :=
  fun a0 a1 a2 => G3 452 2 3 4 lt34 lt49 a0 a1 a2

theorem c192 : ¬ W m 452 2 5 → W m 452 3 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b15 (t := 2) (rises (r := 452) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c193 : W m 452 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b0 (t := 3) (drops (r := 452) (i := 4) (b := 5) (by decide) (by decide) a0 (f12 h)) a1

theorem c194 : ¬ W m 452 3 5 → ¬ E m 3 2 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 a3 => b15 (t := 3) (rises (r := 452) (i := 5) (b := 2) (by decide) (by decide) a0 (f13 h)) a1 a2 a3

theorem c195 : W m 494 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b17 (t := 0) (rises (r := 494) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c196 : E m 1 3 4 → W m 494 2 3 → ¬ W m 494 1 4 → False :=
  fun a0 a1 a2 => G1 494 1 3 4 lt34 lt49 a0 a1 a2

theorem c197 : ¬ W m 494 1 4 → W m 494 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b17 (t := 1) (rises (r := 494) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c198 : E m 2 3 4 → W m 494 3 3 → ¬ W m 494 2 3 → False :=
  fun a0 a1 a2 => G0 494 2 3 4 lt34 lt49 a0 a1 a2

theorem c199 : E m 2 3 4 → W m 494 3 3 → ¬ W m 494 2 4 → False :=
  fun a0 a1 a2 => G1 494 2 3 4 lt34 lt49 a0 a1 a2

theorem c200 : E m 3 2 3 → ¬ W m 494 3 3 → False :=
  fun a0 a1 => G1 494 3 2 3 lt23 lt39 a0 (f14 h) a1

theorem c201 : E m 0 2 3 → W m 482 1 3 → False :=
  fun a0 a1 => G5 482 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c202 : W m 482 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b17 (t := 0) (rises (r := 482) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c203 : E m 1 3 4 → W m 482 2 4 → ¬ W m 482 1 3 → ¬ W m 482 1 4 → False :=
  fun a0 a1 a2 a3 => G5 482 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c204 : ¬ W m 482 2 4 → W m 482 3 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b17 (t := 2) (rises (r := 482) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c205 : ¬ W m 482 3 4 → ¬ E m 3 1 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 a3 => b17 (t := 3) (rises (r := 482) (i := 4) (b := 1) (by decide) (by decide) a0 (f15 h)) a1 a2 a3

theorem c206 : E m 0 4 6 → ¬ W m 336 1 4 → False :=
  fun a0 a1 => G2 336 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c207 : E m 0 4 6 → ¬ W m 336 1 6 → False :=
  fun a0 a1 => G3 336 0 4 6 lt46 lt69 a0 a1 rfl

theorem c208 : E m 0 5 6 → ¬ W m 336 1 6 → False :=
  fun a0 a1 => G4 336 0 5 6 lt56 lt69 a0 a1 rfl

theorem c209 : E m 0 6 7 → ¬ W m 336 1 7 → False :=
  fun a0 a1 => G3 336 0 6 7 lt67 lt79 a0 a1 rfl

theorem c210 : ¬ W m 336 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b11 (t := 0) (drops (r := 336) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c211 : W m 336 1 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b5 (t := 0) (rises (r := 336) (i := 5) (b := 4) (by decide) (by decide) bitZero a0) a1

theorem c212 : ¬ W m 336 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b12 (t := 0) (drops (r := 336) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c213 : W m 336 1 7 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 a3 => b18 (t := 0) (rises (r := 336) (i := 7) (b := 4) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c214 : E m 1 4 5 → W m 336 2 4 → ¬ W m 336 1 5 → False :=
  fun a0 a1 a2 => G1 336 1 4 5 lt45 lt59 a0 a1 a2

theorem c215 : E m 1 4 5 → ¬ W m 336 2 5 → W m 336 1 4 → False :=
  fun a0 a1 a2 => G3 336 1 4 5 lt45 lt59 a0 a1 a2

theorem c216 : E m 1 4 6 → ¬ W m 336 2 4 → W m 336 1 4 → W m 336 1 6 → False :=
  fun a0 a1 a2 a3 => G2 336 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c217 : E m 1 4 6 → ¬ W m 336 2 6 → W m 336 1 4 → False :=
  fun a0 a1 a2 => G3 336 1 4 6 lt46 lt69 a0 a1 a2

theorem c218 : E m 1 4 7 → W m 336 2 4 → ¬ W m 336 1 7 → False :=
  fun a0 a1 a2 => G1 336 1 4 7 lt47 lt79 a0 a1 a2

theorem c219 : E m 1 4 7 → ¬ W m 336 2 4 → W m 336 1 4 → W m 336 1 7 → False :=
  fun a0 a1 a2 a3 => G2 336 1 4 7 lt47 lt79 a0 a1 a2 a3

theorem c220 : E m 1 5 6 → ¬ W m 336 2 6 → W m 336 1 6 → False :=
  fun a0 a1 a2 => G4 336 1 5 6 lt56 lt69 a0 a1 a2

theorem c221 : W m 336 1 4 → ¬ W m 336 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b11 (t := 1) (drops (r := 336) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c222 : W m 336 1 6 → ¬ W m 336 2 6 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 => b12 (t := 1) (drops (r := 336) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c223 : E m 2 4 5 → ¬ W m 336 3 5 → W m 336 2 4 → False :=
  fun a0 a1 a2 => G3 336 2 4 5 lt45 lt59 a0 a1 a2

theorem c224 : E m 2 4 6 → ¬ W m 336 3 4 → W m 336 2 4 → W m 336 2 6 → False :=
  fun a0 a1 a2 a3 => G2 336 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c225 : E m 2 5 6 → ¬ W m 336 3 5 → W m 336 2 5 → W m 336 2 6 → False :=
  fun a0 a1 a2 a3 => G2 336 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c226 : E m 2 6 7 → ¬ W m 336 3 7 → W m 336 2 6 → False :=
  fun a0 a1 a2 => G3 336 2 6 7 lt67 lt79 a0 a1 a2

theorem c227 : W m 336 2 4 → ¬ W m 336 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b11 (t := 2) (drops (r := 336) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c228 : ¬ W m 336 2 6 → W m 336 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 => b4 (t := 2) (rises (r := 336) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c229 : E m 3 4 5 → W m 336 3 4 → False :=
  fun a0 a1 => G3 336 3 4 5 lt45 lt59 a0 (f16 h) a1

theorem c230 : E m 3 4 5 → W m 336 3 5 → False :=
  fun a0 a1 => G4 336 3 4 5 lt45 lt59 a0 (f16 h) a1

theorem c231 : E m 3 5 7 → W m 336 3 5 → W m 336 3 7 → False :=
  fun a0 a1 a2 => G2 336 3 5 7 lt57 lt79 a0 (f16 h) a1 a2

theorem c232 : W m 336 3 5 → ¬ E m 3 5 6 → ¬ E m 3 5 7 → False :=
  fun a0 a1 a2 => b19 (t := 3) (drops (r := 336) (i := 5) (b := 7) (by decide) (by decide) a0 (f16 h)) a1 a2

theorem c233 : ¬ W m 336 3 6 → ¬ E m 3 4 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 a2 => b4 (t := 3) (rises (r := 336) (i := 6) (b := 4) (by decide) (by decide) a0 (f17 h)) a1 a2

theorem c234 : E m 0 4 5 → ¬ W m 368 1 4 → False :=
  fun a0 a1 => G2 368 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c235 : E m 0 4 5 → ¬ W m 368 1 5 → False :=
  fun a0 a1 => G3 368 0 4 5 lt45 lt59 a0 a1 rfl

theorem c236 : E m 0 5 6 → ¬ W m 368 1 5 → False :=
  fun a0 a1 => G2 368 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c237 : ¬ W m 368 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b11 (t := 0) (drops (r := 368) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c238 : ¬ W m 368 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b12 (t := 0) (drops (r := 368) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c239 : W m 368 1 7 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 a3 => b18 (t := 0) (rises (r := 368) (i := 7) (b := 4) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c240 : E m 1 4 5 → ¬ W m 368 2 4 → W m 368 1 4 → W m 368 1 5 → False :=
  fun a0 a1 a2 a3 => G2 368 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c241 : E m 1 4 6 → ¬ W m 368 2 4 → W m 368 1 4 → W m 368 1 6 → False :=
  fun a0 a1 a2 a3 => G2 368 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c242 : E m 1 5 6 → ¬ W m 368 2 5 → W m 368 1 5 → W m 368 1 6 → False :=
  fun a0 a1 a2 a3 => G2 368 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c243 : E m 1 6 7 → W m 368 2 6 → ¬ W m 368 1 7 → False :=
  fun a0 a1 a2 => G1 368 1 6 7 lt67 lt79 a0 a1 a2

theorem c244 : W m 368 1 4 → ¬ W m 368 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b11 (t := 1) (drops (r := 368) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c245 : ¬ W m 368 1 7 → W m 368 2 7 → ¬ E m 1 4 7 → ¬ E m 1 5 7 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 a3 a4 => b18 (t := 1) (rises (r := 368) (i := 7) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c246 : E m 2 4 5 → ¬ W m 368 3 4 → W m 368 2 4 → W m 368 2 5 → False :=
  fun a0 a1 a2 a3 => G2 368 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c247 : E m 2 6 7 → W m 368 3 6 → ¬ W m 368 2 7 → False :=
  fun a0 a1 a2 => G1 368 2 6 7 lt67 lt79 a0 a1 a2

theorem c248 : W m 368 2 4 → ¬ W m 368 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b11 (t := 2) (drops (r := 368) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c249 : ¬ W m 368 2 6 → W m 368 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 => b4 (t := 2) (rises (r := 368) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c250 : E m 3 5 6 → ¬ W m 368 3 6 → False :=
  fun a0 a1 => G1 368 3 5 6 lt56 lt69 a0 (f18 h) a1

theorem c251 : W m 368 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → ¬ E m 3 4 7 → False :=
  fun a0 a1 a2 a3 => b11 (t := 3) (drops (r := 368) (i := 4) (b := 7) (by decide) (by decide) a0 (f19 h)) a1 a2 a3

theorem c252 : E m 0 4 6 → W m 424 1 4 → False :=
  fun a0 a1 => G0 424 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c253 : E m 0 4 6 → W m 424 1 6 → False :=
  fun a0 a1 => G5 424 0 4 6 lt46 lt69 a0 a1 bitZero bitZero

theorem c254 : E m 0 5 6 → W m 424 1 5 → False :=
  fun a0 a1 => G1 424 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c255 : W m 424 1 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b20 (t := 0) (rises (r := 424) (i := 4) (b := 3) (by decide) (by decide) bitZero a0) a1

theorem c256 : E m 1 4 5 → W m 424 2 4 → ¬ W m 424 1 4 → False :=
  fun a0 a1 a2 => G0 424 1 4 5 lt45 lt59 a0 a1 a2

theorem c257 : E m 1 4 5 → W m 424 2 4 → ¬ W m 424 1 5 → False :=
  fun a0 a1 a2 => G1 424 1 4 5 lt45 lt59 a0 a1 a2

theorem c258 : E m 1 4 5 → W m 424 2 5 → ¬ W m 424 1 4 → ¬ W m 424 1 5 → False :=
  fun a0 a1 a2 a3 => G5 424 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c259 : E m 1 5 6 → W m 424 2 5 → ¬ W m 424 1 6 → False :=
  fun a0 a1 a2 => G1 424 1 5 6 lt56 lt69 a0 a1 a2

theorem c260 : ¬ W m 424 1 4 → W m 424 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b20 (t := 1) (rises (r := 424) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c261 : ¬ W m 424 1 6 → W m 424 2 6 → ¬ E m 1 3 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b21 (t := 1) (rises (r := 424) (i := 6) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c262 : E m 2 3 4 → W m 424 3 3 → ¬ W m 424 2 4 → False :=
  fun a0 a1 a2 => G1 424 2 3 4 lt34 lt49 a0 a1 a2

theorem c263 : E m 2 4 5 → W m 424 3 5 → ¬ W m 424 2 4 → ¬ W m 424 2 5 → False :=
  fun a0 a1 a2 a3 => G5 424 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c264 : E m 2 4 6 → W m 424 3 6 → ¬ W m 424 2 4 → ¬ W m 424 2 6 → False :=
  fun a0 a1 a2 a3 => G5 424 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c265 : E m 2 5 6 → W m 424 3 5 → ¬ W m 424 2 6 → False :=
  fun a0 a1 a2 => G1 424 2 5 6 lt56 lt69 a0 a1 a2

theorem c266 : ¬ W m 424 2 4 → W m 424 3 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b20 (t := 2) (rises (r := 424) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c267 : ¬ W m 424 2 5 → W m 424 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b22 (t := 2) (rises (r := 424) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c268 : ¬ W m 424 2 6 → W m 424 3 6 → ¬ E m 2 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b21 (t := 2) (rises (r := 424) (i := 6) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c269 : E m 3 3 5 → ¬ W m 424 3 3 → ¬ W m 424 3 5 → False :=
  fun a0 a1 a2 => G5 424 3 3 5 lt35 lt59 a0 (f20 h) a1 a2

theorem c270 : E m 3 4 5 → ¬ W m 424 3 4 → ¬ W m 424 3 5 → False :=
  fun a0 a1 a2 => G5 424 3 4 5 lt45 lt59 a0 (f20 h) a1 a2

theorem c271 : E m 3 5 6 → ¬ W m 424 3 6 → False :=
  fun a0 a1 => G1 424 3 5 6 lt56 lt69 a0 (f20 h) a1

theorem c272 : ¬ W m 424 3 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 => b22 (t := 3) (rises (r := 424) (i := 5) (b := 3) (by decide) (by decide) a0 (f20 h)) a1 a2

theorem c273 : E m 0 2 3 → ¬ W m 468 1 3 → False :=
  fun a0 a1 => G3 468 0 2 3 lt23 lt39 a0 a1 rfl

theorem c274 : E m 0 4 5 → W m 468 1 4 → False :=
  fun a0 a1 => G1 468 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c275 : W m 468 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b8 (t := 0) (rises (r := 468) (i := 3) (b := 2) (by decide) (by decide) bitZero a0) a1

theorem c276 : ¬ W m 468 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b0 (t := 0) (drops (r := 468) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c277 : E m 1 3 4 → ¬ W m 468 2 3 → W m 468 1 3 → W m 468 1 4 → False :=
  fun a0 a1 a2 a3 => G2 468 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c278 : E m 1 3 4 → W m 468 2 4 → ¬ W m 468 1 3 → ¬ W m 468 1 4 → False :=
  fun a0 a1 a2 a3 => G5 468 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c279 : W m 468 2 3 → ¬ W m 468 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b16 (t := 2) (drops (r := 468) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c280 : ¬ W m 468 2 4 → W m 468 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b7 (t := 2) (rises (r := 468) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c281 : E m 3 4 5 → ¬ W m 468 3 4 → False :=
  fun a0 a1 => G0 468 3 4 5 lt45 lt59 a0 (f21 h) a1

theorem c282 : W m 468 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b16 (t := 3) (drops (r := 468) (i := 3) (b := 5) (by decide) (by decide) a0 (f22 h)) a1 a2

theorem c283 : E m 0 3 4 → W m 486 1 4 → False :=
  fun a0 a1 => G5 486 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c284 : ¬ W m 486 1 4 → W m 486 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b17 (t := 1) (rises (r := 486) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c285 : ¬ W m 486 2 4 → W m 486 3 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b17 (t := 2) (rises (r := 486) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c286 : E m 3 3 4 → ¬ W m 486 3 4 → False :=
  fun a0 a1 => G1 486 3 3 4 lt34 lt49 a0 (f23 h) a1

theorem c287 : E m 0 4 5 → ¬ W m 304 1 4 → False :=
  fun a0 a1 => G2 304 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c288 : E m 0 4 5 → ¬ W m 304 1 5 → False :=
  fun a0 a1 => G3 304 0 4 5 lt45 lt59 a0 a1 rfl

theorem c289 : ¬ W m 304 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b11 (t := 0) (drops (r := 304) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c290 : ¬ W m 304 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b19 (t := 0) (drops (r := 304) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c291 : E m 1 4 5 → ¬ W m 304 2 4 → W m 304 1 4 → W m 304 1 5 → False :=
  fun a0 a1 a2 a3 => G2 304 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c292 : E m 1 5 6 → ¬ W m 304 2 6 → W m 304 1 5 → False :=
  fun a0 a1 a2 => G3 304 1 5 6 lt56 lt69 a0 a1 a2

theorem c293 : W m 304 1 4 → ¬ W m 304 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b11 (t := 1) (drops (r := 304) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c294 : E m 2 4 5 → ¬ W m 304 3 5 → W m 304 2 4 → False :=
  fun a0 a1 a2 => G3 304 2 4 5 lt45 lt59 a0 a1 a2

theorem c295 : E m 2 4 6 → ¬ W m 304 3 4 → W m 304 2 4 → W m 304 2 6 → False :=
  fun a0 a1 a2 a3 => G2 304 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c296 : W m 304 2 4 → ¬ W m 304 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b11 (t := 2) (drops (r := 304) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c297 : E m 3 4 5 → W m 304 3 4 → False :=
  fun a0 a1 => G3 304 3 4 5 lt45 lt59 a0 (f24 h) a1

theorem c298 : W m 304 3 5 → ¬ E m 3 5 6 → ¬ E m 3 5 7 → False :=
  fun a0 a1 a2 => b19 (t := 3) (drops (r := 304) (i := 5) (b := 7) (by decide) (by decide) a0 (f24 h)) a1 a2

theorem c299 : E m 0 2 4 → W m 490 1 4 → False :=
  fun a0 a1 => G5 490 0 2 4 lt24 lt49 a0 a1 bitZero bitZero

theorem c300 : ¬ W m 490 1 4 → W m 490 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b17 (t := 1) (rises (r := 490) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c301 : ¬ W m 490 2 4 → W m 490 3 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b17 (t := 2) (rises (r := 490) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c302 : E m 3 3 4 → ¬ W m 490 3 4 → False :=
  fun a0 a1 => G1 490 3 3 4 lt34 lt49 a0 (f25 h) a1

theorem c303 : E m 0 4 6 → W m 440 1 4 → False :=
  fun a0 a1 => G1 440 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c304 : E m 0 5 6 → W m 440 1 5 → False :=
  fun a0 a1 => G1 440 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c305 : W m 440 1 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 => b21 (t := 0) (rises (r := 440) (i := 6) (b := 3) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c306 : E m 1 4 5 → W m 440 2 4 → ¬ W m 440 1 4 → False :=
  fun a0 a1 a2 => G0 440 1 4 5 lt45 lt59 a0 a1 a2

theorem c307 : E m 1 4 5 → W m 440 2 4 → ¬ W m 440 1 5 → False :=
  fun a0 a1 a2 => G1 440 1 4 5 lt45 lt59 a0 a1 a2

theorem c308 : E m 1 4 6 → W m 440 2 4 → ¬ W m 440 1 6 → False :=
  fun a0 a1 a2 => G1 440 1 4 6 lt46 lt69 a0 a1 a2

theorem c309 : ¬ W m 440 1 4 → W m 440 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b20 (t := 1) (rises (r := 440) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c310 : ¬ W m 440 1 6 → W m 440 2 6 → ¬ E m 1 3 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b21 (t := 1) (rises (r := 440) (i := 6) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c311 : E m 2 4 6 → W m 440 3 4 → ¬ W m 440 2 4 → False :=
  fun a0 a1 a2 => G0 440 2 4 6 lt46 lt69 a0 a1 a2

theorem c312 : E m 2 5 6 → W m 440 3 5 → ¬ W m 440 2 6 → False :=
  fun a0 a1 a2 => G1 440 2 5 6 lt56 lt69 a0 a1 a2

theorem c313 : ¬ W m 440 2 4 → W m 440 3 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b20 (t := 2) (rises (r := 440) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c314 : E m 3 4 5 → ¬ W m 440 3 4 → False :=
  fun a0 a1 => G0 440 3 4 5 lt45 lt59 a0 (f26 h) a1

theorem c315 : E m 3 4 5 → ¬ W m 440 3 5 → False :=
  fun a0 a1 => G1 440 3 4 5 lt45 lt59 a0 (f26 h) a1

theorem c316 : E m 3 4 6 → ¬ W m 440 3 4 → False :=
  fun a0 a1 => G0 440 3 4 6 lt46 lt69 a0 (f26 h) a1

theorem c317 : ¬ W m 440 3 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b20 (t := 3) (rises (r := 440) (i := 4) (b := 3) (by decide) (by decide) a0 (f26 h)) a1

theorem c318 : E m 0 4 5 → ¬ W m 48 1 4 → False :=
  fun a0 a1 => G2 48 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c319 : W m 48 1 4 → ¬ W m 48 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b23 (t := 1) (drops (r := 48) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c320 : E m 2 4 5 → ¬ W m 48 3 5 → W m 48 2 4 → False :=
  fun a0 a1 a2 => G3 48 2 4 5 lt45 lt59 a0 a1 a2

theorem c321 : E m 2 4 6 → ¬ W m 48 3 6 → W m 48 2 4 → False :=
  fun a0 a1 a2 => G3 48 2 4 6 lt46 lt69 a0 a1 a2

theorem c322 : E m 3 5 6 → W m 48 3 5 → False :=
  fun a0 a1 => G3 48 3 5 6 lt56 lt69 a0 (f27 h) a1

theorem c323 : E m 3 5 6 → W m 48 3 6 → False :=
  fun a0 a1 => G4 48 3 5 6 lt56 lt69 a0 (f27 h) a1

theorem c324 : E m 0 4 6 → ¬ W m 80 1 4 → False :=
  fun a0 a1 => G2 80 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c325 : E m 0 4 6 → ¬ W m 80 1 6 → False :=
  fun a0 a1 => G3 80 0 4 6 lt46 lt69 a0 a1 rfl

theorem c326 : ¬ W m 80 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → ¬ E m 0 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b23 (t := 0) (drops (r := 80) (i := 4) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c327 : E m 1 4 5 → ¬ W m 80 2 5 → W m 80 1 4 → False :=
  fun a0 a1 a2 => G3 80 1 4 5 lt45 lt59 a0 a1 a2

theorem c328 : E m 1 6 7 → ¬ W m 80 2 7 → W m 80 1 6 → False :=
  fun a0 a1 a2 => G3 80 1 6 7 lt67 lt79 a0 a1 a2

theorem c329 : W m 80 1 4 → ¬ W m 80 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b23 (t := 1) (drops (r := 80) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c330 : E m 2 4 5 → ¬ W m 80 3 5 → W m 80 2 4 → False :=
  fun a0 a1 a2 => G3 80 2 4 5 lt45 lt59 a0 a1 a2

theorem c331 : E m 2 4 5 → ¬ W m 80 3 5 → W m 80 2 5 → False :=
  fun a0 a1 a2 => G4 80 2 4 5 lt45 lt59 a0 a1 a2

theorem c332 : E m 2 5 6 → ¬ W m 80 3 6 → W m 80 2 5 → False :=
  fun a0 a1 a2 => G3 80 2 5 6 lt56 lt69 a0 a1 a2

theorem c333 : E m 2 5 7 → ¬ W m 80 3 5 → W m 80 2 5 → W m 80 2 7 → False :=
  fun a0 a1 a2 a3 => G2 80 2 5 7 lt57 lt79 a0 a1 a2 a3

theorem c334 : W m 80 2 5 → ¬ W m 80 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → ¬ E m 2 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b24 (t := 2) (drops (r := 80) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c335 : E m 3 5 6 → W m 80 3 5 → False :=
  fun a0 a1 => G3 80 3 5 6 lt56 lt69 a0 (f28 h) a1

theorem c336 : E m 3 5 6 → W m 80 3 6 → False :=
  fun a0 a1 => G4 80 3 5 6 lt56 lt69 a0 (f28 h) a1

theorem c337 : E m 0 4 5 → ¬ W m 16 1 5 → False :=
  fun a0 a1 => G3 16 0 4 5 lt45 lt59 a0 a1 rfl

theorem c338 : ¬ W m 16 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → ¬ E m 0 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b23 (t := 0) (drops (r := 16) (i := 4) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c339 : E m 1 4 5 → ¬ W m 16 2 5 → W m 16 1 4 → False :=
  fun a0 a1 a2 => G3 16 1 4 5 lt45 lt59 a0 a1 a2

theorem c340 : E m 1 5 6 → ¬ W m 16 2 6 → W m 16 1 5 → False :=
  fun a0 a1 a2 => G3 16 1 5 6 lt56 lt69 a0 a1 a2

theorem c341 : W m 16 1 4 → ¬ W m 16 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b23 (t := 1) (drops (r := 16) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c342 : E m 2 4 6 → ¬ W m 16 3 6 → W m 16 2 4 → False :=
  fun a0 a1 a2 => G3 16 2 4 6 lt46 lt69 a0 a1 a2

theorem c343 : E m 2 5 6 → ¬ W m 16 3 6 → W m 16 2 5 → False :=
  fun a0 a1 a2 => G3 16 2 5 6 lt56 lt69 a0 a1 a2

theorem c344 : E m 2 6 7 → ¬ W m 16 3 7 → W m 16 2 6 → False :=
  fun a0 a1 a2 => G3 16 2 6 7 lt67 lt79 a0 a1 a2

theorem c345 : E m 3 5 7 → W m 16 3 7 → False :=
  fun a0 a1 => G4 16 3 5 7 lt57 lt79 a0 (f29 h) a1

theorem c346 : E m 3 6 7 → W m 16 3 6 → False :=
  fun a0 a1 => G3 16 3 6 7 lt67 lt79 a0 (f29 h) a1

theorem c347 : E m 0 4 5 → ¬ W m 240 1 4 → False :=
  fun a0 a1 => G2 240 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c348 : E m 0 4 5 → ¬ W m 240 1 5 → False :=
  fun a0 a1 => G3 240 0 4 5 lt45 lt59 a0 a1 rfl

theorem c349 : E m 0 4 7 → ¬ W m 240 1 4 → False :=
  fun a0 a1 => G2 240 0 4 7 lt47 lt79 a0 a1 rfl rfl

theorem c350 : E m 0 5 6 → ¬ W m 240 1 5 → False :=
  fun a0 a1 => G2 240 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c351 : E m 0 6 7 → ¬ W m 240 1 6 → False :=
  fun a0 a1 => G2 240 0 6 7 lt67 lt79 a0 a1 rfl rfl

theorem c352 : E m 1 4 5 → ¬ W m 240 2 4 → W m 240 1 4 → W m 240 1 5 → False :=
  fun a0 a1 a2 a3 => G2 240 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c353 : E m 1 4 6 → ¬ W m 240 2 4 → W m 240 1 4 → W m 240 1 6 → False :=
  fun a0 a1 a2 a3 => G2 240 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c354 : E m 1 5 6 → ¬ W m 240 2 5 → W m 240 1 5 → W m 240 1 6 → False :=
  fun a0 a1 a2 a3 => G2 240 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c355 : W m 240 1 4 → ¬ W m 240 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b23 (t := 1) (drops (r := 240) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c356 : E m 2 4 5 → ¬ W m 240 3 4 → W m 240 2 4 → W m 240 2 5 → False :=
  fun a0 a1 a2 a3 => G2 240 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c357 : W m 240 2 4 → ¬ W m 240 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → ¬ E m 2 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b23 (t := 2) (drops (r := 240) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c358 : W m 240 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → ¬ E m 3 4 7 → ¬ E m 3 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b23 (t := 3) (drops (r := 240) (i := 4) (b := 8) (by decide) (by decide) a0 (f30 h)) a1 a2 a3 a4

theorem c359 : E m 0 4 7 → ¬ W m 208 1 4 → False :=
  fun a0 a1 => G2 208 0 4 7 lt47 lt79 a0 a1 rfl rfl

theorem c360 : E m 0 6 7 → ¬ W m 208 1 6 → False :=
  fun a0 a1 => G2 208 0 6 7 lt67 lt79 a0 a1 rfl rfl

theorem c361 : ¬ W m 208 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → ¬ E m 0 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b23 (t := 0) (drops (r := 208) (i := 4) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c362 : E m 1 4 6 → ¬ W m 208 2 4 → W m 208 1 4 → W m 208 1 6 → False :=
  fun a0 a1 a2 a3 => G2 208 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c363 : W m 208 1 4 → ¬ W m 208 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b23 (t := 1) (drops (r := 208) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c364 : W m 208 2 4 → ¬ W m 208 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → ¬ E m 2 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b23 (t := 2) (drops (r := 208) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c365 : E m 3 4 5 → W m 208 3 4 → False :=
  fun a0 a1 => G3 208 3 4 5 lt45 lt59 a0 (f31 h) a1

theorem c366 : E m 0 4 6 → ¬ W m 144 1 6 → False :=
  fun a0 a1 => G3 144 0 4 6 lt46 lt69 a0 a1 rfl

theorem c367 : E m 0 4 7 → ¬ W m 144 1 4 → False :=
  fun a0 a1 => G2 144 0 4 7 lt47 lt79 a0 a1 rfl rfl

theorem c368 : E m 0 5 7 → ¬ W m 144 1 7 → False :=
  fun a0 a1 => G4 144 0 5 7 lt57 lt79 a0 a1 rfl

theorem c369 : E m 1 6 7 → ¬ W m 144 2 6 → W m 144 1 6 → W m 144 1 7 → False :=
  fun a0 a1 a2 a3 => G2 144 1 6 7 lt67 lt79 a0 a1 a2 a3

theorem c370 : W m 144 1 4 → ¬ W m 144 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b23 (t := 1) (drops (r := 144) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c371 : E m 2 4 5 → ¬ W m 144 3 5 → W m 144 2 4 → False :=
  fun a0 a1 a2 => G3 144 2 4 5 lt45 lt59 a0 a1 a2

theorem c372 : W m 144 2 6 → ¬ W m 144 3 6 → ¬ E m 2 6 7 → ¬ E m 2 6 8 → False :=
  fun a0 a1 a2 a3 => b25 (t := 2) (drops (r := 144) (i := 6) (b := 8) (by decide) (by decide) a0 a1) a2 a3

theorem c373 : E m 3 5 6 → W m 144 3 5 → False :=
  fun a0 a1 => G3 144 3 5 6 lt56 lt69 a0 (f32 h) a1

theorem c374 : E m 3 5 6 → W m 144 3 6 → False :=
  fun a0 a1 => G4 144 3 5 6 lt56 lt69 a0 (f32 h) a1

theorem c375 : E m 0 4 5 → ¬ W m 400 2 5 → ¬ W m 272 2 6 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c133 h a0 ·)
    have u1 := yes (c165 h a0 ·)
    have u2 := yes (c139 h u0 a1 ·)
    exact c169 h u2 a2 u1

theorem c376 : E m 0 4 8 → ¬ E m 1 3 4 → ¬ E m 1 2 4 → ¬ E m 2 3 4 → ¬ E m 2 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c10 h · a0)
    have u1 := (c14 h · a0)
    have u2 := yes (c90 h · u1)
    have u3 := (c116 h · u0 u1)
    have u4 := yes (c91 h u2 · a1)
    have u5 := (c121 h u3 · a2 a1)
    have u6 := yes (c92 h u4 · a3)
    have u7 := (c127 h u5 · a4 a3)
    have u8 := yes (c93 h u6 ·)
    exact c129 h u8 u7

theorem c377 : ¬ E m 0 3 4 → ¬ E m 1 3 4 → ¬ E m 1 2 4 → ¬ E m 1 1 4 → ¬ E m 2 3 4 → ¬ E m 2 2 4 → ¬ E m 2 1 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c90 h · a0)
    have u1 := yes (c91 h u0 · a1)
    have u2 := yes (c92 h u1 · a4)
    have u3 := yes (c93 h u2 ·)
    have u4 := yes (c129 h u3 ·)
    have u5 := yes (c302 h u3 ·)
    have u6 := yes (c127 h · u4 a5 a4)
    have u7 := yes (c301 h · u5 a6 a5 a4)
    have u8 := yes (c121 h · u6 a2 a1)
    have u9 := yes (c300 h · u7 a3 a2 a1)
    have u10 := yes (c116 h u8 · a0)
    exact c299 h u10 u9

theorem c378 : ¬ E m 1 3 4 → ¬ E m 2 1 4 → ¬ E m 1 2 4 → ¬ E m 1 1 4 → ¬ E m 2 3 4 → ¬ E m 2 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c377 h · a0 a2 a3 a4 a5 a1)
    have u1 := (c0 h · u0)
    have u2 := (c6 h · u0)
    have u3 := (c113 h u0 ·)
    have u4 := (c149 h u0 ·)
    have u5 := (c283 h u0 ·)
    have u6 := yes (c150 h · u1 u2)
    have u7 := (c156 h u4 · a2 a0)
    have u8 := (c284 h u5 · a3 a2 a0)
    have u9 := (c160 h u7 · a5 a4)
    have u10 := (c285 h u8 · a1 a5 a4)
    have u11 := (c286 h · u10)
    have u12 := (c163 h · u11)
    have u13 := yes (c164 h u9 · u11)
    have u14 := (c159 h · u12 a4)
    have u15 := (c68 h · u13)
    have u16 := yes (c162 h u13 · u9)
    have u17 := (c153 h · u14 u6)
    have u18 := yes (c131 h · u15)
    have u19 := (c157 h · u16 u14)
    have u20 := (c119 h u3 · u17)
    exact c125 h u20 u18 u19

theorem c379 : E m 1 6 7 → ¬ E m 2 5 6 → E m 1 4 5 → E m 0 4 6 → ¬ E m 0 4 7 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c23 h a3 ·)
    have u1 := yes (c86 h · u0)
    have u2 := (c42 h a2 ·)
    have u3 := yes (c87 h u1 · u2)
    have u4 := yes (c88 h u3 · a1)
    have u5 := yes (c89 h u4 ·)
    have u6 := (c374 h u5 ·)
    have u7 := (c335 h u5 ·)
    have u8 := yes (c271 h u5 ·)
    have u9 := yes (c250 h u5 ·)
    have u10 := yes (c324 h a3 ·)
    have u11 := yes (c327 h a2 · u10)
    have u12 := (c252 h a3 ·)
    have u13 := (c256 h a2 · u12)
    have u14 := (c39 h a2 ·)
    have u15 := yes (c366 h a3 ·)
    have u16 := yes (c325 h a3 ·)
    have u17 := (c253 h a3 ·)
    have u18 := (c24 h a3 ·)
    have u19 := (c44 h · a0)
    have u20 := yes (c328 h a0 · u16)
    have u21 := (c261 h u17 · u19 u14 u2)
    have u22 := (c333 h · u7 u11 u20)
    have u23 := (c264 h · u8 u13 u21)
    have u24 := yes (c334 h u11 u7 a1 u22 ·)
    have u25 := yes (c249 h · u9 u23 a1)
    have u26 := yes (c268 h u21 u8 · u23 a1)
    have u27 := (c67 h u24 ·)
    have u28 := yes (c243 h a0 u25 ·)
    have u29 := (c64 h u26 ·)
    have u30 := (c372 h · u6 u29 u27)
    have u31 := yes (c239 h u28 a4 · u18)
    have u32 := (c369 h a0 u30 u15 ·)
    exact c368 h u31 u32

theorem c380 : ¬ E m 2 5 6 → E m 1 4 5 → E m 0 4 6 → ¬ E m 0 4 5 → ¬ E m 0 4 7 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c23 h a2 ·)
    have u1 := yes (c86 h · u0)
    have u2 := (c42 h a1 ·)
    have u3 := yes (c87 h u1 · u2)
    have u4 := yes (c324 h a2 ·)
    have u5 := yes (c327 h a1 · u4)
    have u6 := (c43 h a1 ·)
    have u7 := (c40 h a1 ·)
    have u8 := (c12 h · a2)
    have u9 := (c8 h · a2)
    have u10 := (c186 h · u9 u8)
    have u11 := yes (c166 h a2 ·)
    have u12 := (c24 h a2 ·)
    have u13 := yes (c88 h u3 · a0)
    have u14 := yes (c89 h u13 ·)
    have u15 := (c77 h · u14)
    have u16 := (c79 h · u14)
    have u17 := (c80 h · u14)
    have u18 := (c181 h u14 ·)
    have u19 := yes (c250 h u14 ·)
    have u20 := (c335 h u14 ·)
    have u21 := yes (c194 h · u15 u16 u17)
    have u22 := (c331 h · u20 u5)
    have u23 := (c379 h · a0 a1 a2 a4)
    have u24 := yes (c173 h u11 · u23)
    have u25 := yes (c178 h u24 u18 ·)
    have u26 := (c66 h · u25)
    have u27 := yes (c247 h u25 u19 ·)
    have u28 := yes (c334 h u5 u20 a0 u26 ·)
    have u29 := yes (c245 h · u27 u7 u6 u23)
    have u30 := (c60 h · u28)
    have u31 := (c62 h · u28)
    have u32 := yes (c239 h u29 a4 · u12)
    have u33 := yes (c192 h · u21 u30 u31 u22)
    have u34 := (c18 h · u32)
    have u35 := (c19 h · u32)
    have u36 := yes (c189 h a1 u33 u10 ·)
    exact c187 h u36 u34 u35 a3

theorem c381 : W m 272 3 6 → ¬ E m 3 5 6 → E m 2 5 6 → W m 336 2 5 → E m 0 4 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c207 h a4 ·)
    have u1 := yes (c166 h a4 ·)
    have u2 := yes (c183 h a0 ·)
    have u3 := (c81 h · u2)
    have u4 := (c182 h u2 a0 ·)
    have u5 := (c232 h · a1 u3)
    have u6 := (c179 h · u4)
    have u7 := (c225 h a2 u5 a3 ·)
    have u8 := (c171 h · u6 u1)
    exact c222 h u0 u7 u8

theorem c382 : E m 2 3 4 → ¬ W m 494 2 4 → ¬ W m 492 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c123 h a0 · a2)
    have u1 := (c199 h a0 · a1)
    have u2 := yes (c131 h u0 ·)
    exact c200 h u2 u1

theorem c383 : E m 1 4 5 → E m 0 4 6 → ¬ E m 0 4 5 → ¬ E m 0 4 7 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c12 h · a1)
    have u1 := (c3 h · a1)
    have u2 := (c8 h · a1)
    have u3 := (c195 h · u1 u2 u0)
    have u4 := (c116 h · u2 u0)
    have u5 := yes (c324 h a1 ·)
    have u6 := (c303 h a1 ·)
    have u7 := (c253 h a1 ·)
    have u8 := (c252 h a1 ·)
    have u9 := yes (c206 h a1 ·)
    have u10 := yes (c166 h a1 ·)
    have u11 := (c27 h · a0)
    have u12 := (c31 h · a0)
    have u13 := (c35 h · a0)
    have u14 := (c39 h a0 ·)
    have u15 := (c42 h a0 ·)
    have u16 := (c256 h a0 · u8)
    have u17 := yes (c215 h a0 · u9)
    have u18 := (c306 h a0 · u6)
    have u19 := yes (c327 h a0 · u5)
    have u20 := (c121 h u4 · u12 u13)
    have u21 := (c197 h u3 · u11 u12 u13)
    have u22 := yes (c380 h · a0 a1 a2 a3)
    have u23 := yes (c332 h u22 · u19)
    have u24 := (c336 h · u23)
    have u25 := (c381 h · u24 u22 u17 a1)
    have u26 := (c177 h u22 u25 ·)
    have u27 := yes (c173 h u10 u26 ·)
    have u28 := (c44 h · u27)
    have u29 := (c261 h u7 · u28 u14 u15)
    have u30 := (c265 h u22 · u29)
    have u31 := (c382 h · u21 u20)
    have u32 := (c266 h u16 · u31)
    have u33 := (c313 h u18 · u31)
    have u34 := (c270 h · u32 u30)
    have u35 := yes (c317 h u33 ·)
    have u36 := yes (c272 h u30 · u34)
    exact c69 h u35 u36

theorem c384 : ¬ E m 1 3 4 → ¬ E m 2 3 4 → W m 464 2 4 → ¬ E m 1 4 5 → W m 416 1 5 → ¬ W m 492 1 4 → W m 80 1 4 → ¬ W m 440 1 4 → ¬ W m 424 1 6 → ¬ W m 424 1 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c260 h a9 · a0)
    have u1 := (c309 h a7 · a0)
    have u2 := (c313 h u1 · a1)
    have u3 := (c314 h · u2)
    have u4 := yes (c317 h u2 ·)
    have u5 := (c85 h · u3)
    have u6 := (c69 h u4 ·)
    have u7 := yes (c129 h u4 ·)
    have u8 := yes (c84 h a2 u5 ·)
    have u9 := yes (c272 h · u6 u3)
    have u10 := (c51 h · u8)
    have u11 := (c63 h u8 ·)
    have u12 := yes (c263 h u8 u9 u0 ·)
    have u13 := yes (c127 h · u7 u10 a1)
    have u14 := (c259 h · u12 a8)
    have u15 := yes (c121 h a5 u13 · a0)
    have u16 := yes (c87 h a4 · u14)
    have u17 := (c32 h u15 ·)
    have u18 := (c33 h u15 ·)
    have u19 := (c34 h u15 ·)
    have u20 := yes (c88 h u16 · u11)
    have u21 := yes (c329 h a6 · a3 u17 u18 u19)
    have u22 := yes (c89 h u20 ·)
    have u23 := yes (c330 h u8 · u21)
    exact c335 h u22 u23

theorem c385 : E m 3 3 4 → W m 80 2 4 → W m 336 2 4 → W m 464 2 4 → W m 416 1 5 → W m 272 1 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c72 h a0 ·)
    have u1 := (c73 h a0 ·)
    have u2 := (c85 h · u0)
    have u3 := yes (c84 h a3 u2 ·)
    have u4 := (c59 h u3 ·)
    have u5 := (c63 h u3 ·)
    have u6 := yes (c223 h u3 · a2)
    have u7 := yes (c330 h u3 · a1)
    have u8 := (c335 h · u7)
    have u9 := (c89 h · u8)
    have u10 := yes (c233 h · u1 u8)
    have u11 := yes (c232 h u6 u8 ·)
    have u12 := (c88 h · u9 u5)
    have u13 := yes (c228 h · u10 u4 u5)
    have u14 := (c81 h u11 ·)
    have u15 := (c231 h u11 u6 ·)
    have u16 := yes (c87 h a4 u12 ·)
    have u17 := (c183 h · u14)
    have u18 := (c226 h · u15 u13)
    have u19 := yes (c170 h u16 · a5)
    exact c178 h u19 u17 u18

theorem c386 : W m 336 3 5 → W m 336 2 6 → W m 272 2 6 → ¬ E m 3 5 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c232 h a0 a3 ·)
    have u1 := (c81 h u0 ·)
    have u2 := (c231 h u0 a0 ·)
    have u3 := (c183 h · u1)
    have u4 := (c226 h · u2 a1)
    exact c178 h a2 u3 u4

theorem c387 : ¬ E m 3 5 6 → ¬ E m 2 5 6 → ¬ E m 3 3 4 → W m 336 2 4 → E m 1 3 4 → ¬ E m 2 3 4 → W m 464 2 4 → W m 416 1 5 → ¬ W m 484 1 4 → ¬ W m 482 1 4 → W m 336 1 6 → W m 272 1 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    have u0 := (c89 h · a0)
    have u1 := (c88 h · u0 a1)
    have u2 := yes (c87 h a7 u1 ·)
    have u3 := yes (c170 h u2 · a11)
    have u4 := yes (c220 h u2 · a10)
    have u5 := (c386 h · u4 u3 a0)
    have u6 := (c223 h · u5 a3)
    have u7 := yes (c84 h a6 · u6)
    have u8 := yes (c85 h u7 ·)
    have u9 := (c70 h · u8)
    have u10 := (c71 h · u8)
    have u11 := (c229 h u8 ·)
    have u12 := yes (c205 h · u9 u10 a2)
    have u13 := yes (c164 h · u10 a2)
    have u14 := (c224 h · u11 a3 u4)
    have u15 := yes (c227 h a3 u11 u6 u14 ·)
    have u16 := (c49 h · u15)
    have u17 := (c53 h · u15)
    have u18 := yes (c204 h · u12 u16 u17 a5)
    have u19 := yes (c160 h · u13 u17 a5)
    have u20 := yes (c203 h a4 u18 · a9)
    have u21 := yes (c154 h a4 u19 · a8)
    have u22 := (c201 h · u20)
    exact c151 h u21 u22

theorem c388 : E m 3 5 6 → W m 80 2 4 → W m 464 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c80 h · a0)
    have u1 := (c335 h a0 ·)
    have u2 := (c85 h · u0)
    have u3 := (c330 h · u1 a1)
    exact c84 h a2 u2 u3

theorem c389 : ¬ E m 2 3 4 → W m 464 2 4 → ¬ E m 1 4 5 → W m 416 1 5 → ¬ W m 484 1 4 → ¬ W m 492 1 4 → ¬ W m 482 1 4 → W m 80 1 4 → ¬ W m 440 1 4 → ¬ W m 424 1 6 → ¬ W m 424 1 4 → W m 336 1 6 → W m 336 1 4 → W m 272 1 6 → W m 468 1 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
    have u0 := yes (c384 h · a0 a1 a2 a3 a5 a7 a8 a9 a10)
    have u1 := (c36 h u0 ·)
    have u2 := (c37 h u0 ·)
    have u3 := (c38 h u0 ·)
    have u4 := yes (c221 h a12 · a2 u1 u2)
    have u5 := yes (c329 h a7 · a2 u1 u2 u3)
    have u6 := (c385 h · u5 u4 a1 a3 a13)
    have u7 := (c388 h · u5 a1)
    have u8 := yes (c387 h u7 · u6 u4 u0 a0 a1 a3 a4 a6 a11 a13)
    have u9 := (c61 h · u8)
    have u10 := (c63 h · u8)
    have u11 := (c65 h · u8)
    have u12 := yes (c84 h a1 · u10)
    have u13 := yes (c85 h u12 ·)
    have u14 := (c71 h · u13)
    have u15 := (c78 h · u13)
    have u16 := (c229 h u13 ·)
    have u17 := yes (c164 h · u14 u6)
    have u18 := (c282 h · u6 u15)
    have u19 := yes (c227 h u4 u16 u10 u11 ·)
    have u20 := (c279 h · u18 a0 u9)
    have u21 := (c53 h · u19)
    have u22 := (c277 h u0 u20 · a14)
    have u23 := yes (c160 h · u17 u21 a0)
    have u24 := (c273 h · u22)
    have u25 := yes (c154 h u0 u23 · a4)
    exact c151 h u25 u24

theorem c390 : E m 0 4 6 → ¬ E m 0 4 5 → ¬ E m 0 4 7 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c276 h · a1)
    have u1 := yes (c82 h · a1)
    have u2 := (c3 h · a0)
    have u3 := (c8 h · a0)
    have u4 := (c12 h · a0)
    have u5 := (c23 h a0 ·)
    have u6 := yes (c166 h a0 ·)
    have u7 := yes (c206 h a0 ·)
    have u8 := yes (c207 h a0 ·)
    have u9 := (c252 h a0 ·)
    have u10 := (c253 h a0 ·)
    have u11 := (c303 h a0 ·)
    have u12 := yes (c324 h a0 ·)
    have u13 := (c202 h · u2 u3 u4)
    have u14 := (c116 h · u3 u4)
    have u15 := (c152 h · u3 u4)
    have u16 := (c195 h · u2 u3 u4)
    have u17 := yes (c86 h · u5)
    have u18 := (c383 h · a0 a1 a2)
    have u19 := yes (c83 h u1 · u18)
    have u20 := yes (c389 h · u19 u18 u17 u15 u14 u13 u12 u11 u10 u9 u8 u7 u6 u0)
    have u21 := (c55 h u20 ·)
    have u22 := (c56 h u20 ·)
    have u23 := (c57 h u20 ·)
    have u24 := yes (c84 h u19 · u21)
    have u25 := yes (c85 h u24 ·)
    have u26 := (c229 h u25 ·)
    have u27 := (c227 h · u26 u21 u22 u23)
    have u28 := (c216 h · u27 u7 u8)
    have u29 := yes (c221 h u7 u27 u18 u28 ·)
    have u30 := (c29 h · u29)
    have u31 := (c33 h · u29)
    have u32 := (c37 h · u29)
    have u33 := (c197 h u16 · u30 u31 u32)
    have u34 := (c121 h u14 · u31 u32)
    exact c382 h u20 u33 u34

theorem c391 : ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ W m 336 2 4 → ¬ E m 2 4 5 → W m 336 1 4 → W m 400 1 4 → W m 464 1 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c83 h a6 · a0)
    have u1 := yes (c137 h a5 · a0 a1)
    have u2 := yes (c221 h a4 a2 a0 a1 ·)
    have u3 := yes (c84 h u0 · a3)
    have u4 := (c29 h · u2)
    have u5 := (c33 h · u2)
    have u6 := (c37 h · u2)
    have u7 := yes (c85 h u3 ·)
    have u8 := (c145 h u7 ·)
    have u9 := yes (c143 h u1 u8 a3 ·)
    have u10 := (c48 h · u9)
    have u11 := (c52 h · u9)
    have u12 := (c56 h · u9)
    exact c378 h u6 u10 u5 u4 u12 u11

theorem c392 : E m 3 4 5 → E m 1 4 5 → ¬ E m 1 4 6 → W m 336 1 6 → ¬ E m 0 5 6 → ¬ E m 0 4 5 → ¬ E m 0 4 7 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c390 h · a5 a6)
    have u1 := yes (c167 h · a5 u0 a6)
    have u2 := yes (c168 h a1 · u1)
    have u3 := yes (c134 h · a5 u0)
    have u4 := yes (c136 h a1 · u3)
    have u5 := yes (c210 h · a5 u0 a6)
    have u6 := yes (c215 h a1 · u5)
    have u7 := (c42 h a1 ·)
    have u8 := (c35 h · a1)
    have u9 := (c31 h · a1)
    have u10 := (c27 h · a1)
    have u11 := (c72 h · a0)
    have u12 := (c146 h a0 ·)
    have u13 := (c230 h a0 ·)
    have u14 := yes (c315 h a0 ·)
    have u15 := (c93 h · u11)
    have u16 := yes (c144 h u4 u12 ·)
    have u17 := (c225 h u16 u13 u6 ·)
    have u18 := yes (c176 h u16 · u2)
    have u19 := yes (c312 h u16 u14 ·)
    have u20 := yes (c222 h a3 u17 ·)
    have u21 := yes (c183 h u18 ·)
    have u22 := (c44 h · u20)
    have u23 := (c346 h u21 ·)
    have u24 := yes (c310 h · u19 u22 a2 u7)
    have u25 := (c343 h u16 u23 ·)
    have u26 := yes (c305 h u24 · u0 a4)
    have u27 := (c339 h a1 u25 ·)
    have u28 := (c1 h · u26)
    have u29 := yes (c338 h u27 a5 u0 a6 ·)
    have u30 := yes (c90 h · u28)
    have u31 := (c5 h · u29)
    have u32 := (c10 h · u29)
    have u33 := yes (c91 h u30 · u8)
    have u34 := (c116 h · u32 u28)
    have u35 := (c195 h · u31 u32 u28)
    have u36 := yes (c92 h u33 u15 ·)
    have u37 := (c121 h u34 · u9 u8)
    have u38 := (c197 h u35 · u10 u9 u8)
    exact c382 h u36 u38 u37

theorem c393 : W m 336 1 6 → ¬ W m 336 2 4 → ¬ E m 0 5 6 → ¬ E m 2 4 5 → ¬ E m 0 4 5 → ¬ E m 0 4 7 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c390 h · a4 a5)
    have u1 := (c98 h · u0 a2)
    have u2 := yes (c86 h · a2)
    have u3 := yes (c210 h · a4 u0 a5)
    have u4 := yes (c134 h · a4 u0)
    have u5 := yes (c82 h · a4)
    have u6 := (c216 h · a1 u3 a0)
    have u7 := yes (c391 h · u6 a1 a3 u3 u4 u5)
    have u8 := (c27 h · u7)
    have u9 := (c31 h · u7)
    have u10 := (c35 h · u7)
    have u11 := (c42 h u7 ·)
    have u12 := (c103 h u1 · u6 u11)
    have u13 := yes (c87 h u2 · u11)
    have u14 := (c392 h · u7 u6 a0 a2 a4 a5)
    have u15 := yes (c112 h · u14)
    have u16 := (c105 h · u15 u12)
    have u17 := yes (c88 h u13 · u16)
    have u18 := yes (c89 h u17 ·)
    have u19 := yes (c110 h u18 ·)
    have u20 := yes (c108 h u12 u19 · u16)
    have u21 := (c48 h · u20)
    have u22 := (c52 h · u20)
    have u23 := (c56 h · u20)
    exact c378 h u10 u21 u9 u8 u23 u22

theorem c394 : E m 2 4 6 → E m 1 4 5 → False :=
  by
    intro a0 a1
    have u0 := (c35 h · a1)
    have u1 := (c31 h · a1)
    have u2 := (c27 h · a1)
    have u3 := (c48 h · a0)
    have u4 := (c52 h · a0)
    have u5 := (c56 h · a0)
    exact c378 h u0 u3 u1 u2 u5 u4

theorem c395 : ¬ E m 2 5 6 → ¬ E m 2 4 6 → W m 416 2 5 → ¬ W m 432 2 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c88 h a2 · a0)
    have u1 := (c108 h a3 · a1 a0)
    have u2 := yes (c89 h u0 ·)
    exact c110 h u2 u1

theorem c396 : E m 1 4 5 → W m 304 1 5 → ¬ W m 432 1 6 → W m 416 1 5 → ¬ E m 2 4 5 → W m 304 1 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c27 h · a0)
    have u1 := (c31 h · a0)
    have u2 := (c35 h · a0)
    have u3 := (c39 h a0 ·)
    have u4 := (c42 h a0 ·)
    have u5 := yes (c291 h a0 · a5 a1)
    have u6 := (c103 h a2 · u3 u4)
    have u7 := yes (c87 h a3 · u4)
    have u8 := (c394 h · a0)
    have u9 := yes (c395 h · u8 u7 u6)
    have u10 := (c105 h u9 · u6)
    have u11 := yes (c112 h u10 ·)
    have u12 := (c297 h u11 ·)
    have u13 := yes (c296 h u5 u12 a4 u8 ·)
    have u14 := (c49 h · u13)
    have u15 := (c53 h · u13)
    have u16 := yes (c378 h u2 u14 u1 u0 · u15)
    exact c57 h u16 u13

theorem c397 : ¬ W m 336 2 4 → ¬ E m 0 5 6 → ¬ E m 2 4 5 → ¬ E m 0 4 5 → ¬ E m 0 4 7 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c390 h · a3 a4)
    have u1 := (c98 h · u0 a1)
    have u2 := yes (c86 h · a1)
    have u3 := yes (c210 h · a3 u0 a4)
    have u4 := yes (c289 h · a3 u0 a4)
    have u5 := yes (c82 h · a3)
    have u6 := (c393 h · a0 a1 a2 a3 a4)
    have u7 := yes (c212 h u6 ·)
    have u8 := (c22 h · u7)
    have u9 := (c26 h · u7)
    have u10 := yes (c209 h u7 ·)
    have u11 := yes (c360 h u7 ·)
    have u12 := (c305 h · u8 u0 a1)
    have u13 := yes (c290 h · a1 u9)
    have u14 := (c219 h · a0 u3 u10)
    have u15 := (c396 h · u13 u1 u2 a2 u4)
    have u16 := yes (c83 h u5 · u15)
    have u17 := yes (c221 h u3 a0 u15 · u14)
    have u18 := yes (c84 h u16 · a2)
    have u19 := (c28 h · u17)
    have u20 := (c32 h · u17)
    have u21 := (c36 h · u17)
    have u22 := (c308 h u17 · u12)
    have u23 := yes (c85 h u18 ·)
    have u24 := yes (c314 h u23 ·)
    have u25 := (c365 h u23 ·)
    have u26 := yes (c313 h u22 u24 ·)
    have u27 := (c311 h · u24 u22)
    have u28 := (c57 h u26 ·)
    have u29 := (c58 h u26 ·)
    have u30 := (c364 h · u25 a2 u27 u28 u29)
    have u31 := (c362 h u17 u30 · u11)
    have u32 := yes (c361 h u31 a3 u0 a4 ·)
    have u33 := (c5 h · u32)
    have u34 := (c10 h · u32)
    have u35 := (c14 h · u32)
    have u36 := (c116 h · u34 u35)
    have u37 := (c195 h · u33 u34 u35)
    have u38 := (c121 h u36 · u20 u21)
    have u39 := (c197 h u37 · u19 u20 u21)
    exact c382 h u26 u39 u38

theorem c398 : ¬ E m 2 4 6 → ¬ W m 336 3 4 → ¬ W m 400 3 4 → ¬ E m 1 4 5 → W m 336 2 4 → ¬ E m 2 4 5 → W m 400 1 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c143 h · a2 a5 a0)
    have u1 := yes (c227 h a4 a1 a5 a0 ·)
    have u2 := yes (c137 h a6 u0 a3 ·)
    have u3 := (c49 h · u1)
    have u4 := (c53 h · u1)
    have u5 := (c57 h · u1)
    have u6 := (c28 h · u2)
    have u7 := (c32 h · u2)
    have u8 := (c36 h · u2)
    exact c378 h u8 u3 u7 u6 u5 u4

theorem c399 : ¬ E m 0 5 6 → ¬ E m 2 4 5 → ¬ E m 0 4 5 → ¬ E m 0 4 7 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c390 h · a2 a3)
    have u1 := yes (c210 h · a2 u0 a3)
    have u2 := yes (c289 h · a2 u0 a3)
    have u3 := yes (c134 h · a2 u0)
    have u4 := (c211 h · a2)
    have u5 := yes (c82 h · a2)
    have u6 := yes (c86 h · a0)
    have u7 := yes (c397 h · a0 a1 a2 a3)
    have u8 := (c214 h · u7 u4)
    have u9 := yes (c83 h u5 · u8)
    have u10 := yes (c84 h u9 · a1)
    have u11 := yes (c85 h u10 ·)
    have u12 := (c80 h u11 ·)
    have u13 := (c145 h u11 ·)
    have u14 := (c229 h u11 ·)
    have u15 := (c297 h u11 ·)
    have u16 := (c89 h · u12)
    have u17 := yes (c398 h · u14 u13 u8 u7 a1 u3)
    have u18 := (c48 h · u17)
    have u19 := (c52 h · u17)
    have u20 := (c56 h · u17)
    have u21 := (c65 h u17 ·)
    have u22 := (c224 h u17 u14 u7 ·)
    have u23 := (c88 h · u16 u21)
    have u24 := (c217 h · u22 u1)
    have u25 := yes (c87 h u6 u23 ·)
    have u26 := (c220 h u25 u22 ·)
    have u27 := yes (c212 h u26 ·)
    have u28 := (c26 h · u27)
    have u29 := yes (c290 h · a0 u28)
    have u30 := yes (c292 h u25 · u29)
    have u31 := (c295 h u17 u15 · u30)
    have u32 := yes (c293 h u2 u31 u8 u24 ·)
    have u33 := (c29 h · u32)
    have u34 := (c33 h · u32)
    have u35 := (c37 h · u32)
    exact c378 h u35 u18 u34 u33 u20 u19

theorem c400 : ¬ E m 1 3 4 → ¬ W m 16 2 4 → ¬ E m 1 4 7 → ¬ E m 1 4 6 → ¬ W m 488 2 3 → W m 484 2 4 → ¬ E m 1 4 5 → ¬ E m 0 4 5 → ¬ E m 0 4 7 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c390 h · a7 a8)
    have u1 := (c91 h · a4 a0)
    have u2 := yes (c90 h u1 ·)
    have u3 := (c14 h u2 ·)
    have u4 := (c149 h u2 ·)
    have u5 := yes (c338 h · a7 u0 a8 u3)
    have u6 := yes (c156 h u4 a5 · a0)
    have u7 := yes (c341 h u5 a1 a6 a3 a2 ·)
    exact c34 h u6 u7

theorem c401 : ¬ E m 1 4 6 → E m 2 4 6 → ¬ E m 1 4 5 → ¬ E m 2 4 5 → ¬ E m 0 4 5 → ¬ E m 0 4 7 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c82 h · a4)
    have u1 := yes (c83 h u0 · a2)
    have u2 := yes (c84 h u1 · a3)
    have u3 := yes (c85 h u2 ·)
    have u4 := (c72 h · u3)
    have u5 := (c93 h · u4)
    have u6 := (c56 h · a1)
    have u7 := (c92 h · u5 u6)
    have u8 := (c71 h · u3)
    have u9 := yes (c164 h · u8 u4)
    have u10 := (c52 h · a1)
    have u11 := yes (c160 h · u9 u10 u6)
    have u12 := (c70 h · u3)
    have u13 := yes (c205 h · u12 u8 u4)
    have u14 := (c48 h · a1)
    have u15 := yes (c204 h · u13 u14 u10 u6)
    have u16 := yes (c399 h · a3 a4 a5)
    have u17 := (c25 h u16 ·)
    have u18 := (c21 h u16 ·)
    have u19 := (c213 h · a5 u18 u17)
    have u20 := (c390 h · a4 a5)
    have u21 := yes (c210 h · a4 u20 a5)
    have u22 := yes (c167 h · a4 u20 a5)
    have u23 := yes (c134 h · a4 u20)
    have u24 := yes (c391 h a2 a0 · a3 u21 u23 u0)
    have u25 := (c218 h · u24 u19)
    have u26 := yes (c172 h u22 · a2 a0 u25)
    have u27 := yes (c175 h a1 · u26)
    have u28 := yes (c183 h u27 ·)
    have u29 := (c346 h u28 ·)
    have u30 := (c342 h a1 u29 ·)
    have u31 := yes (c400 h · u30 u25 a0 u7 u11 a2 a4 a5)
    have u32 := (c38 h u31 ·)
    have u33 := (c341 h · u30 a2 a0 u25 u32)
    have u34 := yes (c338 h u33 a4 u20 a5 ·)
    have u35 := (c5 h · u34)
    have u36 := (c10 h · u34)
    have u37 := (c14 h · u34)
    have u38 := (c202 h · u35 u36 u37)
    have u39 := (c152 h · u36 u37)
    have u40 := yes (c203 h u31 u15 · u38)
    have u41 := yes (c154 h u31 u11 · u39)
    have u42 := (c201 h · u40)
    exact c151 h u41 u42

theorem c402 : E m 2 4 6 → ¬ E m 1 4 5 → ¬ E m 2 4 5 → ¬ E m 0 4 5 → ¬ E m 0 4 7 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c48 h · a0)
    have u1 := (c52 h · a0)
    have u2 := (c56 h · a0)
    have u3 := yes (c401 h · a0 a1 a2 a3 a4)
    have u4 := (c28 h · u3)
    have u5 := (c32 h · u3)
    have u6 := (c36 h · u3)
    exact c378 h u6 u0 u5 u4 u2 u1

theorem c403 : ¬ E m 1 4 5 → ¬ E m 2 4 5 → ¬ E m 0 4 5 → ¬ E m 0 4 7 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c399 h · a1 a2 a3)
    have u1 := yes (c208 h u0 ·)
    have u2 := (c390 h · a2 a3)
    have u3 := yes (c210 h · a2 u2 a3)
    have u4 := yes (c134 h · a2 u2)
    have u5 := yes (c82 h · a2)
    have u6 := yes (c83 h u5 · a0)
    have u7 := yes (c84 h u6 · a1)
    have u8 := yes (c85 h u7 ·)
    have u9 := (c145 h u8 ·)
    have u10 := (c229 h u8 ·)
    have u11 := (c402 h · a0 a1 a2 a3)
    have u12 := (c143 h · u9 a1 u11)
    have u13 := (c398 h u11 u10 u9 a0 · a1 u4)
    have u14 := yes (c137 h u4 u12 a0 ·)
    exact c216 h u14 u13 u3 u1

theorem c404 : E m 3 4 5 → ¬ E m 2 4 5 → ¬ E m 0 4 5 → ¬ E m 0 4 7 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c399 h · a1 a2 a3)
    have u1 := (c304 h u0 ·)
    have u2 := yes (c403 h · a1 a2 a3)
    have u3 := (c307 h u2 · u1)
    have u4 := (c390 h · a2 a3)
    have u5 := yes (c167 h · a2 u4 a3)
    have u6 := yes (c168 h u2 · u5)
    have u7 := yes (c134 h · a2 u4)
    have u8 := yes (c136 h u2 · u7)
    have u9 := (c35 h · u2)
    have u10 := (c31 h · u2)
    have u11 := (c27 h · u2)
    have u12 := (c146 h a0 ·)
    have u13 := yes (c314 h a0 ·)
    have u14 := yes (c144 h u8 u12 ·)
    have u15 := yes (c313 h u3 u13 ·)
    have u16 := yes (c176 h u14 · u6)
    have u17 := yes (c183 h u16 ·)
    have u18 := (c346 h u17 ·)
    have u19 := (c343 h u14 u18 ·)
    have u20 := (c339 h u2 u19 ·)
    have u21 := yes (c338 h u20 a2 u4 a3 ·)
    have u22 := (c5 h · u21)
    have u23 := (c10 h · u21)
    have u24 := (c14 h · u21)
    have u25 := (c116 h · u23 u24)
    have u26 := (c195 h · u22 u23 u24)
    have u27 := (c121 h u25 · u10 u9)
    have u28 := (c197 h u26 · u11 u10 u9)
    exact c382 h u15 u28 u27

theorem c405 : ¬ W m 424 3 5 → ¬ W m 424 3 3 → ¬ E m 3 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c272 h a0 · a2)
    exact c269 h u0 a1 a0

theorem c406 : E m 2 3 4 → ¬ E m 3 4 5 → E m 1 4 5 → ¬ W m 424 1 5 → ¬ E m 0 2 5 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c193 h · a1)
    have u1 := (c257 h a2 · a3)
    have u2 := (c41 h · a2)
    have u3 := (c35 h · a2)
    have u4 := (c31 h · a2)
    have u5 := (c45 h · a0)
    have u6 := (c46 h a0 ·)
    have u7 := (c50 h · a0)
    have u8 := (c262 h a0 · u1)
    have u9 := (c191 h a0 u0 ·)
    have u10 := (c190 h · u9 u3 u2)
    have u11 := (c184 h · u10)
    have u12 := yes (c405 h · u8 a1)
    have u13 := yes (c267 h · u12 u6 a5)
    have u14 := yes (c258 h a2 u13 · a3)
    have u15 := yes (c255 h u14 ·)
    have u16 := (c6 h · u15)
    have u17 := yes (c114 h u15 ·)
    have u18 := yes (c185 h · u11 u16 a4)
    have u19 := yes (c115 h · u11 u16)
    have u20 := yes (c150 h · u11 u16)
    have u21 := yes (c120 h u17 ·)
    have u22 := (c188 h · u9 u18)
    have u23 := yes (c118 h u19 · u22 u4)
    have u24 := yes (c155 h u20 · u22 u4)
    have u25 := yes (c126 h u21 ·)
    have u26 := yes (c124 h u23 · u5 u7)
    have u27 := yes (c158 h u24 · u5 u7)
    have u28 := (c128 h · u26 u25)
    have u29 := yes (c130 h u26 · u28)
    exact c161 h u29 u27

theorem c407 : ¬ E m 2 4 5 → ¬ E m 0 4 5 → ¬ E m 0 4 7 → False :=
  by
    intro a0 a1 a2
    have u0 := (c390 h · a1 a2)
    have u1 := yes (c237 h · a1 u0 a2)
    have u2 := yes (c399 h · a0 a1 a2)
    have u3 := (c17 h · u2)
    have u4 := yes (c236 h u2 ·)
    have u5 := (c254 h u2 ·)
    have u6 := (c304 h u2 ·)
    have u7 := yes (c403 h · a0 a1 a2)
    have u8 := (c27 h · u7)
    have u9 := (c31 h · u7)
    have u10 := (c35 h · u7)
    have u11 := yes (c240 h u7 · u1 u4)
    have u12 := (c394 h · u7)
    have u13 := (c307 h u7 · u6)
    have u14 := (c404 h · a0 a1 a2)
    have u15 := (c406 h · u14 u7 u5 u3 a0)
    have u16 := (c313 h u13 · u15)
    have u17 := (c316 h · u16)
    have u18 := yes (c317 h u16 ·)
    have u19 := (c74 h u18 ·)
    have u20 := (c251 h · u14 u17 u19)
    have u21 := yes (c248 h u11 u20 a0 u12 ·)
    have u22 := (c49 h · u21)
    have u23 := (c53 h · u21)
    exact c378 h u10 u22 u9 u8 u15 u23

theorem c408 : E m 1 4 5 → E m 2 4 5 → False :=
  by
    intro a0 a1
    have u0 := (c55 h · a1)
    have u1 := (c51 h · a1)
    have u2 := (c47 h · a1)
    have u3 := (c27 h · a0)
    have u4 := (c31 h · a0)
    have u5 := (c35 h · a0)
    exact c378 h u5 u2 u4 u3 u0 u1

theorem c409 : ¬ E m 1 2 4 → ¬ E m 1 3 4 → ¬ E m 0 4 5 → ¬ E m 0 4 7 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c82 h · a2)
    have u1 := yes (c407 h · a2 a3)
    have u2 := (c408 h · u1)
    have u3 := yes (c83 h u0 · u2)
    have u4 := (c55 h · u1)
    have u5 := (c51 h · u1)
    have u6 := (c47 h · u1)
    have u7 := (c390 h · a2 a3)
    have u8 := yes (c134 h · a2 u7)
    have u9 := yes (c378 h a1 u6 a0 · u4 u5)
    have u10 := (c376 h · a1 a0 u4 u5)
    have u11 := (c28 h u9 ·)
    have u12 := (c29 h u9 ·)
    have u13 := (c30 h u9 ·)
    have u14 := yes (c326 h · a2 u7 a3 u10)
    have u15 := yes (c137 h u8 · u2 u11)
    have u16 := yes (c329 h u14 · u2 u11 u12 u13)
    have u17 := yes (c141 h u1 · u15)
    have u18 := (c388 h · u16 u3)
    exact c147 h u17 u18

theorem c410 : E m 1 2 4 → E m 2 4 5 → W m 272 1 4 → W m 400 1 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c408 h · a1)
    have u1 := (c32 h a0 ·)
    have u2 := (c33 h a0 ·)
    have u3 := yes (c137 h a3 · u0 u1)
    have u4 := yes (c172 h a2 · u0 u1 u2)
    have u5 := yes (c141 h a1 · u3)
    have u6 := yes (c174 h a1 · u4)
    have u7 := yes (c147 h u5 ·)
    exact c180 h u7 u6

theorem c411 : ¬ E m 0 4 5 → ¬ E m 0 4 7 → False :=
  by
    intro a0 a1
    have u0 := (c390 h · a0 a1)
    have u1 := yes (c134 h · a0 u0)
    have u2 := yes (c167 h · a0 u0 a1)
    have u3 := yes (c407 h · a0 a1)
    have u4 := (c408 h · u3)
    have u5 := (c410 h · u3 u2 u1)
    have u6 := yes (c409 h u5 · a0 a1)
    have u7 := (c36 h u6 ·)
    have u8 := (c37 h u6 ·)
    have u9 := yes (c137 h u1 · u4 u7)
    have u10 := yes (c172 h u2 · u4 u7 u8)
    have u11 := yes (c141 h u3 · u9)
    have u12 := yes (c174 h u3 · u10)
    have u13 := yes (c147 h u11 ·)
    exact c180 h u13 u12

theorem c412 : E m 1 3 4 → E m 2 4 5 → E m 0 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c408 h · a1)
    have u1 := (c63 h a1 ·)
    have u2 := (c20 h a2 ·)
    have u3 := yes (c86 h · u2)
    have u4 := yes (c337 h a2 ·)
    have u5 := yes (c318 h a2 ·)
    have u6 := yes (c287 h a2 ·)
    have u7 := (c36 h a0 ·)
    have u8 := (c37 h a0 ·)
    have u9 := (c38 h a0 ·)
    have u10 := yes (c293 h u6 · u0 u7 u8)
    have u11 := yes (c319 h u5 · u0 u7 u8 u9)
    have u12 := yes (c294 h a1 · u10)
    have u13 := yes (c320 h a1 · u11)
    have u14 := (c322 h · u13)
    have u15 := (c89 h · u14)
    have u16 := (c147 h · u14)
    have u17 := yes (c298 h u12 u14 ·)
    have u18 := (c88 h · u15 u1)
    have u19 := (c144 h · u16 u1)
    have u20 := (c81 h u17 ·)
    have u21 := (c345 h u17 ·)
    have u22 := yes (c87 h u3 u18 ·)
    have u23 := yes (c375 h a2 u19 ·)
    have u24 := (c183 h · u20)
    have u25 := yes (c340 h u22 · u4)
    have u26 := yes (c178 h u23 u24 ·)
    exact c344 h u26 u21 u25

theorem c413 : E m 2 4 5 → E m 0 4 5 → False :=
  by
    intro a0 a1
    have u0 := (c11 h · a1)
    have u1 := yes (c90 h · u0)
    have u2 := (c7 h · a1)
    have u3 := (c116 h · u2 u0)
    have u4 := yes (c348 h a1 ·)
    have u5 := yes (c347 h a1 ·)
    have u6 := yes (c235 h a1 ·)
    have u7 := yes (c234 h a1 ·)
    have u8 := yes (c95 h a1 ·)
    have u9 := yes (c94 h a1 ·)
    have u10 := (c51 h · a0)
    have u11 := (c55 h · a0)
    have u12 := (c408 h · a0)
    have u13 := (c412 h · a0 a1)
    have u14 := yes (c91 h u1 · u13)
    have u15 := yes (c92 h u14 · u11)
    have u16 := yes (c93 h u15 ·)
    have u17 := (c72 h u16 ·)
    have u18 := (c73 h u16 ·)
    have u19 := (c74 h u16 ·)
    have u20 := (c75 h u16 ·)
    have u21 := yes (c129 h u16 ·)
    have u22 := (c111 h · u17 u18)
    have u23 := (c251 h · u17 u18 u19)
    have u24 := (c358 h · u17 u18 u19 u20)
    have u25 := yes (c127 h · u21 u10 u11)
    have u26 := yes (c121 h u3 u25 · u13)
    have u27 := (c32 h u26 ·)
    have u28 := (c33 h u26 ·)
    have u29 := (c34 h u26 ·)
    have u30 := yes (c101 h u9 · u12 u27)
    have u31 := yes (c244 h u7 · u12 u27 u28)
    have u32 := yes (c355 h u5 · u12 u27 u28 u29)
    have u33 := (c104 h a0 u22 u30 ·)
    have u34 := (c246 h a0 u23 u31 ·)
    have u35 := (c356 h a0 u24 u32 ·)
    have u36 := yes (c102 h u8 u33 ·)
    have u37 := (c242 h u36 u34 u6 ·)
    have u38 := (c354 h u36 u35 u4 ·)
    have u39 := yes (c238 h u37 ·)
    exact c351 h u39 u38

theorem c414 : E m 1 5 6 → W m 304 2 4 → W m 488 2 3 → E m 0 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c413 h · a3)
    have u1 := (c15 h a3 ·)
    have u2 := (c20 h a3 ·)
    have u3 := (c98 h · u1 u2)
    have u4 := yes (c288 h a3 ·)
    have u5 := (c100 h a0 · u3)
    have u6 := yes (c292 h a0 · u4)
    have u7 := (c107 h u5 · u0)
    have u8 := yes (c112 h u7 ·)
    have u9 := (c72 h · u8)
    have u10 := (c297 h u8 ·)
    have u11 := (c93 h · u9)
    have u12 := (c295 h · u10 a1 u6)
    have u13 := yes (c92 h a2 u11 ·)
    have u14 := yes (c296 h a1 u10 u0 u12 ·)
    exact c57 h u13 u14

theorem c415 : E m 2 3 4 → W m 416 2 5 → ¬ W m 432 2 6 → W m 304 2 4 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c56 h a0 ·)
    have u1 := (c57 h a0 ·)
    have u2 := yes (c395 h · u0 a1 a2)
    have u3 := yes (c296 h a3 · a4 u0 u1)
    have u4 := (c105 h u2 · a2)
    have u5 := (c297 h · u3)
    exact c112 h u4 u5

theorem c416 : ¬ E m 1 4 7 → ¬ E m 1 4 6 → ¬ E m 1 3 4 → E m 0 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c287 h a3 ·)
    have u1 := (c15 h a3 ·)
    have u2 := (c20 h a3 ·)
    have u3 := (c98 h · u1 u2)
    have u4 := yes (c86 h · u2)
    have u5 := yes (c288 h a3 ·)
    have u6 := (c413 h · a3)
    have u7 := (c396 h · u5 u3 u4 u6 u0)
    have u8 := yes (c94 h a3 ·)
    have u9 := yes (c101 h u8 · u7 a1)
    have u10 := (c11 h · a3)
    have u11 := yes (c90 h · u10)
    have u12 := yes (c91 h u11 · a2)
    have u13 := (c7 h · a3)
    have u14 := (c116 h · u13 u10)
    have u15 := yes (c318 h a3 ·)
    have u16 := yes (c133 h a3 ·)
    have u17 := yes (c293 h u0 · u7 a1 a0)
    have u18 := (c414 h · u17 u12 a3)
    have u19 := yes (c139 h u16 · u18)
    have u20 := (c103 h u3 · a1 u18)
    have u21 := yes (c87 h u4 · u18)
    have u22 := (c415 h · u21 u20 u17 u6)
    have u23 := yes (c92 h u12 · u22)
    have u24 := yes (c93 h u23 ·)
    have u25 := (c72 h u24 ·)
    have u26 := (c73 h u24 ·)
    have u27 := yes (c129 h u24 ·)
    have u28 := yes (c112 h · u25)
    have u29 := (c111 h · u25 u26)
    have u30 := (c105 h · u28 u20)
    have u31 := yes (c106 h u9 u29 u6 ·)
    have u32 := yes (c144 h u19 · u30)
    have u33 := (c52 h · u31)
    have u34 := yes (c147 h u32 ·)
    have u35 := yes (c127 h · u27 u33 u22)
    have u36 := (c323 h u34 ·)
    have u37 := yes (c121 h u14 u35 · a2)
    have u38 := (c321 h u31 u36 ·)
    have u39 := (c34 h u37 ·)
    exact c319 h u15 u38 u7 a1 a0 u39

theorem c417 : ¬ E m 1 4 6 → ¬ E m 1 3 4 → E m 0 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c11 h · a2)
    have u1 := yes (c90 h · u0)
    have u2 := yes (c91 h u1 · a1)
    have u3 := yes (c287 h a2 ·)
    have u4 := (c15 h a2 ·)
    have u5 := (c20 h a2 ·)
    have u6 := (c98 h · u4 u5)
    have u7 := yes (c86 h · u5)
    have u8 := yes (c288 h a2 ·)
    have u9 := (c413 h · a2)
    have u10 := (c396 h · u8 u6 u7 u9 u3)
    have u11 := (c2 h · a2)
    have u12 := (c7 h · a2)
    have u13 := (c195 h · u11 u12 u0)
    have u14 := (c116 h · u12 u0)
    have u15 := yes (c94 h a2 ·)
    have u16 := yes (c101 h u15 · u10 a0)
    have u17 := yes (c416 h · a0 a1 a2)
    have u18 := (c29 h · u17)
    have u19 := (c33 h · u17)
    have u20 := (c121 h u14 · u19 a1)
    have u21 := (c197 h u13 · u18 u19 a1)
    have u22 := (c382 h · u21 u20)
    have u23 := yes (c92 h u2 · u22)
    have u24 := yes (c93 h u23 ·)
    have u25 := (c72 h u24 ·)
    have u26 := (c73 h u24 ·)
    have u27 := yes (c129 h u24 ·)
    have u28 := (c111 h · u25 u26)
    have u29 := yes (c127 h u20 u27 · u22)
    have u30 := yes (c106 h u16 u28 u9 ·)
    exact c52 h u29 u30

theorem c418 : ¬ E m 1 3 4 → E m 0 4 5 → False :=
  by
    intro a0 a1
    have u0 := (c413 h · a1)
    have u1 := (c11 h · a1)
    have u2 := yes (c90 h · u1)
    have u3 := (c2 h · a1)
    have u4 := (c7 h · a1)
    have u5 := (c195 h · u3 u4 u1)
    have u6 := (c116 h · u4 u1)
    have u7 := yes (c347 h a1 ·)
    have u8 := yes (c234 h a1 ·)
    have u9 := yes (c91 h u2 · a0)
    have u10 := yes (c417 h · a0 a1)
    have u11 := (c28 h · u10)
    have u12 := (c32 h · u10)
    have u13 := (c121 h u6 · u12 a0)
    have u14 := (c197 h u5 · u11 u12 a0)
    have u15 := (c382 h · u14 u13)
    have u16 := yes (c92 h u9 · u15)
    have u17 := yes (c93 h u16 ·)
    have u18 := (c72 h u17 ·)
    have u19 := (c73 h u17 ·)
    have u20 := (c74 h u17 ·)
    have u21 := (c75 h u17 ·)
    have u22 := yes (c129 h u17 ·)
    have u23 := (c251 h · u18 u19 u20)
    have u24 := (c358 h · u18 u19 u20 u21)
    have u25 := yes (c127 h u13 u22 · u15)
    have u26 := (c52 h u25 ·)
    have u27 := (c53 h u25 ·)
    have u28 := (c54 h u25 ·)
    have u29 := (c248 h · u23 u0 u26 u27)
    have u30 := (c357 h · u24 u0 u26 u27 u28)
    have u31 := (c241 h u10 u29 u8 ·)
    have u32 := (c353 h u10 u30 u7 ·)
    have u33 := yes (c238 h u31 ·)
    exact c351 h u33 u32

theorem c419 : W m 432 3 5 → E m 0 4 5 → False :=
  by
    intro a0 a1
    have u0 := yes (c418 h · a1)
    have u1 := (c36 h u0 ·)
    have u2 := yes (c287 h a1 ·)
    have u3 := (c15 h a1 ·)
    have u4 := (c20 h a1 ·)
    have u5 := (c98 h · u3 u4)
    have u6 := yes (c86 h · u4)
    have u7 := yes (c288 h a1 ·)
    have u8 := (c413 h · a1)
    have u9 := (c396 h · u7 u5 u6 u8 u2)
    have u10 := yes (c318 h a1 ·)
    have u11 := (c37 h u0 ·)
    have u12 := (c38 h u0 ·)
    have u13 := yes (c319 h u10 · u9 u1 u11 u12)
    have u14 := yes (c133 h a1 ·)
    have u15 := yes (c107 h · a0 u8)
    have u16 := (c100 h · u15 u5)
    have u17 := yes (c139 h u14 · u16)
    have u18 := (c103 h u5 · u1 u16)
    have u19 := yes (c87 h u6 · u16)
    have u20 := (c105 h · a0 u18)
    have u21 := yes (c144 h u17 · u20)
    have u22 := yes (c395 h u20 · u19 u18)
    have u23 := yes (c147 h u21 ·)
    have u24 := yes (c321 h u22 · u13)
    exact c323 h u23 u24

theorem c420 : E m 2 4 6 → E m 0 4 5 → False :=
  by
    intro a0 a1
    have u0 := (c419 h · a1)
    have u1 := (c109 h · u0)
    have u2 := yes (c112 h u0 ·)
    have u3 := (c76 h u2 ·)
    have u4 := yes (c148 h · u3 u1)
    have u5 := (c297 h u2 ·)
    have u6 := yes (c287 h a1 ·)
    have u7 := yes (c418 h · a1)
    have u8 := (c36 h u7 ·)
    have u9 := (c15 h a1 ·)
    have u10 := (c20 h a1 ·)
    have u11 := (c98 h · u9 u10)
    have u12 := yes (c86 h · u10)
    have u13 := yes (c288 h a1 ·)
    have u14 := (c413 h · a1)
    have u15 := (c396 h · u13 u11 u12 u14 u6)
    have u16 := (c37 h u7 ·)
    have u17 := yes (c293 h u6 · u15 u8 u16)
    have u18 := (c132 h a1 ·)
    have u19 := (c138 h u18 ·)
    have u20 := (c135 h · u9 u10)
    have u21 := yes (c142 h a0 u4 u19 ·)
    have u22 := (c295 h a0 u5 u17 ·)
    have u23 := yes (c140 h u20 u21 u8 ·)
    exact c292 h u23 u22 u13

theorem c421 : ¬ E m 2 3 4 → E m 0 4 5 → False :=
  by
    intro a0 a1
    have u0 := (c413 h · a1)
    have u1 := (c419 h · a1)
    have u2 := yes (c112 h u1 ·)
    have u3 := (c297 h u2 ·)
    have u4 := yes (c287 h a1 ·)
    have u5 := yes (c418 h · a1)
    have u6 := (c36 h u5 ·)
    have u7 := (c15 h a1 ·)
    have u8 := (c20 h a1 ·)
    have u9 := (c98 h · u7 u8)
    have u10 := yes (c86 h · u8)
    have u11 := yes (c288 h a1 ·)
    have u12 := (c396 h · u11 u9 u10 u0 u4)
    have u13 := (c37 h u5 ·)
    have u14 := yes (c293 h u4 · u12 u6 u13)
    have u15 := (c420 h · a1)
    have u16 := yes (c296 h u14 u3 u0 u15 ·)
    have u17 := (c53 h · u16)
    have u18 := (c49 h · u16)
    have u19 := (c72 h · u2)
    have u20 := (c71 h · u2)
    have u21 := (c70 h · u2)
    have u22 := yes (c205 h · u21 u20 u19)
    have u23 := yes (c281 h u2 ·)
    have u24 := (c7 h · a1)
    have u25 := (c11 h · a1)
    have u26 := (c2 h · a1)
    have u27 := (c202 h · u26 u24 u25)
    have u28 := (c274 h a1 ·)
    have u29 := yes (c280 h · u23 u17 a0)
    have u30 := yes (c204 h · u22 u18 u17 a0)
    have u31 := yes (c278 h u5 u29 · u28)
    have u32 := yes (c203 h u5 u30 · u27)
    have u33 := yes (c275 h u31 ·)
    exact c201 h u33 u32

theorem c422 : E m 0 4 5 → False :=
  by
    intro a0
    have u0 := (c15 h a0 ·)
    have u1 := (c20 h a0 ·)
    have u2 := yes (c287 h a0 ·)
    have u3 := yes (c288 h a0 ·)
    have u4 := yes (c86 h · u1)
    have u5 := (c98 h · u0 u1)
    have u6 := (c413 h · a0)
    have u7 := (c396 h · u3 u5 u4 u6 u2)
    have u8 := yes (c418 h · a0)
    have u9 := (c36 h u8 ·)
    have u10 := (c37 h u8 ·)
    have u11 := yes (c293 h u2 · u7 u9 u10)
    have u12 := (c419 h · a0)
    have u13 := yes (c112 h u12 ·)
    have u14 := (c297 h u13 ·)
    have u15 := (c420 h · a0)
    have u16 := yes (c296 h u11 u14 u6 u15 ·)
    have u17 := yes (c421 h · a0)
    exact c57 h u17 u16

theorem c423 : ¬ W m 464 1 4 → False :=
  by
    intro a0
    have u0 := (c422 h ·)
    exact c82 h a0 u0

theorem c424 : ¬ E m 0 4 7 → False :=
  by
    intro a0
    have u0 := (c422 h ·)
    exact c411 h u0 a0

theorem c425 : E m 0 1 4 → False :=
  by
    intro a0
    have u0 := yes (c424 h ·)
    exact c4 h a0 u0

theorem c426 : E m 0 2 4 → False :=
  by
    intro a0
    have u0 := yes (c424 h ·)
    exact c9 h a0 u0

theorem c427 : E m 0 3 4 → False :=
  by
    intro a0
    have u0 := yes (c424 h ·)
    exact c13 h a0 u0

theorem c428 : E m 0 4 6 → False :=
  by
    intro a0
    have u0 := yes (c424 h ·)
    exact c16 h a0 u0

theorem c429 : ¬ W m 240 1 4 → False :=
  by
    intro a0
    have u0 := yes (c424 h ·)
    exact c349 h u0 a0

theorem c430 : ¬ W m 208 1 4 → False :=
  by
    intro a0
    have u0 := yes (c424 h ·)
    exact c359 h u0 a0

theorem c431 : ¬ W m 144 1 4 → False :=
  by
    intro a0
    have u0 := yes (c424 h ·)
    exact c367 h u0 a0

theorem c432 : W m 482 1 4 → False :=
  by
    intro a0
    have u0 := (c425 h ·)
    have u1 := (c427 h ·)
    have u2 := (c426 h ·)
    exact c202 h a0 u0 u2 u1

theorem c433 : W m 492 1 4 → False :=
  by
    intro a0
    have u0 := (c426 h ·)
    have u1 := (c427 h ·)
    exact c116 h a0 u0 u1

theorem c434 : W m 484 1 4 → False :=
  by
    intro a0
    have u0 := (c426 h ·)
    have u1 := (c427 h ·)
    exact c152 h a0 u0 u1

theorem c435 : W m 494 1 4 → False :=
  by
    intro a0
    have u0 := (c426 h ·)
    have u1 := (c425 h ·)
    have u2 := (c427 h ·)
    exact c195 h a0 u1 u0 u2

theorem c436 : ¬ W m 488 1 3 → False :=
  by
    intro a0
    have u0 := (c427 h ·)
    exact c90 h a0 u0

theorem c437 : ¬ W m 432 1 4 → False :=
  by
    intro a0
    have u0 := (c428 h ·)
    have u1 := (c422 h ·)
    exact c96 h a0 u1 u0

theorem c438 : ¬ W m 400 1 4 → False :=
  by
    intro a0
    have u0 := (c428 h ·)
    have u1 := (c422 h ·)
    exact c134 h a0 u1 u0

theorem c439 : E m 1 3 4 → E m 2 3 4 → False :=
  by
    intro a0 a1
    have u0 := (c433 h ·)
    have u1 := (c435 h ·)
    have u2 := (c117 h a0 · u0)
    have u3 := (c196 h a0 · u1)
    have u4 := (c122 h a1 · u2)
    have u5 := (c198 h a1 · u3)
    have u6 := yes (c131 h u4 ·)
    exact c200 h u6 u5

theorem c440 : E m 1 1 4 → E m 2 3 4 → False :=
  by
    intro a0 a1
    have u0 := yes (c423 h ·)
    have u1 := yes (c430 h ·)
    have u2 := (c58 h a1 ·)
    have u3 := (c57 h a1 ·)
    have u4 := (c56 h a1 ·)
    have u5 := (c55 h a1 ·)
    have u6 := (c27 h a0 ·)
    have u7 := (c28 h a0 ·)
    have u8 := (c29 h a0 ·)
    have u9 := (c30 h a0 ·)
    have u10 := yes (c83 h u0 · u6)
    have u11 := yes (c363 h u1 · u6 u7 u8 u9)
    have u12 := yes (c84 h u10 · u5)
    have u13 := yes (c364 h u11 · u5 u4 u3 u2)
    have u14 := yes (c85 h u12 ·)
    exact c365 h u14 u13

theorem c441 : E m 1 2 4 → E m 2 3 4 → False :=
  by
    intro a0 a1
    have u0 := yes (c423 h ·)
    have u1 := yes (c430 h ·)
    have u2 := (c58 h a1 ·)
    have u3 := (c57 h a1 ·)
    have u4 := (c56 h a1 ·)
    have u5 := (c55 h a1 ·)
    have u6 := (c31 h a0 ·)
    have u7 := (c32 h a0 ·)
    have u8 := (c33 h a0 ·)
    have u9 := (c34 h a0 ·)
    have u10 := yes (c83 h u0 · u6)
    have u11 := yes (c363 h u1 · u6 u7 u8 u9)
    have u12 := yes (c84 h u10 · u5)
    have u13 := yes (c364 h u11 · u5 u4 u3 u2)
    have u14 := yes (c85 h u12 ·)
    exact c365 h u14 u13

theorem c442 : E m 2 3 4 → False :=
  by
    intro a0
    have u0 := (c433 h ·)
    have u1 := (c435 h ·)
    have u2 := (c439 h · a0)
    have u3 := (c440 h · a0)
    have u4 := (c441 h · a0)
    have u5 := (c121 h u0 · u4 u2)
    have u6 := (c197 h u1 · u3 u4 u2)
    exact c382 h a0 u6 u5

theorem c443 : ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 1 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c436 h ·)
    have u1 := yes (c423 h ·)
    have u2 := yes (c437 h ·)
    have u3 := (c433 h ·)
    have u4 := (c442 h ·)
    have u5 := yes (c429 h ·)
    have u6 := yes (c91 h u0 · a2)
    have u7 := yes (c92 h u6 · u4)
    have u8 := yes (c93 h u7 ·)
    have u9 := (c74 h u8 ·)
    have u10 := (c72 h u8 ·)
    have u11 := (c73 h u8 ·)
    have u12 := (c75 h u8 ·)
    have u13 := (c358 h · u10 u11 u9 u12)
    have u14 := (c111 h · u10 u11)
    have u15 := (c85 h · u10)
    have u16 := yes (c129 h u8 ·)
    have u17 := (c84 h · u15 a0)
    have u18 := (c106 h · u14 a0 a1)
    have u19 := yes (c83 h u1 u17 ·)
    have u20 := (c31 h · u19)
    have u21 := (c99 h u19 u18 u2 ·)
    have u22 := (c121 h u3 · u20 a2)
    have u23 := yes (c97 h u21 ·)
    have u24 := yes (c127 h u22 u16 · u4)
    have u25 := yes (c350 h u23 ·)
    have u26 := (c53 h u24 ·)
    have u27 := (c54 h u24 ·)
    have u28 := yes (c352 h u19 · u5 u25)
    exact c357 h u28 u13 a0 a1 u26 u27

theorem c444 : E m 2 4 5 → ¬ E m 1 4 6 → ¬ E m 1 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c436 h ·)
    have u1 := (c442 h ·)
    have u2 := yes (c438 h ·)
    have u3 := (c433 h ·)
    have u4 := yes (c431 h ·)
    have u5 := yes (c91 h u0 · a2)
    have u6 := yes (c92 h u5 · u1)
    have u7 := yes (c93 h u6 ·)
    have u8 := yes (c129 h u7 ·)
    have u9 := (c51 h · a0)
    have u10 := (c408 h · a0)
    have u11 := yes (c127 h · u8 u9 u1)
    have u12 := yes (c137 h u2 · u10 a1)
    have u13 := yes (c121 h u3 u11 · a2)
    have u14 := yes (c141 h a0 · u12)
    have u15 := (c33 h u13 ·)
    have u16 := (c34 h u13 ·)
    have u17 := yes (c147 h u14 ·)
    have u18 := yes (c370 h u4 · u10 a1 u15 u16)
    have u19 := (c373 h u17 ·)
    exact c371 h a0 u19 u18

theorem c445 : ¬ E m 2 4 5 → ¬ E m 1 3 4 → False :=
  by
    intro a0 a1
    have u0 := yes (c436 h ·)
    have u1 := (c442 h ·)
    have u2 := yes (c423 h ·)
    have u3 := yes (c91 h u0 · a1)
    have u4 := yes (c92 h u3 · u1)
    have u5 := yes (c93 h u4 ·)
    have u6 := (c72 h u5 ·)
    have u7 := (c85 h · u6)
    have u8 := (c84 h · u7 a0)
    have u9 := yes (c443 h a0 · a1)
    have u10 := yes (c83 h u2 u8 ·)
    exact c394 h u9 u10

theorem c446 : ¬ E m 1 3 4 → False :=
  by
    intro a0
    have u0 := yes (c436 h ·)
    have u1 := (c442 h ·)
    have u2 := (c433 h ·)
    have u3 := yes (c91 h u0 · a0)
    have u4 := yes (c92 h u3 · u1)
    have u5 := yes (c93 h u4 ·)
    have u6 := yes (c129 h u5 ·)
    have u7 := yes (c445 h · a0)
    have u8 := (c51 h · u7)
    have u9 := yes (c444 h u7 · a0)
    have u10 := yes (c127 h · u6 u8 u1)
    have u11 := (c32 h · u9)
    exact c121 h u2 u10 u11 a0

theorem c447 : E m 1 4 5 → False :=
  by
    intro a0
    have u0 := yes (c446 h ·)
    exact c35 h u0 a0

theorem c448 : E m 1 4 6 → False :=
  by
    intro a0
    have u0 := yes (c446 h ·)
    exact c36 h u0 a0

theorem c449 : E m 1 4 7 → False :=
  by
    intro a0
    have u0 := yes (c446 h ·)
    exact c37 h u0 a0

theorem c450 : E m 1 4 8 → False :=
  by
    intro a0
    have u0 := yes (c446 h ·)
    exact c38 h u0 a0

theorem c451 : ¬ W m 464 2 4 → False :=
  by
    intro a0
    have u0 := (c447 h ·)
    have u1 := yes (c423 h ·)
    exact c83 h u1 a0 u0

theorem c452 : ¬ W m 400 2 4 → False :=
  by
    intro a0
    have u0 := (c447 h ·)
    have u1 := yes (c438 h ·)
    have u2 := (c448 h ·)
    exact c137 h u1 a0 u0 u2

theorem c453 : ¬ W m 144 2 4 → False :=
  by
    intro a0
    have u0 := (c450 h ·)
    have u1 := (c449 h ·)
    have u2 := yes (c431 h ·)
    have u3 := (c448 h ·)
    have u4 := (c447 h ·)
    exact c370 h u2 a0 u4 u3 u1 u0

theorem c454 : E m 2 4 5 → False :=
  by
    intro a0
    have u0 := yes (c452 h ·)
    have u1 := yes (c453 h ·)
    have u2 := yes (c141 h a0 · u0)
    have u3 := yes (c371 h a0 · u1)
    have u4 := yes (c147 h u2 ·)
    exact c373 h u4 u3

theorem c455 : ¬ W m 464 3 4 → False :=
  by
    intro a0
    have u0 := (c454 h ·)
    have u1 := yes (c451 h ·)
    exact c84 h u1 a0 u0

theorem c456 : ¬ E m 3 4 5 → False :=
  by
    intro a0
    have u0 := yes (c455 h ·)
    exact c85 h u0 a0

theorem c457 : W m 400 3 4 → False :=
  by
    intro a0
    have u0 := yes (c456 h ·)
    exact c145 h u0 a0

theorem c458 : E m 3 1 4 → False :=
  by
    intro a0
    have u0 := yes (c456 h ·)
    exact c70 h a0 u0

theorem c459 : E m 3 2 4 → False :=
  by
    intro a0
    have u0 := yes (c456 h ·)
    exact c71 h a0 u0

theorem c460 : E m 3 3 4 → False :=
  by
    intro a0
    have u0 := yes (c456 h ·)
    exact c72 h a0 u0

theorem c461 : ¬ E m 2 4 6 → False :=
  by
    intro a0
    have u0 := (c457 h ·)
    have u1 := yes (c452 h ·)
    have u2 := (c454 h ·)
    exact c143 h u1 u0 u2 a0

theorem c462 : ¬ W m 482 3 4 → False :=
  by
    intro a0
    have u0 := (c458 h ·)
    have u1 := (c459 h ·)
    have u2 := (c460 h ·)
    exact c205 h a0 u0 u1 u2

theorem c463 : ¬ W m 484 3 4 → False :=
  by
    intro a0
    have u0 := (c459 h ·)
    have u1 := (c460 h ·)
    exact c164 h a0 u0 u1

theorem c464 : E m 2 1 4 → False :=
  by
    intro a0
    have u0 := yes (c461 h ·)
    exact c48 h a0 u0

theorem c465 : E m 2 2 4 → False :=
  by
    intro a0
    have u0 := yes (c461 h ·)
    exact c52 h a0 u0

theorem c466 : ¬ W m 482 2 4 → False :=
  by
    intro a0
    have u0 := yes (c462 h ·)
    have u1 := (c464 h ·)
    have u2 := (c465 h ·)
    have u3 := (c442 h ·)
    exact c204 h a0 u0 u1 u2 u3

theorem c467 : ¬ W m 484 2 4 → False :=
  by
    intro a0
    have u0 := yes (c463 h ·)
    have u1 := (c465 h ·)
    have u2 := (c442 h ·)
    exact c160 h a0 u0 u1 u2

theorem c468 : ¬ W m 482 1 3 → False :=
  by
    intro a0
    have u0 := yes (c466 h ·)
    have u1 := yes (c446 h ·)
    have u2 := (c432 h ·)
    exact c203 h u1 u0 a0 u2

theorem c469 : ¬ W m 484 1 3 → False :=
  by
    intro a0
    have u0 := yes (c467 h ·)
    have u1 := yes (c446 h ·)
    have u2 := (c434 h ·)
    exact c154 h u1 u0 a0 u2

theorem c470 : E m 0 2 3 → False :=
  by
    intro a0
    have u0 := yes (c468 h ·)
    exact c201 h a0 u0

theorem c471 : False :=
  by
    have u0 := yes (c469 h ·)
    have u1 := (c470 h ·)
    exact c151 h u0 u1

end DepthNineCase34

theorem Bounds.d9_prefix_34 : Bounds.d9_prefix_34.Statement := fun _ => DepthNineCase34.c471
