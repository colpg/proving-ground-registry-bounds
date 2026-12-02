import Bounds.DepthNineStatements
open NinePrefix
namespace DepthNineCase22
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

private theorem finalYes {m : Layers} (h : (CompletesAt 22) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 22 x = r) (hi : i < 9) (one : outputOne x i) : W m r 4 i := by
  subst r
  exact (h x hx i hi).mpr one

private theorem finalNo {m : Layers} (h : (CompletesAt 22) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 22 x = r) (hi : i < 9) (zero : ¬ outputOne x i) : ¬ W m r 4 i := by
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
private theorem f0 (h : (CompletesAt 22) m) : ¬ W m 416 4 5 :=
  finalNo h (x := 11) (by decide) (by decide) (by decide) (by decide)

private theorem f1 (h : (CompletesAt 22) m) : ¬ W m 386 4 5 :=
  finalNo h (x := 131) (by decide) (by decide) (by decide) (by decide)

private theorem f2 (h : (CompletesAt 22) m) : W m 386 4 6 :=
  finalYes h (x := 131) (by decide) (by decide) (by decide) (by decide)

private theorem f3 (h : (CompletesAt 22) m) : W m 436 4 4 :=
  finalYes h (x := 94) (by decide) (by decide) (by decide) (by decide)

private theorem f4 (h : (CompletesAt 22) m) : W m 470 4 3 :=
  finalYes h (x := 215) (by decide) (by decide) (by decide) (by decide)

private theorem f5 (h : (CompletesAt 22) m) : ¬ W m 176 4 5 :=
  finalNo h (x := 26) (by decide) (by decide) (by decide) (by decide)

private theorem f6 (h : (CompletesAt 22) m) : W m 427 4 3 :=
  finalYes h (x := 427) (by decide) (by decide) (by decide) (by decide)

private theorem f7 (h : (CompletesAt 22) m) : W m 308 4 5 :=
  finalYes h (x := 92) (by decide) (by decide) (by decide) (by decide)

private theorem f8 (h : (CompletesAt 22) m) : W m 451 4 4 :=
  finalYes h (x := 391) (by decide) (by decide) (by decide) (by decide)

private theorem f9 (h : (CompletesAt 22) m) : W m 451 4 5 :=
  finalYes h (x := 391) (by decide) (by decide) (by decide) (by decide)

private theorem f10 (h : (CompletesAt 22) m) : ¬ W m 16 4 6 :=
  finalNo h (x := 16) (by decide) (by decide) (by decide) (by decide)

private theorem f11 (h : (CompletesAt 22) m) : ¬ W m 16 4 7 :=
  finalNo h (x := 16) (by decide) (by decide) (by decide) (by decide)

private theorem f12 (h : (CompletesAt 22) m) : ¬ W m 304 4 5 :=
  finalNo h (x := 25) (by decide) (by decide) (by decide) (by decide)

private theorem f13 (h : (CompletesAt 22) m) : W m 304 4 6 :=
  finalYes h (x := 25) (by decide) (by decide) (by decide) (by decide)

private theorem f14 (h : (CompletesAt 22) m) : W m 435 4 3 :=
  finalYes h (x := 411) (by decide) (by decide) (by decide) (by decide)

private theorem f15 (h : (CompletesAt 22) m) : W m 435 4 4 :=
  finalYes h (x := 411) (by decide) (by decide) (by decide) (by decide)

private theorem f16 (h : (CompletesAt 22) m) : W m 406 4 4 :=
  finalYes h (x := 214) (by decide) (by decide) (by decide) (by decide)

private theorem f17 (h : (CompletesAt 22) m) : ¬ W m 272 4 6 :=
  finalNo h (x := 17) (by decide) (by decide) (by decide) (by decide)

private theorem f18 (h : (CompletesAt 22) m) : ¬ W m 424 4 4 :=
  finalNo h (x := 43) (by decide) (by decide) (by decide) (by decide)

private theorem f19 (h : (CompletesAt 22) m) : W m 424 4 5 :=
  finalYes h (x := 43) (by decide) (by decide) (by decide) (by decide)

private theorem f20 (h : (CompletesAt 22) m) : ¬ W m 144 4 6 :=
  finalNo h (x := 18) (by decide) (by decide) (by decide) (by decide)

private theorem f21 (h : (CompletesAt 22) m) : ¬ W m 320 4 6 :=
  finalNo h (x := 5) (by decide) (by decide) (by decide) (by decide)

private theorem f22 (h : (CompletesAt 22) m) : W m 440 4 4 :=
  finalYes h (x := 59) (by decide) (by decide) (by decide) (by decide)

private theorem f23 (h : (CompletesAt 22) m) : ¬ W m 288 4 6 :=
  finalNo h (x := 9) (by decide) (by decide) (by decide) (by decide)

private theorem f24 (h : (CompletesAt 22) m) : W m 186 4 4 :=
  finalYes h (x := 186) (by decide) (by decide) (by decide) (by decide)

private theorem f25 (h : (CompletesAt 22) m) : W m 342 4 4 :=
  finalYes h (x := 341) (by decide) (by decide) (by decide) (by decide)

private theorem f26 (h : (CompletesAt 22) m) : W m 374 4 3 :=
  finalYes h (x := 349) (by decide) (by decide) (by decide) (by decide)

private theorem f27 (h : (CompletesAt 22) m) : ¬ W m 368 4 4 :=
  finalNo h (x := 29) (by decide) (by decide) (by decide) (by decide)

private theorem f28 (h : (CompletesAt 22) m) : W m 368 4 5 :=
  finalYes h (x := 29) (by decide) (by decide) (by decide) (by decide)

private theorem f29 (h : (CompletesAt 22) m) : ¬ W m 464 4 4 :=
  finalNo h (x := 23) (by decide) (by decide) (by decide) (by decide)

private theorem f30 (h : (CompletesAt 22) m) : ¬ W m 336 4 5 :=
  finalNo h (x := 21) (by decide) (by decide) (by decide) (by decide)

private theorem f31 (h : (CompletesAt 22) m) : W m 443 4 2 :=
  finalYes h (x := 443) (by decide) (by decide) (by decide) (by decide)

private theorem f32 (h : (CompletesAt 22) m) : ¬ W m 352 4 5 :=
  finalNo h (x := 13) (by decide) (by decide) (by decide) (by decide)

private theorem f33 (h : (CompletesAt 22) m) : W m 352 4 6 :=
  finalYes h (x := 13) (by decide) (by decide) (by decide) (by decide)

private theorem f34 (h : (CompletesAt 22) m) : W m 483 4 3 :=
  finalYes h (x := 399) (by decide) (by decide) (by decide) (by decide)

private theorem f35 (h : (CompletesAt 22) m) : W m 446 4 2 :=
  finalYes h (x := 254) (by decide) (by decide) (by decide) (by decide)

private theorem f36 (h : (CompletesAt 22) m) : W m 419 4 4 :=
  finalYes h (x := 395) (by decide) (by decide) (by decide) (by decide)

private theorem f37 (h : (CompletesAt 22) m) : W m 419 4 5 :=
  finalYes h (x := 395) (by decide) (by decide) (by decide) (by decide)

private theorem f38 (h : (CompletesAt 22) m) : ¬ W m 340 4 4 :=
  finalNo h (x := 85) (by decide) (by decide) (by decide) (by decide)

private theorem f39 (h : (CompletesAt 22) m) : W m 467 4 3 :=
  finalYes h (x := 407) (by decide) (by decide) (by decide) (by decide)

private theorem f40 (h : (CompletesAt 22) m) : ¬ W m 468 4 3 :=
  finalNo h (x := 87) (by decide) (by decide) (by decide) (by decide)

private theorem f41 (h : (CompletesAt 22) m) : W m 444 4 3 :=
  finalYes h (x := 126) (by decide) (by decide) (by decide) (by decide)

private theorem f42 (h : (CompletesAt 22) m) : ¬ W m 258 4 6 :=
  finalNo h (x := 257) (by decide) (by decide) (by decide) (by decide)

private theorem f43 (h : (CompletesAt 22) m) : W m 442 4 3 :=
  finalYes h (x := 187) (by decide) (by decide) (by decide) (by decide)

private theorem f44 (h : (CompletesAt 22) m) : W m 471 4 2 :=
  finalYes h (x := 471) (by decide) (by decide) (by decide) (by decide)

private theorem f45 (h : (CompletesAt 22) m) : W m 450 4 5 :=
  finalYes h (x := 135) (by decide) (by decide) (by decide) (by decide)

private theorem f46 (h : (CompletesAt 22) m) : ¬ W m 48 4 6 :=
  finalNo h (x := 24) (by decide) (by decide) (by decide) (by decide)

private theorem f47 (h : (CompletesAt 22) m) : W m 354 4 5 :=
  finalYes h (x := 269) (by decide) (by decide) (by decide) (by decide)

private theorem f48 (h : (CompletesAt 22) m) : ¬ W m 400 4 5 :=
  finalNo h (x := 19) (by decide) (by decide) (by decide) (by decide)

private theorem f49 (h : (CompletesAt 22) m) : W m 400 4 6 :=
  finalYes h (x := 19) (by decide) (by decide) (by decide) (by decide)

private theorem f50 (h : (CompletesAt 22) m) : ¬ W m 432 4 4 :=
  finalNo h (x := 27) (by decide) (by decide) (by decide) (by decide)

private theorem f51 (h : (CompletesAt 22) m) : W m 432 4 5 :=
  finalYes h (x := 27) (by decide) (by decide) (by decide) (by decide)

private theorem f52 (h : (CompletesAt 22) m) : ¬ W m 168 4 5 :=
  finalNo h (x := 42) (by decide) (by decide) (by decide) (by decide)

private theorem f53 (h : (CompletesAt 22) m) : ¬ W m 488 4 3 :=
  finalNo h (x := 47) (by decide) (by decide) (by decide) (by decide)

private theorem b0 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 6) (a6 : ¬ E m t 5 6) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b1 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 6) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b2 {t : Nat} (lim : 1 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a1 : ¬ E m t 1 6) (a2 : ¬ E m t 2 6) (a3 : ¬ E m t 3 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h1 : m.partner t 6 ≠ 1 := fun v => a1 ((show E m t 6 1 from (edge m (by decide : 6 < 9)).mpr v))
  have h2 : m.partner t 6 ≠ 2 := fun v => a2 ((show E m t 6 2 from (edge m (by decide : 6 < 9)).mpr v))
  have h3 : m.partner t 6 ≠ 3 := fun v => a3 ((show E m t 6 3 from (edge m (by decide : 6 < 9)).mpr v))
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b3 {t : Nat} (lim : 2 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a2 : ¬ E m t 2 3) : False := by
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b4 {t : Nat} (lim : 2 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b5 {t : Nat} (lim : 2 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b6 {t : Nat} (lim : 1 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b7 {t : Nat} (lim : 1 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a1 : ¬ E m t 1 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h1 : m.partner t 5 ≠ 1 := fun v => a1 ((show E m t 5 1 from (edge m (by decide : 5 < 9)).mpr v))
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b8 {t : Nat} (lim : 1 ≤ m.partner t 1 ∧ m.partner t 1 < 1) : False := by
  omega

private theorem b9 {t : Nat} (lim : 1 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b10 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 8) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) (a8 : ¬ E m t 4 8) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  have h8 : m.partner t 4 ≠ 8 := fun v => a8 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b11 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 8) (a6 : ¬ E m t 5 6) (a7 : ¬ E m t 5 7) (a8 : ¬ E m t 5 8) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  have h7 : m.partner t 5 ≠ 7 := fun v => a7 ((edge m (by decide : 5 < 9)).mpr v)
  have h8 : m.partner t 5 ≠ 8 := fun v => a8 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b12 {t : Nat} (lim : 0 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a0 : ¬ E m t 0 6) (a1 : ¬ E m t 1 6) (a2 : ¬ E m t 2 6) (a3 : ¬ E m t 3 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h0 : m.partner t 6 ≠ 0 := fun v => a0 ((show E m t 6 0 from (edge m (by decide : 6 < 9)).mpr v))
  have h1 : m.partner t 6 ≠ 1 := fun v => a1 ((show E m t 6 1 from (edge m (by decide : 6 < 9)).mpr v))
  have h2 : m.partner t 6 ≠ 2 := fun v => a2 ((show E m t 6 2 from (edge m (by decide : 6 < 9)).mpr v))
  have h3 : m.partner t 6 ≠ 3 := fun v => a3 ((show E m t 6 3 from (edge m (by decide : 6 < 9)).mpr v))
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b13 {t : Nat} (lim : 0 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a0 : ¬ E m t 0 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h0 : m.partner t 4 ≠ 0 := fun v => a0 ((show E m t 4 0 from (edge m (by decide : 4 < 9)).mpr v))
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b14 {t : Nat} (lim : 0 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a0 : ¬ E m t 0 5) (a1 : ¬ E m t 1 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h0 : m.partner t 5 ≠ 0 := fun v => a0 ((show E m t 5 0 from (edge m (by decide : 5 < 9)).mpr v))
  have h1 : m.partner t 5 ≠ 1 := fun v => a1 ((show E m t 5 1 from (edge m (by decide : 5 < 9)).mpr v))
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b15 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 8) (a7 : ¬ E m t 6 7) (a8 : ¬ E m t 6 8) : False := by
  have h7 : m.partner t 6 ≠ 7 := fun v => a7 ((edge m (by decide : 6 < 9)).mpr v)
  have h8 : m.partner t 6 ≠ 8 := fun v => a8 ((edge m (by decide : 6 < 9)).mpr v)
  omega

private theorem b16 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 7) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b17 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 7) (a6 : ¬ E m t 5 6) (a7 : ¬ E m t 5 7) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  have h7 : m.partner t 5 ≠ 7 := fun v => a7 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b18 {t : Nat} (lim : 4 ≤ m.partner t 7 ∧ m.partner t 7 < 7) (a4 : ¬ E m t 4 7) (a5 : ¬ E m t 5 7) (a6 : ¬ E m t 6 7) : False := by
  have h4 : m.partner t 7 ≠ 4 := fun v => a4 ((show E m t 7 4 from (edge m (by decide : 7 < 9)).mpr v))
  have h5 : m.partner t 7 ≠ 5 := fun v => a5 ((show E m t 7 5 from (edge m (by decide : 7 < 9)).mpr v))
  have h6 : m.partner t 7 ≠ 6 := fun v => a6 ((show E m t 7 6 from (edge m (by decide : 7 < 9)).mpr v))
  omega

private theorem b19 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 7) (a7 : ¬ E m t 6 7) : False := by
  have h7 : m.partner t 6 ≠ 7 := fun v => a7 ((edge m (by decide : 6 < 9)).mpr v)
  omega

private theorem b20 {t : Nat} (lim : 4 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b21 {t : Nat} (lim : 7 < m.partner t 7 ∧ m.partner t 7 ≤ 7) : False := by
  omega

private theorem b22 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 6) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b23 {t : Nat} (lim : 3 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a3 : ¬ E m t 3 4) : False := by
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b24 {t : Nat} (lim : 3 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a3 : ¬ E m t 3 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h3 : m.partner t 6 ≠ 3 := fun v => a3 ((show E m t 6 3 from (edge m (by decide : 6 < 9)).mpr v))
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b25 {t : Nat} (lim : 3 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b26 {t : Nat} (lim : 7 < m.partner t 7 ∧ m.partner t 7 ≤ 8) (a8 : ¬ E m t 7 8) : False := by
  have h8 : m.partner t 7 ≠ 8 := fun v => a8 ((edge m (by decide : 7 < 9)).mpr v)
  omega

private theorem b27 {t : Nat} (lim : 4 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a4 : ¬ E m t 4 5) : False := by
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b28 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 5) (a5 : ¬ E m t 4 5) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b29 {t : Nat} (lim : 5 ≤ m.partner t 7 ∧ m.partner t 7 < 7) (a5 : ¬ E m t 5 7) (a6 : ¬ E m t 6 7) : False := by
  have h5 : m.partner t 7 ≠ 5 := fun v => a5 ((show E m t 7 5 from (edge m (by decide : 7 < 9)).mpr v))
  have h6 : m.partner t 7 ≠ 6 := fun v => a6 ((show E m t 7 6 from (edge m (by decide : 7 < 9)).mpr v))
  omega

private theorem b30 {t : Nat} (lim : 5 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a5 : ¬ E m t 5 6) : False := by
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b31 {t : Nat} (lim : 1 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a1 : ¬ E m t 1 2) : False := by
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b32 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 5) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b33 {t : Nat} (lim : 2 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a2 : ¬ E m t 2 6) (a3 : ¬ E m t 3 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h2 : m.partner t 6 ≠ 2 := fun v => a2 ((show E m t 6 2 from (edge m (by decide : 6 < 9)).mpr v))
  have h3 : m.partner t 6 ≠ 3 := fun v => a3 ((show E m t 6 3 from (edge m (by decide : 6 < 9)).mpr v))
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b34 {t : Nat} (lim : 1 ≤ m.partner t 7 ∧ m.partner t 7 < 7) (a1 : ¬ E m t 1 7) (a2 : ¬ E m t 2 7) (a3 : ¬ E m t 3 7) (a4 : ¬ E m t 4 7) (a5 : ¬ E m t 5 7) (a6 : ¬ E m t 6 7) : False := by
  have h1 : m.partner t 7 ≠ 1 := fun v => a1 ((show E m t 7 1 from (edge m (by decide : 7 < 9)).mpr v))
  have h2 : m.partner t 7 ≠ 2 := fun v => a2 ((show E m t 7 2 from (edge m (by decide : 7 < 9)).mpr v))
  have h3 : m.partner t 7 ≠ 3 := fun v => a3 ((show E m t 7 3 from (edge m (by decide : 7 < 9)).mpr v))
  have h4 : m.partner t 7 ≠ 4 := fun v => a4 ((show E m t 7 4 from (edge m (by decide : 7 < 9)).mpr v))
  have h5 : m.partner t 7 ≠ 5 := fun v => a5 ((show E m t 7 5 from (edge m (by decide : 7 < 9)).mpr v))
  have h6 : m.partner t 7 ≠ 6 := fun v => a6 ((show E m t 7 6 from (edge m (by decide : 7 < 9)).mpr v))
  omega

private theorem b35 {t : Nat} (lim : 4 ≤ m.partner t 4 ∧ m.partner t 4 < 4) : False := by
  omega

private theorem b36 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 4) (a4 : ¬ E m t 3 4) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b37 {t : Nat} (lim : 3 ≤ m.partner t 3 ∧ m.partner t 3 < 3) : False := by
  omega

variable (h : (CompletesAt 22) m)
include h

theorem c0 : E m 0 2 3 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 2 6 0 lt39 (by decide) a0 a1

theorem c1 : E m 0 3 4 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 4 5 0 lt39 (by decide) a0 a1

theorem c2 : E m 0 3 4 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 4 6 0 lt39 (by decide) a0 a1

theorem c3 : E m 0 3 4 → E m 0 3 7 → False :=
  fun a0 a1 => X 3 4 7 0 lt39 (by decide) a0 a1

theorem c4 : E m 0 0 4 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 0 8 0 lt49 (by decide) a0 a1

theorem c5 : E m 0 1 4 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 1 8 0 lt49 (by decide) a0 a1

theorem c6 : E m 0 2 4 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 2 8 0 lt49 (by decide) a0 a1

theorem c7 : E m 0 3 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 3 5 0 lt49 (by decide) a0 a1

theorem c8 : E m 0 3 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 3 6 0 lt49 (by decide) a0 a1

theorem c9 : E m 0 3 4 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 3 7 0 lt49 (by decide) a0 a1

theorem c10 : E m 0 3 4 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 3 8 0 lt49 (by decide) a0 a1

theorem c11 : E m 0 4 5 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 5 6 0 lt49 (by decide) a0 a1

theorem c12 : E m 0 4 5 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 5 7 0 lt49 (by decide) a0 a1

theorem c13 : E m 0 0 5 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 0 7 0 lt59 (by decide) a0 a1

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

theorem c20 : E m 0 3 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 3 6 0 lt59 (by decide) a0 a1

theorem c21 : E m 0 3 5 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 3 7 0 lt59 (by decide) a0 a1

theorem c22 : E m 0 3 5 → E m 0 5 8 → False :=
  fun a0 a1 => X 5 3 8 0 lt59 (by decide) a0 a1

theorem c23 : E m 0 4 5 → E m 0 5 6 → False :=
  fun a0 a1 => X 5 4 6 0 lt59 (by decide) a0 a1

theorem c24 : E m 0 4 5 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 4 7 0 lt59 (by decide) a0 a1

theorem c25 : E m 0 5 6 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 6 7 0 lt59 (by decide) a0 a1

theorem c26 : E m 0 0 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 0 7 0 lt69 (by decide) a0 a1

theorem c27 : E m 0 2 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 2 7 0 lt69 (by decide) a0 a1

theorem c28 : E m 0 3 6 → E m 0 4 6 → False :=
  fun a0 a1 => X 6 3 4 0 lt69 (by decide) a0 a1

theorem c29 : E m 0 3 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 3 7 0 lt69 (by decide) a0 a1

theorem c30 : E m 0 4 6 → E m 0 5 6 → False :=
  fun a0 a1 => X 6 4 5 0 lt69 (by decide) a0 a1

theorem c31 : E m 0 5 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 5 7 0 lt69 (by decide) a0 a1

theorem c32 : E m 0 1 7 → E m 0 7 8 → False :=
  fun a0 a1 => X 7 1 8 0 lt79 (by decide) a0 a1

theorem c33 : E m 0 2 7 → E m 0 7 8 → False :=
  fun a0 a1 => X 7 2 8 0 lt79 (by decide) a0 a1

theorem c34 : E m 0 4 7 → E m 0 5 7 → False :=
  fun a0 a1 => X 7 4 5 0 lt79 (by decide) a0 a1

theorem c35 : E m 0 4 7 → E m 0 6 7 → False :=
  fun a0 a1 => X 7 4 6 0 lt79 (by decide) a0 a1

theorem c36 : E m 0 5 7 → E m 0 6 7 → False :=
  fun a0 a1 => X 7 5 6 0 lt79 (by decide) a0 a1

theorem c37 : E m 0 4 8 → E m 0 5 8 → False :=
  fun a0 a1 => X 8 4 5 0 lt89 (by decide) a0 a1

theorem c38 : E m 1 3 4 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 4 5 1 lt39 (by decide) a0 a1

theorem c39 : E m 1 0 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 0 5 1 lt49 (by decide) a0 a1

theorem c40 : E m 1 0 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 0 6 1 lt49 (by decide) a0 a1

theorem c41 : E m 1 0 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 0 7 1 lt49 (by decide) a0 a1

theorem c42 : E m 1 0 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 0 8 1 lt49 (by decide) a0 a1

theorem c43 : E m 1 1 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 1 5 1 lt49 (by decide) a0 a1

theorem c44 : E m 1 1 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 1 6 1 lt49 (by decide) a0 a1

theorem c45 : E m 1 1 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 1 7 1 lt49 (by decide) a0 a1

theorem c46 : E m 1 1 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 1 8 1 lt49 (by decide) a0 a1

theorem c47 : E m 1 2 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 2 5 1 lt49 (by decide) a0 a1

theorem c48 : E m 1 2 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 2 6 1 lt49 (by decide) a0 a1

theorem c49 : E m 1 2 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 2 7 1 lt49 (by decide) a0 a1

theorem c50 : E m 1 2 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 2 8 1 lt49 (by decide) a0 a1

theorem c51 : E m 1 3 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 3 5 1 lt49 (by decide) a0 a1

theorem c52 : E m 1 3 4 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 3 6 1 lt49 (by decide) a0 a1

theorem c53 : E m 1 3 4 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 3 7 1 lt49 (by decide) a0 a1

theorem c54 : E m 1 3 4 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 3 8 1 lt49 (by decide) a0 a1

theorem c55 : E m 1 4 5 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 5 6 1 lt49 (by decide) a0 a1

theorem c56 : E m 1 4 6 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 6 7 1 lt49 (by decide) a0 a1

theorem c57 : E m 1 0 5 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 0 7 1 lt59 (by decide) a0 a1

theorem c58 : E m 1 1 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 1 6 1 lt59 (by decide) a0 a1

theorem c59 : E m 1 1 5 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 1 7 1 lt59 (by decide) a0 a1

theorem c60 : E m 1 2 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 2 6 1 lt59 (by decide) a0 a1

theorem c61 : E m 1 2 5 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 2 7 1 lt59 (by decide) a0 a1

theorem c62 : E m 1 3 5 → E m 1 4 5 → False :=
  fun a0 a1 => X 5 3 4 1 lt59 (by decide) a0 a1

theorem c63 : E m 1 3 5 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 3 7 1 lt59 (by decide) a0 a1

theorem c64 : E m 1 4 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 4 6 1 lt59 (by decide) a0 a1

theorem c65 : E m 1 0 6 → E m 1 6 7 → False :=
  fun a0 a1 => X 6 0 7 1 lt69 (by decide) a0 a1

theorem c66 : E m 1 1 6 → E m 1 6 7 → False :=
  fun a0 a1 => X 6 1 7 1 lt69 (by decide) a0 a1

theorem c67 : E m 1 2 6 → E m 1 6 7 → False :=
  fun a0 a1 => X 6 2 7 1 lt69 (by decide) a0 a1

theorem c68 : E m 1 3 6 → E m 1 6 7 → False :=
  fun a0 a1 => X 6 3 7 1 lt69 (by decide) a0 a1

theorem c69 : E m 1 4 6 → E m 1 5 6 → False :=
  fun a0 a1 => X 6 4 5 1 lt69 (by decide) a0 a1

theorem c70 : E m 1 4 6 → E m 1 6 7 → False :=
  fun a0 a1 => X 6 4 7 1 lt69 (by decide) a0 a1

theorem c71 : E m 1 5 6 → E m 1 6 7 → False :=
  fun a0 a1 => X 6 5 7 1 lt69 (by decide) a0 a1

theorem c72 : E m 1 4 7 → E m 1 5 7 → False :=
  fun a0 a1 => X 7 4 5 1 lt79 (by decide) a0 a1

theorem c73 : E m 1 4 7 → E m 1 6 7 → False :=
  fun a0 a1 => X 7 4 6 1 lt79 (by decide) a0 a1

theorem c74 : E m 2 2 4 → E m 2 2 5 → False :=
  fun a0 a1 => X 2 4 5 2 lt29 (by decide) a0 a1

theorem c75 : E m 2 2 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 2 4 2 lt39 (by decide) a0 a1

theorem c76 : E m 2 3 4 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 4 5 2 lt39 (by decide) a0 a1

theorem c77 : E m 2 3 4 → E m 2 3 6 → False :=
  fun a0 a1 => X 3 4 6 2 lt39 (by decide) a0 a1

theorem c78 : E m 2 0 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 0 5 2 lt49 (by decide) a0 a1

theorem c79 : E m 2 0 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 0 6 2 lt49 (by decide) a0 a1

theorem c80 : E m 2 0 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 0 7 2 lt49 (by decide) a0 a1

theorem c81 : E m 2 1 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 1 5 2 lt49 (by decide) a0 a1

theorem c82 : E m 2 1 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 1 6 2 lt49 (by decide) a0 a1

theorem c83 : E m 2 1 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 1 7 2 lt49 (by decide) a0 a1

theorem c84 : E m 2 2 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 2 5 2 lt49 (by decide) a0 a1

theorem c85 : E m 2 2 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 2 6 2 lt49 (by decide) a0 a1

theorem c86 : E m 2 2 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 2 7 2 lt49 (by decide) a0 a1

theorem c87 : E m 2 3 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 3 5 2 lt49 (by decide) a0 a1

theorem c88 : E m 2 3 4 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 3 6 2 lt49 (by decide) a0 a1

theorem c89 : E m 2 3 4 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 3 7 2 lt49 (by decide) a0 a1

theorem c90 : E m 2 3 4 → E m 2 4 8 → False :=
  fun a0 a1 => X 4 3 8 2 lt49 (by decide) a0 a1

theorem c91 : E m 2 0 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 0 6 2 lt59 (by decide) a0 a1

theorem c92 : E m 2 0 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 0 7 2 lt59 (by decide) a0 a1

theorem c93 : E m 2 1 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 1 6 2 lt59 (by decide) a0 a1

theorem c94 : E m 2 1 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 1 7 2 lt59 (by decide) a0 a1

theorem c95 : E m 2 2 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 2 6 2 lt59 (by decide) a0 a1

theorem c96 : E m 2 2 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 2 7 2 lt59 (by decide) a0 a1

theorem c97 : E m 2 3 5 → E m 2 4 5 → False :=
  fun a0 a1 => X 5 3 4 2 lt59 (by decide) a0 a1

theorem c98 : E m 2 3 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 3 7 2 lt59 (by decide) a0 a1

theorem c99 : E m 2 3 5 → E m 2 5 8 → False :=
  fun a0 a1 => X 5 3 8 2 lt59 (by decide) a0 a1

theorem c100 : E m 2 4 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 4 6 2 lt59 (by decide) a0 a1

theorem c101 : E m 2 1 6 → E m 2 6 8 → False :=
  fun a0 a1 => X 6 1 8 2 lt69 (by decide) a0 a1

theorem c102 : E m 2 2 6 → E m 2 6 8 → False :=
  fun a0 a1 => X 6 2 8 2 lt69 (by decide) a0 a1

theorem c103 : E m 2 3 6 → E m 2 6 7 → False :=
  fun a0 a1 => X 6 3 7 2 lt69 (by decide) a0 a1

theorem c104 : E m 2 3 6 → E m 2 6 8 → False :=
  fun a0 a1 => X 6 3 8 2 lt69 (by decide) a0 a1

theorem c105 : E m 2 4 6 → E m 2 5 6 → False :=
  fun a0 a1 => X 6 4 5 2 lt69 (by decide) a0 a1

theorem c106 : E m 2 4 6 → E m 2 6 7 → False :=
  fun a0 a1 => X 6 4 7 2 lt69 (by decide) a0 a1

theorem c107 : E m 3 1 2 → E m 3 1 3 → False :=
  fun a0 a1 => X 1 2 3 3 lt19 (by decide) a0 a1

theorem c108 : E m 3 1 3 → E m 3 1 5 → False :=
  fun a0 a1 => X 1 3 5 3 lt19 (by decide) a0 a1

theorem c109 : E m 3 2 3 → E m 3 2 4 → False :=
  fun a0 a1 => X 2 3 4 3 lt29 (by decide) a0 a1

theorem c110 : E m 3 3 4 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 4 5 3 lt39 (by decide) a0 a1

theorem c111 : E m 3 3 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 3 5 3 lt49 (by decide) a0 a1

theorem c112 : E m 3 3 4 → E m 3 4 6 → False :=
  fun a0 a1 => X 4 3 6 3 lt49 (by decide) a0 a1

theorem c113 : E m 3 3 4 → E m 3 4 7 → False :=
  fun a0 a1 => X 4 3 7 3 lt49 (by decide) a0 a1

theorem c114 : E m 3 4 5 → E m 3 4 6 → False :=
  fun a0 a1 => X 4 5 6 3 lt49 (by decide) a0 a1

theorem c115 : E m 3 0 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 0 6 3 lt59 (by decide) a0 a1

theorem c116 : E m 3 1 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 1 6 3 lt59 (by decide) a0 a1

theorem c117 : E m 3 2 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 2 6 3 lt59 (by decide) a0 a1

theorem c118 : E m 3 2 5 → E m 3 5 7 → False :=
  fun a0 a1 => X 5 2 7 3 lt59 (by decide) a0 a1

theorem c119 : E m 3 2 5 → E m 3 5 8 → False :=
  fun a0 a1 => X 5 2 8 3 lt59 (by decide) a0 a1

theorem c120 : E m 3 3 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 3 6 3 lt59 (by decide) a0 a1

theorem c121 : E m 3 4 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 4 6 3 lt59 (by decide) a0 a1

theorem c122 : E m 3 4 5 → E m 3 5 7 → False :=
  fun a0 a1 => X 5 4 7 3 lt59 (by decide) a0 a1

theorem c123 : E m 3 4 5 → E m 3 5 8 → False :=
  fun a0 a1 => X 5 4 8 3 lt59 (by decide) a0 a1

theorem c124 : E m 3 1 6 → E m 3 6 7 → False :=
  fun a0 a1 => X 6 1 7 3 lt69 (by decide) a0 a1

theorem c125 : E m 3 2 6 → E m 3 6 7 → False :=
  fun a0 a1 => X 6 2 7 3 lt69 (by decide) a0 a1

theorem c126 : E m 3 3 6 → E m 3 6 7 → False :=
  fun a0 a1 => X 6 3 7 3 lt69 (by decide) a0 a1

theorem c127 : E m 3 4 6 → E m 3 5 6 → False :=
  fun a0 a1 => X 6 4 5 3 lt69 (by decide) a0 a1

theorem c128 : E m 3 5 6 → E m 3 6 7 → False :=
  fun a0 a1 => X 6 5 7 3 lt69 (by decide) a0 a1

theorem c129 : E m 3 5 7 → E m 3 6 7 → False :=
  fun a0 a1 => X 7 5 6 3 lt79 (by decide) a0 a1

theorem c130 : ¬ W m 416 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b0 (t := 0) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c131 : W m 416 1 5 → ¬ W m 416 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b0 (t := 1) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c132 : W m 416 2 5 → ¬ W m 416 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b0 (t := 2) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c133 : W m 416 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b0 (t := 3) (drops (r := 416) (i := 5) (b := 6) (by decide) (by decide) a0 (f0 h)) a1

theorem c134 : E m 0 1 3 → ¬ W m 386 1 3 → False :=
  fun a0 a1 => G3 386 0 1 3 lt13 lt39 a0 a1 rfl

theorem c135 : E m 0 3 4 → W m 386 1 4 → False :=
  fun a0 a1 => G5 386 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c136 : E m 0 5 6 → W m 386 1 6 → False :=
  fun a0 a1 => G5 386 0 5 6 lt56 lt69 a0 a1 bitZero bitZero

theorem c137 : E m 1 3 4 → ¬ W m 386 2 4 → W m 386 1 3 → False :=
  fun a0 a1 a2 => G3 386 1 3 4 lt34 lt49 a0 a1 a2

theorem c138 : E m 1 4 6 → W m 386 2 6 → ¬ W m 386 1 4 → ¬ W m 386 1 6 → False :=
  fun a0 a1 a2 a3 => G5 386 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c139 : E m 2 4 5 → ¬ W m 386 3 5 → W m 386 2 4 → False :=
  fun a0 a1 a2 => G3 386 2 4 5 lt45 lt59 a0 a1 a2

theorem c140 : W m 386 2 4 → ¬ W m 386 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b1 (t := 2) (drops (r := 386) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c141 : ¬ W m 386 2 6 → W m 386 3 6 → ¬ E m 2 1 6 → ¬ E m 2 2 6 → ¬ E m 2 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b2 (t := 2) (rises (r := 386) (i := 6) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c142 : E m 3 4 5 → W m 386 3 4 → False :=
  fun a0 a1 => G3 386 3 4 5 lt45 lt59 a0 (f1 h) a1

theorem c143 : W m 386 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b0 (t := 3) (drops (r := 386) (i := 5) (b := 6) (by decide) (by decide) a0 (f1 h)) a1

theorem c144 : ¬ W m 386 3 6 → ¬ E m 3 1 6 → ¬ E m 3 2 6 → ¬ E m 3 3 6 → ¬ E m 3 4 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b2 (t := 3) (rises (r := 386) (i := 6) (b := 1) (by decide) (by decide) a0 (f2 h)) a1 a2 a3 a4 a5

theorem c145 : E m 0 3 6 → W m 436 1 6 → False :=
  fun a0 a1 => G5 436 0 3 6 lt36 lt69 a0 a1 bitZero bitZero

theorem c146 : E m 0 4 6 → W m 436 1 4 → False :=
  fun a0 a1 => G1 436 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c147 : W m 436 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b3 (t := 0) (rises (r := 436) (i := 3) (b := 2) (by decide) (by decide) bitZero a0) a1

theorem c148 : E m 1 3 4 → W m 436 2 3 → ¬ W m 436 1 3 → False :=
  fun a0 a1 a2 => G0 436 1 3 4 lt34 lt49 a0 a1 a2

theorem c149 : E m 1 3 4 → W m 436 2 4 → ¬ W m 436 1 3 → ¬ W m 436 1 4 → False :=
  fun a0 a1 a2 a3 => G5 436 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c150 : E m 1 5 6 → W m 436 2 5 → ¬ W m 436 1 6 → False :=
  fun a0 a1 a2 => G1 436 1 5 6 lt56 lt69 a0 a1 a2

theorem c151 : E m 2 2 3 → W m 436 3 2 → ¬ W m 436 2 3 → False :=
  fun a0 a1 a2 => G1 436 2 2 3 lt23 lt39 a0 a1 a2

theorem c152 : E m 2 4 6 → W m 436 3 4 → ¬ W m 436 2 4 → False :=
  fun a0 a1 a2 => G0 436 2 4 6 lt46 lt69 a0 a1 a2

theorem c153 : ¬ W m 436 2 4 → W m 436 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b4 (t := 2) (rises (r := 436) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c154 : ¬ W m 436 2 5 → W m 436 3 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b5 (t := 2) (rises (r := 436) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c155 : E m 3 2 4 → ¬ W m 436 3 2 → ¬ W m 436 3 4 → False :=
  fun a0 a1 a2 => G5 436 3 2 4 lt24 lt49 a0 (f3 h) a1 a2

theorem c156 : E m 3 4 5 → ¬ W m 436 3 4 → False :=
  fun a0 a1 => G0 436 3 4 5 lt45 lt59 a0 (f3 h) a1

theorem c157 : E m 3 4 5 → ¬ W m 436 3 5 → False :=
  fun a0 a1 => G1 436 3 4 5 lt45 lt59 a0 (f3 h) a1

theorem c158 : ¬ W m 436 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b4 (t := 3) (rises (r := 436) (i := 4) (b := 2) (by decide) (by decide) a0 (f3 h)) a1 a2

theorem c159 : E m 0 1 3 → W m 470 1 1 → False :=
  fun a0 a1 => G1 470 0 1 3 lt13 lt39 a0 a1 bitZero

theorem c160 : E m 0 4 5 → W m 470 1 4 → False :=
  fun a0 a1 => G1 470 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c161 : W m 470 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b6 (t := 0) (rises (r := 470) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c162 : W m 470 1 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b7 (t := 0) (rises (r := 470) (i := 5) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c163 : E m 1 2 3 → W m 470 2 2 → ¬ W m 470 1 3 → False :=
  fun a0 a1 a2 => G1 470 1 2 3 lt23 lt39 a0 a1 a2

theorem c164 : E m 1 3 4 → W m 470 2 4 → ¬ W m 470 1 3 → ¬ W m 470 1 4 → False :=
  fun a0 a1 a2 a3 => G5 470 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c165 : E m 1 3 5 → W m 470 2 5 → ¬ W m 470 1 3 → ¬ W m 470 1 5 → False :=
  fun a0 a1 a2 a3 => G5 470 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c166 : ¬ W m 470 1 1 → W m 470 2 1 → False :=
  fun a0 a1 => b8 (t := 1) (rises (r := 470) (i := 1) (b := 1) (by decide) (by decide) a0 a1)

theorem c167 : ¬ W m 470 1 4 → W m 470 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b9 (t := 1) (rises (r := 470) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c168 : E m 2 1 2 → W m 470 3 1 → ¬ W m 470 2 2 → False :=
  fun a0 a1 a2 => G1 470 2 1 2 lt12 lt29 a0 a1 a2

theorem c169 : E m 2 3 4 → W m 470 3 3 → ¬ W m 470 2 4 → False :=
  fun a0 a1 a2 => G1 470 2 3 4 lt34 lt49 a0 a1 a2

theorem c170 : E m 2 4 5 → W m 470 3 4 → ¬ W m 470 2 4 → False :=
  fun a0 a1 a2 => G0 470 2 4 5 lt45 lt59 a0 a1 a2

theorem c171 : E m 2 4 5 → W m 470 3 4 → ¬ W m 470 2 5 → False :=
  fun a0 a1 a2 => G1 470 2 4 5 lt45 lt59 a0 a1 a2

theorem c172 : ¬ W m 470 2 1 → W m 470 3 1 → False :=
  fun a0 a1 => b8 (t := 2) (rises (r := 470) (i := 1) (b := 1) (by decide) (by decide) a0 a1)

theorem c173 : E m 3 1 3 → ¬ W m 470 3 1 → ¬ W m 470 3 3 → False :=
  fun a0 a1 a2 => G5 470 3 1 3 lt13 lt39 a0 (f4 h) a1 a2

theorem c174 : E m 3 3 4 → ¬ W m 470 3 4 → False :=
  fun a0 a1 => G1 470 3 3 4 lt34 lt49 a0 (f4 h) a1

theorem c175 : ¬ W m 470 3 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 => b6 (t := 3) (rises (r := 470) (i := 3) (b := 1) (by decide) (by decide) a0 (f4 h)) a1 a2

theorem c176 : E m 0 4 5 → ¬ W m 176 1 4 → False :=
  fun a0 a1 => G2 176 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c177 : E m 0 4 5 → ¬ W m 176 1 5 → False :=
  fun a0 a1 => G3 176 0 4 5 lt45 lt59 a0 a1 rfl

theorem c178 : E m 0 4 7 → ¬ W m 176 1 4 → False :=
  fun a0 a1 => G2 176 0 4 7 lt47 lt79 a0 a1 rfl rfl

theorem c179 : E m 0 4 7 → ¬ W m 176 1 7 → False :=
  fun a0 a1 => G3 176 0 4 7 lt47 lt79 a0 a1 rfl

theorem c180 : E m 0 4 8 → W m 176 1 4 → False :=
  fun a0 a1 => G1 176 0 4 8 lt48 lt89 a0 a1 bitZero

theorem c181 : E m 0 5 6 → W m 176 1 5 → False :=
  fun a0 a1 => G1 176 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c182 : E m 0 5 6 → ¬ W m 176 1 6 → False :=
  fun a0 a1 => G3 176 0 5 6 lt56 lt69 a0 a1 rfl

theorem c183 : E m 0 5 7 → ¬ W m 176 1 5 → False :=
  fun a0 a1 => G2 176 0 5 7 lt57 lt79 a0 a1 rfl rfl

theorem c184 : E m 0 6 7 → ¬ W m 176 1 7 → False :=
  fun a0 a1 => G4 176 0 6 7 lt67 lt79 a0 a1 rfl

theorem c185 : ¬ W m 176 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → ¬ E m 0 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 0) (drops (r := 176) (i := 4) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c186 : ¬ W m 176 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → ¬ E m 0 5 8 → False :=
  fun a0 a1 a2 a3 => b11 (t := 0) (drops (r := 176) (i := 5) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c187 : E m 1 4 5 → ¬ W m 176 2 4 → W m 176 1 4 → W m 176 1 5 → False :=
  fun a0 a1 a2 a3 => G2 176 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c188 : E m 1 4 6 → ¬ W m 176 2 4 → W m 176 1 4 → W m 176 1 6 → False :=
  fun a0 a1 a2 a3 => G2 176 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c189 : E m 1 4 6 → ¬ W m 176 2 6 → W m 176 1 4 → False :=
  fun a0 a1 a2 => G3 176 1 4 6 lt46 lt69 a0 a1 a2

theorem c190 : E m 1 4 7 → ¬ W m 176 2 4 → W m 176 1 4 → W m 176 1 7 → False :=
  fun a0 a1 a2 a3 => G2 176 1 4 7 lt47 lt79 a0 a1 a2 a3

theorem c191 : E m 1 5 6 → ¬ W m 176 2 6 → W m 176 1 5 → False :=
  fun a0 a1 a2 => G3 176 1 5 6 lt56 lt69 a0 a1 a2

theorem c192 : E m 1 5 7 → ¬ W m 176 2 5 → W m 176 1 5 → W m 176 1 7 → False :=
  fun a0 a1 a2 a3 => G2 176 1 5 7 lt57 lt79 a0 a1 a2 a3

theorem c193 : W m 176 1 4 → ¬ W m 176 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b10 (t := 1) (drops (r := 176) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c194 : E m 2 4 5 → ¬ W m 176 3 5 → W m 176 2 4 → False :=
  fun a0 a1 a2 => G3 176 2 4 5 lt45 lt59 a0 a1 a2

theorem c195 : E m 2 4 6 → ¬ W m 176 3 4 → W m 176 2 4 → W m 176 2 6 → False :=
  fun a0 a1 a2 a3 => G2 176 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c196 : E m 2 5 6 → ¬ W m 176 3 5 → W m 176 2 5 → W m 176 2 6 → False :=
  fun a0 a1 a2 a3 => G2 176 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c197 : E m 2 6 7 → ¬ W m 176 3 7 → W m 176 2 6 → False :=
  fun a0 a1 a2 => G3 176 2 6 7 lt67 lt79 a0 a1 a2

theorem c198 : W m 176 2 4 → ¬ W m 176 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → ¬ E m 2 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b10 (t := 2) (drops (r := 176) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c199 : E m 3 4 5 → W m 176 3 4 → False :=
  fun a0 a1 => G3 176 3 4 5 lt45 lt59 a0 (f5 h) a1

theorem c200 : E m 3 4 5 → W m 176 3 5 → False :=
  fun a0 a1 => G4 176 3 4 5 lt45 lt59 a0 (f5 h) a1

theorem c201 : E m 3 5 7 → W m 176 3 5 → W m 176 3 7 → False :=
  fun a0 a1 a2 => G2 176 3 5 7 lt57 lt79 a0 (f5 h) a1 a2

theorem c202 : W m 176 3 5 → ¬ E m 3 5 6 → ¬ E m 3 5 7 → ¬ E m 3 5 8 → False :=
  fun a0 a1 a2 a3 => b11 (t := 3) (drops (r := 176) (i := 5) (b := 8) (by decide) (by decide) a0 (f5 h)) a1 a2 a3

theorem c203 : E m 0 0 6 → ¬ W m 427 1 6 → False :=
  fun a0 a1 => G3 427 0 0 6 lt06 lt69 a0 a1 rfl

theorem c204 : E m 0 1 6 → ¬ W m 427 1 6 → False :=
  fun a0 a1 => G3 427 0 1 6 lt16 lt69 a0 a1 rfl

theorem c205 : E m 0 2 6 → W m 427 1 6 → False :=
  fun a0 a1 => G5 427 0 2 6 lt26 lt69 a0 a1 bitZero bitZero

theorem c206 : E m 0 3 6 → ¬ W m 427 1 6 → False :=
  fun a0 a1 => G3 427 0 3 6 lt36 lt69 a0 a1 rfl

theorem c207 : E m 0 4 5 → W m 427 1 4 → False :=
  fun a0 a1 => G0 427 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c208 : E m 0 4 6 → W m 427 1 4 → False :=
  fun a0 a1 => G0 427 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c209 : E m 0 4 6 → W m 427 1 6 → False :=
  fun a0 a1 => G5 427 0 4 6 lt46 lt69 a0 a1 bitZero bitZero

theorem c210 : E m 0 5 6 → W m 427 1 5 → False :=
  fun a0 a1 => G1 427 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c211 : W m 427 1 6 → ¬ E m 0 0 6 → ¬ E m 0 1 6 → ¬ E m 0 2 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b12 (t := 0) (rises (r := 427) (i := 6) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5 a6

theorem c212 : E m 1 3 6 → W m 427 2 3 → ¬ W m 427 1 6 → False :=
  fun a0 a1 a2 => G1 427 1 3 6 lt36 lt69 a0 a1 a2

theorem c213 : E m 1 4 5 → W m 427 2 4 → ¬ W m 427 1 4 → False :=
  fun a0 a1 a2 => G0 427 1 4 5 lt45 lt59 a0 a1 a2

theorem c214 : E m 1 4 5 → W m 427 2 4 → ¬ W m 427 1 5 → False :=
  fun a0 a1 a2 => G1 427 1 4 5 lt45 lt59 a0 a1 a2

theorem c215 : E m 1 4 6 → W m 427 2 4 → ¬ W m 427 1 4 → False :=
  fun a0 a1 a2 => G0 427 1 4 6 lt46 lt69 a0 a1 a2

theorem c216 : E m 1 5 6 → W m 427 2 5 → ¬ W m 427 1 6 → False :=
  fun a0 a1 a2 => G1 427 1 5 6 lt56 lt69 a0 a1 a2

theorem c217 : E m 2 3 4 → W m 427 3 3 → ¬ W m 427 2 4 → False :=
  fun a0 a1 a2 => G1 427 2 3 4 lt34 lt49 a0 a1 a2

theorem c218 : E m 2 3 5 → W m 427 3 3 → ¬ W m 427 2 3 → False :=
  fun a0 a1 a2 => G0 427 2 3 5 lt35 lt59 a0 a1 a2

theorem c219 : E m 2 4 5 → W m 427 3 4 → ¬ W m 427 2 4 → False :=
  fun a0 a1 a2 => G0 427 2 4 5 lt45 lt59 a0 a1 a2

theorem c220 : E m 2 4 5 → W m 427 3 4 → ¬ W m 427 2 5 → False :=
  fun a0 a1 a2 => G1 427 2 4 5 lt45 lt59 a0 a1 a2

theorem c221 : E m 2 4 6 → W m 427 3 4 → ¬ W m 427 2 4 → False :=
  fun a0 a1 a2 => G0 427 2 4 6 lt46 lt69 a0 a1 a2

theorem c222 : E m 3 3 4 → ¬ W m 427 3 3 → False :=
  fun a0 a1 => G0 427 3 3 4 lt34 lt49 a0 (f6 h) a1

theorem c223 : E m 3 3 4 → ¬ W m 427 3 4 → False :=
  fun a0 a1 => G1 427 3 3 4 lt34 lt49 a0 (f6 h) a1

theorem c224 : E m 3 3 5 → ¬ W m 427 3 3 → False :=
  fun a0 a1 => G0 427 3 3 5 lt35 lt59 a0 (f6 h) a1

theorem c225 : E m 0 4 6 → W m 308 1 4 → False :=
  fun a0 a1 => G1 308 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c226 : E m 0 5 7 → W m 308 1 5 → False :=
  fun a0 a1 => G1 308 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c227 : E m 1 4 5 → W m 308 2 5 → ¬ W m 308 1 4 → ¬ W m 308 1 5 → False :=
  fun a0 a1 a2 a3 => G5 308 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c228 : ¬ W m 308 2 5 → W m 308 3 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b5 (t := 2) (rises (r := 308) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c229 : ¬ W m 308 3 5 → ¬ E m 3 2 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 a3 => b5 (t := 3) (rises (r := 308) (i := 5) (b := 2) (by decide) (by decide) a0 (f7 h)) a1 a2 a3

theorem c230 : E m 0 2 3 → W m 451 1 3 → False :=
  fun a0 a1 => G5 451 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c231 : E m 0 2 5 → W m 451 1 5 → False :=
  fun a0 a1 => G5 451 0 2 5 lt25 lt59 a0 a1 bitZero bitZero

theorem c232 : E m 0 3 4 → W m 451 1 4 → False :=
  fun a0 a1 => G5 451 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c233 : E m 0 4 5 → W m 451 1 4 → False :=
  fun a0 a1 => G0 451 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c234 : E m 0 4 5 → W m 451 1 5 → False :=
  fun a0 a1 => G5 451 0 4 5 lt45 lt59 a0 a1 bitZero bitZero

theorem c235 : W m 451 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b13 (t := 0) (rises (r := 451) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c236 : W m 451 1 5 → ¬ E m 0 0 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b14 (t := 0) (rises (r := 451) (i := 5) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c237 : E m 1 3 4 → W m 451 2 4 → ¬ W m 451 1 3 → ¬ W m 451 1 4 → False :=
  fun a0 a1 a2 a3 => G5 451 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c238 : E m 1 4 5 → W m 451 2 5 → ¬ W m 451 1 4 → ¬ W m 451 1 5 → False :=
  fun a0 a1 a2 a3 => G5 451 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c239 : ¬ W m 451 1 4 → W m 451 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b13 (t := 1) (rises (r := 451) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c240 : ¬ W m 451 1 5 → W m 451 2 5 → ¬ E m 1 0 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b14 (t := 1) (rises (r := 451) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c241 : ¬ W m 451 2 4 → W m 451 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b13 (t := 2) (rises (r := 451) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c242 : ¬ W m 451 2 5 → W m 451 3 5 → ¬ E m 2 0 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b14 (t := 2) (rises (r := 451) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c243 : E m 3 4 5 → ¬ W m 451 3 4 → False :=
  fun a0 a1 => G0 451 3 4 5 lt45 lt59 a0 (f8 h) a1

theorem c244 : E m 3 4 5 → ¬ W m 451 3 5 → False :=
  fun a0 a1 => G1 451 3 4 5 lt45 lt59 a0 (f8 h) a1

theorem c245 : ¬ W m 451 3 5 → ¬ E m 3 0 5 → ¬ E m 3 1 5 → ¬ E m 3 2 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b14 (t := 3) (rises (r := 451) (i := 5) (b := 0) (by decide) (by decide) a0 (f9 h)) a1 a2 a3 a4 a5

theorem c246 : E m 0 4 5 → ¬ W m 16 1 5 → False :=
  fun a0 a1 => G3 16 0 4 5 lt45 lt59 a0 a1 rfl

theorem c247 : ¬ W m 16 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → ¬ E m 0 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 0) (drops (r := 16) (i := 4) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c248 : E m 1 4 5 → ¬ W m 16 2 5 → W m 16 1 4 → False :=
  fun a0 a1 a2 => G3 16 1 4 5 lt45 lt59 a0 a1 a2

theorem c249 : E m 1 4 6 → ¬ W m 16 2 6 → W m 16 1 4 → False :=
  fun a0 a1 a2 => G3 16 1 4 6 lt46 lt69 a0 a1 a2

theorem c250 : E m 1 5 6 → ¬ W m 16 2 6 → W m 16 1 5 → False :=
  fun a0 a1 a2 => G3 16 1 5 6 lt56 lt69 a0 a1 a2

theorem c251 : W m 16 1 4 → ¬ W m 16 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b10 (t := 1) (drops (r := 16) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c252 : E m 2 4 5 → ¬ W m 16 3 5 → W m 16 2 5 → False :=
  fun a0 a1 a2 => G4 16 2 4 5 lt45 lt59 a0 a1 a2

theorem c253 : E m 2 4 6 → ¬ W m 16 3 6 → W m 16 2 4 → False :=
  fun a0 a1 a2 => G3 16 2 4 6 lt46 lt69 a0 a1 a2

theorem c254 : E m 2 4 6 → ¬ W m 16 3 6 → W m 16 2 6 → False :=
  fun a0 a1 a2 => G4 16 2 4 6 lt46 lt69 a0 a1 a2

theorem c255 : E m 2 5 6 → ¬ W m 16 3 6 → W m 16 2 5 → False :=
  fun a0 a1 a2 => G3 16 2 5 6 lt56 lt69 a0 a1 a2

theorem c256 : E m 2 5 6 → ¬ W m 16 3 6 → W m 16 2 6 → False :=
  fun a0 a1 a2 => G4 16 2 5 6 lt56 lt69 a0 a1 a2

theorem c257 : E m 2 6 7 → ¬ W m 16 3 7 → W m 16 2 6 → False :=
  fun a0 a1 a2 => G3 16 2 6 7 lt67 lt79 a0 a1 a2

theorem c258 : W m 16 2 6 → ¬ W m 16 3 6 → ¬ E m 2 6 7 → ¬ E m 2 6 8 → False :=
  fun a0 a1 a2 a3 => b15 (t := 2) (drops (r := 16) (i := 6) (b := 8) (by decide) (by decide) a0 a1) a2 a3

theorem c259 : E m 3 5 6 → W m 16 3 5 → False :=
  fun a0 a1 => G3 16 3 5 6 lt56 lt69 a0 (f10 h) a1

theorem c260 : E m 3 5 6 → W m 16 3 6 → False :=
  fun a0 a1 => G4 16 3 5 6 lt56 lt69 a0 (f10 h) a1

theorem c261 : E m 3 5 7 → W m 16 3 7 → False :=
  fun a0 a1 => G4 16 3 5 7 lt57 lt79 a0 (f11 h) a1

theorem c262 : E m 3 6 7 → W m 16 3 6 → False :=
  fun a0 a1 => G3 16 3 6 7 lt67 lt79 a0 (f11 h) a1

theorem c263 : E m 0 4 5 → ¬ W m 304 1 4 → False :=
  fun a0 a1 => G2 304 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c264 : E m 0 4 5 → ¬ W m 304 1 5 → False :=
  fun a0 a1 => G3 304 0 4 5 lt45 lt59 a0 a1 rfl

theorem c265 : E m 0 5 6 → W m 304 1 5 → False :=
  fun a0 a1 => G1 304 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c266 : E m 0 5 6 → ¬ W m 304 1 6 → False :=
  fun a0 a1 => G3 304 0 5 6 lt56 lt69 a0 a1 rfl

theorem c267 : ¬ W m 304 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b16 (t := 0) (drops (r := 304) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c268 : ¬ W m 304 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b17 (t := 0) (drops (r := 304) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c269 : W m 304 1 7 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 a3 => b18 (t := 0) (rises (r := 304) (i := 7) (b := 4) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c270 : E m 1 4 5 → ¬ W m 304 2 4 → W m 304 1 4 → W m 304 1 5 → False :=
  fun a0 a1 a2 a3 => G2 304 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c271 : E m 1 4 6 → ¬ W m 304 2 4 → W m 304 1 4 → W m 304 1 6 → False :=
  fun a0 a1 a2 a3 => G2 304 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c272 : E m 1 4 6 → ¬ W m 304 2 6 → W m 304 1 4 → False :=
  fun a0 a1 a2 => G3 304 1 4 6 lt46 lt69 a0 a1 a2

theorem c273 : E m 1 5 6 → ¬ W m 304 2 6 → W m 304 1 5 → False :=
  fun a0 a1 a2 => G3 304 1 5 6 lt56 lt69 a0 a1 a2

theorem c274 : E m 1 5 7 → W m 304 2 7 → ¬ W m 304 1 5 → ¬ W m 304 1 7 → False :=
  fun a0 a1 a2 a3 => G5 304 1 5 7 lt57 lt79 a0 a1 a2 a3

theorem c275 : W m 304 1 4 → ¬ W m 304 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b16 (t := 1) (drops (r := 304) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c276 : W m 304 1 5 → ¬ W m 304 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → False :=
  fun a0 a1 a2 a3 => b17 (t := 1) (drops (r := 304) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c277 : W m 304 1 6 → ¬ W m 304 2 6 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 => b19 (t := 1) (drops (r := 304) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c278 : ¬ W m 304 1 7 → W m 304 2 7 → ¬ E m 1 4 7 → ¬ E m 1 5 7 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 a3 a4 => b18 (t := 1) (rises (r := 304) (i := 7) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c279 : E m 2 4 5 → ¬ W m 304 3 5 → W m 304 2 4 → False :=
  fun a0 a1 a2 => G3 304 2 4 5 lt45 lt59 a0 a1 a2

theorem c280 : E m 2 4 6 → ¬ W m 304 3 4 → W m 304 2 4 → W m 304 2 6 → False :=
  fun a0 a1 a2 a3 => G2 304 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c281 : E m 2 5 6 → ¬ W m 304 3 5 → W m 304 2 5 → W m 304 2 6 → False :=
  fun a0 a1 a2 a3 => G2 304 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c282 : E m 2 6 7 → W m 304 3 6 → ¬ W m 304 2 7 → False :=
  fun a0 a1 a2 => G1 304 2 6 7 lt67 lt79 a0 a1 a2

theorem c283 : W m 304 2 4 → ¬ W m 304 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b16 (t := 2) (drops (r := 304) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c284 : E m 3 4 5 → W m 304 3 4 → False :=
  fun a0 a1 => G3 304 3 4 5 lt45 lt59 a0 (f12 h) a1

theorem c285 : W m 304 3 5 → ¬ E m 3 5 6 → ¬ E m 3 5 7 → False :=
  fun a0 a1 a2 => b17 (t := 3) (drops (r := 304) (i := 5) (b := 7) (by decide) (by decide) a0 (f12 h)) a1 a2

theorem c286 : ¬ W m 304 3 6 → ¬ E m 3 4 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 a2 => b20 (t := 3) (rises (r := 304) (i := 6) (b := 4) (by decide) (by decide) a0 (f13 h)) a1 a2

theorem c287 : E m 0 2 3 → W m 435 1 3 → False :=
  fun a0 a1 => G5 435 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c288 : E m 0 3 5 → W m 435 1 3 → False :=
  fun a0 a1 => G0 435 0 3 5 lt35 lt59 a0 a1 bitZero

theorem c289 : E m 0 3 6 → W m 435 1 3 → False :=
  fun a0 a1 => G0 435 0 3 6 lt36 lt69 a0 a1 bitZero

theorem c290 : E m 0 3 6 → W m 435 1 6 → False :=
  fun a0 a1 => G5 435 0 3 6 lt36 lt69 a0 a1 bitZero bitZero

theorem c291 : E m 0 4 6 → W m 435 1 4 → False :=
  fun a0 a1 => G1 435 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c292 : E m 0 5 6 → W m 435 1 5 → False :=
  fun a0 a1 => G1 435 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c293 : W m 435 1 6 → ¬ E m 0 0 6 → ¬ E m 0 1 6 → ¬ E m 0 2 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b12 (t := 0) (rises (r := 435) (i := 6) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5 a6

theorem c294 : E m 1 3 4 → W m 435 2 4 → ¬ W m 435 1 3 → ¬ W m 435 1 4 → False :=
  fun a0 a1 a2 a3 => G5 435 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c295 : E m 1 3 5 → W m 435 2 5 → ¬ W m 435 1 3 → ¬ W m 435 1 5 → False :=
  fun a0 a1 a2 a3 => G5 435 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c296 : E m 1 3 6 → W m 435 2 6 → ¬ W m 435 1 3 → ¬ W m 435 1 6 → False :=
  fun a0 a1 a2 a3 => G5 435 1 3 6 lt36 lt69 a0 a1 a2 a3

theorem c297 : E m 1 4 6 → W m 435 2 4 → ¬ W m 435 1 6 → False :=
  fun a0 a1 a2 => G1 435 1 4 6 lt46 lt69 a0 a1 a2

theorem c298 : E m 1 5 6 → W m 435 2 5 → ¬ W m 435 1 6 → False :=
  fun a0 a1 a2 => G1 435 1 5 6 lt56 lt69 a0 a1 a2

theorem c299 : ¬ W m 435 1 6 → W m 435 2 6 → ¬ E m 1 0 6 → ¬ E m 1 1 6 → ¬ E m 1 2 6 → ¬ E m 1 3 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b12 (t := 1) (rises (r := 435) (i := 6) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c300 : E m 2 4 5 → W m 435 3 4 → ¬ W m 435 2 4 → False :=
  fun a0 a1 a2 => G0 435 2 4 5 lt45 lt59 a0 a1 a2

theorem c301 : E m 2 4 5 → W m 435 3 4 → ¬ W m 435 2 5 → False :=
  fun a0 a1 a2 => G1 435 2 4 5 lt45 lt59 a0 a1 a2

theorem c302 : E m 2 4 6 → W m 435 3 4 → ¬ W m 435 2 4 → False :=
  fun a0 a1 a2 => G0 435 2 4 6 lt46 lt69 a0 a1 a2

theorem c303 : E m 2 4 6 → W m 435 3 4 → ¬ W m 435 2 6 → False :=
  fun a0 a1 a2 => G1 435 2 4 6 lt46 lt69 a0 a1 a2

theorem c304 : ¬ W m 435 2 4 → W m 435 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b13 (t := 2) (rises (r := 435) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c305 : E m 3 3 4 → ¬ W m 435 3 4 → False :=
  fun a0 a1 => G1 435 3 3 4 lt34 lt49 a0 (f14 h) a1

theorem c306 : E m 3 4 5 → ¬ W m 435 3 4 → False :=
  fun a0 a1 => G0 435 3 4 5 lt45 lt59 a0 (f15 h) a1

theorem c307 : E m 0 5 6 → W m 406 1 5 → False :=
  fun a0 a1 => G0 406 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c308 : E m 0 5 6 → W m 406 1 6 → False :=
  fun a0 a1 => G5 406 0 5 6 lt56 lt69 a0 a1 bitZero bitZero

theorem c309 : E m 1 5 6 → W m 406 2 6 → ¬ W m 406 1 5 → ¬ W m 406 1 6 → False :=
  fun a0 a1 a2 a3 => G5 406 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c310 : E m 2 4 6 → W m 406 3 4 → ¬ W m 406 2 6 → False :=
  fun a0 a1 a2 => G1 406 2 4 6 lt46 lt69 a0 a1 a2

theorem c311 : E m 3 4 5 → ¬ W m 406 3 4 → False :=
  fun a0 a1 => G0 406 3 4 5 lt45 lt59 a0 (f16 h) a1

theorem c312 : E m 0 4 5 → ¬ W m 272 1 5 → False :=
  fun a0 a1 => G3 272 0 4 5 lt45 lt59 a0 a1 rfl

theorem c313 : ¬ W m 272 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b16 (t := 0) (drops (r := 272) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c314 : E m 1 4 5 → ¬ W m 272 2 5 → W m 272 1 4 → False :=
  fun a0 a1 a2 => G3 272 1 4 5 lt45 lt59 a0 a1 a2

theorem c315 : E m 1 4 6 → ¬ W m 272 2 6 → W m 272 1 4 → False :=
  fun a0 a1 a2 => G3 272 1 4 6 lt46 lt69 a0 a1 a2

theorem c316 : E m 1 4 7 → ¬ W m 272 2 7 → W m 272 1 4 → False :=
  fun a0 a1 a2 => G3 272 1 4 7 lt47 lt79 a0 a1 a2

theorem c317 : E m 1 5 6 → ¬ W m 272 2 6 → W m 272 1 5 → False :=
  fun a0 a1 a2 => G3 272 1 5 6 lt56 lt69 a0 a1 a2

theorem c318 : W m 272 1 4 → ¬ W m 272 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b16 (t := 1) (drops (r := 272) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c319 : E m 2 4 5 → ¬ W m 272 3 5 → W m 272 2 4 → False :=
  fun a0 a1 a2 => G3 272 2 4 5 lt45 lt59 a0 a1 a2

theorem c320 : E m 2 4 6 → ¬ W m 272 3 6 → W m 272 2 4 → False :=
  fun a0 a1 a2 => G3 272 2 4 6 lt46 lt69 a0 a1 a2

theorem c321 : E m 2 5 6 → ¬ W m 272 3 6 → W m 272 2 5 → False :=
  fun a0 a1 a2 => G3 272 2 5 6 lt56 lt69 a0 a1 a2

theorem c322 : E m 2 5 6 → ¬ W m 272 3 6 → W m 272 2 6 → False :=
  fun a0 a1 a2 => G4 272 2 5 6 lt56 lt69 a0 a1 a2

theorem c323 : E m 2 6 7 → W m 272 3 6 → ¬ W m 272 2 7 → False :=
  fun a0 a1 a2 => G1 272 2 6 7 lt67 lt79 a0 a1 a2

theorem c324 : W m 272 2 5 → ¬ W m 272 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → False :=
  fun a0 a1 a2 a3 => b17 (t := 2) (drops (r := 272) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c325 : W m 272 2 6 → ¬ W m 272 3 6 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 => b19 (t := 2) (drops (r := 272) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c326 : W m 272 2 7 → ¬ W m 272 3 7 → False :=
  fun a0 a1 => b21 (t := 2) (drops (r := 272) (i := 7) (b := 7) (by decide) (by decide) a0 a1)

theorem c327 : E m 3 5 6 → W m 272 3 5 → False :=
  fun a0 a1 => G3 272 3 5 6 lt56 lt69 a0 (f17 h) a1

theorem c328 : E m 3 5 6 → W m 272 3 6 → False :=
  fun a0 a1 => G4 272 3 5 6 lt56 lt69 a0 (f17 h) a1

theorem c329 : E m 3 6 7 → W m 272 3 6 → W m 272 3 7 → False :=
  fun a0 a1 a2 => G2 272 3 6 7 lt67 lt79 a0 (f17 h) a1 a2

theorem c330 : W m 272 3 6 → ¬ E m 3 6 7 → False :=
  fun a0 a1 => b19 (t := 3) (drops (r := 272) (i := 6) (b := 7) (by decide) (by decide) a0 (f17 h)) a1

theorem c331 : E m 0 3 4 → ¬ W m 424 1 4 → False :=
  fun a0 a1 => G3 424 0 3 4 lt34 lt49 a0 a1 rfl

theorem c332 : E m 0 5 6 → W m 424 1 5 → False :=
  fun a0 a1 => G1 424 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c333 : ¬ W m 424 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → False :=
  fun a0 a1 a2 a3 => b22 (t := 0) (drops (r := 424) (i := 3) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c334 : W m 424 1 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b23 (t := 0) (rises (r := 424) (i := 4) (b := 3) (by decide) (by decide) bitZero a0) a1

theorem c335 : ¬ W m 424 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b0 (t := 0) (drops (r := 424) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c336 : W m 424 1 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 => b24 (t := 0) (rises (r := 424) (i := 6) (b := 3) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c337 : E m 1 3 4 → ¬ W m 424 2 4 → W m 424 1 3 → False :=
  fun a0 a1 a2 => G3 424 1 3 4 lt34 lt49 a0 a1 a2

theorem c338 : E m 1 4 5 → ¬ W m 424 2 4 → W m 424 1 4 → W m 424 1 5 → False :=
  fun a0 a1 a2 a3 => G2 424 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c339 : E m 1 4 5 → ¬ W m 424 2 5 → W m 424 1 5 → False :=
  fun a0 a1 a2 => G4 424 1 4 5 lt45 lt59 a0 a1 a2

theorem c340 : E m 1 4 5 → W m 424 2 5 → ¬ W m 424 1 4 → ¬ W m 424 1 5 → False :=
  fun a0 a1 a2 a3 => G5 424 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c341 : E m 1 4 6 → W m 424 2 6 → ¬ W m 424 1 4 → ¬ W m 424 1 6 → False :=
  fun a0 a1 a2 a3 => G5 424 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c342 : W m 424 1 3 → ¬ W m 424 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b22 (t := 1) (drops (r := 424) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c343 : ¬ W m 424 1 4 → W m 424 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b23 (t := 1) (rises (r := 424) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c344 : W m 424 1 5 → ¬ W m 424 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b0 (t := 1) (drops (r := 424) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c345 : ¬ W m 424 1 5 → W m 424 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 => b25 (t := 1) (rises (r := 424) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c346 : ¬ W m 424 1 6 → W m 424 2 6 → ¬ E m 1 3 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b24 (t := 1) (rises (r := 424) (i := 6) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c347 : E m 2 3 5 → ¬ W m 424 3 3 → W m 424 2 3 → W m 424 2 5 → False :=
  fun a0 a1 a2 a3 => G2 424 2 3 5 lt35 lt59 a0 a1 a2 a3

theorem c348 : E m 2 4 5 → ¬ W m 424 3 4 → W m 424 2 4 → W m 424 2 5 → False :=
  fun a0 a1 a2 a3 => G2 424 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c349 : E m 2 4 5 → W m 424 3 5 → ¬ W m 424 2 4 → ¬ W m 424 2 5 → False :=
  fun a0 a1 a2 a3 => G5 424 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c350 : E m 2 4 6 → W m 424 3 6 → ¬ W m 424 2 4 → ¬ W m 424 2 6 → False :=
  fun a0 a1 a2 a3 => G5 424 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c351 : E m 2 5 6 → W m 424 3 5 → ¬ W m 424 2 5 → False :=
  fun a0 a1 a2 => G0 424 2 5 6 lt56 lt69 a0 a1 a2

theorem c352 : E m 2 5 6 → W m 424 3 5 → ¬ W m 424 2 6 → False :=
  fun a0 a1 a2 => G1 424 2 5 6 lt56 lt69 a0 a1 a2

theorem c353 : W m 424 2 4 → ¬ W m 424 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b1 (t := 2) (drops (r := 424) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c354 : ¬ W m 424 2 5 → W m 424 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b25 (t := 2) (rises (r := 424) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c355 : ¬ W m 424 2 6 → W m 424 3 6 → ¬ E m 2 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b24 (t := 2) (rises (r := 424) (i := 6) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c356 : E m 3 3 4 → W m 424 3 3 → False :=
  fun a0 a1 => G3 424 3 3 4 lt34 lt49 a0 (f18 h) a1

theorem c357 : E m 3 3 4 → W m 424 3 4 → False :=
  fun a0 a1 => G4 424 3 3 4 lt34 lt49 a0 (f18 h) a1

theorem c358 : E m 3 5 6 → ¬ W m 424 3 6 → False :=
  fun a0 a1 => G1 424 3 5 6 lt56 lt69 a0 (f19 h) a1

theorem c359 : W m 424 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b1 (t := 3) (drops (r := 424) (i := 4) (b := 6) (by decide) (by decide) a0 (f18 h)) a1 a2

theorem c360 : ¬ W m 424 3 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 => b25 (t := 3) (rises (r := 424) (i := 5) (b := 3) (by decide) (by decide) a0 (f19 h)) a1 a2

theorem c361 : E m 0 4 7 → ¬ W m 144 1 4 → False :=
  fun a0 a1 => G2 144 0 4 7 lt47 lt79 a0 a1 rfl rfl

theorem c362 : E m 0 5 7 → ¬ W m 144 1 7 → False :=
  fun a0 a1 => G4 144 0 5 7 lt57 lt79 a0 a1 rfl

theorem c363 : E m 0 6 7 → ¬ W m 144 1 7 → False :=
  fun a0 a1 => G4 144 0 6 7 lt67 lt79 a0 a1 rfl

theorem c364 : ¬ W m 144 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → ¬ E m 0 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 0) (drops (r := 144) (i := 4) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c365 : ¬ W m 144 1 7 → ¬ E m 0 7 8 → False :=
  fun a0 a1 => b26 (t := 0) (drops (r := 144) (i := 7) (b := 8) (by decide) (by decide) rfl a0) a1

theorem c366 : E m 1 4 5 → ¬ W m 144 2 5 → W m 144 1 4 → False :=
  fun a0 a1 a2 => G3 144 1 4 5 lt45 lt59 a0 a1 a2

theorem c367 : E m 1 4 6 → ¬ W m 144 2 6 → W m 144 1 4 → False :=
  fun a0 a1 a2 => G3 144 1 4 6 lt46 lt69 a0 a1 a2

theorem c368 : E m 1 4 7 → ¬ W m 144 2 4 → W m 144 1 4 → W m 144 1 7 → False :=
  fun a0 a1 a2 a3 => G2 144 1 4 7 lt47 lt79 a0 a1 a2 a3

theorem c369 : W m 144 1 4 → ¬ W m 144 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b10 (t := 1) (drops (r := 144) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c370 : E m 2 4 5 → ¬ W m 144 3 5 → W m 144 2 4 → False :=
  fun a0 a1 a2 => G3 144 2 4 5 lt45 lt59 a0 a1 a2

theorem c371 : W m 144 2 5 → ¬ W m 144 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → ¬ E m 2 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b11 (t := 2) (drops (r := 144) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c372 : W m 144 2 6 → ¬ W m 144 3 6 → ¬ E m 2 6 7 → ¬ E m 2 6 8 → False :=
  fun a0 a1 a2 a3 => b15 (t := 2) (drops (r := 144) (i := 6) (b := 8) (by decide) (by decide) a0 a1) a2 a3

theorem c373 : E m 3 5 6 → W m 144 3 5 → False :=
  fun a0 a1 => G3 144 3 5 6 lt56 lt69 a0 (f20 h) a1

theorem c374 : E m 3 5 6 → W m 144 3 6 → False :=
  fun a0 a1 => G4 144 3 5 6 lt56 lt69 a0 (f20 h) a1

theorem c375 : ¬ W m 320 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b19 (t := 0) (drops (r := 320) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c376 : W m 320 1 6 → ¬ W m 320 2 6 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 => b19 (t := 1) (drops (r := 320) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c377 : W m 320 2 6 → ¬ W m 320 3 6 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 => b19 (t := 2) (drops (r := 320) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c378 : W m 320 3 6 → ¬ E m 3 6 7 → False :=
  fun a0 a1 => b19 (t := 3) (drops (r := 320) (i := 6) (b := 7) (by decide) (by decide) a0 (f21 h)) a1

theorem c379 : E m 0 3 4 → ¬ W m 440 1 4 → False :=
  fun a0 a1 => G3 440 0 3 4 lt34 lt49 a0 a1 rfl

theorem c380 : E m 0 5 6 → W m 440 1 5 → False :=
  fun a0 a1 => G1 440 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c381 : ¬ W m 440 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b0 (t := 0) (drops (r := 440) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c382 : W m 440 1 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 => b24 (t := 0) (rises (r := 440) (i := 6) (b := 3) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c383 : E m 1 4 5 → W m 440 2 4 → ¬ W m 440 1 5 → False :=
  fun a0 a1 a2 => G1 440 1 4 5 lt45 lt59 a0 a1 a2

theorem c384 : E m 1 4 5 → ¬ W m 440 2 4 → W m 440 1 4 → W m 440 1 5 → False :=
  fun a0 a1 a2 a3 => G2 440 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c385 : E m 1 4 6 → W m 440 2 4 → ¬ W m 440 1 6 → False :=
  fun a0 a1 a2 => G1 440 1 4 6 lt46 lt69 a0 a1 a2

theorem c386 : E m 1 5 6 → W m 440 2 5 → ¬ W m 440 1 6 → False :=
  fun a0 a1 a2 => G1 440 1 5 6 lt56 lt69 a0 a1 a2

theorem c387 : W m 440 1 4 → ¬ W m 440 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b1 (t := 1) (drops (r := 440) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c388 : ¬ W m 440 1 5 → W m 440 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 => b25 (t := 1) (rises (r := 440) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c389 : E m 2 4 5 → W m 440 3 4 → ¬ W m 440 2 5 → False :=
  fun a0 a1 a2 => G1 440 2 4 5 lt45 lt59 a0 a1 a2

theorem c390 : ¬ W m 440 2 4 → W m 440 3 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b23 (t := 2) (rises (r := 440) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c391 : ¬ W m 440 2 5 → W m 440 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b25 (t := 2) (rises (r := 440) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c392 : E m 3 4 5 → ¬ W m 440 3 5 → False :=
  fun a0 a1 => G1 440 3 4 5 lt45 lt59 a0 (f22 h) a1

theorem c393 : ¬ W m 440 3 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b23 (t := 3) (rises (r := 440) (i := 4) (b := 3) (by decide) (by decide) a0 (f22 h)) a1

theorem c394 : ¬ W m 288 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b17 (t := 0) (drops (r := 288) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c395 : W m 288 1 5 → ¬ W m 288 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → False :=
  fun a0 a1 a2 a3 => b17 (t := 1) (drops (r := 288) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c396 : E m 2 5 6 → ¬ W m 288 3 6 → W m 288 2 5 → False :=
  fun a0 a1 a2 => G3 288 2 5 6 lt56 lt69 a0 a1 a2

theorem c397 : W m 288 3 6 → ¬ E m 3 6 7 → False :=
  fun a0 a1 => b19 (t := 3) (drops (r := 288) (i := 6) (b := 7) (by decide) (by decide) a0 (f23 h)) a1

theorem c398 : E m 0 4 8 → W m 186 1 4 → False :=
  fun a0 a1 => G1 186 0 4 8 lt48 lt89 a0 a1 bitZero

theorem c399 : E m 0 5 8 → W m 186 1 5 → False :=
  fun a0 a1 => G1 186 0 5 8 lt58 lt89 a0 a1 bitZero

theorem c400 : E m 0 6 7 → W m 186 1 6 → False :=
  fun a0 a1 => G0 186 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c401 : E m 1 4 6 → W m 186 2 6 → ¬ W m 186 1 4 → ¬ W m 186 1 6 → False :=
  fun a0 a1 a2 a3 => G5 186 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c402 : E m 1 5 6 → W m 186 2 6 → ¬ W m 186 1 5 → ¬ W m 186 1 6 → False :=
  fun a0 a1 a2 a3 => G5 186 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c403 : ¬ W m 186 1 5 → W m 186 2 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b7 (t := 1) (rises (r := 186) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c404 : E m 2 4 6 → W m 186 3 4 → ¬ W m 186 2 6 → False :=
  fun a0 a1 a2 => G1 186 2 4 6 lt46 lt69 a0 a1 a2

theorem c405 : E m 2 5 6 → W m 186 3 5 → ¬ W m 186 2 6 → False :=
  fun a0 a1 a2 => G1 186 2 5 6 lt56 lt69 a0 a1 a2

theorem c406 : E m 2 5 7 → W m 186 3 5 → ¬ W m 186 2 5 → False :=
  fun a0 a1 a2 => G0 186 2 5 7 lt57 lt79 a0 a1 a2

theorem c407 : E m 3 4 5 → ¬ W m 186 3 4 → False :=
  fun a0 a1 => G0 186 3 4 5 lt45 lt59 a0 (f24 h) a1

theorem c408 : E m 3 4 5 → ¬ W m 186 3 5 → False :=
  fun a0 a1 => G1 186 3 4 5 lt45 lt59 a0 (f24 h) a1

theorem c409 : E m 0 4 5 → W m 342 1 4 → False :=
  fun a0 a1 => G1 342 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c410 : E m 0 4 7 → W m 342 1 4 → False :=
  fun a0 a1 => G1 342 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c411 : E m 0 5 6 → W m 342 1 5 → False :=
  fun a0 a1 => G0 342 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c412 : W m 342 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b6 (t := 0) (rises (r := 342) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c413 : W m 342 1 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b7 (t := 0) (rises (r := 342) (i := 5) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c414 : E m 1 3 4 → W m 342 2 3 → ¬ W m 342 1 4 → False :=
  fun a0 a1 a2 => G1 342 1 3 4 lt34 lt49 a0 a1 a2

theorem c415 : E m 1 3 4 → W m 342 2 4 → ¬ W m 342 1 3 → ¬ W m 342 1 4 → False :=
  fun a0 a1 a2 a3 => G5 342 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c416 : E m 1 4 5 → W m 342 2 5 → ¬ W m 342 1 4 → ¬ W m 342 1 5 → False :=
  fun a0 a1 a2 a3 => G5 342 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c417 : E m 1 5 7 → W m 342 2 5 → ¬ W m 342 1 5 → False :=
  fun a0 a1 a2 => G0 342 1 5 7 lt57 lt79 a0 a1 a2

theorem c418 : E m 2 3 5 → W m 342 3 5 → ¬ W m 342 2 3 → ¬ W m 342 2 5 → False :=
  fun a0 a1 a2 a3 => G5 342 2 3 5 lt35 lt59 a0 a1 a2 a3

theorem c419 : E m 2 4 7 → W m 342 3 4 → ¬ W m 342 2 4 → False :=
  fun a0 a1 a2 => G0 342 2 4 7 lt47 lt79 a0 a1 a2

theorem c420 : E m 2 5 6 → W m 342 3 5 → ¬ W m 342 2 5 → False :=
  fun a0 a1 a2 => G0 342 2 5 6 lt56 lt69 a0 a1 a2

theorem c421 : E m 3 4 5 → ¬ W m 342 3 4 → False :=
  fun a0 a1 => G0 342 3 4 5 lt45 lt59 a0 (f25 h) a1

theorem c422 : E m 3 4 5 → ¬ W m 342 3 5 → False :=
  fun a0 a1 => G1 342 3 4 5 lt45 lt59 a0 (f25 h) a1

theorem c423 : E m 0 4 7 → W m 374 1 4 → False :=
  fun a0 a1 => G1 374 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c424 : E m 0 6 7 → W m 374 1 6 → False :=
  fun a0 a1 => G1 374 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c425 : W m 374 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b6 (t := 0) (rises (r := 374) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c426 : E m 1 3 6 → W m 374 2 6 → ¬ W m 374 1 3 → ¬ W m 374 1 6 → False :=
  fun a0 a1 a2 a3 => G5 374 1 3 6 lt36 lt69 a0 a1 a2 a3

theorem c427 : E m 1 4 6 → W m 374 2 4 → ¬ W m 374 1 4 → False :=
  fun a0 a1 a2 => G0 374 1 4 6 lt46 lt69 a0 a1 a2

theorem c428 : E m 2 4 5 → W m 374 3 4 → ¬ W m 374 2 4 → False :=
  fun a0 a1 a2 => G0 374 2 4 5 lt45 lt59 a0 a1 a2

theorem c429 : E m 2 4 6 → W m 374 3 4 → ¬ W m 374 2 6 → False :=
  fun a0 a1 a2 => G1 374 2 4 6 lt46 lt69 a0 a1 a2

theorem c430 : E m 3 3 4 → ¬ W m 374 3 4 → False :=
  fun a0 a1 => G1 374 3 3 4 lt34 lt49 a0 (f26 h) a1

theorem c431 : E m 0 4 5 → ¬ W m 368 1 4 → False :=
  fun a0 a1 => G2 368 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c432 : E m 0 4 6 → ¬ W m 368 1 4 → False :=
  fun a0 a1 => G2 368 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c433 : E m 0 5 6 → ¬ W m 368 1 5 → False :=
  fun a0 a1 => G2 368 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c434 : E m 0 5 6 → ¬ W m 368 1 6 → False :=
  fun a0 a1 => G3 368 0 5 6 lt56 lt69 a0 a1 rfl

theorem c435 : ¬ W m 368 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b16 (t := 0) (drops (r := 368) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c436 : ¬ W m 368 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b17 (t := 0) (drops (r := 368) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c437 : ¬ W m 368 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b19 (t := 0) (drops (r := 368) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c438 : W m 368 1 7 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 a3 => b18 (t := 0) (rises (r := 368) (i := 7) (b := 4) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c439 : E m 1 4 5 → ¬ W m 368 2 4 → W m 368 1 4 → W m 368 1 5 → False :=
  fun a0 a1 a2 a3 => G2 368 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c440 : E m 1 4 6 → ¬ W m 368 2 4 → W m 368 1 4 → W m 368 1 6 → False :=
  fun a0 a1 a2 a3 => G2 368 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c441 : E m 1 5 7 → W m 368 2 5 → ¬ W m 368 1 7 → False :=
  fun a0 a1 a2 => G1 368 1 5 7 lt57 lt79 a0 a1 a2

theorem c442 : W m 368 1 5 → ¬ W m 368 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → False :=
  fun a0 a1 a2 a3 => b17 (t := 1) (drops (r := 368) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c443 : E m 2 4 5 → ¬ W m 368 3 4 → W m 368 2 4 → W m 368 2 5 → False :=
  fun a0 a1 a2 a3 => G2 368 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c444 : W m 368 2 4 → ¬ W m 368 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b16 (t := 2) (drops (r := 368) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c445 : ¬ W m 368 2 5 → W m 368 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b27 (t := 2) (rises (r := 368) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c446 : W m 368 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → ¬ E m 3 4 7 → False :=
  fun a0 a1 a2 a3 => b16 (t := 3) (drops (r := 368) (i := 4) (b := 7) (by decide) (by decide) a0 (f27 h)) a1 a2 a3

theorem c447 : ¬ W m 368 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b27 (t := 3) (rises (r := 368) (i := 5) (b := 4) (by decide) (by decide) a0 (f28 h)) a1

theorem c448 : ¬ W m 464 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b28 (t := 0) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c449 : W m 464 1 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b27 (t := 0) (rises (r := 464) (i := 5) (b := 4) (by decide) (by decide) bitZero a0) a1

theorem c450 : W m 464 1 4 → ¬ W m 464 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b28 (t := 1) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c451 : ¬ W m 464 1 5 → W m 464 2 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b27 (t := 1) (rises (r := 464) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c452 : E m 2 4 5 → W m 464 3 4 → ¬ W m 464 2 5 → False :=
  fun a0 a1 a2 => G1 464 2 4 5 lt45 lt59 a0 a1 a2

theorem c453 : W m 464 2 4 → ¬ W m 464 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b28 (t := 2) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c454 : W m 464 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b28 (t := 3) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 (f29 h)) a1

theorem c455 : E m 0 4 5 → ¬ W m 336 1 5 → False :=
  fun a0 a1 => G3 336 0 4 5 lt45 lt59 a0 a1 rfl

theorem c456 : E m 0 4 6 → ¬ W m 336 1 4 → False :=
  fun a0 a1 => G2 336 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c457 : E m 0 4 6 → ¬ W m 336 1 6 → False :=
  fun a0 a1 => G3 336 0 4 6 lt46 lt69 a0 a1 rfl

theorem c458 : E m 0 4 7 → W m 336 1 4 → False :=
  fun a0 a1 => G1 336 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c459 : E m 0 5 6 → ¬ W m 336 1 6 → False :=
  fun a0 a1 => G4 336 0 5 6 lt56 lt69 a0 a1 rfl

theorem c460 : ¬ W m 336 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b16 (t := 0) (drops (r := 336) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c461 : ¬ W m 336 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b19 (t := 0) (drops (r := 336) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c462 : E m 1 4 6 → ¬ W m 336 2 4 → W m 336 1 4 → W m 336 1 6 → False :=
  fun a0 a1 a2 a3 => G2 336 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c463 : E m 1 5 6 → ¬ W m 336 2 5 → W m 336 1 5 → W m 336 1 6 → False :=
  fun a0 a1 a2 a3 => G2 336 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c464 : W m 336 1 4 → ¬ W m 336 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b16 (t := 1) (drops (r := 336) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c465 : W m 336 1 5 → ¬ W m 336 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → False :=
  fun a0 a1 a2 a3 => b17 (t := 1) (drops (r := 336) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c466 : W m 336 1 6 → ¬ W m 336 2 6 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 => b19 (t := 1) (drops (r := 336) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c467 : E m 2 4 6 → ¬ W m 336 3 4 → W m 336 2 4 → W m 336 2 6 → False :=
  fun a0 a1 a2 a3 => G2 336 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c468 : E m 2 5 6 → ¬ W m 336 3 5 → W m 336 2 5 → W m 336 2 6 → False :=
  fun a0 a1 a2 a3 => G2 336 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c469 : W m 336 2 4 → ¬ W m 336 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b16 (t := 2) (drops (r := 336) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c470 : W m 336 2 5 → ¬ W m 336 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → False :=
  fun a0 a1 a2 a3 => b17 (t := 2) (drops (r := 336) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c471 : E m 3 4 5 → W m 336 3 4 → False :=
  fun a0 a1 => G3 336 3 4 5 lt45 lt59 a0 (f30 h) a1

theorem c472 : E m 3 4 5 → W m 336 3 5 → False :=
  fun a0 a1 => G4 336 3 4 5 lt45 lt59 a0 (f30 h) a1

theorem c473 : E m 0 4 6 → W m 443 1 4 → False :=
  fun a0 a1 => G1 443 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c474 : E m 0 5 6 → W m 443 1 5 → False :=
  fun a0 a1 => G1 443 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c475 : E m 1 4 5 → W m 443 2 4 → ¬ W m 443 1 4 → False :=
  fun a0 a1 a2 => G0 443 1 4 5 lt45 lt59 a0 a1 a2

theorem c476 : E m 1 4 5 → W m 443 2 4 → ¬ W m 443 1 5 → False :=
  fun a0 a1 a2 => G1 443 1 4 5 lt45 lt59 a0 a1 a2

theorem c477 : ¬ W m 443 1 4 → W m 443 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b13 (t := 1) (rises (r := 443) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c478 : E m 2 2 4 → W m 443 3 2 → ¬ W m 443 2 4 → False :=
  fun a0 a1 a2 => G1 443 2 2 4 lt24 lt49 a0 a1 a2

theorem c479 : E m 2 3 4 → W m 443 3 3 → ¬ W m 443 2 4 → False :=
  fun a0 a1 a2 => G1 443 2 3 4 lt34 lt49 a0 a1 a2

theorem c480 : E m 3 2 3 → ¬ W m 443 3 3 → False :=
  fun a0 a1 => G1 443 3 2 3 lt23 lt39 a0 (f31 h) a1

theorem c481 : E m 3 2 5 → ¬ W m 443 3 2 → False :=
  fun a0 a1 => G0 443 3 2 5 lt25 lt59 a0 (f31 h) a1

theorem c482 : E m 0 5 6 → ¬ W m 352 1 5 → False :=
  fun a0 a1 => G2 352 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c483 : E m 0 6 7 → W m 352 1 6 → False :=
  fun a0 a1 => G1 352 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c484 : ¬ W m 352 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b17 (t := 0) (drops (r := 352) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c485 : ¬ W m 352 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b19 (t := 0) (drops (r := 352) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c486 : W m 352 1 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 => b29 (t := 0) (rises (r := 352) (i := 7) (b := 5) (by decide) (by decide) bitZero a0) a1 a2

theorem c487 : E m 1 5 6 → ¬ W m 352 2 5 → W m 352 1 5 → W m 352 1 6 → False :=
  fun a0 a1 a2 a3 => G2 352 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c488 : E m 1 6 7 → W m 352 2 6 → ¬ W m 352 1 7 → False :=
  fun a0 a1 a2 => G1 352 1 6 7 lt67 lt79 a0 a1 a2

theorem c489 : W m 352 1 5 → ¬ W m 352 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → False :=
  fun a0 a1 a2 a3 => b17 (t := 1) (drops (r := 352) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c490 : W m 352 1 6 → ¬ W m 352 2 6 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 => b19 (t := 1) (drops (r := 352) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c491 : ¬ W m 352 1 6 → W m 352 2 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b30 (t := 1) (rises (r := 352) (i := 6) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c492 : E m 2 5 6 → ¬ W m 352 3 5 → W m 352 2 5 → W m 352 2 6 → False :=
  fun a0 a1 a2 a3 => G2 352 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c493 : W m 352 2 5 → ¬ W m 352 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → False :=
  fun a0 a1 a2 a3 => b17 (t := 2) (drops (r := 352) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c494 : ¬ W m 352 2 6 → W m 352 3 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b30 (t := 2) (rises (r := 352) (i := 6) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c495 : W m 352 3 5 → ¬ E m 3 5 6 → ¬ E m 3 5 7 → False :=
  fun a0 a1 a2 => b17 (t := 3) (drops (r := 352) (i := 5) (b := 7) (by decide) (by decide) a0 (f32 h)) a1 a2

theorem c496 : ¬ W m 352 3 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b30 (t := 3) (rises (r := 352) (i := 6) (b := 5) (by decide) (by decide) a0 (f33 h)) a1

theorem c497 : E m 0 3 4 → W m 483 1 4 → False :=
  fun a0 a1 => G5 483 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c498 : ¬ W m 483 1 4 → W m 483 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b13 (t := 1) (rises (r := 483) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c499 : E m 2 3 4 → W m 483 3 3 → ¬ W m 483 2 4 → False :=
  fun a0 a1 a2 => G1 483 2 3 4 lt34 lt49 a0 a1 a2

theorem c500 : ¬ W m 483 2 4 → W m 483 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b13 (t := 2) (rises (r := 483) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c501 : E m 3 3 4 → ¬ W m 483 3 3 → False :=
  fun a0 a1 => G0 483 3 3 4 lt34 lt49 a0 (f34 h) a1

theorem c502 : E m 3 3 4 → ¬ W m 483 3 4 → False :=
  fun a0 a1 => G1 483 3 3 4 lt34 lt49 a0 (f34 h) a1

theorem c503 : E m 0 3 6 → W m 446 1 3 → False :=
  fun a0 a1 => G1 446 0 3 6 lt36 lt69 a0 a1 bitZero

theorem c504 : E m 1 2 3 → W m 446 2 2 → ¬ W m 446 1 3 → False :=
  fun a0 a1 a2 => G1 446 1 2 3 lt23 lt39 a0 a1 a2

theorem c505 : ¬ W m 446 2 2 → W m 446 3 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b31 (t := 2) (rises (r := 446) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c506 : ¬ W m 446 3 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b31 (t := 3) (rises (r := 446) (i := 2) (b := 1) (by decide) (by decide) a0 (f35 h)) a1

theorem c507 : E m 0 3 4 → W m 419 1 3 → False :=
  fun a0 a1 => G0 419 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c508 : E m 0 3 4 → W m 419 1 4 → False :=
  fun a0 a1 => G5 419 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c509 : E m 0 5 6 → W m 419 1 5 → False :=
  fun a0 a1 => G1 419 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c510 : E m 1 3 4 → W m 419 2 4 → ¬ W m 419 1 3 → ¬ W m 419 1 4 → False :=
  fun a0 a1 a2 a3 => G5 419 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c511 : E m 1 4 5 → W m 419 2 5 → ¬ W m 419 1 4 → ¬ W m 419 1 5 → False :=
  fun a0 a1 a2 a3 => G5 419 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c512 : E m 2 4 6 → W m 419 3 4 → ¬ W m 419 2 4 → False :=
  fun a0 a1 a2 => G0 419 2 4 6 lt46 lt69 a0 a1 a2

theorem c513 : ¬ W m 419 2 5 → W m 419 3 5 → ¬ E m 2 0 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b14 (t := 2) (rises (r := 419) (i := 5) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c514 : E m 3 4 5 → ¬ W m 419 3 4 → False :=
  fun a0 a1 => G0 419 3 4 5 lt45 lt59 a0 (f36 h) a1

theorem c515 : E m 3 5 6 → ¬ W m 419 3 5 → False :=
  fun a0 a1 => G0 419 3 5 6 lt56 lt69 a0 (f37 h) a1

theorem c516 : E m 0 4 6 → ¬ W m 340 1 4 → False :=
  fun a0 a1 => G2 340 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c517 : E m 0 4 6 → ¬ W m 340 1 6 → False :=
  fun a0 a1 => G3 340 0 4 6 lt46 lt69 a0 a1 rfl

theorem c518 : E m 1 4 6 → ¬ W m 340 2 4 → W m 340 1 4 → W m 340 1 6 → False :=
  fun a0 a1 a2 a3 => G2 340 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c519 : E m 2 2 4 → ¬ W m 340 3 4 → W m 340 2 4 → False :=
  fun a0 a1 a2 => G4 340 2 2 4 lt24 lt49 a0 a1 a2

theorem c520 : E m 3 3 4 → W m 340 3 4 → False :=
  fun a0 a1 => G4 340 3 3 4 lt34 lt49 a0 (f38 h) a1

theorem c521 : E m 0 2 3 → W m 467 1 3 → False :=
  fun a0 a1 => G5 467 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c522 : E m 0 4 5 → W m 467 1 4 → False :=
  fun a0 a1 => G1 467 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c523 : E m 1 3 4 → W m 467 2 4 → ¬ W m 467 1 3 → ¬ W m 467 1 4 → False :=
  fun a0 a1 a2 a3 => G5 467 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c524 : E m 2 4 5 → W m 467 3 4 → ¬ W m 467 2 4 → False :=
  fun a0 a1 a2 => G0 467 2 4 5 lt45 lt59 a0 a1 a2

theorem c525 : E m 3 3 4 → ¬ W m 467 3 4 → False :=
  fun a0 a1 => G1 467 3 3 4 lt34 lt49 a0 (f39 h) a1

theorem c526 : E m 0 2 3 → ¬ W m 468 1 3 → False :=
  fun a0 a1 => G3 468 0 2 3 lt23 lt39 a0 a1 rfl

theorem c527 : ¬ W m 468 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b28 (t := 0) (drops (r := 468) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c528 : E m 1 3 4 → ¬ W m 468 2 3 → W m 468 1 3 → W m 468 1 4 → False :=
  fun a0 a1 a2 a3 => G2 468 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c529 : E m 1 3 4 → ¬ W m 468 2 4 → W m 468 1 4 → False :=
  fun a0 a1 a2 => G4 468 1 3 4 lt34 lt49 a0 a1 a2

theorem c530 : E m 2 4 5 → ¬ W m 468 3 5 → W m 468 2 4 → False :=
  fun a0 a1 a2 => G3 468 2 4 5 lt45 lt59 a0 a1 a2

theorem c531 : W m 468 2 3 → ¬ W m 468 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b32 (t := 2) (drops (r := 468) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c532 : E m 3 3 5 → W m 468 3 3 → W m 468 3 5 → False :=
  fun a0 a1 a2 => G2 468 3 3 5 lt35 lt59 a0 (f40 h) a1 a2

theorem c533 : W m 468 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b32 (t := 3) (drops (r := 468) (i := 3) (b := 5) (by decide) (by decide) a0 (f40 h)) a1 a2

theorem c534 : E m 0 3 6 → W m 444 1 3 → False :=
  fun a0 a1 => G1 444 0 3 6 lt36 lt69 a0 a1 bitZero

theorem c535 : E m 0 4 6 → W m 444 1 4 → False :=
  fun a0 a1 => G1 444 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c536 : E m 0 5 6 → W m 444 1 5 → False :=
  fun a0 a1 => G1 444 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c537 : W m 444 1 6 → ¬ E m 0 2 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 a4 => b33 (t := 0) (rises (r := 444) (i := 6) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c538 : E m 1 3 4 → W m 444 2 3 → ¬ W m 444 1 4 → False :=
  fun a0 a1 a2 => G1 444 1 3 4 lt34 lt49 a0 a1 a2

theorem c539 : E m 1 4 5 → W m 444 2 4 → ¬ W m 444 1 4 → False :=
  fun a0 a1 a2 => G0 444 1 4 5 lt45 lt59 a0 a1 a2

theorem c540 : E m 1 4 5 → W m 444 2 4 → ¬ W m 444 1 5 → False :=
  fun a0 a1 a2 => G1 444 1 4 5 lt45 lt59 a0 a1 a2

theorem c541 : E m 1 4 6 → W m 444 2 4 → ¬ W m 444 1 4 → False :=
  fun a0 a1 a2 => G0 444 1 4 6 lt46 lt69 a0 a1 a2

theorem c542 : E m 1 5 6 → W m 444 2 5 → ¬ W m 444 1 6 → False :=
  fun a0 a1 a2 => G1 444 1 5 6 lt56 lt69 a0 a1 a2

theorem c543 : ¬ W m 444 1 3 → W m 444 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b3 (t := 1) (rises (r := 444) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c544 : ¬ W m 444 1 4 → W m 444 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b4 (t := 1) (rises (r := 444) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c545 : E m 2 3 4 → W m 444 3 3 → ¬ W m 444 2 4 → False :=
  fun a0 a1 a2 => G1 444 2 3 4 lt34 lt49 a0 a1 a2

theorem c546 : E m 2 4 5 → W m 444 3 4 → ¬ W m 444 2 4 → False :=
  fun a0 a1 a2 => G0 444 2 4 5 lt45 lt59 a0 a1 a2

theorem c547 : E m 2 4 5 → W m 444 3 4 → ¬ W m 444 2 5 → False :=
  fun a0 a1 a2 => G1 444 2 4 5 lt45 lt59 a0 a1 a2

theorem c548 : ¬ W m 444 2 3 → W m 444 3 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b3 (t := 2) (rises (r := 444) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c549 : ¬ W m 444 2 4 → W m 444 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b4 (t := 2) (rises (r := 444) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c550 : E m 3 3 4 → ¬ W m 444 3 4 → False :=
  fun a0 a1 => G1 444 3 3 4 lt34 lt49 a0 (f41 h) a1

theorem c551 : ¬ W m 444 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b3 (t := 3) (rises (r := 444) (i := 3) (b := 2) (by decide) (by decide) a0 (f41 h)) a1

theorem c552 : E m 0 1 2 → ¬ W m 258 1 2 → False :=
  fun a0 a1 => G3 258 0 1 2 lt12 lt29 a0 a1 rfl

theorem c553 : E m 0 1 3 → ¬ W m 258 1 3 → False :=
  fun a0 a1 => G3 258 0 1 3 lt13 lt39 a0 a1 rfl

theorem c554 : E m 0 1 6 → ¬ W m 258 1 6 → False :=
  fun a0 a1 => G3 258 0 1 6 lt16 lt69 a0 a1 rfl

theorem c555 : E m 1 2 4 → ¬ W m 258 2 4 → W m 258 1 2 → False :=
  fun a0 a1 a2 => G3 258 1 2 4 lt24 lt49 a0 a1 a2

theorem c556 : E m 1 3 5 → ¬ W m 258 2 5 → W m 258 1 3 → False :=
  fun a0 a1 a2 => G3 258 1 3 5 lt35 lt59 a0 a1 a2

theorem c557 : E m 1 3 6 → ¬ W m 258 2 6 → W m 258 1 3 → False :=
  fun a0 a1 a2 => G3 258 1 3 6 lt36 lt69 a0 a1 a2

theorem c558 : E m 1 3 6 → ¬ W m 258 2 6 → W m 258 1 6 → False :=
  fun a0 a1 a2 => G4 258 1 3 6 lt36 lt69 a0 a1 a2

theorem c559 : E m 2 4 5 → ¬ W m 258 3 5 → W m 258 2 4 → False :=
  fun a0 a1 a2 => G3 258 2 4 5 lt45 lt59 a0 a1 a2

theorem c560 : E m 2 4 5 → ¬ W m 258 3 5 → W m 258 2 5 → False :=
  fun a0 a1 a2 => G4 258 2 4 5 lt45 lt59 a0 a1 a2

theorem c561 : E m 2 4 6 → ¬ W m 258 3 6 → W m 258 2 6 → False :=
  fun a0 a1 a2 => G4 258 2 4 6 lt46 lt69 a0 a1 a2

theorem c562 : E m 3 5 6 → W m 258 3 5 → False :=
  fun a0 a1 => G3 258 3 5 6 lt56 lt69 a0 (f42 h) a1

theorem c563 : E m 3 5 6 → W m 258 3 6 → False :=
  fun a0 a1 => G4 258 3 5 6 lt56 lt69 a0 (f42 h) a1

theorem c564 : E m 0 4 6 → W m 442 1 4 → False :=
  fun a0 a1 => G1 442 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c565 : W m 442 1 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b31 (t := 0) (rises (r := 442) (i := 2) (b := 1) (by decide) (by decide) bitZero a0) a1

theorem c566 : E m 1 2 4 → W m 442 2 4 → ¬ W m 442 1 2 → ¬ W m 442 1 4 → False :=
  fun a0 a1 a2 a3 => G5 442 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c567 : E m 2 4 5 → W m 442 3 4 → ¬ W m 442 2 4 → False :=
  fun a0 a1 a2 => G0 442 2 4 5 lt45 lt59 a0 a1 a2

theorem c568 : E m 3 3 4 → ¬ W m 442 3 4 → False :=
  fun a0 a1 => G1 442 3 3 4 lt34 lt49 a0 (f43 h) a1

theorem c569 : E m 0 4 5 → W m 471 1 4 → False :=
  fun a0 a1 => G1 471 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c570 : ¬ W m 471 1 4 → W m 471 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b13 (t := 1) (rises (r := 471) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c571 : E m 2 3 4 → W m 471 3 3 → ¬ W m 471 2 4 → False :=
  fun a0 a1 a2 => G1 471 2 3 4 lt34 lt49 a0 a1 a2

theorem c572 : E m 3 2 3 → ¬ W m 471 3 3 → False :=
  fun a0 a1 => G1 471 3 2 3 lt23 lt39 a0 (f44 h) a1

theorem c573 : E m 0 3 4 → W m 450 1 4 → False :=
  fun a0 a1 => G5 450 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c574 : E m 0 4 5 → W m 450 1 5 → False :=
  fun a0 a1 => G5 450 0 4 5 lt45 lt59 a0 a1 bitZero bitZero

theorem c575 : W m 450 1 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b7 (t := 0) (rises (r := 450) (i := 5) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c576 : E m 1 4 5 → W m 450 2 5 → ¬ W m 450 1 4 → ¬ W m 450 1 5 → False :=
  fun a0 a1 a2 a3 => G5 450 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c577 : ¬ W m 450 1 5 → W m 450 2 5 → ¬ E m 1 1 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b7 (t := 1) (rises (r := 450) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c578 : ¬ W m 450 2 5 → W m 450 3 5 → ¬ E m 2 1 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b7 (t := 2) (rises (r := 450) (i := 5) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c579 : ¬ W m 450 3 5 → ¬ E m 3 1 5 → ¬ E m 3 2 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b7 (t := 3) (rises (r := 450) (i := 5) (b := 1) (by decide) (by decide) a0 (f45 h)) a1 a2 a3 a4

theorem c580 : E m 0 4 5 → ¬ W m 48 1 4 → False :=
  fun a0 a1 => G2 48 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c581 : E m 0 5 6 → ¬ W m 48 1 6 → False :=
  fun a0 a1 => G3 48 0 5 6 lt56 lt69 a0 a1 rfl

theorem c582 : ¬ W m 48 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → ¬ E m 0 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 0) (drops (r := 48) (i := 4) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c583 : ¬ W m 48 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → ¬ E m 0 5 8 → False :=
  fun a0 a1 a2 a3 => b11 (t := 0) (drops (r := 48) (i := 5) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c584 : E m 1 4 5 → ¬ W m 48 2 4 → W m 48 1 4 → W m 48 1 5 → False :=
  fun a0 a1 a2 a3 => G2 48 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c585 : E m 1 4 6 → ¬ W m 48 2 4 → W m 48 1 4 → W m 48 1 6 → False :=
  fun a0 a1 a2 a3 => G2 48 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c586 : E m 1 4 6 → ¬ W m 48 2 6 → W m 48 1 4 → False :=
  fun a0 a1 a2 => G3 48 1 4 6 lt46 lt69 a0 a1 a2

theorem c587 : W m 48 1 4 → ¬ W m 48 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → ¬ E m 1 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b10 (t := 1) (drops (r := 48) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c588 : E m 2 4 5 → ¬ W m 48 3 5 → W m 48 2 4 → False :=
  fun a0 a1 a2 => G3 48 2 4 5 lt45 lt59 a0 a1 a2

theorem c589 : E m 2 4 6 → ¬ W m 48 3 6 → W m 48 2 4 → False :=
  fun a0 a1 a2 => G3 48 2 4 6 lt46 lt69 a0 a1 a2

theorem c590 : E m 2 5 6 → ¬ W m 48 3 6 → W m 48 2 6 → False :=
  fun a0 a1 a2 => G4 48 2 5 6 lt56 lt69 a0 a1 a2

theorem c591 : W m 48 2 6 → ¬ W m 48 3 6 → ¬ E m 2 6 7 → ¬ E m 2 6 8 → False :=
  fun a0 a1 a2 a3 => b15 (t := 2) (drops (r := 48) (i := 6) (b := 8) (by decide) (by decide) a0 a1) a2 a3

theorem c592 : E m 3 5 6 → W m 48 3 5 → False :=
  fun a0 a1 => G3 48 3 5 6 lt56 lt69 a0 (f46 h) a1

theorem c593 : E m 3 5 6 → W m 48 3 6 → False :=
  fun a0 a1 => G4 48 3 5 6 lt56 lt69 a0 (f46 h) a1

theorem c594 : E m 0 3 4 → W m 354 1 4 → False :=
  fun a0 a1 => G5 354 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c595 : E m 0 5 7 → W m 354 1 5 → False :=
  fun a0 a1 => G1 354 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c596 : W m 354 1 7 → ¬ E m 0 1 7 → ¬ E m 0 2 7 → ¬ E m 0 3 7 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b34 (t := 0) (rises (r := 354) (i := 7) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5 a6

theorem c597 : E m 1 4 5 → W m 354 2 5 → ¬ W m 354 1 4 → ¬ W m 354 1 5 → False :=
  fun a0 a1 a2 a3 => G5 354 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c598 : E m 1 4 7 → W m 354 2 7 → ¬ W m 354 1 4 → ¬ W m 354 1 7 → False :=
  fun a0 a1 a2 a3 => G5 354 1 4 7 lt47 lt79 a0 a1 a2 a3

theorem c599 : E m 2 5 7 → W m 354 3 5 → ¬ W m 354 2 5 → False :=
  fun a0 a1 a2 => G0 354 2 5 7 lt57 lt79 a0 a1 a2

theorem c600 : E m 2 6 7 → W m 354 3 6 → ¬ W m 354 2 7 → False :=
  fun a0 a1 a2 => G1 354 2 6 7 lt67 lt79 a0 a1 a2

theorem c601 : E m 3 5 6 → ¬ W m 354 3 5 → False :=
  fun a0 a1 => G0 354 3 5 6 lt56 lt69 a0 (f47 h) a1

theorem c602 : E m 3 5 6 → ¬ W m 354 3 6 → False :=
  fun a0 a1 => G1 354 3 5 6 lt56 lt69 a0 (f47 h) a1

theorem c603 : E m 0 4 5 → W m 400 1 4 → False :=
  fun a0 a1 => G1 400 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c604 : E m 0 4 5 → ¬ W m 400 1 5 → False :=
  fun a0 a1 => G3 400 0 4 5 lt45 lt59 a0 a1 rfl

theorem c605 : ¬ W m 400 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b1 (t := 0) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c606 : W m 400 1 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b27 (t := 0) (rises (r := 400) (i := 5) (b := 4) (by decide) (by decide) bitZero a0) a1

theorem c607 : W m 400 1 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 => b20 (t := 0) (rises (r := 400) (i := 6) (b := 4) (by decide) (by decide) bitZero a0) a1 a2

theorem c608 : E m 1 4 5 → W m 400 2 4 → ¬ W m 400 1 5 → False :=
  fun a0 a1 a2 => G1 400 1 4 5 lt45 lt59 a0 a1 a2

theorem c609 : E m 1 4 5 → ¬ W m 400 2 5 → W m 400 1 4 → False :=
  fun a0 a1 a2 => G3 400 1 4 5 lt45 lt59 a0 a1 a2

theorem c610 : E m 1 4 5 → ¬ W m 400 2 5 → W m 400 1 5 → False :=
  fun a0 a1 a2 => G4 400 1 4 5 lt45 lt59 a0 a1 a2

theorem c611 : W m 400 1 4 → ¬ W m 400 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b1 (t := 1) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c612 : ¬ W m 400 1 4 → W m 400 2 4 → False :=
  fun a0 a1 => b35 (t := 1) (rises (r := 400) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c613 : W m 400 1 5 → ¬ W m 400 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b0 (t := 1) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c614 : ¬ W m 400 1 6 → W m 400 2 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 => b20 (t := 1) (rises (r := 400) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c615 : E m 2 4 5 → ¬ W m 400 3 5 → W m 400 2 4 → False :=
  fun a0 a1 a2 => G3 400 2 4 5 lt45 lt59 a0 a1 a2

theorem c616 : E m 2 4 6 → W m 400 3 6 → ¬ W m 400 2 4 → ¬ W m 400 2 6 → False :=
  fun a0 a1 a2 a3 => G5 400 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c617 : E m 2 5 6 → ¬ W m 400 3 6 → W m 400 2 5 → False :=
  fun a0 a1 a2 => G3 400 2 5 6 lt56 lt69 a0 a1 a2

theorem c618 : W m 400 2 4 → ¬ W m 400 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b1 (t := 2) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c619 : ¬ W m 400 2 4 → W m 400 3 4 → False :=
  fun a0 a1 => b35 (t := 2) (rises (r := 400) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c620 : W m 400 2 5 → ¬ W m 400 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b0 (t := 2) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c621 : ¬ W m 400 2 6 → W m 400 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 => b20 (t := 2) (rises (r := 400) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c622 : E m 3 4 5 → W m 400 3 4 → False :=
  fun a0 a1 => G3 400 3 4 5 lt45 lt59 a0 (f48 h) a1

theorem c623 : E m 3 4 5 → W m 400 3 5 → False :=
  fun a0 a1 => G4 400 3 4 5 lt45 lt59 a0 (f48 h) a1

theorem c624 : E m 3 4 6 → ¬ W m 400 3 4 → ¬ W m 400 3 6 → False :=
  fun a0 a1 a2 => G5 400 3 4 6 lt46 lt69 a0 (f49 h) a1 a2

theorem c625 : E m 3 5 6 → W m 400 3 5 → W m 400 3 6 → False :=
  fun a0 a1 a2 => G2 400 3 5 6 lt56 lt69 a0 (f48 h) a1 a2

theorem c626 : W m 400 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b0 (t := 3) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 (f48 h)) a1

theorem c627 : ¬ W m 400 3 6 → ¬ E m 3 4 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 a2 => b20 (t := 3) (rises (r := 400) (i := 6) (b := 4) (by decide) (by decide) a0 (f49 h)) a1 a2

theorem c628 : E m 0 4 5 → ¬ W m 432 1 4 → False :=
  fun a0 a1 => G2 432 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c629 : E m 0 4 5 → ¬ W m 432 1 5 → False :=
  fun a0 a1 => G3 432 0 4 5 lt45 lt59 a0 a1 rfl

theorem c630 : E m 0 5 6 → W m 432 1 5 → False :=
  fun a0 a1 => G1 432 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c631 : ¬ W m 432 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b1 (t := 0) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c632 : ¬ W m 432 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b0 (t := 0) (drops (r := 432) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c633 : W m 432 1 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 => b20 (t := 0) (rises (r := 432) (i := 6) (b := 4) (by decide) (by decide) bitZero a0) a1 a2

theorem c634 : E m 1 4 5 → ¬ W m 432 2 4 → W m 432 1 4 → W m 432 1 5 → False :=
  fun a0 a1 a2 a3 => G2 432 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c635 : E m 1 5 6 → W m 432 2 5 → ¬ W m 432 1 6 → False :=
  fun a0 a1 a2 => G1 432 1 5 6 lt56 lt69 a0 a1 a2

theorem c636 : W m 432 1 4 → ¬ W m 432 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b1 (t := 1) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c637 : W m 432 1 5 → ¬ W m 432 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b0 (t := 1) (drops (r := 432) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c638 : ¬ W m 432 1 5 → W m 432 2 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b27 (t := 1) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c639 : ¬ W m 432 1 6 → W m 432 2 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 => b20 (t := 1) (rises (r := 432) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c640 : E m 2 4 5 → ¬ W m 432 3 4 → W m 432 2 4 → W m 432 2 5 → False :=
  fun a0 a1 a2 a3 => G2 432 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c641 : E m 2 5 6 → W m 432 3 5 → ¬ W m 432 2 6 → False :=
  fun a0 a1 a2 => G1 432 2 5 6 lt56 lt69 a0 a1 a2

theorem c642 : E m 2 5 6 → ¬ W m 432 3 6 → W m 432 2 5 → False :=
  fun a0 a1 a2 => G3 432 2 5 6 lt56 lt69 a0 a1 a2

theorem c643 : W m 432 2 4 → ¬ W m 432 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b1 (t := 2) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c644 : ¬ W m 432 2 5 → W m 432 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b27 (t := 2) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c645 : ¬ W m 432 2 6 → W m 432 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 => b20 (t := 2) (rises (r := 432) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c646 : E m 3 4 6 → W m 432 3 4 → W m 432 3 6 → False :=
  fun a0 a1 a2 => G2 432 3 4 6 lt46 lt69 a0 (f50 h) a1 a2

theorem c647 : E m 3 5 6 → ¬ W m 432 3 6 → False :=
  fun a0 a1 => G1 432 3 5 6 lt56 lt69 a0 (f51 h) a1

theorem c648 : W m 432 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b1 (t := 3) (drops (r := 432) (i := 4) (b := 6) (by decide) (by decide) a0 (f50 h)) a1 a2

theorem c649 : ¬ W m 432 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b27 (t := 3) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 (f51 h)) a1

theorem c650 : E m 0 3 4 → ¬ W m 168 1 4 → False :=
  fun a0 a1 => G3 168 0 3 4 lt34 lt49 a0 a1 rfl

theorem c651 : E m 0 5 6 → ¬ W m 168 1 6 → False :=
  fun a0 a1 => G3 168 0 5 6 lt56 lt69 a0 a1 rfl

theorem c652 : ¬ W m 168 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → ¬ E m 0 5 8 → False :=
  fun a0 a1 a2 a3 => b11 (t := 0) (drops (r := 168) (i := 5) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c653 : E m 1 4 5 → ¬ W m 168 2 4 → W m 168 1 4 → W m 168 1 5 → False :=
  fun a0 a1 a2 a3 => G2 168 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c654 : E m 1 4 5 → ¬ W m 168 2 5 → W m 168 1 4 → False :=
  fun a0 a1 a2 => G3 168 1 4 5 lt45 lt59 a0 a1 a2

theorem c655 : E m 1 4 6 → ¬ W m 168 2 4 → W m 168 1 4 → W m 168 1 6 → False :=
  fun a0 a1 a2 a3 => G2 168 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c656 : E m 2 3 5 → ¬ W m 168 3 5 → W m 168 2 5 → False :=
  fun a0 a1 a2 => G4 168 2 3 5 lt35 lt59 a0 a1 a2

theorem c657 : E m 2 4 6 → ¬ W m 168 3 6 → W m 168 2 4 → False :=
  fun a0 a1 a2 => G3 168 2 4 6 lt46 lt69 a0 a1 a2

theorem c658 : W m 168 2 4 → ¬ W m 168 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → ¬ E m 2 4 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b10 (t := 2) (drops (r := 168) (i := 4) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c659 : E m 3 4 5 → W m 168 3 4 → False :=
  fun a0 a1 => G3 168 3 4 5 lt45 lt59 a0 (f52 h) a1

theorem c660 : E m 3 5 6 → W m 168 3 5 → W m 168 3 6 → False :=
  fun a0 a1 a2 => G2 168 3 5 6 lt56 lt69 a0 (f52 h) a1 a2

theorem c661 : E m 0 3 4 → W m 488 1 3 → False :=
  fun a0 a1 => G1 488 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c662 : ¬ W m 488 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b36 (t := 0) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c663 : W m 488 1 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b23 (t := 0) (rises (r := 488) (i := 4) (b := 3) (by decide) (by decide) bitZero a0) a1

theorem c664 : E m 1 3 4 → W m 488 2 3 → ¬ W m 488 1 4 → False :=
  fun a0 a1 a2 => G1 488 1 3 4 lt34 lt49 a0 a1 a2

theorem c665 : E m 1 3 4 → ¬ W m 488 2 4 → W m 488 1 3 → False :=
  fun a0 a1 a2 => G3 488 1 3 4 lt34 lt49 a0 a1 a2

theorem c666 : W m 488 1 3 → ¬ W m 488 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b36 (t := 1) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c667 : ¬ W m 488 1 3 → W m 488 2 3 → False :=
  fun a0 a1 => b37 (t := 1) (rises (r := 488) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c668 : E m 2 3 4 → ¬ W m 488 3 3 → W m 488 2 3 → W m 488 2 4 → False :=
  fun a0 a1 a2 a3 => G2 488 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c669 : E m 2 3 4 → ¬ W m 488 3 4 → W m 488 2 3 → False :=
  fun a0 a1 a2 => G3 488 2 3 4 lt34 lt49 a0 a1 a2

theorem c670 : W m 488 2 3 → ¬ W m 488 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b36 (t := 2) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c671 : E m 3 3 4 → W m 488 3 3 → W m 488 3 4 → False :=
  fun a0 a1 a2 => G2 488 3 3 4 lt34 lt49 a0 (f53 h) a1 a2

theorem c672 : W m 488 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b36 (t := 3) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 (f53 h)) a1

theorem c673 : W m 488 3 3 → W m 488 3 4 → False :=
  by
    intro a0 a1
    have u0 := (c671 h · a0 a1)
    exact c672 h a0 u0

theorem c674 : W m 488 2 3 → W m 488 2 4 → ¬ W m 488 3 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c668 h · a2 a0 a1)
    exact c670 h a0 a2 u0

theorem c675 : ¬ E m 1 4 5 → ¬ W m 464 3 4 → ¬ W m 400 3 5 → ¬ W m 176 3 5 → E m 0 3 4 → W m 440 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c9 h a4 ·)
    have u1 := (c8 h a4 ·)
    have u2 := (c7 h a4 ·)
    have u3 := (c10 h a4 ·)
    have u4 := yes (c185 h · u2 u1 u0 u3)
    have u5 := yes (c605 h · u2 u1)
    have u6 := yes (c448 h · u2)
    have u7 := (c2 h a4 ·)
    have u8 := yes (c450 h u6 · a0)
    have u9 := yes (c453 h u8 a1 ·)
    have u10 := (c194 h u9 a3 ·)
    have u11 := (c615 h u9 a2 ·)
    have u12 := yes (c611 h u5 u11 a0 ·)
    have u13 := (c188 h u12 u10 u4 ·)
    have u14 := yes (c385 h u12 a5 ·)
    have u15 := (c182 h · u13)
    exact c382 h u14 u7 u1 u15

theorem c676 : ¬ E m 3 4 5 → ¬ W m 400 3 5 → ¬ W m 176 3 5 → E m 0 3 4 → W m 440 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c7 h a3 ·)
    have u1 := (c8 h a3 ·)
    have u2 := yes (c605 h · u0 u1)
    have u3 := (c454 h · a0)
    have u4 := yes (c649 h · a0)
    have u5 := yes (c675 h · u3 a1 a2 a3 a4)
    have u6 := (c55 h u5 ·)
    have u7 := (c64 h u5 ·)
    have u8 := yes (c383 h u5 a4 ·)
    have u9 := yes (c609 h u5 · u2)
    have u10 := (c380 h · u8)
    have u11 := yes (c620 h u9 a1 ·)
    have u12 := (c633 h · u1 u10)
    have u13 := yes (c641 h u11 u4 ·)
    exact c639 h u12 u13 u6 u7

theorem c677 : E m 1 4 5 → ¬ W m 400 3 5 → E m 0 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c9 h a2 ·)
    have u1 := (c8 h a2 ·)
    have u2 := (c7 h a2 ·)
    have u3 := (c10 h a2 ·)
    have u4 := yes (c247 h · u2 u1 u0 u3)
    have u5 := yes (c313 h · u2 u1 u0)
    have u6 := yes (c605 h · u2 u1)
    have u7 := yes (c248 h a0 · u4)
    have u8 := yes (c314 h a0 · u5)
    have u9 := yes (c609 h a0 · u6)
    have u10 := yes (c620 h u9 a1 ·)
    have u11 := yes (c255 h u10 · u7)
    have u12 := yes (c321 h u10 · u8)
    have u13 := (c262 h · u11)
    exact c330 h u12 u13

theorem c678 : E m 2 5 6 → ¬ E m 2 4 5 → ¬ E m 1 4 5 → ¬ W m 400 3 4 → E m 0 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c9 h a4 ·)
    have u1 := (c8 h a4 ·)
    have u2 := (c7 h a4 ·)
    have u3 := (c10 h a4 ·)
    have u4 := yes (c247 h · u2 u1 u0 u3)
    have u5 := yes (c313 h · u2 u1 u0)
    have u6 := yes (c605 h · u2 u1)
    have u7 := (c105 h · a0)
    have u8 := (c618 h · a3 a1 u7)
    have u9 := yes (c611 h u6 u8 a2 ·)
    have u10 := yes (c249 h u9 · u4)
    have u11 := yes (c315 h u9 · u5)
    have u12 := yes (c256 h a0 · u10)
    have u13 := yes (c322 h a0 · u11)
    have u14 := (c262 h · u12)
    exact c330 h u13 u14

theorem c679 : E m 1 4 6 → ¬ E m 2 6 7 → W m 386 3 6 → ¬ W m 16 3 6 → ¬ E m 2 5 6 → E m 0 3 4 → W m 440 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c9 h a5 ·)
    have u1 := (c8 h a5 ·)
    have u2 := (c7 h a5 ·)
    have u3 := (c10 h a5 ·)
    have u4 := yes (c247 h · u2 u1 u0 u3)
    have u5 := (c135 h a5 ·)
    have u6 := (c2 h a5 ·)
    have u7 := yes (c249 h a0 · u4)
    have u8 := yes (c385 h a0 a6 ·)
    have u9 := yes (c258 h u7 a3 a1 ·)
    have u10 := (c254 h · a3 u7)
    have u11 := yes (c382 h u8 u6 u1 ·)
    have u12 := (c101 h · u9)
    have u13 := (c102 h · u9)
    have u14 := (c104 h · u9)
    have u15 := (c136 h u11 ·)
    have u16 := yes (c141 h · a2 u12 u13 u14 u10 a4)
    exact c138 h a0 u16 u5 u15

theorem c680 : W m 272 3 6 → ¬ E m 3 4 6 → ¬ E m 2 4 5 → ¬ W m 400 3 4 → W m 419 3 4 → W m 451 3 4 → ¬ E m 3 5 6 → E m 0 3 4 → W m 440 2 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c626 h · a6)
    have u1 := (c677 h · u0 a7)
    have u2 := (c678 h · a2 u1 a3 a7)
    have u3 := (c9 h a7 ·)
    have u4 := (c8 h a7 ·)
    have u5 := (c7 h a7 ·)
    have u6 := (c10 h a7 ·)
    have u7 := yes (c247 h · u5 u4 u3 u6)
    have u8 := yes (c313 h · u5 u4 u3)
    have u9 := yes (c605 h · u5 u4)
    have u10 := (c508 h a7 ·)
    have u11 := (c507 h a7 ·)
    have u12 := (c232 h a7 ·)
    have u13 := yes (c330 h a0 ·)
    have u14 := (c124 h · u13)
    have u15 := (c125 h · u13)
    have u16 := (c126 h · u13)
    have u17 := (c262 h u13 ·)
    have u18 := (c329 h u13 a0 ·)
    have u19 := yes (c144 h · u14 u15 u16 a1 a6)
    have u20 := (c326 h · u18)
    have u21 := (c316 h · u20 u8)
    have u22 := (c323 h · a0 u20)
    have u23 := (c679 h · u22 u19 u17 u2 a7 a8)
    have u24 := yes (c611 h u9 · u1 u23)
    have u25 := yes (c618 h u24 a3 a2 ·)
    have u26 := (c79 h · u25)
    have u27 := (c82 h · u25)
    have u28 := (c85 h · u25)
    have u29 := (c253 h u25 u17 ·)
    have u30 := yes (c512 h u25 a4 ·)
    have u31 := yes (c241 h · a5 u26 u27 u28 a9)
    have u32 := yes (c251 h u7 u29 u1 u23 u21 ·)
    have u33 := (c510 h · u30 u11 u10)
    have u34 := (c42 h · u32)
    have u35 := (c46 h · u32)
    have u36 := (c50 h · u32)
    exact c239 h u12 u31 u34 u35 u36 u33

theorem c681 : ¬ E m 1 4 6 → ¬ W m 272 3 6 → ¬ E m 2 4 5 → ¬ E m 1 4 5 → ¬ W m 400 3 4 → W m 419 3 4 → W m 451 3 4 → E m 0 3 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c8 h a7 ·)
    have u1 := (c7 h a7 ·)
    have u2 := (c9 h a7 ·)
    have u3 := yes (c313 h · u1 u0 u2)
    have u4 := yes (c605 h · u1 u0)
    have u5 := (c508 h a7 ·)
    have u6 := (c507 h a7 ·)
    have u7 := (c232 h a7 ·)
    have u8 := yes (c611 h u4 · a3 a0)
    have u9 := yes (c618 h u8 a4 a2 ·)
    have u10 := (c79 h · u9)
    have u11 := (c82 h · u9)
    have u12 := (c85 h · u9)
    have u13 := (c320 h u9 a1 ·)
    have u14 := yes (c512 h u9 a5 ·)
    have u15 := yes (c241 h · a6 u10 u11 u12 a8)
    have u16 := yes (c318 h u3 u13 a3 a0 ·)
    have u17 := (c510 h · u14 u6 u5)
    have u18 := (c41 h · u16)
    have u19 := (c45 h · u16)
    have u20 := (c49 h · u16)
    exact c239 h u7 u15 u18 u19 u20 u17

theorem c682 : ¬ E m 3 4 6 → ¬ E m 2 4 5 → ¬ W m 400 3 4 → W m 419 3 4 → W m 451 3 4 → ¬ E m 3 5 6 → E m 0 3 4 → W m 440 2 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := yes (c496 h · a5)
    have u1 := (c626 h · a5)
    have u2 := (c677 h · u1 a6)
    have u3 := (c678 h · a1 u2 a2 a6)
    have u4 := yes (c494 h · u0 u3)
    have u5 := (c8 h a6 ·)
    have u6 := (c7 h a6 ·)
    have u7 := (c9 h a6 ·)
    have u8 := yes (c313 h · u6 u5 u7)
    have u9 := (c2 h a6 ·)
    have u10 := yes (c286 h · a0 a5)
    have u11 := (c680 h · a0 a1 a2 a3 a4 a5 a6 a7 a8)
    have u12 := yes (c681 h · u11 a1 u2 a2 a3 a4 a6 a8)
    have u13 := (c56 h u12 ·)
    have u14 := (c69 h u12 ·)
    have u15 := (c70 h u12 ·)
    have u16 := yes (c315 h u12 · u8)
    have u17 := yes (c385 h u12 a7 ·)
    have u18 := yes (c491 h · u4 u14)
    have u19 := yes (c325 h u16 u11 ·)
    have u20 := yes (c382 h u17 u9 u5 ·)
    have u21 := (c483 h · u18)
    have u22 := yes (c282 h u19 u10 ·)
    have u23 := (c25 h u20 ·)
    have u24 := (c265 h u20 ·)
    have u25 := (c269 h · u7 u23 u21)
    have u26 := (c274 h · u22 u24 u25)
    exact c278 h u25 u22 u13 u26 u15

theorem c683 : ¬ E m 3 5 6 → ¬ E m 3 5 7 → ¬ E m 3 5 8 → E m 0 3 4 → W m 440 2 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c7 h a3 ·)
    have u1 := (c449 h · u0)
    have u2 := (c202 h · a0 a1 a2)
    have u3 := (c626 h · a0)
    have u4 := yes (c676 h · u3 u2 a3 a4)
    have u5 := yes (c243 h u4 ·)
    have u6 := yes (c514 h u4 ·)
    have u7 := (c622 h u4 ·)
    have u8 := (c677 h · u3 a3)
    have u9 := (c451 h u1 · u8)
    have u10 := yes (c675 h u8 · u3 u2 a3 a4)
    have u11 := (c452 h · u10 u9)
    have u12 := yes (c682 h · u11 u7 u6 u5 a0 a3 a4 a5)
    exact c114 h u4 u12

theorem c684 : E m 1 4 7 → ¬ W m 144 2 4 → E m 3 5 6 → E m 0 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c128 h a2 ·)
    have u1 := (c378 h · u0)
    have u2 := yes (c602 h a2 ·)
    have u3 := (c9 h a3 ·)
    have u4 := (c8 h a3 ·)
    have u5 := (c7 h a3 ·)
    have u6 := (c10 h a3 ·)
    have u7 := yes (c364 h · u5 u4 u3 u6)
    have u8 := (c594 h a3 ·)
    have u9 := (c3 h a3 ·)
    have u10 := (c73 h a0 ·)
    have u11 := (c368 h a0 a1 u7 ·)
    have u12 := (c362 h · u11)
    have u13 := (c363 h · u11)
    have u14 := yes (c365 h u11 ·)
    have u15 := yes (c375 h · u13)
    have u16 := (c32 h · u14)
    have u17 := (c33 h · u14)
    have u18 := yes (c376 h u15 · u10)
    have u19 := (c596 h · u16 u17 u9 u3 u12 u13)
    have u20 := yes (c377 h u18 u1 ·)
    have u21 := (c598 h a0 · u8 u19)
    exact c600 h u20 u2 u21

theorem c685 : ¬ E m 1 4 5 → E m 3 5 6 → E m 0 3 4 → W m 440 2 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c121 h · a1)
    have u1 := (c454 h · u0)
    have u2 := (c592 h a1 ·)
    have u3 := (c373 h a1 ·)
    have u4 := (c327 h a1 ·)
    have u5 := (c9 h a2 ·)
    have u6 := (c8 h a2 ·)
    have u7 := (c7 h a2 ·)
    have u8 := (c10 h a2 ·)
    have u9 := yes (c582 h · u7 u6 u5 u8)
    have u10 := yes (c313 h · u7 u6 u5)
    have u11 := yes (c448 h · u7)
    have u12 := (c2 h a2 ·)
    have u13 := yes (c450 h u11 · a0)
    have u14 := yes (c453 h u13 u1 ·)
    have u15 := (c319 h u14 u4 ·)
    have u16 := (c370 h u14 u3 ·)
    have u17 := (c588 h u14 u2 ·)
    have u18 := (c684 h · u16 a1 a2)
    have u19 := yes (c318 h u10 u15 a0 · u18)
    have u20 := yes (c385 h u19 a3 ·)
    have u21 := (c585 h u19 u17 u9 ·)
    have u22 := yes (c382 h u20 u12 u6 ·)
    exact c581 h u22 u21

theorem c686 : E m 3 5 6 → ¬ W m 168 3 5 → E m 0 3 4 → W m 440 2 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c9 h a2 ·)
    have u1 := (c8 h a2 ·)
    have u2 := (c7 h a2 ·)
    have u3 := (c10 h a2 ·)
    have u4 := yes (c582 h · u2 u1 u0 u3)
    have u5 := yes (c247 h · u2 u1 u0 u3)
    have u6 := yes (c313 h · u2 u1 u0)
    have u7 := yes (c650 h a2 ·)
    have u8 := (c594 h a2 ·)
    have u9 := (c573 h a2 ·)
    have u10 := yes (c331 h a2 ·)
    have u11 := (c232 h a2 ·)
    have u12 := (c1 h a2 ·)
    have u13 := (c115 h · a0)
    have u14 := (c116 h · a0)
    have u15 := (c117 h · a0)
    have u16 := (c120 h · a0)
    have u17 := (c121 h · a0)
    have u18 := (c127 h · a0)
    have u19 := (c259 h a0 ·)
    have u20 := (c260 h a0 ·)
    have u21 := (c327 h a0 ·)
    have u22 := (c593 h a0 ·)
    have u23 := yes (c601 h a0 ·)
    have u24 := yes (c579 h · u14 u15 u16 u17)
    have u25 := yes (c245 h · u13 u14 u15 u16 u17)
    have u26 := (c359 h · u17 u18)
    have u27 := yes (c685 h · a0 a2 a3)
    have u28 := yes (c248 h u27 · u5)
    have u29 := yes (c314 h u27 · u6)
    have u30 := yes (c383 h u27 a3 ·)
    have u31 := yes (c654 h u27 · u7)
    have u32 := (c252 h · u19 u28)
    have u33 := (c255 h · u20 u28)
    have u34 := (c380 h · u30)
    have u35 := (c656 h · a1 u31)
    have u36 := yes (c324 h u29 u21 u33 ·)
    have u37 := yes (c335 h · u34)
    have u38 := (c92 h · u36)
    have u39 := (c94 h · u36)
    have u40 := (c96 h · u36)
    have u41 := yes (c599 h u36 u23 ·)
    have u42 := yes (c338 h u27 · u10 u37)
    have u43 := yes (c242 h · u25 u38 u39 u40 u35 u32)
    have u44 := yes (c578 h · u24 u39 u40 u35 u32)
    have u45 := yes (c597 h u27 u41 u8 ·)
    have u46 := yes (c353 h u42 u26 u32 ·)
    have u47 := yes (c238 h u27 u43 u11 ·)
    have u48 := yes (c576 h u27 u44 u9 ·)
    have u49 := (c595 h · u45)
    have u50 := (c589 h u46 u22 ·)
    have u51 := (c231 h · u47)
    have u52 := (c584 h u27 u50 u4 ·)
    have u53 := yes (c575 h u48 · u51 u12 u2)
    have u54 := yes (c583 h u52 u34 u49 ·)
    exact c16 h u53 u54

theorem c687 : E m 3 5 7 → ¬ W m 400 3 5 → E m 0 3 4 → W m 440 2 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c7 h a2 ·)
    have u1 := yes (c448 h · u0)
    have u2 := (c677 h · a1 a2)
    have u3 := yes (c450 h u1 · u2)
    have u4 := (c9 h a2 ·)
    have u5 := (c8 h a2 ·)
    have u6 := (c10 h a2 ·)
    have u7 := yes (c185 h · u0 u5 u4 u6)
    have u8 := yes (c313 h · u0 u5 u4)
    have u9 := yes (c605 h · u0 u5)
    have u10 := (c122 h · a0)
    have u11 := (c129 h a0 ·)
    have u12 := (c454 h · u10)
    have u13 := yes (c676 h u10 a1 · a2 a3)
    have u14 := (c330 h · u11)
    have u15 := yes (c453 h u3 u12 ·)
    have u16 := (c201 h a0 u13 ·)
    have u17 := (c615 h u15 a1 ·)
    have u18 := yes (c611 h u9 u17 u2 ·)
    have u19 := yes (c189 h u18 · u7)
    have u20 := yes (c315 h u18 · u8)
    have u21 := (c197 h · u16 u19)
    exact c325 h u20 u14 u21

theorem c688 : ¬ E m 3 5 6 → E m 0 3 4 → W m 440 2 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c8 h a1 ·)
    have u1 := (c7 h a1 ·)
    have u2 := (c9 h a1 ·)
    have u3 := yes (c267 h · u1 u0 u2)
    have u4 := yes (c605 h · u1 u0)
    have u5 := yes (c448 h · u1)
    have u6 := (c2 h a1 ·)
    have u7 := (c626 h · a0)
    have u8 := (c677 h · u7 a1)
    have u9 := yes (c450 h u5 · u8)
    have u10 := (c687 h · u7 a1 a2)
    have u11 := yes (c683 h a0 u10 · a1 a2 a3)
    have u12 := (c285 h · a0 u10)
    have u13 := (c123 h · u11)
    have u14 := (c454 h · u13)
    have u15 := yes (c453 h u9 u14 ·)
    have u16 := (c615 h u15 u7 ·)
    have u17 := (c279 h u15 u12 ·)
    have u18 := yes (c611 h u4 u16 u8 ·)
    have u19 := (c271 h u18 u17 u3 ·)
    have u20 := yes (c385 h u18 a2 ·)
    have u21 := (c266 h · u19)
    exact c382 h u20 u6 u0 u21

theorem c689 : E m 0 3 4 → W m 440 2 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c1 h a0 ·)
    have u1 := (c7 h a0 ·)
    have u2 := (c8 h a0 ·)
    have u3 := (c9 h a0 ·)
    have u4 := (c10 h a0 ·)
    have u5 := (c232 h a0 ·)
    have u6 := yes (c331 h a0 ·)
    have u7 := (c573 h a0 ·)
    have u8 := (c594 h a0 ·)
    have u9 := yes (c650 h a0 ·)
    have u10 := yes (c313 h · u1 u2 u3)
    have u11 := yes (c247 h · u1 u2 u3 u4)
    have u12 := yes (c688 h · a0 a1 a2)
    have u13 := (c115 h · u12)
    have u14 := (c116 h · u12)
    have u15 := (c117 h · u12)
    have u16 := (c120 h · u12)
    have u17 := (c121 h · u12)
    have u18 := (c127 h · u12)
    have u19 := (c259 h u12 ·)
    have u20 := (c260 h u12 ·)
    have u21 := (c327 h u12 ·)
    have u22 := yes (c601 h u12 ·)
    have u23 := yes (c685 h · u12 a0 a1)
    have u24 := yes (c686 h u12 · a0 a1)
    have u25 := yes (c579 h · u14 u15 u16 u17)
    have u26 := yes (c245 h · u13 u14 u15 u16 u17)
    have u27 := (c359 h · u17 u18)
    have u28 := yes (c248 h u23 · u11)
    have u29 := yes (c314 h u23 · u10)
    have u30 := yes (c383 h u23 a1 ·)
    have u31 := (c660 h u12 u24 ·)
    have u32 := (c252 h · u19 u28)
    have u33 := (c255 h · u20 u28)
    have u34 := (c380 h · u30)
    have u35 := yes (c324 h u29 u21 u33 ·)
    have u36 := yes (c335 h · u34)
    have u37 := (c92 h · u35)
    have u38 := (c94 h · u35)
    have u39 := (c96 h · u35)
    have u40 := (c98 h · u35)
    have u41 := yes (c599 h u35 u22 ·)
    have u42 := yes (c338 h u23 · u6 u36)
    have u43 := yes (c242 h · u26 u37 u38 u39 u40 u32)
    have u44 := yes (c578 h · u25 u38 u39 u40 u32)
    have u45 := yes (c597 h u23 u41 u8 ·)
    have u46 := yes (c353 h u42 u27 u32 ·)
    have u47 := yes (c238 h u23 u43 u5 ·)
    have u48 := yes (c576 h u23 u44 u7 ·)
    have u49 := (c595 h · u45)
    have u50 := (c657 h u46 u31 ·)
    have u51 := (c231 h · u47)
    have u52 := (c653 h u23 u50 u9 ·)
    have u53 := yes (c575 h u48 · u51 u0 u1)
    have u54 := yes (c652 h u52 u34 u49 ·)
    exact c16 h u53 u54

theorem c690 : E m 3 5 6 → ¬ E m 2 4 5 → E m 1 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c54 h a2 ·)
    have u1 := (c53 h a2 ·)
    have u2 := (c52 h a2 ·)
    have u3 := (c51 h a2 ·)
    have u4 := (c121 h · a0)
    have u5 := (c127 h · a0)
    have u6 := (c593 h a0 ·)
    have u7 := (c454 h · u4)
    have u8 := (c648 h · u4 u5)
    have u9 := (c453 h · u7 a1)
    have u10 := (c450 h · u9 u3)
    have u11 := yes (c448 h u10 ·)
    have u12 := yes (c580 h u11 ·)
    have u13 := yes (c628 h u11 ·)
    have u14 := yes (c587 h u12 · u3 u2 u1 u0)
    have u15 := yes (c636 h u13 · u3 u2)
    have u16 := (c589 h · u6 u14)
    exact c643 h u15 u8 a1 u16

theorem c691 : ¬ E m 3 4 5 → ¬ E m 2 4 5 → E m 1 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c690 h · a1 a2)
    have u1 := (c626 h · u0)
    have u2 := (c52 h a2 ·)
    have u3 := (c51 h a2 ·)
    have u4 := (c454 h · a0)
    have u5 := yes (c649 h · a0)
    have u6 := (c453 h · u4 a1)
    have u7 := yes (c644 h · u5 a1)
    have u8 := (c450 h · u6 u3)
    have u9 := yes (c638 h · u7 u3)
    have u10 := yes (c448 h u8 ·)
    have u11 := (c630 h · u9)
    have u12 := (c11 h u10 ·)
    have u13 := yes (c604 h u10 ·)
    have u14 := (c633 h · u12 u11)
    have u15 := (c635 h · u7 u14)
    have u16 := yes (c613 h u13 · u15)
    have u17 := (c639 h u14 · u2 u15)
    have u18 := yes (c620 h u16 u1 ·)
    exact c641 h u18 u5 u17

theorem c692 : ¬ E m 2 4 6 → E m 0 4 5 → ¬ E m 2 4 5 → E m 1 3 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c52 h a3 ·)
    have u1 := (c51 h a3 ·)
    have u2 := (c53 h a3 ·)
    have u3 := yes (c263 h a1 ·)
    have u4 := yes (c275 h u3 · u1 u0 u2)
    have u5 := (c409 h a1 ·)
    have u6 := (c233 h a1 ·)
    have u7 := yes (c691 h · a2 a3)
    have u8 := yes (c421 h u7 ·)
    have u9 := (c284 h u7 ·)
    have u10 := yes (c243 h u7 ·)
    have u11 := (c142 h u7 ·)
    have u12 := (c140 h · u11 a2 a0)
    have u13 := yes (c283 h u4 u9 a2 a0 ·)
    have u14 := (c137 h a3 u12 ·)
    have u15 := (c80 h · u13)
    have u16 := (c83 h · u13)
    have u17 := (c86 h · u13)
    have u18 := yes (c419 h u13 u8 ·)
    have u19 := (c134 h · u14)
    have u20 := yes (c241 h · u10 u15 u16 u17 a4)
    have u21 := yes (c415 h a3 u18 · u5)
    have u22 := yes (c237 h a3 u20 · u6)
    have u23 := yes (c412 h u21 u19 ·)
    exact c230 h u23 u22

theorem c693 : E m 0 4 5 → ¬ E m 2 4 5 → E m 1 3 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c690 h · a1 a2)
    have u1 := yes (c691 h · a1 a2)
    have u2 := (c114 h u1 ·)
    have u3 := yes (c627 h · u2 u0)
    have u4 := (c199 h u1 ·)
    have u5 := (c54 h a2 ·)
    have u6 := (c53 h a2 ·)
    have u7 := (c52 h a2 ·)
    have u8 := (c51 h a2 ·)
    have u9 := (c11 h a0 ·)
    have u10 := (c23 h a0 ·)
    have u11 := yes (c176 h a0 ·)
    have u12 := yes (c177 h a0 ·)
    have u13 := (c603 h a0 ·)
    have u14 := (c607 h · u9 u10)
    have u15 := yes (c193 h u11 · u8 u7 u6 u5)
    have u16 := (c612 h u13 ·)
    have u17 := yes (c692 h · a0 a1 a2 a3)
    have u18 := yes (c616 h u17 u3 u16 ·)
    have u19 := (c195 h u17 u4 u15 ·)
    have u20 := yes (c614 h u14 u18 u7 ·)
    exact c191 h u20 u19 u12

theorem c694 : ¬ W m 176 1 5 → ¬ E m 0 5 6 → E m 2 4 6 → ¬ E m 2 4 5 → E m 1 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c690 h · a3 a4)
    have u1 := (c133 h · u0)
    have u2 := (c105 h a2 ·)
    have u3 := (c132 h · u1 u2)
    have u4 := yes (c130 h · a1)
    have u5 := yes (c131 h u4 u3 ·)
    have u6 := (c60 h · u5)
    have u7 := (c58 h · u5)
    have u8 := yes (c691 h · a3 a4)
    have u9 := yes (c407 h u8 ·)
    have u10 := yes (c404 h a2 u9 ·)
    have u11 := (c122 h u8 ·)
    have u12 := (c495 h · u0 u11)
    have u13 := yes (c408 h u8 ·)
    have u14 := (c51 h a4 ·)
    have u15 := (c38 h a4 ·)
    have u16 := (c183 h · a0)
    have u17 := yes (c186 h a0 a1 u16 ·)
    have u18 := yes (c484 h · a1 u16)
    have u19 := (c399 h u17 ·)
    have u20 := (c403 h u19 · u7 u6 u15 u14)
    have u21 := yes (c402 h u5 u10 u19 ·)
    have u22 := (c406 h · u13 u20)
    have u23 := (c400 h · u21)
    have u24 := (c493 h · u12 u2 u22)
    have u25 := yes (c485 h · u23)
    exact c487 h u5 u24 u18 u25

theorem c695 : ¬ E m 0 4 6 → ¬ E m 0 4 7 → E m 1 5 6 → ¬ E m 0 5 6 → E m 2 4 6 → ¬ E m 0 4 5 → ¬ W m 336 3 4 → ¬ W m 304 3 4 → E m 1 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c71 h a2 ·)
    have u1 := (c53 h a8 ·)
    have u2 := (c52 h a8 ·)
    have u3 := (c51 h a8 ·)
    have u4 := yes (c267 h · a5 a0 a1)
    have u5 := yes (c460 h · a5 a0 a1)
    have u6 := yes (c275 h u4 · u3 u2 u1)
    have u7 := yes (c464 h u5 · u3 u2 u1)
    have u8 := (c280 h a4 a7 u6 ·)
    have u9 := (c467 h a4 a6 u7 ·)
    have u10 := (c273 h a2 u8 ·)
    have u11 := (c466 h · u9 u0)
    have u12 := yes (c268 h u10 a3 ·)
    have u13 := yes (c461 h u11 ·)
    exact c36 h u12 u13

theorem c696 : E m 0 4 6 → W m 435 2 4 → W m 436 2 4 → E m 1 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c146 h a0 ·)
    have u1 := (c291 h a0 ·)
    have u2 := yes (c149 h a3 a2 · u0)
    have u3 := yes (c294 h a3 a1 · u1)
    have u4 := yes (c147 h u2 ·)
    exact c287 h u4 u3

theorem c697 : ¬ E m 0 5 6 → E m 2 4 6 → ¬ E m 0 4 5 → ¬ E m 2 4 5 → E m 1 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c691 h · a3 a4)
    have u1 := yes (c156 h u0 ·)
    have u2 := yes (c152 h a1 u1 ·)
    have u3 := yes (c306 h u0 ·)
    have u4 := yes (c302 h a1 u3 ·)
    have u5 := (c696 h · u4 u2 a4)
    have u6 := (c690 h · a3 a4)
    have u7 := (c133 h · u6)
    have u8 := (c105 h a1 ·)
    have u9 := (c132 h · u7 u8)
    have u10 := (c471 h u0 ·)
    have u11 := (c284 h u0 ·)
    have u12 := (c199 h u0 ·)
    have u13 := (c54 h a4 ·)
    have u14 := (c53 h a4 ·)
    have u15 := (c52 h a4 ·)
    have u16 := (c51 h a4 ·)
    have u17 := yes (c130 h · a0)
    have u18 := yes (c694 h · a0 a1 a3 a4)
    have u19 := yes (c131 h u17 u9 ·)
    have u20 := yes (c191 h u19 · u18)
    have u21 := yes (c695 h u5 · u19 a0 a1 a2 u10 u11 a4)
    have u22 := (c195 h a1 u12 · u20)
    have u23 := yes (c178 h u21 ·)
    exact c193 h u23 u22 u16 u15 u14 u13

theorem c698 : E m 2 4 6 → ¬ E m 0 4 5 → ¬ E m 2 4 5 → E m 1 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c690 h · a2 a3)
    have u1 := yes (c691 h · a2 a3)
    have u2 := (c122 h u1 ·)
    have u3 := (c495 h · u0 u2)
    have u4 := yes (c422 h u1 ·)
    have u5 := yes (c392 h u1 ·)
    have u6 := yes (c311 h u1 ·)
    have u7 := yes (c306 h u1 ·)
    have u8 := (c284 h u1 ·)
    have u9 := yes (c156 h u1 ·)
    have u10 := yes (c496 h · u0)
    have u11 := (c53 h a3 ·)
    have u12 := (c52 h a3 ·)
    have u13 := (c51 h a3 ·)
    have u14 := (c38 h a3 ·)
    have u15 := (c105 h a0 ·)
    have u16 := yes (c152 h a0 u9 ·)
    have u17 := yes (c302 h a0 u7 ·)
    have u18 := yes (c310 h a0 u6 ·)
    have u19 := yes (c494 h · u10 u15)
    have u20 := (c696 h · u17 u16 a3)
    have u21 := yes (c697 h · a0 a1 a2 a3)
    have u22 := (c25 h u21 ·)
    have u23 := (c31 h u21 ·)
    have u24 := yes (c266 h u21 ·)
    have u25 := (c307 h u21 ·)
    have u26 := (c308 h u21 ·)
    have u27 := (c380 h u21 ·)
    have u28 := (c411 h u21 ·)
    have u29 := yes (c482 h u21 ·)
    have u30 := (c486 h · u22 u23)
    have u31 := (c309 h · u18 u25 u26)
    have u32 := (c388 h u27 · u14 u13)
    have u33 := (c488 h · u19 u30)
    have u34 := yes (c391 h u32 u5 · a2)
    have u35 := yes (c277 h u24 · u33)
    have u36 := (c98 h u34 ·)
    have u37 := (c280 h a0 u8 · u35)
    have u38 := (c493 h · u3 u15 u36)
    have u39 := (c275 h · u37 u13 u12 u11)
    have u40 := yes (c489 h u29 u38 u31 ·)
    have u41 := yes (c267 h u39 a1 u20 ·)
    have u42 := (c417 h u40 · u28)
    have u43 := (c410 h u41 ·)
    have u44 := yes (c418 h u34 u4 · u42)
    exact c414 h a3 u44 u43

theorem c699 : ¬ E m 2 4 5 → E m 1 3 4 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c53 h a1 ·)
    have u1 := (c52 h a1 ·)
    have u2 := (c51 h a1 ·)
    have u3 := yes (c691 h · a0 a1)
    have u4 := yes (c156 h u3 ·)
    have u5 := yes (c306 h u3 ·)
    have u6 := (c471 h u3 ·)
    have u7 := (c622 h u3 ·)
    have u8 := (c693 h · a0 a1 a2)
    have u9 := (c698 h · u8 a0 a1)
    have u10 := (c618 h · u7 a0 u9)
    have u11 := (c611 h · u10 u2 u1)
    have u12 := yes (c605 h u11 u8 ·)
    have u13 := yes (c456 h u12 ·)
    have u14 := yes (c464 h u13 · u2 u1 u0)
    have u15 := yes (c469 h u14 u6 a0 u9 ·)
    have u16 := (c80 h · u15)
    have u17 := (c83 h · u15)
    have u18 := (c86 h · u15)
    have u19 := yes (c304 h · u5 u16 u17 u18 a2)
    have u20 := yes (c153 h · u4 u18 a2)
    exact c696 h u12 u19 u20 a1

theorem c700 : ¬ W m 436 3 4 → ¬ W m 444 2 3 → ¬ W m 436 2 3 → ¬ E m 3 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c158 h a0 · a3)
    have u1 := (c109 h · u0)
    have u2 := yes (c155 h u0 · a0)
    have u3 := yes (c551 h · u1)
    have u4 := (c151 h · u2 a2)
    exact c548 h a1 u3 u4

theorem c701 : W m 468 3 3 → W m 468 3 5 → ¬ E m 3 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c532 h · a0 a1)
    exact c533 h a0 a2 u0

theorem c702 : ¬ E m 0 4 6 → ¬ E m 0 4 5 → E m 2 4 5 → ¬ E m 1 4 8 → ¬ E m 1 4 7 → ¬ E m 1 4 6 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c605 h · a1 a0)
    have u1 := yes (c611 h u0 · a6 a5)
    have u2 := yes (c615 h a2 · u1)
    have u3 := yes (c626 h u2 ·)
    have u4 := (c327 h u3 ·)
    have u5 := (c373 h u3 ·)
    have u6 := (c319 h a2 u4 ·)
    have u7 := (c370 h a2 u5 ·)
    have u8 := (c318 h · u6 a6 a5 a4)
    have u9 := (c369 h · u7 a6 a5 a4 a3)
    have u10 := yes (c313 h u8 a1 a0 ·)
    exact c361 h u10 u9

theorem c703 : ¬ E m 0 4 5 → E m 1 3 4 → ¬ E m 2 3 4 → ¬ E m 3 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c699 h · a1 a2)
    have u1 := (c97 h · u0)
    have u2 := (c84 h · u0)
    have u3 := (c54 h a1 ·)
    have u4 := (c53 h a1 ·)
    have u5 := (c52 h a1 ·)
    have u6 := (c51 h a1 ·)
    have u7 := yes (c527 h · a0)
    have u8 := yes (c529 h a1 · u7)
    have u9 := yes (c530 h u0 · u8)
    have u10 := (c701 h · u9 a3)
    have u11 := (c531 h · u10 a2 u1)
    have u12 := (c528 h a1 u11 · u7)
    have u13 := (c526 h · u12)
    have u14 := (c147 h · u13)
    have u15 := (c148 h a1 · u14)
    have u16 := yes (c702 h · a0 u0 u3 u4 u5 u6)
    have u17 := (c146 h u16 ·)
    have u18 := (c535 h u16 ·)
    have u19 := (c149 h a1 · u14 u17)
    have u20 := (c538 h a1 · u18)
    have u21 := (c153 h u19 · u2 a2)
    exact c700 h u21 u20 u15 a3

theorem c704 : ¬ E m 2 3 4 → ¬ W m 488 2 3 → ¬ E m 3 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c393 h · a2)
    have u1 := yes (c390 h · u0 a0)
    have u2 := (c689 h · u1 a0)
    have u3 := yes (c662 h · u2)
    have u4 := yes (c666 h u3 a1 ·)
    have u5 := (c38 h u4 ·)
    have u6 := (c51 h u4 ·)
    have u7 := (c52 h u4 ·)
    have u8 := (c53 h u4 ·)
    have u9 := (c54 h u4 ·)
    have u10 := yes (c699 h · u4 a0)
    have u11 := (c100 h u10 ·)
    have u12 := yes (c389 h u10 u0 ·)
    have u13 := yes (c388 h · u12 u5 u6)
    have u14 := (c380 h · u13)
    have u15 := yes (c130 h · u14)
    have u16 := yes (c703 h · u4 a0 a2)
    have u17 := yes (c246 h u16 ·)
    have u18 := yes (c263 h u16 ·)
    have u19 := yes (c312 h u16 ·)
    have u20 := yes (c580 h u16 ·)
    have u21 := yes (c275 h u18 · u6 u7 u8)
    have u22 := yes (c587 h u20 · u6 u7 u8 u9)
    have u23 := yes (c279 h u10 · u21)
    have u24 := yes (c588 h u10 · u22)
    have u25 := (c592 h · u24)
    have u26 := (c133 h · u25)
    have u27 := yes (c285 h u23 u25 ·)
    have u28 := (c132 h · u26 u11)
    have u29 := (c129 h u27 ·)
    have u30 := (c261 h u27 ·)
    have u31 := yes (c131 h u15 u28 ·)
    have u32 := (c330 h · u29)
    have u33 := yes (c250 h u31 · u17)
    have u34 := yes (c317 h u31 · u19)
    have u35 := (c257 h · u30 u33)
    exact c325 h u34 u32 u35

theorem c705 : E m 1 3 4 → E m 2 3 4 → False :=
  by
    intro a0 a1
    have u0 := (c90 h a1 ·)
    have u1 := (c89 h a1 ·)
    have u2 := (c88 h a1 ·)
    have u3 := (c87 h a1 ·)
    have u4 := (c51 h a0 ·)
    have u5 := (c52 h a0 ·)
    have u6 := (c53 h a0 ·)
    have u7 := (c54 h a0 ·)
    have u8 := yes (c691 h · u3 a0)
    have u9 := (c199 h u8 ·)
    have u10 := (c471 h u8 ·)
    have u11 := (c198 h · u9 u3 u2 u1 u0)
    have u12 := (c469 h · u10 u3 u2 u1)
    have u13 := (c193 h · u11 u4 u5 u6 u7)
    have u14 := (c464 h · u12 u4 u5 u6)
    have u15 := (c176 h · u13)
    have u16 := (c178 h · u13)
    have u17 := (c456 h · u14)
    exact c460 h u14 u15 u17 u16

theorem c706 : ¬ E m 1 4 5 → E m 0 3 4 → ¬ E m 2 4 8 → ¬ E m 2 4 7 → ¬ E m 2 4 6 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c7 h a1 ·)
    have u1 := (c8 h a1 ·)
    have u2 := yes (c605 h · u0 u1)
    have u3 := yes (c448 h · u0)
    have u4 := yes (c650 h a1 ·)
    have u5 := yes (c450 h u3 · a0)
    have u6 := yes (c453 h u5 · a5)
    have u7 := yes (c454 h u6 ·)
    have u8 := (c121 h u7 ·)
    have u9 := (c622 h u7 ·)
    have u10 := (c659 h u7 ·)
    have u11 := (c133 h · u8)
    have u12 := (c618 h · u9 a5 a4)
    have u13 := (c678 h · a5 a0 u9 a1)
    have u14 := (c658 h · u10 a5 a4 a3 a2)
    have u15 := yes (c611 h u2 u12 a0 ·)
    have u16 := (c132 h · u11 u13)
    have u17 := (c69 h u15 ·)
    have u18 := (c655 h u15 u14 u4 ·)
    have u19 := (c131 h · u16 u17)
    have u20 := (c651 h · u18)
    exact c130 h u19 u20

theorem c707 : ¬ W m 488 2 3 → ¬ E m 3 3 4 → False :=
  by
    intro a0 a1
    have u0 := yes (c704 h · a0 a1)
    have u1 := (c76 h u0 ·)
    have u2 := (c87 h u0 ·)
    have u3 := (c88 h u0 ·)
    have u4 := (c89 h u0 ·)
    have u5 := (c90 h u0 ·)
    have u6 := (c705 h · u0)
    have u7 := (c666 h · a0 u6)
    have u8 := yes (c662 h u7 ·)
    have u9 := (c7 h u8 ·)
    have u10 := (c8 h u8 ·)
    have u11 := (c9 h u8 ·)
    have u12 := (c10 h u8 ·)
    have u13 := yes (c331 h u8 ·)
    have u14 := (c508 h u8 ·)
    have u15 := yes (c313 h · u9 u10 u11)
    have u16 := yes (c247 h · u9 u10 u11 u12)
    have u17 := yes (c706 h · u8 u5 u4 u3 u2)
    have u18 := yes (c248 h u17 · u16)
    have u19 := yes (c314 h u17 · u15)
    have u20 := yes (c677 h u17 · u8)
    have u21 := (c623 h · u20)
    have u22 := yes (c626 h u20 ·)
    have u23 := (c127 h · u22)
    have u24 := (c260 h u22 ·)
    have u25 := (c327 h u22 ·)
    have u26 := yes (c515 h u22 ·)
    have u27 := (c359 h · u21 u23)
    have u28 := (c255 h · u24 u18)
    have u29 := yes (c324 h u19 u25 u28 ·)
    have u30 := (c353 h · u27 u2 u3)
    have u31 := (c92 h · u29)
    have u32 := (c94 h · u29)
    have u33 := (c96 h · u29)
    have u34 := (c338 h u17 u30 u13 ·)
    have u35 := yes (c513 h · u26 u31 u32 u33 u1 u2)
    have u36 := yes (c335 h u34 ·)
    have u37 := yes (c511 h u17 u35 u14 ·)
    exact c509 h u36 u37

theorem c708 : E m 0 4 6 → E m 1 4 5 → ¬ E m 1 3 4 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c47 h · a1)
    have u1 := (c43 h · a1)
    have u2 := (c39 h · a1)
    have u3 := (c473 h a0 ·)
    have u4 := (c535 h a0 ·)
    have u5 := (c477 h u3 · u2 u1 u0 a2)
    have u6 := (c544 h u4 · u0 a2)
    have u7 := (c479 h a3 · u5)
    have u8 := (c545 h a3 · u6)
    have u9 := (c480 h · u7)
    exact c551 h u8 u9

theorem c709 : ¬ E m 0 5 6 → ¬ E m 0 4 5 → ¬ E m 3 4 5 → ¬ E m 0 4 6 → E m 1 4 5 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c606 h · a1)
    have u1 := (c608 h a4 · u0)
    have u2 := (c619 h u1 ·)
    have u3 := yes (c631 h · a1 a3)
    have u4 := yes (c649 h · a2)
    have u5 := (c64 h a4 ·)
    have u6 := (c55 h a4 ·)
    have u7 := (c88 h a5 ·)
    have u8 := (c87 h a5 ·)
    have u9 := yes (c632 h · a0)
    have u10 := (c607 h · a3 a0)
    have u11 := (c633 h · a3 a0)
    have u12 := yes (c634 h a4 · u3 u9)
    have u13 := (c614 h u10 · u6 u5)
    have u14 := (c639 h u11 · u6 u5)
    have u15 := yes (c643 h u12 · u8 u7)
    have u16 := (c641 h · u4 u14)
    have u17 := yes (c648 h u15 a2 ·)
    have u18 := (c621 h u13 · u7 u16)
    exact c624 h u17 u2 u18

theorem c710 : E m 0 5 6 → ¬ E m 3 4 5 → E m 1 4 5 → ¬ W m 424 1 4 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c87 h a4 ·)
    have u1 := (c76 h a4 ·)
    have u2 := (c210 h a0 ·)
    have u3 := (c332 h a0 ·)
    have u4 := (c214 h a2 · u2)
    have u5 := (c340 h a2 · a3 u3)
    have u6 := (c217 h a4 · u4)
    have u7 := (c354 h u5 · u1 u0)
    have u8 := (c224 h · u6)
    exact c360 h u7 u8 a1

theorem c711 : ¬ E m 3 4 5 → ¬ E m 0 4 6 → E m 1 4 5 → ¬ W m 424 1 4 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c64 h a2 ·)
    have u1 := (c55 h a2 ·)
    have u2 := (c88 h a4 ·)
    have u3 := yes (c649 h · a0)
    have u4 := (c710 h · a0 a2 a3 a4)
    have u5 := (c633 h · a1 u4)
    have u6 := yes (c709 h u4 · a0 a1 a2 a4)
    have u7 := (c639 h u5 · u1 u0)
    have u8 := yes (c604 h u6 ·)
    have u9 := (c641 h · u3 u7)
    have u10 := yes (c610 h a2 · u8)
    have u11 := yes (c620 h u10 · u9)
    have u12 := (c645 h u7 · u2 u9)
    have u13 := yes (c626 h u11 ·)
    exact c647 h u13 u12

theorem c712 : E m 0 4 5 → ¬ W m 176 2 4 → E m 1 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c176 h a0 ·)
    have u1 := yes (c177 h a0 ·)
    exact c187 h a2 a1 u0 u1

theorem c713 : ¬ E m 0 5 6 → ¬ W m 176 1 5 → W m 342 2 5 → ¬ E m 0 4 5 → ¬ W m 304 2 4 → ¬ E m 0 4 6 → E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c183 h · a1)
    have u1 := yes (c186 h a1 a0 u0 ·)
    have u2 := yes (c268 h · a0 u0)
    have u3 := (c16 h · u1)
    have u4 := (c19 h · u1)
    have u5 := (c22 h · u1)
    have u6 := (c270 h a6 a4 · u2)
    have u7 := (c413 h · u3 u4 u5 a3)
    have u8 := yes (c267 h u6 a3 a5 ·)
    have u9 := yes (c416 h a6 a2 · u7)
    exact c410 h u8 u9

theorem c714 : E m 0 5 6 → E m 1 4 5 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c474 h a0 ·)
    have u1 := (c536 h a0 ·)
    have u2 := (c476 h a1 · u0)
    have u3 := (c540 h a1 · u1)
    have u4 := (c479 h a2 · u2)
    have u5 := (c545 h a2 · u3)
    have u6 := (c480 h · u4)
    exact c551 h u5 u6

theorem c715 : E m 1 4 5 → ¬ E m 1 3 4 → ¬ E m 0 3 4 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c334 h · a2)
    have u1 := (c90 h a3 ·)
    have u2 := (c89 h a3 ·)
    have u3 := (c88 h a3 ·)
    have u4 := (c87 h a3 ·)
    have u5 := (c76 h a3 ·)
    have u6 := (c708 h · a0 a1 a3)
    have u7 := yes (c711 h · u6 a0 u0 a3)
    have u8 := (c199 h u7 ·)
    have u9 := yes (c244 h u7 ·)
    have u10 := (c284 h u7 ·)
    have u11 := yes (c422 h u7 ·)
    have u12 := (c623 h u7 ·)
    have u13 := (c198 h · u8 u4 u3 u2 u1)
    have u14 := (c283 h · u10 u4 u3 u2)
    have u15 := (c712 h · u13 a0)
    have u16 := yes (c605 h · u15 u6)
    have u17 := yes (c609 h a0 · u16)
    have u18 := yes (c620 h u17 u12 ·)
    have u19 := (c91 h · u18)
    have u20 := (c93 h · u18)
    have u21 := (c95 h · u18)
    have u22 := yes (c420 h u18 u11 ·)
    have u23 := yes (c242 h · u9 u19 u20 u21 u5 u4)
    have u24 := (c714 h · a0 a3)
    have u25 := yes (c713 h u24 · u22 u15 u14 u6 a0)
    have u26 := (c187 h a0 u13 · u25)
    have u27 := (c178 h · u26)
    have u28 := yes (c185 h u26 u15 u6 u27 ·)
    have u29 := yes (c267 h · u15 u6 u27)
    have u30 := (c4 h · u28)
    have u31 := (c5 h · u28)
    have u32 := (c6 h · u28)
    have u33 := (c270 h a0 u14 u29 ·)
    have u34 := (c235 h · u30 u31 u32 a2)
    have u35 := yes (c268 h u33 u24 ·)
    have u36 := yes (c238 h a0 u23 u34 ·)
    have u37 := (c13 h · u35)
    have u38 := (c15 h · u35)
    have u39 := (c18 h · u35)
    have u40 := (c21 h · u35)
    exact c236 h u36 u37 u38 u39 u40 u15

theorem c716 : ¬ W m 176 1 4 → W m 186 2 6 → E m 1 4 6 → ¬ E m 0 4 6 → ¬ W m 336 2 4 → ¬ E m 0 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c178 h · a0)
    have u1 := yes (c185 h a0 a5 a3 u0 ·)
    have u2 := yes (c460 h · a5 a3 u0)
    have u3 := (c398 h u1 ·)
    have u4 := (c462 h a2 a4 u2 ·)
    have u5 := yes (c401 h a2 a1 u3 ·)
    have u6 := yes (c461 h u4 ·)
    exact c400 h u6 u5

theorem c717 : ¬ E m 0 4 7 → ¬ E m 0 4 8 → E m 2 5 6 → E m 1 4 6 → ¬ E m 0 4 6 → ¬ E m 0 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c313 h · a5 a4 a0)
    have u1 := yes (c247 h · a5 a4 a0 a1)
    have u2 := yes (c315 h a3 · u0)
    have u3 := yes (c249 h a3 · u1)
    have u4 := yes (c322 h a2 · u2)
    have u5 := yes (c256 h a2 · u3)
    have u6 := yes (c330 h u4 ·)
    exact c262 h u6 u5

theorem c718 : ¬ E m 0 4 6 → W m 176 1 5 → ¬ W m 400 2 4 → ¬ W m 336 2 4 → ¬ W m 352 3 5 → ¬ W m 416 3 5 → W m 186 3 5 → ¬ W m 176 3 5 → ¬ E m 0 4 5 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c181 h · a1)
    have u1 := yes (c130 h · u0)
    have u2 := yes (c605 h · a8 a0)
    have u3 := yes (c611 h u2 a2 a9 ·)
    have u4 := (c69 h u3 ·)
    have u5 := (c70 h u3 ·)
    have u6 := yes (c131 h u1 · u4)
    have u7 := yes (c132 h u6 a5 ·)
    have u8 := yes (c405 h u7 a6 ·)
    have u9 := yes (c716 h · u8 u3 a0 a3 a8)
    have u10 := (c180 h · u9)
    have u11 := yes (c189 h u3 · u9)
    have u12 := (c196 h u7 a7 · u11)
    have u13 := yes (c717 h · u10 u7 u3 a0 a8)
    have u14 := (c34 h u13 ·)
    have u15 := (c35 h u13 ·)
    have u16 := yes (c179 h u13 ·)
    have u17 := yes (c484 h · u0 u14)
    have u18 := yes (c485 h · u15)
    have u19 := (c192 h · u12 a1 u16)
    have u20 := yes (c489 h u17 · u4 u19)
    have u21 := yes (c490 h u18 · u5)
    exact c492 h u7 a4 u20 u21

theorem c719 : E m 0 4 6 → ¬ W m 336 2 4 → ¬ E m 1 4 5 → ¬ E m 1 3 4 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c456 h a0 ·)
    have u1 := yes (c457 h a0 ·)
    have u2 := (c473 h a0 ·)
    have u3 := (c535 h a0 ·)
    have u4 := (c462 h · a1 u0 u1)
    have u5 := yes (c464 h u0 a1 a2 u4 ·)
    have u6 := (c41 h · u5)
    have u7 := (c45 h · u5)
    have u8 := (c49 h · u5)
    have u9 := (c477 h u2 · u6 u7 u8 a3)
    have u10 := (c544 h u3 · u8 a3)
    have u11 := (c479 h a4 · u9)
    have u12 := (c545 h a4 · u10)
    have u13 := (c480 h · u11)
    exact c551 h u12 u13

theorem c720 : W m 336 1 4 → E m 1 4 6 → ¬ W m 176 1 5 → ¬ E m 0 4 6 → ¬ W m 336 2 4 → ¬ W m 416 3 5 → ¬ E m 0 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c69 h a1 ·)
    have u1 := (c183 h · a2)
    have u2 := (c458 h · a0)
    have u3 := (c462 h a1 a4 a0 ·)
    have u4 := (c459 h · u3)
    have u5 := yes (c130 h · u4)
    have u6 := yes (c186 h a2 u4 u1 ·)
    have u7 := yes (c131 h u5 · u0)
    have u8 := (c37 h · u6)
    have u9 := yes (c132 h u7 a5 ·)
    exact c717 h u2 u8 u9 a1 a3 a6

theorem c721 : ¬ E m 0 4 5 → ¬ E m 1 4 5 → ¬ E m 1 3 4 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c90 h a3 ·)
    have u1 := (c89 h a3 ·)
    have u2 := (c88 h a3 ·)
    have u3 := (c87 h a3 ·)
    have u4 := yes (c448 h · a0)
    have u5 := yes (c450 h u4 · a1)
    have u6 := yes (c453 h u5 · u3)
    have u7 := yes (c454 h u6 ·)
    have u8 := (c121 h u7 ·)
    have u9 := (c122 h u7 ·)
    have u10 := (c199 h u7 ·)
    have u11 := (c200 h u7 ·)
    have u12 := yes (c408 h u7 ·)
    have u13 := yes (c422 h u7 ·)
    have u14 := (c471 h u7 ·)
    have u15 := (c622 h u7 ·)
    have u16 := (c133 h · u8)
    have u17 := (c495 h · u8 u9)
    have u18 := (c198 h · u10 u3 u2 u1 u0)
    have u19 := (c469 h · u14 u3 u2 u1)
    have u20 := (c618 h · u15 u3 u2)
    have u21 := (c719 h · u19 a1 a2 a3)
    have u22 := yes (c605 h · a0 u21)
    have u23 := (c718 h u21 · u20 u19 u17 u16 u12 u11 a0 a1)
    have u24 := yes (c611 h u22 u20 a1 ·)
    have u25 := (c183 h · u23)
    have u26 := (c69 h u24 ·)
    have u27 := (c70 h u24 ·)
    have u28 := (c720 h · u24 u23 u21 u19 u16 a0)
    have u29 := yes (c460 h u28 a0 u21 ·)
    have u30 := (c35 h u29 ·)
    have u31 := yes (c178 h u29 ·)
    have u32 := yes (c485 h · u30)
    have u33 := (c188 h u24 u18 u31 ·)
    have u34 := yes (c490 h u32 · u27)
    have u35 := (c182 h · u33)
    have u36 := yes (c130 h · u35)
    have u37 := yes (c186 h u23 u35 u25 ·)
    have u38 := yes (c484 h · u35 u25)
    have u39 := yes (c131 h u36 · u26)
    have u40 := (c16 h · u37)
    have u41 := (c19 h · u37)
    have u42 := (c22 h · u37)
    have u43 := yes (c132 h u39 u16 ·)
    have u44 := (c413 h · u40 u41 u42 a0)
    have u45 := yes (c420 h u43 u13 ·)
    have u46 := (c492 h u43 u17 · u34)
    have u47 := (c417 h · u45 u44)
    exact c489 h u38 u46 u26 u47

theorem c722 : ¬ E m 1 5 7 → E m 2 5 6 → E m 1 4 6 → E m 0 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c580 h a3 ·)
    have u1 := yes (c586 h a2 · u0)
    have u2 := yes (c590 h a1 · u1)
    have u3 := (c593 h · u2)
    have u4 := yes (c263 h a3 ·)
    have u5 := yes (c272 h a2 · u4)
    have u6 := (c69 h a2 ·)
    have u7 := (c24 h a3 ·)
    have u8 := (c23 h a3 ·)
    have u9 := yes (c394 h · u8 u7)
    have u10 := yes (c264 h a3 ·)
    have u11 := yes (c276 h u10 · u6 a0)
    have u12 := yes (c395 h u9 · u6 a0)
    have u13 := yes (c281 h a1 · u11 u5)
    have u14 := yes (c396 h a1 · u12)
    have u15 := yes (c285 h u13 u3 ·)
    have u16 := yes (c397 h u14 ·)
    exact c129 h u15 u16

theorem c723 : W m 176 3 5 → ¬ W m 450 3 5 → ¬ E m 3 5 6 → ¬ E m 3 1 5 → ¬ E m 3 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c200 h · a0)
    have u1 := yes (c579 h a1 a3 · a4 u0)
    have u2 := (c118 h u1 ·)
    have u3 := (c119 h u1 ·)
    exact c202 h a0 a2 u2 u3

theorem c724 : E m 2 5 6 → ¬ E m 3 1 5 → ¬ E m 3 3 5 → E m 1 4 6 → E m 0 4 5 → ¬ E m 1 4 5 → ¬ E m 2 4 5 → ¬ E m 2 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := yes (c580 h a4 ·)
    have u1 := yes (c586 h a3 · u0)
    have u2 := yes (c176 h a4 ·)
    have u3 := yes (c189 h a3 · u2)
    have u4 := (c574 h a4 ·)
    have u5 := (c234 h a4 ·)
    have u6 := yes (c177 h a4 ·)
    have u7 := (c24 h a4 ·)
    have u8 := (c12 h a4 ·)
    have u9 := (c91 h · a0)
    have u10 := (c93 h · a0)
    have u11 := (c95 h · a0)
    have u12 := yes (c590 h a0 · u1)
    have u13 := (c593 h · u12)
    have u14 := yes (c722 h · a0 a3 a4)
    have u15 := (c57 h · u14)
    have u16 := (c59 h · u14)
    have u17 := (c61 h · u14)
    have u18 := (c63 h · u14)
    have u19 := (c240 h u5 · u15 u16 u17 u18 a5)
    have u20 := (c577 h u4 · u16 u17 u18 a5)
    have u21 := (c242 h u19 · u9 u10 u11 a7 a6)
    have u22 := (c578 h u20 · u10 u11 a7 a6)
    have u23 := (c723 h · u22 u13 a1 a2)
    have u24 := (c244 h · u21)
    have u25 := (c196 h a0 u23 · u3)
    have u26 := yes (c447 h · u24)
    have u27 := (c192 h u14 u25 u6 ·)
    have u28 := yes (c445 h · u26 a6)
    have u29 := (c184 h · u27)
    have u30 := yes (c441 h u14 u28 ·)
    exact c438 h u30 u8 u7 u29

theorem c725 : E m 1 4 6 → ¬ E m 1 4 5 → ¬ W m 424 1 4 → ¬ E m 1 3 4 → E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c721 h · a1 a3 a4)
    have u1 := yes (c604 h u0 ·)
    have u2 := (c569 h u0 ·)
    have u3 := (c207 h u0 ·)
    have u4 := (c160 h u0 ·)
    have u5 := (c23 h u0 ·)
    have u6 := (c11 h u0 ·)
    have u7 := (c88 h a4 ·)
    have u8 := (c87 h a4 ·)
    have u9 := (c77 h a4 ·)
    have u10 := (c76 h a4 ·)
    have u11 := (c75 h · a4)
    have u12 := (c40 h · a0)
    have u13 := (c44 h · a0)
    have u14 := (c48 h · a0)
    have u15 := (c69 h a0 ·)
    have u16 := (c215 h a0 · u3)
    have u17 := (c167 h u4 · u13 u14 a3)
    have u18 := (c570 h u2 · u12 u13 u14 a3)
    have u19 := yes (c613 h u1 · u15)
    have u20 := (c217 h a4 · u16)
    have u21 := (c169 h a4 · u17)
    have u22 := (c571 h a4 · u18)
    have u23 := (c224 h · u20)
    have u24 := (c572 h · u22)
    have u25 := yes (c551 h · u24)
    have u26 := yes (c175 h u21 · u24)
    have u27 := yes (c548 h · u25 u11)
    have u28 := (c107 h · u26)
    have u29 := (c108 h u26 ·)
    have u30 := yes (c173 h u26 · u21)
    have u31 := yes (c506 h · u28)
    have u32 := yes (c172 h · u30)
    have u33 := yes (c166 h · u32)
    have u34 := (c159 h · u33)
    have u35 := (c724 h · u29 u23 a0 u0 a1 u8 u10)
    have u36 := yes (c620 h u19 · u35)
    have u37 := yes (c626 h u36 ·)
    have u38 := yes (c358 h u37 ·)
    have u39 := yes (c355 h · u38 u9 u7 u35)
    have u40 := yes (c341 h a0 u39 a2 ·)
    have u41 := yes (c336 h u40 · u6 u5)
    have u42 := (c0 h · u41)
    have u43 := (c503 h u41 ·)
    have u44 := (c534 h u41 ·)
    have u45 := (c161 h · u34 u42)
    have u46 := yes (c543 h u44 u27 ·)
    have u47 := (c163 h u46 · u45)
    have u48 := (c504 h u46 · u43)
    have u49 := (c168 h · u30 u47)
    exact c505 h u48 u31 u49

theorem c726 : E m 3 5 6 → W m 432 3 4 → False :=
  by
    intro a0 a1
    have u0 := (c121 h · a0)
    have u1 := (c127 h · a0)
    exact c648 h a1 u0 u1

theorem c727 : ¬ E m 2 5 6 → ¬ W m 416 3 5 → ¬ E m 1 4 6 → W m 336 1 5 → W m 304 1 4 → W m 176 1 4 → ¬ E m 0 5 6 → ¬ E m 0 4 6 → ¬ E m 1 4 5 → ¬ E m 2 4 8 → ¬ E m 2 4 7 → ¬ E m 2 4 6 → ¬ E m 2 4 5 → ¬ E m 2 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
    have u0 := (c633 h · a7 a6)
    have u1 := yes (c130 h · a6)
    have u2 := (c132 h · a1 a0)
    have u3 := yes (c131 h u1 u2 ·)
    have u4 := (c635 h u3 · u0)
    have u5 := (c644 h u4 · a12)
    have u6 := yes (c649 h u5 ·)
    have u7 := yes (c157 h u6 ·)
    have u8 := (c199 h u6 ·)
    have u9 := (c284 h u6 ·)
    have u10 := yes (c392 h u6 ·)
    have u11 := (c472 h u6 ·)
    have u12 := (c198 h · u8 a12 a11 a10 a9)
    have u13 := (c283 h · u9 a12 a11 a10)
    have u14 := yes (c391 h · u10 a13 a12)
    have u15 := yes (c275 h a4 u13 a8 a2 ·)
    have u16 := yes (c386 h u3 u14 ·)
    have u17 := (c190 h u15 u12 a5 ·)
    have u18 := yes (c382 h u16 · a7 a6)
    have u19 := (c184 h · u17)
    have u20 := (c145 h u18 ·)
    have u21 := yes (c461 h · u19)
    have u22 := (c150 h u3 · u20)
    have u23 := yes (c463 h u3 · a3 u21)
    have u24 := yes (c154 h u22 u7 · a13 a12)
    have u25 := yes (c470 h u23 u11 a0 ·)
    exact c96 h u24 u25

theorem c728 : E m 3 4 5 → E m 2 5 6 → ¬ E m 1 4 6 → W m 336 1 5 → W m 304 1 4 → W m 176 1 4 → ¬ E m 1 4 5 → ¬ E m 2 4 8 → ¬ E m 2 4 7 → ¬ E m 2 4 6 → ¬ E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have u0 := (c199 h a0 ·)
    have u1 := (c284 h a0 ·)
    have u2 := (c472 h a0 ·)
    have u3 := (c198 h · u0 a10 a9 a8 a7)
    have u4 := (c283 h · u1 a10 a9 a8)
    have u5 := yes (c275 h a4 u4 a6 a2 ·)
    have u6 := (c72 h u5 ·)
    have u7 := (c73 h u5 ·)
    have u8 := (c190 h u5 u3 a5 ·)
    have u9 := (c184 h · u8)
    have u10 := yes (c461 h · u9)
    have u11 := yes (c466 h u10 · u7)
    have u12 := (c468 h a1 u2 · u11)
    have u13 := (c463 h · u12 a3 u10)
    exact c465 h a3 u12 u13 u6

theorem c729 : W m 488 2 3 → ¬ W m 488 3 3 → False :=
  by
    intro a0 a1
    have u0 := yes (c667 h · a0)
    have u1 := (c674 h a0 · a1)
    have u2 := yes (c670 h a0 a1 ·)
    have u3 := (c661 h · u0)
    have u4 := (c665 h · u1 u0)
    have u5 := (c76 h u2 ·)
    have u6 := (c87 h u2 ·)
    have u7 := (c88 h u2 ·)
    have u8 := (c89 h u2 ·)
    have u9 := (c90 h u2 ·)
    have u10 := (c334 h · u3)
    have u11 := (c715 h · u4 u3 u2)
    have u12 := yes (c721 h · u11 u4 u2)
    have u13 := (c11 h u12 ·)
    have u14 := (c23 h u12 ·)
    have u15 := yes (c176 h u12 ·)
    have u16 := yes (c263 h u12 ·)
    have u17 := yes (c455 h u12 ·)
    have u18 := yes (c628 h u12 ·)
    have u19 := (c725 h · u11 u10 u4 u2)
    have u20 := yes (c636 h u18 · u11 u19)
    have u21 := yes (c643 h u20 · u6 u7)
    have u22 := (c726 h · u21)
    have u23 := (c133 h · u22)
    have u24 := yes (c727 h · u23 u19 u17 u16 u15 u14 u13 u11 u9 u8 u7 u6 u5)
    have u25 := (c728 h · u24 u19 u17 u16 u15 u11 u9 u8 u7 u6)
    have u26 := yes (c649 h · u25)
    have u27 := yes (c648 h u21 u25 ·)
    have u28 := yes (c644 h · u26 u6)
    have u29 := (c646 h u27 u21 ·)
    exact c642 h u24 u29 u28

theorem c730 : ¬ E m 2 4 5 → ¬ W m 488 2 3 → False :=
  by
    intro a0 a1
    have u0 := yes (c707 h a1 ·)
    have u1 := (c111 h u0 ·)
    have u2 := (c454 h · u1)
    have u3 := yes (c501 h u0 ·)
    have u4 := (c691 h u1 a0 ·)
    have u5 := (c453 h · u2 a0)
    have u6 := (c666 h · a1 u4)
    have u7 := yes (c662 h u6 ·)
    have u8 := (c7 h u7 ·)
    have u9 := (c8 h u7 ·)
    have u10 := (c9 h u7 ·)
    have u11 := yes (c379 h u7 ·)
    have u12 := (c497 h u7 ·)
    have u13 := (c508 h u7 ·)
    have u14 := yes (c448 h · u8)
    have u15 := yes (c605 h · u8 u9)
    have u16 := yes (c313 h · u8 u9 u10)
    have u17 := yes (c450 h u14 u5 ·)
    have u18 := yes (c609 h u17 · u15)
    have u19 := yes (c314 h u17 · u16)
    have u20 := (c39 h · u17)
    have u21 := (c43 h · u17)
    have u22 := (c47 h · u17)
    have u23 := yes (c677 h u17 · u7)
    have u24 := (c498 h u12 · u20 u21 u22 u4)
    have u25 := yes (c626 h u23 ·)
    have u26 := (c625 h u25 u23 ·)
    have u27 := (c499 h · u3 u24)
    have u28 := (c327 h u25 ·)
    have u29 := yes (c515 h u25 ·)
    have u30 := (c617 h · u26 u18)
    have u31 := (c689 h u7 · u27)
    have u32 := yes (c324 h u19 u28 u30 ·)
    have u33 := (c384 h u17 u31 u11 ·)
    have u34 := (c92 h · u32)
    have u35 := (c94 h · u32)
    have u36 := (c96 h · u32)
    have u37 := (c98 h · u32)
    have u38 := yes (c381 h u33 ·)
    have u39 := yes (c513 h · u29 u34 u35 u36 u37 a0)
    have u40 := (c509 h u38 ·)
    exact c511 h u17 u39 u13 u40

theorem c731 : E m 1 4 5 → ¬ W m 488 2 3 → False :=
  by
    intro a0 a1
    have u0 := yes (c707 h a1 ·)
    have u1 := yes (c502 h u0 ·)
    have u2 := yes (c730 h · a1)
    have u3 := (c78 h · u2)
    have u4 := (c87 h · u2)
    have u5 := (c81 h · u2)
    have u6 := (c84 h · u2)
    have u7 := yes (c500 h · u1 u3 u5 u6 u4)
    have u8 := (c39 h · a0)
    have u9 := (c43 h · a0)
    have u10 := (c47 h · a0)
    have u11 := (c51 h · a0)
    have u12 := yes (c498 h · u7 u8 u9 u10 u11)
    have u13 := (c666 h · a1 u11)
    have u14 := (c497 h · u12)
    exact c662 h u13 u14

theorem c732 : ¬ E m 1 3 4 → ¬ W m 488 2 3 → False :=
  by
    intro a0 a1
    have u0 := (c731 h · a1)
    have u1 := yes (c707 h a1 ·)
    have u2 := yes (c502 h u1 ·)
    have u3 := yes (c730 h · a1)
    have u4 := (c78 h · u3)
    have u5 := (c87 h · u3)
    have u6 := (c81 h · u3)
    have u7 := (c84 h · u3)
    have u8 := yes (c500 h · u2 u4 u6 u7 u5)
    have u9 := (c666 h · a1 a0)
    have u10 := yes (c662 h u9 ·)
    have u11 := yes (c379 h u10 ·)
    have u12 := (c497 h u10 ·)
    have u13 := (c689 h u10 · u5)
    have u14 := yes (c387 h u11 u13 u0 ·)
    have u15 := (c40 h · u14)
    have u16 := (c44 h · u14)
    have u17 := (c48 h · u14)
    exact c498 h u12 u8 u15 u16 u17 a0

theorem c733 : E m 0 4 6 → ¬ W m 488 2 3 → False :=
  by
    intro a0 a1
    have u0 := yes (c732 h · a1)
    have u1 := yes (c707 h a1 ·)
    have u2 := yes (c305 h u1 ·)
    have u3 := yes (c730 h · a1)
    have u4 := yes (c300 h u3 u2 ·)
    have u5 := yes (c223 h u1 ·)
    have u6 := yes (c220 h u3 u5 ·)
    have u7 := (c357 h u1 ·)
    have u8 := (c8 h · a0)
    have u9 := (c28 h · a0)
    have u10 := (c30 h a0 ·)
    have u11 := (c209 h a0 ·)
    have u12 := (c291 h a0 ·)
    have u13 := yes (c335 h · u10)
    have u14 := (c216 h · u6 u11)
    have u15 := yes (c294 h u0 u4 · u12)
    have u16 := yes (c344 h u13 · u14)
    have u17 := (c288 h · u15)
    have u18 := (c348 h u3 u7 · u16)
    have u19 := yes (c333 h · u8 u17 u9)
    exact c337 h u0 u18 u19

theorem c734 : ¬ W m 488 2 3 → False :=
  by
    intro a0
    have u0 := yes (c707 h a0 ·)
    have u1 := yes (c174 h u0 ·)
    have u2 := yes (c525 h u0 ·)
    have u3 := yes (c730 h · a0)
    have u4 := yes (c170 h u3 u1 ·)
    have u5 := yes (c524 h u3 u2 ·)
    have u6 := (c731 h · a0)
    have u7 := yes (c732 h · a0)
    have u8 := (c52 h u7 ·)
    have u9 := (c53 h u7 ·)
    have u10 := (c54 h u7 ·)
    have u11 := (c733 h · a0)
    have u12 := yes (c702 h u11 · u3 u10 u9 u8 u6)
    have u13 := (c160 h u12 ·)
    have u14 := (c522 h u12 ·)
    have u15 := yes (c580 h u12 ·)
    have u16 := yes (c164 h u7 u4 · u13)
    have u17 := yes (c523 h u7 u5 · u14)
    have u18 := yes (c587 h u15 · u6 u8 u9 u10)
    have u19 := (c521 h · u17)
    have u20 := yes (c588 h u3 · u18)
    have u21 := yes (c161 h u16 · u19)
    have u22 := (c592 h · u20)
    have u23 := yes (c134 h u21 ·)
    have u24 := (c143 h · u22)
    have u25 := yes (c137 h u7 · u23)
    exact c139 h u3 u24 u25

theorem c735 : ¬ W m 488 1 3 → False :=
  by
    intro a0
    have u0 := yes (c734 h ·)
    exact c667 h a0 u0

theorem c736 : ¬ W m 488 3 3 → False :=
  by
    intro a0
    have u0 := yes (c734 h ·)
    exact c729 h u0 a0

theorem c737 : E m 0 3 4 → False :=
  by
    intro a0
    have u0 := yes (c735 h ·)
    exact c661 h a0 u0

theorem c738 : W m 488 3 4 → False :=
  by
    intro a0
    have u0 := yes (c736 h ·)
    exact c673 h u0 a0

theorem c739 : ¬ E m 3 3 4 → False :=
  by
    intro a0
    have u0 := yes (c736 h ·)
    exact c672 h u0 a0

theorem c740 : W m 424 1 4 → False :=
  by
    intro a0
    have u0 := (c737 h ·)
    exact c334 h a0 u0

theorem c741 : W m 488 1 4 → False :=
  by
    intro a0
    have u0 := (c737 h ·)
    exact c663 h a0 u0

theorem c742 : E m 2 3 4 → False :=
  by
    intro a0
    have u0 := (c738 h ·)
    have u1 := yes (c734 h ·)
    exact c669 h a0 u0 u1

theorem c743 : E m 3 3 5 → False :=
  by
    intro a0
    have u0 := yes (c739 h ·)
    exact c110 h u0 a0

theorem c744 : E m 3 4 5 → False :=
  by
    intro a0
    have u0 := yes (c739 h ·)
    exact c111 h u0 a0

theorem c745 : E m 3 4 6 → False :=
  by
    intro a0
    have u0 := yes (c739 h ·)
    exact c112 h u0 a0

theorem c746 : E m 3 4 7 → False :=
  by
    intro a0
    have u0 := yes (c739 h ·)
    exact c113 h u0 a0

theorem c747 : ¬ W m 470 3 4 → False :=
  by
    intro a0
    have u0 := yes (c739 h ·)
    exact c174 h u0 a0

theorem c748 : ¬ W m 427 3 3 → False :=
  by
    intro a0
    have u0 := yes (c739 h ·)
    exact c222 h u0 a0

theorem c749 : ¬ W m 427 3 4 → False :=
  by
    intro a0
    have u0 := yes (c739 h ·)
    exact c223 h u0 a0

theorem c750 : ¬ W m 435 3 4 → False :=
  by
    intro a0
    have u0 := yes (c739 h ·)
    exact c305 h u0 a0

theorem c751 : W m 424 3 3 → False :=
  by
    intro a0
    have u0 := yes (c739 h ·)
    exact c356 h u0 a0

theorem c752 : ¬ W m 374 3 4 → False :=
  by
    intro a0
    have u0 := yes (c739 h ·)
    exact c430 h u0 a0

theorem c753 : W m 340 3 4 → False :=
  by
    intro a0
    have u0 := yes (c739 h ·)
    exact c520 h u0 a0

theorem c754 : ¬ W m 444 3 4 → False :=
  by
    intro a0
    have u0 := yes (c739 h ·)
    exact c550 h u0 a0

theorem c755 : ¬ W m 442 3 4 → False :=
  by
    intro a0
    have u0 := yes (c739 h ·)
    exact c568 h u0 a0

theorem c756 : E m 1 3 4 → False :=
  by
    intro a0
    have u0 := (c741 h ·)
    have u1 := yes (c734 h ·)
    exact c664 h a0 u1 u0

theorem c757 : ¬ W m 424 3 5 → False :=
  by
    intro a0
    have u0 := (c743 h ·)
    have u1 := (c744 h ·)
    exact c360 h a0 u0 u1

theorem c758 : W m 464 3 4 → False :=
  by
    intro a0
    have u0 := (c744 h ·)
    exact c454 h a0 u0

theorem c759 : ¬ W m 432 3 5 → False :=
  by
    intro a0
    have u0 := (c744 h ·)
    exact c649 h a0 u0

theorem c760 : W m 432 3 4 → False :=
  by
    intro a0
    have u0 := (c745 h ·)
    have u1 := (c744 h ·)
    exact c648 h a0 u1 u0

theorem c761 : W m 368 3 4 → False :=
  by
    intro a0
    have u0 := (c746 h ·)
    have u1 := (c745 h ·)
    have u2 := (c744 h ·)
    exact c446 h a0 u2 u1 u0

theorem c762 : W m 424 2 4 → False :=
  by
    intro a0
    have u0 := (c756 h ·)
    have u1 := (c740 h ·)
    exact c343 h u1 a0 u0

theorem c763 : E m 0 4 5 → E m 2 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c749 h ·)
    have u1 := yes (c750 h ·)
    have u2 := yes (c754 h ·)
    have u3 := (c760 h ·)
    have u4 := yes (c547 h a1 u2 ·)
    have u5 := yes (c301 h a1 u1 ·)
    have u6 := yes (c220 h a1 u0 ·)
    have u7 := (c11 h a0 ·)
    have u8 := (c23 h a0 ·)
    have u9 := yes (c628 h a0 ·)
    have u10 := yes (c629 h a0 ·)
    have u11 := yes (c636 h u9 · a3 a2)
    have u12 := (c640 h a1 u3 u11 ·)
    have u13 := yes (c637 h u10 u12 ·)
    have u14 := yes (c216 h u13 u6 ·)
    have u15 := yes (c298 h u13 u5 ·)
    have u16 := yes (c542 h u13 u4 ·)
    have u17 := (c205 h · u14)
    have u18 := (c290 h · u15)
    exact c537 h u16 u17 u18 u7 u8

theorem c764 : ¬ E m 0 5 6 → ¬ W m 432 2 5 → ¬ E m 0 4 6 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c749 h ·)
    have u1 := yes (c750 h ·)
    have u2 := yes (c754 h ·)
    have u3 := yes (c547 h a3 u2 ·)
    have u4 := yes (c301 h a3 u1 ·)
    have u5 := yes (c220 h a3 u0 ·)
    have u6 := yes (c632 h · a0)
    have u7 := yes (c637 h u6 a1 ·)
    have u8 := yes (c216 h u7 u5 ·)
    have u9 := yes (c298 h u7 u4 ·)
    have u10 := yes (c542 h u7 u3 ·)
    have u11 := (c205 h · u8)
    have u12 := (c290 h · u9)
    exact c537 h u10 u11 u12 a2 a0

theorem c765 : ¬ E m 0 4 6 → E m 2 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c747 h ·)
    have u1 := yes (c750 h ·)
    have u2 := yes (c757 h ·)
    have u3 := (c762 h ·)
    have u4 := (c760 h ·)
    have u5 := (c763 h · a1 a2 a3)
    have u6 := yes (c349 h a1 u2 u3 ·)
    have u7 := yes (c301 h a1 u1 ·)
    have u8 := yes (c171 h a1 u0 ·)
    have u9 := yes (c605 h · u5 a0)
    have u10 := yes (c631 h · u5 a0)
    have u11 := yes (c611 h u9 · a3 a2)
    have u12 := yes (c636 h u10 · a3 a2)
    have u13 := yes (c615 h a1 · u11)
    have u14 := (c640 h a1 u4 u12 ·)
    have u15 := yes (c626 h u13 ·)
    have u16 := (c562 h u15 ·)
    have u17 := (c560 h a1 u16 ·)
    have u18 := yes (c764 h · u14 a0 a1)
    have u19 := (c14 h · u18)
    have u20 := (c17 h · u18)
    have u21 := (c20 h · u18)
    have u22 := (c292 h u18 ·)
    have u23 := (c332 h u18 ·)
    have u24 := (c162 h · u19 u20 u21 u5)
    have u25 := yes (c345 h u23 u6 · a3)
    have u26 := yes (c165 h u25 u8 · u24)
    have u27 := yes (c295 h u25 u7 · u22)
    have u28 := (c556 h u25 u17 ·)
    have u29 := (c287 h · u27)
    have u30 := (c553 h · u28)
    exact c161 h u26 u30 u29

theorem c766 : E m 2 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c749 h ·)
    have u1 := yes (c754 h ·)
    have u2 := yes (c755 h ·)
    have u3 := (c756 h ·)
    have u4 := (c100 h a0 ·)
    have u5 := yes (c220 h a0 u0 ·)
    have u6 := yes (c546 h a0 u1 ·)
    have u7 := yes (c567 h a0 u2 ·)
    have u8 := yes (c765 h · a0 a1 a2)
    have u9 := (c30 h u8 ·)
    have u10 := (c209 h u8 ·)
    have u11 := (c535 h u8 ·)
    have u12 := (c564 h u8 ·)
    have u13 := yes (c130 h · u9)
    have u14 := (c216 h · u5 u10)
    have u15 := yes (c544 h u11 u6 · u3)
    have u16 := yes (c131 h u13 · u14)
    have u17 := yes (c566 h u15 u7 · u12)
    have u18 := yes (c132 h u16 · u4)
    have u19 := yes (c565 h u17 ·)
    have u20 := yes (c133 h u18 ·)
    have u21 := yes (c552 h u19 ·)
    have u22 := (c562 h u20 ·)
    have u23 := yes (c555 h u15 · u21)
    exact c559 h a0 u22 u23

theorem c767 : ¬ W m 427 1 6 → ¬ W m 320 2 6 → ¬ W m 258 2 6 → W m 424 2 6 → W m 374 2 6 → W m 435 2 6 → ¬ E m 1 5 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → ¬ E m 1 4 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c203 h · a0)
    have u1 := (c204 h · a0)
    have u2 := (c206 h · a0)
    have u3 := (c336 h · u2 a7 a8)
    have u4 := yes (c346 h u3 a3 · a9 a6)
    have u5 := (c68 h u4 ·)
    have u6 := (c557 h u4 a2 ·)
    have u7 := (c376 h · a1 u5)
    have u8 := (c553 h · u6)
    have u9 := yes (c375 h u7 ·)
    have u10 := (c27 h · u9)
    have u11 := (c424 h u9 ·)
    have u12 := (c293 h · u0 u1 u10 u2 a7 a8)
    have u13 := yes (c426 h u4 a4 · u11)
    have u14 := yes (c296 h u4 a5 · u12)
    have u15 := yes (c425 h u13 u8 ·)
    exact c287 h u15 u14

theorem c768 : ¬ E m 0 3 6 → W m 427 1 6 → ¬ W m 320 2 6 → ¬ W m 258 2 6 → W m 424 2 6 → ¬ E m 1 5 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → ¬ E m 1 4 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c205 h · a1)
    have u1 := (c336 h · a0 a6 a7)
    have u2 := yes (c346 h u1 a4 · a8 a5)
    have u3 := (c68 h u2 ·)
    have u4 := (c558 h u2 a3 ·)
    have u5 := (c376 h · a2 u3)
    have u6 := (c554 h · u4)
    have u7 := yes (c375 h u5 ·)
    have u8 := yes (c211 h a1 · u6 u0 a0 a6 a7)
    exact c26 h u8 u7

theorem c769 : ¬ W m 320 2 6 → ¬ E m 1 4 6 → ¬ W m 258 2 6 → W m 424 2 6 → W m 374 2 6 → W m 435 2 6 → ¬ E m 1 5 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := yes (c767 h · a0 a2 a3 a4 a5 a6 a7 a8 a1)
    have u1 := yes (c768 h · u0 a0 a2 a3 a6 a7 a8 a1)
    have u2 := (c29 h u1 ·)
    have u3 := (c289 h u1 ·)
    have u4 := (c290 h u1 ·)
    have u5 := yes (c375 h · u2)
    have u6 := (c296 h · a5 u3 u4)
    have u7 := yes (c376 h u5 a0 ·)
    have u8 := (c65 h · u7)
    have u9 := (c66 h · u7)
    have u10 := (c67 h · u7)
    exact c299 h u4 a5 u8 u9 u10 u6 a1 a6

theorem c770 : ¬ E m 1 4 6 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1
    have u0 := (c762 h ·)
    have u1 := yes (c752 h ·)
    have u2 := yes (c750 h ·)
    have u3 := (c760 h ·)
    have u4 := yes (c759 h ·)
    have u5 := (c758 h ·)
    have u6 := (c766 h · a0 a1)
    have u7 := (c453 h · u5 u6)
    have u8 := yes (c644 h · u4 u6)
    have u9 := (c450 h · u7 a1)
    have u10 := yes (c638 h · u8 a1)
    have u11 := yes (c448 h u9 ·)
    have u12 := (c630 h · u10)
    have u13 := (c11 h u11 ·)
    have u14 := yes (c604 h u11 ·)
    have u15 := yes (c628 h u11 ·)
    have u16 := (c633 h · u13 u12)
    have u17 := yes (c636 h u15 · a1 a0)
    have u18 := (c635 h · u8 u16)
    have u19 := yes (c643 h u17 u3 u6 ·)
    have u20 := yes (c613 h u14 · u18)
    have u21 := (c105 h u19 ·)
    have u22 := (c106 h u19 ·)
    have u23 := yes (c303 h u19 u2 ·)
    have u24 := yes (c429 h u19 u1 ·)
    have u25 := yes (c620 h u20 · u21)
    have u26 := yes (c626 h u25 ·)
    have u27 := (c128 h u26 ·)
    have u28 := yes (c358 h u26 ·)
    have u29 := (c563 h u26 ·)
    have u30 := (c378 h · u27)
    have u31 := yes (c350 h u19 u28 u0 ·)
    have u32 := (c561 h u19 u29 ·)
    have u33 := (c377 h · u30 u22)
    exact c769 h u33 a0 u32 u31 u24 u23 u18 u13 u12

theorem c771 : E m 0 3 6 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1
    have u0 := (c758 h ·)
    have u1 := (c761 h ·)
    have u2 := yes (c750 h ·)
    have u3 := (c742 h ·)
    have u4 := yes (c770 h · a1)
    have u5 := (c29 h a0 ·)
    have u6 := (c290 h a0 ·)
    have u7 := yes (c437 h · u5)
    have u8 := (c297 h u4 · u6)
    have u9 := (c300 h · u2 u8)
    have u10 := (c302 h · u2 u8)
    have u11 := (c453 h · u0 u9)
    have u12 := (c450 h · u11 a1)
    have u13 := yes (c448 h u12 ·)
    have u14 := yes (c431 h u13 ·)
    have u15 := yes (c440 h u4 · u14 u7)
    have u16 := yes (c444 h u15 u1 u9 u10 ·)
    have u17 := (c80 h · u16)
    have u18 := (c83 h · u16)
    have u19 := (c86 h · u16)
    exact c304 h u8 u2 u17 u18 u19 u3

theorem c772 : ¬ E m 0 5 6 → ¬ E m 0 4 6 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c740 h ·)
    have u1 := yes (c757 h ·)
    have u2 := (c762 h ·)
    have u3 := (c771 h · a2)
    have u4 := yes (c770 h · a2)
    have u5 := (c69 h u4 ·)
    have u6 := yes (c130 h · a0)
    have u7 := (c336 h · u3 a1 a0)
    have u8 := yes (c131 h u6 · u5)
    have u9 := (c341 h u4 · u0 u7)
    have u10 := (c352 h · u1 u9)
    have u11 := yes (c132 h u8 · u10)
    have u12 := yes (c133 h u11 ·)
    have u13 := (c328 h u12 ·)
    have u14 := yes (c358 h u12 ·)
    have u15 := (c374 h u12 ·)
    have u16 := (c593 h u12 ·)
    have u17 := (c350 h · u14 u2 u9)
    have u18 := yes (c355 h u9 u14 · u17 u10)
    have u19 := (c103 h u18 ·)
    have u20 := (c104 h u18 ·)
    have u21 := (c325 h · u13 u19)
    have u22 := (c372 h · u15 u19 u20)
    have u23 := (c591 h · u16 u19 u20)
    have u24 := (c315 h u4 u21 ·)
    have u25 := (c367 h u4 u22 ·)
    have u26 := (c586 h u4 u23 ·)
    have u27 := (c361 h · u25)
    have u28 := (c580 h · u26)
    exact c313 h u24 u28 a1 u27

theorem c773 : ¬ E m 0 4 6 → ¬ E m 1 4 5 → False :=
  by
    intro a0 a1
    have u0 := yes (c759 h ·)
    have u1 := yes (c752 h ·)
    have u2 := (c762 h ·)
    have u3 := yes (c757 h ·)
    have u4 := (c761 h ·)
    have u5 := yes (c770 h · a1)
    have u6 := (c69 h u5 ·)
    have u7 := yes (c772 h · a0 a1)
    have u8 := (c23 h · u7)
    have u9 := (c332 h u7 ·)
    have u10 := yes (c433 h u7 ·)
    have u11 := yes (c434 h u7 ·)
    have u12 := (c630 h u7 ·)
    have u13 := (c638 h u12 · a1)
    have u14 := yes (c644 h u13 u0 ·)
    have u15 := yes (c428 h u14 u1 ·)
    have u16 := yes (c349 h u14 u3 u2 ·)
    have u17 := yes (c427 h u5 u15 ·)
    have u18 := yes (c345 h u9 u16 · a1)
    have u19 := (c423 h · u17)
    have u20 := (c63 h u18 ·)
    have u21 := yes (c435 h · u8 a0 u19)
    have u22 := yes (c442 h u10 · u6 u20)
    have u23 := yes (c440 h u5 · u21 u11)
    exact c443 h u14 u4 u23 u22

theorem c774 : ¬ E m 1 4 5 → False :=
  by
    intro a0
    have u0 := (c753 h ·)
    have u1 := yes (c754 h ·)
    have u2 := (c742 h ·)
    have u3 := yes (c770 h · a0)
    have u4 := yes (c773 h · a0)
    have u5 := yes (c516 h u4 ·)
    have u6 := yes (c517 h u4 ·)
    have u7 := (c535 h u4 ·)
    have u8 := yes (c518 h u3 · u5 u6)
    have u9 := (c541 h u3 · u7)
    have u10 := (c519 h · u0 u8)
    exact c549 h u9 u1 u10 u2

theorem c775 : E m 1 4 6 → False :=
  by
    intro a0
    have u0 := yes (c774 h ·)
    exact c55 h u0 a0

theorem c776 : E m 1 3 5 → False :=
  by
    intro a0
    have u0 := yes (c774 h ·)
    exact c62 h a0 u0

theorem c777 : E m 1 5 6 → False :=
  by
    intro a0
    have u0 := yes (c774 h ·)
    exact c64 h u0 a0

theorem c778 : E m 0 4 6 → False :=
  by
    intro a0
    have u0 := yes (c749 h ·)
    have u1 := yes (c754 h ·)
    have u2 := (c742 h ·)
    have u3 := (c761 h ·)
    have u4 := (c744 h ·)
    have u5 := (c743 h ·)
    have u6 := (c737 h ·)
    have u7 := yes (c774 h ·)
    have u8 := (c751 h ·)
    have u9 := yes (c748 h ·)
    have u10 := (c776 h ·)
    have u11 := (c756 h ·)
    have u12 := (c28 h · a0)
    have u13 := (c30 h a0 ·)
    have u14 := (c208 h a0 ·)
    have u15 := (c209 h a0 ·)
    have u16 := (c225 h a0 ·)
    have u17 := yes (c432 h a0 ·)
    have u18 := (c473 h a0 ·)
    have u19 := (c535 h a0 ·)
    have u20 := yes (c335 h · u13)
    have u21 := (c213 h u7 · u14)
    have u22 := (c475 h u7 · u18)
    have u23 := (c539 h u7 · u19)
    have u24 := yes (c339 h u7 · u20)
    have u25 := (c219 h · u0 u21)
    have u26 := (c221 h · u0 u21)
    have u27 := yes (c549 h u23 u1 · u2)
    have u28 := (c74 h u27 ·)
    have u29 := (c86 h u27 ·)
    have u30 := (c478 h u27 · u22)
    have u31 := (c444 h · u3 u25 u26 u29)
    have u32 := (c481 h · u30)
    have u33 := (c439 h u7 u31 u17 ·)
    have u34 := yes (c229 h · u32 u5 u4)
    have u35 := yes (c436 h u33 u13 ·)
    have u36 := (c21 h · u35)
    have u37 := (c226 h u35 ·)
    have u38 := yes (c333 h · u6 u36 u12)
    have u39 := (c227 h u7 · u16 u37)
    have u40 := yes (c228 h u39 u34 u28 · u25)
    have u41 := (c347 h u40 u8 · u24)
    have u42 := yes (c218 h u40 u9 ·)
    have u43 := yes (c342 h u38 u41 u11 u10 ·)
    exact c212 h u43 u42 u15

theorem c779 : ¬ E m 0 5 6 → False :=
  by
    intro a0
    have u0 := yes (c759 h ·)
    have u1 := yes (c750 h ·)
    have u2 := yes (c752 h ·)
    have u3 := (c762 h ·)
    have u4 := (c778 h ·)
    have u5 := (c777 h ·)
    have u6 := (c775 h ·)
    have u7 := yes (c130 h · a0)
    have u8 := (c633 h · u4 a0)
    have u9 := yes (c131 h u7 · u5)
    have u10 := (c639 h u8 · u6 u5)
    have u11 := (c641 h · u0 u10)
    have u12 := yes (c132 h u9 · u11)
    have u13 := yes (c133 h u12 ·)
    have u14 := (c128 h u13 ·)
    have u15 := yes (c358 h u13 ·)
    have u16 := (c563 h u13 ·)
    have u17 := yes (c647 h u13 ·)
    have u18 := (c378 h · u14)
    have u19 := yes (c645 h u10 u17 · u11)
    have u20 := (c106 h u19 ·)
    have u21 := yes (c303 h u19 u1 ·)
    have u22 := yes (c429 h u19 u2 ·)
    have u23 := yes (c350 h u19 u15 u3 ·)
    have u24 := (c561 h u19 u16 ·)
    have u25 := (c377 h · u18 u20)
    exact c769 h u25 u6 u24 u23 u22 u21 u5 u4 a0

theorem c780 : E m 0 4 5 → False :=
  by
    intro a0
    have u0 := yes (c779 h ·)
    exact c23 h a0 u0

theorem c781 : W m 427 1 5 → False :=
  by
    intro a0
    have u0 := yes (c779 h ·)
    exact c210 h u0 a0

theorem c782 : W m 424 1 5 → False :=
  by
    intro a0
    have u0 := yes (c779 h ·)
    exact c332 h u0 a0

theorem c783 : ¬ W m 368 1 5 → False :=
  by
    intro a0
    have u0 := yes (c779 h ·)
    exact c433 h u0 a0

theorem c784 : W m 444 1 5 → False :=
  by
    intro a0
    have u0 := yes (c779 h ·)
    exact c536 h u0 a0

theorem c785 : ¬ W m 400 1 4 → False :=
  by
    intro a0
    have u0 := (c780 h ·)
    have u1 := (c778 h ·)
    exact c605 h a0 u0 u1

theorem c786 : W m 427 2 4 → False :=
  by
    intro a0
    have u0 := (c781 h ·)
    have u1 := yes (c774 h ·)
    exact c214 h u1 a0 u0

theorem c787 : W m 424 2 5 → False :=
  by
    intro a0
    have u0 := (c782 h ·)
    have u1 := (c740 h ·)
    have u2 := yes (c774 h ·)
    exact c340 h u2 a0 u1 u0

theorem c788 : W m 444 2 4 → False :=
  by
    intro a0
    have u0 := (c784 h ·)
    have u1 := yes (c774 h ·)
    exact c540 h u1 a0 u0

theorem c789 : ¬ W m 400 2 5 → False :=
  by
    intro a0
    have u0 := yes (c785 h ·)
    have u1 := yes (c774 h ·)
    exact c609 h u1 a0 u0

theorem c790 : E m 2 4 5 → False :=
  by
    intro a0
    have u0 := (c786 h ·)
    have u1 := yes (c749 h ·)
    exact c219 h a0 u1 u0

theorem c791 : E m 2 4 6 → False :=
  by
    intro a0
    have u0 := (c786 h ·)
    have u1 := yes (c749 h ·)
    exact c221 h a0 u1 u0

theorem c792 : ¬ E m 2 3 5 → False :=
  by
    intro a0
    have u0 := (c787 h ·)
    have u1 := (c790 h ·)
    have u2 := yes (c757 h ·)
    exact c354 h u0 u2 a0 u1

theorem c793 : E m 2 5 6 → False :=
  by
    intro a0
    have u0 := (c787 h ·)
    have u1 := yes (c757 h ·)
    exact c351 h a0 u1 u0

theorem c794 : ¬ E m 2 2 4 → False :=
  by
    intro a0
    have u0 := (c788 h ·)
    have u1 := (c742 h ·)
    have u2 := yes (c754 h ·)
    exact c549 h u0 u2 a0 u1

theorem c795 : ¬ W m 400 3 5 → False :=
  by
    intro a0
    have u0 := yes (c789 h ·)
    have u1 := (c793 h ·)
    exact c620 h u0 a0 u1

theorem c796 : E m 2 5 7 → False :=
  by
    intro a0
    have u0 := yes (c792 h ·)
    exact c98 h u0 a0

theorem c797 : E m 2 5 8 → False :=
  by
    intro a0
    have u0 := yes (c792 h ·)
    exact c99 h u0 a0

theorem c798 : E m 2 4 7 → False :=
  by
    intro a0
    have u0 := yes (c794 h ·)
    exact c86 h u0 a0

theorem c799 : ¬ E m 3 5 6 → False :=
  by
    intro a0
    have u0 := yes (c795 h ·)
    exact c626 h u0 a0

theorem c800 : W m 368 2 4 → False :=
  by
    intro a0
    have u0 := (c798 h ·)
    have u1 := (c791 h ·)
    have u2 := (c790 h ·)
    have u3 := (c761 h ·)
    exact c444 h a0 u3 u2 u1 u0

theorem c801 : W m 144 3 5 → False :=
  by
    intro a0
    have u0 := yes (c799 h ·)
    exact c373 h u0 a0

theorem c802 : W m 368 1 4 → False :=
  by
    intro a0
    have u0 := (c800 h ·)
    have u1 := yes (c783 h ·)
    have u2 := yes (c774 h ·)
    exact c439 h u2 u0 a0 u1

theorem c803 : W m 144 2 5 → False :=
  by
    intro a0
    have u0 := (c801 h ·)
    have u1 := (c796 h ·)
    have u2 := (c793 h ·)
    have u3 := (c797 h ·)
    exact c371 h a0 u0 u2 u1 u3

theorem c804 : ¬ E m 0 4 7 → False :=
  by
    intro a0
    have u0 := (c802 h ·)
    have u1 := (c780 h ·)
    have u2 := (c778 h ·)
    exact c435 h u0 u1 u2 a0

theorem c805 : W m 144 1 4 → False :=
  by
    intro a0
    have u0 := (c803 h ·)
    have u1 := yes (c774 h ·)
    exact c366 h u1 u0 a0

theorem c806 : False :=
  by
    have u0 := yes (c804 h ·)
    have u1 := (c805 h ·)
    exact c361 h u0 u1

end DepthNineCase22

theorem Bounds.d9_prefix_22 : Bounds.d9_prefix_22.Statement := fun _ => DepthNineCase22.c806
