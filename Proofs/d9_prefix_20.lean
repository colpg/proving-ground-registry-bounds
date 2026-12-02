import Bounds.DepthNineStatements
open NinePrefix
namespace DepthNineCase20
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

private theorem finalYes {m : Layers} (h : (CompletesAt 20) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 20 x = r) (hi : i < 9) (one : outputOne x i) : W m r 4 i := by
  subst r
  exact (h x hx i hi).mpr one

private theorem finalNo {m : Layers} (h : (CompletesAt 20) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 20 x = r) (hi : i < 9) (zero : ¬ outputOne x i) : ¬ W m r 4 i := by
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
private theorem f0 (h : (CompletesAt 20) m) : ¬ W m 466 4 3 :=
  finalNo h (x := 151) (by decide) (by decide) (by decide) (by decide)

private theorem f1 (h : (CompletesAt 20) m) : W m 466 4 4 :=
  finalYes h (x := 151) (by decide) (by decide) (by decide) (by decide)

private theorem f2 (h : (CompletesAt 20) m) : W m 432 4 5 :=
  finalYes h (x := 27) (by decide) (by decide) (by decide) (by decide)

private theorem f3 (h : (CompletesAt 20) m) : ¬ W m 498 4 2 :=
  finalNo h (x := 159) (by decide) (by decide) (by decide) (by decide)

private theorem f4 (h : (CompletesAt 20) m) : W m 498 4 3 :=
  finalYes h (x := 159) (by decide) (by decide) (by decide) (by decide)

private theorem f5 (h : (CompletesAt 20) m) : ¬ W m 322 4 4 :=
  finalNo h (x := 261) (by decide) (by decide) (by decide) (by decide)

private theorem f6 (h : (CompletesAt 20) m) : ¬ W m 322 4 5 :=
  finalNo h (x := 261) (by decide) (by decide) (by decide) (by decide)

private theorem f7 (h : (CompletesAt 20) m) : ¬ W m 200 4 5 :=
  finalNo h (x := 44) (by decide) (by decide) (by decide) (by decide)

private theorem f8 (h : (CompletesAt 20) m) : ¬ W m 340 4 4 :=
  finalNo h (x := 85) (by decide) (by decide) (by decide) (by decide)

private theorem f9 (h : (CompletesAt 20) m) : W m 340 4 5 :=
  finalYes h (x := 85) (by decide) (by decide) (by decide) (by decide)

private theorem f10 (h : (CompletesAt 20) m) : ¬ W m 474 4 2 :=
  finalNo h (x := 317) (by decide) (by decide) (by decide) (by decide)

private theorem f11 (h : (CompletesAt 20) m) : ¬ W m 450 4 4 :=
  finalNo h (x := 135) (by decide) (by decide) (by decide) (by decide)

private theorem f12 (h : (CompletesAt 20) m) : ¬ W m 244 4 3 :=
  finalNo h (x := 94) (by decide) (by decide) (by decide) (by decide)

private theorem f13 (h : (CompletesAt 20) m) : ¬ W m 226 4 4 :=
  finalNo h (x := 142) (by decide) (by decide) (by decide) (by decide)

private theorem f14 (h : (CompletesAt 20) m) : ¬ W m 418 4 4 :=
  finalNo h (x := 139) (by decide) (by decide) (by decide) (by decide)

private theorem f15 (h : (CompletesAt 20) m) : ¬ W m 434 4 3 :=
  finalNo h (x := 155) (by decide) (by decide) (by decide) (by decide)

private theorem f16 (h : (CompletesAt 20) m) : ¬ W m 464 4 4 :=
  finalNo h (x := 23) (by decide) (by decide) (by decide) (by decide)

private theorem f17 (h : (CompletesAt 20) m) : ¬ W m 178 4 4 :=
  finalNo h (x := 154) (by decide) (by decide) (by decide) (by decide)

private theorem f18 (h : (CompletesAt 20) m) : ¬ W m 458 4 3 :=
  finalNo h (x := 301) (by decide) (by decide) (by decide) (by decide)

private theorem f19 (h : (CompletesAt 20) m) : ¬ W m 248 4 3 :=
  finalNo h (x := 62) (by decide) (by decide) (by decide) (by decide)

private theorem f20 (h : (CompletesAt 20) m) : ¬ W m 490 4 2 :=
  finalNo h (x := 175) (by decide) (by decide) (by decide) (by decide)

private theorem f21 (h : (CompletesAt 20) m) : W m 490 4 3 :=
  finalYes h (x := 175) (by decide) (by decide) (by decide) (by decide)

private theorem f22 (h : (CompletesAt 20) m) : W m 472 4 4 :=
  finalYes h (x := 61) (by decide) (by decide) (by decide) (by decide)

private theorem f23 (h : (CompletesAt 20) m) : ¬ W m 472 4 3 :=
  finalNo h (x := 61) (by decide) (by decide) (by decide) (by decide)

private theorem f24 (h : (CompletesAt 20) m) : W m 472 4 5 :=
  finalYes h (x := 61) (by decide) (by decide) (by decide) (by decide)

private theorem f25 (h : (CompletesAt 20) m) : ¬ W m 476 4 2 :=
  finalNo h (x := 125) (by decide) (by decide) (by decide) (by decide)

private theorem f26 (h : (CompletesAt 20) m) : W m 476 4 3 :=
  finalYes h (x := 125) (by decide) (by decide) (by decide) (by decide)

private theorem f27 (h : (CompletesAt 20) m) : W m 435 4 3 :=
  finalYes h (x := 411) (by decide) (by decide) (by decide) (by decide)

private theorem f28 (h : (CompletesAt 20) m) : W m 471 4 2 :=
  finalYes h (x := 471) (by decide) (by decide) (by decide) (by decide)

private theorem f29 (h : (CompletesAt 20) m) : ¬ W m 216 4 4 :=
  finalNo h (x := 60) (by decide) (by decide) (by decide) (by decide)

private theorem f30 (h : (CompletesAt 20) m) : ¬ W m 451 4 3 :=
  finalNo h (x := 391) (by decide) (by decide) (by decide) (by decide)

private theorem f31 (h : (CompletesAt 20) m) : ¬ W m 250 4 2 :=
  finalNo h (x := 190) (by decide) (by decide) (by decide) (by decide)

private theorem f32 (h : (CompletesAt 20) m) : ¬ W m 456 4 4 :=
  finalNo h (x := 45) (by decide) (by decide) (by decide) (by decide)

private theorem f33 (h : (CompletesAt 20) m) : W m 456 4 5 :=
  finalYes h (x := 45) (by decide) (by decide) (by decide) (by decide)

private theorem f34 (h : (CompletesAt 20) m) : ¬ W m 506 4 1 :=
  finalNo h (x := 191) (by decide) (by decide) (by decide) (by decide)

private theorem f35 (h : (CompletesAt 20) m) : ¬ W m 146 4 5 :=
  finalNo h (x := 146) (by decide) (by decide) (by decide) (by decide)

private theorem f36 (h : (CompletesAt 20) m) : W m 467 4 3 :=
  finalYes h (x := 407) (by decide) (by decide) (by decide) (by decide)

private theorem f37 (h : (CompletesAt 20) m) : ¬ W m 482 4 3 :=
  finalNo h (x := 143) (by decide) (by decide) (by decide) (by decide)

private theorem f38 (h : (CompletesAt 20) m) : ¬ W m 502 4 1 :=
  finalNo h (x := 223) (by decide) (by decide) (by decide) (by decide)

private theorem f39 (h : (CompletesAt 20) m) : W m 502 4 2 :=
  finalYes h (x := 223) (by decide) (by decide) (by decide) (by decide)

private theorem f40 (h : (CompletesAt 20) m) : ¬ W m 488 4 3 :=
  finalNo h (x := 47) (by decide) (by decide) (by decide) (by decide)

private theorem f41 (h : (CompletesAt 20) m) : ¬ W m 258 4 4 :=
  finalNo h (x := 257) (by decide) (by decide) (by decide) (by decide)

private theorem f42 (h : (CompletesAt 20) m) : ¬ W m 258 4 6 :=
  finalNo h (x := 257) (by decide) (by decide) (by decide) (by decide)

private theorem f43 (h : (CompletesAt 20) m) : ¬ W m 84 4 5 :=
  finalNo h (x := 84) (by decide) (by decide) (by decide) (by decide)

private theorem f44 (h : (CompletesAt 20) m) : W m 499 4 2 :=
  finalYes h (x := 415) (by decide) (by decide) (by decide) (by decide)

private theorem f45 (h : (CompletesAt 20) m) : ¬ W m 220 4 3 :=
  finalNo h (x := 124) (by decide) (by decide) (by decide) (by decide)

private theorem f46 (h : (CompletesAt 20) m) : W m 478 4 2 :=
  finalYes h (x := 381) (by decide) (by decide) (by decide) (by decide)

private theorem f47 (h : (CompletesAt 20) m) : ¬ W m 274 4 5 :=
  finalNo h (x := 273) (by decide) (by decide) (by decide) (by decide)

private theorem f48 (h : (CompletesAt 20) m) : ¬ W m 252 4 2 :=
  finalNo h (x := 126) (by decide) (by decide) (by decide) (by decide)

private theorem f49 (h : (CompletesAt 20) m) : ¬ W m 162 4 5 :=
  finalNo h (x := 138) (by decide) (by decide) (by decide) (by decide)

private theorem f50 (h : (CompletesAt 20) m) : W m 483 4 3 :=
  finalYes h (x := 399) (by decide) (by decide) (by decide) (by decide)

private theorem f51 (h : (CompletesAt 20) m) : W m 503 4 1 :=
  finalYes h (x := 479) (by decide) (by decide) (by decide) (by decide)

private theorem f52 (h : (CompletesAt 20) m) : ¬ W m 386 4 5 :=
  finalNo h (x := 131) (by decide) (by decide) (by decide) (by decide)

private theorem f53 (h : (CompletesAt 20) m) : ¬ W m 234 4 3 :=
  finalNo h (x := 174) (by decide) (by decide) (by decide) (by decide)

private theorem f54 (h : (CompletesAt 20) m) : ¬ W m 468 4 3 :=
  finalNo h (x := 87) (by decide) (by decide) (by decide) (by decide)

private theorem f55 (h : (CompletesAt 20) m) : W m 468 4 4 :=
  finalYes h (x := 87) (by decide) (by decide) (by decide) (by decide)

private theorem f56 (h : (CompletesAt 20) m) : ¬ W m 130 4 6 :=
  finalNo h (x := 130) (by decide) (by decide) (by decide) (by decide)

private theorem f57 (h : (CompletesAt 20) m) : ¬ W m 232 4 4 :=
  finalNo h (x := 46) (by decide) (by decide) (by decide) (by decide)

private theorem f58 (h : (CompletesAt 20) m) : W m 470 4 3 :=
  finalYes h (x := 215) (by decide) (by decide) (by decide) (by decide)

private theorem f59 (h : (CompletesAt 20) m) : W m 246 4 3 :=
  finalYes h (x := 222) (by decide) (by decide) (by decide) (by decide)

private theorem f60 (h : (CompletesAt 20) m) : W m 491 4 2 :=
  finalYes h (x := 431) (by decide) (by decide) (by decide) (by decide)

private theorem f61 (h : (CompletesAt 20) m) : ¬ W m 500 4 2 :=
  finalNo h (x := 95) (by decide) (by decide) (by decide) (by decide)

private theorem b0 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 5) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) (a5 : ¬ E m t 1 5) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  have h5 : m.partner t 1 ≠ 5 := fun v => a5 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b1 {t : Nat} (lim : 1 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a1 : ¬ E m t 1 2) : False := by
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b2 {t : Nat} (lim : 1 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b3 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 5) (a5 : ¬ E m t 4 5) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b4 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 5) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b5 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 5) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b6 {t : Nat} (lim : 1 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b7 {t : Nat} (lim : 4 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a4 : ¬ E m t 4 5) : False := by
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b8 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 3) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b9 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 3) (a3 : ¬ E m t 2 3) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b10 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 7) (a7 : ¬ E m t 6 7) : False := by
  have h7 : m.partner t 6 ≠ 7 := fun v => a7 ((edge m (by decide : 6 < 9)).mpr v)
  omega

private theorem b11 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 7) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) (a7 : ¬ E m t 3 7) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  have h7 : m.partner t 3 ≠ 7 := fun v => a7 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b12 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 8) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) (a7 : ¬ E m t 3 7) (a8 : ¬ E m t 3 8) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  have h7 : m.partner t 3 ≠ 7 := fun v => a7 ((edge m (by decide : 3 < 9)).mpr v)
  have h8 : m.partner t 3 ≠ 8 := fun v => a8 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b13 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 7) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b14 {t : Nat} (lim : 2 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b15 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 8) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) (a6 : ¬ E m t 2 6) (a7 : ¬ E m t 2 7) (a8 : ¬ E m t 2 8) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  have h6 : m.partner t 2 ≠ 6 := fun v => a6 ((edge m (by decide : 2 < 9)).mpr v)
  have h7 : m.partner t 2 ≠ 7 := fun v => a7 ((edge m (by decide : 2 < 9)).mpr v)
  have h8 : m.partner t 2 ≠ 8 := fun v => a8 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b16 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 6) (a6 : ¬ E m t 5 6) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b17 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 8) (a6 : ¬ E m t 5 6) (a7 : ¬ E m t 5 7) (a8 : ¬ E m t 5 8) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  have h7 : m.partner t 5 ≠ 7 := fun v => a7 ((edge m (by decide : 5 < 9)).mpr v)
  have h8 : m.partner t 5 ≠ 8 := fun v => a8 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b18 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 4) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b19 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 4) (a4 : ¬ E m t 3 4) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b20 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 4) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b21 {t : Nat} (lim : 3 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b22 {t : Nat} (lim : 3 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a3 : ¬ E m t 3 4) : False := by
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b23 {t : Nat} (lim : 2 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a2 : ¬ E m t 2 3) : False := by
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b24 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 8) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) (a8 : ¬ E m t 4 8) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  have h8 : m.partner t 4 ≠ 8 := fun v => a8 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b25 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 5) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) (a3 : ¬ E m t 0 3) (a4 : ¬ E m t 0 4) (a5 : ¬ E m t 0 5) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  have h3 : m.partner t 0 ≠ 3 := fun v => a3 ((edge m (by decide : 0 < 9)).mpr v)
  have h4 : m.partner t 0 ≠ 4 := fun v => a4 ((edge m (by decide : 0 < 9)).mpr v)
  have h5 : m.partner t 0 ≠ 5 := fun v => a5 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b26 {t : Nat} (lim : 3 ≤ m.partner t 3 ∧ m.partner t 3 < 3) : False := by
  omega

private theorem b27 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 2) (a2 : ¬ E m t 1 2) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b28 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 3) : False := by
  omega

private theorem b29 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 7) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) (a5 : ¬ E m t 1 5) (a6 : ¬ E m t 1 6) (a7 : ¬ E m t 1 7) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  have h5 : m.partner t 1 ≠ 5 := fun v => a5 ((edge m (by decide : 1 < 9)).mpr v)
  have h6 : m.partner t 1 ≠ 6 := fun v => a6 ((edge m (by decide : 1 < 9)).mpr v)
  have h7 : m.partner t 1 ≠ 7 := fun v => a7 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b30 {t : Nat} (lim : 0 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a0 : ¬ E m t 0 2) (a1 : ¬ E m t 1 2) : False := by
  have h0 : m.partner t 2 ≠ 0 := fun v => a0 ((show E m t 2 0 from (edge m (by decide : 2 < 9)).mpr v))
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b31 {t : Nat} (lim : 0 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a0 : ¬ E m t 0 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h0 : m.partner t 3 ≠ 0 := fun v => a0 ((show E m t 3 0 from (edge m (by decide : 3 < 9)).mpr v))
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b32 {t : Nat} (lim : 0 ≤ m.partner t 1 ∧ m.partner t 1 < 1) (a0 : ¬ E m t 0 1) : False := by
  have h0 : m.partner t 1 ≠ 0 := fun v => a0 ((show E m t 1 0 from (edge m (by decide : 1 < 9)).mpr v))
  omega

private theorem b33 {t : Nat} (lim : 1 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a1 : ¬ E m t 1 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h1 : m.partner t 5 ≠ 1 := fun v => a1 ((show E m t 5 1 from (edge m (by decide : 5 < 9)).mpr v))
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b34 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 6) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) (a5 : ¬ E m t 1 5) (a6 : ¬ E m t 1 6) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  have h5 : m.partner t 1 ≠ 5 := fun v => a5 ((edge m (by decide : 1 < 9)).mpr v)
  have h6 : m.partner t 1 ≠ 6 := fun v => a6 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b35 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 6) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b36 {t : Nat} (lim : 2 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b37 {t : Nat} (lim : 0 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a0 : ¬ E m t 0 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h0 : m.partner t 4 ≠ 0 := fun v => a0 ((show E m t 4 0 from (edge m (by decide : 4 < 9)).mpr v))
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b38 {t : Nat} (lim : 2 ≤ m.partner t 2 ∧ m.partner t 2 < 2) : False := by
  omega

variable (h : (CompletesAt 20) m)
include h

theorem c0 : E m 0 0 1 → E m 0 1 2 → False :=
  fun a0 a1 => X 1 0 2 0 lt19 (by decide) a0 a1

theorem c1 : E m 0 1 2 → E m 0 1 3 → False :=
  fun a0 a1 => X 1 2 3 0 lt19 (by decide) a0 a1

theorem c2 : E m 0 1 3 → E m 0 1 4 → False :=
  fun a0 a1 => X 1 3 4 0 lt19 (by decide) a0 a1

theorem c3 : E m 0 1 3 → E m 0 1 5 → False :=
  fun a0 a1 => X 1 3 5 0 lt19 (by decide) a0 a1

theorem c4 : E m 0 0 2 → E m 0 1 2 → False :=
  fun a0 a1 => X 2 0 1 0 lt29 (by decide) a0 a1

theorem c5 : E m 0 0 2 → E m 0 2 4 → False :=
  fun a0 a1 => X 2 0 4 0 lt29 (by decide) a0 a1

theorem c6 : E m 0 0 2 → E m 0 2 5 → False :=
  fun a0 a1 => X 2 0 5 0 lt29 (by decide) a0 a1

theorem c7 : E m 0 0 2 → E m 0 2 6 → False :=
  fun a0 a1 => X 2 0 6 0 lt29 (by decide) a0 a1

theorem c8 : E m 0 0 2 → E m 0 2 7 → False :=
  fun a0 a1 => X 2 0 7 0 lt29 (by decide) a0 a1

theorem c9 : E m 0 0 2 → E m 0 2 8 → False :=
  fun a0 a1 => X 2 0 8 0 lt29 (by decide) a0 a1

theorem c10 : E m 0 1 2 → E m 0 2 3 → False :=
  fun a0 a1 => X 2 1 3 0 lt29 (by decide) a0 a1

theorem c11 : E m 0 1 2 → E m 0 2 4 → False :=
  fun a0 a1 => X 2 1 4 0 lt29 (by decide) a0 a1

theorem c12 : E m 0 1 2 → E m 0 2 5 → False :=
  fun a0 a1 => X 2 1 5 0 lt29 (by decide) a0 a1

theorem c13 : E m 0 1 2 → E m 0 2 6 → False :=
  fun a0 a1 => X 2 1 6 0 lt29 (by decide) a0 a1

theorem c14 : E m 0 1 2 → E m 0 2 7 → False :=
  fun a0 a1 => X 2 1 7 0 lt29 (by decide) a0 a1

theorem c15 : E m 0 1 2 → E m 0 2 8 → False :=
  fun a0 a1 => X 2 1 8 0 lt29 (by decide) a0 a1

theorem c16 : E m 0 2 3 → E m 0 2 5 → False :=
  fun a0 a1 => X 2 3 5 0 lt29 (by decide) a0 a1

theorem c17 : E m 0 0 3 → E m 0 3 4 → False :=
  fun a0 a1 => X 3 0 4 0 lt39 (by decide) a0 a1

theorem c18 : E m 0 0 3 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 0 5 0 lt39 (by decide) a0 a1

theorem c19 : E m 0 0 3 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 0 6 0 lt39 (by decide) a0 a1

theorem c20 : E m 0 0 3 → E m 0 3 7 → False :=
  fun a0 a1 => X 3 0 7 0 lt39 (by decide) a0 a1

theorem c21 : E m 0 0 3 → E m 0 3 8 → False :=
  fun a0 a1 => X 3 0 8 0 lt39 (by decide) a0 a1

theorem c22 : E m 0 1 3 → E m 0 2 3 → False :=
  fun a0 a1 => X 3 1 2 0 lt39 (by decide) a0 a1

theorem c23 : E m 0 1 3 → E m 0 3 4 → False :=
  fun a0 a1 => X 3 1 4 0 lt39 (by decide) a0 a1

theorem c24 : E m 0 1 3 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 1 5 0 lt39 (by decide) a0 a1

theorem c25 : E m 0 1 3 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 1 6 0 lt39 (by decide) a0 a1

theorem c26 : E m 0 1 3 → E m 0 3 7 → False :=
  fun a0 a1 => X 3 1 7 0 lt39 (by decide) a0 a1

theorem c27 : E m 0 1 3 → E m 0 3 8 → False :=
  fun a0 a1 => X 3 1 8 0 lt39 (by decide) a0 a1

theorem c28 : E m 0 2 3 → E m 0 3 4 → False :=
  fun a0 a1 => X 3 2 4 0 lt39 (by decide) a0 a1

theorem c29 : E m 0 2 3 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 2 5 0 lt39 (by decide) a0 a1

theorem c30 : E m 0 2 3 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 2 6 0 lt39 (by decide) a0 a1

theorem c31 : E m 0 2 3 → E m 0 3 7 → False :=
  fun a0 a1 => X 3 2 7 0 lt39 (by decide) a0 a1

theorem c32 : E m 0 2 3 → E m 0 3 8 → False :=
  fun a0 a1 => X 3 2 8 0 lt39 (by decide) a0 a1

theorem c33 : E m 0 3 4 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 4 5 0 lt39 (by decide) a0 a1

theorem c34 : E m 0 0 4 → E m 0 3 4 → False :=
  fun a0 a1 => X 4 0 3 0 lt49 (by decide) a0 a1

theorem c35 : E m 0 0 4 → E m 0 4 6 → False :=
  fun a0 a1 => X 4 0 6 0 lt49 (by decide) a0 a1

theorem c36 : E m 0 1 4 → E m 0 3 4 → False :=
  fun a0 a1 => X 4 1 3 0 lt49 (by decide) a0 a1

theorem c37 : E m 0 1 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 1 5 0 lt49 (by decide) a0 a1

theorem c38 : E m 0 2 4 → E m 0 3 4 → False :=
  fun a0 a1 => X 4 2 3 0 lt49 (by decide) a0 a1

theorem c39 : E m 0 3 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 3 5 0 lt49 (by decide) a0 a1

theorem c40 : E m 0 0 5 → E m 0 5 8 → False :=
  fun a0 a1 => X 5 0 8 0 lt59 (by decide) a0 a1

theorem c41 : E m 0 1 5 → E m 0 2 5 → False :=
  fun a0 a1 => X 5 1 2 0 lt59 (by decide) a0 a1

theorem c42 : E m 0 1 5 → E m 0 3 5 → False :=
  fun a0 a1 => X 5 1 3 0 lt59 (by decide) a0 a1

theorem c43 : E m 0 1 5 → E m 0 4 5 → False :=
  fun a0 a1 => X 5 1 4 0 lt59 (by decide) a0 a1

theorem c44 : E m 0 3 5 → E m 0 4 5 → False :=
  fun a0 a1 => X 5 3 4 0 lt59 (by decide) a0 a1

theorem c45 : E m 1 1 2 → E m 1 1 3 → False :=
  fun a0 a1 => X 1 2 3 1 lt19 (by decide) a0 a1

theorem c46 : E m 1 1 3 → E m 1 1 4 → False :=
  fun a0 a1 => X 1 3 4 1 lt19 (by decide) a0 a1

theorem c47 : E m 1 0 2 → E m 1 2 4 → False :=
  fun a0 a1 => X 2 0 4 1 lt29 (by decide) a0 a1

theorem c48 : E m 1 0 2 → E m 1 2 5 → False :=
  fun a0 a1 => X 2 0 5 1 lt29 (by decide) a0 a1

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

theorem c54 : E m 1 1 2 → E m 1 2 8 → False :=
  fun a0 a1 => X 2 1 8 1 lt29 (by decide) a0 a1

theorem c55 : E m 1 2 3 → E m 1 2 5 → False :=
  fun a0 a1 => X 2 3 5 1 lt29 (by decide) a0 a1

theorem c56 : E m 1 0 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 0 4 1 lt39 (by decide) a0 a1

theorem c57 : E m 1 0 3 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 0 5 1 lt39 (by decide) a0 a1

theorem c58 : E m 1 0 3 → E m 1 3 6 → False :=
  fun a0 a1 => X 3 0 6 1 lt39 (by decide) a0 a1

theorem c59 : E m 1 0 3 → E m 1 3 7 → False :=
  fun a0 a1 => X 3 0 7 1 lt39 (by decide) a0 a1

theorem c60 : E m 1 0 3 → E m 1 3 8 → False :=
  fun a0 a1 => X 3 0 8 1 lt39 (by decide) a0 a1

theorem c61 : E m 1 1 3 → E m 1 2 3 → False :=
  fun a0 a1 => X 3 1 2 1 lt39 (by decide) a0 a1

theorem c62 : E m 1 1 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 1 4 1 lt39 (by decide) a0 a1

theorem c63 : E m 1 1 3 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 1 5 1 lt39 (by decide) a0 a1

theorem c64 : E m 1 1 3 → E m 1 3 6 → False :=
  fun a0 a1 => X 3 1 6 1 lt39 (by decide) a0 a1

theorem c65 : E m 1 1 3 → E m 1 3 7 → False :=
  fun a0 a1 => X 3 1 7 1 lt39 (by decide) a0 a1

theorem c66 : E m 1 1 3 → E m 1 3 8 → False :=
  fun a0 a1 => X 3 1 8 1 lt39 (by decide) a0 a1

theorem c67 : E m 1 2 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 2 4 1 lt39 (by decide) a0 a1

theorem c68 : E m 1 2 3 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 2 5 1 lt39 (by decide) a0 a1

theorem c69 : E m 1 2 3 → E m 1 3 6 → False :=
  fun a0 a1 => X 3 2 6 1 lt39 (by decide) a0 a1

theorem c70 : E m 1 2 3 → E m 1 3 7 → False :=
  fun a0 a1 => X 3 2 7 1 lt39 (by decide) a0 a1

theorem c71 : E m 1 2 3 → E m 1 3 8 → False :=
  fun a0 a1 => X 3 2 8 1 lt39 (by decide) a0 a1

theorem c72 : E m 1 3 4 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 4 5 1 lt39 (by decide) a0 a1

theorem c73 : E m 1 2 4 → E m 1 3 4 → False :=
  fun a0 a1 => X 4 2 3 1 lt49 (by decide) a0 a1

theorem c74 : E m 1 2 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 2 5 1 lt49 (by decide) a0 a1

theorem c75 : E m 1 3 4 → E m 1 4 5 → False :=
  fun a0 a1 => X 4 3 5 1 lt49 (by decide) a0 a1

theorem c76 : E m 1 3 5 → E m 1 4 5 → False :=
  fun a0 a1 => X 5 3 4 1 lt59 (by decide) a0 a1

theorem c77 : E m 2 0 1 → E m 2 1 2 → False :=
  fun a0 a1 => X 1 0 2 2 lt19 (by decide) a0 a1

theorem c78 : E m 2 1 2 → E m 2 1 3 → False :=
  fun a0 a1 => X 1 2 3 2 lt19 (by decide) a0 a1

theorem c79 : E m 2 1 2 → E m 2 2 3 → False :=
  fun a0 a1 => X 2 1 3 2 lt29 (by decide) a0 a1

theorem c80 : E m 2 1 2 → E m 2 2 4 → False :=
  fun a0 a1 => X 2 1 4 2 lt29 (by decide) a0 a1

theorem c81 : E m 2 1 2 → E m 2 2 5 → False :=
  fun a0 a1 => X 2 1 5 2 lt29 (by decide) a0 a1

theorem c82 : E m 2 1 2 → E m 2 2 6 → False :=
  fun a0 a1 => X 2 1 6 2 lt29 (by decide) a0 a1

theorem c83 : E m 2 1 2 → E m 2 2 7 → False :=
  fun a0 a1 => X 2 1 7 2 lt29 (by decide) a0 a1

theorem c84 : E m 2 1 2 → E m 2 2 8 → False :=
  fun a0 a1 => X 2 1 8 2 lt29 (by decide) a0 a1

theorem c85 : E m 2 2 3 → E m 2 2 4 → False :=
  fun a0 a1 => X 2 3 4 2 lt29 (by decide) a0 a1

theorem c86 : E m 2 0 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 0 4 2 lt39 (by decide) a0 a1

theorem c87 : E m 2 0 3 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 0 5 2 lt39 (by decide) a0 a1

theorem c88 : E m 2 1 3 → E m 2 2 3 → False :=
  fun a0 a1 => X 3 1 2 2 lt39 (by decide) a0 a1

theorem c89 : E m 2 1 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 1 4 2 lt39 (by decide) a0 a1

theorem c90 : E m 2 1 3 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 1 5 2 lt39 (by decide) a0 a1

theorem c91 : E m 2 1 3 → E m 2 3 6 → False :=
  fun a0 a1 => X 3 1 6 2 lt39 (by decide) a0 a1

theorem c92 : E m 2 1 3 → E m 2 3 7 → False :=
  fun a0 a1 => X 3 1 7 2 lt39 (by decide) a0 a1

theorem c93 : E m 2 1 3 → E m 2 3 8 → False :=
  fun a0 a1 => X 3 1 8 2 lt39 (by decide) a0 a1

theorem c94 : E m 2 2 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 2 4 2 lt39 (by decide) a0 a1

theorem c95 : E m 2 2 3 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 2 5 2 lt39 (by decide) a0 a1

theorem c96 : E m 2 2 3 → E m 2 3 6 → False :=
  fun a0 a1 => X 3 2 6 2 lt39 (by decide) a0 a1

theorem c97 : E m 2 2 3 → E m 2 3 7 → False :=
  fun a0 a1 => X 3 2 7 2 lt39 (by decide) a0 a1

theorem c98 : E m 2 2 3 → E m 2 3 8 → False :=
  fun a0 a1 => X 3 2 8 2 lt39 (by decide) a0 a1

theorem c99 : E m 2 3 4 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 4 5 2 lt39 (by decide) a0 a1

theorem c100 : E m 2 2 4 → E m 2 3 4 → False :=
  fun a0 a1 => X 4 2 3 2 lt49 (by decide) a0 a1

theorem c101 : E m 2 3 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 3 5 2 lt49 (by decide) a0 a1

theorem c102 : E m 3 0 1 → E m 3 1 4 → False :=
  fun a0 a1 => X 1 0 4 3 lt19 (by decide) a0 a1

theorem c103 : E m 3 1 2 → E m 3 1 3 → False :=
  fun a0 a1 => X 1 2 3 3 lt19 (by decide) a0 a1

theorem c104 : E m 3 1 2 → E m 3 1 4 → False :=
  fun a0 a1 => X 1 2 4 3 lt19 (by decide) a0 a1

theorem c105 : E m 3 0 2 → E m 3 2 4 → False :=
  fun a0 a1 => X 2 0 4 3 lt29 (by decide) a0 a1

theorem c106 : E m 3 0 2 → E m 3 2 5 → False :=
  fun a0 a1 => X 2 0 5 3 lt29 (by decide) a0 a1

theorem c107 : E m 3 1 2 → E m 3 2 3 → False :=
  fun a0 a1 => X 2 1 3 3 lt29 (by decide) a0 a1

theorem c108 : E m 3 1 2 → E m 3 2 4 → False :=
  fun a0 a1 => X 2 1 4 3 lt29 (by decide) a0 a1

theorem c109 : E m 3 1 2 → E m 3 2 5 → False :=
  fun a0 a1 => X 2 1 5 3 lt29 (by decide) a0 a1

theorem c110 : E m 3 1 2 → E m 3 2 6 → False :=
  fun a0 a1 => X 2 1 6 3 lt29 (by decide) a0 a1

theorem c111 : E m 3 1 2 → E m 3 2 7 → False :=
  fun a0 a1 => X 2 1 7 3 lt29 (by decide) a0 a1

theorem c112 : E m 3 1 2 → E m 3 2 8 → False :=
  fun a0 a1 => X 2 1 8 3 lt29 (by decide) a0 a1

theorem c113 : E m 3 2 3 → E m 3 2 4 → False :=
  fun a0 a1 => X 2 3 4 3 lt29 (by decide) a0 a1

theorem c114 : E m 3 2 3 → E m 3 2 5 → False :=
  fun a0 a1 => X 2 3 5 3 lt29 (by decide) a0 a1

theorem c115 : E m 3 1 3 → E m 3 3 4 → False :=
  fun a0 a1 => X 3 1 4 3 lt39 (by decide) a0 a1

theorem c116 : E m 3 2 3 → E m 3 3 4 → False :=
  fun a0 a1 => X 3 2 4 3 lt39 (by decide) a0 a1

theorem c117 : E m 3 2 3 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 2 5 3 lt39 (by decide) a0 a1

theorem c118 : E m 3 2 3 → E m 3 3 6 → False :=
  fun a0 a1 => X 3 2 6 3 lt39 (by decide) a0 a1

theorem c119 : E m 3 2 3 → E m 3 3 7 → False :=
  fun a0 a1 => X 3 2 7 3 lt39 (by decide) a0 a1

theorem c120 : E m 3 2 3 → E m 3 3 8 → False :=
  fun a0 a1 => X 3 2 8 3 lt39 (by decide) a0 a1

theorem c121 : E m 3 2 4 → E m 3 3 4 → False :=
  fun a0 a1 => X 4 2 3 3 lt49 (by decide) a0 a1

theorem c122 : E m 3 3 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 3 5 3 lt49 (by decide) a0 a1

theorem c123 : E m 0 1 2 → ¬ W m 466 1 2 → False :=
  fun a0 a1 => G3 466 0 1 2 lt12 lt29 a0 a1 rfl

theorem c124 : E m 0 1 4 → ¬ W m 466 1 1 → False :=
  fun a0 a1 => G2 466 0 1 4 lt14 lt49 a0 a1 rfl rfl

theorem c125 : E m 0 3 5 → W m 466 1 5 → False :=
  fun a0 a1 => G5 466 0 3 5 lt35 lt59 a0 a1 bitZero bitZero

theorem c126 : E m 0 4 5 → W m 466 1 4 → False :=
  fun a0 a1 => G1 466 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c127 : ¬ W m 466 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 5 → False :=
  fun a0 a1 a2 a3 a4 => b0 (t := 0) (drops (r := 466) (i := 1) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c128 : W m 466 1 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b1 (t := 0) (rises (r := 466) (i := 2) (b := 1) (by decide) (by decide) bitZero a0) a1

theorem c129 : W m 466 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b2 (t := 0) (rises (r := 466) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c130 : ¬ W m 466 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b3 (t := 0) (drops (r := 466) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c131 : E m 1 1 2 → ¬ W m 466 2 2 → W m 466 1 1 → False :=
  fun a0 a1 a2 => G3 466 1 1 2 lt12 lt29 a0 a1 a2

theorem c132 : E m 1 1 3 → ¬ W m 466 2 3 → W m 466 1 1 → False :=
  fun a0 a1 a2 => G3 466 1 1 3 lt13 lt39 a0 a1 a2

theorem c133 : E m 1 2 3 → W m 466 2 3 → ¬ W m 466 1 2 → ¬ W m 466 1 3 → False :=
  fun a0 a1 a2 a3 => G5 466 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c134 : E m 1 2 4 → ¬ W m 466 2 2 → W m 466 1 2 → W m 466 1 4 → False :=
  fun a0 a1 a2 a3 => G2 466 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c135 : E m 1 3 4 → ¬ W m 466 2 4 → W m 466 1 4 → False :=
  fun a0 a1 a2 => G4 466 1 3 4 lt34 lt49 a0 a1 a2

theorem c136 : E m 1 3 4 → W m 466 2 4 → ¬ W m 466 1 3 → ¬ W m 466 1 4 → False :=
  fun a0 a1 a2 a3 => G5 466 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c137 : E m 1 4 5 → W m 466 2 4 → ¬ W m 466 1 5 → False :=
  fun a0 a1 a2 => G1 466 1 4 5 lt45 lt59 a0 a1 a2

theorem c138 : W m 466 1 2 → ¬ W m 466 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 1) (drops (r := 466) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c139 : W m 466 1 4 → ¬ W m 466 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b3 (t := 1) (drops (r := 466) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c140 : E m 2 2 3 → ¬ W m 466 3 3 → W m 466 2 2 → False :=
  fun a0 a1 a2 => G3 466 2 2 3 lt23 lt39 a0 a1 a2

theorem c141 : E m 2 2 4 → ¬ W m 466 3 2 → W m 466 2 2 → W m 466 2 4 → False :=
  fun a0 a1 a2 a3 => G2 466 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c142 : E m 2 3 4 → ¬ W m 466 3 3 → W m 466 2 3 → W m 466 2 4 → False :=
  fun a0 a1 a2 a3 => G2 466 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c143 : E m 2 3 4 → W m 466 3 4 → ¬ W m 466 2 3 → ¬ W m 466 2 4 → False :=
  fun a0 a1 a2 a3 => G5 466 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c144 : E m 2 4 5 → W m 466 3 4 → ¬ W m 466 2 4 → False :=
  fun a0 a1 a2 => G0 466 2 4 5 lt45 lt59 a0 a1 a2

theorem c145 : E m 3 2 3 → W m 466 3 2 → False :=
  fun a0 a1 => G3 466 3 2 3 lt23 lt39 a0 (f0 h) a1

theorem c146 : E m 3 2 3 → W m 466 3 3 → False :=
  fun a0 a1 => G4 466 3 2 3 lt23 lt39 a0 (f0 h) a1

theorem c147 : W m 466 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b5 (t := 3) (drops (r := 466) (i := 3) (b := 5) (by decide) (by decide) a0 (f0 h)) a1 a2

theorem c148 : ¬ W m 466 3 4 → ¬ E m 3 1 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 a3 => b6 (t := 3) (rises (r := 466) (i := 4) (b := 1) (by decide) (by decide) a0 (f1 h)) a1 a2 a3

theorem c149 : E m 0 5 6 → W m 432 1 5 → False :=
  fun a0 a1 => G1 432 0 5 6 lt56 lt69 a0 a1 bitZero

theorem c150 : ¬ W m 432 1 5 → W m 432 2 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b7 (t := 1) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c151 : ¬ W m 432 2 5 → W m 432 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b7 (t := 2) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c152 : ¬ W m 432 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b7 (t := 3) (rises (r := 432) (i := 5) (b := 4) (by decide) (by decide) a0 (f2 h)) a1

theorem c153 : E m 0 2 3 → W m 498 1 2 → False :=
  fun a0 a1 => G0 498 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c154 : E m 0 2 3 → W m 498 1 3 → False :=
  fun a0 a1 => G5 498 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c155 : ¬ W m 498 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → False :=
  fun a0 a1 a2 => b8 (t := 0) (drops (r := 498) (i := 1) (b := 3) (by decide) (by decide) rfl a0) a1 a2

theorem c156 : W m 498 1 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b1 (t := 0) (rises (r := 498) (i := 2) (b := 1) (by decide) (by decide) bitZero a0) a1

theorem c157 : W m 498 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b2 (t := 0) (rises (r := 498) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c158 : E m 1 1 2 → ¬ W m 498 2 2 → W m 498 1 1 → False :=
  fun a0 a1 a2 => G3 498 1 1 2 lt12 lt29 a0 a1 a2

theorem c159 : E m 1 2 3 → W m 498 2 3 → ¬ W m 498 1 2 → ¬ W m 498 1 3 → False :=
  fun a0 a1 a2 a3 => G5 498 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c160 : W m 498 1 1 → ¬ W m 498 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → False :=
  fun a0 a1 a2 a3 => b8 (t := 1) (drops (r := 498) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c161 : ¬ W m 498 1 3 → W m 498 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b2 (t := 1) (rises (r := 498) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c162 : E m 2 1 2 → W m 498 3 1 → ¬ W m 498 2 2 → False :=
  fun a0 a1 a2 => G1 498 2 1 2 lt12 lt29 a0 a1 a2

theorem c163 : E m 2 1 2 → ¬ W m 498 3 2 → W m 498 2 1 → False :=
  fun a0 a1 a2 => G3 498 2 1 2 lt12 lt29 a0 a1 a2

theorem c164 : W m 498 2 1 → ¬ W m 498 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → False :=
  fun a0 a1 a2 a3 => b8 (t := 2) (drops (r := 498) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c165 : W m 498 2 2 → ¬ W m 498 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b9 (t := 2) (drops (r := 498) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c166 : ¬ W m 498 2 3 → W m 498 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b2 (t := 2) (rises (r := 498) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c167 : E m 3 1 2 → W m 498 3 1 → False :=
  fun a0 a1 => G3 498 3 1 2 lt12 lt29 a0 (f3 h) a1

theorem c168 : E m 3 1 3 → ¬ W m 498 3 1 → ¬ W m 498 3 3 → False :=
  fun a0 a1 a2 => G5 498 3 1 3 lt13 lt39 a0 (f4 h) a1 a2

theorem c169 : W m 498 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b9 (t := 3) (drops (r := 498) (i := 2) (b := 3) (by decide) (by decide) a0 (f3 h)) a1

theorem c170 : ¬ W m 498 3 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 => b2 (t := 3) (rises (r := 498) (i := 3) (b := 1) (by decide) (by decide) a0 (f4 h)) a1 a2

theorem c171 : E m 0 1 2 → ¬ W m 322 1 2 → False :=
  fun a0 a1 => G3 322 0 1 2 lt12 lt29 a0 a1 rfl

theorem c172 : E m 0 1 3 → ¬ W m 322 1 3 → False :=
  fun a0 a1 => G3 322 0 1 3 lt13 lt39 a0 a1 rfl

theorem c173 : E m 0 1 6 → ¬ W m 322 1 1 → False :=
  fun a0 a1 => G2 322 0 1 6 lt16 lt69 a0 a1 rfl rfl

theorem c174 : ¬ W m 322 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b10 (t := 0) (drops (r := 322) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c175 : E m 1 1 2 → ¬ W m 322 2 2 → W m 322 1 1 → False :=
  fun a0 a1 a2 => G3 322 1 1 2 lt12 lt29 a0 a1 a2

theorem c176 : E m 1 1 3 → ¬ W m 322 2 3 → W m 322 1 1 → False :=
  fun a0 a1 a2 => G3 322 1 1 3 lt13 lt39 a0 a1 a2

theorem c177 : E m 1 2 3 → ¬ W m 322 2 3 → W m 322 1 2 → False :=
  fun a0 a1 a2 => G3 322 1 2 3 lt23 lt39 a0 a1 a2

theorem c178 : E m 1 2 3 → ¬ W m 322 2 3 → W m 322 1 3 → False :=
  fun a0 a1 a2 => G4 322 1 2 3 lt23 lt39 a0 a1 a2

theorem c179 : E m 1 3 4 → ¬ W m 322 2 4 → W m 322 1 3 → False :=
  fun a0 a1 a2 => G3 322 1 3 4 lt34 lt49 a0 a1 a2

theorem c180 : E m 1 3 6 → ¬ W m 322 2 3 → W m 322 1 3 → W m 322 1 6 → False :=
  fun a0 a1 a2 a3 => G2 322 1 3 6 lt36 lt69 a0 a1 a2 a3

theorem c181 : W m 322 1 3 → ¬ W m 322 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → ¬ E m 1 3 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b11 (t := 1) (drops (r := 322) (i := 3) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c182 : E m 2 2 3 → ¬ W m 322 3 3 → W m 322 2 2 → False :=
  fun a0 a1 a2 => G3 322 2 2 3 lt23 lt39 a0 a1 a2

theorem c183 : E m 2 2 3 → ¬ W m 322 3 3 → W m 322 2 3 → False :=
  fun a0 a1 a2 => G4 322 2 2 3 lt23 lt39 a0 a1 a2

theorem c184 : E m 2 2 4 → ¬ W m 322 3 4 → W m 322 2 4 → False :=
  fun a0 a1 a2 => G4 322 2 2 4 lt24 lt49 a0 a1 a2

theorem c185 : E m 2 3 4 → ¬ W m 322 3 4 → W m 322 2 3 → False :=
  fun a0 a1 a2 => G3 322 2 3 4 lt34 lt49 a0 a1 a2

theorem c186 : E m 2 3 4 → ¬ W m 322 3 4 → W m 322 2 4 → False :=
  fun a0 a1 a2 => G4 322 2 3 4 lt34 lt49 a0 a1 a2

theorem c187 : E m 3 3 4 → W m 322 3 3 → False :=
  fun a0 a1 => G3 322 3 3 4 lt34 lt49 a0 (f5 h) a1

theorem c188 : E m 3 4 5 → W m 322 3 4 → False :=
  fun a0 a1 => G3 322 3 4 5 lt45 lt59 a0 (f6 h) a1

theorem c189 : E m 0 6 7 → ¬ W m 200 1 6 → False :=
  fun a0 a1 => G2 200 0 6 7 lt67 lt79 a0 a1 rfl rfl

theorem c190 : ¬ W m 200 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → ¬ E m 0 3 7 → ¬ E m 0 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b12 (t := 0) (drops (r := 200) (i := 3) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c191 : E m 1 3 6 → ¬ W m 200 2 3 → W m 200 1 3 → W m 200 1 6 → False :=
  fun a0 a1 a2 a3 => G2 200 1 3 6 lt36 lt69 a0 a1 a2 a3

theorem c192 : W m 200 1 3 → ¬ W m 200 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → ¬ E m 1 3 7 → ¬ E m 1 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b12 (t := 1) (drops (r := 200) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c193 : E m 2 3 4 → ¬ W m 200 3 4 → W m 200 2 3 → False :=
  fun a0 a1 a2 => G3 200 2 3 4 lt34 lt49 a0 a1 a2

theorem c194 : E m 3 4 5 → W m 200 3 4 → False :=
  fun a0 a1 => G3 200 3 4 5 lt45 lt59 a0 (f7 h) a1

theorem c195 : E m 0 2 3 → ¬ W m 340 1 3 → False :=
  fun a0 a1 => G3 340 0 2 3 lt23 lt39 a0 a1 rfl

theorem c196 : E m 0 3 5 → W m 340 1 5 → False :=
  fun a0 a1 => G5 340 0 3 5 lt35 lt59 a0 a1 bitZero bitZero

theorem c197 : E m 0 4 5 → ¬ W m 340 1 5 → False :=
  fun a0 a1 => G3 340 0 4 5 lt45 lt59 a0 a1 rfl

theorem c198 : E m 0 4 6 → ¬ W m 340 1 4 → False :=
  fun a0 a1 => G2 340 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c199 : ¬ W m 340 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b13 (t := 0) (drops (r := 340) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c200 : E m 1 3 4 → ¬ W m 340 2 3 → W m 340 1 3 → W m 340 1 4 → False :=
  fun a0 a1 a2 a3 => G2 340 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c201 : E m 1 3 5 → ¬ W m 340 2 3 → W m 340 1 3 → W m 340 1 5 → False :=
  fun a0 a1 a2 a3 => G2 340 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c202 : ¬ W m 340 1 5 → W m 340 2 5 → ¬ E m 1 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b14 (t := 1) (rises (r := 340) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c203 : W m 340 2 3 → ¬ W m 340 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b11 (t := 2) (drops (r := 340) (i := 3) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c204 : ¬ W m 340 2 5 → W m 340 3 5 → ¬ E m 2 2 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b14 (t := 2) (rises (r := 340) (i := 5) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c205 : E m 3 3 4 → W m 340 3 3 → False :=
  fun a0 a1 => G3 340 3 3 4 lt34 lt49 a0 (f8 h) a1

theorem c206 : ¬ W m 340 3 5 → ¬ E m 3 2 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 a3 => b14 (t := 3) (rises (r := 340) (i := 5) (b := 2) (by decide) (by decide) a0 (f9 h)) a1 a2 a3

theorem c207 : E m 0 1 2 → ¬ W m 474 1 2 → False :=
  fun a0 a1 => G3 474 0 1 2 lt12 lt29 a0 a1 rfl

theorem c208 : E m 0 3 4 → ¬ W m 474 1 3 → False :=
  fun a0 a1 => G2 474 0 3 4 lt34 lt49 a0 a1 rfl rfl

theorem c209 : ¬ W m 474 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 5 → False :=
  fun a0 a1 a2 a3 a4 => b0 (t := 0) (drops (r := 474) (i := 1) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c210 : ¬ W m 474 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b3 (t := 0) (drops (r := 474) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c211 : E m 1 1 3 → ¬ W m 474 2 3 → W m 474 1 3 → False :=
  fun a0 a1 a2 => G4 474 1 1 3 lt13 lt39 a0 a1 a2

theorem c212 : E m 1 1 4 → ¬ W m 474 2 1 → W m 474 1 1 → W m 474 1 4 → False :=
  fun a0 a1 a2 a3 => G2 474 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c213 : E m 1 2 3 → ¬ W m 474 2 3 → W m 474 1 3 → False :=
  fun a0 a1 a2 => G4 474 1 2 3 lt23 lt39 a0 a1 a2

theorem c214 : E m 1 2 4 → ¬ W m 474 2 2 → W m 474 1 2 → W m 474 1 4 → False :=
  fun a0 a1 a2 a3 => G2 474 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c215 : E m 2 1 3 → ¬ W m 474 3 1 → W m 474 2 1 → W m 474 2 3 → False :=
  fun a0 a1 a2 a3 => G2 474 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c216 : E m 2 2 3 → ¬ W m 474 3 2 → W m 474 2 2 → W m 474 2 3 → False :=
  fun a0 a1 a2 a3 => G2 474 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c217 : E m 3 1 2 → W m 474 3 1 → False :=
  fun a0 a1 => G3 474 3 1 2 lt12 lt29 a0 (f10 h) a1

theorem c218 : E m 3 1 2 → W m 474 3 2 → False :=
  fun a0 a1 => G4 474 3 1 2 lt12 lt29 a0 (f10 h) a1

theorem c219 : E m 0 1 2 → W m 450 1 1 → False :=
  fun a0 a1 => G1 450 0 1 2 lt12 lt29 a0 a1 bitZero

theorem c220 : E m 0 1 2 → ¬ W m 450 1 2 → False :=
  fun a0 a1 => G3 450 0 1 2 lt12 lt29 a0 a1 rfl

theorem c221 : E m 0 1 3 → ¬ W m 450 1 3 → False :=
  fun a0 a1 => G3 450 0 1 3 lt13 lt39 a0 a1 rfl

theorem c222 : E m 0 1 4 → W m 450 1 1 → False :=
  fun a0 a1 => G1 450 0 1 4 lt14 lt49 a0 a1 bitZero

theorem c223 : E m 0 1 5 → W m 450 1 1 → False :=
  fun a0 a1 => G1 450 0 1 5 lt15 lt59 a0 a1 bitZero

theorem c224 : ¬ W m 450 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 5 → False :=
  fun a0 a1 a2 a3 a4 => b0 (t := 0) (drops (r := 450) (i := 1) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c225 : W m 450 1 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b1 (t := 0) (rises (r := 450) (i := 2) (b := 1) (by decide) (by decide) bitZero a0) a1

theorem c226 : W m 450 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b2 (t := 0) (rises (r := 450) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c227 : E m 1 1 3 → ¬ W m 450 2 3 → W m 450 1 1 → False :=
  fun a0 a1 a2 => G3 450 1 1 3 lt13 lt39 a0 a1 a2

theorem c228 : E m 1 1 3 → W m 450 2 3 → ¬ W m 450 1 1 → ¬ W m 450 1 3 → False :=
  fun a0 a1 a2 a3 => G5 450 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c229 : E m 1 2 3 → ¬ W m 450 2 3 → W m 450 1 2 → False :=
  fun a0 a1 a2 => G3 450 1 2 3 lt23 lt39 a0 a1 a2

theorem c230 : E m 1 2 3 → ¬ W m 450 2 3 → W m 450 1 3 → False :=
  fun a0 a1 a2 => G4 450 1 2 3 lt23 lt39 a0 a1 a2

theorem c231 : E m 1 2 3 → W m 450 2 3 → ¬ W m 450 1 2 → ¬ W m 450 1 3 → False :=
  fun a0 a1 a2 a3 => G5 450 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c232 : E m 1 3 4 → ¬ W m 450 2 4 → W m 450 1 3 → False :=
  fun a0 a1 a2 => G3 450 1 3 4 lt34 lt49 a0 a1 a2

theorem c233 : W m 450 1 3 → ¬ W m 450 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b5 (t := 1) (drops (r := 450) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c234 : E m 2 1 3 → ¬ W m 450 3 3 → W m 450 2 3 → False :=
  fun a0 a1 a2 => G4 450 2 1 3 lt13 lt39 a0 a1 a2

theorem c235 : E m 2 2 3 → ¬ W m 450 3 3 → W m 450 2 3 → False :=
  fun a0 a1 a2 => G4 450 2 2 3 lt23 lt39 a0 a1 a2

theorem c236 : E m 2 3 4 → ¬ W m 450 3 4 → W m 450 2 3 → False :=
  fun a0 a1 a2 => G3 450 2 3 4 lt34 lt49 a0 a1 a2

theorem c237 : E m 2 3 4 → ¬ W m 450 3 4 → W m 450 2 4 → False :=
  fun a0 a1 a2 => G4 450 2 3 4 lt34 lt49 a0 a1 a2

theorem c238 : W m 450 2 3 → ¬ W m 450 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b5 (t := 2) (drops (r := 450) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c239 : W m 450 2 4 → ¬ W m 450 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b3 (t := 2) (drops (r := 450) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c240 : E m 3 2 4 → W m 450 3 4 → False :=
  fun a0 a1 => G4 450 3 2 4 lt24 lt49 a0 (f11 h) a1

theorem c241 : E m 3 3 4 → W m 450 3 3 → False :=
  fun a0 a1 => G3 450 3 3 4 lt34 lt49 a0 (f11 h) a1

theorem c242 : W m 450 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b3 (t := 3) (drops (r := 450) (i := 4) (b := 5) (by decide) (by decide) a0 (f11 h)) a1

theorem c243 : E m 0 2 3 → ¬ W m 244 1 3 → False :=
  fun a0 a1 => G3 244 0 2 3 lt23 lt39 a0 a1 rfl

theorem c244 : E m 0 4 5 → ¬ W m 244 1 4 → False :=
  fun a0 a1 => G2 244 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c245 : E m 0 4 5 → ¬ W m 244 1 5 → False :=
  fun a0 a1 => G3 244 0 4 5 lt45 lt59 a0 a1 rfl

theorem c246 : ¬ W m 244 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → ¬ E m 0 2 7 → ¬ E m 0 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b15 (t := 0) (drops (r := 244) (i := 2) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5 a6

theorem c247 : E m 1 2 5 → ¬ W m 244 2 2 → W m 244 1 2 → W m 244 1 5 → False :=
  fun a0 a1 a2 a3 => G2 244 1 2 5 lt25 lt59 a0 a1 a2 a3

theorem c248 : E m 1 3 4 → ¬ W m 244 2 3 → W m 244 1 3 → W m 244 1 4 → False :=
  fun a0 a1 a2 a3 => G2 244 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c249 : E m 1 3 4 → ¬ W m 244 2 4 → W m 244 1 3 → False :=
  fun a0 a1 a2 => G3 244 1 3 4 lt34 lt49 a0 a1 a2

theorem c250 : E m 1 3 4 → ¬ W m 244 2 4 → W m 244 1 4 → False :=
  fun a0 a1 a2 => G4 244 1 3 4 lt34 lt49 a0 a1 a2

theorem c251 : E m 2 2 4 → ¬ W m 244 3 2 → W m 244 2 2 → W m 244 2 4 → False :=
  fun a0 a1 a2 a3 => G2 244 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c252 : E m 2 3 4 → ¬ W m 244 3 3 → W m 244 2 3 → W m 244 2 4 → False :=
  fun a0 a1 a2 a3 => G2 244 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c253 : W m 244 2 3 → ¬ W m 244 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → ¬ E m 2 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b12 (t := 2) (drops (r := 244) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c254 : E m 3 2 3 → W m 244 3 2 → False :=
  fun a0 a1 => G3 244 3 2 3 lt23 lt39 a0 (f12 h) a1

theorem c255 : E m 3 2 3 → W m 244 3 3 → False :=
  fun a0 a1 => G4 244 3 2 3 lt23 lt39 a0 (f12 h) a1

theorem c256 : E m 0 1 5 → ¬ W m 226 1 1 → False :=
  fun a0 a1 => G2 226 0 1 5 lt15 lt59 a0 a1 rfl rfl

theorem c257 : E m 0 1 7 → ¬ W m 226 1 1 → False :=
  fun a0 a1 => G2 226 0 1 7 lt17 lt79 a0 a1 rfl rfl

theorem c258 : E m 1 1 2 → ¬ W m 226 2 2 → W m 226 1 1 → False :=
  fun a0 a1 a2 => G3 226 1 1 2 lt12 lt29 a0 a1 a2

theorem c259 : E m 2 2 3 → ¬ W m 226 3 3 → W m 226 2 2 → False :=
  fun a0 a1 a2 => G3 226 2 2 3 lt23 lt39 a0 a1 a2

theorem c260 : E m 3 3 4 → W m 226 3 3 → False :=
  fun a0 a1 => G3 226 3 3 4 lt34 lt49 a0 (f13 h) a1

theorem c261 : E m 0 1 3 → ¬ W m 418 1 3 → False :=
  fun a0 a1 => G3 418 0 1 3 lt13 lt39 a0 a1 rfl

theorem c262 : ¬ W m 418 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b16 (t := 0) (drops (r := 418) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c263 : E m 1 3 5 → ¬ W m 418 2 3 → W m 418 1 3 → W m 418 1 5 → False :=
  fun a0 a1 a2 a3 => G2 418 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c264 : E m 2 2 3 → ¬ W m 418 3 3 → W m 418 2 3 → False :=
  fun a0 a1 a2 => G4 418 2 2 3 lt23 lt39 a0 a1 a2

theorem c265 : E m 3 3 4 → W m 418 3 3 → False :=
  fun a0 a1 => G3 418 3 3 4 lt34 lt49 a0 (f14 h) a1

theorem c266 : E m 0 1 3 → ¬ W m 434 1 3 → False :=
  fun a0 a1 => G3 434 0 1 3 lt13 lt39 a0 a1 rfl

theorem c267 : E m 0 1 4 → ¬ W m 434 1 1 → False :=
  fun a0 a1 => G2 434 0 1 4 lt14 lt49 a0 a1 rfl rfl

theorem c268 : E m 0 1 4 → ¬ W m 434 1 4 → False :=
  fun a0 a1 => G3 434 0 1 4 lt14 lt49 a0 a1 rfl

theorem c269 : E m 0 1 5 → ¬ W m 434 1 1 → False :=
  fun a0 a1 => G2 434 0 1 5 lt15 lt59 a0 a1 rfl rfl

theorem c270 : E m 0 2 5 → ¬ W m 434 1 5 → False :=
  fun a0 a1 => G4 434 0 2 5 lt25 lt59 a0 a1 rfl

theorem c271 : E m 0 3 4 → ¬ W m 434 1 4 → False :=
  fun a0 a1 => G4 434 0 3 4 lt34 lt49 a0 a1 rfl

theorem c272 : E m 0 4 5 → ¬ W m 434 1 4 → False :=
  fun a0 a1 => G2 434 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c273 : ¬ W m 434 1 5 → ¬ E m 0 5 6 → False :=
  fun a0 a1 => b16 (t := 0) (drops (r := 434) (i := 5) (b := 6) (by decide) (by decide) rfl a0) a1

theorem c274 : E m 1 1 3 → ¬ W m 434 2 3 → W m 434 1 1 → False :=
  fun a0 a1 a2 => G3 434 1 1 3 lt13 lt39 a0 a1 a2

theorem c275 : E m 1 1 4 → ¬ W m 434 2 1 → W m 434 1 1 → W m 434 1 4 → False :=
  fun a0 a1 a2 a3 => G2 434 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c276 : E m 1 2 4 → ¬ W m 434 2 4 → W m 434 1 4 → False :=
  fun a0 a1 a2 => G4 434 1 2 4 lt24 lt49 a0 a1 a2

theorem c277 : E m 1 3 5 → ¬ W m 434 2 3 → W m 434 1 3 → W m 434 1 5 → False :=
  fun a0 a1 a2 a3 => G2 434 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c278 : E m 1 4 5 → ¬ W m 434 2 4 → W m 434 1 4 → W m 434 1 5 → False :=
  fun a0 a1 a2 a3 => G2 434 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c279 : E m 2 1 2 → ¬ W m 434 3 2 → W m 434 2 1 → False :=
  fun a0 a1 a2 => G3 434 2 1 2 lt12 lt29 a0 a1 a2

theorem c280 : E m 2 3 4 → ¬ W m 434 3 3 → W m 434 2 3 → W m 434 2 4 → False :=
  fun a0 a1 a2 a3 => G2 434 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c281 : E m 3 2 3 → W m 434 3 2 → False :=
  fun a0 a1 => G3 434 3 2 3 lt23 lt39 a0 (f15 h) a1

theorem c282 : E m 3 2 3 → W m 434 3 3 → False :=
  fun a0 a1 => G4 434 3 2 3 lt23 lt39 a0 (f15 h) a1

theorem c283 : ¬ W m 464 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b3 (t := 0) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c284 : W m 464 1 4 → ¬ W m 464 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b3 (t := 1) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c285 : W m 464 2 4 → ¬ W m 464 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b3 (t := 2) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c286 : W m 464 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b3 (t := 3) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 (f16 h)) a1

theorem c287 : E m 0 1 4 → ¬ W m 178 1 1 → False :=
  fun a0 a1 => G2 178 0 1 4 lt14 lt49 a0 a1 rfl rfl

theorem c288 : E m 1 1 2 → ¬ W m 178 2 2 → W m 178 1 1 → False :=
  fun a0 a1 a2 => G3 178 1 1 2 lt12 lt29 a0 a1 a2

theorem c289 : E m 2 2 3 → ¬ W m 178 3 3 → W m 178 2 2 → False :=
  fun a0 a1 a2 => G3 178 2 2 3 lt23 lt39 a0 a1 a2

theorem c290 : E m 3 3 4 → W m 178 3 3 → False :=
  fun a0 a1 => G3 178 3 3 4 lt34 lt49 a0 (f17 h) a1

theorem c291 : E m 0 1 2 → ¬ W m 458 1 2 → False :=
  fun a0 a1 => G3 458 0 1 2 lt12 lt29 a0 a1 rfl

theorem c292 : E m 0 3 4 → ¬ W m 458 1 4 → False :=
  fun a0 a1 => G3 458 0 3 4 lt34 lt49 a0 a1 rfl

theorem c293 : ¬ W m 458 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 5 → False :=
  fun a0 a1 a2 a3 a4 => b0 (t := 0) (drops (r := 458) (i := 1) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c294 : ¬ W m 458 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → False :=
  fun a0 a1 a2 => b5 (t := 0) (drops (r := 458) (i := 3) (b := 5) (by decide) (by decide) rfl a0) a1 a2

theorem c295 : E m 1 1 2 → ¬ W m 458 2 2 → W m 458 1 1 → False :=
  fun a0 a1 a2 => G3 458 1 1 2 lt12 lt29 a0 a1 a2

theorem c296 : E m 1 1 3 → ¬ W m 458 2 3 → W m 458 1 3 → False :=
  fun a0 a1 a2 => G4 458 1 1 3 lt13 lt39 a0 a1 a2

theorem c297 : E m 1 1 4 → ¬ W m 458 2 1 → W m 458 1 1 → W m 458 1 4 → False :=
  fun a0 a1 a2 a3 => G2 458 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c298 : E m 1 2 4 → ¬ W m 458 2 4 → W m 458 1 2 → False :=
  fun a0 a1 a2 => G3 458 1 2 4 lt24 lt49 a0 a1 a2

theorem c299 : E m 1 3 4 → ¬ W m 458 2 4 → W m 458 1 3 → False :=
  fun a0 a1 a2 => G3 458 1 3 4 lt34 lt49 a0 a1 a2

theorem c300 : W m 458 1 2 → ¬ W m 458 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 1) (drops (r := 458) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c301 : E m 2 1 2 → ¬ W m 458 3 2 → W m 458 2 1 → False :=
  fun a0 a1 a2 => G3 458 2 1 2 lt12 lt29 a0 a1 a2

theorem c302 : E m 2 2 4 → ¬ W m 458 3 2 → W m 458 2 2 → W m 458 2 4 → False :=
  fun a0 a1 a2 a3 => G2 458 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c303 : E m 2 3 4 → ¬ W m 458 3 3 → W m 458 2 3 → W m 458 2 4 → False :=
  fun a0 a1 a2 a3 => G2 458 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c304 : E m 3 2 3 → W m 458 3 2 → False :=
  fun a0 a1 => G3 458 3 2 3 lt23 lt39 a0 (f18 h) a1

theorem c305 : E m 3 2 3 → W m 458 3 3 → False :=
  fun a0 a1 => G4 458 3 2 3 lt23 lt39 a0 (f18 h) a1

theorem c306 : E m 0 3 4 → ¬ W m 248 1 3 → False :=
  fun a0 a1 => G2 248 0 3 4 lt34 lt49 a0 a1 rfl rfl

theorem c307 : E m 0 5 6 → ¬ W m 248 1 5 → False :=
  fun a0 a1 => G2 248 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c308 : E m 0 5 7 → ¬ W m 248 1 5 → False :=
  fun a0 a1 => G2 248 0 5 7 lt57 lt79 a0 a1 rfl rfl

theorem c309 : ¬ W m 248 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → ¬ E m 0 5 8 → False :=
  fun a0 a1 a2 a3 => b17 (t := 0) (drops (r := 248) (i := 5) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c310 : E m 1 3 5 → ¬ W m 248 2 3 → W m 248 1 3 → W m 248 1 5 → False :=
  fun a0 a1 a2 a3 => G2 248 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c311 : W m 248 2 3 → ¬ W m 248 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → ¬ E m 2 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b12 (t := 2) (drops (r := 248) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c312 : W m 248 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → ¬ E m 3 3 6 → ¬ E m 3 3 7 → ¬ E m 3 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b12 (t := 3) (drops (r := 248) (i := 3) (b := 8) (by decide) (by decide) a0 (f19 h)) a1 a2 a3 a4 a5

theorem c313 : E m 0 1 3 → ¬ W m 490 1 1 → False :=
  fun a0 a1 => G2 490 0 1 3 lt13 lt39 a0 a1 rfl rfl

theorem c314 : E m 0 1 3 → ¬ W m 490 1 3 → False :=
  fun a0 a1 => G3 490 0 1 3 lt13 lt39 a0 a1 rfl

theorem c315 : E m 0 2 3 → ¬ W m 490 1 3 → False :=
  fun a0 a1 => G4 490 0 2 3 lt23 lt39 a0 a1 rfl

theorem c316 : E m 0 3 4 → W m 490 1 3 → False :=
  fun a0 a1 => G1 490 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c317 : ¬ W m 490 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → False :=
  fun a0 a1 a2 a3 => b18 (t := 0) (drops (r := 490) (i := 1) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c318 : W m 490 1 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b1 (t := 0) (rises (r := 490) (i := 2) (b := 1) (by decide) (by decide) bitZero a0) a1

theorem c319 : E m 1 1 2 → ¬ W m 490 2 2 → W m 490 1 1 → False :=
  fun a0 a1 a2 => G3 490 1 1 2 lt12 lt29 a0 a1 a2

theorem c320 : E m 1 2 3 → W m 490 2 2 → ¬ W m 490 1 2 → False :=
  fun a0 a1 a2 => G0 490 1 2 3 lt23 lt39 a0 a1 a2

theorem c321 : E m 1 2 3 → W m 490 2 3 → ¬ W m 490 1 2 → ¬ W m 490 1 3 → False :=
  fun a0 a1 a2 a3 => G5 490 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c322 : W m 490 1 3 → ¬ W m 490 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b19 (t := 1) (drops (r := 490) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c323 : E m 2 1 2 → W m 490 3 1 → ¬ W m 490 2 2 → False :=
  fun a0 a1 a2 => G1 490 2 1 2 lt12 lt29 a0 a1 a2

theorem c324 : E m 2 2 3 → ¬ W m 490 3 2 → W m 490 2 2 → W m 490 2 3 → False :=
  fun a0 a1 a2 a3 => G2 490 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c325 : E m 2 2 3 → W m 490 3 3 → ¬ W m 490 2 2 → ¬ W m 490 2 3 → False :=
  fun a0 a1 a2 a3 => G5 490 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c326 : ¬ W m 490 2 3 → W m 490 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b2 (t := 2) (rises (r := 490) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c327 : E m 3 1 2 → W m 490 3 2 → False :=
  fun a0 a1 => G4 490 3 1 2 lt12 lt29 a0 (f20 h) a1

theorem c328 : E m 3 1 3 → ¬ W m 490 3 1 → ¬ W m 490 3 3 → False :=
  fun a0 a1 a2 => G5 490 3 1 3 lt13 lt39 a0 (f21 h) a1 a2

theorem c329 : W m 490 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → False :=
  fun a0 a1 a2 => b20 (t := 3) (drops (r := 490) (i := 2) (b := 4) (by decide) (by decide) a0 (f20 h)) a1 a2

theorem c330 : ¬ W m 490 3 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 => b2 (t := 3) (rises (r := 490) (i := 3) (b := 1) (by decide) (by decide) a0 (f21 h)) a1 a2

theorem c331 : E m 0 3 4 → ¬ W m 472 1 3 → False :=
  fun a0 a1 => G2 472 0 3 4 lt34 lt49 a0 a1 rfl rfl

theorem c332 : E m 0 3 4 → ¬ W m 472 1 4 → False :=
  fun a0 a1 => G3 472 0 3 4 lt34 lt49 a0 a1 rfl

theorem c333 : E m 0 3 5 → W m 472 1 3 → False :=
  fun a0 a1 => G1 472 0 3 5 lt35 lt59 a0 a1 bitZero

theorem c334 : E m 0 4 5 → W m 472 1 4 → False :=
  fun a0 a1 => G1 472 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c335 : ¬ W m 472 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → False :=
  fun a0 a1 a2 => b5 (t := 0) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) rfl a0) a1 a2

theorem c336 : ¬ W m 472 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b3 (t := 0) (drops (r := 472) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c337 : W m 472 1 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 => b21 (t := 0) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) bitZero a0) a1 a2

theorem c338 : E m 1 3 4 → ¬ W m 472 2 3 → W m 472 1 3 → W m 472 1 4 → False :=
  fun a0 a1 a2 a3 => G2 472 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c339 : E m 1 3 4 → ¬ W m 472 2 4 → W m 472 1 3 → False :=
  fun a0 a1 a2 => G3 472 1 3 4 lt34 lt49 a0 a1 a2

theorem c340 : E m 1 3 4 → W m 472 2 4 → ¬ W m 472 1 3 → ¬ W m 472 1 4 → False :=
  fun a0 a1 a2 a3 => G5 472 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c341 : E m 1 4 5 → W m 472 2 4 → ¬ W m 472 1 5 → False :=
  fun a0 a1 a2 => G1 472 1 4 5 lt45 lt59 a0 a1 a2

theorem c342 : W m 472 1 3 → ¬ W m 472 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b5 (t := 1) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c343 : ¬ W m 472 1 4 → W m 472 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b22 (t := 1) (rises (r := 472) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c344 : ¬ W m 472 1 5 → W m 472 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 => b21 (t := 1) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c345 : E m 2 3 4 → ¬ W m 472 3 3 → W m 472 2 3 → W m 472 2 4 → False :=
  fun a0 a1 a2 a3 => G2 472 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c346 : E m 2 4 5 → W m 472 3 4 → ¬ W m 472 2 5 → False :=
  fun a0 a1 a2 => G1 472 2 4 5 lt45 lt59 a0 a1 a2

theorem c347 : W m 472 2 3 → ¬ W m 472 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b5 (t := 2) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c348 : ¬ W m 472 2 4 → W m 472 3 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b22 (t := 2) (rises (r := 472) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c349 : ¬ W m 472 2 5 → W m 472 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b21 (t := 2) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c350 : E m 3 4 5 → ¬ W m 472 3 5 → False :=
  fun a0 a1 => G1 472 3 4 5 lt45 lt59 a0 (f22 h) a1

theorem c351 : W m 472 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b5 (t := 3) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) a0 (f23 h)) a1 a2

theorem c352 : ¬ W m 472 3 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b22 (t := 3) (rises (r := 472) (i := 4) (b := 3) (by decide) (by decide) a0 (f22 h)) a1

theorem c353 : ¬ W m 472 3 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 => b21 (t := 3) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) a0 (f24 h)) a1 a2

theorem c354 : E m 0 2 3 → ¬ W m 476 1 2 → False :=
  fun a0 a1 => G2 476 0 2 3 lt23 lt39 a0 a1 rfl rfl

theorem c355 : E m 0 2 3 → ¬ W m 476 1 3 → False :=
  fun a0 a1 => G3 476 0 2 3 lt23 lt39 a0 a1 rfl

theorem c356 : E m 0 4 5 → W m 476 1 4 → False :=
  fun a0 a1 => G1 476 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c357 : ¬ W m 476 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b3 (t := 0) (drops (r := 476) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c358 : W m 476 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 => b14 (t := 0) (rises (r := 476) (i := 5) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c359 : E m 1 3 4 → W m 476 2 3 → ¬ W m 476 1 4 → False :=
  fun a0 a1 a2 => G1 476 1 3 4 lt34 lt49 a0 a1 a2

theorem c360 : E m 1 3 4 → ¬ W m 476 2 3 → W m 476 1 3 → W m 476 1 4 → False :=
  fun a0 a1 a2 a3 => G2 476 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c361 : E m 1 3 5 → W m 476 2 3 → ¬ W m 476 1 5 → False :=
  fun a0 a1 a2 => G1 476 1 3 5 lt35 lt59 a0 a1 a2

theorem c362 : W m 476 1 2 → ¬ W m 476 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 1) (drops (r := 476) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c363 : W m 476 1 3 → ¬ W m 476 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b5 (t := 1) (drops (r := 476) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c364 : E m 2 2 3 → ¬ W m 476 3 2 → W m 476 2 2 → W m 476 2 3 → False :=
  fun a0 a1 a2 a3 => G2 476 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c365 : ¬ W m 476 2 3 → W m 476 3 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b23 (t := 2) (rises (r := 476) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c366 : W m 476 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → ¬ E m 3 2 5 → False :=
  fun a0 a1 a2 a3 => b4 (t := 3) (drops (r := 476) (i := 2) (b := 5) (by decide) (by decide) a0 (f25 h)) a1 a2 a3

theorem c367 : ¬ W m 476 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b23 (t := 3) (rises (r := 476) (i := 3) (b := 2) (by decide) (by decide) a0 (f26 h)) a1

theorem c368 : E m 0 1 6 → W m 435 1 1 → False :=
  fun a0 a1 => G1 435 0 1 6 lt16 lt69 a0 a1 bitZero

theorem c369 : E m 0 2 3 → W m 435 1 3 → False :=
  fun a0 a1 => G5 435 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c370 : E m 1 1 3 → W m 435 2 3 → ¬ W m 435 1 1 → ¬ W m 435 1 3 → False :=
  fun a0 a1 a2 a3 => G5 435 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c371 : E m 2 3 5 → W m 435 3 3 → ¬ W m 435 2 3 → False :=
  fun a0 a1 a2 => G0 435 2 3 5 lt35 lt59 a0 a1 a2

theorem c372 : E m 3 3 4 → ¬ W m 435 3 3 → False :=
  fun a0 a1 => G0 435 3 3 4 lt34 lt49 a0 (f27 h) a1

theorem c373 : E m 0 3 4 → W m 471 1 3 → False :=
  fun a0 a1 => G0 471 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c374 : E m 0 3 5 → W m 471 1 5 → False :=
  fun a0 a1 => G5 471 0 3 5 lt35 lt59 a0 a1 bitZero bitZero

theorem c375 : E m 0 4 5 → W m 471 1 4 → False :=
  fun a0 a1 => G1 471 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c376 : E m 1 2 5 → W m 471 2 2 → ¬ W m 471 1 5 → False :=
  fun a0 a1 a2 => G1 471 1 2 5 lt25 lt59 a0 a1 a2

theorem c377 : E m 1 3 4 → W m 471 2 3 → ¬ W m 471 1 3 → False :=
  fun a0 a1 a2 => G0 471 1 3 4 lt34 lt49 a0 a1 a2

theorem c378 : E m 1 3 4 → W m 471 2 3 → ¬ W m 471 1 4 → False :=
  fun a0 a1 a2 => G1 471 1 3 4 lt34 lt49 a0 a1 a2

theorem c379 : E m 1 3 5 → W m 471 2 3 → ¬ W m 471 1 3 → False :=
  fun a0 a1 a2 => G0 471 1 3 5 lt35 lt59 a0 a1 a2

theorem c380 : E m 1 4 5 → W m 471 2 4 → ¬ W m 471 1 5 → False :=
  fun a0 a1 a2 => G1 471 1 4 5 lt45 lt59 a0 a1 a2

theorem c381 : E m 2 2 3 → W m 471 3 2 → ¬ W m 471 2 3 → False :=
  fun a0 a1 a2 => G1 471 2 2 3 lt23 lt39 a0 a1 a2

theorem c382 : E m 2 2 4 → W m 471 3 2 → ¬ W m 471 2 2 → False :=
  fun a0 a1 a2 => G0 471 2 2 4 lt24 lt49 a0 a1 a2

theorem c383 : E m 2 3 4 → W m 471 3 3 → ¬ W m 471 2 4 → False :=
  fun a0 a1 a2 => G1 471 2 3 4 lt34 lt49 a0 a1 a2

theorem c384 : E m 2 3 5 → W m 471 3 3 → ¬ W m 471 2 3 → False :=
  fun a0 a1 a2 => G0 471 2 3 5 lt35 lt59 a0 a1 a2

theorem c385 : E m 3 2 3 → ¬ W m 471 3 2 → False :=
  fun a0 a1 => G0 471 3 2 3 lt23 lt39 a0 (f28 h) a1

theorem c386 : E m 3 2 3 → ¬ W m 471 3 3 → False :=
  fun a0 a1 => G1 471 3 2 3 lt23 lt39 a0 (f28 h) a1

theorem c387 : E m 0 3 4 → ¬ W m 216 1 3 → False :=
  fun a0 a1 => G2 216 0 3 4 lt34 lt49 a0 a1 rfl rfl

theorem c388 : E m 0 4 5 → ¬ W m 216 1 5 → False :=
  fun a0 a1 => G3 216 0 4 5 lt45 lt59 a0 a1 rfl

theorem c389 : E m 0 4 6 → ¬ W m 216 1 4 → False :=
  fun a0 a1 => G2 216 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c390 : E m 0 4 7 → ¬ W m 216 1 4 → False :=
  fun a0 a1 => G2 216 0 4 7 lt47 lt79 a0 a1 rfl rfl

theorem c391 : ¬ W m 216 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → ¬ E m 0 3 7 → ¬ E m 0 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b12 (t := 0) (drops (r := 216) (i := 3) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c392 : ¬ W m 216 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → ¬ E m 0 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b24 (t := 0) (drops (r := 216) (i := 4) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c393 : E m 1 3 4 → ¬ W m 216 2 3 → W m 216 1 3 → W m 216 1 4 → False :=
  fun a0 a1 a2 a3 => G2 216 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c394 : E m 1 3 5 → ¬ W m 216 2 3 → W m 216 1 3 → W m 216 1 5 → False :=
  fun a0 a1 a2 a3 => G2 216 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c395 : W m 216 1 3 → ¬ W m 216 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → ¬ E m 1 3 7 → ¬ E m 1 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b12 (t := 1) (drops (r := 216) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c396 : W m 216 2 3 → ¬ W m 216 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → ¬ E m 2 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b12 (t := 2) (drops (r := 216) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c397 : E m 3 3 4 → W m 216 3 3 → False :=
  fun a0 a1 => G3 216 3 3 4 lt34 lt49 a0 (f29 h) a1

theorem c398 : ¬ W m 451 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → ¬ E m 0 0 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b25 (t := 0) (drops (r := 451) (i := 0) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c399 : E m 1 0 1 → ¬ W m 451 2 1 → W m 451 1 0 → False :=
  fun a0 a1 a2 => G3 451 1 0 1 lt01 lt19 a0 a1 a2

theorem c400 : E m 2 1 3 → ¬ W m 451 3 3 → W m 451 2 1 → False :=
  fun a0 a1 a2 => G3 451 2 1 3 lt13 lt39 a0 a1 a2

theorem c401 : E m 3 2 3 → W m 451 3 3 → False :=
  fun a0 a1 => G4 451 3 2 3 lt23 lt39 a0 (f30 h) a1

theorem c402 : E m 0 1 5 → ¬ W m 250 1 1 → False :=
  fun a0 a1 => G2 250 0 1 5 lt15 lt59 a0 a1 rfl rfl

theorem c403 : E m 0 3 4 → ¬ W m 250 1 3 → False :=
  fun a0 a1 => G2 250 0 3 4 lt34 lt49 a0 a1 rfl rfl

theorem c404 : E m 0 3 4 → ¬ W m 250 1 4 → False :=
  fun a0 a1 => G3 250 0 3 4 lt34 lt49 a0 a1 rfl

theorem c405 : E m 1 1 4 → ¬ W m 250 2 1 → W m 250 1 1 → W m 250 1 4 → False :=
  fun a0 a1 a2 a3 => G2 250 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c406 : E m 1 2 3 → ¬ W m 250 2 3 → W m 250 1 3 → False :=
  fun a0 a1 a2 => G4 250 1 2 3 lt23 lt39 a0 a1 a2

theorem c407 : E m 2 1 3 → ¬ W m 250 3 1 → W m 250 2 1 → W m 250 2 3 → False :=
  fun a0 a1 a2 a3 => G2 250 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c408 : E m 3 1 2 → W m 250 3 1 → False :=
  fun a0 a1 => G3 250 3 1 2 lt12 lt29 a0 (f31 h) a1

theorem c409 : E m 0 3 4 → W m 456 1 3 → False :=
  fun a0 a1 => G1 456 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c410 : ¬ W m 456 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → False :=
  fun a0 a1 a2 => b5 (t := 0) (drops (r := 456) (i := 3) (b := 5) (by decide) (by decide) rfl a0) a1 a2

theorem c411 : W m 456 1 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b22 (t := 0) (rises (r := 456) (i := 4) (b := 3) (by decide) (by decide) bitZero a0) a1

theorem c412 : W m 456 1 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 => b21 (t := 0) (rises (r := 456) (i := 5) (b := 3) (by decide) (by decide) bitZero a0) a1 a2

theorem c413 : E m 1 3 4 → W m 456 2 3 → ¬ W m 456 1 4 → False :=
  fun a0 a1 a2 => G1 456 1 3 4 lt34 lt49 a0 a1 a2

theorem c414 : E m 1 3 4 → ¬ W m 456 2 4 → W m 456 1 3 → False :=
  fun a0 a1 a2 => G3 456 1 3 4 lt34 lt49 a0 a1 a2

theorem c415 : W m 456 1 3 → ¬ W m 456 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b5 (t := 1) (drops (r := 456) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c416 : ¬ W m 456 1 3 → W m 456 2 3 → False :=
  fun a0 a1 => b26 (t := 1) (rises (r := 456) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c417 : ¬ W m 456 1 5 → W m 456 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 => b21 (t := 1) (rises (r := 456) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c418 : E m 2 3 4 → ¬ W m 456 3 4 → W m 456 2 3 → False :=
  fun a0 a1 a2 => G3 456 2 3 4 lt34 lt49 a0 a1 a2

theorem c419 : W m 456 2 3 → ¬ W m 456 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b5 (t := 2) (drops (r := 456) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c420 : ¬ W m 456 2 3 → W m 456 3 3 → False :=
  fun a0 a1 => b26 (t := 2) (rises (r := 456) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c421 : W m 456 2 4 → ¬ W m 456 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b3 (t := 2) (drops (r := 456) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c422 : ¬ W m 456 2 5 → W m 456 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b21 (t := 2) (rises (r := 456) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c423 : E m 3 3 4 → W m 456 3 3 → False :=
  fun a0 a1 => G3 456 3 3 4 lt34 lt49 a0 (f32 h) a1

theorem c424 : E m 3 3 4 → W m 456 3 4 → False :=
  fun a0 a1 => G4 456 3 3 4 lt34 lt49 a0 (f32 h) a1

theorem c425 : E m 3 3 5 → ¬ W m 456 3 3 → ¬ W m 456 3 5 → False :=
  fun a0 a1 a2 => G5 456 3 3 5 lt35 lt59 a0 (f33 h) a1 a2

theorem c426 : W m 456 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b3 (t := 3) (drops (r := 456) (i := 4) (b := 5) (by decide) (by decide) a0 (f32 h)) a1

theorem c427 : ¬ W m 506 1 1 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b27 (t := 0) (drops (r := 506) (i := 1) (b := 2) (by decide) (by decide) rfl a0) a1

theorem c428 : W m 506 1 1 → ¬ W m 506 2 1 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b27 (t := 1) (drops (r := 506) (i := 1) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c429 : W m 506 2 1 → ¬ W m 506 3 1 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b27 (t := 2) (drops (r := 506) (i := 1) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c430 : W m 506 3 1 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b27 (t := 3) (drops (r := 506) (i := 1) (b := 2) (by decide) (by decide) a0 (f34 h)) a1

theorem c431 : E m 0 1 2 → ¬ W m 146 1 2 → False :=
  fun a0 a1 => G3 146 0 1 2 lt12 lt29 a0 a1 rfl

theorem c432 : E m 0 1 3 → ¬ W m 146 1 3 → False :=
  fun a0 a1 => G3 146 0 1 3 lt13 lt39 a0 a1 rfl

theorem c433 : E m 0 2 4 → ¬ W m 146 1 4 → False :=
  fun a0 a1 => G4 146 0 2 4 lt24 lt49 a0 a1 rfl

theorem c434 : E m 0 3 4 → ¬ W m 146 1 4 → False :=
  fun a0 a1 => G4 146 0 3 4 lt34 lt49 a0 a1 rfl

theorem c435 : E m 0 4 5 → ¬ W m 146 1 5 → False :=
  fun a0 a1 => G3 146 0 4 5 lt45 lt59 a0 a1 rfl

theorem c436 : E m 0 4 7 → ¬ W m 146 1 4 → False :=
  fun a0 a1 => G2 146 0 4 7 lt47 lt79 a0 a1 rfl rfl

theorem c437 : E m 1 2 4 → ¬ W m 146 2 2 → W m 146 1 2 → W m 146 1 4 → False :=
  fun a0 a1 a2 a3 => G2 146 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c438 : E m 1 3 4 → ¬ W m 146 2 3 → W m 146 1 3 → W m 146 1 4 → False :=
  fun a0 a1 a2 a3 => G2 146 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c439 : E m 1 3 5 → ¬ W m 146 2 3 → W m 146 1 3 → W m 146 1 5 → False :=
  fun a0 a1 a2 a3 => G2 146 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c440 : E m 2 2 3 → ¬ W m 146 3 3 → W m 146 2 2 → False :=
  fun a0 a1 a2 => G3 146 2 2 3 lt23 lt39 a0 a1 a2

theorem c441 : E m 2 3 4 → ¬ W m 146 3 4 → W m 146 2 3 → False :=
  fun a0 a1 a2 => G3 146 2 3 4 lt34 lt49 a0 a1 a2

theorem c442 : E m 2 3 5 → ¬ W m 146 3 5 → W m 146 2 3 → False :=
  fun a0 a1 a2 => G3 146 2 3 5 lt35 lt59 a0 a1 a2

theorem c443 : E m 3 3 5 → W m 146 3 3 → False :=
  fun a0 a1 => G3 146 3 3 5 lt35 lt59 a0 (f35 h) a1

theorem c444 : E m 3 4 5 → W m 146 3 4 → False :=
  fun a0 a1 => G3 146 3 4 5 lt45 lt59 a0 (f35 h) a1

theorem c445 : E m 3 4 5 → W m 146 3 5 → False :=
  fun a0 a1 => G4 146 3 4 5 lt45 lt59 a0 (f35 h) a1

theorem c446 : E m 0 1 5 → W m 467 1 1 → False :=
  fun a0 a1 => G1 467 0 1 5 lt15 lt59 a0 a1 bitZero

theorem c447 : E m 0 2 3 → W m 467 1 3 → False :=
  fun a0 a1 => G5 467 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c448 : E m 1 1 3 → W m 467 2 3 → ¬ W m 467 1 1 → ¬ W m 467 1 3 → False :=
  fun a0 a1 a2 a3 => G5 467 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c449 : E m 2 3 5 → W m 467 3 3 → ¬ W m 467 2 3 → False :=
  fun a0 a1 a2 => G0 467 2 3 5 lt35 lt59 a0 a1 a2

theorem c450 : E m 3 3 4 → ¬ W m 467 3 3 → False :=
  fun a0 a1 => G0 467 3 3 4 lt34 lt49 a0 (f36 h) a1

theorem c451 : E m 0 1 2 → ¬ W m 482 1 2 → False :=
  fun a0 a1 => G3 482 0 1 2 lt12 lt29 a0 a1 rfl

theorem c452 : E m 0 1 3 → ¬ W m 482 1 3 → False :=
  fun a0 a1 => G3 482 0 1 3 lt13 lt39 a0 a1 rfl

theorem c453 : ¬ W m 482 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → False :=
  fun a0 a1 a2 a3 => b18 (t := 0) (drops (r := 482) (i := 1) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c454 : E m 1 1 2 → ¬ W m 482 2 2 → W m 482 1 1 → False :=
  fun a0 a1 a2 => G3 482 1 1 2 lt12 lt29 a0 a1 a2

theorem c455 : E m 1 1 3 → ¬ W m 482 2 3 → W m 482 1 1 → False :=
  fun a0 a1 a2 => G3 482 1 1 3 lt13 lt39 a0 a1 a2

theorem c456 : E m 1 2 3 → ¬ W m 482 2 3 → W m 482 1 2 → False :=
  fun a0 a1 a2 => G3 482 1 2 3 lt23 lt39 a0 a1 a2

theorem c457 : E m 1 2 3 → ¬ W m 482 2 3 → W m 482 1 3 → False :=
  fun a0 a1 a2 => G4 482 1 2 3 lt23 lt39 a0 a1 a2

theorem c458 : W m 482 1 1 → ¬ W m 482 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b18 (t := 1) (drops (r := 482) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c459 : W m 482 1 2 → ¬ W m 482 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b20 (t := 1) (drops (r := 482) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c460 : W m 482 1 3 → ¬ W m 482 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b19 (t := 1) (drops (r := 482) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c461 : E m 2 1 2 → ¬ W m 482 3 2 → W m 482 2 1 → False :=
  fun a0 a1 a2 => G3 482 2 1 2 lt12 lt29 a0 a1 a2

theorem c462 : E m 2 1 3 → ¬ W m 482 3 3 → W m 482 2 1 → False :=
  fun a0 a1 a2 => G3 482 2 1 3 lt13 lt39 a0 a1 a2

theorem c463 : E m 2 1 3 → ¬ W m 482 3 3 → W m 482 2 3 → False :=
  fun a0 a1 a2 => G4 482 2 1 3 lt13 lt39 a0 a1 a2

theorem c464 : E m 2 2 3 → ¬ W m 482 3 3 → W m 482 2 2 → False :=
  fun a0 a1 a2 => G3 482 2 2 3 lt23 lt39 a0 a1 a2

theorem c465 : E m 2 2 3 → ¬ W m 482 3 3 → W m 482 2 3 → False :=
  fun a0 a1 a2 => G4 482 2 2 3 lt23 lt39 a0 a1 a2

theorem c466 : W m 482 2 2 → ¬ W m 482 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b20 (t := 2) (drops (r := 482) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c467 : W m 482 2 3 → ¬ W m 482 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b19 (t := 2) (drops (r := 482) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c468 : E m 3 2 3 → W m 482 3 2 → False :=
  fun a0 a1 => G3 482 3 2 3 lt23 lt39 a0 (f37 h) a1

theorem c469 : E m 3 2 3 → W m 482 3 3 → False :=
  fun a0 a1 => G4 482 3 2 3 lt23 lt39 a0 (f37 h) a1

theorem c470 : W m 482 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b19 (t := 3) (drops (r := 482) (i := 3) (b := 4) (by decide) (by decide) a0 (f37 h)) a1

theorem c471 : E m 0 2 3 → ¬ W m 502 1 3 → False :=
  fun a0 a1 => G3 502 0 2 3 lt23 lt39 a0 a1 rfl

theorem c472 : ¬ W m 502 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → False :=
  fun a0 a1 a2 => b8 (t := 0) (drops (r := 502) (i := 1) (b := 3) (by decide) (by decide) rfl a0) a1 a2

theorem c473 : W m 502 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b2 (t := 0) (rises (r := 502) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c474 : W m 502 1 1 → ¬ W m 502 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → False :=
  fun a0 a1 a2 a3 => b8 (t := 1) (drops (r := 502) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c475 : W m 502 1 3 → ¬ W m 502 2 3 → False :=
  fun a0 a1 => b28 (t := 1) (drops (r := 502) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c476 : ¬ W m 502 1 3 → W m 502 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b2 (t := 1) (rises (r := 502) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c477 : E m 2 2 3 → W m 502 3 2 → ¬ W m 502 2 3 → False :=
  fun a0 a1 a2 => G1 502 2 2 3 lt23 lt39 a0 a1 a2

theorem c478 : W m 502 2 1 → ¬ W m 502 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → False :=
  fun a0 a1 a2 a3 => b8 (t := 2) (drops (r := 502) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c479 : W m 502 2 3 → ¬ W m 502 3 3 → False :=
  fun a0 a1 => b28 (t := 2) (drops (r := 502) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c480 : ¬ W m 502 2 3 → W m 502 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b2 (t := 2) (rises (r := 502) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c481 : E m 3 1 3 → W m 502 3 1 → W m 502 3 3 → False :=
  fun a0 a1 a2 => G2 502 3 1 3 lt13 lt39 a0 (f38 h) a1 a2

theorem c482 : E m 3 2 3 → ¬ W m 502 3 3 → False :=
  fun a0 a1 => G1 502 3 2 3 lt23 lt39 a0 (f39 h) a1

theorem c483 : ¬ W m 502 3 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b1 (t := 3) (rises (r := 502) (i := 2) (b := 1) (by decide) (by decide) a0 (f39 h)) a1

theorem c484 : ¬ W m 488 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b19 (t := 0) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c485 : W m 488 1 3 → ¬ W m 488 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b19 (t := 1) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c486 : W m 488 2 3 → ¬ W m 488 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b19 (t := 2) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c487 : W m 488 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b19 (t := 3) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 (f40 h)) a1

theorem c488 : E m 0 1 2 → ¬ W m 258 1 2 → False :=
  fun a0 a1 => G3 258 0 1 2 lt12 lt29 a0 a1 rfl

theorem c489 : E m 0 1 3 → ¬ W m 258 1 3 → False :=
  fun a0 a1 => G3 258 0 1 3 lt13 lt39 a0 a1 rfl

theorem c490 : ¬ W m 258 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 5 → ¬ E m 0 1 6 → ¬ E m 0 1 7 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b29 (t := 0) (drops (r := 258) (i := 1) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5 a6

theorem c491 : E m 1 1 2 → ¬ W m 258 2 2 → W m 258 1 1 → False :=
  fun a0 a1 a2 => G3 258 1 1 2 lt12 lt29 a0 a1 a2

theorem c492 : E m 1 1 3 → ¬ W m 258 2 3 → W m 258 1 1 → False :=
  fun a0 a1 a2 => G3 258 1 1 3 lt13 lt39 a0 a1 a2

theorem c493 : E m 1 2 3 → ¬ W m 258 2 3 → W m 258 1 2 → False :=
  fun a0 a1 a2 => G3 258 1 2 3 lt23 lt39 a0 a1 a2

theorem c494 : E m 1 3 4 → ¬ W m 258 2 4 → W m 258 1 3 → False :=
  fun a0 a1 a2 => G3 258 1 3 4 lt34 lt49 a0 a1 a2

theorem c495 : W m 258 1 3 → ¬ W m 258 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → ¬ E m 1 3 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b11 (t := 1) (drops (r := 258) (i := 3) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c496 : E m 2 2 3 → ¬ W m 258 3 3 → W m 258 2 2 → False :=
  fun a0 a1 a2 => G3 258 2 2 3 lt23 lt39 a0 a1 a2

theorem c497 : E m 2 3 5 → ¬ W m 258 3 5 → W m 258 2 3 → False :=
  fun a0 a1 a2 => G3 258 2 3 5 lt35 lt59 a0 a1 a2

theorem c498 : E m 2 4 5 → ¬ W m 258 3 5 → W m 258 2 4 → False :=
  fun a0 a1 a2 => G3 258 2 4 5 lt45 lt59 a0 a1 a2

theorem c499 : E m 3 3 4 → W m 258 3 3 → False :=
  fun a0 a1 => G3 258 3 3 4 lt34 lt49 a0 (f41 h) a1

theorem c500 : E m 3 5 6 → W m 258 3 5 → False :=
  fun a0 a1 => G3 258 3 5 6 lt56 lt69 a0 (f42 h) a1

theorem c501 : ¬ W m 84 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → ¬ E m 0 2 7 → ¬ E m 0 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b15 (t := 0) (drops (r := 84) (i := 2) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5 a6

theorem c502 : E m 1 2 3 → ¬ W m 84 2 3 → W m 84 1 2 → False :=
  fun a0 a1 a2 => G3 84 1 2 3 lt23 lt39 a0 a1 a2

theorem c503 : E m 2 3 4 → ¬ W m 84 3 4 → W m 84 2 3 → False :=
  fun a0 a1 a2 => G3 84 2 3 4 lt34 lt49 a0 a1 a2

theorem c504 : E m 3 4 5 → W m 84 3 4 → False :=
  fun a0 a1 => G3 84 3 4 5 lt45 lt59 a0 (f43 h) a1

theorem c505 : E m 0 0 3 → ¬ W m 499 1 3 → False :=
  fun a0 a1 => G3 499 0 0 3 lt03 lt39 a0 a1 rfl

theorem c506 : E m 0 1 2 → W m 499 1 1 → False :=
  fun a0 a1 => G1 499 0 1 2 lt12 lt29 a0 a1 bitZero

theorem c507 : E m 0 1 3 → ¬ W m 499 1 3 → False :=
  fun a0 a1 => G3 499 0 1 3 lt13 lt39 a0 a1 rfl

theorem c508 : E m 0 2 3 → W m 499 1 2 → False :=
  fun a0 a1 => G0 499 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c509 : E m 0 2 3 → W m 499 1 3 → False :=
  fun a0 a1 => G5 499 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c510 : W m 499 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b30 (t := 0) (rises (r := 499) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c511 : W m 499 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b31 (t := 0) (rises (r := 499) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c512 : E m 1 1 3 → W m 499 2 3 → ¬ W m 499 1 1 → ¬ W m 499 1 3 → False :=
  fun a0 a1 a2 a3 => G5 499 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c513 : E m 1 2 3 → W m 499 2 3 → ¬ W m 499 1 2 → ¬ W m 499 1 3 → False :=
  fun a0 a1 a2 a3 => G5 499 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c514 : ¬ W m 499 1 1 → W m 499 2 1 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b32 (t := 1) (rises (r := 499) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c515 : ¬ W m 499 1 3 → W m 499 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b31 (t := 1) (rises (r := 499) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c516 : E m 2 1 3 → W m 499 3 3 → ¬ W m 499 2 1 → ¬ W m 499 2 3 → False :=
  fun a0 a1 a2 a3 => G5 499 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c517 : E m 2 2 3 → W m 499 3 2 → ¬ W m 499 2 3 → False :=
  fun a0 a1 a2 => G1 499 2 2 3 lt23 lt39 a0 a1 a2

theorem c518 : ¬ W m 499 2 3 → W m 499 3 3 → ¬ E m 2 0 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b31 (t := 2) (rises (r := 499) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c519 : E m 3 2 3 → ¬ W m 499 3 2 → False :=
  fun a0 a1 => G0 499 3 2 3 lt23 lt39 a0 (f44 h) a1

theorem c520 : E m 3 2 3 → ¬ W m 499 3 3 → False :=
  fun a0 a1 => G1 499 3 2 3 lt23 lt39 a0 (f44 h) a1

theorem c521 : ¬ W m 499 3 2 → ¬ E m 3 0 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 a2 => b30 (t := 3) (rises (r := 499) (i := 2) (b := 0) (by decide) (by decide) a0 (f44 h)) a1 a2

theorem c522 : E m 0 2 5 → ¬ W m 220 1 5 → False :=
  fun a0 a1 => G3 220 0 2 5 lt25 lt59 a0 a1 rfl

theorem c523 : E m 0 3 4 → ¬ W m 220 1 3 → False :=
  fun a0 a1 => G2 220 0 3 4 lt34 lt49 a0 a1 rfl rfl

theorem c524 : ¬ W m 220 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → ¬ E m 0 2 7 → ¬ E m 0 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b15 (t := 0) (drops (r := 220) (i := 2) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5 a6

theorem c525 : E m 1 2 3 → ¬ W m 220 2 2 → W m 220 1 2 → W m 220 1 3 → False :=
  fun a0 a1 a2 a3 => G2 220 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c526 : E m 1 3 5 → ¬ W m 220 2 3 → W m 220 1 3 → W m 220 1 5 → False :=
  fun a0 a1 a2 a3 => G2 220 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c527 : W m 220 2 2 → ¬ W m 220 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → ¬ E m 2 2 7 → ¬ E m 2 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b15 (t := 2) (drops (r := 220) (i := 2) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c528 : W m 220 2 3 → ¬ W m 220 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → ¬ E m 2 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b12 (t := 2) (drops (r := 220) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c529 : E m 3 2 3 → W m 220 3 2 → False :=
  fun a0 a1 => G3 220 3 2 3 lt23 lt39 a0 (f45 h) a1

theorem c530 : E m 3 2 3 → W m 220 3 3 → False :=
  fun a0 a1 => G4 220 3 2 3 lt23 lt39 a0 (f45 h) a1

theorem c531 : E m 0 4 5 → W m 478 1 4 → False :=
  fun a0 a1 => G1 478 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c532 : W m 478 1 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b33 (t := 0) (rises (r := 478) (i := 5) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c533 : E m 1 3 4 → W m 478 2 3 → ¬ W m 478 1 4 → False :=
  fun a0 a1 a2 => G1 478 1 3 4 lt34 lt49 a0 a1 a2

theorem c534 : E m 1 3 5 → W m 478 2 3 → ¬ W m 478 1 5 → False :=
  fun a0 a1 a2 => G1 478 1 3 5 lt35 lt59 a0 a1 a2

theorem c535 : ¬ W m 478 1 4 → W m 478 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b6 (t := 1) (rises (r := 478) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c536 : E m 2 2 3 → W m 478 3 2 → ¬ W m 478 2 3 → False :=
  fun a0 a1 a2 => G1 478 2 2 3 lt23 lt39 a0 a1 a2

theorem c537 : E m 2 3 4 → W m 478 3 3 → ¬ W m 478 2 3 → False :=
  fun a0 a1 a2 => G0 478 2 3 4 lt34 lt49 a0 a1 a2

theorem c538 : E m 2 3 4 → W m 478 3 3 → ¬ W m 478 2 4 → False :=
  fun a0 a1 a2 => G1 478 2 3 4 lt34 lt49 a0 a1 a2

theorem c539 : ¬ W m 478 2 3 → W m 478 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b2 (t := 2) (rises (r := 478) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c540 : E m 3 2 3 → ¬ W m 478 3 3 → False :=
  fun a0 a1 => G1 478 3 2 3 lt23 lt39 a0 (f46 h) a1

theorem c541 : ¬ W m 478 3 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b1 (t := 3) (rises (r := 478) (i := 2) (b := 1) (by decide) (by decide) a0 (f46 h)) a1

theorem c542 : E m 0 1 3 → ¬ W m 274 1 3 → False :=
  fun a0 a1 => G3 274 0 1 3 lt13 lt39 a0 a1 rfl

theorem c543 : ¬ W m 274 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b13 (t := 0) (drops (r := 274) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c544 : E m 1 3 4 → ¬ W m 274 2 3 → W m 274 1 3 → W m 274 1 4 → False :=
  fun a0 a1 a2 a3 => G2 274 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c545 : E m 2 3 5 → ¬ W m 274 3 5 → W m 274 2 3 → False :=
  fun a0 a1 a2 => G3 274 2 3 5 lt35 lt59 a0 a1 a2

theorem c546 : E m 3 4 5 → W m 274 3 5 → False :=
  fun a0 a1 => G4 274 3 4 5 lt45 lt59 a0 (f47 h) a1

theorem c547 : E m 0 2 3 → ¬ W m 252 1 2 → False :=
  fun a0 a1 => G2 252 0 2 3 lt23 lt39 a0 a1 rfl rfl

theorem c548 : E m 0 2 3 → ¬ W m 252 1 3 → False :=
  fun a0 a1 => G3 252 0 2 3 lt23 lt39 a0 a1 rfl

theorem c549 : E m 0 4 5 → ¬ W m 252 1 4 → False :=
  fun a0 a1 => G2 252 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c550 : E m 1 3 4 → ¬ W m 252 2 3 → W m 252 1 3 → W m 252 1 4 → False :=
  fun a0 a1 a2 a3 => G2 252 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c551 : W m 252 1 2 → ¬ W m 252 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → ¬ E m 1 2 7 → ¬ E m 1 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b15 (t := 1) (drops (r := 252) (i := 2) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c552 : E m 2 2 3 → ¬ W m 252 3 2 → W m 252 2 2 → W m 252 2 3 → False :=
  fun a0 a1 a2 a3 => G2 252 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c553 : W m 252 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → ¬ E m 3 2 5 → ¬ E m 3 2 6 → ¬ E m 3 2 7 → ¬ E m 3 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b15 (t := 3) (drops (r := 252) (i := 2) (b := 8) (by decide) (by decide) a0 (f48 h)) a1 a2 a3 a4 a5 a6

theorem c554 : E m 0 1 3 → ¬ W m 162 1 3 → False :=
  fun a0 a1 => G3 162 0 1 3 lt13 lt39 a0 a1 rfl

theorem c555 : E m 0 2 5 → ¬ W m 162 1 5 → False :=
  fun a0 a1 => G4 162 0 2 5 lt25 lt59 a0 a1 rfl

theorem c556 : E m 1 3 5 → ¬ W m 162 2 3 → W m 162 1 3 → W m 162 1 5 → False :=
  fun a0 a1 a2 a3 => G2 162 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c557 : E m 2 3 4 → ¬ W m 162 3 4 → W m 162 2 3 → False :=
  fun a0 a1 a2 => G3 162 2 3 4 lt34 lt49 a0 a1 a2

theorem c558 : E m 3 4 5 → W m 162 3 4 → False :=
  fun a0 a1 => G3 162 3 4 5 lt45 lt59 a0 (f49 h) a1

theorem c559 : E m 0 1 4 → W m 483 1 1 → False :=
  fun a0 a1 => G1 483 0 1 4 lt14 lt49 a0 a1 bitZero

theorem c560 : E m 0 2 3 → W m 483 1 2 → False :=
  fun a0 a1 => G0 483 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c561 : E m 0 2 3 → W m 483 1 3 → False :=
  fun a0 a1 => G5 483 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c562 : E m 1 1 2 → W m 483 2 1 → ¬ W m 483 1 2 → False :=
  fun a0 a1 a2 => G1 483 1 1 2 lt12 lt29 a0 a1 a2

theorem c563 : E m 1 1 2 → W m 483 2 2 → ¬ W m 483 1 1 → ¬ W m 483 1 2 → False :=
  fun a0 a1 a2 a3 => G5 483 1 1 2 lt12 lt29 a0 a1 a2 a3

theorem c564 : E m 1 1 3 → W m 483 2 1 → ¬ W m 483 1 3 → False :=
  fun a0 a1 a2 => G1 483 1 1 3 lt13 lt39 a0 a1 a2

theorem c565 : E m 1 1 3 → W m 483 2 3 → ¬ W m 483 1 1 → ¬ W m 483 1 3 → False :=
  fun a0 a1 a2 a3 => G5 483 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c566 : ¬ W m 483 1 3 → W m 483 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b31 (t := 1) (rises (r := 483) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c567 : E m 2 0 1 → W m 483 3 0 → ¬ W m 483 2 1 → False :=
  fun a0 a1 a2 => G1 483 2 0 1 lt01 lt19 a0 a1 a2

theorem c568 : E m 2 2 3 → W m 483 3 3 → ¬ W m 483 2 2 → ¬ W m 483 2 3 → False :=
  fun a0 a1 a2 a3 => G5 483 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c569 : ¬ W m 483 2 1 → W m 483 3 1 → ¬ E m 2 0 1 → False :=
  fun a0 a1 a2 => b32 (t := 2) (rises (r := 483) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c570 : ¬ W m 483 2 3 → W m 483 3 3 → ¬ E m 2 0 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b31 (t := 2) (rises (r := 483) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c571 : E m 3 0 3 → ¬ W m 483 3 0 → ¬ W m 483 3 3 → False :=
  fun a0 a1 a2 => G5 483 3 0 3 lt03 lt39 a0 (f50 h) a1 a2

theorem c572 : E m 3 1 3 → ¬ W m 483 3 1 → ¬ W m 483 3 3 → False :=
  fun a0 a1 a2 => G5 483 3 1 3 lt13 lt39 a0 (f50 h) a1 a2

theorem c573 : E m 3 3 4 → ¬ W m 483 3 3 → False :=
  fun a0 a1 => G0 483 3 3 4 lt34 lt49 a0 (f50 h) a1

theorem c574 : ¬ W m 483 3 3 → ¬ E m 3 0 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 a3 => b31 (t := 3) (rises (r := 483) (i := 3) (b := 0) (by decide) (by decide) a0 (f50 h)) a1 a2 a3

theorem c575 : E m 0 2 3 → W m 503 1 2 → False :=
  fun a0 a1 => G1 503 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c576 : W m 503 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b31 (t := 0) (rises (r := 503) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c577 : E m 1 1 2 → W m 503 2 1 → ¬ W m 503 1 2 → False :=
  fun a0 a1 a2 => G1 503 1 1 2 lt12 lt29 a0 a1 a2

theorem c578 : E m 1 2 3 → W m 503 2 2 → ¬ W m 503 1 3 → False :=
  fun a0 a1 a2 => G1 503 1 2 3 lt23 lt39 a0 a1 a2

theorem c579 : ¬ W m 503 1 2 → W m 503 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b30 (t := 1) (rises (r := 503) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c580 : ¬ W m 503 1 3 → W m 503 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b31 (t := 1) (rises (r := 503) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c581 : E m 2 1 2 → W m 503 3 1 → ¬ W m 503 2 2 → False :=
  fun a0 a1 a2 => G1 503 2 1 2 lt12 lt29 a0 a1 a2

theorem c582 : E m 2 2 3 → W m 503 3 2 → ¬ W m 503 2 2 → False :=
  fun a0 a1 a2 => G0 503 2 2 3 lt23 lt39 a0 a1 a2

theorem c583 : E m 2 2 3 → W m 503 3 2 → ¬ W m 503 2 3 → False :=
  fun a0 a1 a2 => G1 503 2 2 3 lt23 lt39 a0 a1 a2

theorem c584 : ¬ W m 503 2 1 → W m 503 3 1 → ¬ E m 2 0 1 → False :=
  fun a0 a1 a2 => b32 (t := 2) (rises (r := 503) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c585 : E m 3 1 2 → ¬ W m 503 3 1 → False :=
  fun a0 a1 => G0 503 3 1 2 lt12 lt29 a0 (f51 h) a1

theorem c586 : E m 3 1 2 → ¬ W m 503 3 2 → False :=
  fun a0 a1 => G1 503 3 1 2 lt12 lt29 a0 (f51 h) a1

theorem c587 : ¬ W m 503 3 1 → ¬ E m 3 0 1 → False :=
  fun a0 a1 => b32 (t := 3) (rises (r := 503) (i := 1) (b := 0) (by decide) (by decide) a0 (f51 h)) a1

theorem c588 : E m 0 1 2 → ¬ W m 386 1 2 → False :=
  fun a0 a1 => G3 386 0 1 2 lt12 lt29 a0 a1 rfl

theorem c589 : E m 0 1 3 → ¬ W m 386 1 3 → False :=
  fun a0 a1 => G3 386 0 1 3 lt13 lt39 a0 a1 rfl

theorem c590 : ¬ W m 386 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 5 → ¬ E m 0 1 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b34 (t := 0) (drops (r := 386) (i := 1) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c591 : E m 1 1 3 → ¬ W m 386 2 3 → W m 386 1 1 → False :=
  fun a0 a1 a2 => G3 386 1 1 3 lt13 lt39 a0 a1 a2

theorem c592 : E m 1 2 3 → ¬ W m 386 2 3 → W m 386 1 2 → False :=
  fun a0 a1 a2 => G3 386 1 2 3 lt23 lt39 a0 a1 a2

theorem c593 : E m 1 3 4 → ¬ W m 386 2 4 → W m 386 1 3 → False :=
  fun a0 a1 a2 => G3 386 1 3 4 lt34 lt49 a0 a1 a2

theorem c594 : W m 386 1 3 → ¬ W m 386 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → False :=
  fun a0 a1 a2 a3 a4 => b35 (t := 1) (drops (r := 386) (i := 3) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c595 : E m 2 3 4 → ¬ W m 386 3 4 → W m 386 2 3 → False :=
  fun a0 a1 a2 => G3 386 2 3 4 lt34 lt49 a0 a1 a2

theorem c596 : E m 2 3 5 → ¬ W m 386 3 5 → W m 386 2 3 → False :=
  fun a0 a1 a2 => G3 386 2 3 5 lt35 lt59 a0 a1 a2

theorem c597 : E m 2 4 5 → ¬ W m 386 3 5 → W m 386 2 4 → False :=
  fun a0 a1 a2 => G3 386 2 4 5 lt45 lt59 a0 a1 a2

theorem c598 : E m 3 4 5 → W m 386 3 4 → False :=
  fun a0 a1 => G3 386 3 4 5 lt45 lt59 a0 (f52 h) a1

theorem c599 : W m 386 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b16 (t := 3) (drops (r := 386) (i := 5) (b := 6) (by decide) (by decide) a0 (f52 h)) a1

theorem c600 : E m 0 1 4 → ¬ W m 234 1 4 → False :=
  fun a0 a1 => G3 234 0 1 4 lt14 lt49 a0 a1 rfl

theorem c601 : E m 0 3 5 → ¬ W m 234 1 3 → False :=
  fun a0 a1 => G2 234 0 3 5 lt35 lt59 a0 a1 rfl rfl

theorem c602 : E m 1 3 4 → ¬ W m 234 2 3 → W m 234 1 3 → W m 234 1 4 → False :=
  fun a0 a1 a2 a3 => G2 234 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c603 : E m 2 1 3 → ¬ W m 234 3 3 → W m 234 2 3 → False :=
  fun a0 a1 a2 => G4 234 2 1 3 lt13 lt39 a0 a1 a2

theorem c604 : E m 3 2 3 → W m 234 3 3 → False :=
  fun a0 a1 => G4 234 3 2 3 lt23 lt39 a0 (f53 h) a1

theorem c605 : E m 0 2 3 → ¬ W m 468 1 3 → False :=
  fun a0 a1 => G3 468 0 2 3 lt23 lt39 a0 a1 rfl

theorem c606 : E m 0 4 5 → W m 468 1 4 → False :=
  fun a0 a1 => G1 468 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c607 : ¬ W m 468 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → False :=
  fun a0 a1 a2 a3 => b4 (t := 0) (drops (r := 468) (i := 2) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c608 : W m 468 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b23 (t := 0) (rises (r := 468) (i := 3) (b := 2) (by decide) (by decide) bitZero a0) a1

theorem c609 : ¬ W m 468 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b3 (t := 0) (drops (r := 468) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c610 : W m 468 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 => b14 (t := 0) (rises (r := 468) (i := 5) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c611 : E m 1 3 4 → ¬ W m 468 2 3 → W m 468 1 3 → W m 468 1 4 → False :=
  fun a0 a1 a2 a3 => G2 468 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c612 : E m 1 3 4 → W m 468 2 4 → ¬ W m 468 1 3 → ¬ W m 468 1 4 → False :=
  fun a0 a1 a2 a3 => G5 468 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c613 : E m 1 4 5 → W m 468 2 4 → ¬ W m 468 1 5 → False :=
  fun a0 a1 a2 => G1 468 1 4 5 lt45 lt59 a0 a1 a2

theorem c614 : W m 468 1 2 → ¬ W m 468 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 1) (drops (r := 468) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c615 : ¬ W m 468 1 3 → W m 468 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b23 (t := 1) (rises (r := 468) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c616 : W m 468 1 4 → ¬ W m 468 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b3 (t := 1) (drops (r := 468) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c617 : ¬ W m 468 1 4 → W m 468 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b36 (t := 1) (rises (r := 468) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c618 : E m 2 2 4 → ¬ W m 468 3 2 → W m 468 2 2 → W m 468 2 4 → False :=
  fun a0 a1 a2 a3 => G2 468 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c619 : E m 2 3 4 → W m 468 3 4 → ¬ W m 468 2 3 → ¬ W m 468 2 4 → False :=
  fun a0 a1 a2 a3 => G5 468 2 3 4 lt34 lt49 a0 a1 a2 a3

theorem c620 : W m 468 2 3 → ¬ W m 468 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b5 (t := 2) (drops (r := 468) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c621 : ¬ W m 468 2 4 → W m 468 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b36 (t := 2) (rises (r := 468) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c622 : E m 3 2 3 → W m 468 3 2 → False :=
  fun a0 a1 => G3 468 3 2 3 lt23 lt39 a0 (f54 h) a1

theorem c623 : E m 3 2 3 → W m 468 3 3 → False :=
  fun a0 a1 => G4 468 3 2 3 lt23 lt39 a0 (f54 h) a1

theorem c624 : ¬ W m 468 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b36 (t := 3) (rises (r := 468) (i := 4) (b := 2) (by decide) (by decide) a0 (f55 h)) a1 a2

theorem c625 : E m 0 1 7 → ¬ W m 130 1 1 → False :=
  fun a0 a1 => G2 130 0 1 7 lt17 lt79 a0 a1 rfl rfl

theorem c626 : E m 1 1 3 → ¬ W m 130 2 3 → W m 130 1 1 → False :=
  fun a0 a1 a2 => G3 130 1 1 3 lt13 lt39 a0 a1 a2

theorem c627 : E m 2 3 5 → ¬ W m 130 3 5 → W m 130 2 3 → False :=
  fun a0 a1 a2 => G3 130 2 3 5 lt35 lt59 a0 a1 a2

theorem c628 : E m 3 5 6 → W m 130 3 5 → False :=
  fun a0 a1 => G3 130 3 5 6 lt56 lt69 a0 (f56 h) a1

theorem c629 : E m 0 3 5 → ¬ W m 232 1 3 → False :=
  fun a0 a1 => G2 232 0 3 5 lt35 lt59 a0 a1 rfl rfl

theorem c630 : E m 0 5 6 → ¬ W m 232 1 5 → False :=
  fun a0 a1 => G2 232 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c631 : E m 0 5 7 → ¬ W m 232 1 5 → False :=
  fun a0 a1 => G2 232 0 5 7 lt57 lt79 a0 a1 rfl rfl

theorem c632 : ¬ W m 232 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → ¬ E m 0 3 7 → ¬ E m 0 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b12 (t := 0) (drops (r := 232) (i := 3) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c633 : ¬ W m 232 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → ¬ E m 0 5 8 → False :=
  fun a0 a1 a2 a3 => b17 (t := 0) (drops (r := 232) (i := 5) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c634 : E m 1 3 5 → ¬ W m 232 2 3 → W m 232 1 3 → W m 232 1 5 → False :=
  fun a0 a1 a2 a3 => G2 232 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c635 : W m 232 1 3 → ¬ W m 232 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → ¬ E m 1 3 7 → ¬ E m 1 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b12 (t := 1) (drops (r := 232) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c636 : W m 232 2 3 → ¬ W m 232 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → ¬ E m 2 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b12 (t := 2) (drops (r := 232) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c637 : E m 3 3 4 → W m 232 3 3 → False :=
  fun a0 a1 => G3 232 3 3 4 lt34 lt49 a0 (f57 h) a1

theorem c638 : E m 0 4 5 → W m 470 1 4 → False :=
  fun a0 a1 => G1 470 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c639 : W m 470 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b2 (t := 0) (rises (r := 470) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c640 : E m 1 3 4 → W m 470 2 4 → ¬ W m 470 1 3 → ¬ W m 470 1 4 → False :=
  fun a0 a1 a2 a3 => G5 470 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c641 : E m 2 4 5 → W m 470 3 4 → ¬ W m 470 2 4 → False :=
  fun a0 a1 a2 => G0 470 2 4 5 lt45 lt59 a0 a1 a2

theorem c642 : E m 3 3 4 → ¬ W m 470 3 4 → False :=
  fun a0 a1 => G1 470 3 3 4 lt34 lt49 a0 (f58 h) a1

theorem c643 : E m 0 4 8 → W m 246 1 4 → False :=
  fun a0 a1 => G1 246 0 4 8 lt48 lt89 a0 a1 bitZero

theorem c644 : E m 0 5 8 → W m 246 1 5 → False :=
  fun a0 a1 => G1 246 0 5 8 lt58 lt89 a0 a1 bitZero

theorem c645 : W m 246 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b2 (t := 0) (rises (r := 246) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c646 : E m 1 3 4 → W m 246 2 4 → ¬ W m 246 1 3 → ¬ W m 246 1 4 → False :=
  fun a0 a1 a2 a3 => G5 246 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c647 : E m 1 3 5 → W m 246 2 5 → ¬ W m 246 1 3 → ¬ W m 246 1 5 → False :=
  fun a0 a1 a2 a3 => G5 246 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c648 : E m 2 4 5 → W m 246 3 4 → ¬ W m 246 2 4 → False :=
  fun a0 a1 a2 => G0 246 2 4 5 lt45 lt59 a0 a1 a2

theorem c649 : E m 2 4 5 → W m 246 3 4 → ¬ W m 246 2 5 → False :=
  fun a0 a1 a2 => G1 246 2 4 5 lt45 lt59 a0 a1 a2

theorem c650 : E m 3 3 4 → ¬ W m 246 3 4 → False :=
  fun a0 a1 => G1 246 3 3 4 lt34 lt49 a0 (f59 h) a1

theorem c651 : E m 0 1 2 → W m 491 1 1 → False :=
  fun a0 a1 => G1 491 0 1 2 lt12 lt29 a0 a1 bitZero

theorem c652 : E m 0 3 4 → W m 491 1 3 → False :=
  fun a0 a1 => G1 491 0 3 4 lt34 lt49 a0 a1 bitZero

theorem c653 : W m 491 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b37 (t := 0) (rises (r := 491) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c654 : E m 1 1 3 → W m 491 2 1 → ¬ W m 491 1 3 → False :=
  fun a0 a1 a2 => G1 491 1 1 3 lt13 lt39 a0 a1 a2

theorem c655 : E m 1 1 3 → W m 491 2 3 → ¬ W m 491 1 1 → ¬ W m 491 1 3 → False :=
  fun a0 a1 a2 a3 => G5 491 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c656 : E m 1 3 4 → W m 491 2 3 → ¬ W m 491 1 4 → False :=
  fun a0 a1 a2 => G1 491 1 3 4 lt34 lt49 a0 a1 a2

theorem c657 : E m 2 1 3 → W m 491 3 3 → ¬ W m 491 2 1 → ¬ W m 491 2 3 → False :=
  fun a0 a1 a2 a3 => G5 491 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c658 : ¬ W m 491 2 3 → W m 491 3 3 → ¬ E m 2 0 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b31 (t := 2) (rises (r := 491) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c659 : E m 3 2 3 → ¬ W m 491 3 3 → False :=
  fun a0 a1 => G1 491 3 2 3 lt23 lt39 a0 (f60 h) a1

theorem c660 : E m 0 2 3 → W m 500 1 2 → False :=
  fun a0 a1 => G1 500 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c661 : ¬ W m 500 1 2 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b9 (t := 0) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) rfl a0) a1

theorem c662 : E m 1 2 3 → ¬ W m 500 2 3 → W m 500 1 2 → False :=
  fun a0 a1 a2 => G3 500 1 2 3 lt23 lt39 a0 a1 a2

theorem c663 : W m 500 1 2 → ¬ W m 500 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b9 (t := 1) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c664 : ¬ W m 500 1 2 → W m 500 2 2 → False :=
  fun a0 a1 => b38 (t := 1) (rises (r := 500) (i := 2) (b := 2) (by decide) (by decide) a0 a1)

theorem c665 : E m 2 2 3 → ¬ W m 500 3 2 → W m 500 2 2 → W m 500 2 3 → False :=
  fun a0 a1 a2 a3 => G2 500 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c666 : E m 2 2 3 → ¬ W m 500 3 3 → W m 500 2 2 → False :=
  fun a0 a1 a2 => G3 500 2 2 3 lt23 lt39 a0 a1 a2

theorem c667 : W m 500 2 2 → ¬ W m 500 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b9 (t := 2) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c668 : ¬ W m 500 2 2 → W m 500 3 2 → False :=
  fun a0 a1 => b38 (t := 2) (rises (r := 500) (i := 2) (b := 2) (by decide) (by decide) a0 a1)

theorem c669 : W m 500 2 3 → ¬ W m 500 3 3 → False :=
  fun a0 a1 => b28 (t := 2) (drops (r := 500) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c670 : E m 3 2 3 → W m 500 3 2 → W m 500 3 3 → False :=
  fun a0 a1 a2 => G2 500 3 2 3 lt23 lt39 a0 (f61 h) a1 a2

theorem c671 : W m 500 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b9 (t := 3) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 (f61 h)) a1

theorem c672 : W m 500 3 2 → W m 500 3 3 → False :=
  by
    intro a0 a1
    have u0 := (c670 h · a0 a1)
    exact c671 h a0 u0

theorem c673 : W m 500 2 2 → W m 500 2 3 → ¬ W m 500 3 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c665 h · a2 a0 a1)
    exact c667 h a0 a2 u0

theorem c674 : ¬ W m 483 3 3 → ¬ W m 483 3 0 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c574 h a0 · a2 a3)
    exact c571 h u0 a1 a0

theorem c675 : E m 2 3 4 → W m 200 2 3 → W m 456 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c193 h a0 · a1)
    have u1 := yes (c418 h a0 · a2)
    have u2 := (c194 h · u0)
    exact c426 h u1 u2

theorem c676 : E m 1 1 3 → W m 483 3 3 → E m 0 2 3 → ¬ E m 2 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c31 h a2 ·)
    have u1 := (c30 h a2 ·)
    have u2 := (c29 h a2 ·)
    have u3 := (c28 h a2 ·)
    have u4 := (c32 h a2 ·)
    have u5 := yes (c190 h · u3 u2 u1 u0 u4)
    have u6 := yes (c410 h · u3 u2)
    have u7 := yes (c484 h · u3)
    have u8 := (c561 h a2 ·)
    have u9 := (c447 h a2 ·)
    have u10 := (c369 h a2 ·)
    have u11 := (c22 h · a2)
    have u12 := (c10 h · a2)
    have u13 := (c62 h a0 ·)
    have u14 := (c63 h a0 ·)
    have u15 := (c64 h a0 ·)
    have u16 := (c65 h a0 ·)
    have u17 := (c66 h a0 ·)
    have u18 := yes (c485 h u7 · u13)
    have u19 := yes (c415 h u6 · u13 u14)
    have u20 := yes (c192 h u5 · u13 u14 u15 u16 u17)
    have u21 := (c675 h · u20 u19)
    have u22 := yes (c486 h u18 · u21)
    have u23 := yes (c487 h u22 ·)
    have u24 := yes (c372 h u23 ·)
    have u25 := (c423 h u23 ·)
    have u26 := yes (c450 h u23 ·)
    have u27 := yes (c419 h u19 u25 u21 ·)
    have u28 := (c87 h · u27)
    have u29 := (c90 h · u27)
    have u30 := yes (c371 h u27 u24 ·)
    have u31 := yes (c449 h u27 u26 ·)
    have u32 := yes (c570 h · a1 u28 u29 a3)
    have u33 := yes (c370 h a0 u30 · u10)
    have u34 := yes (c448 h a0 u31 · u9)
    have u35 := yes (c565 h a0 u32 · u8)
    have u36 := (c368 h · u33)
    have u37 := (c446 h · u34)
    have u38 := (c559 h · u35)
    have u39 := yes (c590 h · u12 u11 u38 u37 u36)
    have u40 := yes (c591 h a0 · u39)
    have u41 := yes (c596 h u27 · u40)
    have u42 := yes (c599 h u41 ·)
    have u43 := (c500 h u42 ·)
    have u44 := (c628 h u42 ·)
    have u45 := (c497 h u27 u43 ·)
    have u46 := (c627 h u27 u44 ·)
    have u47 := (c492 h a0 u45 ·)
    have u48 := (c626 h a0 u46 ·)
    have u49 := yes (c490 h u47 u12 u11 u38 u37 u36 ·)
    exact c625 h u49 u48

theorem c677 : ¬ E m 1 3 4 → E m 2 1 3 → E m 0 2 3 → W m 476 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c92 h a1 ·)
    have u1 := (c91 h a1 ·)
    have u2 := (c90 h a1 ·)
    have u3 := (c89 h a1 ·)
    have u4 := (c28 h a2 ·)
    have u5 := (c29 h a2 ·)
    have u6 := yes (c410 h · u4 u5)
    have u7 := yes (c484 h · u4)
    have u8 := yes (c195 h a2 ·)
    have u9 := (c16 h a2 ·)
    have u10 := yes (c485 h u7 · a0)
    have u11 := yes (c486 h u10 · u3)
    have u12 := yes (c487 h u11 ·)
    have u13 := (c205 h u12 ·)
    have u14 := (c423 h u12 ·)
    have u15 := (c203 h · u13 u3 u2 u1 u0)
    have u16 := (c419 h · u14 u3 u2)
    have u17 := yes (c415 h u6 u16 a0 ·)
    have u18 := (c201 h u17 u15 u8 ·)
    have u19 := yes (c361 h u17 a3 ·)
    have u20 := (c197 h · u18)
    exact c358 h u19 u9 u5 u20

theorem c678 : E m 3 3 4 → ¬ E m 0 4 5 → E m 1 3 4 → ¬ E m 2 3 8 → ¬ E m 2 3 7 → ¬ E m 2 3 6 → ¬ E m 2 3 5 → ¬ E m 2 3 4 → E m 0 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c31 h a8 ·)
    have u1 := (c30 h a8 ·)
    have u2 := (c29 h a8 ·)
    have u3 := (c28 h a8 ·)
    have u4 := (c32 h a8 ·)
    have u5 := yes (c391 h · u3 u2 u1 u0 u4)
    have u6 := yes (c195 h a8 ·)
    have u7 := (c205 h a0 ·)
    have u8 := (c397 h a0 ·)
    have u9 := (c203 h · u7 a7 a6 a5 a4)
    have u10 := (c396 h · u8 a7 a6 a5 a4 a3)
    have u11 := (c200 h a2 u9 u6 ·)
    have u12 := (c393 h a2 u10 u5 ·)
    have u13 := (c198 h · u11)
    have u14 := yes (c199 h u11 a1 u13 ·)
    exact c390 h u14 u12

theorem c679 : E m 2 1 3 → E m 0 2 3 → W m 476 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c28 h a1 ·)
    have u1 := (c29 h a1 ·)
    have u2 := yes (c335 h · u0 u1)
    have u3 := (c411 h · u0)
    have u4 := (c89 h a0 ·)
    have u5 := (c90 h a0 ·)
    have u6 := (c91 h a0 ·)
    have u7 := (c92 h a0 ·)
    have u8 := (c93 h a0 ·)
    have u9 := yes (c677 h · a0 a1 a2)
    have u10 := (c72 h u9 ·)
    have u11 := (c75 h u9 ·)
    have u12 := yes (c359 h u9 a2 ·)
    have u13 := (c413 h u9 · u3)
    have u14 := (c356 h · u12)
    have u15 := (c420 h u13 ·)
    have u16 := yes (c336 h · u14)
    have u17 := (c337 h · u1 u14)
    have u18 := (c412 h · u1 u14)
    have u19 := yes (c338 h u9 · u2 u16)
    have u20 := (c344 h u17 · u10 u11)
    have u21 := (c417 h u18 · u10 u11)
    have u22 := yes (c347 h u19 · u4 u5)
    have u23 := (c678 h · u14 u9 u8 u7 u6 u5 u4 a1)
    have u24 := yes (c352 h · u23)
    have u25 := yes (c351 h u22 u23 ·)
    have u26 := (c346 h · u24 u20)
    have u27 := yes (c425 h u25 u15 ·)
    exact c422 h u21 u27 u5 u26

theorem c680 : E m 1 3 4 → E m 0 2 3 → ¬ E m 2 2 3 → ¬ E m 3 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c367 h · a3)
    have u1 := yes (c365 h · u0 a2)
    have u2 := (c679 h · a1 u1)
    have u3 := yes (c471 h a1 ·)
    have u4 := yes (c475 h u3 ·)
    have u5 := yes (c479 h u4 ·)
    have u6 := (c169 h · a3)
    have u7 := (c165 h · u6 a2)
    have u8 := (c10 h · a1)
    have u9 := (c22 h · a1)
    have u10 := yes (c155 h · u8 u9)
    have u11 := (c158 h · u7 u10)
    have u12 := yes (c472 h · u8 u9)
    have u13 := (c154 h a1 ·)
    have u14 := (c62 h · a0)
    have u15 := (c67 h · a0)
    have u16 := yes (c160 h u10 · u11 u14)
    have u17 := yes (c474 h u12 · u11 u14)
    have u18 := (c161 h u13 · u14 u15)
    have u19 := (c163 h · u6 u16)
    have u20 := yes (c478 h u17 · u19 u2)
    have u21 := (c166 h u18 · u2 a2)
    have u22 := (c481 h · u20 u5)
    exact c170 h u21 u22 a3

theorem c681 : E m 3 3 4 → E m 0 2 3 → ¬ E m 2 2 3 → ¬ E m 3 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c367 h · a3)
    have u1 := yes (c365 h · u0 a2)
    have u2 := (c679 h · a1 u1)
    have u3 := (c154 h a1 ·)
    have u4 := (c153 h a1 ·)
    have u5 := (c115 h · a0)
    have u6 := yes (c573 h a0 ·)
    have u7 := yes (c170 h · u5 a3)
    have u8 := (c676 h · u6 a1 a2)
    have u9 := yes (c166 h · u7 u2 a2)
    have u10 := (c159 h · u9 u4 u3)
    exact c161 h u3 u9 u8 u10

theorem c682 : E m 3 1 3 → E m 0 2 3 → ¬ E m 2 2 3 → ¬ W m 498 3 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c10 h · a1)
    have u1 := yes (c427 h · u0)
    have u2 := (c165 h · a3 a2)
    have u3 := (c22 h · a1)
    have u4 := yes (c155 h · u0 u3)
    have u5 := (c158 h · u2 u4)
    have u6 := yes (c428 h u1 · u5)
    have u7 := (c561 h a1 ·)
    have u8 := (c103 h · a0)
    have u9 := (c430 h · u8)
    have u10 := yes (c429 h u6 u9 ·)
    have u11 := (c77 h · u10)
    have u12 := (c163 h u10 a3 ·)
    have u13 := yes (c160 h u4 u12 u5 ·)
    have u14 := (c564 h u13 · u7)
    have u15 := (c676 h u13 · a1 a2)
    have u16 := (c569 h u14 · u11)
    exact c572 h a0 u16 u15

theorem c683 : E m 0 2 3 → ¬ E m 2 2 3 → ¬ E m 3 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c367 h · a2)
    have u1 := yes (c365 h · u0 a1)
    have u2 := (c169 h · a2)
    have u3 := (c28 h a0 ·)
    have u4 := (c29 h a0 ·)
    have u5 := (c30 h a0 ·)
    have u6 := (c31 h a0 ·)
    have u7 := (c32 h a0 ·)
    have u8 := (c153 h a0 ·)
    have u9 := (c154 h a0 ·)
    have u10 := yes (c484 h · u3)
    have u11 := yes (c410 h · u3 u4)
    have u12 := yes (c190 h · u3 u4 u5 u6 u7)
    have u13 := (c679 h · a0 u1)
    have u14 := (c680 h · a0 a1 a2)
    have u15 := yes (c485 h u10 · u14)
    have u16 := (c681 h · a0 a1 a2)
    have u17 := (c487 h · u16)
    have u18 := yes (c486 h u15 u17 ·)
    have u19 := (c682 h · a0 a1 u2)
    have u20 := yes (c170 h · u19 a2)
    have u21 := yes (c166 h · u20 u13 a1)
    have u22 := (c159 h · u21 u8 u9)
    have u23 := yes (c161 h u9 u21 · u22)
    have u24 := (c63 h u23 ·)
    have u25 := (c64 h u23 ·)
    have u26 := (c65 h u23 ·)
    have u27 := (c66 h u23 ·)
    have u28 := yes (c415 h u11 · u14 u24)
    have u29 := yes (c192 h u12 · u14 u24 u25 u26 u27)
    exact c675 h u18 u29 u28

theorem c684 : E m 2 3 4 → W m 450 2 3 → W m 322 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c185 h a0 · a2)
    have u1 := yes (c236 h a0 · a1)
    have u2 := (c188 h · u0)
    exact c242 h u1 u2

theorem c685 : E m 0 1 2 → E m 1 2 3 → False :=
  by
    intro a0 a1
    have u0 := yes (c171 h a0 ·)
    have u1 := yes (c220 h a0 ·)
    have u2 := yes (c451 h a0 ·)
    have u3 := yes (c488 h a0 ·)
    have u4 := yes (c588 h a0 ·)
    have u5 := yes (c177 h a1 · u0)
    have u6 := yes (c229 h a1 · u1)
    have u7 := yes (c456 h a1 · u2)
    have u8 := yes (c493 h a1 · u3)
    have u9 := yes (c592 h a1 · u4)
    have u10 := (c684 h · u6 u5)
    have u11 := yes (c467 h u7 · u10)
    have u12 := yes (c470 h u11 ·)
    have u13 := (c241 h u12 ·)
    have u14 := yes (c238 h u6 u13 u10 ·)
    have u15 := yes (c497 h u14 · u8)
    have u16 := yes (c596 h u14 · u9)
    have u17 := (c500 h · u15)
    exact c599 h u16 u17

theorem c686 : ¬ E m 2 1 3 → W m 490 3 3 → W m 498 3 3 → E m 1 2 3 → ¬ E m 0 2 3 → ¬ E m 2 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c685 h · a3)
    have u1 := (c318 h · u0)
    have u2 := (c156 h · u0)
    have u3 := (c70 h a3 ·)
    have u4 := (c69 h a3 ·)
    have u5 := (c68 h a3 ·)
    have u6 := (c67 h a3 ·)
    have u7 := yes (c166 h · a2 a0 a5)
    have u8 := yes (c326 h · a1 a0 a5)
    have u9 := yes (c159 h a3 u7 u2 ·)
    have u10 := yes (c321 h a3 u8 u1 ·)
    have u11 := yes (c157 h u9 · a4)
    have u12 := (c316 h · u10)
    have u13 := yes (c172 h u11 ·)
    have u14 := yes (c221 h u11 ·)
    have u15 := yes (c489 h u11 ·)
    have u16 := yes (c589 h u11 ·)
    have u17 := yes (c484 h · u12)
    have u18 := yes (c181 h u13 · u6 u5 u4 u3)
    have u19 := yes (c233 h u14 · u6 u5)
    have u20 := yes (c495 h u15 · u6 u5 u4 u3)
    have u21 := yes (c594 h u16 · u6 u5 u4)
    have u22 := yes (c485 h u17 · u6)
    have u23 := (c684 h · u19 u18)
    have u24 := yes (c486 h u22 · u23)
    have u25 := yes (c487 h u24 ·)
    have u26 := (c241 h u25 ·)
    have u27 := yes (c238 h u19 u26 u23 ·)
    have u28 := yes (c497 h u27 · u20)
    have u29 := yes (c596 h u27 · u21)
    have u30 := (c500 h · u28)
    exact c599 h u29 u30

theorem c687 : W m 450 2 3 → E m 2 1 3 → E m 1 2 3 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c685 h · a2)
    have u1 := (c225 h · u0)
    have u2 := (c67 h a2 ·)
    have u3 := yes (c231 h a2 a0 u1 ·)
    have u4 := yes (c234 h a1 · a0)
    have u5 := yes (c226 h u3 · a3)
    have u6 := (c241 h · u4)
    have u7 := yes (c452 h u5 ·)
    have u8 := (c470 h · u6)
    have u9 := yes (c460 h u7 · u2)
    exact c463 h a1 u8 u9

theorem c688 : ¬ E m 3 3 4 → ¬ E m 0 1 3 → E m 2 1 3 → E m 1 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c49 h · a3)
    have u1 := (c685 h · a3)
    have u2 := yes (c427 h · u1)
    have u3 := yes (c428 h u2 · u0)
    have u4 := (c78 h · a2)
    have u5 := yes (c429 h u3 · u4)
    have u6 := yes (c430 h u5 ·)
    have u7 := (c408 h u6 ·)
    have u8 := (c217 h u6 ·)
    have u9 := (c89 h a2 ·)
    have u10 := (c67 h a3 ·)
    have u11 := (c61 h · a3)
    have u12 := yes (c352 h · a0)
    have u13 := (c470 h · a0)
    have u14 := (c487 h · a0)
    have u15 := yes (c348 h · u12 u9)
    have u16 := (c462 h a2 u13 ·)
    have u17 := (c486 h · u14 u9)
    have u18 := yes (c343 h · u15 u10)
    have u19 := (c485 h · u17 u10)
    have u20 := (c334 h · u18)
    have u21 := yes (c484 h u19 ·)
    have u22 := yes (c210 h · u20)
    have u23 := (c36 h · u21)
    have u24 := yes (c208 h u21 ·)
    have u25 := yes (c403 h u21 ·)
    have u26 := yes (c404 h u21 ·)
    have u27 := yes (c453 h · u1 a1 u23)
    have u28 := yes (c213 h a3 · u24)
    have u29 := yes (c406 h a3 · u25)
    have u30 := yes (c458 h u27 u16 u0 u11 ·)
    have u31 := (c215 h a2 u8 · u28)
    have u32 := (c407 h a2 u7 · u29)
    have u33 := (c212 h u30 u31 · u22)
    have u34 := (c405 h u30 u32 · u26)
    have u35 := yes (c209 h u33 u1 a1 u23 ·)
    exact c402 h u35 u34

theorem c689 : E m 2 1 3 → E m 1 2 3 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c71 h a1 ·)
    have u1 := (c70 h a1 ·)
    have u2 := (c69 h a1 ·)
    have u3 := (c68 h a1 ·)
    have u4 := (c67 h a1 ·)
    have u5 := (c89 h a0 ·)
    have u6 := (c90 h a0 ·)
    have u7 := (c91 h a0 ·)
    have u8 := (c92 h a0 ·)
    have u9 := (c93 h a0 ·)
    have u10 := (c687 h · a0 a1 a2)
    have u11 := (c230 h a1 u10 ·)
    have u12 := (c221 h · u11)
    have u13 := yes (c688 h · u12 a0 a1)
    have u14 := (c397 h u13 ·)
    have u15 := (c423 h u13 ·)
    have u16 := (c637 h u13 ·)
    have u17 := (c396 h · u14 u5 u6 u7 u8 u9)
    have u18 := (c419 h · u15 u5 u6)
    have u19 := (c636 h · u16 u5 u6 u7 u8 u9)
    have u20 := (c395 h · u17 u4 u3 u2 u1 u0)
    have u21 := (c415 h · u18 u4 u3)
    have u22 := (c635 h · u19 u4 u3 u2 u1 u0)
    have u23 := (c387 h · u20)
    have u24 := yes (c410 h u21 u23 ·)
    exact c629 h u24 u22

theorem c690 : ¬ W m 490 3 3 → E m 1 2 3 → ¬ E m 3 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c49 h · a1)
    have u1 := (c685 h · a1)
    have u2 := yes (c427 h · u1)
    have u3 := yes (c428 h u2 · u0)
    have u4 := (c318 h · u1)
    have u5 := (c320 h a1 · u4)
    have u6 := yes (c330 h a0 · a2)
    have u7 := yes (c328 h u6 · a0)
    have u8 := (c103 h · u6)
    have u9 := (c323 h · u7 u5)
    have u10 := (c430 h · u8)
    exact c429 h u3 u10 u9

theorem c691 : ¬ E m 2 2 3 → ¬ W m 500 2 2 → ¬ E m 3 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c169 h · a2)
    have u1 := (c165 h · u0 a0)
    have u2 := (c683 h · a0 a2)
    have u3 := yes (c661 h · u2)
    have u4 := yes (c663 h u3 a1 ·)
    have u5 := (c49 h · u4)
    have u6 := (c685 h · u4)
    have u7 := yes (c427 h · u6)
    have u8 := yes (c428 h u7 · u5)
    have u9 := (c689 h · u4 u2)
    have u10 := yes (c690 h · u4 a2)
    have u11 := (c686 h u9 u10 · u4 u2 a0)
    have u12 := yes (c170 h u11 · a2)
    have u13 := yes (c168 h u12 · u11)
    have u14 := (c103 h · u12)
    have u15 := (c162 h · u13 u1)
    have u16 := (c430 h · u14)
    exact c429 h u8 u16 u15

theorem c692 : E m 1 2 3 → E m 2 2 3 → ¬ E m 3 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c94 h a1 ·)
    have u1 := (c88 h · a1)
    have u2 := (c79 h · a1)
    have u3 := (c49 h · a0)
    have u4 := (c61 h · a0)
    have u5 := (c67 h a0 ·)
    have u6 := (c68 h a0 ·)
    have u7 := (c69 h a0 ·)
    have u8 := (c70 h a0 ·)
    have u9 := (c685 h · a0)
    have u10 := yes (c690 h · a0 a2)
    have u11 := (c318 h · u9)
    have u12 := yes (c427 h · u9)
    have u13 := (c320 h a0 · u11)
    have u14 := yes (c428 h u12 · u3)
    have u15 := yes (c325 h a1 u10 u13 ·)
    have u16 := yes (c429 h u14 · u2)
    have u17 := yes (c321 h a0 u15 u11 ·)
    have u18 := yes (c430 h u16 ·)
    have u19 := (c316 h · u17)
    have u20 := (c167 h u18 ·)
    have u21 := yes (c484 h · u19)
    have u22 := (c164 h · u20 u2 u1)
    have u23 := yes (c485 h u21 · u5)
    have u24 := (c160 h · u22 u3 u4)
    have u25 := yes (c486 h u23 · u0)
    have u26 := yes (c155 h u24 u9 ·)
    have u27 := yes (c487 h u25 ·)
    have u28 := yes (c172 h u26 ·)
    have u29 := (c187 h u27 ·)
    have u30 := yes (c181 h u28 · u5 u6 u7 u8)
    exact c183 h a1 u29 u30

theorem c693 : ¬ E m 1 1 2 → W m 503 2 2 → ¬ W m 498 2 1 → ¬ W m 476 3 2 → W m 498 1 1 → ¬ W m 503 1 2 → W m 476 1 3 → W m 476 1 2 → ¬ E m 1 2 3 → E m 2 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := yes (c160 h a4 a2 a0 ·)
    have u1 := yes (c579 h a5 a1 · a0)
    have u2 := (c62 h u0 ·)
    have u3 := (c63 h u0 ·)
    have u4 := (c47 h u1 ·)
    have u5 := (c48 h u1 ·)
    have u6 := yes (c363 h a6 · u2 u3)
    have u7 := yes (c362 h a7 · a8 u4 u5)
    exact c364 h a9 a3 u7 u6

theorem c694 : ¬ E m 1 3 4 → W m 483 3 3 → ¬ W m 476 2 3 → E m 1 1 2 → ¬ W m 490 3 2 → ¬ W m 483 1 3 → ¬ W m 483 1 2 → W m 476 1 3 → W m 490 1 3 → ¬ E m 0 1 3 → ¬ E m 0 1 2 → ¬ E m 1 2 3 → E m 2 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    have u0 := (c45 h a3 ·)
    have u1 := yes (c322 h a8 · a0)
    have u2 := yes (c363 h a7 a2 a0 ·)
    have u3 := (c324 h a12 a4 · u1)
    have u4 := (c57 h · u2)
    have u5 := (c319 h a3 u3 ·)
    have u6 := (c566 h a5 · u4 u0 a11)
    have u7 := yes (c317 h u5 a10 a9 ·)
    have u8 := yes (c568 h a12 a1 · u6)
    have u9 := (c559 h u7 ·)
    exact c563 h a3 u8 u9 a6

theorem c695 : E m 3 1 2 → ¬ W m 500 2 2 → ¬ E m 3 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c691 h · a1 a2)
    have u1 := (c692 h · u0 a2)
    have u2 := (c663 h · a1 u1)
    have u3 := yes (c661 h u2 ·)
    have u4 := (c10 h · u3)
    have u5 := (c22 h · u3)
    have u6 := yes (c155 h · u4 u5)
    have u7 := (c575 h u3 ·)
    have u8 := (c561 h u3 ·)
    have u9 := (c560 h u3 ·)
    have u10 := yes (c548 h u3 ·)
    have u11 := yes (c547 h u3 ·)
    have u12 := yes (c355 h u3 ·)
    have u13 := yes (c354 h u3 ·)
    have u14 := yes (c315 h u3 ·)
    have u15 := (c88 h · u0)
    have u16 := (c79 h · u0)
    have u17 := (c103 h a0 ·)
    have u18 := (c108 h a0 ·)
    have u19 := (c109 h a0 ·)
    have u20 := (c110 h a0 ·)
    have u21 := (c111 h a0 ·)
    have u22 := (c112 h a0 ·)
    have u23 := (c167 h a0 ·)
    have u24 := (c327 h a0 ·)
    have u25 := yes (c585 h a0 ·)
    have u26 := yes (c586 h a0 ·)
    have u27 := (c366 h · a2 u18 u19)
    have u28 := (c553 h · a2 u18 u19 u20 u21 u22)
    have u29 := (c164 h · u23 u16 u15)
    have u30 := yes (c582 h u0 u26 ·)
    have u31 := yes (c693 h · u30 u29 u27 u6 u7 u12 u13 u1 u0)
    have u32 := (c50 h u31 ·)
    have u33 := (c51 h u31 ·)
    have u34 := (c52 h u31 ·)
    have u35 := (c53 h u31 ·)
    have u36 := (c54 h u31 ·)
    have u37 := (c562 h u31 · u9)
    have u38 := (c577 h u31 · u7)
    have u39 := yes (c362 h u13 · u1 u32 u33)
    have u40 := yes (c551 h u11 · u1 u32 u33 u34 u35 u36)
    have u41 := yes (c584 h u38 u25 ·)
    have u42 := (c364 h u0 u27 u39 ·)
    have u43 := (c552 h u0 u28 u40 ·)
    have u44 := (c567 h u41 · u37)
    have u45 := yes (c674 h · u44 u17 a2)
    have u46 := yes (c694 h · u45 u42 u31 u24 u8 u9 u12 u14 u5 u4 u1 u0)
    have u47 := (c360 h u46 u42 u12 ·)
    have u48 := (c550 h u46 u43 u10 ·)
    have u49 := yes (c357 h u47 ·)
    exact c549 h u49 u48

theorem c696 : E m 1 3 4 → ¬ W m 500 2 2 → ¬ E m 3 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c691 h · a1 a2)
    have u1 := (c692 h · u0 a2)
    have u2 := (c663 h · a1 u1)
    have u3 := yes (c661 h u2 ·)
    have u4 := yes (c354 h u3 ·)
    have u5 := (c10 h · u3)
    have u6 := yes (c427 h · u5)
    have u7 := (c79 h · u0)
    have u8 := (c695 h · a1 a2)
    have u9 := (c430 h · u8)
    have u10 := (c429 h · u9 u7)
    have u11 := yes (c428 h u6 u10 ·)
    have u12 := (c51 h u11 ·)
    have u13 := (c50 h u11 ·)
    have u14 := yes (c362 h u4 · u1 u13 u12)
    have u15 := (c45 h u11 ·)
    have u16 := yes (c541 h · u8)
    have u17 := yes (c536 h u0 u16 ·)
    have u18 := (c509 h u3 ·)
    have u19 := yes (c355 h u3 ·)
    have u20 := (c56 h · a0)
    have u21 := yes (c533 h a0 u17 ·)
    have u22 := (c515 h u18 · u20 u15 u1)
    have u23 := (c531 h · u21)
    have u24 := (c517 h u0 · u22)
    have u25 := yes (c357 h · u23)
    have u26 := yes (c521 h u24 · u8)
    have u27 := yes (c360 h a0 · u19 u25)
    have u28 := (c105 h u26 ·)
    have u29 := (c106 h u26 ·)
    have u30 := yes (c364 h u0 · u14 u27)
    exact c366 h u30 a2 u28 u29

theorem c697 : ¬ W m 500 2 2 → ¬ E m 3 2 3 → False :=
  by
    intro a0 a1
    have u0 := yes (c691 h · a0 a1)
    have u1 := (c79 h · u0)
    have u2 := (c94 h u0 ·)
    have u3 := (c692 h · u0 a1)
    have u4 := (c663 h · a0 u3)
    have u5 := yes (c661 h u4 ·)
    have u6 := (c10 h · u5)
    have u7 := (c22 h · u5)
    have u8 := (c28 h u5 ·)
    have u9 := yes (c427 h · u6)
    have u10 := yes (c484 h · u8)
    have u11 := (c695 h · a0 a1)
    have u12 := (c430 h · u11)
    have u13 := (c429 h · u12 u1)
    have u14 := yes (c428 h u9 u13 ·)
    have u15 := (c696 h · a0 a1)
    have u16 := yes (c485 h u10 · u15)
    have u17 := yes (c486 h u16 · u2)
    have u18 := yes (c487 h u17 ·)
    have u19 := (c187 h u18 ·)
    have u20 := (c260 h u18 ·)
    have u21 := (c290 h u18 ·)
    have u22 := (c499 h u18 ·)
    have u23 := (c182 h u0 u19 ·)
    have u24 := (c259 h u0 u20 ·)
    have u25 := (c289 h u0 u21 ·)
    have u26 := (c496 h u0 u22 ·)
    have u27 := (c175 h u14 u23 ·)
    have u28 := (c258 h u14 u24 ·)
    have u29 := (c288 h u14 u25 ·)
    have u30 := (c491 h u14 u26 ·)
    have u31 := (c173 h · u27)
    have u32 := (c256 h · u28)
    have u33 := (c257 h · u28)
    have u34 := (c287 h · u29)
    exact c490 h u30 u6 u7 u34 u32 u31 u33

theorem c698 : E m 1 1 2 → W m 502 2 3 → ¬ E m 1 3 4 → ¬ E m 1 2 3 → E m 2 2 3 → ¬ E m 3 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c697 h · a5)
    have u1 := yes (c664 h · u0)
    have u2 := (c660 h · u1)
    have u3 := (c45 h a0 ·)
    have u4 := yes (c476 h · a1 u3 a3)
    have u5 := yes (c473 h u4 · u2)
    have u6 := yes (c313 h u5 ·)
    have u7 := yes (c314 h u5 ·)
    have u8 := yes (c452 h u5 ·)
    have u9 := yes (c319 h a0 · u6)
    have u10 := yes (c322 h u7 · a2)
    have u11 := yes (c460 h u8 · a2)
    have u12 := yes (c324 h a4 · u9 u10)
    have u13 := yes (c465 h a4 · u11)
    have u14 := yes (c329 h u12 a5 ·)
    have u15 := yes (c470 h u13 ·)
    exact c121 h u14 u15

theorem c699 : E m 3 3 4 → E m 1 1 3 → ¬ E m 1 3 4 → E m 2 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c66 h a1 ·)
    have u1 := (c65 h a1 ·)
    have u2 := (c64 h a1 ·)
    have u3 := (c63 h a1 ·)
    have u4 := (c98 h a3 ·)
    have u5 := (c97 h a3 ·)
    have u6 := (c96 h a3 ·)
    have u7 := (c95 h a3 ·)
    have u8 := (c94 h a3 ·)
    have u9 := (c397 h a0 ·)
    have u10 := (c423 h a0 ·)
    have u11 := (c637 h a0 ·)
    have u12 := (c396 h · u9 u8 u7 u6 u5 u4)
    have u13 := (c419 h · u10 u8 u7)
    have u14 := (c636 h · u11 u8 u7 u6 u5 u4)
    have u15 := (c395 h · u12 a2 u3 u2 u1 u0)
    have u16 := (c415 h · u13 a2 u3)
    have u17 := (c635 h · u14 a2 u3 u2 u1 u0)
    have u18 := (c387 h · u15)
    have u19 := yes (c410 h u16 u18 ·)
    exact c629 h u19 u17

theorem c700 : ¬ E m 3 1 2 → ¬ E m 1 3 4 → ¬ E m 1 2 3 → E m 2 2 3 → ¬ E m 3 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c94 h a3 ·)
    have u1 := (c79 h · a3)
    have u2 := yes (c697 h · a4)
    have u3 := yes (c664 h · u2)
    have u4 := (c660 h · u3)
    have u5 := (c430 h · a0)
    have u6 := yes (c483 h · a0)
    have u7 := (c429 h · u5 u1)
    have u8 := yes (c477 h a3 u6 ·)
    have u9 := (c698 h · u8 a1 a2 a3 a4)
    have u10 := (c428 h · u7 u9)
    have u11 := yes (c427 h u10 ·)
    have u12 := (c1 h u11 ·)
    have u13 := yes (c123 h u11 ·)
    have u14 := yes (c431 h u11 ·)
    have u15 := yes (c451 h u11 ·)
    have u16 := (c473 h · u12 u4)
    have u17 := yes (c476 h u16 u8 · a2)
    have u18 := (c699 h · u17 a1 a3)
    have u19 := yes (c352 h · u18)
    have u20 := (c470 h · u18)
    have u21 := (c487 h · u18)
    have u22 := yes (c348 h · u19 u0)
    have u23 := (c464 h a3 u20 ·)
    have u24 := (c486 h · u21 u0)
    have u25 := yes (c343 h · u22 a1)
    have u26 := yes (c459 h u15 u23 a2 ·)
    have u27 := (c485 h · u24 a1)
    have u28 := (c334 h · u25)
    have u29 := yes (c484 h u27 ·)
    have u30 := yes (c130 h · u28)
    have u31 := yes (c434 h u29 ·)
    have u32 := yes (c134 h u26 · u13 u30)
    have u33 := yes (c437 h u26 · u14 u31)
    have u34 := yes (c140 h a3 · u32)
    have u35 := yes (c440 h a3 · u33)
    have u36 := yes (c147 h u34 u18 ·)
    exact c443 h u36 u35

theorem c701 : E m 1 1 3 → W m 474 1 3 → ¬ E m 0 1 4 → W m 474 1 4 → ¬ E m 0 1 3 → ¬ W m 482 2 3 → ¬ W m 482 2 2 → ¬ W m 474 3 2 → ¬ E m 1 2 3 → E m 2 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c455 h a0 a5 ·)
    have u1 := yes (c211 h a0 · a1)
    have u2 := yes (c453 h u0 · a4 a2)
    have u3 := (c216 h a9 a7 · u1)
    have u4 := yes (c207 h u2 ·)
    have u5 := yes (c451 h u2 ·)
    have u6 := (c214 h · u3 u4 a3)
    exact c459 h u5 a6 a8 u6

theorem c702 : ¬ E m 3 3 4 → W m 503 2 3 → ¬ W m 474 3 2 → ¬ E m 1 3 4 → ¬ E m 1 2 3 → ¬ E m 0 2 3 → E m 2 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c95 h a6 ·)
    have u1 := (c94 h a6 ·)
    have u2 := yes (c352 h · a0)
    have u3 := (c470 h · a0)
    have u4 := (c487 h · a0)
    have u5 := yes (c348 h · u2 u1)
    have u6 := (c464 h a6 u3 ·)
    have u7 := (c465 h a6 u3 ·)
    have u8 := (c486 h · u4 u1)
    have u9 := yes (c343 h · u5 a3)
    have u10 := (c460 h · u7 a3)
    have u11 := (c485 h · u8 a3)
    have u12 := (c334 h · u9)
    have u13 := (c452 h · u10)
    have u14 := yes (c484 h u11 ·)
    have u15 := yes (c210 h · u12)
    have u16 := (c17 h · u14)
    have u17 := (c33 h u14 ·)
    have u18 := (c36 h · u14)
    have u19 := yes (c208 h u14 ·)
    have u20 := yes (c331 h u14 ·)
    have u21 := (c409 h u14 ·)
    have u22 := (c576 h · u16 u13 a5)
    have u23 := (c337 h · u17 u12)
    have u24 := (c412 h · u17 u12)
    have u25 := (c416 h u21 ·)
    have u26 := (c341 h · u5 u23)
    have u27 := (c420 h u25 ·)
    have u28 := (c701 h · u19 u18 u15 u13 u7 u6 a2 a4 a6)
    have u29 := yes (c580 h u22 a1 · u28 a4)
    have u30 := (c57 h u29 ·)
    have u31 := yes (c342 h u20 · a3 u30)
    have u32 := (c344 h u23 · u30 u26)
    have u33 := (c417 h u24 · u30 u26)
    have u34 := yes (c347 h u31 · u1 u0)
    have u35 := (c346 h · u2 u32)
    have u36 := yes (c351 h u34 a0 ·)
    have u37 := (c422 h u33 · u0 u35)
    exact c425 h u36 u27 u37

theorem c703 : E m 0 3 4 → ¬ W m 216 2 3 → ¬ E m 1 1 3 → W m 503 2 3 → ¬ E m 1 3 4 → ¬ E m 1 2 3 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c17 h · a0)
    have u1 := (c23 h · a0)
    have u2 := yes (c387 h a0 ·)
    have u3 := (c576 h · u0 u1 a6)
    have u4 := yes (c580 h u3 a3 · a2 a5)
    have u5 := (c57 h u4 ·)
    have u6 := (c58 h u4 ·)
    have u7 := (c59 h u4 ·)
    have u8 := (c60 h u4 ·)
    exact c395 h u2 a1 a4 u5 u6 u7 u8

theorem c704 : ¬ E m 1 3 5 → ¬ E m 0 1 3 → ¬ E m 0 3 4 → ¬ W m 232 2 3 → ¬ W m 456 2 3 → ¬ E m 1 1 3 → W m 503 2 3 → ¬ E m 1 3 4 → ¬ E m 1 2 3 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c415 h · a4 a7 a0)
    have u1 := yes (c410 h u0 a2 ·)
    have u2 := (c18 h · u1)
    have u3 := yes (c629 h u1 ·)
    have u4 := (c576 h · u2 a1 a9)
    have u5 := yes (c580 h u4 a6 · a5 a8)
    have u6 := (c58 h u5 ·)
    have u7 := (c59 h u5 ·)
    have u8 := (c60 h u5 ·)
    exact c635 h u3 a3 a7 a0 u6 u7 u8

theorem c705 : ¬ E m 0 1 3 → ¬ W m 232 2 3 → ¬ W m 456 2 3 → ¬ W m 216 2 3 → ¬ W m 464 3 4 → ¬ E m 1 1 3 → W m 246 3 4 → W m 503 2 3 → ¬ E m 1 3 4 → ¬ E m 1 2 3 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have u0 := (c703 h · a3 a5 a7 a8 a9 a10)
    have u1 := (c645 h · a0 a10)
    have u2 := yes (c704 h · a0 u0 a1 a2 a5 a7 a8 a9 a10)
    have u3 := (c57 h · u2)
    have u4 := (c76 h u2 ·)
    have u5 := yes (c580 h · a7 u3 a5 a9)
    have u6 := yes (c576 h u5 · a0 a10)
    have u7 := (c18 h u6 ·)
    have u8 := (c19 h u6 ·)
    have u9 := (c20 h u6 ·)
    have u10 := (c21 h u6 ·)
    have u11 := yes (c391 h · u0 u7 u8 u9 u10)
    have u12 := yes (c632 h · u0 u7 u8 u9 u10)
    have u13 := (c394 h u2 a3 u11 ·)
    have u14 := (c634 h u2 a1 u12 ·)
    have u15 := (c388 h · u13)
    have u16 := (c630 h · u14)
    have u17 := (c631 h · u14)
    have u18 := yes (c633 h u14 u16 u17 ·)
    have u19 := yes (c283 h · u15)
    have u20 := (c644 h u18 ·)
    have u21 := yes (c284 h u19 · u4)
    have u22 := (c647 h u2 · u1 u20)
    have u23 := yes (c285 h u21 a4 ·)
    exact c649 h u23 a6 u22

theorem c706 : ¬ E m 1 3 4 → ¬ E m 1 2 3 → E m 2 2 3 → ¬ E m 3 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c98 h a2 ·)
    have u1 := (c97 h a2 ·)
    have u2 := (c96 h a2 ·)
    have u3 := (c95 h a2 ·)
    have u4 := (c94 h a2 ·)
    have u5 := yes (c697 h · a3)
    have u6 := yes (c664 h · u5)
    have u7 := (c660 h · u6)
    have u8 := yes (c700 h · a0 a1 a2 a3)
    have u9 := (c218 h u8 ·)
    have u10 := yes (c586 h u8 ·)
    have u11 := yes (c583 h a2 u10 ·)
    have u12 := yes (c702 h · u11 u9 a0 a1 u7 a2)
    have u13 := (c122 h u12 ·)
    have u14 := (c241 h u12 ·)
    have u15 := (c265 h u12 ·)
    have u16 := (c397 h u12 ·)
    have u17 := (c423 h u12 ·)
    have u18 := (c637 h u12 ·)
    have u19 := yes (c650 h u12 ·)
    have u20 := (c699 h u12 · a0 a2)
    have u21 := (c286 h · u13)
    have u22 := (c235 h a2 u14 ·)
    have u23 := (c264 h a2 u15 ·)
    have u24 := (c396 h · u16 u4 u3 u2 u1 u0)
    have u25 := (c419 h · u17 u4 u3)
    have u26 := (c636 h · u18 u4 u3 u2 u1 u0)
    have u27 := (c703 h · u24 u20 u11 a0 a1 u7)
    have u28 := yes (c705 h · u26 u25 u24 u21 u20 u19 u11 a0 a1 u7)
    have u29 := (c24 h u28 ·)
    have u30 := (c25 h u28 ·)
    have u31 := (c26 h u28 ·)
    have u32 := (c27 h u28 ·)
    have u33 := yes (c221 h u28 ·)
    have u34 := yes (c261 h u28 ·)
    have u35 := yes (c632 h · u27 u29 u30 u31 u32)
    have u36 := yes (c233 h u33 u22 a0 ·)
    have u37 := (c634 h u36 u26 u35 ·)
    have u38 := (c263 h u36 u23 u34 ·)
    have u39 := (c630 h · u37)
    exact c262 h u38 u39

theorem c707 : E m 2 4 5 → W m 386 2 4 → W m 258 2 4 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c498 h a0 · a2)
    have u1 := yes (c597 h a0 · a1)
    have u2 := (c500 h · u0)
    exact c599 h u1 u2

theorem c708 : E m 0 1 3 → ¬ E m 0 3 4 → E m 1 3 4 → ¬ W m 468 1 3 → ¬ E m 2 3 5 → ¬ E m 2 3 4 → ¬ E m 2 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c75 h a2 ·)
    have u1 := (c72 h a2 ·)
    have u2 := (c24 h a0 ·)
    have u3 := yes (c221 h a0 ·)
    have u4 := yes (c489 h a0 ·)
    have u5 := yes (c589 h a0 ·)
    have u6 := yes (c410 h · a1 u2)
    have u7 := yes (c232 h a2 · u3)
    have u8 := yes (c494 h a2 · u4)
    have u9 := yes (c593 h a2 · u5)
    have u10 := yes (c414 h a2 · u6)
    have u11 := (c707 h · u9 u8)
    have u12 := yes (c421 h u10 · u11)
    have u13 := yes (c239 h u7 · u11)
    have u14 := (c424 h · u12)
    have u15 := yes (c426 h u12 ·)
    have u16 := (c240 h · u13)
    have u17 := yes (c624 h · u16 u14)
    have u18 := yes (c350 h u15 ·)
    have u19 := yes (c621 h · u17 a6 a5)
    have u20 := yes (c349 h · u18 a4 u11)
    have u21 := yes (c612 h a2 u19 a3 ·)
    have u22 := yes (c344 h · u20 u1 u0)
    have u23 := (c606 h · u21)
    exact c337 h u22 u2 u23

theorem c709 : ¬ E m 2 4 5 → W m 456 2 4 → ¬ E m 0 3 5 → ¬ E m 3 2 4 → E m 1 3 4 → ¬ W m 468 1 3 → ¬ E m 2 3 5 → ¬ E m 2 3 4 → ¬ E m 2 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c75 h a4 ·)
    have u1 := (c72 h a4 ·)
    have u2 := yes (c421 h a1 · a0)
    have u3 := (c424 h · u2)
    have u4 := yes (c426 h u2 ·)
    have u5 := yes (c624 h · a3 u3)
    have u6 := yes (c350 h u4 ·)
    have u7 := yes (c621 h · u5 a8 a7)
    have u8 := yes (c349 h · u6 a6 a0)
    have u9 := yes (c612 h a4 u7 a5 ·)
    have u10 := yes (c344 h · u8 u1 u0)
    have u11 := (c606 h · u9)
    exact c337 h u10 a2 u11

theorem c710 : ¬ E m 3 3 4 → E m 2 4 5 → ¬ E m 0 3 5 → ¬ E m 3 2 4 → ¬ E m 3 1 4 → ¬ W m 466 1 3 → E m 1 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c75 h a6 ·)
    have u1 := (c72 h a6 ·)
    have u2 := yes (c352 h · a0)
    have u3 := yes (c148 h · a4 a3 a0)
    have u4 := yes (c346 h a1 u2 ·)
    have u5 := yes (c144 h a1 u3 ·)
    have u6 := yes (c344 h · u4 u1 u0)
    have u7 := yes (c136 h a6 u5 a5 ·)
    have u8 := yes (c337 h u6 a2 ·)
    exact c126 h u8 u7

theorem c711 : ¬ E m 0 3 4 → E m 1 3 4 → ¬ E m 1 2 3 → ¬ E m 0 2 3 → E m 2 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c62 h · a1)
    have u1 := (c56 h · a1)
    have u2 := (c608 h · a3)
    have u3 := (c98 h a4 ·)
    have u4 := (c97 h a4 ·)
    have u5 := (c96 h a4 ·)
    have u6 := (c95 h a4 ·)
    have u7 := (c94 h a4 ·)
    have u8 := (c85 h a4 ·)
    have u9 := (c708 h · a0 a1 u2 u6 u7 u8)
    have u10 := (c129 h · u9 a3)
    have u11 := (c473 h · u9 a3)
    have u12 := (c639 h · u9 a3)
    have u13 := (c645 h · u9 a3)
    have u14 := (c476 h u11 · u0 a2)
    have u15 := (c477 h a4 · u14)
    have u16 := yes (c483 h u15 ·)
    have u17 := (c104 h u16 ·)
    have u18 := (c108 h u16 ·)
    have u19 := yes (c586 h u16 ·)
    have u20 := yes (c583 h a4 u19 ·)
    have u21 := yes (c580 h · u20 u1 u0 a2)
    have u22 := yes (c576 h u21 · u9 a3)
    have u23 := (c18 h u22 ·)
    have u24 := (c19 h u22 ·)
    have u25 := (c20 h u22 ·)
    have u26 := (c21 h u22 ·)
    have u27 := yes (c410 h · a0 u23)
    have u28 := yes (c391 h · a0 u23 u24 u25 u26)
    have u29 := yes (c414 h a1 · u27)
    have u30 := yes (c709 h · u29 u23 u18 a1 u2 u6 u7 u8)
    have u31 := yes (c710 h · u30 u23 u18 u17 u10 a1)
    have u32 := (c397 h u31 ·)
    have u33 := yes (c642 h u31 ·)
    have u34 := yes (c650 h u31 ·)
    have u35 := (c396 h · u32 u7 u6 u5 u4 u3)
    have u36 := yes (c641 h u30 u33 ·)
    have u37 := yes (c648 h u30 u34 ·)
    have u38 := (c393 h a1 u35 u28 ·)
    have u39 := yes (c640 h a1 u36 u12 ·)
    have u40 := yes (c646 h a1 u37 u13 ·)
    have u41 := (c389 h · u38)
    have u42 := (c390 h · u38)
    have u43 := (c638 h · u39)
    have u44 := (c643 h · u40)
    exact c392 h u38 u43 u41 u42 u44

theorem c712 : ¬ E m 3 2 3 → ¬ W m 500 3 2 → False :=
  by
    intro a0 a1
    have u0 := yes (c697 h · a0)
    have u1 := yes (c664 h · u0)
    have u2 := (c673 h u0 · a1)
    have u3 := yes (c667 h u0 a1 ·)
    have u4 := (c660 h · u1)
    have u5 := (c662 h · u2 u1)
    have u6 := yes (c706 h · u5 u3 a0)
    have u7 := (c56 h · u6)
    have u8 := (c62 h · u6)
    have u9 := yes (c711 h · u6 u5 u4 u3)
    have u10 := (c17 h · u9)
    have u11 := (c23 h · u9)
    have u12 := (c576 h · u10 u11 u4)
    have u13 := (c473 h · u11 u4)
    have u14 := (c580 h u12 · u7 u8 u5)
    have u15 := (c476 h u13 · u8 u5)
    have u16 := (c583 h u3 · u14)
    have u17 := (c477 h u3 · u15)
    have u18 := (c586 h · u16)
    exact c483 h u17 u18

theorem c713 : E m 2 2 3 → E m 1 3 4 → E m 3 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c67 h · a1)
    have u1 := (c62 h · a1)
    have u2 := (c56 h · a1)
    have u3 := yes (c519 h a2 ·)
    have u4 := yes (c385 h a2 ·)
    have u5 := yes (c381 h a0 u4 ·)
    have u6 := yes (c517 h a0 u3 ·)
    have u7 := yes (c377 h a1 u5 ·)
    have u8 := yes (c515 h · u6 u2 u1 u0)
    have u9 := (c373 h · u7)
    have u10 := (c509 h · u8)
    exact c711 h u9 a1 u0 u10 a0

theorem c714 : ¬ E m 0 4 5 → E m 0 2 3 → E m 1 3 4 → E m 3 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c28 h a1 ·)
    have u1 := (c29 h a1 ·)
    have u2 := yes (c335 h · u0 u1)
    have u3 := yes (c339 h a2 · u2)
    have u4 := (c67 h · a2)
    have u5 := (c62 h · a2)
    have u6 := (c56 h · a2)
    have u7 := (c509 h a1 ·)
    have u8 := (c515 h u7 · u6 u5 u4)
    have u9 := yes (c605 h a1 ·)
    have u10 := yes (c355 h a1 ·)
    have u11 := (c713 h · a2 a3)
    have u12 := (c116 h a3 ·)
    have u13 := (c117 h a3 ·)
    have u14 := (c351 h · u12 u13)
    have u15 := (c623 h a3 ·)
    have u16 := yes (c520 h a3 ·)
    have u17 := yes (c336 h · a0)
    have u18 := yes (c357 h · a0)
    have u19 := yes (c609 h · a0)
    have u20 := yes (c338 h a2 · u2 u17)
    have u21 := yes (c360 h a2 · u10 u18)
    have u22 := yes (c611 h a2 · u9 u19)
    have u23 := (c345 h · u14 u20 u3)
    have u24 := (c679 h · a1 u21)
    have u25 := yes (c620 h u22 u15 u23 ·)
    have u26 := yes (c518 h u8 u16 · u24 u11)
    exact c87 h u26 u25

theorem c715 : E m 1 3 4 → ¬ W m 500 3 2 → False :=
  by
    intro a0 a1
    have u0 := yes (c712 h · a1)
    have u1 := yes (c540 h u0 ·)
    have u2 := yes (c386 h u0 ·)
    have u3 := (c255 h u0 ·)
    have u4 := (c67 h · a0)
    have u5 := (c713 h · a0 u0)
    have u6 := (c667 h · a1 u5)
    have u7 := (c663 h · u6 u4)
    have u8 := yes (c661 h u7 ·)
    have u9 := yes (c243 h u8 ·)
    have u10 := yes (c249 h a0 · u9)
    have u11 := yes (c714 h · u8 a0 u0)
    have u12 := yes (c244 h u11 ·)
    have u13 := (c375 h u11 ·)
    have u14 := (c531 h u11 ·)
    have u15 := yes (c248 h a0 · u9 u12)
    have u16 := (c378 h a0 · u13)
    have u17 := (c533 h a0 · u14)
    have u18 := (c252 h · u3 u15 u10)
    have u19 := (c384 h · u2 u16)
    have u20 := yes (c539 h u17 u1 · u5)
    have u21 := (c91 h u20 ·)
    have u22 := (c92 h u20 ·)
    have u23 := (c93 h u20 ·)
    exact c253 h u15 u3 u18 u19 u21 u22 u23

theorem c716 : E m 1 0 3 → E m 2 3 4 → W m 200 1 3 → W m 456 1 3 → ¬ E m 1 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c57 h a0 ·)
    have u1 := (c58 h a0 ·)
    have u2 := (c59 h a0 ·)
    have u3 := (c60 h a0 ·)
    have u4 := yes (c415 h a3 · a4 u0)
    have u5 := yes (c192 h a2 · a4 u0 u1 u2 u3)
    exact c675 h a1 u5 u4

theorem c717 : E m 0 2 3 → ¬ E m 2 2 3 → ¬ W m 500 3 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c715 h · a2)
    have u1 := yes (c712 h · a2)
    have u2 := (c116 h u1 ·)
    have u3 := (c487 h · u2)
    have u4 := yes (c520 h u1 ·)
    have u5 := (c28 h a0 ·)
    have u6 := (c29 h a0 ·)
    have u7 := (c30 h a0 ·)
    have u8 := (c31 h a0 ·)
    have u9 := (c32 h a0 ·)
    have u10 := (c508 h a0 ·)
    have u11 := (c509 h a0 ·)
    have u12 := yes (c484 h · u5)
    have u13 := yes (c410 h · u5 u6)
    have u14 := yes (c190 h · u5 u6 u7 u8 u9)
    have u15 := yes (c485 h u12 · u0)
    have u16 := yes (c486 h u15 u3 ·)
    have u17 := (c86 h · u16)
    have u18 := (c89 h · u16)
    have u19 := yes (c518 h · u4 u17 u18 a1)
    have u20 := (c513 h · u19 u10 u11)
    have u21 := (c716 h · u16 u14 u13 u0)
    have u22 := yes (c515 h u11 u19 u21 · u20)
    have u23 := (c63 h u22 ·)
    have u24 := (c64 h u22 ·)
    have u25 := (c65 h u22 ·)
    have u26 := (c66 h u22 ·)
    have u27 := yes (c415 h u13 · u0 u23)
    have u28 := yes (c192 h u14 · u0 u23 u24 u25 u26)
    exact c675 h u16 u28 u27

theorem c718 : ¬ W m 499 1 3 → E m 2 3 4 → ¬ E m 2 2 3 → ¬ W m 500 3 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c712 h · a3)
    have u1 := yes (c520 h u0 ·)
    have u2 := (c717 h · a2 a3)
    have u3 := (c667 h · a3 a2)
    have u4 := yes (c661 h · u2)
    have u5 := yes (c663 h u4 u3 ·)
    have u6 := (c689 h · u5 u2)
    have u7 := (c86 h · a1)
    have u8 := yes (c518 h · u1 u7 u6 a2)
    have u9 := (c101 h a1 ·)
    have u10 := (c99 h a1 ·)
    have u11 := (c107 h · u0)
    have u12 := (c430 h · u11)
    have u13 := (c49 h · u5)
    have u14 := (c685 h · u5)
    have u15 := yes (c427 h · u14)
    have u16 := yes (c428 h u15 · u13)
    have u17 := yes (c429 h u16 u12 ·)
    have u18 := (c84 h u17 ·)
    have u19 := (c83 h u17 ·)
    have u20 := (c80 h u17 ·)
    have u21 := (c529 h u0 ·)
    have u22 := (c82 h u17 ·)
    have u23 := (c81 h u17 ·)
    have u24 := (c527 h · u21 a2 u20 u23 u22 u19 u18)
    have u25 := (c128 h · u14)
    have u26 := (c68 h u5 ·)
    have u27 := (c55 h u5 ·)
    have u28 := (c715 h · a3)
    have u29 := (c117 h u0 ·)
    have u30 := (c116 h u0 ·)
    have u31 := (c114 h u0 ·)
    have u32 := (c113 h u0 ·)
    have u33 := (c505 h · a0)
    have u34 := (c507 h · a0)
    have u35 := yes (c513 h u5 u8 · a0)
    have u36 := (c129 h · u34 u2)
    have u37 := (c576 h · u33 u34 u2)
    have u38 := yes (c510 h u35 · u14)
    have u39 := (c133 h u5 · u25 u36)
    have u40 := (c578 h u5 · u37)
    have u41 := (c5 h u38 ·)
    have u42 := (c6 h u38 ·)
    have u43 := (c7 h u38 ·)
    have u44 := (c8 h u38 ·)
    have u45 := (c9 h u38 ·)
    have u46 := (c581 h u17 · u40)
    have u47 := yes (c524 h · u2 u41 u42 u43 u44 u45)
    have u48 := yes (c501 h · u2 u41 u42 u43 u44 u45)
    have u49 := yes (c587 h u46 ·)
    have u50 := (c525 h u5 u24 u47 ·)
    have u51 := yes (c502 h u5 · u48)
    have u52 := (c102 h u49 ·)
    have u53 := (c523 h · u50)
    have u54 := yes (c503 h a1 · u51)
    have u55 := yes (c148 h · u52 u32 u30)
    have u56 := (c504 h · u54)
    have u57 := yes (c143 h a1 u55 u39 ·)
    have u58 := (c426 h · u56)
    have u59 := yes (c206 h · u31 u29 u56)
    have u60 := (c418 h a1 u58 ·)
    have u61 := yes (c204 h · u59 u23 u10 u9)
    have u62 := (c415 h · u60 u28 u26)
    have u63 := yes (c410 h u62 u53 ·)
    have u64 := (c125 h u63 ·)
    have u65 := (c196 h u63 ·)
    have u66 := (c137 h · u57 u64)
    exact c202 h u65 u61 u27 u26 u66

theorem c719 : E m 0 3 5 → W m 499 1 3 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c18 h · a0)
    have u1 := (c24 h · a0)
    exact c511 h a1 u0 u1 a2

theorem c720 : E m 0 3 8 → W m 499 1 3 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c21 h · a0)
    have u1 := (c27 h · a0)
    exact c511 h a1 u0 u1 a2

theorem c721 : E m 0 0 3 → ¬ E m 0 3 8 → ¬ E m 0 3 5 → E m 2 3 4 → E m 1 2 3 → ¬ E m 1 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c71 h a4 ·)
    have u1 := (c70 h a4 ·)
    have u2 := (c69 h a4 ·)
    have u3 := (c68 h a4 ·)
    have u4 := (c17 h a0 ·)
    have u5 := (c19 h a0 ·)
    have u6 := (c20 h a0 ·)
    have u7 := yes (c410 h · u4 a2)
    have u8 := yes (c190 h · u4 a2 u5 u6 a1)
    have u9 := yes (c415 h u7 · a5 u3)
    have u10 := yes (c192 h u8 · a5 u3 u2 u1 u0)
    exact c675 h a3 u10 u9

theorem c722 : E m 2 3 4 → ¬ E m 2 2 3 → ¬ W m 500 3 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c667 h · a2 a1)
    have u1 := (c717 h · a1 a2)
    have u2 := yes (c661 h · u1)
    have u3 := yes (c663 h u2 u0 ·)
    have u4 := (c715 h · a2)
    have u5 := yes (c718 h · a0 a1 a2)
    have u6 := (c719 h · u5 u1)
    have u7 := (c720 h · u5 u1)
    have u8 := (c721 h · u7 u6 a0 u3 u4)
    have u9 := yes (c511 h u5 u8 · u1)
    have u10 := yes (c172 h u9 ·)
    have u11 := yes (c221 h u9 ·)
    have u12 := yes (c178 h u3 · u10)
    have u13 := yes (c230 h u3 · u11)
    exact c684 h a0 u13 u12

theorem c723 : ¬ E m 2 2 3 → ¬ W m 500 3 2 → False :=
  by
    intro a0 a1
    have u0 := (c715 h · a1)
    have u1 := yes (c712 h · a1)
    have u2 := (c116 h u1 ·)
    have u3 := (c487 h · u2)
    have u4 := (c107 h · u1)
    have u5 := (c430 h · u4)
    have u6 := (c469 h u1 ·)
    have u7 := (c468 h u1 ·)
    have u8 := (c304 h u1 ·)
    have u9 := (c281 h u1 ·)
    have u10 := (c667 h · a1 a0)
    have u11 := (c717 h · a0 a1)
    have u12 := yes (c661 h · u11)
    have u13 := yes (c663 h u12 u10 ·)
    have u14 := (c49 h · u13)
    have u15 := (c61 h · u13)
    have u16 := (c685 h · u13)
    have u17 := yes (c427 h · u16)
    have u18 := yes (c428 h u17 · u14)
    have u19 := yes (c429 h u18 u5 ·)
    have u20 := (c279 h u19 u9 ·)
    have u21 := (c301 h u19 u8 ·)
    have u22 := (c461 h u19 u7 ·)
    have u23 := (c722 h · a0 a1)
    have u24 := (c467 h · u6 u23)
    have u25 := (c486 h · u3 u23)
    have u26 := (c457 h u13 u24 ·)
    have u27 := (c485 h · u25 u0)
    have u28 := (c452 h · u26)
    have u29 := yes (c484 h u27 ·)
    have u30 := (c36 h · u29)
    have u31 := yes (c271 h u29 ·)
    have u32 := yes (c292 h u29 ·)
    have u33 := yes (c453 h · u16 u28 u30)
    have u34 := yes (c458 h u33 u22 u14 u15 ·)
    have u35 := (c297 h u34 u21 · u32)
    have u36 := (c275 h u34 u20 · u31)
    have u37 := yes (c293 h u35 u16 u28 u30 ·)
    exact c269 h u37 u36

theorem c724 : ¬ W m 500 3 2 → False :=
  by
    intro a0
    have u0 := yes (c712 h · a0)
    have u1 := (c116 h u0 ·)
    have u2 := (c117 h u0 ·)
    have u3 := yes (c385 h u0 ·)
    have u4 := (c487 h · u1)
    have u5 := (c351 h · u1 u2)
    have u6 := (c715 h · a0)
    have u7 := yes (c723 h · a0)
    have u8 := (c94 h u7 ·)
    have u9 := (c95 h u7 ·)
    have u10 := yes (c381 h u7 u3 ·)
    have u11 := (c486 h · u4 u8)
    have u12 := (c347 h · u5 u8 u9)
    have u13 := (c485 h · u11 u6)
    have u14 := yes (c484 h u13 ·)
    have u15 := yes (c331 h u14 ·)
    have u16 := (c373 h u14 ·)
    have u17 := yes (c342 h u15 u12 u6 ·)
    exact c379 h u17 u10 u16

theorem c725 : ¬ W m 500 2 2 → False :=
  by
    intro a0
    have u0 := yes (c724 h ·)
    exact c668 h a0 u0

theorem c726 : W m 500 3 3 → False :=
  by
    intro a0
    have u0 := yes (c724 h ·)
    exact c672 h u0 a0

theorem c727 : ¬ E m 3 2 3 → False :=
  by
    intro a0
    have u0 := yes (c724 h ·)
    exact c671 h u0 a0

theorem c728 : ¬ W m 500 1 2 → False :=
  by
    intro a0
    have u0 := yes (c725 h ·)
    exact c664 h a0 u0

theorem c729 : W m 500 2 3 → False :=
  by
    intro a0
    have u0 := (c726 h ·)
    exact c669 h a0 u0

theorem c730 : E m 2 2 3 → False :=
  by
    intro a0
    have u0 := (c726 h ·)
    have u1 := yes (c725 h ·)
    exact c666 h a0 u0 u1

theorem c731 : E m 3 1 2 → False :=
  by
    intro a0
    have u0 := yes (c727 h ·)
    exact c107 h a0 u0

theorem c732 : E m 3 2 4 → False :=
  by
    intro a0
    have u0 := yes (c727 h ·)
    exact c113 h u0 a0

theorem c733 : E m 3 3 4 → False :=
  by
    intro a0
    have u0 := yes (c727 h ·)
    exact c116 h u0 a0

theorem c734 : E m 3 3 5 → False :=
  by
    intro a0
    have u0 := yes (c727 h ·)
    exact c117 h u0 a0

theorem c735 : E m 3 3 6 → False :=
  by
    intro a0
    have u0 := yes (c727 h ·)
    exact c118 h u0 a0

theorem c736 : E m 3 3 7 → False :=
  by
    intro a0
    have u0 := yes (c727 h ·)
    exact c119 h u0 a0

theorem c737 : E m 3 3 8 → False :=
  by
    intro a0
    have u0 := yes (c727 h ·)
    exact c120 h u0 a0

theorem c738 : W m 466 3 2 → False :=
  by
    intro a0
    have u0 := yes (c727 h ·)
    exact c145 h u0 a0

theorem c739 : W m 466 3 3 → False :=
  by
    intro a0
    have u0 := yes (c727 h ·)
    exact c146 h u0 a0

theorem c740 : W m 244 3 2 → False :=
  by
    intro a0
    have u0 := yes (c727 h ·)
    exact c254 h u0 a0

theorem c741 : W m 434 3 3 → False :=
  by
    intro a0
    have u0 := yes (c727 h ·)
    exact c282 h u0 a0

theorem c742 : W m 458 3 2 → False :=
  by
    intro a0
    have u0 := yes (c727 h ·)
    exact c304 h u0 a0

theorem c743 : W m 458 3 3 → False :=
  by
    intro a0
    have u0 := yes (c727 h ·)
    exact c305 h u0 a0

theorem c744 : ¬ W m 471 3 2 → False :=
  by
    intro a0
    have u0 := yes (c727 h ·)
    exact c385 h u0 a0

theorem c745 : ¬ W m 471 3 3 → False :=
  by
    intro a0
    have u0 := yes (c727 h ·)
    exact c386 h u0 a0

theorem c746 : W m 451 3 3 → False :=
  by
    intro a0
    have u0 := yes (c727 h ·)
    exact c401 h u0 a0

theorem c747 : W m 482 3 2 → False :=
  by
    intro a0
    have u0 := yes (c727 h ·)
    exact c468 h u0 a0

theorem c748 : W m 482 3 3 → False :=
  by
    intro a0
    have u0 := yes (c727 h ·)
    exact c469 h u0 a0

theorem c749 : ¬ W m 502 3 3 → False :=
  by
    intro a0
    have u0 := yes (c727 h ·)
    exact c482 h u0 a0

theorem c750 : ¬ W m 499 3 3 → False :=
  by
    intro a0
    have u0 := yes (c727 h ·)
    exact c520 h u0 a0

theorem c751 : W m 220 3 3 → False :=
  by
    intro a0
    have u0 := yes (c727 h ·)
    exact c530 h u0 a0

theorem c752 : ¬ W m 478 3 3 → False :=
  by
    intro a0
    have u0 := yes (c727 h ·)
    exact c540 h u0 a0

theorem c753 : W m 234 3 3 → False :=
  by
    intro a0
    have u0 := yes (c727 h ·)
    exact c604 h u0 a0

theorem c754 : W m 468 3 2 → False :=
  by
    intro a0
    have u0 := yes (c727 h ·)
    exact c622 h u0 a0

theorem c755 : ¬ W m 491 3 3 → False :=
  by
    intro a0
    have u0 := yes (c727 h ·)
    exact c659 h u0 a0

theorem c756 : E m 0 2 3 → False :=
  by
    intro a0
    have u0 := yes (c728 h ·)
    exact c660 h a0 u0

theorem c757 : E m 1 2 3 → False :=
  by
    intro a0
    have u0 := (c729 h ·)
    have u1 := yes (c728 h ·)
    exact c662 h a0 u0 u1

theorem c758 : W m 506 3 1 → False :=
  by
    intro a0
    have u0 := (c731 h ·)
    exact c430 h a0 u0

theorem c759 : ¬ W m 472 3 4 → False :=
  by
    intro a0
    have u0 := (c733 h ·)
    exact c352 h a0 u0

theorem c760 : W m 488 3 3 → False :=
  by
    intro a0
    have u0 := (c733 h ·)
    exact c487 h a0 u0

theorem c761 : ¬ W m 468 3 4 → False :=
  by
    intro a0
    have u0 := (c733 h ·)
    have u1 := (c732 h ·)
    exact c624 h a0 u1 u0

theorem c762 : W m 472 3 3 → False :=
  by
    intro a0
    have u0 := (c734 h ·)
    have u1 := (c733 h ·)
    exact c351 h a0 u1 u0

theorem c763 : W m 248 3 3 → False :=
  by
    intro a0
    have u0 := (c735 h ·)
    have u1 := (c733 h ·)
    have u2 := (c734 h ·)
    have u3 := (c736 h ·)
    have u4 := (c737 h ·)
    exact c312 h a0 u1 u2 u0 u3 u4

theorem c764 : W m 468 1 3 → False :=
  by
    intro a0
    have u0 := (c756 h ·)
    exact c608 h a0 u0

theorem c765 : W m 468 2 3 → False :=
  by
    intro a0
    have u0 := (c757 h ·)
    have u1 := (c764 h ·)
    exact c615 h u1 a0 u0

theorem c766 : ¬ E m 0 1 2 → ¬ E m 1 3 4 → ¬ E m 0 1 3 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c748 h ·)
    have u1 := (c760 h ·)
    have u2 := yes (c759 h ·)
    have u3 := yes (c749 h ·)
    have u4 := (c758 h ·)
    have u5 := (c762 h ·)
    have u6 := (c751 h ·)
    have u7 := (c730 h ·)
    have u8 := (c747 h ·)
    have u9 := (c754 h ·)
    have u10 := (c756 h ·)
    have u11 := (c757 h ·)
    have u12 := yes (c348 h · u2 a3)
    have u13 := yes (c343 h · u12 a1)
    have u14 := (c334 h · u13)
    have u15 := yes (c609 h · u14)
    have u16 := (c486 h · u1 a3)
    have u17 := (c485 h · u16 a1)
    have u18 := yes (c484 h u17 ·)
    have u19 := (c33 h u18 ·)
    have u20 := (c337 h · u19 u14)
    have u21 := (c341 h · u12 u20)
    have u22 := yes (c616 h u15 · u21)
    have u23 := yes (c523 h u18 ·)
    have u24 := yes (c331 h u18 ·)
    have u25 := (c38 h · u18)
    have u26 := (c36 h · u18)
    have u27 := (c473 h · a2 u10)
    have u28 := (c467 h · u0 a3)
    have u29 := yes (c427 h · a0)
    have u30 := yes (c453 h · a0 a2 u26)
    have u31 := (c455 h · u28 u30)
    have u32 := (c476 h u27 · u31 u11)
    have u33 := yes (c480 h u32 u3 · u7)
    have u34 := (c78 h · u33)
    have u35 := (c90 h u33 ·)
    have u36 := (c91 h u33 ·)
    have u37 := (c92 h u33 ·)
    have u38 := (c93 h u33 ·)
    have u39 := (c429 h · u4 u34)
    have u40 := (c347 h · u5 a3 u35)
    have u41 := (c528 h · u6 a3 u35 u36 u37 u38)
    have u42 := yes (c428 h u29 u39 ·)
    have u43 := yes (c342 h u24 u40 a1 ·)
    have u44 := (c50 h u42 ·)
    have u45 := (c51 h u42 ·)
    have u46 := yes (c454 h u42 · u30)
    have u47 := (c526 h u43 u41 u23 ·)
    have u48 := yes (c466 h u46 u8 u7 ·)
    have u49 := (c522 h · u47)
    have u50 := (c618 h u48 u9 · u22)
    have u51 := yes (c607 h · u10 u25 u49)
    exact c614 h u51 u50 u11 u44 u45

theorem c767 : ¬ E m 1 1 3 → ¬ W m 499 1 1 → ¬ E m 0 0 2 → ¬ E m 0 0 1 → ¬ W m 499 1 3 → ¬ E m 1 3 4 → ¬ W m 502 1 3 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c760 h ·)
    have u1 := yes (c749 h ·)
    have u2 := (c730 h ·)
    have u3 := (c746 h ·)
    have u4 := (c762 h ·)
    have u5 := (c763 h ·)
    have u6 := (c757 h ·)
    have u7 := yes (c750 h ·)
    have u8 := (c486 h · u0 a7)
    have u9 := (c485 h · u8 a5)
    have u10 := yes (c484 h u9 ·)
    have u11 := yes (c331 h u10 ·)
    have u12 := yes (c306 h u10 ·)
    have u13 := (c34 h · u10)
    have u14 := (c17 h · u10)
    have u15 := (c476 h a6 · a0 u6)
    have u16 := yes (c480 h u15 u1 · u2)
    have u17 := (c90 h u16 ·)
    have u18 := (c91 h u16 ·)
    have u19 := (c92 h u16 ·)
    have u20 := (c93 h u16 ·)
    have u21 := (c400 h u16 u3 ·)
    have u22 := (c347 h · u4 a7 u17)
    have u23 := (c311 h · u5 a7 u17 u18 u19 u20)
    have u24 := yes (c342 h u11 u22 a5 ·)
    have u25 := (c57 h · u24)
    have u26 := (c310 h u24 u23 u12 ·)
    have u27 := (c515 h a4 · u25 a0 u6)
    have u28 := (c307 h · u26)
    have u29 := (c308 h · u26)
    have u30 := yes (c309 h u26 u28 u29 ·)
    have u31 := yes (c516 h u16 u7 · u27)
    have u32 := (c40 h · u30)
    have u33 := yes (c514 h a1 u31 ·)
    have u34 := yes (c398 h · a3 a2 u14 u13 u32)
    exact c399 h u33 u21 u34

theorem c768 : ¬ E m 1 3 4 → ¬ E m 0 1 3 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1 a2
    have u0 := (c760 h ·)
    have u1 := (c756 h ·)
    have u2 := yes (c755 h ·)
    have u3 := yes (c750 h ·)
    have u4 := (c730 h ·)
    have u5 := (c762 h ·)
    have u6 := (c473 h · a1 u1)
    have u7 := (c486 h · u0 a2)
    have u8 := (c485 h · u7 a0)
    have u9 := yes (c484 h u8 ·)
    have u10 := (c17 h · u9)
    have u11 := yes (c331 h u9 ·)
    have u12 := (c652 h u9 ·)
    have u13 := (c511 h · u10 a1 u1)
    have u14 := yes (c766 h · a0 a1 a2)
    have u15 := (c0 h · u14)
    have u16 := (c4 h · u14)
    have u17 := (c506 h u14 ·)
    have u18 := (c651 h u14 ·)
    have u19 := yes (c767 h · u17 u16 u15 u13 a0 u6 a2)
    have u20 := (c63 h u19 ·)
    have u21 := (c654 h u19 · u12)
    have u22 := (c655 h u19 · u18 u12)
    have u23 := (c512 h u19 · u17 u13)
    have u24 := yes (c342 h u11 · a0 u20)
    have u25 := (c657 h · u2 u21 u22)
    have u26 := yes (c518 h u23 u3 · u25 u4)
    have u27 := yes (c347 h u24 u5 a2 ·)
    exact c87 h u26 u27

theorem c769 : W m 472 1 3 → E m 0 1 2 → ¬ W m 472 2 3 → E m 1 3 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c756 h ·)
    have u1 := (c747 h ·)
    have u2 := (c730 h ·)
    have u3 := (c742 h ·)
    have u4 := (c740 h ·)
    have u5 := (c757 h ·)
    have u6 := (c73 h · a3)
    have u7 := yes (c451 h a1 ·)
    have u8 := yes (c459 h u7 · u5 u6)
    have u9 := yes (c466 h u8 u1 u2 ·)
    have u10 := (c14 h a1 ·)
    have u11 := (c13 h a1 ·)
    have u12 := (c12 h a1 ·)
    have u13 := (c11 h a1 ·)
    have u14 := (c15 h a1 ·)
    have u15 := yes (c246 h · u0 u13 u12 u11 u10 u14)
    have u16 := yes (c291 h a1 ·)
    have u17 := (c333 h · a0)
    have u18 := (c338 h a3 a2 a0 ·)
    have u19 := (c332 h · u18)
    have u20 := yes (c336 h u18 ·)
    have u21 := yes (c294 h · u19 u17)
    have u22 := yes (c244 h u20 ·)
    have u23 := yes (c245 h u20 ·)
    have u24 := yes (c299 h a3 · u21)
    have u25 := yes (c250 h a3 · u22)
    have u26 := (c302 h u9 u3 · u24)
    have u27 := (c251 h u9 u4 · u25)
    have u28 := yes (c300 h u16 u26 u5 u6 ·)
    exact c247 h u28 u27 u15 u23

theorem c770 : E m 0 1 2 → ¬ W m 472 2 3 → E m 1 3 4 → W m 472 2 4 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c730 h ·)
    have u1 := (c747 h ·)
    have u2 := yes (c744 h ·)
    have u3 := (c757 h ·)
    have u4 := (c738 h ·)
    have u5 := (c73 h · a2)
    have u6 := yes (c123 h a0 ·)
    have u7 := yes (c451 h a0 ·)
    have u8 := yes (c459 h u7 · u3 u5)
    have u9 := yes (c466 h u8 u1 u0 ·)
    have u10 := yes (c382 h u9 u2 ·)
    have u11 := (c769 h · a0 a1 a2)
    have u12 := (c331 h · u11)
    have u13 := yes (c340 h a2 a3 u11 ·)
    have u14 := yes (c335 h u11 u12 ·)
    have u15 := (c334 h · u13)
    have u16 := (c374 h u14 ·)
    have u17 := yes (c130 h · u15)
    have u18 := (c376 h · u10 u16)
    have u19 := yes (c135 h a2 · u17)
    have u20 := yes (c138 h u6 · u3 u5 u18)
    exact c141 h u9 u4 u20 u19

theorem c771 : ¬ W m 472 1 3 → ¬ E m 0 1 2 → E m 1 3 4 → ¬ E m 0 1 3 → W m 472 2 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c753 h ·)
    have u1 := (c757 h ·)
    have u2 := (c756 h ·)
    have u3 := yes (c749 h ·)
    have u4 := (c758 h ·)
    have u5 := (c730 h ·)
    have u6 := (c747 h ·)
    have u7 := (c738 h ·)
    have u8 := (c473 h · a3 u2)
    have u9 := (c62 h · a2)
    have u10 := (c476 h u8 · u9 u1)
    have u11 := yes (c480 h u10 u3 · u5)
    have u12 := (c78 h · u11)
    have u13 := (c429 h · u4 u12)
    have u14 := yes (c427 h · a1)
    have u15 := yes (c428 h u14 u13 ·)
    have u16 := (c603 h u11 u0 ·)
    have u17 := (c331 h · a0)
    have u18 := yes (c340 h a2 a4 a0 ·)
    have u19 := yes (c335 h a0 u17 ·)
    have u20 := (c334 h · u18)
    have u21 := (c42 h · u19)
    have u22 := yes (c601 h u19 ·)
    have u23 := yes (c130 h · u20)
    have u24 := (c602 h a2 u16 u22 ·)
    have u25 := yes (c135 h a2 · u23)
    have u26 := (c600 h · u24)
    have u27 := yes (c453 h · a1 a3 u26)
    have u28 := yes (c127 h · a1 a3 u26 u21)
    have u29 := yes (c454 h u15 · u27)
    have u30 := yes (c131 h u15 · u28)
    have u31 := yes (c466 h u29 u6 u5 ·)
    exact c141 h u31 u7 u30 u25

theorem c772 : ¬ E m 0 1 3 → ¬ E m 2 3 4 → False :=
  by
    intro a0 a1
    have u0 := yes (c759 h ·)
    have u1 := (c756 h ·)
    have u2 := (c757 h ·)
    have u3 := yes (c749 h ·)
    have u4 := (c730 h ·)
    have u5 := (c758 h ·)
    have u6 := (c762 h ·)
    have u7 := (c764 h ·)
    have u8 := yes (c761 h ·)
    have u9 := (c742 h ·)
    have u10 := yes (c348 h · u0 a1)
    have u11 := (c473 h · a0 u1)
    have u12 := yes (c768 h · a0 a1)
    have u13 := (c62 h · u12)
    have u14 := (c476 h u11 · u13 u2)
    have u15 := yes (c480 h u14 u3 · u4)
    have u16 := (c78 h · u15)
    have u17 := (c90 h u15 ·)
    have u18 := (c429 h · u5 u16)
    have u19 := (c347 h · u6 a1 u17)
    have u20 := (c770 h · u19 u12 u10)
    have u21 := yes (c427 h · u20)
    have u22 := yes (c428 h u21 u18 ·)
    have u23 := yes (c771 h · u20 u12 a0 u10)
    have u24 := (c333 h · u23)
    have u25 := (c338 h u12 u19 u23 ·)
    have u26 := (c332 h · u25)
    have u27 := yes (c336 h u25 ·)
    have u28 := yes (c294 h · u26 u24)
    have u29 := (c37 h · u27)
    have u30 := (c43 h · u27)
    have u31 := (c606 h u27 ·)
    have u32 := yes (c299 h u12 · u28)
    have u33 := yes (c293 h · u20 a0 u29 u30)
    have u34 := (c612 h u12 · u7 u31)
    have u35 := yes (c295 h u22 · u33)
    have u36 := yes (c621 h u34 u8 · a1)
    exact c302 h u36 u9 u35 u32

theorem c773 : ¬ E m 2 3 4 → False :=
  by
    intro a0
    have u0 := (c748 h ·)
    have u1 := yes (c761 h ·)
    have u2 := (c732 h ·)
    have u3 := (c764 h ·)
    have u4 := (c730 h ·)
    have u5 := yes (c755 h ·)
    have u6 := (c467 h · u0 a0)
    have u7 := yes (c772 h · a0)
    have u8 := (c2 h u7 ·)
    have u9 := (c23 h u7 ·)
    have u10 := (c24 h u7 ·)
    have u11 := yes (c172 h u7 ·)
    have u12 := yes (c221 h u7 ·)
    have u13 := yes (c432 h u7 ·)
    have u14 := yes (c452 h u7 ·)
    have u15 := yes (c489 h u7 ·)
    have u16 := yes (c542 h u7 ·)
    have u17 := yes (c589 h u7 ·)
    have u18 := yes (c410 h · u9 u10)
    have u19 := yes (c460 h u14 u6 ·)
    have u20 := yes (c494 h u19 · u15)
    have u21 := yes (c593 h u19 · u17)
    have u22 := yes (c414 h u19 · u18)
    have u23 := yes (c179 h u19 · u11)
    have u24 := yes (c232 h u19 · u12)
    have u25 := (c707 h · u21 u20)
    have u26 := yes (c239 h u24 · u25)
    have u27 := yes (c242 h u26 ·)
    have u28 := (c188 h u27 ·)
    have u29 := (c445 h u27 ·)
    have u30 := (c546 h u27 ·)
    have u31 := (c184 h · u28 u23)
    have u32 := yes (c621 h · u1 u31 a0)
    have u33 := yes (c709 h u25 u22 u10 u2 u19 u3 · a0 u31)
    have u34 := yes (c612 h u19 u32 u3 ·)
    have u35 := (c87 h · u33)
    have u36 := (c90 h · u33)
    have u37 := (c442 h u33 u29 ·)
    have u38 := (c545 h u33 u30 ·)
    have u39 := (c606 h · u34)
    have u40 := yes (c658 h · u5 u35 u36 u4)
    have u41 := (c438 h u19 u37 u13 ·)
    have u42 := (c544 h u19 u38 u16 ·)
    have u43 := yes (c656 h u19 u40 ·)
    have u44 := (c433 h · u41)
    have u45 := (c436 h · u41)
    have u46 := yes (c653 h u43 · u8 u44 u9)
    have u47 := yes (c543 h u42 u39 · u45)
    exact c35 h u46 u47

theorem c774 : E m 2 0 3 → False :=
  by
    intro a0
    have u0 := yes (c773 h ·)
    exact c86 h a0 u0

theorem c775 : E m 2 1 3 → False :=
  by
    intro a0
    have u0 := yes (c773 h ·)
    exact c89 h a0 u0

theorem c776 : E m 2 3 5 → False :=
  by
    intro a0
    have u0 := yes (c773 h ·)
    exact c99 h u0 a0

theorem c777 : E m 2 2 4 → False :=
  by
    intro a0
    have u0 := yes (c773 h ·)
    exact c100 h a0 u0

theorem c778 : E m 2 4 5 → False :=
  by
    intro a0
    have u0 := yes (c773 h ·)
    exact c101 h u0 a0

theorem c779 : ¬ W m 478 2 3 → False :=
  by
    intro a0
    have u0 := yes (c773 h ·)
    have u1 := yes (c752 h ·)
    exact c537 h u0 u1 a0

theorem c780 : ¬ W m 478 2 4 → False :=
  by
    intro a0
    have u0 := yes (c773 h ·)
    have u1 := yes (c752 h ·)
    exact c538 h u0 u1 a0

theorem c781 : ¬ W m 471 2 4 → False :=
  by
    intro a0
    have u0 := yes (c773 h ·)
    have u1 := yes (c745 h ·)
    exact c383 h u0 u1 a0

theorem c782 : ¬ W m 468 2 4 → False :=
  by
    intro a0
    have u0 := yes (c773 h ·)
    have u1 := yes (c761 h ·)
    have u2 := (c765 h ·)
    exact c619 h u0 u1 u2 a0

theorem c783 : ¬ W m 499 2 3 → False :=
  by
    intro a0
    have u0 := (c774 h ·)
    have u1 := (c730 h ·)
    have u2 := (c775 h ·)
    have u3 := yes (c750 h ·)
    exact c518 h a0 u3 u0 u2 u1

theorem c784 : ¬ W m 502 2 3 → False :=
  by
    intro a0
    have u0 := (c775 h ·)
    have u1 := (c730 h ·)
    have u2 := yes (c749 h ·)
    exact c480 h a0 u2 u0 u1

theorem c785 : W m 482 2 2 → False :=
  by
    intro a0
    have u0 := (c777 h ·)
    have u1 := (c747 h ·)
    have u2 := (c730 h ·)
    exact c466 h a0 u1 u2 u0

theorem c786 : E m 1 3 4 → E m 0 1 3 → False :=
  by
    intro a0 a1
    have u0 := yes (c773 h ·)
    have u1 := yes (c221 h a1 ·)
    have u2 := yes (c172 h a1 ·)
    have u3 := yes (c179 h a0 · u2)
    have u4 := yes (c232 h a0 · u1)
    have u5 := yes (c186 h u0 · u3)
    have u6 := yes (c237 h u0 · u4)
    have u7 := (c188 h · u5)
    exact c242 h u6 u7

theorem c787 : ¬ E m 3 4 5 → E m 0 1 3 → False :=
  by
    intro a0 a1
    have u0 := (c778 h ·)
    have u1 := yes (c782 h ·)
    have u2 := yes (c773 h ·)
    have u3 := (c741 h ·)
    have u4 := (c786 h · a1)
    have u5 := yes (c266 h a1 ·)
    have u6 := yes (c221 h a1 ·)
    have u7 := yes (c152 h · a0)
    have u8 := (c242 h · a0)
    have u9 := (c286 h · a0)
    have u10 := yes (c151 h · u7 u0)
    have u11 := (c236 h u2 u8 ·)
    have u12 := (c285 h · u9 u0)
    have u13 := yes (c233 h u6 u11 u4 ·)
    have u14 := (c76 h u13 ·)
    have u15 := yes (c150 h · u10 u14)
    have u16 := (c284 h · u12 u14)
    have u17 := (c149 h · u15)
    have u18 := yes (c283 h u16 ·)
    have u19 := yes (c273 h · u17)
    have u20 := yes (c272 h u18 ·)
    have u21 := (c606 h u18 ·)
    have u22 := yes (c277 h u13 · u5 u19)
    have u23 := yes (c617 h u21 u1 · u4)
    have u24 := (c280 h u2 u3 u22 ·)
    exact c276 h u23 u24 u20

theorem c788 : E m 1 3 5 → E m 0 1 3 → False :=
  by
    intro a0 a1
    have u0 := yes (c773 h ·)
    have u1 := yes (c779 h ·)
    have u2 := yes (c787 h · a1)
    have u3 := (c558 h u2 ·)
    have u4 := (c557 h u0 u3 ·)
    have u5 := (c444 h u2 ·)
    have u6 := (c441 h u0 u5 ·)
    have u7 := yes (c554 h a1 ·)
    have u8 := yes (c432 h a1 ·)
    have u9 := (c24 h a1 ·)
    have u10 := (c3 h a1 ·)
    have u11 := yes (c534 h a0 u1 ·)
    have u12 := (c439 h a0 u6 u8 ·)
    have u13 := (c556 h a0 u4 u7 ·)
    have u14 := (c435 h · u12)
    have u15 := (c555 h · u13)
    exact c532 h u11 u10 u15 u9 u14

theorem c789 : E m 0 1 3 → False :=
  by
    intro a0
    have u0 := yes (c773 h ·)
    have u1 := (c23 h a0 ·)
    have u2 := (c24 h a0 ·)
    have u3 := (c25 h a0 ·)
    have u4 := (c26 h a0 ·)
    have u5 := (c27 h a0 ·)
    have u6 := yes (c172 h a0 ·)
    have u7 := yes (c589 h a0 ·)
    have u8 := yes (c190 h · u1 u2 u3 u4 u5)
    have u9 := (c786 h · a0)
    have u10 := yes (c787 h · a0)
    have u11 := (c188 h u10 ·)
    have u12 := (c194 h u10 ·)
    have u13 := (c598 h u10 ·)
    have u14 := (c185 h u0 u11 ·)
    have u15 := (c193 h u0 u12 ·)
    have u16 := (c595 h u0 u13 ·)
    have u17 := (c788 h · a0)
    have u18 := yes (c594 h u7 u16 u9 u17 ·)
    have u19 := (c180 h u18 u14 u6 ·)
    have u20 := (c191 h u18 u15 u8 ·)
    have u21 := yes (c174 h u19 ·)
    exact c189 h u21 u20

theorem c790 : W m 450 1 3 → False :=
  by
    intro a0
    have u0 := (c789 h ·)
    have u1 := (c756 h ·)
    exact c226 h a0 u0 u1

theorem c791 : W m 502 1 3 → False :=
  by
    intro a0
    have u0 := (c789 h ·)
    have u1 := (c756 h ·)
    exact c473 h a0 u0 u1

theorem c792 : ¬ E m 1 1 3 → False :=
  by
    intro a0
    have u0 := (c791 h ·)
    have u1 := (c757 h ·)
    have u2 := yes (c784 h ·)
    exact c476 h u0 u2 a0 u1

theorem c793 : E m 1 1 4 → False :=
  by
    intro a0
    have u0 := yes (c792 h ·)
    exact c46 h u0 a0

theorem c794 : E m 1 3 4 → False :=
  by
    intro a0
    have u0 := yes (c792 h ·)
    exact c62 h u0 a0

theorem c795 : E m 1 3 5 → False :=
  by
    intro a0
    have u0 := yes (c792 h ·)
    exact c63 h u0 a0

theorem c796 : W m 450 2 3 → False :=
  by
    intro a0
    have u0 := (c790 h ·)
    have u1 := (c789 h ·)
    have u2 := yes (c773 h ·)
    have u3 := yes (c792 h ·)
    have u4 := yes (c228 h u3 a0 · u0)
    have u5 := (c684 h u2 a0 ·)
    have u6 := yes (c236 h u2 · a0)
    have u7 := (c219 h · u4)
    have u8 := (c222 h · u4)
    have u9 := (c223 h · u4)
    have u10 := (c176 h u3 u5 ·)
    have u11 := yes (c242 h u6 ·)
    have u12 := (c173 h · u10)
    have u13 := (c598 h u11 ·)
    have u14 := yes (c590 h · u7 u1 u8 u9 u12)
    have u15 := (c595 h u2 u13 ·)
    exact c591 h u3 u15 u14

theorem c797 : W m 450 1 1 → False :=
  by
    intro a0
    have u0 := (c796 h ·)
    have u1 := yes (c792 h ·)
    exact c227 h u1 u0 a0

theorem c798 : ¬ W m 472 3 5 → False :=
  by
    intro a0
    have u0 := (c734 h ·)
    have u1 := (c350 h · a0)
    exact c353 h a0 u0 u1

theorem c799 : ¬ W m 472 2 5 → False :=
  by
    intro a0
    have u0 := yes (c798 h ·)
    have u1 := (c776 h ·)
    have u2 := (c778 h ·)
    exact c349 h a0 u0 u1 u2

theorem c800 : ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  by
    intro a0 a1
    have u0 := (c741 h ·)
    have u1 := yes (c773 h ·)
    have u2 := yes (c792 h ·)
    have u3 := (c789 h ·)
    have u4 := (c797 h ·)
    have u5 := (c757 h ·)
    have u6 := (c785 h ·)
    have u7 := yes (c782 h ·)
    have u8 := (c795 h ·)
    have u9 := yes (c799 h ·)
    have u10 := (c337 h · a0 a1)
    have u11 := yes (c344 h u10 u9 u8 ·)
    have u12 := (c74 h · u11)
    have u13 := yes (c613 h u11 u7 ·)
    have u14 := (c459 h · u6 u5 u12)
    have u15 := yes (c610 h u13 · a0 a1)
    have u16 := (c451 h · u14)
    have u17 := (c41 h · u15)
    have u18 := yes (c270 h u15 ·)
    have u19 := yes (c224 h u4 u16 u3 · u17)
    have u20 := yes (c267 h u19 ·)
    have u21 := yes (c268 h u19 ·)
    have u22 := yes (c274 h u2 · u20)
    have u23 := yes (c278 h u11 · u21 u18)
    exact c280 h u1 u0 u22 u23

theorem c801 : ¬ E m 0 4 5 → False :=
  by
    intro a0
    have u0 := (c756 h ·)
    have u1 := yes (c781 h ·)
    have u2 := yes (c783 h ·)
    have u3 := yes (c773 h ·)
    have u4 := (c739 h ·)
    have u5 := (c797 h ·)
    have u6 := (c789 h ·)
    have u7 := yes (c792 h ·)
    have u8 := yes (c130 h · a0)
    have u9 := yes (c800 h · a0)
    have u10 := (c42 h · u9)
    have u11 := (c374 h u9 ·)
    have u12 := (c719 h u9 · u0)
    have u13 := (c380 h · u1 u11)
    have u14 := yes (c512 h u7 u2 · u12)
    have u15 := yes (c139 h u8 · u13)
    have u16 := (c506 h · u14)
    have u17 := (c142 h u3 u4 · u15)
    have u18 := yes (c224 h u5 u16 u6 · u10)
    have u19 := (c132 h u7 u17 ·)
    exact c124 h u18 u19

theorem c802 : E m 0 1 4 → False :=
  by
    intro a0
    have u0 := yes (c801 h ·)
    exact c37 h a0 u0

theorem c803 : E m 0 3 4 → False :=
  by
    intro a0
    have u0 := yes (c801 h ·)
    exact c39 h a0 u0

theorem c804 : E m 0 1 5 → False :=
  by
    intro a0
    have u0 := yes (c801 h ·)
    exact c43 h a0 u0

theorem c805 : E m 0 3 5 → False :=
  by
    intro a0
    have u0 := yes (c801 h ·)
    exact c44 h a0 u0

theorem c806 : W m 478 1 4 → False :=
  by
    intro a0
    have u0 := yes (c801 h ·)
    exact c531 h u0 a0

theorem c807 : ¬ E m 0 1 2 → False :=
  by
    intro a0
    have u0 := (c802 h ·)
    have u1 := (c804 h ·)
    have u2 := (c789 h ·)
    have u3 := (c797 h ·)
    exact c224 h u3 a0 u2 u0 u1

theorem c808 : ¬ W m 458 1 3 → False :=
  by
    intro a0
    have u0 := (c803 h ·)
    have u1 := (c805 h ·)
    exact c294 h a0 u0 u1

theorem c809 : ¬ E m 1 2 4 → False :=
  by
    intro a0
    have u0 := (c806 h ·)
    have u1 := yes (c780 h ·)
    have u2 := (c794 h ·)
    have u3 := (c793 h ·)
    exact c535 h u0 u1 u3 a0 u2

theorem c810 : ¬ W m 458 1 2 → False :=
  by
    intro a0
    have u0 := yes (c807 h ·)
    exact c291 h u0 a0

theorem c811 : ¬ W m 458 2 3 → False :=
  by
    intro a0
    have u0 := yes (c808 h ·)
    have u1 := yes (c792 h ·)
    exact c296 h u1 a0 u0

theorem c812 : ¬ W m 458 2 4 → False :=
  by
    intro a0
    have u0 := yes (c809 h ·)
    have u1 := yes (c810 h ·)
    exact c298 h u0 a0 u1

theorem c813 : False :=
  by
    have u0 := yes (c811 h ·)
    have u1 := yes (c812 h ·)
    have u2 := (c743 h ·)
    have u3 := yes (c773 h ·)
    exact c303 h u3 u2 u0 u1

end DepthNineCase20

theorem Bounds.d9_prefix_20 : Bounds.d9_prefix_20.Statement := fun _ => DepthNineCase20.c813
