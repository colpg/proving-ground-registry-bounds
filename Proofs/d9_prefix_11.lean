import Bounds.DepthNineStatements
open NinePrefix
namespace DepthNineCase11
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

private theorem finalYes {m : Layers} (h : (CompletesAt 11) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 11 x = r) (hi : i < 9) (one : outputOne x i) : W m r 4 i := by
  subst r
  exact (h x hx i hi).mpr one

private theorem finalNo {m : Layers} (h : (CompletesAt 11) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 11 x = r) (hi : i < 9) (zero : ¬ outputOne x i) : ¬ W m r 4 i := by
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
private theorem f0 (h : (CompletesAt 11) m) : ¬ W m 498 4 2 :=
  finalNo h (x := 159) (by decide) (by decide) (by decide) (by decide)

private theorem f1 (h : (CompletesAt 11) m) : W m 498 4 3 :=
  finalYes h (x := 159) (by decide) (by decide) (by decide) (by decide)

private theorem f2 (h : (CompletesAt 11) m) : W m 493 4 2 :=
  finalYes h (x := 367) (by decide) (by decide) (by decide) (by decide)

private theorem f3 (h : (CompletesAt 11) m) : W m 489 4 3 :=
  finalYes h (x := 303) (by decide) (by decide) (by decide) (by decide)

private theorem f4 (h : (CompletesAt 11) m) : ¬ W m 489 4 2 :=
  finalNo h (x := 303) (by decide) (by decide) (by decide) (by decide)

private theorem f5 (h : (CompletesAt 11) m) : ¬ W m 506 4 1 :=
  finalNo h (x := 191) (by decide) (by decide) (by decide) (by decide)

private theorem f6 (h : (CompletesAt 11) m) : ¬ W m 468 4 3 :=
  finalNo h (x := 87) (by decide) (by decide) (by decide) (by decide)

private theorem f7 (h : (CompletesAt 11) m) : ¬ W m 244 4 3 :=
  finalNo h (x := 94) (by decide) (by decide) (by decide) (by decide)

private theorem f8 (h : (CompletesAt 11) m) : ¬ W m 228 4 4 :=
  finalNo h (x := 78) (by decide) (by decide) (by decide) (by decide)

private theorem f9 (h : (CompletesAt 11) m) : ¬ W m 210 4 3 :=
  finalNo h (x := 150) (by decide) (by decide) (by decide) (by decide)

private theorem f10 (h : (CompletesAt 11) m) : ¬ W m 210 4 4 :=
  finalNo h (x := 150) (by decide) (by decide) (by decide) (by decide)

private theorem f11 (h : (CompletesAt 11) m) : ¬ W m 507 4 0 :=
  finalNo h (x := 447) (by decide) (by decide) (by decide) (by decide)

private theorem f12 (h : (CompletesAt 11) m) : W m 507 4 1 :=
  finalYes h (x := 447) (by decide) (by decide) (by decide) (by decide)

private theorem f13 (h : (CompletesAt 11) m) : ¬ W m 457 4 3 :=
  finalNo h (x := 299) (by decide) (by decide) (by decide) (by decide)

private theorem f14 (h : (CompletesAt 11) m) : ¬ W m 465 4 3 :=
  finalNo h (x := 279) (by decide) (by decide) (by decide) (by decide)

private theorem f15 (h : (CompletesAt 11) m) : W m 485 4 3 :=
  finalYes h (x := 335) (by decide) (by decide) (by decide) (by decide)

private theorem f16 (h : (CompletesAt 11) m) : ¬ W m 485 4 2 :=
  finalNo h (x := 335) (by decide) (by decide) (by decide) (by decide)

private theorem f17 (h : (CompletesAt 11) m) : W m 499 4 2 :=
  finalYes h (x := 415) (by decide) (by decide) (by decide) (by decide)

private theorem f18 (h : (CompletesAt 11) m) : ¬ W m 242 4 3 :=
  finalNo h (x := 158) (by decide) (by decide) (by decide) (by decide)

private theorem f19 (h : (CompletesAt 11) m) : ¬ W m 337 4 4 :=
  finalNo h (x := 277) (by decide) (by decide) (by decide) (by decide)

private theorem f20 (h : (CompletesAt 11) m) : ¬ W m 273 4 5 :=
  finalNo h (x := 273) (by decide) (by decide) (by decide) (by decide)

private theorem f21 (h : (CompletesAt 11) m) : ¬ W m 353 4 3 :=
  finalNo h (x := 269) (by decide) (by decide) (by decide) (by decide)

private theorem f22 (h : (CompletesAt 11) m) : ¬ W m 353 4 4 :=
  finalNo h (x := 269) (by decide) (by decide) (by decide) (by decide)

private theorem f23 (h : (CompletesAt 11) m) : ¬ W m 497 4 2 :=
  finalNo h (x := 287) (by decide) (by decide) (by decide) (by decide)

private theorem f24 (h : (CompletesAt 11) m) : ¬ W m 474 4 2 :=
  finalNo h (x := 187) (by decide) (by decide) (by decide) (by decide)

private theorem f25 (h : (CompletesAt 11) m) : ¬ W m 385 4 4 :=
  finalNo h (x := 259) (by decide) (by decide) (by decide) (by decide)

private theorem f26 (h : (CompletesAt 11) m) : ¬ W m 385 4 5 :=
  finalNo h (x := 259) (by decide) (by decide) (by decide) (by decide)

private theorem f27 (h : (CompletesAt 11) m) : ¬ W m 481 4 3 :=
  finalNo h (x := 271) (by decide) (by decide) (by decide) (by decide)

private theorem f28 (h : (CompletesAt 11) m) : ¬ W m 246 4 2 :=
  finalNo h (x := 222) (by decide) (by decide) (by decide) (by decide)

private theorem f29 (h : (CompletesAt 11) m) : ¬ W m 500 4 2 :=
  finalNo h (x := 95) (by decide) (by decide) (by decide) (by decide)

private theorem f30 (h : (CompletesAt 11) m) : ¬ W m 505 4 1 :=
  finalNo h (x := 319) (by decide) (by decide) (by decide) (by decide)

private theorem f31 (h : (CompletesAt 11) m) : W m 505 4 2 :=
  finalYes h (x := 319) (by decide) (by decide) (by decide) (by decide)

private theorem f32 (h : (CompletesAt 11) m) : W m 503 4 1 :=
  finalYes h (x := 479) (by decide) (by decide) (by decide) (by decide)

private theorem f33 (h : (CompletesAt 11) m) : ¬ W m 369 4 3 :=
  finalNo h (x := 285) (by decide) (by decide) (by decide) (by decide)

private theorem f34 (h : (CompletesAt 11) m) : ¬ W m 403 4 2 :=
  finalNo h (x := 403) (by decide) (by decide) (by decide) (by decide)

private theorem f35 (h : (CompletesAt 11) m) : ¬ W m 403 4 3 :=
  finalNo h (x := 403) (by decide) (by decide) (by decide) (by decide)

private theorem f36 (h : (CompletesAt 11) m) : ¬ W m 146 4 5 :=
  finalNo h (x := 146) (by decide) (by decide) (by decide) (by decide)

private theorem f37 (h : (CompletesAt 11) m) : ¬ W m 509 4 0 :=
  finalNo h (x := 383) (by decide) (by decide) (by decide) (by decide)

private theorem f38 (h : (CompletesAt 11) m) : ¬ W m 214 4 2 :=
  finalNo h (x := 214) (by decide) (by decide) (by decide) (by decide)

private theorem f39 (h : (CompletesAt 11) m) : ¬ W m 473 4 2 :=
  finalNo h (x := 315) (by decide) (by decide) (by decide) (by decide)

private theorem f40 (h : (CompletesAt 11) m) : W m 473 4 3 :=
  finalYes h (x := 315) (by decide) (by decide) (by decide) (by decide)

private theorem f41 (h : (CompletesAt 11) m) : ¬ W m 329 4 3 :=
  finalNo h (x := 297) (by decide) (by decide) (by decide) (by decide)

private theorem f42 (h : (CompletesAt 11) m) : ¬ W m 329 4 4 :=
  finalNo h (x := 297) (by decide) (by decide) (by decide) (by decide)

private theorem f43 (h : (CompletesAt 11) m) : ¬ W m 452 4 4 :=
  finalNo h (x := 71) (by decide) (by decide) (by decide) (by decide)

private theorem f44 (h : (CompletesAt 11) m) : ¬ W m 453 4 3 :=
  finalNo h (x := 327) (by decide) (by decide) (by decide) (by decide)

private theorem f45 (h : (CompletesAt 11) m) : ¬ W m 502 4 1 :=
  finalNo h (x := 223) (by decide) (by decide) (by decide) (by decide)

private theorem f46 (h : (CompletesAt 11) m) : W m 502 4 2 :=
  finalYes h (x := 223) (by decide) (by decide) (by decide) (by decide)

private theorem f47 (h : (CompletesAt 11) m) : ¬ W m 484 4 3 :=
  finalNo h (x := 79) (by decide) (by decide) (by decide) (by decide)

private theorem f48 (h : (CompletesAt 11) m) : W m 484 4 4 :=
  finalYes h (x := 79) (by decide) (by decide) (by decide) (by decide)

private theorem f49 (h : (CompletesAt 11) m) : ¬ W m 488 4 3 :=
  finalNo h (x := 47) (by decide) (by decide) (by decide) (by decide)

private theorem f50 (h : (CompletesAt 11) m) : ¬ W m 469 4 2 :=
  finalNo h (x := 343) (by decide) (by decide) (by decide) (by decide)

private theorem f51 (h : (CompletesAt 11) m) : W m 501 4 2 :=
  finalYes h (x := 351) (by decide) (by decide) (by decide) (by decide)

private theorem f52 (h : (CompletesAt 11) m) : ¬ W m 470 4 2 :=
  finalNo h (x := 215) (by decide) (by decide) (by decide) (by decide)

private theorem f53 (h : (CompletesAt 11) m) : ¬ W m 492 4 2 :=
  finalNo h (x := 111) (by decide) (by decide) (by decide) (by decide)

private theorem f54 (h : (CompletesAt 11) m) : W m 492 4 3 :=
  finalYes h (x := 111) (by decide) (by decide) (by decide) (by decide)

private theorem f55 (h : (CompletesAt 11) m) : W m 472 4 5 :=
  finalYes h (x := 59) (by decide) (by decide) (by decide) (by decide)

private theorem f56 (h : (CompletesAt 11) m) : ¬ W m 377 4 2 :=
  finalNo h (x := 317) (by decide) (by decide) (by decide) (by decide)

private theorem f57 (h : (CompletesAt 11) m) : ¬ W m 212 4 4 :=
  finalNo h (x := 86) (by decide) (by decide) (by decide) (by decide)

private theorem b0 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 3) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b1 {t : Nat} (lim : 1 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a1 : ¬ E m t 1 2) : False := by
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b2 {t : Nat} (lim : 1 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b3 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 3) (a3 : ¬ E m t 2 3) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b4 {t : Nat} (lim : 0 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a0 : ¬ E m t 0 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h0 : m.partner t 4 ≠ 0 := fun v => a0 ((show E m t 4 0 from (edge m (by decide : 4 < 9)).mpr v))
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b5 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 4) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) (a3 : ¬ E m t 0 3) (a4 : ¬ E m t 0 4) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  have h3 : m.partner t 0 ≠ 3 := fun v => a3 ((edge m (by decide : 0 < 9)).mpr v)
  have h4 : m.partner t 0 ≠ 4 := fun v => a4 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b6 {t : Nat} (lim : 0 ≤ m.partner t 1 ∧ m.partner t 1 < 1) (a0 : ¬ E m t 0 1) : False := by
  have h0 : m.partner t 1 ≠ 0 := fun v => a0 ((show E m t 1 0 from (edge m (by decide : 1 < 9)).mpr v))
  omega

private theorem b7 {t : Nat} (lim : 0 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a0 : ¬ E m t 0 2) (a1 : ¬ E m t 1 2) : False := by
  have h0 : m.partner t 2 ≠ 0 := fun v => a0 ((show E m t 2 0 from (edge m (by decide : 2 < 9)).mpr v))
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b8 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 4) (a4 : ¬ E m t 3 4) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b9 {t : Nat} (lim : 0 ≤ m.partner t 0 ∧ m.partner t 0 < 0) : False := by
  omega

private theorem b10 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 4) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b11 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 4) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b12 {t : Nat} (lim : 0 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a0 : ¬ E m t 0 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h0 : m.partner t 3 ≠ 0 := fun v => a0 ((show E m t 3 0 from (edge m (by decide : 3 < 9)).mpr v))
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b13 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 2) (a2 : ¬ E m t 1 2) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b14 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 5) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b15 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 5) (a5 : ¬ E m t 4 5) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b16 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 8) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) (a6 : ¬ E m t 2 6) (a7 : ¬ E m t 2 7) (a8 : ¬ E m t 2 8) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  have h6 : m.partner t 2 ≠ 6 := fun v => a6 ((edge m (by decide : 2 < 9)).mpr v)
  have h7 : m.partner t 2 ≠ 7 := fun v => a7 ((edge m (by decide : 2 < 9)).mpr v)
  have h8 : m.partner t 2 ≠ 8 := fun v => a8 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b17 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 8) (a6 : ¬ E m t 5 6) (a7 : ¬ E m t 5 7) (a8 : ¬ E m t 5 8) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  have h7 : m.partner t 5 ≠ 7 := fun v => a7 ((edge m (by decide : 5 < 9)).mpr v)
  have h8 : m.partner t 5 ≠ 8 := fun v => a8 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b18 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 8) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) (a7 : ¬ E m t 3 7) (a8 : ¬ E m t 3 8) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  have h7 : m.partner t 3 ≠ 7 := fun v => a7 ((edge m (by decide : 3 < 9)).mpr v)
  have h8 : m.partner t 3 ≠ 8 := fun v => a8 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b19 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 8) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) (a5 : ¬ E m t 1 5) (a6 : ¬ E m t 1 6) (a7 : ¬ E m t 1 7) (a8 : ¬ E m t 1 8) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  have h5 : m.partner t 1 ≠ 5 := fun v => a5 ((edge m (by decide : 1 < 9)).mpr v)
  have h6 : m.partner t 1 ≠ 6 := fun v => a6 ((edge m (by decide : 1 < 9)).mpr v)
  have h7 : m.partner t 1 ≠ 7 := fun v => a7 ((edge m (by decide : 1 < 9)).mpr v)
  have h8 : m.partner t 1 ≠ 8 := fun v => a8 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b20 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 2) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b21 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 2) : False := by
  omega

private theorem b22 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 5) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b23 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 5) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) (a3 : ¬ E m t 0 3) (a4 : ¬ E m t 0 4) (a5 : ¬ E m t 0 5) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  have h3 : m.partner t 0 ≠ 3 := fun v => a3 ((edge m (by decide : 0 < 9)).mpr v)
  have h4 : m.partner t 0 ≠ 4 := fun v => a4 ((edge m (by decide : 0 < 9)).mpr v)
  have h5 : m.partner t 0 ≠ 5 := fun v => a5 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b24 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 7) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) (a7 : ¬ E m t 3 7) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  have h7 : m.partner t 3 ≠ 7 := fun v => a7 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b25 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 3) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) (a3 : ¬ E m t 0 3) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  have h3 : m.partner t 0 ≠ 3 := fun v => a3 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b26 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 5) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) (a5 : ¬ E m t 1 5) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  have h5 : m.partner t 1 ≠ 5 := fun v => a5 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b27 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 6) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) (a3 : ¬ E m t 0 3) (a4 : ¬ E m t 0 4) (a5 : ¬ E m t 0 5) (a6 : ¬ E m t 0 6) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  have h3 : m.partner t 0 ≠ 3 := fun v => a3 ((edge m (by decide : 0 < 9)).mpr v)
  have h4 : m.partner t 0 ≠ 4 := fun v => a4 ((edge m (by decide : 0 < 9)).mpr v)
  have h5 : m.partner t 0 ≠ 5 := fun v => a5 ((edge m (by decide : 0 < 9)).mpr v)
  have h6 : m.partner t 0 ≠ 6 := fun v => a6 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b28 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 6) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) (a5 : ¬ E m t 1 5) (a6 : ¬ E m t 1 6) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  have h5 : m.partner t 1 ≠ 5 := fun v => a5 ((edge m (by decide : 1 < 9)).mpr v)
  have h6 : m.partner t 1 ≠ 6 := fun v => a6 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b29 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 1) (a1 : ¬ E m t 0 1) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b30 {t : Nat} (lim : 0 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a0 : ¬ E m t 0 5) (a1 : ¬ E m t 1 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h0 : m.partner t 5 ≠ 0 := fun v => a0 ((show E m t 5 0 from (edge m (by decide : 5 < 9)).mpr v))
  have h1 : m.partner t 5 ≠ 1 := fun v => a1 ((show E m t 5 1 from (edge m (by decide : 5 < 9)).mpr v))
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b31 {t : Nat} (lim : 2 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b32 {t : Nat} (lim : 2 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a2 : ¬ E m t 2 3) : False := by
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b33 {t : Nat} (lim : 3 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

variable (h : (CompletesAt 11) m)
include h

theorem c0 : E m 0 0 1 → E m 0 0 2 → False :=
  fun a0 a1 => X 0 1 2 0 lt09 (by decide) a0 a1

theorem c1 : E m 0 0 1 → E m 0 0 3 → False :=
  fun a0 a1 => X 0 1 3 0 lt09 (by decide) a0 a1

theorem c2 : E m 0 0 1 → E m 0 0 4 → False :=
  fun a0 a1 => X 0 1 4 0 lt09 (by decide) a0 a1

theorem c3 : E m 0 0 2 → E m 0 0 3 → False :=
  fun a0 a1 => X 0 2 3 0 lt09 (by decide) a0 a1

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

theorem c14 : E m 0 1 2 → E m 0 1 5 → False :=
  fun a0 a1 => X 1 2 5 0 lt19 (by decide) a0 a1

theorem c15 : E m 0 0 2 → E m 0 1 2 → False :=
  fun a0 a1 => X 2 0 1 0 lt29 (by decide) a0 a1

theorem c16 : E m 0 0 2 → E m 0 2 3 → False :=
  fun a0 a1 => X 2 0 3 0 lt29 (by decide) a0 a1

theorem c17 : E m 0 0 2 → E m 0 2 4 → False :=
  fun a0 a1 => X 2 0 4 0 lt29 (by decide) a0 a1

theorem c18 : E m 0 0 2 → E m 0 2 5 → False :=
  fun a0 a1 => X 2 0 5 0 lt29 (by decide) a0 a1

theorem c19 : E m 0 1 2 → E m 0 2 3 → False :=
  fun a0 a1 => X 2 1 3 0 lt29 (by decide) a0 a1

theorem c20 : E m 0 1 2 → E m 0 2 4 → False :=
  fun a0 a1 => X 2 1 4 0 lt29 (by decide) a0 a1

theorem c21 : E m 0 1 2 → E m 0 2 5 → False :=
  fun a0 a1 => X 2 1 5 0 lt29 (by decide) a0 a1

theorem c22 : E m 0 1 2 → E m 0 2 6 → False :=
  fun a0 a1 => X 2 1 6 0 lt29 (by decide) a0 a1

theorem c23 : E m 0 1 2 → E m 0 2 7 → False :=
  fun a0 a1 => X 2 1 7 0 lt29 (by decide) a0 a1

theorem c24 : E m 0 1 2 → E m 0 2 8 → False :=
  fun a0 a1 => X 2 1 8 0 lt29 (by decide) a0 a1

theorem c25 : E m 0 2 3 → E m 0 2 4 → False :=
  fun a0 a1 => X 2 3 4 0 lt29 (by decide) a0 a1

theorem c26 : E m 0 0 3 → E m 0 1 3 → False :=
  fun a0 a1 => X 3 0 1 0 lt39 (by decide) a0 a1

theorem c27 : E m 0 0 3 → E m 0 2 3 → False :=
  fun a0 a1 => X 3 0 2 0 lt39 (by decide) a0 a1

theorem c28 : E m 0 0 3 → E m 0 3 4 → False :=
  fun a0 a1 => X 3 0 4 0 lt39 (by decide) a0 a1

theorem c29 : E m 0 1 3 → E m 0 2 3 → False :=
  fun a0 a1 => X 3 1 2 0 lt39 (by decide) a0 a1

theorem c30 : E m 0 2 3 → E m 0 3 4 → False :=
  fun a0 a1 => X 3 2 4 0 lt39 (by decide) a0 a1

theorem c31 : E m 0 0 4 → E m 0 2 4 → False :=
  fun a0 a1 => X 4 0 2 0 lt49 (by decide) a0 a1

theorem c32 : E m 0 0 4 → E m 0 3 4 → False :=
  fun a0 a1 => X 4 0 3 0 lt49 (by decide) a0 a1

theorem c33 : E m 0 1 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 1 5 0 lt49 (by decide) a0 a1

theorem c34 : E m 0 2 4 → E m 0 3 4 → False :=
  fun a0 a1 => X 4 2 3 0 lt49 (by decide) a0 a1

theorem c35 : E m 0 2 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 2 5 0 lt49 (by decide) a0 a1

theorem c36 : E m 0 3 4 → E m 0 4 5 → False :=
  fun a0 a1 => X 4 3 5 0 lt49 (by decide) a0 a1

theorem c37 : E m 0 0 5 → E m 0 5 8 → False :=
  fun a0 a1 => X 5 0 8 0 lt59 (by decide) a0 a1

theorem c38 : E m 0 1 5 → E m 0 4 5 → False :=
  fun a0 a1 => X 5 1 4 0 lt59 (by decide) a0 a1

theorem c39 : E m 0 2 5 → E m 0 4 5 → False :=
  fun a0 a1 => X 5 2 4 0 lt59 (by decide) a0 a1

theorem c40 : E m 0 3 5 → E m 0 4 5 → False :=
  fun a0 a1 => X 5 3 4 0 lt59 (by decide) a0 a1

theorem c41 : E m 1 0 1 → E m 1 0 2 → False :=
  fun a0 a1 => X 0 1 2 1 lt09 (by decide) a0 a1

theorem c42 : E m 1 0 1 → E m 1 0 3 → False :=
  fun a0 a1 => X 0 1 3 1 lt09 (by decide) a0 a1

theorem c43 : E m 1 0 1 → E m 1 1 2 → False :=
  fun a0 a1 => X 1 0 2 1 lt19 (by decide) a0 a1

theorem c44 : E m 1 0 1 → E m 1 1 3 → False :=
  fun a0 a1 => X 1 0 3 1 lt19 (by decide) a0 a1

theorem c45 : E m 1 0 1 → E m 1 1 4 → False :=
  fun a0 a1 => X 1 0 4 1 lt19 (by decide) a0 a1

theorem c46 : E m 1 0 1 → E m 1 1 5 → False :=
  fun a0 a1 => X 1 0 5 1 lt19 (by decide) a0 a1

theorem c47 : E m 1 1 2 → E m 1 1 3 → False :=
  fun a0 a1 => X 1 2 3 1 lt19 (by decide) a0 a1

theorem c48 : E m 1 1 2 → E m 1 1 4 → False :=
  fun a0 a1 => X 1 2 4 1 lt19 (by decide) a0 a1

theorem c49 : E m 1 0 2 → E m 1 1 2 → False :=
  fun a0 a1 => X 2 0 1 1 lt29 (by decide) a0 a1

theorem c50 : E m 1 0 2 → E m 1 2 3 → False :=
  fun a0 a1 => X 2 0 3 1 lt29 (by decide) a0 a1

theorem c51 : E m 1 0 2 → E m 1 2 4 → False :=
  fun a0 a1 => X 2 0 4 1 lt29 (by decide) a0 a1

theorem c52 : E m 1 0 2 → E m 1 2 5 → False :=
  fun a0 a1 => X 2 0 5 1 lt29 (by decide) a0 a1

theorem c53 : E m 1 0 2 → E m 1 2 6 → False :=
  fun a0 a1 => X 2 0 6 1 lt29 (by decide) a0 a1

theorem c54 : E m 1 0 2 → E m 1 2 7 → False :=
  fun a0 a1 => X 2 0 7 1 lt29 (by decide) a0 a1

theorem c55 : E m 1 0 2 → E m 1 2 8 → False :=
  fun a0 a1 => X 2 0 8 1 lt29 (by decide) a0 a1

theorem c56 : E m 1 1 2 → E m 1 2 3 → False :=
  fun a0 a1 => X 2 1 3 1 lt29 (by decide) a0 a1

theorem c57 : E m 1 1 2 → E m 1 2 4 → False :=
  fun a0 a1 => X 2 1 4 1 lt29 (by decide) a0 a1

theorem c58 : E m 1 1 2 → E m 1 2 5 → False :=
  fun a0 a1 => X 2 1 5 1 lt29 (by decide) a0 a1

theorem c59 : E m 1 1 2 → E m 1 2 6 → False :=
  fun a0 a1 => X 2 1 6 1 lt29 (by decide) a0 a1

theorem c60 : E m 1 1 2 → E m 1 2 7 → False :=
  fun a0 a1 => X 2 1 7 1 lt29 (by decide) a0 a1

theorem c61 : E m 1 1 2 → E m 1 2 8 → False :=
  fun a0 a1 => X 2 1 8 1 lt29 (by decide) a0 a1

theorem c62 : E m 1 2 3 → E m 1 2 4 → False :=
  fun a0 a1 => X 2 3 4 1 lt29 (by decide) a0 a1

theorem c63 : E m 1 0 3 → E m 1 1 3 → False :=
  fun a0 a1 => X 3 0 1 1 lt39 (by decide) a0 a1

theorem c64 : E m 1 0 3 → E m 1 2 3 → False :=
  fun a0 a1 => X 3 0 2 1 lt39 (by decide) a0 a1

theorem c65 : E m 1 0 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 0 4 1 lt39 (by decide) a0 a1

theorem c66 : E m 1 1 3 → E m 1 2 3 → False :=
  fun a0 a1 => X 3 1 2 1 lt39 (by decide) a0 a1

theorem c67 : E m 1 1 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 1 4 1 lt39 (by decide) a0 a1

theorem c68 : E m 1 2 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 2 4 1 lt39 (by decide) a0 a1

theorem c69 : E m 1 0 4 → E m 1 1 4 → False :=
  fun a0 a1 => X 4 0 1 1 lt49 (by decide) a0 a1

theorem c70 : E m 1 1 4 → E m 1 2 4 → False :=
  fun a0 a1 => X 4 1 2 1 lt49 (by decide) a0 a1

theorem c71 : E m 1 2 4 → E m 1 3 4 → False :=
  fun a0 a1 => X 4 2 3 1 lt49 (by decide) a0 a1

theorem c72 : E m 1 1 5 → E m 1 2 5 → False :=
  fun a0 a1 => X 5 1 2 1 lt59 (by decide) a0 a1

theorem c73 : E m 1 1 5 → E m 1 3 5 → False :=
  fun a0 a1 => X 5 1 3 1 lt59 (by decide) a0 a1

theorem c74 : E m 1 2 5 → E m 1 3 5 → False :=
  fun a0 a1 => X 5 2 3 1 lt59 (by decide) a0 a1

theorem c75 : E m 1 2 5 → E m 1 4 5 → False :=
  fun a0 a1 => X 5 2 4 1 lt59 (by decide) a0 a1

theorem c76 : E m 2 0 2 → E m 2 0 4 → False :=
  fun a0 a1 => X 0 2 4 2 lt09 (by decide) a0 a1

theorem c77 : E m 2 0 1 → E m 2 1 2 → False :=
  fun a0 a1 => X 1 0 2 2 lt19 (by decide) a0 a1

theorem c78 : E m 2 0 1 → E m 2 1 3 → False :=
  fun a0 a1 => X 1 0 3 2 lt19 (by decide) a0 a1

theorem c79 : E m 2 0 1 → E m 2 1 4 → False :=
  fun a0 a1 => X 1 0 4 2 lt19 (by decide) a0 a1

theorem c80 : E m 2 0 1 → E m 2 1 5 → False :=
  fun a0 a1 => X 1 0 5 2 lt19 (by decide) a0 a1

theorem c81 : E m 2 0 1 → E m 2 1 6 → False :=
  fun a0 a1 => X 1 0 6 2 lt19 (by decide) a0 a1

theorem c82 : E m 2 0 1 → E m 2 1 7 → False :=
  fun a0 a1 => X 1 0 7 2 lt19 (by decide) a0 a1

theorem c83 : E m 2 0 1 → E m 2 1 8 → False :=
  fun a0 a1 => X 1 0 8 2 lt19 (by decide) a0 a1

theorem c84 : E m 2 1 2 → E m 2 1 3 → False :=
  fun a0 a1 => X 1 2 3 2 lt19 (by decide) a0 a1

theorem c85 : E m 2 1 3 → E m 2 1 4 → False :=
  fun a0 a1 => X 1 3 4 2 lt19 (by decide) a0 a1

theorem c86 : E m 2 0 2 → E m 2 1 2 → False :=
  fun a0 a1 => X 2 0 1 2 lt29 (by decide) a0 a1

theorem c87 : E m 2 0 2 → E m 2 2 3 → False :=
  fun a0 a1 => X 2 0 3 2 lt29 (by decide) a0 a1

theorem c88 : E m 2 0 2 → E m 2 2 4 → False :=
  fun a0 a1 => X 2 0 4 2 lt29 (by decide) a0 a1

theorem c89 : E m 2 0 2 → E m 2 2 5 → False :=
  fun a0 a1 => X 2 0 5 2 lt29 (by decide) a0 a1

theorem c90 : E m 2 0 2 → E m 2 2 6 → False :=
  fun a0 a1 => X 2 0 6 2 lt29 (by decide) a0 a1

theorem c91 : E m 2 0 2 → E m 2 2 7 → False :=
  fun a0 a1 => X 2 0 7 2 lt29 (by decide) a0 a1

theorem c92 : E m 2 0 2 → E m 2 2 8 → False :=
  fun a0 a1 => X 2 0 8 2 lt29 (by decide) a0 a1

theorem c93 : E m 2 1 2 → E m 2 2 3 → False :=
  fun a0 a1 => X 2 1 3 2 lt29 (by decide) a0 a1

theorem c94 : E m 2 1 2 → E m 2 2 4 → False :=
  fun a0 a1 => X 2 1 4 2 lt29 (by decide) a0 a1

theorem c95 : E m 2 1 2 → E m 2 2 5 → False :=
  fun a0 a1 => X 2 1 5 2 lt29 (by decide) a0 a1

theorem c96 : E m 2 1 2 → E m 2 2 6 → False :=
  fun a0 a1 => X 2 1 6 2 lt29 (by decide) a0 a1

theorem c97 : E m 2 1 2 → E m 2 2 7 → False :=
  fun a0 a1 => X 2 1 7 2 lt29 (by decide) a0 a1

theorem c98 : E m 2 1 2 → E m 2 2 8 → False :=
  fun a0 a1 => X 2 1 8 2 lt29 (by decide) a0 a1

theorem c99 : E m 2 1 3 → E m 2 2 3 → False :=
  fun a0 a1 => X 3 1 2 2 lt39 (by decide) a0 a1

theorem c100 : E m 2 1 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 1 4 2 lt39 (by decide) a0 a1

theorem c101 : E m 2 1 3 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 1 5 2 lt39 (by decide) a0 a1

theorem c102 : E m 2 1 3 → E m 2 3 6 → False :=
  fun a0 a1 => X 3 1 6 2 lt39 (by decide) a0 a1

theorem c103 : E m 2 1 3 → E m 2 3 7 → False :=
  fun a0 a1 => X 3 1 7 2 lt39 (by decide) a0 a1

theorem c104 : E m 2 1 3 → E m 2 3 8 → False :=
  fun a0 a1 => X 3 1 8 2 lt39 (by decide) a0 a1

theorem c105 : E m 2 2 3 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 2 5 2 lt39 (by decide) a0 a1

theorem c106 : E m 2 1 4 → E m 2 2 4 → False :=
  fun a0 a1 => X 4 1 2 2 lt49 (by decide) a0 a1

theorem c107 : E m 3 0 1 → E m 3 0 2 → False :=
  fun a0 a1 => X 0 1 2 3 lt09 (by decide) a0 a1

theorem c108 : E m 3 0 1 → E m 3 0 3 → False :=
  fun a0 a1 => X 0 1 3 3 lt09 (by decide) a0 a1

theorem c109 : E m 3 0 1 → E m 3 1 2 → False :=
  fun a0 a1 => X 1 0 2 3 lt19 (by decide) a0 a1

theorem c110 : E m 3 0 1 → E m 3 1 3 → False :=
  fun a0 a1 => X 1 0 3 3 lt19 (by decide) a0 a1

theorem c111 : E m 3 1 2 → E m 3 1 3 → False :=
  fun a0 a1 => X 1 2 3 3 lt19 (by decide) a0 a1

theorem c112 : E m 3 0 2 → E m 3 1 2 → False :=
  fun a0 a1 => X 2 0 1 3 lt29 (by decide) a0 a1

theorem c113 : E m 3 0 2 → E m 3 2 3 → False :=
  fun a0 a1 => X 2 0 3 3 lt29 (by decide) a0 a1

theorem c114 : E m 3 1 2 → E m 3 2 3 → False :=
  fun a0 a1 => X 2 1 3 3 lt29 (by decide) a0 a1

theorem c115 : E m 3 1 2 → E m 3 2 4 → False :=
  fun a0 a1 => X 2 1 4 3 lt29 (by decide) a0 a1

theorem c116 : E m 3 3 4 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 4 5 3 lt39 (by decide) a0 a1

theorem c117 : E m 3 3 4 → E m 3 4 5 → False :=
  fun a0 a1 => X 4 3 5 3 lt49 (by decide) a0 a1

theorem c118 : E m 0 1 2 → W m 498 1 1 → False :=
  fun a0 a1 => G1 498 0 1 2 lt12 lt29 a0 a1 bitZero

theorem c119 : E m 0 1 2 → ¬ W m 498 1 2 → False :=
  fun a0 a1 => G3 498 0 1 2 lt12 lt29 a0 a1 rfl

theorem c120 : E m 0 1 3 → W m 498 1 1 → False :=
  fun a0 a1 => G1 498 0 1 3 lt13 lt39 a0 a1 bitZero

theorem c121 : E m 0 2 3 → W m 498 1 2 → False :=
  fun a0 a1 => G0 498 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c122 : E m 0 2 3 → W m 498 1 3 → False :=
  fun a0 a1 => G5 498 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c123 : ¬ W m 498 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → False :=
  fun a0 a1 a2 => b0 (t := 0) (drops (r := 498) (i := 1) (b := 3) (by decide) (by decide) rfl a0) a1 a2

theorem c124 : W m 498 1 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b1 (t := 0) (rises (r := 498) (i := 2) (b := 1) (by decide) (by decide) bitZero a0) a1

theorem c125 : W m 498 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b2 (t := 0) (rises (r := 498) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c126 : E m 1 1 2 → ¬ W m 498 2 2 → W m 498 1 1 → False :=
  fun a0 a1 a2 => G3 498 1 1 2 lt12 lt29 a0 a1 a2

theorem c127 : E m 1 2 3 → W m 498 2 2 → ¬ W m 498 1 2 → False :=
  fun a0 a1 a2 => G0 498 1 2 3 lt23 lt39 a0 a1 a2

theorem c128 : E m 1 2 3 → W m 498 2 2 → ¬ W m 498 1 3 → False :=
  fun a0 a1 a2 => G1 498 1 2 3 lt23 lt39 a0 a1 a2

theorem c129 : E m 1 2 3 → W m 498 2 3 → ¬ W m 498 1 2 → ¬ W m 498 1 3 → False :=
  fun a0 a1 a2 a3 => G5 498 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c130 : W m 498 1 1 → ¬ W m 498 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → False :=
  fun a0 a1 a2 a3 => b0 (t := 1) (drops (r := 498) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c131 : W m 498 1 2 → ¬ W m 498 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b3 (t := 1) (drops (r := 498) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c132 : ¬ W m 498 1 2 → W m 498 2 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b1 (t := 1) (rises (r := 498) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c133 : ¬ W m 498 1 3 → W m 498 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b2 (t := 1) (rises (r := 498) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c134 : E m 2 1 2 → ¬ W m 498 3 2 → W m 498 2 1 → False :=
  fun a0 a1 a2 => G3 498 2 1 2 lt12 lt29 a0 a1 a2

theorem c135 : E m 2 2 3 → W m 498 3 3 → ¬ W m 498 2 2 → ¬ W m 498 2 3 → False :=
  fun a0 a1 a2 a3 => G5 498 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c136 : W m 498 2 1 → ¬ W m 498 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → False :=
  fun a0 a1 a2 a3 => b0 (t := 2) (drops (r := 498) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c137 : W m 498 2 2 → ¬ W m 498 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b3 (t := 2) (drops (r := 498) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c138 : ¬ W m 498 2 3 → W m 498 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b2 (t := 2) (rises (r := 498) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c139 : E m 3 1 2 → W m 498 3 1 → False :=
  fun a0 a1 => G3 498 3 1 2 lt12 lt29 a0 (f0 h) a1

theorem c140 : W m 498 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b3 (t := 3) (drops (r := 498) (i := 2) (b := 3) (by decide) (by decide) a0 (f0 h)) a1

theorem c141 : ¬ W m 498 3 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 => b2 (t := 3) (rises (r := 498) (i := 3) (b := 1) (by decide) (by decide) a0 (f1 h)) a1 a2

theorem c142 : E m 0 0 1 → W m 493 1 0 → False :=
  fun a0 a1 => G1 493 0 0 1 lt01 lt19 a0 a1 bitZero

theorem c143 : W m 493 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 0) (rises (r := 493) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c144 : E m 1 0 4 → W m 493 2 4 → ¬ W m 493 1 0 → ¬ W m 493 1 4 → False :=
  fun a0 a1 a2 a3 => G5 493 1 0 4 lt04 lt49 a0 a1 a2 a3

theorem c145 : ¬ W m 493 1 4 → W m 493 2 4 → ¬ E m 1 0 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b4 (t := 1) (rises (r := 493) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c146 : E m 2 2 4 → W m 493 3 2 → ¬ W m 493 2 4 → False :=
  fun a0 a1 a2 => G1 493 2 2 4 lt24 lt49 a0 a1 a2

theorem c147 : E m 3 2 3 → ¬ W m 493 3 2 → False :=
  fun a0 a1 => G0 493 3 2 3 lt23 lt39 a0 (f2 h) a1

theorem c148 : E m 0 0 1 → W m 489 1 0 → False :=
  fun a0 a1 => G1 489 0 0 1 lt01 lt19 a0 a1 bitZero

theorem c149 : E m 0 0 1 → ¬ W m 489 1 1 → False :=
  fun a0 a1 => G3 489 0 0 1 lt01 lt19 a0 a1 rfl

theorem c150 : E m 0 0 2 → ¬ W m 489 1 2 → False :=
  fun a0 a1 => G3 489 0 0 2 lt02 lt29 a0 a1 rfl

theorem c151 : E m 0 0 3 → ¬ W m 489 1 0 → False :=
  fun a0 a1 => G2 489 0 0 3 lt03 lt39 a0 a1 rfl rfl

theorem c152 : E m 0 0 3 → ¬ W m 489 1 3 → False :=
  fun a0 a1 => G3 489 0 0 3 lt03 lt39 a0 a1 rfl

theorem c153 : E m 0 1 2 → W m 489 1 2 → False :=
  fun a0 a1 => G5 489 0 1 2 lt12 lt29 a0 a1 bitZero bitZero

theorem c154 : E m 0 1 3 → ¬ W m 489 1 3 → False :=
  fun a0 a1 => G4 489 0 1 3 lt13 lt39 a0 a1 rfl

theorem c155 : E m 0 2 3 → ¬ W m 489 1 3 → False :=
  fun a0 a1 => G4 489 0 2 3 lt23 lt39 a0 a1 rfl

theorem c156 : ¬ W m 489 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → False :=
  fun a0 a1 a2 a3 a4 => b5 (t := 0) (drops (r := 489) (i := 0) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c157 : W m 489 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b6 (t := 0) (rises (r := 489) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c158 : W m 489 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b7 (t := 0) (rises (r := 489) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c159 : ¬ W m 489 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b8 (t := 0) (drops (r := 489) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c160 : W m 489 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 0) (rises (r := 489) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c161 : E m 1 0 1 → W m 489 2 0 → ¬ W m 489 1 1 → False :=
  fun a0 a1 a2 => G1 489 1 0 1 lt01 lt19 a0 a1 a2

theorem c162 : E m 1 0 1 → ¬ W m 489 2 1 → W m 489 1 0 → False :=
  fun a0 a1 a2 => G3 489 1 0 1 lt01 lt19 a0 a1 a2

theorem c163 : E m 1 0 2 → ¬ W m 489 2 2 → W m 489 1 0 → False :=
  fun a0 a1 a2 => G3 489 1 0 2 lt02 lt29 a0 a1 a2

theorem c164 : E m 1 0 3 → ¬ W m 489 2 0 → W m 489 1 0 → W m 489 1 3 → False :=
  fun a0 a1 a2 a3 => G2 489 1 0 3 lt03 lt39 a0 a1 a2 a3

theorem c165 : E m 1 1 3 → ¬ W m 489 2 1 → W m 489 1 1 → W m 489 1 3 → False :=
  fun a0 a1 a2 a3 => G2 489 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c166 : E m 1 1 3 → ¬ W m 489 2 3 → W m 489 1 3 → False :=
  fun a0 a1 a2 => G4 489 1 1 3 lt13 lt39 a0 a1 a2

theorem c167 : E m 1 2 3 → ¬ W m 489 2 2 → W m 489 1 2 → W m 489 1 3 → False :=
  fun a0 a1 a2 a3 => G2 489 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c168 : E m 1 2 4 → W m 489 2 4 → ¬ W m 489 1 2 → ¬ W m 489 1 4 → False :=
  fun a0 a1 a2 a3 => G5 489 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c169 : E m 1 3 4 → W m 489 2 3 → ¬ W m 489 1 4 → False :=
  fun a0 a1 a2 => G1 489 1 3 4 lt34 lt49 a0 a1 a2

theorem c170 : W m 489 1 0 → ¬ W m 489 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → ¬ E m 1 0 3 → ¬ E m 1 0 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b5 (t := 1) (drops (r := 489) (i := 0) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c171 : ¬ W m 489 1 0 → W m 489 2 0 → False :=
  fun a0 a1 => b9 (t := 1) (rises (r := 489) (i := 0) (b := 0) (by decide) (by decide) a0 a1)

theorem c172 : W m 489 1 1 → ¬ W m 489 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 1) (drops (r := 489) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c173 : W m 489 1 2 → ¬ W m 489 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b11 (t := 1) (drops (r := 489) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c174 : ¬ W m 489 1 2 → W m 489 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b7 (t := 1) (rises (r := 489) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c175 : W m 489 1 3 → ¬ W m 489 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b8 (t := 1) (drops (r := 489) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c176 : E m 2 0 1 → ¬ W m 489 3 1 → W m 489 2 0 → False :=
  fun a0 a1 a2 => G3 489 2 0 1 lt01 lt19 a0 a1 a2

theorem c177 : E m 2 1 2 → ¬ W m 489 3 2 → W m 489 2 1 → False :=
  fun a0 a1 a2 => G3 489 2 1 2 lt12 lt29 a0 a1 a2

theorem c178 : E m 2 1 3 → ¬ W m 489 3 1 → W m 489 2 1 → W m 489 2 3 → False :=
  fun a0 a1 a2 a3 => G2 489 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c179 : E m 2 2 3 → ¬ W m 489 3 2 → W m 489 2 2 → W m 489 2 3 → False :=
  fun a0 a1 a2 a3 => G2 489 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c180 : E m 2 2 3 → W m 489 3 3 → ¬ W m 489 2 2 → ¬ W m 489 2 3 → False :=
  fun a0 a1 a2 a3 => G5 489 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c181 : E m 2 3 4 → W m 489 3 3 → ¬ W m 489 2 4 → False :=
  fun a0 a1 a2 => G1 489 2 3 4 lt34 lt49 a0 a1 a2

theorem c182 : ¬ W m 489 2 0 → W m 489 3 0 → False :=
  fun a0 a1 => b9 (t := 2) (rises (r := 489) (i := 0) (b := 0) (by decide) (by decide) a0 a1)

theorem c183 : W m 489 2 1 → ¬ W m 489 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → ¬ E m 2 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 2) (drops (r := 489) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c184 : W m 489 2 2 → ¬ W m 489 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b11 (t := 2) (drops (r := 489) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c185 : ¬ W m 489 2 4 → W m 489 3 4 → ¬ E m 2 0 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b4 (t := 2) (rises (r := 489) (i := 4) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c186 : E m 3 0 3 → ¬ W m 489 3 0 → ¬ W m 489 3 3 → False :=
  fun a0 a1 a2 => G5 489 3 0 3 lt03 lt39 a0 (f3 h) a1 a2

theorem c187 : E m 3 1 2 → W m 489 3 1 → False :=
  fun a0 a1 => G3 489 3 1 2 lt12 lt29 a0 (f4 h) a1

theorem c188 : E m 3 1 2 → W m 489 3 2 → False :=
  fun a0 a1 => G4 489 3 1 2 lt12 lt29 a0 (f4 h) a1

theorem c189 : E m 3 3 4 → ¬ W m 489 3 4 → False :=
  fun a0 a1 => G1 489 3 3 4 lt34 lt49 a0 (f3 h) a1

theorem c190 : W m 489 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → False :=
  fun a0 a1 a2 => b11 (t := 3) (drops (r := 489) (i := 2) (b := 4) (by decide) (by decide) a0 (f4 h)) a1 a2

theorem c191 : ¬ W m 489 3 3 → ¬ E m 3 0 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 a3 => b12 (t := 3) (rises (r := 489) (i := 3) (b := 0) (by decide) (by decide) a0 (f3 h)) a1 a2 a3

theorem c192 : ¬ W m 506 1 1 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b13 (t := 0) (drops (r := 506) (i := 1) (b := 2) (by decide) (by decide) rfl a0) a1

theorem c193 : W m 506 1 1 → ¬ W m 506 2 1 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b13 (t := 1) (drops (r := 506) (i := 1) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c194 : W m 506 2 1 → ¬ W m 506 3 1 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b13 (t := 2) (drops (r := 506) (i := 1) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c195 : W m 506 3 1 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b13 (t := 3) (drops (r := 506) (i := 1) (b := 2) (by decide) (by decide) a0 (f5 h)) a1

theorem c196 : E m 0 2 4 → ¬ W m 468 1 2 → False :=
  fun a0 a1 => G2 468 0 2 4 lt24 lt49 a0 a1 rfl rfl

theorem c197 : ¬ W m 468 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → False :=
  fun a0 a1 a2 a3 => b14 (t := 0) (drops (r := 468) (i := 2) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c198 : ¬ W m 468 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b15 (t := 0) (drops (r := 468) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c199 : E m 1 2 4 → ¬ W m 468 2 2 → W m 468 1 2 → W m 468 1 4 → False :=
  fun a0 a1 a2 a3 => G2 468 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c200 : W m 468 1 2 → ¬ W m 468 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b14 (t := 1) (drops (r := 468) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c201 : E m 2 2 3 → ¬ W m 468 3 3 → W m 468 2 2 → False :=
  fun a0 a1 a2 => G3 468 2 2 3 lt23 lt39 a0 a1 a2

theorem c202 : W m 468 2 2 → ¬ W m 468 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b14 (t := 2) (drops (r := 468) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c203 : E m 3 2 3 → W m 468 3 2 → False :=
  fun a0 a1 => G3 468 3 2 3 lt23 lt39 a0 (f6 h) a1

theorem c204 : E m 3 2 3 → W m 468 3 3 → False :=
  fun a0 a1 => G4 468 3 2 3 lt23 lt39 a0 (f6 h) a1

theorem c205 : E m 0 2 4 → ¬ W m 244 1 2 → False :=
  fun a0 a1 => G2 244 0 2 4 lt24 lt49 a0 a1 rfl rfl

theorem c206 : E m 0 2 5 → ¬ W m 244 1 2 → False :=
  fun a0 a1 => G2 244 0 2 5 lt25 lt59 a0 a1 rfl rfl

theorem c207 : E m 0 4 5 → ¬ W m 244 1 4 → False :=
  fun a0 a1 => G2 244 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c208 : ¬ W m 244 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → ¬ E m 0 2 7 → ¬ E m 0 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b16 (t := 0) (drops (r := 244) (i := 2) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5 a6

theorem c209 : E m 1 2 4 → ¬ W m 244 2 2 → W m 244 1 2 → W m 244 1 4 → False :=
  fun a0 a1 a2 a3 => G2 244 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c210 : W m 244 1 2 → ¬ W m 244 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → ¬ E m 1 2 7 → ¬ E m 1 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b16 (t := 1) (drops (r := 244) (i := 2) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c211 : W m 244 2 2 → ¬ W m 244 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → ¬ E m 2 2 7 → ¬ E m 2 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b16 (t := 2) (drops (r := 244) (i := 2) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c212 : E m 3 2 3 → W m 244 3 2 → False :=
  fun a0 a1 => G3 244 3 2 3 lt23 lt39 a0 (f7 h) a1

theorem c213 : E m 0 2 3 → ¬ W m 228 1 3 → False :=
  fun a0 a1 => G3 228 0 2 3 lt23 lt39 a0 a1 rfl

theorem c214 : E m 0 2 5 → ¬ W m 228 1 2 → False :=
  fun a0 a1 => G2 228 0 2 5 lt25 lt59 a0 a1 rfl rfl

theorem c215 : E m 0 3 5 → ¬ W m 228 1 5 → False :=
  fun a0 a1 => G4 228 0 3 5 lt35 lt59 a0 a1 rfl

theorem c216 : E m 0 4 5 → ¬ W m 228 1 5 → False :=
  fun a0 a1 => G4 228 0 4 5 lt45 lt59 a0 a1 rfl

theorem c217 : E m 0 5 6 → ¬ W m 228 1 5 → False :=
  fun a0 a1 => G2 228 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c218 : E m 0 5 7 → ¬ W m 228 1 5 → False :=
  fun a0 a1 => G2 228 0 5 7 lt57 lt79 a0 a1 rfl rfl

theorem c219 : ¬ W m 228 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → ¬ E m 0 2 7 → ¬ E m 0 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b16 (t := 0) (drops (r := 228) (i := 2) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5 a6

theorem c220 : ¬ W m 228 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → ¬ E m 0 5 8 → False :=
  fun a0 a1 a2 a3 => b17 (t := 0) (drops (r := 228) (i := 5) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c221 : E m 1 2 3 → ¬ W m 228 2 3 → W m 228 1 2 → False :=
  fun a0 a1 a2 => G3 228 1 2 3 lt23 lt39 a0 a1 a2

theorem c222 : E m 1 2 3 → ¬ W m 228 2 3 → W m 228 1 3 → False :=
  fun a0 a1 a2 => G4 228 1 2 3 lt23 lt39 a0 a1 a2

theorem c223 : E m 1 2 5 → ¬ W m 228 2 2 → W m 228 1 2 → W m 228 1 5 → False :=
  fun a0 a1 a2 a3 => G2 228 1 2 5 lt25 lt59 a0 a1 a2 a3

theorem c224 : E m 2 2 3 → ¬ W m 228 3 3 → W m 228 2 2 → False :=
  fun a0 a1 a2 => G3 228 2 2 3 lt23 lt39 a0 a1 a2

theorem c225 : W m 228 2 3 → ¬ W m 228 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → ¬ E m 2 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b18 (t := 2) (drops (r := 228) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c226 : E m 3 3 4 → W m 228 3 3 → False :=
  fun a0 a1 => G3 228 3 3 4 lt34 lt49 a0 (f8 h) a1

theorem c227 : E m 0 1 6 → ¬ W m 210 1 1 → False :=
  fun a0 a1 => G2 210 0 1 6 lt16 lt69 a0 a1 rfl rfl

theorem c228 : ¬ W m 210 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 5 → ¬ E m 0 1 6 → ¬ E m 0 1 7 → ¬ E m 0 1 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b19 (t := 0) (drops (r := 210) (i := 1) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5 a6 a7

theorem c229 : E m 1 1 2 → ¬ W m 210 2 2 → W m 210 1 1 → False :=
  fun a0 a1 a2 => G3 210 1 1 2 lt12 lt29 a0 a1 a2

theorem c230 : E m 2 1 2 → ¬ W m 210 3 2 → W m 210 2 2 → False :=
  fun a0 a1 a2 => G4 210 2 1 2 lt12 lt29 a0 a1 a2

theorem c231 : E m 2 2 3 → ¬ W m 210 3 3 → W m 210 2 2 → False :=
  fun a0 a1 a2 => G3 210 2 2 3 lt23 lt39 a0 a1 a2

theorem c232 : W m 210 2 2 → ¬ W m 210 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → ¬ E m 2 2 7 → ¬ E m 2 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b16 (t := 2) (drops (r := 210) (i := 2) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c233 : E m 3 2 3 → W m 210 3 2 → False :=
  fun a0 a1 => G3 210 3 2 3 lt23 lt39 a0 (f9 h) a1

theorem c234 : E m 3 3 4 → W m 210 3 3 → False :=
  fun a0 a1 => G3 210 3 3 4 lt34 lt49 a0 (f10 h) a1

theorem c235 : E m 0 1 2 → W m 507 1 1 → False :=
  fun a0 a1 => G1 507 0 1 2 lt12 lt29 a0 a1 bitZero

theorem c236 : E m 0 1 2 → ¬ W m 507 1 2 → False :=
  fun a0 a1 => G3 507 0 1 2 lt12 lt29 a0 a1 rfl

theorem c237 : ¬ W m 507 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → False :=
  fun a0 a1 a2 => b20 (t := 0) (drops (r := 507) (i := 0) (b := 2) (by decide) (by decide) rfl a0) a1 a2

theorem c238 : ¬ W m 507 1 1 → ¬ E m 0 1 2 → False :=
  fun a0 a1 => b13 (t := 0) (drops (r := 507) (i := 1) (b := 2) (by decide) (by decide) rfl a0) a1

theorem c239 : W m 507 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b7 (t := 0) (rises (r := 507) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c240 : E m 1 0 1 → ¬ W m 507 2 0 → W m 507 1 0 → W m 507 1 1 → False :=
  fun a0 a1 a2 a3 => G2 507 1 0 1 lt01 lt19 a0 a1 a2 a3

theorem c241 : E m 1 1 2 → ¬ W m 507 2 2 → W m 507 1 1 → False :=
  fun a0 a1 a2 => G3 507 1 1 2 lt12 lt29 a0 a1 a2

theorem c242 : W m 507 1 0 → ¬ W m 507 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → False :=
  fun a0 a1 a2 a3 => b20 (t := 1) (drops (r := 507) (i := 0) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c243 : W m 507 1 1 → ¬ W m 507 2 1 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b13 (t := 1) (drops (r := 507) (i := 1) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c244 : ¬ W m 507 1 1 → W m 507 2 1 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b6 (t := 1) (rises (r := 507) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c245 : W m 507 1 2 → ¬ W m 507 2 2 → False :=
  fun a0 a1 => b21 (t := 1) (drops (r := 507) (i := 2) (b := 2) (by decide) (by decide) a0 a1)

theorem c246 : ¬ W m 507 1 2 → W m 507 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b7 (t := 1) (rises (r := 507) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c247 : E m 2 0 1 → ¬ W m 507 3 0 → W m 507 2 0 → W m 507 2 1 → False :=
  fun a0 a1 a2 a3 => G2 507 2 0 1 lt01 lt19 a0 a1 a2 a3

theorem c248 : W m 507 2 0 → ¬ W m 507 3 0 → ¬ E m 2 0 1 → ¬ E m 2 0 2 → False :=
  fun a0 a1 a2 a3 => b20 (t := 2) (drops (r := 507) (i := 0) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c249 : ¬ W m 507 2 1 → W m 507 3 1 → ¬ E m 2 0 1 → False :=
  fun a0 a1 a2 => b6 (t := 2) (rises (r := 507) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c250 : W m 507 2 2 → ¬ W m 507 3 2 → False :=
  fun a0 a1 => b21 (t := 2) (drops (r := 507) (i := 2) (b := 2) (by decide) (by decide) a0 a1)

theorem c251 : ¬ W m 507 2 2 → W m 507 3 2 → ¬ E m 2 0 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 a3 => b7 (t := 2) (rises (r := 507) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c252 : E m 3 0 2 → W m 507 3 0 → W m 507 3 2 → False :=
  fun a0 a1 a2 => G2 507 3 0 2 lt02 lt29 a0 (f11 h) a1 a2

theorem c253 : E m 3 1 2 → ¬ W m 507 3 1 → False :=
  fun a0 a1 => G0 507 3 1 2 lt12 lt29 a0 (f12 h) a1

theorem c254 : E m 3 1 2 → ¬ W m 507 3 2 → False :=
  fun a0 a1 => G1 507 3 1 2 lt12 lt29 a0 (f12 h) a1

theorem c255 : W m 507 3 0 → ¬ E m 3 0 1 → ¬ E m 3 0 2 → False :=
  fun a0 a1 a2 => b20 (t := 3) (drops (r := 507) (i := 0) (b := 2) (by decide) (by decide) a0 (f11 h)) a1 a2

theorem c256 : E m 0 0 1 → ¬ W m 457 1 1 → False :=
  fun a0 a1 => G3 457 0 0 1 lt01 lt19 a0 a1 rfl

theorem c257 : E m 0 0 2 → ¬ W m 457 1 2 → False :=
  fun a0 a1 => G3 457 0 0 2 lt02 lt29 a0 a1 rfl

theorem c258 : E m 0 0 3 → ¬ W m 457 1 0 → False :=
  fun a0 a1 => G2 457 0 0 3 lt03 lt39 a0 a1 rfl rfl

theorem c259 : E m 0 2 3 → ¬ W m 457 1 3 → False :=
  fun a0 a1 => G4 457 0 2 3 lt23 lt39 a0 a1 rfl

theorem c260 : E m 1 0 1 → ¬ W m 457 2 1 → W m 457 1 0 → False :=
  fun a0 a1 a2 => G3 457 1 0 1 lt01 lt19 a0 a1 a2

theorem c261 : E m 1 0 3 → ¬ W m 457 2 3 → W m 457 1 3 → False :=
  fun a0 a1 a2 => G4 457 1 0 3 lt03 lt39 a0 a1 a2

theorem c262 : E m 1 1 2 → ¬ W m 457 2 2 → W m 457 1 1 → False :=
  fun a0 a1 a2 => G3 457 1 1 2 lt12 lt29 a0 a1 a2

theorem c263 : E m 1 1 3 → ¬ W m 457 2 1 → W m 457 1 1 → W m 457 1 3 → False :=
  fun a0 a1 a2 a3 => G2 457 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c264 : W m 457 1 2 → ¬ W m 457 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b14 (t := 1) (drops (r := 457) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c265 : E m 2 1 2 → ¬ W m 457 3 2 → W m 457 2 1 → False :=
  fun a0 a1 a2 => G3 457 2 1 2 lt12 lt29 a0 a1 a2

theorem c266 : E m 2 2 3 → ¬ W m 457 3 3 → W m 457 2 2 → False :=
  fun a0 a1 a2 => G3 457 2 2 3 lt23 lt39 a0 a1 a2

theorem c267 : E m 2 2 3 → ¬ W m 457 3 3 → W m 457 2 3 → False :=
  fun a0 a1 a2 => G4 457 2 2 3 lt23 lt39 a0 a1 a2

theorem c268 : E m 3 2 3 → W m 457 3 2 → False :=
  fun a0 a1 => G3 457 3 2 3 lt23 lt39 a0 (f13 h) a1

theorem c269 : E m 3 2 3 → W m 457 3 3 → False :=
  fun a0 a1 => G4 457 3 2 3 lt23 lt39 a0 (f13 h) a1

theorem c270 : W m 457 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b22 (t := 3) (drops (r := 457) (i := 3) (b := 5) (by decide) (by decide) a0 (f13 h)) a1 a2

theorem c271 : E m 0 0 1 → ¬ W m 465 1 1 → False :=
  fun a0 a1 => G3 465 0 0 1 lt01 lt19 a0 a1 rfl

theorem c272 : E m 0 0 2 → ¬ W m 465 1 2 → False :=
  fun a0 a1 => G3 465 0 0 2 lt02 lt29 a0 a1 rfl

theorem c273 : E m 0 0 4 → ¬ W m 465 1 0 → False :=
  fun a0 a1 => G2 465 0 0 4 lt04 lt49 a0 a1 rfl rfl

theorem c274 : ¬ W m 465 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → ¬ E m 0 0 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b23 (t := 0) (drops (r := 465) (i := 0) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c275 : ¬ W m 465 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b15 (t := 0) (drops (r := 465) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c276 : E m 1 0 1 → ¬ W m 465 2 1 → W m 465 1 0 → False :=
  fun a0 a1 a2 => G3 465 1 0 1 lt01 lt19 a0 a1 a2

theorem c277 : E m 1 0 2 → ¬ W m 465 2 2 → W m 465 1 0 → False :=
  fun a0 a1 a2 => G3 465 1 0 2 lt02 lt29 a0 a1 a2

theorem c278 : E m 1 1 4 → ¬ W m 465 2 1 → W m 465 1 1 → W m 465 1 4 → False :=
  fun a0 a1 a2 a3 => G2 465 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c279 : E m 1 2 4 → ¬ W m 465 2 2 → W m 465 1 2 → W m 465 1 4 → False :=
  fun a0 a1 a2 a3 => G2 465 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c280 : E m 2 1 2 → ¬ W m 465 3 2 → W m 465 2 1 → False :=
  fun a0 a1 a2 => G3 465 2 1 2 lt12 lt29 a0 a1 a2

theorem c281 : E m 2 1 2 → ¬ W m 465 3 2 → W m 465 2 2 → False :=
  fun a0 a1 a2 => G4 465 2 1 2 lt12 lt29 a0 a1 a2

theorem c282 : E m 3 2 3 → W m 465 3 2 → False :=
  fun a0 a1 => G3 465 3 2 3 lt23 lt39 a0 (f14 h) a1

theorem c283 : E m 0 0 1 → W m 485 1 0 → False :=
  fun a0 a1 => G1 485 0 0 1 lt01 lt19 a0 a1 bitZero

theorem c284 : E m 0 0 2 → ¬ W m 485 1 0 → False :=
  fun a0 a1 => G2 485 0 0 2 lt02 lt29 a0 a1 rfl rfl

theorem c285 : E m 0 0 2 → ¬ W m 485 1 2 → False :=
  fun a0 a1 => G3 485 0 0 2 lt02 lt29 a0 a1 rfl

theorem c286 : E m 0 0 3 → W m 485 1 0 → False :=
  fun a0 a1 => G1 485 0 0 3 lt03 lt39 a0 a1 bitZero

theorem c287 : E m 0 0 3 → ¬ W m 485 1 3 → False :=
  fun a0 a1 => G3 485 0 0 3 lt03 lt39 a0 a1 rfl

theorem c288 : E m 0 0 4 → W m 485 1 0 → False :=
  fun a0 a1 => G1 485 0 0 4 lt04 lt49 a0 a1 bitZero

theorem c289 : E m 0 1 2 → ¬ W m 485 1 2 → False :=
  fun a0 a1 => G4 485 0 1 2 lt12 lt29 a0 a1 rfl

theorem c290 : E m 0 2 4 → W m 485 1 2 → False :=
  fun a0 a1 => G1 485 0 2 4 lt24 lt49 a0 a1 bitZero

theorem c291 : ¬ W m 485 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → False :=
  fun a0 a1 a2 a3 a4 => b5 (t := 0) (drops (r := 485) (i := 0) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c292 : W m 485 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b6 (t := 0) (rises (r := 485) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c293 : ¬ W m 485 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b11 (t := 0) (drops (r := 485) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c294 : W m 485 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b12 (t := 0) (rises (r := 485) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c295 : E m 1 0 1 → W m 485 2 0 → ¬ W m 485 1 1 → False :=
  fun a0 a1 a2 => G1 485 1 0 1 lt01 lt19 a0 a1 a2

theorem c296 : E m 1 0 1 → ¬ W m 485 2 1 → W m 485 1 0 → False :=
  fun a0 a1 a2 => G3 485 1 0 1 lt01 lt19 a0 a1 a2

theorem c297 : E m 1 0 1 → W m 485 2 1 → ¬ W m 485 1 0 → ¬ W m 485 1 1 → False :=
  fun a0 a1 a2 a3 => G5 485 1 0 1 lt01 lt19 a0 a1 a2 a3

theorem c298 : E m 1 0 2 → ¬ W m 485 2 0 → W m 485 1 0 → W m 485 1 2 → False :=
  fun a0 a1 a2 a3 => G2 485 1 0 2 lt02 lt29 a0 a1 a2 a3

theorem c299 : E m 1 0 3 → ¬ W m 485 2 3 → W m 485 1 0 → False :=
  fun a0 a1 a2 => G3 485 1 0 3 lt03 lt39 a0 a1 a2

theorem c300 : E m 1 1 2 → ¬ W m 485 2 2 → W m 485 1 2 → False :=
  fun a0 a1 a2 => G4 485 1 1 2 lt12 lt29 a0 a1 a2

theorem c301 : E m 1 2 3 → ¬ W m 485 2 2 → W m 485 1 2 → W m 485 1 3 → False :=
  fun a0 a1 a2 a3 => G2 485 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c302 : E m 1 2 3 → ¬ W m 485 2 3 → W m 485 1 2 → False :=
  fun a0 a1 a2 => G3 485 1 2 3 lt23 lt39 a0 a1 a2

theorem c303 : E m 1 2 3 → W m 485 2 3 → ¬ W m 485 1 2 → ¬ W m 485 1 3 → False :=
  fun a0 a1 a2 a3 => G5 485 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c304 : E m 1 2 4 → ¬ W m 485 2 4 → W m 485 1 2 → False :=
  fun a0 a1 a2 => G3 485 1 2 4 lt24 lt49 a0 a1 a2

theorem c305 : W m 485 1 0 → ¬ W m 485 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → ¬ E m 1 0 3 → ¬ E m 1 0 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b5 (t := 1) (drops (r := 485) (i := 0) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c306 : ¬ W m 485 1 0 → W m 485 2 0 → False :=
  fun a0 a1 => b9 (t := 1) (rises (r := 485) (i := 0) (b := 0) (by decide) (by decide) a0 a1)

theorem c307 : W m 485 1 2 → ¬ W m 485 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b11 (t := 1) (drops (r := 485) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c308 : E m 2 0 1 → ¬ W m 485 3 1 → W m 485 2 0 → False :=
  fun a0 a1 a2 => G3 485 2 0 1 lt01 lt19 a0 a1 a2

theorem c309 : E m 2 1 2 → ¬ W m 485 3 2 → W m 485 2 1 → False :=
  fun a0 a1 a2 => G3 485 2 1 2 lt12 lt29 a0 a1 a2

theorem c310 : E m 2 1 3 → ¬ W m 485 3 1 → W m 485 2 1 → W m 485 2 3 → False :=
  fun a0 a1 a2 a3 => G2 485 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c311 : E m 2 1 3 → W m 485 3 3 → ¬ W m 485 2 1 → ¬ W m 485 2 3 → False :=
  fun a0 a1 a2 a3 => G5 485 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c312 : E m 2 1 4 → ¬ W m 485 3 1 → W m 485 2 1 → W m 485 2 4 → False :=
  fun a0 a1 a2 a3 => G2 485 2 1 4 lt14 lt49 a0 a1 a2 a3

theorem c313 : E m 2 2 3 → ¬ W m 485 3 2 → W m 485 2 2 → W m 485 2 3 → False :=
  fun a0 a1 a2 a3 => G2 485 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c314 : ¬ W m 485 2 0 → W m 485 3 0 → False :=
  fun a0 a1 => b9 (t := 2) (rises (r := 485) (i := 0) (b := 0) (by decide) (by decide) a0 a1)

theorem c315 : W m 485 2 1 → ¬ W m 485 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → ¬ E m 2 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 2) (drops (r := 485) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c316 : W m 485 2 2 → ¬ W m 485 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b11 (t := 2) (drops (r := 485) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c317 : E m 3 0 3 → ¬ W m 485 3 0 → ¬ W m 485 3 3 → False :=
  fun a0 a1 a2 => G5 485 3 0 3 lt03 lt39 a0 (f15 h) a1 a2

theorem c318 : E m 3 1 2 → W m 485 3 1 → False :=
  fun a0 a1 => G3 485 3 1 2 lt12 lt29 a0 (f16 h) a1

theorem c319 : E m 3 1 2 → W m 485 3 2 → False :=
  fun a0 a1 => G4 485 3 1 2 lt12 lt29 a0 (f16 h) a1

theorem c320 : W m 485 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → False :=
  fun a0 a1 a2 => b11 (t := 3) (drops (r := 485) (i := 2) (b := 4) (by decide) (by decide) a0 (f16 h)) a1 a2

theorem c321 : ¬ W m 485 3 3 → ¬ E m 3 0 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 a3 => b12 (t := 3) (rises (r := 485) (i := 3) (b := 0) (by decide) (by decide) a0 (f15 h)) a1 a2 a3

theorem c322 : E m 0 2 3 → W m 499 1 3 → False :=
  fun a0 a1 => G5 499 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c323 : W m 499 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b7 (t := 0) (rises (r := 499) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c324 : W m 499 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b12 (t := 0) (rises (r := 499) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c325 : E m 1 1 2 → W m 499 2 1 → ¬ W m 499 1 2 → False :=
  fun a0 a1 a2 => G1 499 1 1 2 lt12 lt29 a0 a1 a2

theorem c326 : E m 1 1 3 → W m 499 2 1 → ¬ W m 499 1 3 → False :=
  fun a0 a1 a2 => G1 499 1 1 3 lt13 lt39 a0 a1 a2

theorem c327 : ¬ W m 499 1 2 → W m 499 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b7 (t := 1) (rises (r := 499) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c328 : ¬ W m 499 1 3 → W m 499 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b12 (t := 1) (rises (r := 499) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c329 : E m 2 1 2 → W m 499 3 2 → ¬ W m 499 2 1 → ¬ W m 499 2 2 → False :=
  fun a0 a1 a2 a3 => G5 499 2 1 2 lt12 lt29 a0 a1 a2 a3

theorem c330 : E m 2 1 3 → W m 499 3 3 → ¬ W m 499 2 1 → ¬ W m 499 2 3 → False :=
  fun a0 a1 a2 a3 => G5 499 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c331 : E m 3 2 3 → ¬ W m 499 3 2 → False :=
  fun a0 a1 => G0 499 3 2 3 lt23 lt39 a0 (f17 h) a1

theorem c332 : E m 3 2 3 → ¬ W m 499 3 3 → False :=
  fun a0 a1 => G1 499 3 2 3 lt23 lt39 a0 (f17 h) a1

theorem c333 : ¬ W m 499 3 2 → ¬ E m 3 0 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 a2 => b7 (t := 3) (rises (r := 499) (i := 2) (b := 0) (by decide) (by decide) a0 (f17 h)) a1 a2

theorem c334 : E m 0 1 5 → ¬ W m 242 1 1 → False :=
  fun a0 a1 => G2 242 0 1 5 lt15 lt59 a0 a1 rfl rfl

theorem c335 : E m 1 1 2 → ¬ W m 242 2 2 → W m 242 1 1 → False :=
  fun a0 a1 a2 => G3 242 1 1 2 lt12 lt29 a0 a1 a2

theorem c336 : W m 242 2 2 → ¬ W m 242 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → ¬ E m 2 2 7 → ¬ E m 2 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b16 (t := 2) (drops (r := 242) (i := 2) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c337 : E m 3 2 3 → W m 242 3 2 → False :=
  fun a0 a1 => G3 242 3 2 3 lt23 lt39 a0 (f18 h) a1

theorem c338 : E m 0 0 1 → ¬ W m 337 1 1 → False :=
  fun a0 a1 => G3 337 0 0 1 lt01 lt19 a0 a1 rfl

theorem c339 : E m 0 0 2 → ¬ W m 337 1 2 → False :=
  fun a0 a1 => G3 337 0 0 2 lt02 lt29 a0 a1 rfl

theorem c340 : E m 0 0 3 → ¬ W m 337 1 3 → False :=
  fun a0 a1 => G3 337 0 0 3 lt03 lt39 a0 a1 rfl

theorem c341 : E m 0 0 4 → ¬ W m 337 1 0 → False :=
  fun a0 a1 => G2 337 0 0 4 lt04 lt49 a0 a1 rfl rfl

theorem c342 : E m 0 0 6 → ¬ W m 337 1 0 → False :=
  fun a0 a1 => G2 337 0 0 6 lt06 lt69 a0 a1 rfl rfl

theorem c343 : E m 1 0 1 → ¬ W m 337 2 1 → W m 337 1 0 → False :=
  fun a0 a1 a2 => G3 337 1 0 1 lt01 lt19 a0 a1 a2

theorem c344 : E m 1 1 2 → ¬ W m 337 2 2 → W m 337 1 2 → False :=
  fun a0 a1 a2 => G4 337 1 1 2 lt12 lt29 a0 a1 a2

theorem c345 : E m 1 1 3 → ¬ W m 337 2 3 → W m 337 1 1 → False :=
  fun a0 a1 a2 => G3 337 1 1 3 lt13 lt39 a0 a1 a2

theorem c346 : E m 1 2 3 → ¬ W m 337 2 3 → W m 337 1 3 → False :=
  fun a0 a1 a2 => G4 337 1 2 3 lt23 lt39 a0 a1 a2

theorem c347 : E m 2 1 3 → ¬ W m 337 3 3 → W m 337 2 1 → False :=
  fun a0 a1 a2 => G3 337 2 1 3 lt13 lt39 a0 a1 a2

theorem c348 : E m 2 2 3 → ¬ W m 337 3 3 → W m 337 2 2 → False :=
  fun a0 a1 a2 => G3 337 2 2 3 lt23 lt39 a0 a1 a2

theorem c349 : E m 2 2 3 → ¬ W m 337 3 3 → W m 337 2 3 → False :=
  fun a0 a1 a2 => G4 337 2 2 3 lt23 lt39 a0 a1 a2

theorem c350 : W m 337 2 3 → ¬ W m 337 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b24 (t := 2) (drops (r := 337) (i := 3) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c351 : E m 3 3 4 → W m 337 3 3 → False :=
  fun a0 a1 => G3 337 3 3 4 lt34 lt49 a0 (f19 h) a1

theorem c352 : E m 0 0 1 → ¬ W m 273 1 1 → False :=
  fun a0 a1 => G3 273 0 0 1 lt01 lt19 a0 a1 rfl

theorem c353 : E m 1 1 2 → ¬ W m 273 2 2 → W m 273 1 1 → False :=
  fun a0 a1 a2 => G3 273 1 1 2 lt12 lt29 a0 a1 a2

theorem c354 : E m 2 2 3 → ¬ W m 273 3 3 → W m 273 2 2 → False :=
  fun a0 a1 a2 => G3 273 2 2 3 lt23 lt39 a0 a1 a2

theorem c355 : E m 3 3 5 → W m 273 3 3 → False :=
  fun a0 a1 => G3 273 3 3 5 lt35 lt59 a0 (f20 h) a1

theorem c356 : E m 0 0 5 → ¬ W m 353 1 0 → False :=
  fun a0 a1 => G2 353 0 0 5 lt05 lt59 a0 a1 rfl rfl

theorem c357 : E m 1 0 1 → ¬ W m 353 2 1 → W m 353 1 0 → False :=
  fun a0 a1 a2 => G3 353 1 0 1 lt01 lt19 a0 a1 a2

theorem c358 : E m 1 0 2 → ¬ W m 353 2 2 → W m 353 1 0 → False :=
  fun a0 a1 a2 => G3 353 1 0 2 lt02 lt29 a0 a1 a2

theorem c359 : E m 2 1 2 → ¬ W m 353 3 2 → W m 353 2 1 → False :=
  fun a0 a1 a2 => G3 353 2 1 2 lt12 lt29 a0 a1 a2

theorem c360 : E m 2 1 2 → ¬ W m 353 3 2 → W m 353 2 2 → False :=
  fun a0 a1 a2 => G4 353 2 1 2 lt12 lt29 a0 a1 a2

theorem c361 : E m 2 1 3 → ¬ W m 353 3 3 → W m 353 2 1 → False :=
  fun a0 a1 a2 => G3 353 2 1 3 lt13 lt39 a0 a1 a2

theorem c362 : E m 3 2 3 → W m 353 3 2 → False :=
  fun a0 a1 => G3 353 3 2 3 lt23 lt39 a0 (f21 h) a1

theorem c363 : E m 3 3 4 → W m 353 3 3 → False :=
  fun a0 a1 => G3 353 3 3 4 lt34 lt49 a0 (f22 h) a1

theorem c364 : E m 0 0 1 → ¬ W m 497 1 1 → False :=
  fun a0 a1 => G3 497 0 0 1 lt01 lt19 a0 a1 rfl

theorem c365 : E m 0 0 2 → W m 497 1 0 → False :=
  fun a0 a1 => G1 497 0 0 2 lt02 lt29 a0 a1 bitZero

theorem c366 : E m 0 0 2 → ¬ W m 497 1 2 → False :=
  fun a0 a1 => G3 497 0 0 2 lt02 lt29 a0 a1 rfl

theorem c367 : ¬ W m 497 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → False :=
  fun a0 a1 a2 a3 => b25 (t := 0) (drops (r := 497) (i := 0) (b := 3) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c368 : E m 1 0 1 → ¬ W m 497 2 1 → W m 497 1 0 → False :=
  fun a0 a1 a2 => G3 497 1 0 1 lt01 lt19 a0 a1 a2

theorem c369 : E m 1 0 2 → ¬ W m 497 2 2 → W m 497 1 0 → False :=
  fun a0 a1 a2 => G3 497 1 0 2 lt02 lt29 a0 a1 a2

theorem c370 : E m 1 1 2 → ¬ W m 497 2 2 → W m 497 1 1 → False :=
  fun a0 a1 a2 => G3 497 1 1 2 lt12 lt29 a0 a1 a2

theorem c371 : W m 497 1 0 → ¬ W m 497 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → ¬ E m 1 0 3 → False :=
  fun a0 a1 a2 a3 a4 => b25 (t := 1) (drops (r := 497) (i := 0) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c372 : ¬ W m 497 1 0 → W m 497 2 0 → False :=
  fun a0 a1 => b9 (t := 1) (rises (r := 497) (i := 0) (b := 0) (by decide) (by decide) a0 a1)

theorem c373 : W m 497 1 1 → ¬ W m 497 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → False :=
  fun a0 a1 a2 a3 => b0 (t := 1) (drops (r := 497) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c374 : W m 497 1 2 → ¬ W m 497 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b3 (t := 1) (drops (r := 497) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c375 : E m 2 0 1 → ¬ W m 497 3 1 → W m 497 2 0 → False :=
  fun a0 a1 a2 => G3 497 2 0 1 lt01 lt19 a0 a1 a2

theorem c376 : E m 2 1 2 → ¬ W m 497 3 2 → W m 497 2 1 → False :=
  fun a0 a1 a2 => G3 497 2 1 2 lt12 lt29 a0 a1 a2

theorem c377 : E m 2 1 2 → ¬ W m 497 3 2 → W m 497 2 2 → False :=
  fun a0 a1 a2 => G4 497 2 1 2 lt12 lt29 a0 a1 a2

theorem c378 : W m 497 2 1 → ¬ W m 497 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → False :=
  fun a0 a1 a2 a3 => b0 (t := 2) (drops (r := 497) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c379 : W m 497 2 2 → ¬ W m 497 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b3 (t := 2) (drops (r := 497) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c380 : E m 3 1 2 → W m 497 3 1 → False :=
  fun a0 a1 => G3 497 3 1 2 lt12 lt29 a0 (f23 h) a1

theorem c381 : W m 497 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b3 (t := 3) (drops (r := 497) (i := 2) (b := 3) (by decide) (by decide) a0 (f23 h)) a1

theorem c382 : E m 0 1 2 → ¬ W m 474 1 2 → False :=
  fun a0 a1 => G3 474 0 1 2 lt12 lt29 a0 a1 rfl

theorem c383 : E m 0 1 3 → ¬ W m 474 1 1 → False :=
  fun a0 a1 => G2 474 0 1 3 lt13 lt39 a0 a1 rfl rfl

theorem c384 : E m 0 1 3 → ¬ W m 474 1 3 → False :=
  fun a0 a1 => G3 474 0 1 3 lt13 lt39 a0 a1 rfl

theorem c385 : E m 0 1 4 → ¬ W m 474 1 1 → False :=
  fun a0 a1 => G2 474 0 1 4 lt14 lt49 a0 a1 rfl rfl

theorem c386 : E m 0 2 3 → ¬ W m 474 1 3 → False :=
  fun a0 a1 => G4 474 0 2 3 lt23 lt39 a0 a1 rfl

theorem c387 : E m 0 3 4 → ¬ W m 474 1 3 → False :=
  fun a0 a1 => G2 474 0 3 4 lt34 lt49 a0 a1 rfl rfl

theorem c388 : E m 0 4 5 → ¬ W m 474 1 5 → False :=
  fun a0 a1 => G3 474 0 4 5 lt45 lt59 a0 a1 rfl

theorem c389 : ¬ W m 474 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 5 → False :=
  fun a0 a1 a2 a3 a4 => b26 (t := 0) (drops (r := 474) (i := 1) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c390 : ¬ W m 474 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → False :=
  fun a0 a1 a2 => b22 (t := 0) (drops (r := 474) (i := 3) (b := 5) (by decide) (by decide) rfl a0) a1 a2

theorem c391 : ¬ W m 474 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b15 (t := 0) (drops (r := 474) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c392 : E m 1 1 3 → ¬ W m 474 2 1 → W m 474 1 1 → W m 474 1 3 → False :=
  fun a0 a1 a2 a3 => G2 474 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c393 : E m 1 1 4 → ¬ W m 474 2 1 → W m 474 1 1 → W m 474 1 4 → False :=
  fun a0 a1 a2 a3 => G2 474 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c394 : E m 1 1 5 → ¬ W m 474 2 1 → W m 474 1 1 → W m 474 1 5 → False :=
  fun a0 a1 a2 a3 => G2 474 1 1 5 lt15 lt59 a0 a1 a2 a3

theorem c395 : E m 1 2 3 → ¬ W m 474 2 3 → W m 474 1 3 → False :=
  fun a0 a1 a2 => G4 474 1 2 3 lt23 lt39 a0 a1 a2

theorem c396 : E m 1 2 4 → ¬ W m 474 2 2 → W m 474 1 2 → W m 474 1 4 → False :=
  fun a0 a1 a2 a3 => G2 474 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c397 : E m 1 3 4 → ¬ W m 474 2 4 → W m 474 1 3 → False :=
  fun a0 a1 a2 => G3 474 1 3 4 lt34 lt49 a0 a1 a2

theorem c398 : W m 474 1 1 → ¬ W m 474 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → ¬ E m 1 1 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b26 (t := 1) (drops (r := 474) (i := 1) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c399 : W m 474 1 3 → ¬ W m 474 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b22 (t := 1) (drops (r := 474) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c400 : E m 2 1 3 → ¬ W m 474 3 1 → W m 474 2 1 → W m 474 2 3 → False :=
  fun a0 a1 a2 a3 => G2 474 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c401 : E m 2 1 4 → ¬ W m 474 3 1 → W m 474 2 1 → W m 474 2 4 → False :=
  fun a0 a1 a2 a3 => G2 474 2 1 4 lt14 lt49 a0 a1 a2 a3

theorem c402 : E m 2 2 3 → ¬ W m 474 3 2 → W m 474 2 2 → W m 474 2 3 → False :=
  fun a0 a1 a2 a3 => G2 474 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c403 : W m 474 2 1 → ¬ W m 474 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → ¬ E m 2 1 4 → ¬ E m 2 1 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b26 (t := 2) (drops (r := 474) (i := 1) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c404 : E m 3 1 2 → W m 474 3 1 → False :=
  fun a0 a1 => G3 474 3 1 2 lt12 lt29 a0 (f24 h) a1

theorem c405 : E m 3 1 2 → W m 474 3 2 → False :=
  fun a0 a1 => G4 474 3 1 2 lt12 lt29 a0 (f24 h) a1

theorem c406 : E m 0 0 2 → ¬ W m 385 1 2 → False :=
  fun a0 a1 => G3 385 0 0 2 lt02 lt29 a0 a1 rfl

theorem c407 : ¬ W m 385 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → ¬ E m 0 0 5 → ¬ E m 0 0 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b27 (t := 0) (drops (r := 385) (i := 0) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5 a6

theorem c408 : E m 1 0 1 → ¬ W m 385 2 1 → W m 385 1 0 → False :=
  fun a0 a1 a2 => G3 385 1 0 1 lt01 lt19 a0 a1 a2

theorem c409 : E m 1 1 2 → ¬ W m 385 2 2 → W m 385 1 2 → False :=
  fun a0 a1 a2 => G4 385 1 1 2 lt12 lt29 a0 a1 a2

theorem c410 : E m 2 1 3 → ¬ W m 385 3 3 → W m 385 2 1 → False :=
  fun a0 a1 a2 => G3 385 2 1 3 lt13 lt39 a0 a1 a2

theorem c411 : E m 2 2 4 → ¬ W m 385 3 4 → W m 385 2 2 → False :=
  fun a0 a1 a2 => G3 385 2 2 4 lt24 lt49 a0 a1 a2

theorem c412 : E m 3 3 4 → W m 385 3 3 → False :=
  fun a0 a1 => G3 385 3 3 4 lt34 lt49 a0 (f25 h) a1

theorem c413 : E m 3 4 5 → W m 385 3 4 → False :=
  fun a0 a1 => G3 385 3 4 5 lt45 lt59 a0 (f26 h) a1

theorem c414 : E m 0 0 1 → ¬ W m 481 1 1 → False :=
  fun a0 a1 => G3 481 0 0 1 lt01 lt19 a0 a1 rfl

theorem c415 : E m 0 0 2 → ¬ W m 481 1 2 → False :=
  fun a0 a1 => G3 481 0 0 2 lt02 lt29 a0 a1 rfl

theorem c416 : E m 0 0 3 → ¬ W m 481 1 3 → False :=
  fun a0 a1 => G3 481 0 0 3 lt03 lt39 a0 a1 rfl

theorem c417 : ¬ W m 481 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → False :=
  fun a0 a1 a2 a3 a4 => b5 (t := 0) (drops (r := 481) (i := 0) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c418 : E m 1 0 1 → ¬ W m 481 2 1 → W m 481 1 0 → False :=
  fun a0 a1 a2 => G3 481 1 0 1 lt01 lt19 a0 a1 a2

theorem c419 : E m 1 1 2 → ¬ W m 481 2 2 → W m 481 1 1 → False :=
  fun a0 a1 a2 => G3 481 1 1 2 lt12 lt29 a0 a1 a2

theorem c420 : E m 1 1 2 → ¬ W m 481 2 2 → W m 481 1 2 → False :=
  fun a0 a1 a2 => G4 481 1 1 2 lt12 lt29 a0 a1 a2

theorem c421 : E m 1 1 3 → ¬ W m 481 2 3 → W m 481 1 1 → False :=
  fun a0 a1 a2 => G3 481 1 1 3 lt13 lt39 a0 a1 a2

theorem c422 : W m 481 1 1 → ¬ W m 481 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 1) (drops (r := 481) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c423 : W m 481 1 3 → ¬ W m 481 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b8 (t := 1) (drops (r := 481) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c424 : E m 2 1 2 → ¬ W m 481 3 2 → W m 481 2 1 → False :=
  fun a0 a1 a2 => G3 481 2 1 2 lt12 lt29 a0 a1 a2

theorem c425 : E m 2 1 3 → ¬ W m 481 3 3 → W m 481 2 1 → False :=
  fun a0 a1 a2 => G3 481 2 1 3 lt13 lt39 a0 a1 a2

theorem c426 : E m 2 2 3 → ¬ W m 481 3 3 → W m 481 2 2 → False :=
  fun a0 a1 a2 => G3 481 2 2 3 lt23 lt39 a0 a1 a2

theorem c427 : E m 2 2 3 → ¬ W m 481 3 3 → W m 481 2 3 → False :=
  fun a0 a1 a2 => G4 481 2 2 3 lt23 lt39 a0 a1 a2

theorem c428 : W m 481 2 2 → ¬ W m 481 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b11 (t := 2) (drops (r := 481) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c429 : E m 3 2 3 → W m 481 3 2 → False :=
  fun a0 a1 => G3 481 3 2 3 lt23 lt39 a0 (f27 h) a1

theorem c430 : W m 481 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b8 (t := 3) (drops (r := 481) (i := 3) (b := 4) (by decide) (by decide) a0 (f27 h)) a1

theorem c431 : E m 0 1 2 → ¬ W m 246 1 1 → False :=
  fun a0 a1 => G2 246 0 1 2 lt12 lt29 a0 a1 rfl rfl

theorem c432 : E m 0 1 2 → ¬ W m 246 1 2 → False :=
  fun a0 a1 => G3 246 0 1 2 lt12 lt29 a0 a1 rfl

theorem c433 : E m 0 1 5 → ¬ W m 246 1 1 → False :=
  fun a0 a1 => G2 246 0 1 5 lt15 lt59 a0 a1 rfl rfl

theorem c434 : E m 0 2 3 → ¬ W m 246 1 3 → False :=
  fun a0 a1 => G3 246 0 2 3 lt23 lt39 a0 a1 rfl

theorem c435 : E m 0 3 5 → ¬ W m 246 1 5 → False :=
  fun a0 a1 => G4 246 0 3 5 lt35 lt59 a0 a1 rfl

theorem c436 : E m 0 4 5 → ¬ W m 246 1 4 → False :=
  fun a0 a1 => G2 246 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c437 : E m 0 4 5 → ¬ W m 246 1 5 → False :=
  fun a0 a1 => G3 246 0 4 5 lt45 lt59 a0 a1 rfl

theorem c438 : E m 1 1 2 → ¬ W m 246 2 1 → W m 246 1 1 → W m 246 1 2 → False :=
  fun a0 a1 a2 a3 => G2 246 1 1 2 lt12 lt29 a0 a1 a2 a3

theorem c439 : E m 1 1 3 → ¬ W m 246 2 1 → W m 246 1 1 → W m 246 1 3 → False :=
  fun a0 a1 a2 a3 => G2 246 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c440 : E m 1 1 3 → ¬ W m 246 2 3 → W m 246 1 1 → False :=
  fun a0 a1 a2 => G3 246 1 1 3 lt13 lt39 a0 a1 a2

theorem c441 : E m 1 1 5 → ¬ W m 246 2 1 → W m 246 1 1 → W m 246 1 5 → False :=
  fun a0 a1 a2 a3 => G2 246 1 1 5 lt15 lt59 a0 a1 a2 a3

theorem c442 : E m 1 2 4 → ¬ W m 246 2 2 → W m 246 1 2 → W m 246 1 4 → False :=
  fun a0 a1 a2 a3 => G2 246 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c443 : E m 2 2 3 → ¬ W m 246 3 2 → W m 246 2 2 → W m 246 2 3 → False :=
  fun a0 a1 a2 a3 => G2 246 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c444 : W m 246 2 1 → ¬ W m 246 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → ¬ E m 2 1 4 → ¬ E m 2 1 5 → ¬ E m 2 1 6 → ¬ E m 2 1 7 → ¬ E m 2 1 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => b19 (t := 2) (drops (r := 246) (i := 1) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7 a8

theorem c445 : E m 3 1 2 → W m 246 3 1 → False :=
  fun a0 a1 => G3 246 3 1 2 lt12 lt29 a0 (f28 h) a1

theorem c446 : E m 3 1 2 → W m 246 3 2 → False :=
  fun a0 a1 => G4 246 3 1 2 lt12 lt29 a0 (f28 h) a1

theorem c447 : ¬ W m 500 1 2 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b3 (t := 0) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) rfl a0) a1

theorem c448 : W m 500 1 2 → ¬ W m 500 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b3 (t := 1) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c449 : W m 500 2 2 → ¬ W m 500 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b3 (t := 2) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c450 : W m 500 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b3 (t := 3) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 (f29 h)) a1

theorem c451 : E m 0 0 1 → ¬ W m 505 1 1 → False :=
  fun a0 a1 => G3 505 0 0 1 lt01 lt19 a0 a1 rfl

theorem c452 : E m 0 1 2 → W m 505 1 2 → False :=
  fun a0 a1 => G5 505 0 1 2 lt12 lt29 a0 a1 bitZero bitZero

theorem c453 : ¬ W m 505 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → False :=
  fun a0 a1 a2 => b20 (t := 0) (drops (r := 505) (i := 0) (b := 2) (by decide) (by decide) rfl a0) a1 a2

theorem c454 : W m 505 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b6 (t := 0) (rises (r := 505) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c455 : W m 505 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b7 (t := 0) (rises (r := 505) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c456 : E m 1 0 1 → ¬ W m 505 2 1 → W m 505 1 0 → False :=
  fun a0 a1 a2 => G3 505 1 0 1 lt01 lt19 a0 a1 a2

theorem c457 : E m 1 1 2 → W m 505 2 2 → ¬ W m 505 1 1 → ¬ W m 505 1 2 → False :=
  fun a0 a1 a2 a3 => G5 505 1 1 2 lt12 lt29 a0 a1 a2 a3

theorem c458 : W m 505 1 0 → ¬ W m 505 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → False :=
  fun a0 a1 a2 a3 => b20 (t := 1) (drops (r := 505) (i := 0) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c459 : W m 505 1 1 → ¬ W m 505 2 1 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b13 (t := 1) (drops (r := 505) (i := 1) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c460 : ¬ W m 505 1 1 → W m 505 2 1 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b6 (t := 1) (rises (r := 505) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c461 : ¬ W m 505 1 2 → W m 505 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b7 (t := 1) (rises (r := 505) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c462 : E m 2 0 1 → ¬ W m 505 3 1 → W m 505 2 0 → False :=
  fun a0 a1 a2 => G3 505 2 0 1 lt01 lt19 a0 a1 a2

theorem c463 : W m 505 2 0 → ¬ W m 505 3 0 → ¬ E m 2 0 1 → ¬ E m 2 0 2 → False :=
  fun a0 a1 a2 a3 => b20 (t := 2) (drops (r := 505) (i := 0) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c464 : W m 505 2 1 → ¬ W m 505 3 1 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b13 (t := 2) (drops (r := 505) (i := 1) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c465 : ¬ W m 505 2 1 → W m 505 3 1 → ¬ E m 2 0 1 → False :=
  fun a0 a1 a2 => b6 (t := 2) (rises (r := 505) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c466 : ¬ W m 505 2 2 → W m 505 3 2 → ¬ E m 2 0 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 a3 => b7 (t := 2) (rises (r := 505) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c467 : E m 3 0 1 → W m 505 3 0 → False :=
  fun a0 a1 => G3 505 3 0 1 lt01 lt19 a0 (f30 h) a1

theorem c468 : E m 3 0 1 → W m 505 3 1 → False :=
  fun a0 a1 => G4 505 3 0 1 lt01 lt19 a0 (f30 h) a1

theorem c469 : E m 3 1 2 → ¬ W m 505 3 1 → ¬ W m 505 3 2 → False :=
  fun a0 a1 a2 => G5 505 3 1 2 lt12 lt29 a0 (f31 h) a1 a2

theorem c470 : W m 505 3 1 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b13 (t := 3) (drops (r := 505) (i := 1) (b := 2) (by decide) (by decide) a0 (f30 h)) a1

theorem c471 : ¬ W m 505 3 2 → ¬ E m 3 0 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 a2 => b7 (t := 3) (rises (r := 505) (i := 2) (b := 0) (by decide) (by decide) a0 (f31 h)) a1 a2

theorem c472 : E m 0 2 3 → W m 503 1 2 → False :=
  fun a0 a1 => G1 503 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c473 : ¬ W m 503 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → False :=
  fun a0 a1 a2 a3 => b25 (t := 0) (drops (r := 503) (i := 0) (b := 3) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c474 : W m 503 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b12 (t := 0) (rises (r := 503) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c475 : E m 1 0 3 → ¬ W m 503 2 3 → W m 503 1 0 → False :=
  fun a0 a1 a2 => G3 503 1 0 3 lt03 lt39 a0 a1 a2

theorem c476 : ¬ W m 503 1 2 → W m 503 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b7 (t := 1) (rises (r := 503) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c477 : ¬ W m 503 1 3 → W m 503 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b12 (t := 1) (rises (r := 503) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c478 : E m 2 1 2 → W m 503 3 1 → ¬ W m 503 2 2 → False :=
  fun a0 a1 a2 => G1 503 2 1 2 lt12 lt29 a0 a1 a2

theorem c479 : E m 2 1 3 → W m 503 3 1 → ¬ W m 503 2 3 → False :=
  fun a0 a1 a2 => G1 503 2 1 3 lt13 lt39 a0 a1 a2

theorem c480 : E m 2 2 3 → W m 503 3 2 → ¬ W m 503 2 2 → False :=
  fun a0 a1 a2 => G0 503 2 2 3 lt23 lt39 a0 a1 a2

theorem c481 : E m 2 2 3 → W m 503 3 2 → ¬ W m 503 2 3 → False :=
  fun a0 a1 a2 => G1 503 2 2 3 lt23 lt39 a0 a1 a2

theorem c482 : E m 3 1 2 → ¬ W m 503 3 1 → False :=
  fun a0 a1 => G0 503 3 1 2 lt12 lt29 a0 (f32 h) a1

theorem c483 : E m 3 1 2 → ¬ W m 503 3 2 → False :=
  fun a0 a1 => G1 503 3 1 2 lt12 lt29 a0 (f32 h) a1

theorem c484 : ¬ W m 503 3 1 → ¬ E m 3 0 1 → False :=
  fun a0 a1 => b6 (t := 3) (rises (r := 503) (i := 1) (b := 0) (by decide) (by decide) a0 (f32 h)) a1

theorem c485 : E m 0 0 1 → ¬ W m 369 1 1 → False :=
  fun a0 a1 => G3 369 0 0 1 lt01 lt19 a0 a1 rfl

theorem c486 : E m 0 0 2 → ¬ W m 369 1 2 → False :=
  fun a0 a1 => G3 369 0 0 2 lt02 lt29 a0 a1 rfl

theorem c487 : E m 0 4 5 → ¬ W m 369 1 4 → False :=
  fun a0 a1 => G2 369 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c488 : E m 1 1 4 → ¬ W m 369 2 1 → W m 369 1 1 → W m 369 1 4 → False :=
  fun a0 a1 a2 a3 => G2 369 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c489 : E m 1 2 4 → ¬ W m 369 2 2 → W m 369 1 2 → W m 369 1 4 → False :=
  fun a0 a1 a2 a3 => G2 369 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c490 : E m 2 1 2 → ¬ W m 369 3 2 → W m 369 2 1 → False :=
  fun a0 a1 a2 => G3 369 2 1 2 lt12 lt29 a0 a1 a2

theorem c491 : E m 2 1 2 → ¬ W m 369 3 2 → W m 369 2 2 → False :=
  fun a0 a1 a2 => G4 369 2 1 2 lt12 lt29 a0 a1 a2

theorem c492 : E m 3 2 3 → W m 369 3 2 → False :=
  fun a0 a1 => G3 369 3 2 3 lt23 lt39 a0 (f33 h) a1

theorem c493 : E m 0 0 1 → ¬ W m 403 1 0 → False :=
  fun a0 a1 => G2 403 0 0 1 lt01 lt19 a0 a1 rfl rfl

theorem c494 : E m 0 0 1 → ¬ W m 403 1 1 → False :=
  fun a0 a1 => G3 403 0 0 1 lt01 lt19 a0 a1 rfl

theorem c495 : E m 0 0 4 → ¬ W m 403 1 0 → False :=
  fun a0 a1 => G2 403 0 0 4 lt04 lt49 a0 a1 rfl rfl

theorem c496 : E m 0 0 4 → ¬ W m 403 1 4 → False :=
  fun a0 a1 => G3 403 0 0 4 lt04 lt49 a0 a1 rfl

theorem c497 : E m 0 1 2 → ¬ W m 403 1 2 → False :=
  fun a0 a1 => G3 403 0 1 2 lt12 lt29 a0 a1 rfl

theorem c498 : E m 0 1 3 → ¬ W m 403 1 3 → False :=
  fun a0 a1 => G3 403 0 1 3 lt13 lt39 a0 a1 rfl

theorem c499 : E m 0 1 4 → ¬ W m 403 1 1 → False :=
  fun a0 a1 => G2 403 0 1 4 lt14 lt49 a0 a1 rfl rfl

theorem c500 : ¬ W m 403 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 5 → ¬ E m 0 1 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b28 (t := 0) (drops (r := 403) (i := 1) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c501 : E m 1 0 2 → ¬ W m 403 2 2 → W m 403 1 0 → False :=
  fun a0 a1 a2 => G3 403 1 0 2 lt02 lt29 a0 a1 a2

theorem c502 : E m 1 0 3 → ¬ W m 403 2 3 → W m 403 1 0 → False :=
  fun a0 a1 a2 => G3 403 1 0 3 lt03 lt39 a0 a1 a2

theorem c503 : E m 1 1 2 → ¬ W m 403 2 2 → W m 403 1 1 → False :=
  fun a0 a1 a2 => G3 403 1 1 2 lt12 lt29 a0 a1 a2

theorem c504 : E m 1 1 2 → ¬ W m 403 2 2 → W m 403 1 2 → False :=
  fun a0 a1 a2 => G4 403 1 1 2 lt12 lt29 a0 a1 a2

theorem c505 : E m 1 1 3 → ¬ W m 403 2 3 → W m 403 1 1 → False :=
  fun a0 a1 a2 => G3 403 1 1 3 lt13 lt39 a0 a1 a2

theorem c506 : E m 1 1 4 → ¬ W m 403 2 4 → W m 403 1 1 → False :=
  fun a0 a1 a2 => G3 403 1 1 4 lt14 lt49 a0 a1 a2

theorem c507 : E m 1 3 4 → ¬ W m 403 2 3 → W m 403 1 3 → W m 403 1 4 → False :=
  fun a0 a1 a2 a3 => G2 403 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c508 : E m 2 0 2 → ¬ W m 403 3 2 → W m 403 2 2 → False :=
  fun a0 a1 a2 => G4 403 2 0 2 lt02 lt29 a0 a1 a2

theorem c509 : E m 2 1 2 → ¬ W m 403 3 2 → W m 403 2 2 → False :=
  fun a0 a1 a2 => G4 403 2 1 2 lt12 lt29 a0 a1 a2

theorem c510 : E m 2 1 3 → ¬ W m 403 3 3 → W m 403 2 3 → False :=
  fun a0 a1 a2 => G4 403 2 1 3 lt13 lt39 a0 a1 a2

theorem c511 : E m 2 2 3 → ¬ W m 403 3 2 → W m 403 2 2 → W m 403 2 3 → False :=
  fun a0 a1 a2 a3 => G2 403 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c512 : E m 2 2 4 → ¬ W m 403 3 2 → W m 403 2 2 → W m 403 2 4 → False :=
  fun a0 a1 a2 a3 => G2 403 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c513 : E m 3 1 2 → W m 403 3 2 → False :=
  fun a0 a1 => G4 403 3 1 2 lt12 lt29 a0 (f34 h) a1

theorem c514 : E m 3 2 3 → W m 403 3 2 → False :=
  fun a0 a1 => G3 403 3 2 3 lt23 lt39 a0 (f35 h) a1

theorem c515 : E m 3 2 3 → W m 403 3 3 → False :=
  fun a0 a1 => G4 403 3 2 3 lt23 lt39 a0 (f35 h) a1

theorem c516 : E m 0 1 2 → ¬ W m 146 1 2 → False :=
  fun a0 a1 => G3 146 0 1 2 lt12 lt29 a0 a1 rfl

theorem c517 : W m 146 1 2 → ¬ W m 146 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → ¬ E m 1 2 7 → ¬ E m 1 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b16 (t := 1) (drops (r := 146) (i := 2) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c518 : E m 2 2 4 → ¬ W m 146 3 4 → W m 146 2 2 → False :=
  fun a0 a1 a2 => G3 146 2 2 4 lt24 lt49 a0 a1 a2

theorem c519 : E m 3 4 5 → W m 146 3 4 → False :=
  fun a0 a1 => G3 146 3 4 5 lt45 lt59 a0 (f36 h) a1

theorem c520 : ¬ W m 509 1 0 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b29 (t := 0) (drops (r := 509) (i := 0) (b := 1) (by decide) (by decide) rfl a0) a1

theorem c521 : W m 509 1 0 → ¬ W m 509 2 0 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b29 (t := 1) (drops (r := 509) (i := 0) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c522 : W m 509 2 0 → ¬ W m 509 3 0 → ¬ E m 2 0 1 → False :=
  fun a0 a1 a2 => b29 (t := 2) (drops (r := 509) (i := 0) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c523 : W m 509 3 0 → ¬ E m 3 0 1 → False :=
  fun a0 a1 => b29 (t := 3) (drops (r := 509) (i := 0) (b := 1) (by decide) (by decide) a0 (f37 h)) a1

theorem c524 : E m 0 1 3 → ¬ W m 214 1 3 → False :=
  fun a0 a1 => G3 214 0 1 3 lt13 lt39 a0 a1 rfl

theorem c525 : E m 0 2 4 → ¬ W m 214 1 2 → False :=
  fun a0 a1 => G2 214 0 2 4 lt24 lt49 a0 a1 rfl rfl

theorem c526 : E m 0 2 4 → ¬ W m 214 1 4 → False :=
  fun a0 a1 => G3 214 0 2 4 lt24 lt49 a0 a1 rfl

theorem c527 : E m 1 3 4 → ¬ W m 214 2 3 → W m 214 1 3 → W m 214 1 4 → False :=
  fun a0 a1 a2 a3 => G2 214 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c528 : W m 214 1 2 → ¬ W m 214 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → ¬ E m 1 2 7 → ¬ E m 1 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b16 (t := 1) (drops (r := 214) (i := 2) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c529 : E m 2 2 3 → ¬ W m 214 3 2 → W m 214 2 2 → W m 214 2 3 → False :=
  fun a0 a1 a2 a3 => G2 214 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c530 : E m 3 1 2 → W m 214 3 2 → False :=
  fun a0 a1 => G4 214 3 1 2 lt12 lt29 a0 (f38 h) a1

theorem c531 : E m 0 0 3 → ¬ W m 473 1 0 → False :=
  fun a0 a1 => G2 473 0 0 3 lt03 lt39 a0 a1 rfl rfl

theorem c532 : E m 0 0 4 → ¬ W m 473 1 0 → False :=
  fun a0 a1 => G2 473 0 0 4 lt04 lt49 a0 a1 rfl rfl

theorem c533 : E m 0 1 2 → W m 473 1 2 → False :=
  fun a0 a1 => G5 473 0 1 2 lt12 lt29 a0 a1 bitZero bitZero

theorem c534 : E m 0 1 3 → ¬ W m 473 1 3 → False :=
  fun a0 a1 => G4 473 0 1 3 lt13 lt39 a0 a1 rfl

theorem c535 : ¬ W m 473 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b15 (t := 0) (drops (r := 473) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c536 : W m 473 1 5 → ¬ E m 0 0 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b30 (t := 0) (rises (r := 473) (i := 5) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c537 : E m 1 0 2 → ¬ W m 473 2 2 → W m 473 1 0 → False :=
  fun a0 a1 a2 => G3 473 1 0 2 lt02 lt29 a0 a1 a2

theorem c538 : E m 1 0 4 → ¬ W m 473 2 0 → W m 473 1 0 → W m 473 1 4 → False :=
  fun a0 a1 a2 a3 => G2 473 1 0 4 lt04 lt49 a0 a1 a2 a3

theorem c539 : E m 1 2 5 → W m 473 2 5 → ¬ W m 473 1 2 → ¬ W m 473 1 5 → False :=
  fun a0 a1 a2 a3 => G5 473 1 2 5 lt25 lt59 a0 a1 a2 a3

theorem c540 : W m 473 1 3 → ¬ W m 473 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b22 (t := 1) (drops (r := 473) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c541 : E m 2 0 1 → ¬ W m 473 3 1 → W m 473 2 0 → False :=
  fun a0 a1 a2 => G3 473 2 0 1 lt01 lt19 a0 a1 a2

theorem c542 : E m 2 2 3 → ¬ W m 473 3 2 → W m 473 2 2 → W m 473 2 3 → False :=
  fun a0 a1 a2 a3 => G2 473 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c543 : E m 2 4 5 → W m 473 3 4 → ¬ W m 473 2 5 → False :=
  fun a0 a1 a2 => G1 473 2 4 5 lt45 lt59 a0 a1 a2

theorem c544 : E m 3 1 2 → W m 473 3 1 → False :=
  fun a0 a1 => G3 473 3 1 2 lt12 lt29 a0 (f39 h) a1

theorem c545 : E m 3 1 2 → W m 473 3 2 → False :=
  fun a0 a1 => G4 473 3 1 2 lt12 lt29 a0 (f39 h) a1

theorem c546 : E m 3 3 4 → ¬ W m 473 3 4 → False :=
  fun a0 a1 => G1 473 3 3 4 lt34 lt49 a0 (f40 h) a1

theorem c547 : E m 0 0 1 → ¬ W m 329 1 1 → False :=
  fun a0 a1 => G3 329 0 0 1 lt01 lt19 a0 a1 rfl

theorem c548 : E m 0 0 2 → ¬ W m 329 1 2 → False :=
  fun a0 a1 => G3 329 0 0 2 lt02 lt29 a0 a1 rfl

theorem c549 : E m 0 0 3 → ¬ W m 329 1 0 → False :=
  fun a0 a1 => G2 329 0 0 3 lt03 lt39 a0 a1 rfl rfl

theorem c550 : E m 0 1 3 → ¬ W m 329 1 3 → False :=
  fun a0 a1 => G4 329 0 1 3 lt13 lt39 a0 a1 rfl

theorem c551 : E m 0 2 3 → ¬ W m 329 1 3 → False :=
  fun a0 a1 => G4 329 0 2 3 lt23 lt39 a0 a1 rfl

theorem c552 : E m 1 0 1 → ¬ W m 329 2 1 → W m 329 1 0 → False :=
  fun a0 a1 a2 => G3 329 1 0 1 lt01 lt19 a0 a1 a2

theorem c553 : E m 1 1 2 → ¬ W m 329 2 2 → W m 329 1 1 → False :=
  fun a0 a1 a2 => G3 329 1 1 2 lt12 lt29 a0 a1 a2

theorem c554 : E m 1 1 3 → ¬ W m 329 2 1 → W m 329 1 1 → W m 329 1 3 → False :=
  fun a0 a1 a2 a3 => G2 329 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c555 : E m 1 2 3 → ¬ W m 329 2 2 → W m 329 1 2 → W m 329 1 3 → False :=
  fun a0 a1 a2 a3 => G2 329 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c556 : E m 1 3 4 → ¬ W m 329 2 4 → W m 329 1 3 → False :=
  fun a0 a1 a2 => G3 329 1 3 4 lt34 lt49 a0 a1 a2

theorem c557 : E m 2 1 2 → ¬ W m 329 3 2 → W m 329 2 1 → False :=
  fun a0 a1 a2 => G3 329 2 1 2 lt12 lt29 a0 a1 a2

theorem c558 : E m 2 1 2 → ¬ W m 329 3 2 → W m 329 2 2 → False :=
  fun a0 a1 a2 => G4 329 2 1 2 lt12 lt29 a0 a1 a2

theorem c559 : E m 2 1 4 → ¬ W m 329 3 4 → W m 329 2 1 → False :=
  fun a0 a1 a2 => G3 329 2 1 4 lt14 lt49 a0 a1 a2

theorem c560 : E m 2 2 4 → ¬ W m 329 3 2 → W m 329 2 2 → W m 329 2 4 → False :=
  fun a0 a1 a2 a3 => G2 329 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c561 : E m 3 2 3 → W m 329 3 2 → False :=
  fun a0 a1 => G3 329 3 2 3 lt23 lt39 a0 (f41 h) a1

theorem c562 : E m 3 2 4 → W m 329 3 2 → False :=
  fun a0 a1 => G3 329 3 2 4 lt24 lt49 a0 (f42 h) a1

theorem c563 : E m 3 3 4 → W m 329 3 4 → False :=
  fun a0 a1 => G4 329 3 3 4 lt34 lt49 a0 (f42 h) a1

theorem c564 : ¬ W m 452 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → False :=
  fun a0 a1 a2 a3 => b14 (t := 0) (drops (r := 452) (i := 2) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c565 : E m 1 2 3 → ¬ W m 452 2 3 → W m 452 1 2 → False :=
  fun a0 a1 a2 => G3 452 1 2 3 lt23 lt39 a0 a1 a2

theorem c566 : W m 452 1 2 → ¬ W m 452 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b14 (t := 1) (drops (r := 452) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c567 : E m 2 2 3 → ¬ W m 452 3 3 → W m 452 2 2 → False :=
  fun a0 a1 a2 => G3 452 2 2 3 lt23 lt39 a0 a1 a2

theorem c568 : E m 2 2 4 → ¬ W m 452 3 4 → W m 452 2 2 → False :=
  fun a0 a1 a2 => G3 452 2 2 4 lt24 lt49 a0 a1 a2

theorem c569 : W m 452 2 3 → ¬ W m 452 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b22 (t := 2) (drops (r := 452) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c570 : E m 3 3 4 → W m 452 3 3 → False :=
  fun a0 a1 => G3 452 3 3 4 lt34 lt49 a0 (f43 h) a1

theorem c571 : W m 452 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b15 (t := 3) (drops (r := 452) (i := 4) (b := 5) (by decide) (by decide) a0 (f43 h)) a1

theorem c572 : E m 0 0 2 → ¬ W m 453 1 0 → False :=
  fun a0 a1 => G2 453 0 0 2 lt02 lt29 a0 a1 rfl rfl

theorem c573 : E m 1 0 1 → ¬ W m 453 2 1 → W m 453 1 0 → False :=
  fun a0 a1 a2 => G3 453 1 0 1 lt01 lt19 a0 a1 a2

theorem c574 : E m 2 1 2 → ¬ W m 453 3 2 → W m 453 2 1 → False :=
  fun a0 a1 a2 => G3 453 2 1 2 lt12 lt29 a0 a1 a2

theorem c575 : E m 3 2 3 → W m 453 3 2 → False :=
  fun a0 a1 => G3 453 3 2 3 lt23 lt39 a0 (f44 h) a1

theorem c576 : E m 0 2 3 → W m 502 1 2 → False :=
  fun a0 a1 => G1 502 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c577 : ¬ W m 502 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → False :=
  fun a0 a1 a2 => b0 (t := 0) (drops (r := 502) (i := 1) (b := 3) (by decide) (by decide) rfl a0) a1 a2

theorem c578 : ¬ W m 502 1 2 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b3 (t := 0) (drops (r := 502) (i := 2) (b := 3) (by decide) (by decide) rfl a0) a1

theorem c579 : W m 502 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b2 (t := 0) (rises (r := 502) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c580 : E m 1 1 2 → ¬ W m 502 2 1 → W m 502 1 1 → W m 502 1 2 → False :=
  fun a0 a1 a2 a3 => G2 502 1 1 2 lt12 lt29 a0 a1 a2 a3

theorem c581 : E m 1 1 2 → ¬ W m 502 2 2 → W m 502 1 1 → False :=
  fun a0 a1 a2 => G3 502 1 1 2 lt12 lt29 a0 a1 a2

theorem c582 : E m 1 2 3 → W m 502 2 2 → ¬ W m 502 1 3 → False :=
  fun a0 a1 a2 => G1 502 1 2 3 lt23 lt39 a0 a1 a2

theorem c583 : ¬ W m 502 1 2 → W m 502 2 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b1 (t := 1) (rises (r := 502) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c584 : ¬ W m 502 1 3 → W m 502 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b2 (t := 1) (rises (r := 502) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c585 : E m 2 2 3 → W m 502 3 2 → ¬ W m 502 2 3 → False :=
  fun a0 a1 a2 => G1 502 2 2 3 lt23 lt39 a0 a1 a2

theorem c586 : E m 2 2 3 → ¬ W m 502 3 3 → W m 502 2 2 → False :=
  fun a0 a1 a2 => G3 502 2 2 3 lt23 lt39 a0 a1 a2

theorem c587 : W m 502 2 1 → ¬ W m 502 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → False :=
  fun a0 a1 a2 a3 => b0 (t := 2) (drops (r := 502) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c588 : ¬ W m 502 2 2 → W m 502 3 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b1 (t := 2) (rises (r := 502) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c589 : ¬ W m 502 2 3 → W m 502 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b2 (t := 2) (rises (r := 502) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c590 : E m 3 1 3 → W m 502 3 1 → W m 502 3 3 → False :=
  fun a0 a1 a2 => G2 502 3 1 3 lt13 lt39 a0 (f45 h) a1 a2

theorem c591 : E m 3 2 3 → ¬ W m 502 3 2 → False :=
  fun a0 a1 => G0 502 3 2 3 lt23 lt39 a0 (f46 h) a1

theorem c592 : E m 3 2 3 → ¬ W m 502 3 3 → False :=
  fun a0 a1 => G1 502 3 2 3 lt23 lt39 a0 (f46 h) a1

theorem c593 : W m 502 3 1 → ¬ E m 3 1 2 → ¬ E m 3 1 3 → False :=
  fun a0 a1 a2 => b0 (t := 3) (drops (r := 502) (i := 1) (b := 3) (by decide) (by decide) a0 (f45 h)) a1 a2

theorem c594 : ¬ W m 502 3 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b1 (t := 3) (rises (r := 502) (i := 2) (b := 1) (by decide) (by decide) a0 (f46 h)) a1

theorem c595 : E m 0 2 3 → ¬ W m 484 1 3 → False :=
  fun a0 a1 => G3 484 0 2 3 lt23 lt39 a0 a1 rfl

theorem c596 : E m 0 3 4 → W m 484 1 4 → False :=
  fun a0 a1 => G5 484 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c597 : ¬ W m 484 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b11 (t := 0) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c598 : E m 1 2 3 → ¬ W m 484 2 3 → W m 484 1 2 → False :=
  fun a0 a1 a2 => G3 484 1 2 3 lt23 lt39 a0 a1 a2

theorem c599 : W m 484 1 2 → ¬ W m 484 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b11 (t := 1) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c600 : W m 484 1 3 → ¬ W m 484 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b8 (t := 1) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c601 : ¬ W m 484 1 4 → W m 484 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b31 (t := 1) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c602 : E m 2 2 3 → ¬ W m 484 3 3 → W m 484 2 2 → False :=
  fun a0 a1 a2 => G3 484 2 2 3 lt23 lt39 a0 a1 a2

theorem c603 : W m 484 2 2 → ¬ W m 484 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b11 (t := 2) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c604 : W m 484 2 3 → ¬ W m 484 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b8 (t := 2) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c605 : ¬ W m 484 2 4 → W m 484 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b31 (t := 2) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c606 : E m 3 2 3 → W m 484 3 2 → False :=
  fun a0 a1 => G3 484 3 2 3 lt23 lt39 a0 (f47 h) a1

theorem c607 : E m 3 2 3 → W m 484 3 3 → False :=
  fun a0 a1 => G4 484 3 2 3 lt23 lt39 a0 (f47 h) a1

theorem c608 : W m 484 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b8 (t := 3) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 (f47 h)) a1

theorem c609 : ¬ W m 484 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b31 (t := 3) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 (f48 h)) a1 a2

theorem c610 : ¬ W m 488 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b8 (t := 0) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c611 : W m 488 1 3 → ¬ W m 488 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b8 (t := 1) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c612 : W m 488 2 3 → ¬ W m 488 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b8 (t := 2) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c613 : W m 488 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b8 (t := 3) (drops (r := 488) (i := 3) (b := 4) (by decide) (by decide) a0 (f49 h)) a1

theorem c614 : E m 0 0 2 → ¬ W m 469 1 0 → False :=
  fun a0 a1 => G2 469 0 0 2 lt02 lt29 a0 a1 rfl rfl

theorem c615 : E m 0 0 3 → ¬ W m 469 1 3 → False :=
  fun a0 a1 => G3 469 0 0 3 lt03 lt39 a0 a1 rfl

theorem c616 : E m 0 2 4 → ¬ W m 469 1 2 → False :=
  fun a0 a1 => G2 469 0 2 4 lt24 lt49 a0 a1 rfl rfl

theorem c617 : ¬ W m 469 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b15 (t := 0) (drops (r := 469) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c618 : E m 1 0 4 → ¬ W m 469 2 0 → W m 469 1 0 → W m 469 1 4 → False :=
  fun a0 a1 a2 a3 => G2 469 1 0 4 lt04 lt49 a0 a1 a2 a3

theorem c619 : E m 1 2 3 → ¬ W m 469 2 2 → W m 469 1 2 → W m 469 1 3 → False :=
  fun a0 a1 a2 a3 => G2 469 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c620 : E m 2 0 1 → ¬ W m 469 3 1 → W m 469 2 0 → False :=
  fun a0 a1 a2 => G3 469 2 0 1 lt01 lt19 a0 a1 a2

theorem c621 : E m 2 0 2 → ¬ W m 469 3 2 → W m 469 2 2 → False :=
  fun a0 a1 a2 => G4 469 2 0 2 lt02 lt29 a0 a1 a2

theorem c622 : E m 3 1 2 → W m 469 3 1 → False :=
  fun a0 a1 => G3 469 3 1 2 lt12 lt29 a0 (f50 h) a1

theorem c623 : E m 3 1 2 → W m 469 3 2 → False :=
  fun a0 a1 => G4 469 3 1 2 lt12 lt29 a0 (f50 h) a1

theorem c624 : E m 0 1 3 → W m 501 1 3 → False :=
  fun a0 a1 => G5 501 0 1 3 lt13 lt39 a0 a1 bitZero bitZero

theorem c625 : W m 501 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b6 (t := 0) (rises (r := 501) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c626 : W m 501 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b12 (t := 0) (rises (r := 501) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c627 : E m 1 2 3 → W m 501 2 2 → ¬ W m 501 1 3 → False :=
  fun a0 a1 a2 => G1 501 1 2 3 lt23 lt39 a0 a1 a2

theorem c628 : ¬ W m 501 1 1 → W m 501 2 1 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b6 (t := 1) (rises (r := 501) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c629 : E m 2 1 2 → W m 501 3 2 → ¬ W m 501 2 1 → ¬ W m 501 2 2 → False :=
  fun a0 a1 a2 a3 => G5 501 2 1 2 lt12 lt29 a0 a1 a2 a3

theorem c630 : ¬ W m 501 3 2 → ¬ E m 3 0 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 a2 => b7 (t := 3) (rises (r := 501) (i := 2) (b := 0) (by decide) (by decide) a0 (f51 h)) a1 a2

theorem c631 : E m 0 1 2 → ¬ W m 470 1 1 → False :=
  fun a0 a1 => G2 470 0 1 2 lt12 lt29 a0 a1 rfl rfl

theorem c632 : E m 0 1 2 → ¬ W m 470 1 2 → False :=
  fun a0 a1 => G3 470 0 1 2 lt12 lt29 a0 a1 rfl

theorem c633 : E m 0 1 3 → ¬ W m 470 1 3 → False :=
  fun a0 a1 => G3 470 0 1 3 lt13 lt39 a0 a1 rfl

theorem c634 : E m 0 2 3 → ¬ W m 470 1 3 → False :=
  fun a0 a1 => G3 470 0 2 3 lt23 lt39 a0 a1 rfl

theorem c635 : ¬ W m 470 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 5 → False :=
  fun a0 a1 a2 a3 a4 => b26 (t := 0) (drops (r := 470) (i := 1) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c636 : ¬ W m 470 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → False :=
  fun a0 a1 a2 a3 => b14 (t := 0) (drops (r := 470) (i := 2) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c637 : ¬ W m 470 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b15 (t := 0) (drops (r := 470) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c638 : E m 1 1 3 → ¬ W m 470 2 1 → W m 470 1 1 → W m 470 1 3 → False :=
  fun a0 a1 a2 a3 => G2 470 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c639 : E m 1 1 3 → ¬ W m 470 2 3 → W m 470 1 1 → False :=
  fun a0 a1 a2 => G3 470 1 1 3 lt13 lt39 a0 a1 a2

theorem c640 : E m 1 2 4 → ¬ W m 470 2 2 → W m 470 1 2 → W m 470 1 4 → False :=
  fun a0 a1 a2 a3 => G2 470 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c641 : W m 470 1 1 → ¬ W m 470 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → ¬ E m 1 1 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b26 (t := 1) (drops (r := 470) (i := 1) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c642 : W m 470 1 2 → ¬ W m 470 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b14 (t := 1) (drops (r := 470) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c643 : W m 470 1 3 → ¬ W m 470 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b22 (t := 1) (drops (r := 470) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c644 : E m 2 2 3 → ¬ W m 470 3 2 → W m 470 2 2 → W m 470 2 3 → False :=
  fun a0 a1 a2 a3 => G2 470 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c645 : W m 470 2 1 → ¬ W m 470 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → ¬ E m 2 1 4 → ¬ E m 2 1 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b26 (t := 2) (drops (r := 470) (i := 1) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c646 : E m 3 1 2 → W m 470 3 1 → False :=
  fun a0 a1 => G3 470 3 1 2 lt12 lt29 a0 (f52 h) a1

theorem c647 : E m 3 1 2 → W m 470 3 2 → False :=
  fun a0 a1 => G4 470 3 1 2 lt12 lt29 a0 (f52 h) a1

theorem c648 : E m 0 2 3 → ¬ W m 492 1 2 → False :=
  fun a0 a1 => G2 492 0 2 3 lt23 lt39 a0 a1 rfl rfl

theorem c649 : E m 0 2 3 → ¬ W m 492 1 3 → False :=
  fun a0 a1 => G3 492 0 2 3 lt23 lt39 a0 a1 rfl

theorem c650 : ¬ W m 492 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b11 (t := 0) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c651 : ¬ W m 492 1 3 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b8 (t := 0) (drops (r := 492) (i := 3) (b := 4) (by decide) (by decide) rfl a0) a1

theorem c652 : W m 492 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b31 (t := 0) (rises (r := 492) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c653 : E m 1 3 4 → W m 492 2 3 → ¬ W m 492 1 4 → False :=
  fun a0 a1 a2 => G1 492 1 3 4 lt34 lt49 a0 a1 a2

theorem c654 : W m 492 1 2 → ¬ W m 492 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b11 (t := 1) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c655 : W m 492 1 3 → ¬ W m 492 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b8 (t := 1) (drops (r := 492) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c656 : E m 2 2 3 → ¬ W m 492 3 2 → W m 492 2 2 → W m 492 2 3 → False :=
  fun a0 a1 a2 a3 => G2 492 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c657 : W m 492 2 2 → ¬ W m 492 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b11 (t := 2) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c658 : ¬ W m 492 2 3 → W m 492 3 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b32 (t := 2) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c659 : W m 492 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → False :=
  fun a0 a1 a2 => b11 (t := 3) (drops (r := 492) (i := 2) (b := 4) (by decide) (by decide) a0 (f53 h)) a1 a2

theorem c660 : ¬ W m 492 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b32 (t := 3) (rises (r := 492) (i := 3) (b := 2) (by decide) (by decide) a0 (f54 h)) a1

theorem c661 : W m 472 1 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 => b33 (t := 0) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) bitZero a0) a1 a2

theorem c662 : ¬ W m 472 1 5 → W m 472 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 => b33 (t := 1) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c663 : ¬ W m 472 2 5 → W m 472 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b33 (t := 2) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c664 : ¬ W m 472 3 5 → ¬ E m 3 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 a2 => b33 (t := 3) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) a0 (f55 h)) a1 a2

theorem c665 : E m 0 0 3 → ¬ W m 377 1 0 → False :=
  fun a0 a1 => G2 377 0 0 3 lt03 lt39 a0 a1 rfl rfl

theorem c666 : E m 0 4 5 → ¬ W m 377 1 4 → False :=
  fun a0 a1 => G2 377 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c667 : E m 1 0 4 → ¬ W m 377 2 0 → W m 377 1 0 → W m 377 1 4 → False :=
  fun a0 a1 a2 a3 => G2 377 1 0 4 lt04 lt49 a0 a1 a2 a3

theorem c668 : E m 2 0 1 → ¬ W m 377 3 1 → W m 377 2 0 → False :=
  fun a0 a1 a2 => G3 377 2 0 1 lt01 lt19 a0 a1 a2

theorem c669 : E m 3 1 2 → W m 377 3 1 → False :=
  fun a0 a1 => G3 377 3 1 2 lt12 lt29 a0 (f56 h) a1

theorem c670 : E m 0 2 4 → ¬ W m 212 1 2 → False :=
  fun a0 a1 => G2 212 0 2 4 lt24 lt49 a0 a1 rfl rfl

theorem c671 : E m 1 2 3 → ¬ W m 212 2 3 → W m 212 1 2 → False :=
  fun a0 a1 a2 => G3 212 1 2 3 lt23 lt39 a0 a1 a2

theorem c672 : W m 212 2 3 → ¬ W m 212 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → ¬ E m 2 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b18 (t := 2) (drops (r := 212) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c673 : E m 3 3 4 → W m 212 3 3 → False :=
  fun a0 a1 => G3 212 3 3 4 lt34 lt49 a0 (f57 h) a1

theorem c674 : ¬ W m 489 3 3 → ¬ W m 489 3 1 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c191 h a0 · a2 a3)
    have u1 := (c108 h · u0)
    have u2 := yes (c186 h u0 · a0)
    have u3 := (c523 h · u1)
    have u4 := yes (c182 h · u2)
    have u5 := yes (c171 h · u4)
    have u6 := (c176 h · a1 u4)
    have u7 := (c148 h · u5)
    have u8 := (c522 h · u3 u6)
    have u9 := (c157 h · u7)
    have u10 := yes (c520 h · u7)
    have u11 := (c161 h · u4 u9)
    exact c521 h u10 u8 u11

theorem c675 : ¬ W m 485 3 3 → ¬ W m 485 3 1 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c321 h a0 · a2 a3)
    have u1 := (c108 h · u0)
    have u2 := yes (c317 h u0 · a0)
    have u3 := (c523 h · u1)
    have u4 := yes (c314 h · u2)
    have u5 := yes (c306 h · u4)
    have u6 := (c308 h · a1 u4)
    have u7 := (c283 h · u5)
    have u8 := (c522 h · u3 u6)
    have u9 := (c292 h · u7)
    have u10 := yes (c520 h · u7)
    have u11 := (c295 h · u4 u9)
    exact c521 h u10 u8 u11

theorem c676 : W m 485 1 0 → ¬ E m 0 0 2 → E m 1 0 1 → ¬ E m 0 0 1 → ¬ W m 497 3 1 → ¬ W m 485 3 2 → ¬ W m 481 3 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c286 h · a0)
    have u1 := (c288 h · a0)
    have u2 := yes (c296 h a2 · a0)
    have u3 := yes (c417 h · a3 a1 u0 u1)
    have u4 := yes (c367 h · a3 a1 u0)
    have u5 := (c309 h · a5 u2)
    have u6 := yes (c418 h a2 · u3)
    have u7 := yes (c368 h a2 · u4)
    have u8 := (c425 h · a6 u6)
    exact c378 h u7 a4 u5 u8

theorem c677 : E m 2 2 3 → E m 1 1 2 → ¬ E m 1 0 1 → ¬ E m 0 0 1 → ¬ W m 497 2 0 → ¬ W m 484 3 3 → ¬ W m 457 3 3 → ¬ W m 468 3 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c58 h a1 ·)
    have u1 := (c57 h a1 ·)
    have u2 := (c56 h a1 ·)
    have u3 := (c49 h · a1)
    have u4 := (c201 h a0 a7 ·)
    have u5 := (c266 h a0 a6 ·)
    have u6 := (c267 h a0 a6 ·)
    have u7 := (c602 h a0 a5 ·)
    have u8 := (c200 h · u4 u2 u1 u0)
    have u9 := (c264 h · u5 u2 u1 u0)
    have u10 := (c599 h · u7 u2 u1)
    have u11 := (c196 h · u8)
    have u12 := (c257 h · u9)
    have u13 := yes (c597 h u10 · u11)
    have u14 := (c27 h · u13)
    have u15 := yes (c259 h u13 ·)
    have u16 := yes (c367 h · a3 u12 u14)
    have u17 := (c261 h · u6 u15)
    exact c371 h u16 a4 a2 u3 u17

theorem c678 : E m 0 2 3 → ¬ W m 498 1 1 → False :=
  by
    intro a0 a1
    have u0 := (c19 h · a0)
    have u1 := (c29 h · a0)
    exact c123 h a1 u0 u1

theorem c679 : ¬ E m 1 1 2 → W m 502 2 2 → ¬ W m 506 2 1 → ¬ W m 498 2 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c193 h · a2 a0)
    have u1 := yes (c583 h · a1 a0)
    have u2 := yes (c192 h u0 ·)
    have u3 := (c576 h · u1)
    have u4 := (c12 h u2 ·)
    have u5 := yes (c119 h u2 ·)
    have u6 := (c579 h · u4 u3)
    have u7 := yes (c131 h u5 a3 ·)
    exact c582 h u7 a1 u6

theorem c680 : ¬ E m 2 1 2 → ¬ E m 1 1 2 → ¬ W m 498 2 2 → ¬ E m 3 1 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c594 h · a3)
    have u1 := (c195 h · a3)
    have u2 := (c194 h · u1 a0)
    have u3 := yes (c588 h · u0 a0)
    exact c679 h a1 u3 u2 a2

theorem c681 : E m 0 0 2 → ¬ W m 506 2 1 → ¬ W m 484 3 3 → ¬ W m 481 3 2 → ¬ W m 457 3 3 → ¬ W m 468 3 3 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c15 h a0 ·)
    have u1 := (c16 h a0 ·)
    have u2 := (c17 h a0 ·)
    have u3 := (c18 h a0 ·)
    have u4 := (c365 h a0 ·)
    have u5 := yes (c406 h a0 ·)
    have u6 := yes (c415 h a0 ·)
    have u7 := yes (c192 h · u0)
    have u8 := yes (c564 h · u1 u2 u3)
    have u9 := (c372 h u4 ·)
    have u10 := yes (c193 h u7 a1 ·)
    have u11 := (c43 h · u10)
    have u12 := (c56 h u10 ·)
    have u13 := (c57 h u10 ·)
    have u14 := (c58 h u10 ·)
    have u15 := (c677 h · u10 u11 a6 u9 a2 a4 a5)
    have u16 := yes (c409 h u10 · u5)
    have u17 := yes (c420 h u10 · u6)
    have u18 := yes (c566 h u8 · u12 u13 u14)
    have u19 := yes (c428 h u17 a3 u15 ·)
    have u20 := yes (c411 h u19 · u16)
    have u21 := yes (c568 h u19 · u18)
    have u22 := (c413 h · u20)
    exact c571 h u21 u22

theorem c682 : E m 1 1 2 → W m 509 2 0 → ¬ E m 1 0 1 → W m 505 1 0 → ¬ W m 505 3 1 → ¬ W m 403 3 2 → ¬ W m 242 3 2 → ¬ W m 210 3 2 → ¬ W m 244 3 2 → ¬ W m 468 3 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c49 h · a0)
    have u1 := (c56 h a0 ·)
    have u2 := (c57 h a0 ·)
    have u3 := (c58 h a0 ·)
    have u4 := (c59 h a0 ·)
    have u5 := (c60 h a0 ·)
    have u6 := (c61 h a0 ·)
    have u7 := yes (c458 h a3 · a2 u0)
    have u8 := (c462 h · a4 u7)
    have u9 := yes (c522 h a1 · u8)
    have u10 := yes (c523 h u9 ·)
    have u11 := (c467 h u10 ·)
    have u12 := yes (c463 h u7 u11 u8 ·)
    have u13 := (c87 h u12 ·)
    have u14 := (c88 h u12 ·)
    have u15 := (c89 h u12 ·)
    have u16 := (c90 h u12 ·)
    have u17 := (c91 h u12 ·)
    have u18 := (c92 h u12 ·)
    have u19 := (c508 h u12 a5 ·)
    have u20 := (c211 h · a8 u13 u14 u15 u16 u17 u18)
    have u21 := (c232 h · a7 u13 u14 u15 u16 u17 u18)
    have u22 := (c336 h · a6 u13 u14 u15 u16 u17 u18)
    have u23 := (c202 h · a9 u13 u14 u15)
    have u24 := (c503 h a0 u19 ·)
    have u25 := (c504 h a0 u19 ·)
    have u26 := (c210 h · u20 u1 u2 u3 u4 u5 u6)
    have u27 := (c229 h a0 u21 ·)
    have u28 := (c335 h a0 u22 ·)
    have u29 := (c200 h · u23 u1 u2 u3)
    have u30 := (c499 h · u24)
    have u31 := (c497 h · u25)
    have u32 := (c205 h · u26)
    have u33 := (c206 h · u26)
    have u34 := (c227 h · u27)
    have u35 := (c334 h · u28)
    have u36 := yes (c197 h u29 · u32 u33)
    have u37 := yes (c500 h u24 u31 · u30 u35 u34)
    exact c29 h u37 u36

theorem c683 : ¬ E m 1 2 4 → ¬ E m 1 2 3 → W m 452 1 2 → W m 484 1 2 → W m 146 1 2 → ¬ W m 505 1 2 → ¬ E m 1 1 2 → W m 505 3 2 → ¬ W m 484 3 3 → ¬ W m 484 3 2 → ¬ E m 2 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have u0 := yes (c599 h a3 · a1 a0)
    have u1 := (c602 h · a8 u0)
    have u2 := yes (c603 h u0 a9 u1 ·)
    have u3 := (c88 h · u2)
    have u4 := yes (c466 h · a7 u3 a10)
    have u5 := yes (c461 h a5 u4 · a6)
    have u6 := (c52 h u5 ·)
    have u7 := (c53 h u5 ·)
    have u8 := (c54 h u5 ·)
    have u9 := (c55 h u5 ·)
    have u10 := yes (c566 h a2 · a1 a0 u6)
    have u11 := yes (c517 h a4 · a1 a0 u6 u7 u8 u9)
    have u12 := yes (c568 h u2 · u10)
    have u13 := yes (c518 h u2 · u11)
    have u14 := yes (c571 h u12 ·)
    exact c519 h u14 u13

theorem c684 : E m 3 2 3 → ¬ E m 2 1 2 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c520 h · a2)
    have u1 := (c113 h · a0)
    have u2 := (c114 h · a0)
    have u3 := (c203 h a0 ·)
    have u4 := (c204 h a0 ·)
    have u5 := (c212 h a0 ·)
    have u6 := (c233 h a0 ·)
    have u7 := (c269 h a0 ·)
    have u8 := (c337 h a0 ·)
    have u9 := (c429 h a0 ·)
    have u10 := (c514 h a0 ·)
    have u11 := yes (c591 h a0 ·)
    have u12 := (c606 h a0 ·)
    have u13 := (c607 h a0 ·)
    have u14 := yes (c471 h · u1 u2)
    have u15 := (c195 h · u2)
    have u16 := (c470 h · u2)
    have u17 := yes (c588 h · u11 a1)
    have u18 := (c194 h · u15 a1)
    have u19 := (c464 h · u16 a1)
    have u20 := (c681 h · u18 u13 u9 u7 u4 a2)
    have u21 := yes (c453 h · a2 u20)
    have u22 := (c456 h · u19 u21)
    have u23 := yes (c521 h u0 · u22)
    have u24 := (c682 h · u23 u22 u21 u16 u10 u8 u6 u5 u3)
    have u25 := yes (c583 h · u17 u24)
    have u26 := (c193 h · u18 u24)
    have u27 := (c576 h · u25)
    have u28 := yes (c192 h u26 ·)
    have u29 := (c12 h u28 ·)
    have u30 := (c20 h u28 ·)
    have u31 := (c21 h u28 ·)
    have u32 := (c22 h u28 ·)
    have u33 := (c23 h u28 ·)
    have u34 := (c24 h u28 ·)
    have u35 := (c452 h u28 ·)
    have u36 := yes (c516 h u28 ·)
    have u37 := (c579 h · u29 u27)
    have u38 := yes (c597 h · u27 u30)
    have u39 := yes (c197 h · u27 u30 u31)
    have u40 := yes (c564 h · u27 u30 u31)
    have u41 := yes (c208 h · u27 u30 u31 u32 u33 u34)
    have u42 := (c582 h · u17 u37)
    have u43 := yes (c683 h · u42 u40 u38 u36 u35 u24 u14 u13 u12 a1)
    have u44 := (c51 h · u43)
    have u45 := (c461 h u35 · u44 u24)
    have u46 := yes (c466 h u45 u14 · a1)
    have u47 := (c87 h u46 ·)
    have u48 := (c88 h u46 ·)
    have u49 := (c89 h u46 ·)
    have u50 := (c90 h u46 ·)
    have u51 := (c91 h u46 ·)
    have u52 := (c92 h u46 ·)
    have u53 := (c202 h · u3 u47 u48 u49)
    have u54 := (c211 h · u5 u47 u48 u49 u50 u51 u52)
    have u55 := (c199 h u43 u53 u39 ·)
    have u56 := (c209 h u43 u54 u41 ·)
    have u57 := yes (c198 h u55 ·)
    exact c207 h u57 u56

theorem c685 : ¬ E m 3 1 2 → ¬ W m 505 3 2 → W m 507 2 0 → W m 505 2 0 → ¬ E m 2 0 2 → W m 507 3 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c470 h · a0)
    have u1 := yes (c471 h a1 · a0)
    have u2 := (c462 h · u0 a3)
    have u3 := (c252 h u1 · a5)
    exact c248 h a2 u3 u2 a4

theorem c686 : E m 0 4 5 → ¬ W m 470 2 1 → ¬ W m 246 2 1 → ¬ W m 246 3 2 → E m 1 2 4 → E m 2 2 3 → E m 0 1 2 → ¬ E m 1 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c70 h · a4)
    have u1 := yes (c631 h a6 ·)
    have u2 := yes (c432 h a6 ·)
    have u3 := yes (c431 h a6 ·)
    have u4 := yes (c436 h a0 ·)
    have u5 := yes (c437 h a0 ·)
    have u6 := yes (c442 h a4 · u2 u4)
    have u7 := (c441 h · a2 u3 u5)
    have u8 := (c443 h a5 a3 u6 ·)
    have u9 := yes (c641 h u1 a1 a7 · u0 u7)
    exact c440 h u9 u8 u3

theorem c687 : E m 1 2 4 → E m 2 2 3 → W m 505 1 0 → W m 507 1 0 → E m 0 1 2 → ¬ E m 1 1 2 → ¬ E m 1 0 1 → ¬ E m 2 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c99 h · a1)
    have u1 := (c87 h · a1)
    have u2 := yes (c236 h a4 ·)
    have u3 := yes (c245 h u2 ·)
    have u4 := yes (c250 h u3 ·)
    have u5 := (c235 h a4 ·)
    have u6 := (c244 h u5 · a6)
    have u7 := yes (c632 h a4 ·)
    have u8 := yes (c631 h a4 ·)
    have u9 := (c452 h a4 ·)
    have u10 := yes (c431 h a4 ·)
    have u11 := yes (c382 h a4 ·)
    have u12 := (c51 h · a0)
    have u13 := (c70 h · a0)
    have u14 := (c71 h a0 ·)
    have u15 := yes (c458 h a2 · a6 u12)
    have u16 := yes (c242 h a3 · a6 u12)
    have u17 := (c461 h u9 · u12 a5)
    have u18 := (c466 h u17 · u1 a7)
    have u19 := yes (c685 h · u18 u16 u15 u1 u4)
    have u20 := yes (c253 h u19 ·)
    have u21 := (c405 h u19 ·)
    have u22 := (c445 h u19 ·)
    have u23 := (c446 h u19 ·)
    have u24 := (c646 h u19 ·)
    have u25 := (c647 h u19 ·)
    have u26 := yes (c249 h u6 u20 ·)
    have u27 := (c79 h u26 ·)
    have u28 := (c80 h u26 ·)
    have u29 := (c81 h u26 ·)
    have u30 := (c82 h u26 ·)
    have u31 := (c83 h u26 ·)
    have u32 := (c444 h · u22 a7 u0 u27 u28 u29 u30 u31)
    have u33 := (c645 h · u24 a7 u0 u27 u28)
    have u34 := (c686 h · u33 u32 u23 a0 a1 a4 a5)
    have u35 := yes (c391 h · u34)
    have u36 := yes (c637 h · u34)
    have u37 := yes (c396 h a0 · u11 u35)
    have u38 := yes (c640 h a0 · u7 u36)
    have u39 := (c402 h a1 u21 u37 ·)
    have u40 := (c644 h a1 u25 u38 ·)
    have u41 := (c639 h · u40 u8)
    have u42 := yes (c641 h u8 u33 a5 u41 u13 ·)
    have u43 := (c73 h u42 ·)
    have u44 := (c441 h u42 u32 u10 ·)
    have u45 := (c399 h · u39 u14 u43)
    have u46 := (c435 h · u44)
    have u47 := (c387 h · u45)
    exact c390 h u45 u47 u46

theorem c688 : ¬ E m 1 2 3 → W m 505 1 0 → W m 507 1 0 → E m 0 1 2 → ¬ E m 1 1 2 → ¬ E m 1 0 1 → ¬ W m 500 3 2 → ¬ E m 2 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c23 h a3 ·)
    have u1 := (c22 h a3 ·)
    have u2 := (c21 h a3 ·)
    have u3 := (c20 h a3 ·)
    have u4 := (c19 h a3 ·)
    have u5 := (c24 h a3 ·)
    have u6 := yes (c219 h · u4 u3 u2 u1 u0 u5)
    have u7 := yes (c564 h · u4 u3 u2)
    have u8 := yes (c597 h · u4 u3)
    have u9 := yes (c447 h · u4)
    have u10 := (c533 h a3 ·)
    have u11 := (c14 h a3 ·)
    have u12 := yes (c448 h u9 · a0)
    have u13 := yes (c449 h u12 a6 ·)
    have u14 := (c105 h u13 ·)
    have u15 := (c687 h · u13 a1 a2 a3 a4 a5 a7)
    have u16 := yes (c599 h u8 · a0 u15)
    have u17 := yes (c602 h u13 · u16)
    have u18 := yes (c608 h u17 ·)
    have u19 := (c116 h u18 ·)
    have u20 := (c117 h u18 ·)
    have u21 := (c226 h u18 ·)
    have u22 := yes (c546 h u18 ·)
    have u23 := (c570 h u18 ·)
    have u24 := yes (c664 h · u19 u20)
    have u25 := (c224 h u13 u21 ·)
    have u26 := (c567 h u13 u23 ·)
    have u27 := yes (c566 h u7 u26 a0 u15 ·)
    have u28 := (c74 h u27 ·)
    have u29 := (c75 h u27 ·)
    have u30 := (c223 h u27 u25 u6 ·)
    have u31 := (c215 h · u30)
    have u32 := (c216 h · u30)
    have u33 := (c217 h · u30)
    have u34 := (c218 h · u30)
    have u35 := yes (c220 h u30 u33 u34 ·)
    have u36 := (c661 h · u31 u32)
    have u37 := (c37 h · u35)
    have u38 := (c662 h u36 · u28 u29)
    have u39 := (c536 h · u37 u11 u2 u31 u32)
    have u40 := yes (c663 h u38 u24 u14 ·)
    have u41 := (c539 h u27 · u10 u39)
    exact c543 h u40 u22 u41

theorem c689 : E m 0 1 2 → ¬ E m 1 1 2 → ¬ E m 1 0 1 → ¬ E m 2 1 2 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c684 h · a3 a4)
    have u1 := (c450 h · u0)
    have u2 := (c12 h a0 ·)
    have u3 := (c15 h · a0)
    have u4 := (c19 h a0 ·)
    have u5 := (c235 h a0 ·)
    have u6 := (c125 h · u2 u4)
    have u7 := yes (c237 h · a4 u3)
    have u8 := yes (c453 h · a4 u3)
    have u9 := (c244 h u5 · a2)
    have u10 := yes (c688 h · u8 u7 a0 a1 a2 u1 a3)
    have u11 := (c50 h · u10)
    have u12 := (c64 h · u10)
    have u13 := (c128 h u10 · u6)
    have u14 := yes (c680 h a3 a1 u13 ·)
    have u15 := (c187 h u14 ·)
    have u16 := yes (c253 h u14 ·)
    have u17 := (c380 h u14 ·)
    have u18 := (c544 h u14 ·)
    have u19 := (c669 h u14 ·)
    have u20 := yes (c249 h u9 u16 ·)
    have u21 := (c668 h u20 u19 ·)
    have u22 := (c375 h u20 u17 ·)
    have u23 := (c176 h u20 u15 ·)
    have u24 := (c541 h u20 u18 ·)
    have u25 := (c371 h · u22 a2 u11 u12)
    have u26 := yes (c367 h u25 a4 u3 ·)
    have u27 := yes (c151 h u26 ·)
    have u28 := yes (c531 h u26 ·)
    have u29 := yes (c665 h u26 ·)
    have u30 := yes (c170 h u27 u23 a2 u11 u12 ·)
    have u31 := (c538 h u30 u24 u28 ·)
    have u32 := (c667 h u30 u21 u29 ·)
    have u33 := yes (c535 h u31 ·)
    exact c666 h u33 u32

theorem c690 : ¬ E m 0 2 3 → E m 1 0 2 → E m 0 4 5 → ¬ W m 500 3 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c52 h a1 ·)
    have u1 := (c51 h a1 ·)
    have u2 := (c50 h a1 ·)
    have u3 := (c39 h · a2)
    have u4 := (c35 h · a2)
    have u5 := yes (c447 h · a0)
    have u6 := yes (c597 h · a0 u4)
    have u7 := yes (c564 h · a0 u4 u3)
    have u8 := yes (c448 h u5 · u2)
    have u9 := yes (c599 h u6 · u2 u1)
    have u10 := yes (c566 h u7 · u2 u1 u0)
    have u11 := yes (c449 h u8 a3 ·)
    have u12 := yes (c602 h u11 · u9)
    have u13 := yes (c567 h u11 · u10)
    have u14 := yes (c608 h u12 ·)
    exact c570 h u14 u13

theorem c691 : E m 0 2 3 → E m 0 4 5 → ¬ W m 470 2 1 → ¬ W m 498 2 1 → ¬ E m 0 1 2 → ¬ E m 1 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c38 h · a1)
    have u1 := (c33 h · a1)
    have u2 := (c29 h · a0)
    have u3 := yes (c634 h a0 ·)
    have u4 := yes (c678 h a0 ·)
    have u5 := yes (c635 h · a4 u2 u1 u0)
    have u6 := yes (c130 h u4 a3 a5 ·)
    exact c638 h u6 a2 u5 u3

theorem c692 : ¬ E m 0 1 3 → E m 0 4 5 → ¬ W m 474 2 1 → ¬ W m 498 2 1 → ¬ E m 0 1 2 → ¬ E m 1 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c40 h · a1)
    have u1 := (c36 h · a1)
    have u2 := yes (c390 h · u1 u0)
    have u3 := (c38 h · a1)
    have u4 := (c33 h · a1)
    have u5 := yes (c123 h · a4 a0)
    have u6 := yes (c389 h · a4 a0 u4 u3)
    have u7 := yes (c130 h u5 a3 a5 ·)
    exact c392 h u7 a2 u6 u2

theorem c693 : E m 0 4 5 → ¬ W m 470 2 1 → ¬ W m 474 2 1 → ¬ W m 498 2 1 → ¬ W m 507 2 0 → ¬ W m 485 2 0 → ¬ W m 485 3 2 → ¬ E m 0 1 2 → ¬ E m 1 1 2 → ¬ E m 1 0 1 → ¬ W m 500 3 2 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    have u0 := (c35 h · a0)
    have u1 := (c36 h · a0)
    have u2 := (c40 h · a0)
    have u3 := yes (c388 h a0 ·)
    have u4 := yes (c390 h · u1 u2)
    have u5 := (c691 h · a0 a1 a3 a7 a8)
    have u6 := yes (c447 h · u5)
    have u7 := yes (c293 h · u5 u0)
    have u8 := (c690 h u5 · a0 a10)
    have u9 := (c242 h · a4 a9 u8)
    have u10 := yes (c237 h u9 a11 ·)
    have u11 := yes (c284 h u10 ·)
    have u12 := yes (c692 h · a0 a2 a3 a7 a8)
    have u13 := yes (c383 h u12 ·)
    have u14 := (c392 h · a2 u13 u4)
    have u15 := (c394 h · a2 u13 u3)
    have u16 := yes (c398 h u13 a2 a8 u14 · u15)
    have u17 := (c69 h · u16)
    have u18 := (c70 h u16 ·)
    have u19 := yes (c305 h u11 a5 a9 u8 · u17)
    have u20 := (c64 h u19 ·)
    have u21 := yes (c299 h u19 · u11)
    have u22 := yes (c448 h u6 · u20)
    have u23 := yes (c307 h u7 · u20 u18)
    have u24 := (c313 h · a6 u23 u21)
    exact c449 h u22 a10 u24

theorem c694 : ¬ E m 1 0 2 → ¬ E m 1 3 5 → ¬ E m 1 2 5 → W m 470 1 3 → ¬ E m 0 2 3 → W m 470 1 4 → W m 469 1 4 → ¬ W m 507 2 0 → ¬ W m 469 2 0 → ¬ W m 485 2 0 → ¬ W m 470 3 2 → ¬ E m 1 0 1 → ¬ W m 500 3 2 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
    have u0 := yes (c447 h · a4)
    have u1 := (c242 h · a7 a11 a0)
    have u2 := yes (c237 h u1 a13 ·)
    have u3 := (c17 h u2 ·)
    have u4 := (c18 h u2 ·)
    have u5 := yes (c284 h u2 ·)
    have u6 := yes (c614 h u2 ·)
    have u7 := yes (c636 h · a4 u3 u4)
    have u8 := (c618 h · a8 u6 a6)
    have u9 := yes (c305 h u5 a9 a11 a0 · u8)
    have u10 := (c64 h u9 ·)
    have u11 := (c65 h u9 ·)
    have u12 := yes (c448 h u0 · u10)
    have u13 := yes (c643 h a3 · u11 a1)
    have u14 := yes (c449 h u12 a12 ·)
    have u15 := (c644 h u14 a10 · u13)
    have u16 := (c640 h · u15 u7 a5)
    exact c642 h u7 u15 u10 u16 a2

theorem c695 : E m 0 0 2 → E m 1 0 2 → ¬ W m 485 2 0 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c284 h a0 ·)
    have u1 := yes (c285 h a0 ·)
    exact c298 h a1 a2 u0 u1

theorem c696 : W m 485 1 0 → E m 2 2 3 → E m 1 0 2 → ¬ E m 1 2 5 → W m 214 1 3 → W m 489 1 3 → ¬ E m 0 2 3 → ¬ E m 0 0 3 → ¬ W m 485 2 0 → ¬ W m 214 3 2 → ¬ W m 489 3 2 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    have u0 := (c695 h · a2 a8)
    have u1 := (c55 h a2 ·)
    have u2 := (c54 h a2 ·)
    have u3 := (c53 h a2 ·)
    have u4 := (c51 h a2 ·)
    have u5 := (c50 h a2 ·)
    have u6 := (c288 h · a0)
    have u7 := (c298 h a2 a8 a0 ·)
    have u8 := yes (c156 h · a11 u0 a7 u6)
    have u9 := yes (c293 h u7 a6 ·)
    have u10 := yes (c163 h a2 · u8)
    have u11 := yes (c525 h u9 ·)
    have u12 := yes (c526 h u9 ·)
    have u13 := (c179 h a1 a10 u10 ·)
    have u14 := yes (c528 h u11 · u5 u4 a3 u3 u2 u1)
    have u15 := yes (c175 h a5 u13 ·)
    have u16 := (c529 h a1 a9 u14 ·)
    exact c527 h u15 u16 a4 u12

theorem c697 : E m 0 1 3 → W m 470 1 4 → W m 469 1 4 → W m 474 1 4 → ¬ W m 474 2 1 → ¬ W m 507 2 0 → ¬ W m 469 2 0 → ¬ W m 485 2 0 → ¬ W m 470 3 2 → ¬ W m 473 3 2 → ¬ W m 214 3 2 → ¬ W m 403 3 2 → ¬ W m 489 3 2 → ¬ E m 1 1 2 → ¬ E m 1 0 1 → ¬ W m 500 3 2 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
    have u0 := (c26 h · a0)
    have u1 := (c29 h a0 ·)
    have u2 := yes (c154 h a0 ·)
    have u3 := yes (c383 h a0 ·)
    have u4 := yes (c384 h a0 ·)
    have u5 := yes (c498 h a0 ·)
    have u6 := yes (c524 h a0 ·)
    have u7 := yes (c534 h a0 ·)
    have u8 := yes (c633 h a0 ·)
    have u9 := yes (c447 h · u1)
    have u10 := (c392 h · a4 u3 u4)
    have u11 := (c393 h · a4 u3 a3)
    have u12 := yes (c398 h u3 a4 a13 u10 u11 ·)
    have u13 := (c72 h u12 ·)
    have u14 := (c73 h u12 ·)
    have u15 := yes (c694 h · u14 u13 u8 u1 a1 a2 a5 a6 a7 a8 a14 a15 a16)
    have u16 := (c50 h u15 ·)
    have u17 := yes (c448 h u9 · u16)
    have u18 := yes (c449 h u17 a15 ·)
    have u19 := (c695 h · u15 a7)
    have u20 := (c696 h · u18 u15 u13 u6 u2 u1 u0 a7 a10 a12 a16)
    have u21 := yes (c291 h u20 a16 u19 u0 ·)
    have u22 := yes (c495 h u21 ·)
    have u23 := yes (c496 h u21 ·)
    have u24 := yes (c532 h u21 ·)
    have u25 := yes (c501 h u15 · u22)
    have u26 := yes (c537 h u15 · u24)
    have u27 := (c511 h u18 a11 u25 ·)
    have u28 := (c542 h u18 a9 u26 ·)
    have u29 := (c507 h · u27 u5 u23)
    exact c540 h u7 u28 u29 u14

theorem c698 : E m 0 0 4 → E m 2 2 3 → ¬ E m 0 2 3 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → ¬ E m 1 2 3 → ¬ W m 492 3 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c31 h a0 ·)
    have u1 := (c32 h a0 ·)
    have u2 := yes (c650 h · a2 u0)
    have u3 := yes (c651 h · u1)
    have u4 := yes (c654 h u2 · a5 a3)
    have u5 := yes (c655 h u3 · a4)
    exact c656 h a1 a6 u4 u5

theorem c699 : E m 0 0 3 → E m 2 2 3 → E m 1 0 2 → E m 1 1 3 → ¬ W m 489 3 2 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c151 h a0 ·)
    have u1 := yes (c152 h a0 ·)
    have u2 := yes (c163 h a2 · u0)
    have u3 := yes (c166 h a3 · u1)
    exact c179 h a1 a4 u2 u3

theorem c700 : ¬ E m 0 2 3 → E m 1 0 2 → E m 1 1 3 → ¬ W m 485 2 0 → ¬ W m 492 3 2 → ¬ W m 489 3 2 → ¬ W m 500 3 2 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c695 h · a1 a3)
    have u1 := (c51 h a1 ·)
    have u2 := (c67 h a2 ·)
    have u3 := (c66 h a2 ·)
    have u4 := yes (c447 h · a0)
    have u5 := yes (c448 h u4 · u3)
    have u6 := yes (c449 h u5 a6 ·)
    have u7 := (c698 h · u6 a0 u1 u2 u3 a4)
    have u8 := (c699 h · u6 a1 a2 a5)
    have u9 := yes (c156 h · a7 u0 u8 u7)
    have u10 := yes (c291 h · a7 u0 u8 u7)
    have u11 := yes (c163 h a1 · u9)
    have u12 := (c298 h a1 a3 u10 ·)
    have u13 := (c179 h u6 a5 u11 ·)
    have u14 := yes (c293 h u12 a0 ·)
    have u15 := (c166 h a2 u13 ·)
    have u16 := (c34 h u14 ·)
    exact c159 h u15 u16

theorem c701 : E m 0 2 3 → E m 1 1 3 → ¬ E m 0 1 3 → ¬ W m 246 2 1 → ¬ W m 474 2 1 → ¬ E m 0 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c386 h a0 ·)
    have u1 := yes (c434 h a0 ·)
    have u2 := (c392 h a1 a4 · u0)
    have u3 := (c439 h a1 a3 · u1)
    have u4 := (c385 h · u2)
    have u5 := yes (c389 h u2 a5 a2 u4 ·)
    exact c433 h u5 u3

theorem c702 : ¬ E m 1 1 2 → ¬ E m 1 0 1 → ¬ E m 2 1 2 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c520 h · a3)
    have u1 := yes (c521 h u0 · a1)
    have u2 := (c684 h · a2 a3)
    have u3 := (c450 h · u2)
    have u4 := (c689 h · a0 a1 a2 a3)
    have u5 := (c124 h · u4)
    have u6 := yes (c238 h · u4)
    have u7 := (c132 h u5 · a0)
    have u8 := yes (c243 h u6 · a0)
    have u9 := yes (c680 h a2 a0 u7 ·)
    have u10 := (c109 h · u9)
    have u11 := (c112 h · u9)
    have u12 := (c115 h u9 ·)
    have u13 := (c139 h u9 ·)
    have u14 := (c188 h u9 ·)
    have u15 := (c318 h u9 ·)
    have u16 := (c319 h u9 ·)
    have u17 := (c404 h u9 ·)
    have u18 := (c445 h u9 ·)
    have u19 := (c513 h u9 ·)
    have u20 := (c530 h u9 ·)
    have u21 := (c545 h u9 ·)
    have u22 := (c622 h u9 ·)
    have u23 := (c646 h u9 ·)
    have u24 := (c647 h u9 ·)
    have u25 := (c523 h · u10)
    have u26 := (c255 h · u10 u11)
    have u27 := (c659 h · u2 u12)
    have u28 := yes (c522 h u1 u25 ·)
    have u29 := (c78 h u28 ·)
    have u30 := (c79 h u28 ·)
    have u31 := (c80 h u28 ·)
    have u32 := (c81 h u28 ·)
    have u33 := (c82 h u28 ·)
    have u34 := (c83 h u28 ·)
    have u35 := (c308 h u28 u15 ·)
    have u36 := (c620 h u28 u22 ·)
    have u37 := (c247 h u28 u26 · u8)
    have u38 := (c136 h · u13 a2 u29)
    have u39 := (c403 h · u17 a2 u29 u30 u31)
    have u40 := (c444 h · u18 a2 u29 u30 u31 u32 u33 u34)
    have u41 := (c645 h · u23 a2 u29 u30 u31)
    have u42 := (c693 h · u41 u39 u38 u37 u35 u16 u4 a0 a1 u3 a3)
    have u43 := yes (c391 h · u42)
    have u44 := yes (c617 h · u42)
    have u45 := yes (c637 h · u42)
    have u46 := (c697 h · u45 u44 u43 u39 u37 u36 u35 u24 u21 u20 u19 u14 a0 a1 u3 a3)
    have u47 := yes (c123 h · u4 u46)
    have u48 := yes (c130 h u47 u38 a0 ·)
    have u49 := (c63 h · u48)
    have u50 := (c701 h · u48 u46 u40 u39 u4)
    have u51 := (c700 h u50 · u48 u35 u27 u14 u3 a3)
    have u52 := (c242 h · u37 a1 u51)
    have u53 := yes (c237 h u52 a3 ·)
    have u54 := yes (c284 h u53 ·)
    have u55 := yes (c614 h u53 ·)
    have u56 := yes (c305 h u54 u35 a1 u51 u49 ·)
    exact c618 h u56 u36 u55 u44

theorem c703 : E m 0 0 2 → W m 503 2 3 → ¬ W m 485 3 2 → ¬ E m 0 2 3 → E m 2 2 3 → ¬ E m 0 1 3 → E m 1 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c56 h a6 ·)
    have u1 := (c47 h a6 ·)
    have u2 := (c3 h a0 ·)
    have u3 := yes (c284 h a0 ·)
    have u4 := yes (c285 h a0 ·)
    have u5 := (c474 h · u2 a5 a3)
    have u6 := yes (c300 h a6 · u4)
    have u7 := yes (c477 h u5 a1 · u1 u0)
    have u8 := (c313 h a4 a2 u6 ·)
    exact c299 h u7 u8 u3

theorem c704 : W m 485 1 0 → ¬ W m 489 2 0 → W m 503 2 3 → ¬ W m 485 3 2 → ¬ E m 0 2 3 → E m 2 2 3 → ¬ E m 0 1 3 → E m 1 1 2 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c703 h · a2 a3 a4 a5 a6 a7)
    have u1 := (c56 h a7 ·)
    have u2 := (c47 h a7 ·)
    have u3 := (c286 h · a0)
    have u4 := (c288 h · a0)
    have u5 := (c474 h · u3 a6 a4)
    have u6 := yes (c156 h · a8 u0 u3 u4)
    have u7 := yes (c477 h u5 a2 · u2 u1)
    have u8 := (c164 h u7 a1 u6 ·)
    have u9 := yes (c299 h u7 · a0)
    have u10 := yes (c159 h u8 ·)
    have u11 := (c313 h a5 a3 · u9)
    have u12 := (c34 h · u10)
    have u13 := (c300 h a7 u11 ·)
    exact c293 h u13 a4 u12

theorem c705 : E m 1 0 3 → ¬ W m 485 1 0 → ¬ E m 0 0 2 → ¬ W m 489 2 0 → ¬ W m 492 3 2 → ¬ E m 0 2 3 → E m 2 2 3 → E m 1 1 2 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c57 h a7 ·)
    have u1 := (c56 h a7 ·)
    have u2 := (c65 h a0 ·)
    have u3 := (c698 h · a6 a5 u0 u2 u1 a4)
    have u4 := yes (c291 h a1 a8 a2 · u3)
    have u5 := yes (c151 h u4 ·)
    have u6 := yes (c152 h u4 ·)
    exact c164 h a0 a3 u5 u6

theorem c706 : ¬ E m 0 2 3 → W m 498 1 1 → ¬ E m 1 0 1 → ¬ E m 2 1 2 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c702 h · a2 a3 a4)
    have u1 := (c118 h · a1)
    have u2 := (c120 h · a1)
    have u3 := yes (c577 h · u1 u2)
    have u4 := yes (c581 h u0 · u3)
    have u5 := (c684 h · a3 a4)
    have u6 := (c140 h · u5)
    have u7 := yes (c126 h u0 · a1)
    have u8 := yes (c137 h u7 u6 ·)
    have u9 := yes (c586 h u8 · u4)
    have u10 := (c99 h · u8)
    have u11 := (c56 h u0 ·)
    have u12 := (c49 h · u0)
    have u13 := (c47 h u0 ·)
    have u14 := yes (c520 h · a4)
    have u15 := yes (c521 h u14 · a2)
    have u16 := yes (c578 h · a0)
    have u17 := yes (c580 h u0 · u3 u16)
    have u18 := yes (c587 h u17 · a3 u10)
    have u19 := (c590 h · u18 u9)
    have u20 := yes (c593 h u18 · u19)
    have u21 := (c109 h · u20)
    have u22 := (c115 h u20 ·)
    have u23 := (c187 h u20 ·)
    have u24 := (c319 h u20 ·)
    have u25 := yes (c483 h u20 ·)
    have u26 := (c544 h u20 ·)
    have u27 := (c669 h u20 ·)
    have u28 := (c523 h · u21)
    have u29 := (c659 h · u5 u22)
    have u30 := yes (c481 h u8 u25 ·)
    have u31 := yes (c522 h u15 u28 ·)
    have u32 := (c176 h u31 u23 ·)
    have u33 := (c541 h u31 u26 ·)
    have u34 := (c668 h u31 u27 ·)
    have u35 := (c703 h · u30 u24 a0 u8 u2 u0)
    have u36 := (c704 h · u32 u30 u24 a0 u8 u2 u0 a4)
    have u37 := (c705 h · u36 u35 u32 u29 a0 u8 u0 a4)
    have u38 := yes (c477 h · u30 u37 u13 u11)
    have u39 := yes (c474 h u38 · u2 a0)
    have u40 := yes (c151 h u39 ·)
    have u41 := yes (c531 h u39 ·)
    have u42 := yes (c665 h u39 ·)
    have u43 := yes (c170 h u40 u32 a2 u12 u37 ·)
    have u44 := (c538 h u43 u33 u41 ·)
    have u45 := (c667 h u43 u34 u42 ·)
    have u46 := yes (c535 h u44 ·)
    exact c666 h u46 u45

theorem c707 : W m 498 1 1 → ¬ E m 1 0 1 → ¬ E m 2 1 2 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c702 h · a1 a2 a3)
    have u1 := (c57 h u0 ·)
    have u2 := (c56 h u0 ·)
    have u3 := (c49 h · u0)
    have u4 := (c454 h · a3)
    have u5 := (c460 h u4 · a1)
    have u6 := (c684 h · a2 a3)
    have u7 := (c140 h · u6)
    have u8 := (c118 h · a0)
    have u9 := yes (c126 h u0 · a0)
    have u10 := yes (c238 h · u8)
    have u11 := yes (c137 h u9 u7 ·)
    have u12 := yes (c241 h u0 · u10)
    have u13 := (c87 h · u11)
    have u14 := yes (c250 h u12 ·)
    have u15 := yes (c706 h · a0 a1 a2 a3)
    have u16 := (c16 h · u15)
    have u17 := (c27 h · u15)
    have u18 := yes (c648 h u15 ·)
    have u19 := yes (c649 h u15 ·)
    have u20 := yes (c237 h · a3 u16)
    have u21 := yes (c453 h · a3 u16)
    have u22 := (c455 h · u16 u8)
    have u23 := yes (c367 h · a3 u16 u17)
    have u24 := yes (c654 h u18 · u2 u1)
    have u25 := yes (c242 h u20 · a1 u3)
    have u26 := yes (c458 h u21 · a1 u3)
    have u27 := (c457 h u0 · u4 u22)
    have u28 := (c466 h u27 · u13 a2)
    have u29 := yes (c685 h · u28 u25 u26 u13 u14)
    have u30 := yes (c469 h u29 · u28)
    have u31 := (c115 h u29 ·)
    have u32 := (c380 h u29 ·)
    have u33 := yes (c465 h u5 u30 ·)
    have u34 := (c659 h · u6 u31)
    have u35 := (c375 h u33 u32 ·)
    have u36 := (c656 h u11 u34 u24 ·)
    have u37 := yes (c371 h u23 u35 a1 u3 ·)
    have u38 := yes (c655 h u19 u36 ·)
    exact c65 h u37 u38

theorem c708 : E m 2 0 1 → ¬ E m 0 0 3 → E m 1 0 3 → W m 505 2 0 → ¬ E m 0 0 2 → ¬ E m 0 2 3 → E m 1 1 2 → ¬ E m 3 2 3 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := yes (c473 h · a8 a4 a1)
    have u1 := yes (c475 h a2 · u0)
    have u2 := (c65 h a2 ·)
    have u3 := (c450 h · a7)
    have u4 := (c56 h a6 ·)
    have u5 := yes (c447 h · a5)
    have u6 := yes (c448 h u5 · u4)
    have u7 := yes (c449 h u6 u3 ·)
    have u8 := (c57 h a6 ·)
    have u9 := yes (c462 h a0 · a3)
    have u10 := yes (c470 h u9 ·)
    have u11 := (c115 h u10 ·)
    have u12 := (c187 h u10 ·)
    have u13 := (c319 h u10 ·)
    have u14 := (c659 h · a7 u11)
    have u15 := (c176 h a0 u12 ·)
    have u16 := (c698 h · u7 a5 u8 u2 u4 u14)
    have u17 := yes (c705 h a2 · a4 u15 u14 a5 u7 a6 a8)
    have u18 := yes (c156 h · a8 a4 a1 u16)
    have u19 := yes (c704 h u17 u15 u1 u13 a5 u7 · a6 a8)
    have u20 := (c164 h a2 u15 u18 ·)
    exact c154 h u19 u20

theorem c709 : ¬ E m 2 0 1 → W m 505 2 0 → ¬ E m 2 0 2 → W m 509 2 0 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c522 h a3 · a0)
    have u1 := yes (c463 h a1 · a0 a2)
    have u2 := yes (c523 h u0 ·)
    exact c467 h u2 u1

theorem c710 : E m 1 0 3 → E m 2 0 1 → W m 505 2 0 → ¬ E m 0 0 2 → ¬ E m 0 2 3 → E m 1 1 2 → ¬ E m 3 2 3 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := yes (c462 h a1 · a2)
    have u1 := yes (c470 h u0 ·)
    have u2 := (c187 h u1 ·)
    have u3 := (c176 h a1 u2 ·)
    have u4 := (c115 h u1 ·)
    have u5 := (c659 h · a6 u4)
    have u6 := (c450 h · a6)
    have u7 := (c56 h a5 ·)
    have u8 := yes (c447 h · a4)
    have u9 := yes (c448 h u8 · u7)
    have u10 := yes (c449 h u9 u6 ·)
    have u11 := yes (c708 h a1 · a0 a2 a3 a4 a5 a6 a7)
    have u12 := yes (c705 h a0 · a3 u3 u5 a4 u10 a5 a7)
    exact c286 h u11 u12

theorem c711 : ¬ E m 0 0 2 → ¬ E m 1 0 1 → ¬ E m 2 1 2 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c684 h · a2 a3)
    have u1 := (c450 h · u0)
    have u2 := yes (c702 h · a1 a2 a3)
    have u3 := (c56 h u2 ·)
    have u4 := (c707 h · a1 a2 a3)
    have u5 := (c678 h · u4)
    have u6 := yes (c447 h · u5)
    have u7 := yes (c448 h u6 · u3)
    have u8 := yes (c449 h u7 u1 ·)
    have u9 := (c99 h · u8)
    have u10 := (c87 h · u8)
    have u11 := (c49 h · u2)
    have u12 := yes (c520 h · a3)
    have u13 := yes (c521 h u12 · a1)
    have u14 := yes (c453 h · a3 a0)
    have u15 := yes (c458 h u14 · a1 u11)
    have u16 := yes (c709 h · u15 u10 u13)
    have u17 := (c79 h u16 ·)
    have u18 := (c80 h u16 ·)
    have u19 := (c81 h u16 ·)
    have u20 := (c82 h u16 ·)
    have u21 := (c83 h u16 ·)
    have u22 := yes (c462 h u16 · u15)
    have u23 := yes (c470 h u22 ·)
    have u24 := (c380 h u23 ·)
    have u25 := (c445 h u23 ·)
    have u26 := (c375 h u16 u24 ·)
    have u27 := (c444 h · u25 a2 u9 u17 u18 u19 u20 u21)
    have u28 := (c710 h · u16 u15 a0 u5 u2 u0 a3)
    have u29 := (c371 h · u26 a1 u11 u28)
    have u30 := yes (c367 h u29 a3 a0 ·)
    have u31 := (c26 h u30 ·)
    have u32 := yes (c123 h u4 · u31)
    have u33 := yes (c431 h u32 ·)
    have u34 := yes (c432 h u32 ·)
    exact c438 h u2 u27 u33 u34

theorem c712 : ¬ E m 1 0 1 → ¬ E m 2 1 2 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2
    have u0 := (c684 h · a1 a2)
    have u1 := (c450 h · u0)
    have u2 := yes (c702 h · a0 a1 a2)
    have u3 := (c56 h u2 ·)
    have u4 := (c707 h · a0 a1 a2)
    have u5 := (c678 h · u4)
    have u6 := yes (c447 h · u5)
    have u7 := yes (c448 h u6 · u3)
    have u8 := yes (c449 h u7 u1 ·)
    have u9 := yes (c711 h · a0 a1 a2)
    have u10 := yes (c339 h u9 ·)
    have u11 := yes (c415 h u9 ·)
    have u12 := yes (c344 h u2 · u10)
    have u13 := yes (c420 h u2 · u11)
    have u14 := yes (c348 h u8 · u12)
    have u15 := yes (c426 h u8 · u13)
    have u16 := (c351 h · u14)
    exact c430 h u15 u16

theorem c713 : E m 2 2 3 → W m 474 2 1 → W m 474 1 3 → W m 489 1 3 → ¬ W m 474 3 1 → ¬ W m 485 3 1 → ¬ W m 489 3 2 → W m 485 2 1 → W m 485 1 2 → W m 489 1 2 → ¬ E m 2 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have u0 := (c99 h · a0)
    have u1 := yes (c315 h a7 a5 a10 u0 ·)
    have u2 := (c312 h u1 a5 a7 ·)
    have u3 := (c401 h u1 a4 a1 ·)
    have u4 := (c304 h · u2 a8)
    have u5 := (c397 h · u3 a2)
    have u6 := yes (c175 h a3 · u5)
    have u7 := (c179 h a0 a6 · u6)
    have u8 := yes (c173 h a9 u7 · u4)
    exact c167 h u8 u7 a9 a3

theorem c714 : E m 0 1 3 → ¬ W m 474 3 1 → ¬ W m 485 3 1 → ¬ W m 489 3 2 → W m 485 2 1 → W m 485 1 2 → W m 489 1 2 → W m 500 1 2 → ¬ E m 1 1 5 → ¬ E m 1 1 4 → ¬ E m 1 1 3 → ¬ E m 1 1 2 → ¬ W m 500 3 2 → ¬ E m 2 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
    have u0 := yes (c154 h a0 ·)
    have u1 := yes (c383 h a0 ·)
    have u2 := yes (c384 h a0 ·)
    have u3 := yes (c398 h u1 · a11 a10 a9 a8)
    have u4 := (c713 h · u3 u2 u0 a1 a2 a3 a4 a5 a6 a13)
    have u5 := (c449 h · a12 u4)
    have u6 := yes (c448 h a7 u5 ·)
    have u7 := yes (c302 h u6 · a5)
    have u8 := yes (c167 h u6 · a6 u0)
    have u9 := (c310 h · a2 a4 u7)
    have u10 := yes (c184 h u8 a3 u4 ·)
    have u11 := yes (c315 h a4 a2 a13 u9 ·)
    exact c106 h u11 u10

theorem c715 : E m 0 0 2 → ¬ E m 0 2 3 → E m 1 0 1 → ¬ W m 500 3 2 → ¬ E m 2 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c447 h · a1)
    have u1 := (c46 h a2 ·)
    have u2 := (c45 h a2 ·)
    have u3 := (c44 h a2 ·)
    have u4 := (c43 h a2 ·)
    have u5 := (c42 h a2 ·)
    have u6 := (c3 h a0 ·)
    have u7 := (c15 h a0 ·)
    have u8 := yes (c150 h a0 ·)
    have u9 := yes (c284 h a0 ·)
    have u10 := yes (c285 h a0 ·)
    have u11 := (c124 h · u7)
    have u12 := yes (c296 h a2 · u9)
    have u13 := (c132 h u11 · u4)
    have u14 := yes (c680 h a4 u4 u13 ·)
    have u15 := (c139 h u14 ·)
    have u16 := (c188 h u14 ·)
    have u17 := (c318 h u14 ·)
    have u18 := (c404 h u14 ·)
    have u19 := yes (c482 h u14 ·)
    have u20 := (c714 h · u18 u17 u16 u12 u10 u8 u0 u1 u2 u3 u4 a3 a4)
    have u21 := yes (c123 h · u7 u20)
    have u22 := (c474 h · u6 u20 a1)
    have u23 := yes (c130 h u21 · u4 u3)
    have u24 := yes (c136 h u23 u15 a4 ·)
    have u25 := yes (c479 h u24 u19 ·)
    have u26 := (c310 h u24 u17 u12 ·)
    have u27 := yes (c477 h u22 u25 u5 u3 ·)
    exact c302 h u27 u26 u10

theorem c716 : W m 485 1 0 → E m 2 1 3 → E m 1 2 3 → ¬ W m 497 3 1 → ¬ W m 485 3 2 → ¬ W m 485 3 1 → ¬ E m 0 0 2 → ¬ E m 0 2 3 → E m 1 0 1 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c104 h a1 ·)
    have u1 := (c103 h a1 ·)
    have u2 := (c102 h a1 ·)
    have u3 := (c101 h a1 ·)
    have u4 := (c100 h a1 ·)
    have u5 := yes (c676 h a0 a6 a8 a9 a3 a4 ·)
    have u6 := yes (c296 h a8 · a0)
    have u7 := yes (c430 h u5 ·)
    have u8 := (c310 h a1 a5 u6 ·)
    have u9 := (c673 h u7 ·)
    have u10 := (c302 h a2 u8 ·)
    have u11 := (c672 h · u9 u4 u3 u2 u1 u0)
    have u12 := yes (c293 h u10 a7 ·)
    have u13 := (c671 h a2 u11 ·)
    exact c670 h u12 u13

theorem c717 : ¬ W m 485 1 2 → W m 485 2 3 → ¬ E m 2 0 1 → ¬ E m 0 1 3 → E m 1 2 3 → ¬ W m 507 3 0 → ¬ W m 469 3 2 → W m 507 1 0 → ¬ E m 0 2 3 → E m 1 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c289 h · a0)
    have u1 := yes (c293 h a0 a8 ·)
    have u2 := yes (c303 h a4 a1 a0 ·)
    have u3 := yes (c238 h · u0)
    have u4 := yes (c616 h u1 ·)
    have u5 := yes (c294 h u2 · a3 a8)
    have u6 := yes (c240 h a9 · a7 u3)
    have u7 := yes (c615 h u5 ·)
    have u8 := yes (c248 h u6 a5 a2 ·)
    have u9 := yes (c619 h a4 · u4 u7)
    exact c621 h u8 a6 u9

theorem c718 : E m 2 1 3 → ¬ E m 0 1 3 → E m 1 2 3 → ¬ W m 507 3 0 → W m 485 3 3 → ¬ W m 469 3 2 → ¬ W m 497 3 1 → ¬ W m 485 3 2 → ¬ W m 485 3 1 → ¬ E m 0 0 2 → ¬ E m 0 2 3 → E m 1 0 1 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    have u0 := yes (c237 h · a12 a9)
    have u1 := (c292 h · a12)
    have u2 := (c78 h · a0)
    have u3 := (c100 h a0 ·)
    have u4 := (c101 h a0 ·)
    have u5 := (c102 h a0 ·)
    have u6 := (c103 h a0 ·)
    have u7 := (c716 h · a0 a2 a6 a7 a8 a9 a10 a11 a12)
    have u8 := (c297 h a11 · u7 u1)
    have u9 := yes (c311 h a0 a4 u8 ·)
    have u10 := yes (c717 h · u9 u2 a1 a2 a3 a5 u0 a10 a11)
    have u11 := (c290 h · u10)
    have u12 := yes (c597 h · a10 u11)
    have u13 := yes (c598 h a2 · u12)
    have u14 := yes (c604 h u13 · u3)
    have u15 := yes (c608 h u14 ·)
    have u16 := (c351 h u15 ·)
    have u17 := (c363 h u15 ·)
    have u18 := (c412 h u15 ·)
    have u19 := (c350 h · u16 u3 u4 u5 u6)
    have u20 := (c347 h a0 u16 ·)
    have u21 := (c361 h a0 u17 ·)
    have u22 := (c410 h a0 u18 ·)
    have u23 := (c346 h a2 u19 ·)
    have u24 := (c343 h a11 u20 ·)
    have u25 := (c357 h a11 u21 ·)
    have u26 := (c408 h a11 u22 ·)
    have u27 := (c340 h · u23)
    have u28 := (c341 h · u24)
    have u29 := (c342 h · u24)
    have u30 := (c356 h · u25)
    exact c407 h u26 a12 a9 u27 u28 u30 u29

theorem c719 : ¬ E m 0 1 3 → E m 1 2 3 → ¬ E m 0 2 3 → ¬ E m 2 1 2 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c712 h · a3 a4)
    have u1 := (c684 h · a3 a4)
    have u2 := (c450 h · u1)
    have u3 := (c715 h · a2 u0 u2 a3)
    have u4 := yes (c453 h · a4 u3)
    have u5 := yes (c456 h u0 · u4)
    have u6 := yes (c464 h u5 · a3)
    have u7 := (c468 h · u6)
    have u8 := yes (c470 h u6 ·)
    have u9 := (c112 h · u8)
    have u10 := (c255 h · u7 u9)
    have u11 := (c318 h u8 ·)
    have u12 := (c111 h u8 ·)
    have u13 := yes (c675 h · u11 u12 u1)
    have u14 := (c623 h u8 ·)
    have u15 := (c380 h u8 ·)
    have u16 := (c319 h u8 ·)
    have u17 := (c187 h u8 ·)
    have u18 := (c139 h u8 ·)
    have u19 := (c44 h u0 ·)
    have u20 := (c43 h u0 ·)
    have u21 := (c718 h · a0 a1 u10 u13 u14 u15 u16 u11 u3 a2 u0 a4)
    have u22 := (c136 h · u18 a3 u21)
    have u23 := (c378 h · u15 a3 u21)
    have u24 := (c130 h · u22 u20 u19)
    have u25 := (c368 h u0 u23 ·)
    have u26 := yes (c123 h u24 · a0)
    have u27 := yes (c367 h u25 a4 u3 ·)
    have u28 := yes (c289 h u26 ·)
    have u29 := yes (c151 h u27 ·)
    have u30 := yes (c287 h u27 ·)
    have u31 := yes (c302 h a1 · u28)
    have u32 := yes (c162 h u0 · u29)
    have u33 := yes (c301 h a1 · u28 u30)
    have u34 := yes (c183 h u32 u17 a3 u21 ·)
    have u35 := (c313 h · u16 u33 u31)
    have u36 := yes (c316 h u33 u16 u35 ·)
    exact c106 h u34 u36

theorem c720 : E m 1 2 3 → ¬ E m 0 2 3 → ¬ E m 2 1 2 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c712 h · a2 a3)
    have u1 := (c684 h · a2 a3)
    have u2 := (c450 h · u1)
    have u3 := (c715 h · a1 u0 u2 a2)
    have u4 := yes (c453 h · a3 u3)
    have u5 := yes (c456 h u0 · u4)
    have u6 := yes (c464 h u5 · a2)
    have u7 := yes (c470 h u6 ·)
    have u8 := (c404 h u7 ·)
    have u9 := (c380 h u7 ·)
    have u10 := (c46 h u0 ·)
    have u11 := (c45 h u0 ·)
    have u12 := (c44 h u0 ·)
    have u13 := (c43 h u0 ·)
    have u14 := yes (c719 h · a0 a1 a2 a3)
    have u15 := (c26 h · u14)
    have u16 := yes (c383 h u14 ·)
    have u17 := yes (c384 h u14 ·)
    have u18 := yes (c367 h · a3 u3 u15)
    have u19 := yes (c398 h u16 · u13 u12 u11 u10)
    have u20 := yes (c395 h a0 · u17)
    have u21 := yes (c368 h u0 · u18)
    have u22 := (c400 h · u8 u19 u20)
    exact c378 h u21 u9 a2 u22

theorem c721 : ¬ E m 0 2 3 → ¬ E m 2 1 2 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c712 h · a1 a2)
    have u1 := (c43 h u0 ·)
    have u2 := (c41 h u0 ·)
    have u3 := (c684 h · a1 a2)
    have u4 := (c450 h · u3)
    have u5 := yes (c447 h · a0)
    have u6 := (c715 h · a0 u0 u4 a1)
    have u7 := yes (c453 h · a2 u6)
    have u8 := yes (c456 h u0 · u7)
    have u9 := yes (c464 h u8 · a1)
    have u10 := yes (c470 h u9 ·)
    have u11 := (c111 h u10 ·)
    have u12 := (c187 h u10 ·)
    have u13 := yes (c254 h u10 ·)
    have u14 := (c380 h u10 ·)
    have u15 := yes (c674 h · u12 u11 u3)
    have u16 := (c720 h · a0 a1 a2)
    have u17 := yes (c448 h u5 · u16)
    have u18 := yes (c449 h u17 u4 ·)
    have u19 := (c87 h · u18)
    have u20 := (c99 h · u18)
    have u21 := yes (c251 h · u13 u19 a1)
    have u22 := (c378 h · u14 a1 u20)
    have u23 := yes (c246 h · u21 u2 u1)
    have u24 := (c368 h u0 u22 ·)
    have u25 := yes (c239 h u23 u6 ·)
    have u26 := yes (c367 h u24 a2 u6 ·)
    have u27 := (c13 h u25 ·)
    have u28 := (c20 h u25 ·)
    have u29 := (c153 h u25 ·)
    have u30 := (c4 h u26 ·)
    have u31 := (c28 h u26 ·)
    have u32 := yes (c151 h u26 ·)
    have u33 := yes (c416 h u26 ·)
    have u34 := yes (c549 h u26 ·)
    have u35 := (c160 h · u30 u27 u28 u31)
    have u36 := (c174 h u29 · u2 u1)
    have u37 := yes (c162 h u0 · u32)
    have u38 := yes (c552 h u0 · u34)
    have u39 := yes (c180 h u18 u15 u36 ·)
    have u40 := yes (c183 h u37 u12 a1 u20 ·)
    have u41 := (c169 h · u39 u35)
    have u42 := yes (c559 h u40 · u38)
    have u43 := yes (c423 h u33 · u41)
    have u44 := (c563 h · u42)
    have u45 := yes (c427 h u18 · u43)
    exact c430 h u45 u44

theorem c722 : ¬ E m 2 1 2 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1
    have u0 := (c684 h · a0 a1)
    have u1 := yes (c660 h · u0)
    have u2 := yes (c712 h · a0 a1)
    have u3 := (c41 h u2 ·)
    have u4 := (c43 h u2 ·)
    have u5 := (c44 h u2 ·)
    have u6 := yes (c721 h · a0 a1)
    have u7 := (c16 h · u6)
    have u8 := (c25 h u6 ·)
    have u9 := (c27 h · u6)
    have u10 := (c30 h u6 ·)
    have u11 := (c121 h u6 ·)
    have u12 := yes (c155 h u6 ·)
    have u13 := (c472 h u6 ·)
    have u14 := yes (c595 h u6 ·)
    have u15 := yes (c678 h u6 ·)
    have u16 := (c652 h · u8 u10)
    have u17 := (c132 h u11 · u4)
    have u18 := (c476 h u13 · u3 u4)
    have u19 := yes (c130 h u15 · u4 u5)
    have u20 := yes (c680 h a0 u4 u17 ·)
    have u21 := (c139 h u20 ·)
    have u22 := (c187 h u20 ·)
    have u23 := yes (c483 h u20 ·)
    have u24 := yes (c136 h u19 u21 a0 ·)
    have u25 := (c480 h · u23 u18)
    have u26 := (c100 h u24 ·)
    have u27 := yes (c658 h · u1 u25)
    have u28 := (c653 h · u27 u16)
    have u29 := yes (c600 h u14 · u28)
    have u30 := yes (c175 h u12 · u28)
    have u31 := yes (c604 h u29 · u26)
    have u32 := (c178 h u24 u22 · u30)
    have u33 := yes (c608 h u31 ·)
    have u34 := (c162 h u2 u32 ·)
    have u35 := (c351 h u33 ·)
    have u36 := yes (c156 h u34 a1 u7 u9 ·)
    have u37 := (c347 h u24 u35 ·)
    have u38 := yes (c341 h u36 ·)
    exact c343 h u2 u37 u38

theorem c723 : ¬ E m 0 0 3 → ¬ E m 0 0 2 → E m 1 0 1 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c722 h · a3)
    have u1 := yes (c367 h · a3 a1 a0)
    have u2 := yes (c368 h a2 · u1)
    have u3 := yes (c376 h u0 · u2)
    have u4 := yes (c381 h u3 ·)
    have u5 := (c282 h u4 ·)
    have u6 := (c362 h u4 ·)
    have u7 := (c280 h u0 u5 ·)
    have u8 := (c359 h u0 u6 ·)
    have u9 := (c276 h a2 u7 ·)
    have u10 := (c357 h a2 u8 ·)
    have u11 := (c273 h · u9)
    have u12 := yes (c274 h u9 a3 a1 a0 u11 ·)
    exact c356 h u12 u10

theorem c724 : E m 0 0 3 → E m 1 0 1 → E m 2 1 2 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c151 h a0 ·)
    have u1 := yes (c258 h a0 ·)
    have u2 := yes (c549 h a0 ·)
    have u3 := yes (c162 h a1 · u0)
    have u4 := yes (c260 h a1 · u1)
    have u5 := yes (c552 h a1 · u2)
    have u6 := yes (c177 h a2 · u3)
    have u7 := yes (c265 h a2 · u4)
    have u8 := yes (c557 h a2 · u5)
    have u9 := (c268 h · u7)
    have u10 := (c562 h · u8)
    exact c190 h u6 u9 u10

theorem c725 : E m 1 0 1 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1
    have u0 := yes (c722 h · a1)
    have u1 := (c43 h a0 ·)
    have u2 := (c44 h a0 ·)
    have u3 := (c724 h · a0 u0)
    have u4 := yes (c723 h u3 · a0 a1)
    have u5 := (c15 h u4 ·)
    have u6 := yes (c284 h u4 ·)
    have u7 := yes (c366 h u4 ·)
    have u8 := yes (c548 h u4 ·)
    have u9 := yes (c572 h u4 ·)
    have u10 := yes (c296 h a0 · u6)
    have u11 := yes (c573 h a0 · u9)
    have u12 := yes (c309 h u0 · u10)
    have u13 := yes (c574 h u0 · u11)
    have u14 := (c575 h · u13)
    have u15 := (c140 h · u14)
    have u16 := (c381 h · u14)
    have u17 := yes (c320 h u12 u14 ·)
    have u18 := (c134 h u0 u15 ·)
    have u19 := (c377 h u0 u16 ·)
    have u20 := (c562 h u17 ·)
    have u21 := (c130 h · u18 u1 u2)
    have u22 := yes (c374 h u7 u19 ·)
    have u23 := (c558 h u0 u20 ·)
    have u24 := yes (c123 h u21 u5 ·)
    have u25 := (c555 h u22 u23 u8 ·)
    exact c550 h u24 u25

theorem c726 : ¬ E m 3 2 3 → E m 0 0 2 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2
    have u0 := (c15 h a1 ·)
    have u1 := (c124 h · u0)
    have u2 := yes (c366 h a1 ·)
    have u3 := (c16 h a1 ·)
    have u4 := yes (c722 h · a2)
    have u5 := (c625 h · a2)
    have u6 := (c725 h · a2)
    have u7 := (c628 h u5 · u6)
    have u8 := (c77 h · u4)
    have u9 := yes (c520 h · a2)
    have u10 := yes (c521 h u9 · u6)
    have u11 := yes (c522 h u10 · u8)
    have u12 := yes (c523 h u11 ·)
    have u13 := (c107 h u12 ·)
    have u14 := (c109 h u12 ·)
    have u15 := yes (c630 h · u13 u14)
    have u16 := yes (c629 h u4 u15 u7 ·)
    have u17 := (c110 h u12 ·)
    have u18 := (c93 h u4 ·)
    have u19 := (c84 h u4 ·)
    have u20 := (c381 h · a0)
    have u21 := yes (c141 h · u17 a0)
    have u22 := (c377 h u4 u20 ·)
    have u23 := yes (c138 h · u21 u19 u18)
    have u24 := yes (c374 h u2 u22 ·)
    have u25 := yes (c129 h u24 u23 u1 ·)
    have u26 := yes (c627 h u24 u16 ·)
    have u27 := yes (c125 h u25 · u3)
    exact c624 h u27 u26

theorem c727 : W m 501 1 3 → E m 0 0 2 → False :=
  by
    intro a0 a1
    have u0 := (c16 h a1 ·)
    have u1 := (c3 h a1 ·)
    have u2 := (c624 h · a0)
    exact c626 h a0 u1 u2 u0

theorem c728 : E m 0 0 2 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1
    have u0 := yes (c722 h · a1)
    have u1 := (c625 h · a1)
    have u2 := (c725 h · a1)
    have u3 := (c628 h u1 · u2)
    have u4 := (c77 h · u0)
    have u5 := yes (c520 h · a1)
    have u6 := yes (c521 h u5 · u2)
    have u7 := yes (c522 h u6 · u4)
    have u8 := yes (c523 h u7 ·)
    have u9 := (c107 h u8 ·)
    have u10 := (c109 h u8 ·)
    have u11 := yes (c630 h · u9 u10)
    have u12 := yes (c629 h u0 u11 u3 ·)
    have u13 := (c94 h u0 ·)
    have u14 := (c93 h u0 ·)
    have u15 := (c16 h a0 ·)
    have u16 := (c17 h a0 ·)
    have u17 := yes (c272 h a0 ·)
    have u18 := yes (c486 h a0 ·)
    have u19 := yes (c597 h · u15 u16)
    have u20 := yes (c726 h · a0 a1)
    have u21 := (c282 h u20 ·)
    have u22 := (c492 h u20 ·)
    have u23 := (c606 h u20 ·)
    have u24 := (c281 h u0 u21 ·)
    have u25 := (c491 h u0 u22 ·)
    have u26 := (c603 h · u23 u14 u13)
    have u27 := (c727 h · a0)
    have u28 := (c627 h · u12 u27)
    have u29 := yes (c599 h u19 u26 u28 ·)
    have u30 := (c279 h u29 u24 u17 ·)
    have u31 := (c489 h u29 u25 u18 ·)
    have u32 := yes (c275 h u30 ·)
    exact c487 h u32 u31

theorem c729 : ¬ E m 0 2 3 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1
    have u0 := yes (c722 h · a1)
    have u1 := (c77 h · u0)
    have u2 := (c86 h · u0)
    have u3 := yes (c520 h · a1)
    have u4 := (c725 h · a1)
    have u5 := yes (c521 h u3 · u4)
    have u6 := (c709 h u1 · u2 u5)
    have u7 := (c728 h · a1)
    have u8 := yes (c453 h · a1 u7)
    have u9 := yes (c458 h u8 u6 u4 ·)
    have u10 := (c55 h u9 ·)
    have u11 := (c54 h u9 ·)
    have u12 := (c53 h u9 ·)
    have u13 := (c52 h u9 ·)
    have u14 := (c51 h u9 ·)
    have u15 := (c50 h u9 ·)
    have u16 := (c98 h u0 ·)
    have u17 := (c97 h u0 ·)
    have u18 := (c96 h u0 ·)
    have u19 := (c95 h u0 ·)
    have u20 := (c94 h u0 ·)
    have u21 := (c93 h u0 ·)
    have u22 := yes (c447 h · a0)
    have u23 := yes (c448 h u22 · u15)
    have u24 := yes (c449 h u23 · u21)
    have u25 := yes (c450 h u24 ·)
    have u26 := (c203 h u25 ·)
    have u27 := (c212 h u25 ·)
    have u28 := (c202 h · u26 u21 u20 u19)
    have u29 := (c211 h · u27 u21 u20 u19 u18 u17 u16)
    have u30 := (c200 h · u28 u15 u14 u13)
    have u31 := (c210 h · u29 u15 u14 u13 u12 u11 u10)
    have u32 := (c196 h · u30)
    have u33 := yes (c197 h u30 a0 u32 ·)
    exact c206 h u33 u31

theorem c730 : ¬ E m 0 0 1 → False :=
  by
    intro a0
    have u0 := yes (c520 h · a0)
    have u1 := yes (c722 h · a0)
    have u2 := (c77 h · u1)
    have u3 := (c86 h · u1)
    have u4 := (c93 h u1 ·)
    have u5 := (c725 h · a0)
    have u6 := yes (c521 h u0 · u5)
    have u7 := (c709 h u2 · u3 u6)
    have u8 := (c728 h · a0)
    have u9 := yes (c453 h · a0 u8)
    have u10 := yes (c458 h u9 u7 u5 ·)
    have u11 := yes (c729 h · a0)
    have u12 := (c27 h · u11)
    have u13 := yes (c367 h · a0 u8 u12)
    have u14 := yes (c369 h u10 · u13)
    have u15 := yes (c379 h u14 · u4)
    have u16 := yes (c381 h u15 ·)
    have u17 := (c282 h u16 ·)
    have u18 := (c362 h u16 ·)
    have u19 := (c281 h u1 u17 ·)
    have u20 := (c360 h u1 u18 ·)
    have u21 := (c277 h u10 u19 ·)
    have u22 := (c358 h u10 u20 ·)
    have u23 := (c273 h · u21)
    have u24 := yes (c274 h u21 a0 u8 u12 u23 ·)
    exact c356 h u24 u22

theorem c731 : E m 0 0 2 → False :=
  by
    intro a0
    have u0 := yes (c730 h ·)
    exact c0 h u0 a0

theorem c732 : E m 0 0 3 → False :=
  by
    intro a0
    have u0 := yes (c730 h ·)
    exact c1 h u0 a0

theorem c733 : E m 0 0 4 → False :=
  by
    intro a0
    have u0 := yes (c730 h ·)
    exact c2 h u0 a0

theorem c734 : E m 0 1 2 → False :=
  by
    intro a0
    have u0 := yes (c730 h ·)
    exact c5 h u0 a0

theorem c735 : E m 0 1 3 → False :=
  by
    intro a0
    have u0 := yes (c730 h ·)
    exact c6 h u0 a0

theorem c736 : E m 0 1 4 → False :=
  by
    intro a0
    have u0 := yes (c730 h ·)
    exact c7 h u0 a0

theorem c737 : E m 0 1 5 → False :=
  by
    intro a0
    have u0 := yes (c730 h ·)
    exact c8 h u0 a0

theorem c738 : E m 0 1 6 → False :=
  by
    intro a0
    have u0 := yes (c730 h ·)
    exact c9 h u0 a0

theorem c739 : E m 0 1 7 → False :=
  by
    intro a0
    have u0 := yes (c730 h ·)
    exact c10 h u0 a0

theorem c740 : E m 0 1 8 → False :=
  by
    intro a0
    have u0 := yes (c730 h ·)
    exact c11 h u0 a0

theorem c741 : W m 493 1 0 → False :=
  by
    intro a0
    have u0 := yes (c730 h ·)
    exact c142 h u0 a0

theorem c742 : ¬ W m 489 1 1 → False :=
  by
    intro a0
    have u0 := yes (c730 h ·)
    exact c149 h u0 a0

theorem c743 : ¬ W m 457 1 1 → False :=
  by
    intro a0
    have u0 := yes (c730 h ·)
    exact c256 h u0 a0

theorem c744 : ¬ W m 465 1 1 → False :=
  by
    intro a0
    have u0 := yes (c730 h ·)
    exact c271 h u0 a0

theorem c745 : ¬ W m 337 1 1 → False :=
  by
    intro a0
    have u0 := yes (c730 h ·)
    exact c338 h u0 a0

theorem c746 : ¬ W m 273 1 1 → False :=
  by
    intro a0
    have u0 := yes (c730 h ·)
    exact c352 h u0 a0

theorem c747 : ¬ W m 497 1 1 → False :=
  by
    intro a0
    have u0 := yes (c730 h ·)
    exact c364 h u0 a0

theorem c748 : ¬ W m 481 1 1 → False :=
  by
    intro a0
    have u0 := yes (c730 h ·)
    exact c414 h u0 a0

theorem c749 : ¬ W m 505 1 1 → False :=
  by
    intro a0
    have u0 := yes (c730 h ·)
    exact c451 h u0 a0

theorem c750 : ¬ W m 369 1 1 → False :=
  by
    intro a0
    have u0 := yes (c730 h ·)
    exact c485 h u0 a0

theorem c751 : ¬ W m 403 1 0 → False :=
  by
    intro a0
    have u0 := yes (c730 h ·)
    exact c493 h u0 a0

theorem c752 : ¬ W m 403 1 1 → False :=
  by
    intro a0
    have u0 := yes (c730 h ·)
    exact c494 h u0 a0

theorem c753 : ¬ W m 329 1 1 → False :=
  by
    intro a0
    have u0 := yes (c730 h ·)
    exact c547 h u0 a0

theorem c754 : W m 498 1 2 → False :=
  by
    intro a0
    have u0 := (c734 h ·)
    exact c124 h a0 u0

theorem c755 : ¬ W m 506 1 1 → False :=
  by
    intro a0
    have u0 := (c734 h ·)
    exact c192 h a0 u0

theorem c756 : W m 507 1 2 → False :=
  by
    intro a0
    have u0 := (c734 h ·)
    have u1 := (c731 h ·)
    exact c239 h a0 u1 u0

theorem c757 : W m 489 1 2 → False :=
  by
    intro a0
    have u0 := (c734 h ·)
    have u1 := (c731 h ·)
    exact c158 h a0 u1 u0

theorem c758 : W m 499 1 2 → False :=
  by
    intro a0
    have u0 := (c734 h ·)
    have u1 := (c731 h ·)
    exact c323 h a0 u1 u0

theorem c759 : ¬ W m 498 1 1 → False :=
  by
    intro a0
    have u0 := (c735 h ·)
    have u1 := (c734 h ·)
    exact c123 h a0 u1 u0

theorem c760 : ¬ W m 210 1 1 → False :=
  by
    intro a0
    have u0 := (c740 h ·)
    have u1 := (c734 h ·)
    have u2 := (c735 h ·)
    have u3 := (c736 h ·)
    have u4 := (c737 h ·)
    have u5 := (c738 h ·)
    have u6 := (c739 h ·)
    exact c228 h a0 u1 u2 u3 u4 u5 u6 u0

theorem c761 : ¬ E m 1 1 2 → E m 3 2 3 → W m 457 1 3 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c749 h ·)
    have u1 := yes (c743 h ·)
    have u2 := yes (c748 h ·)
    have u3 := yes (c744 h ·)
    have u4 := yes (c750 h ·)
    have u5 := (c114 h · a1)
    have u6 := (c470 h · u5)
    have u7 := (c492 h a1 ·)
    have u8 := (c429 h a1 ·)
    have u9 := (c282 h a1 ·)
    have u10 := (c268 h a1 ·)
    have u11 := yes (c459 h u0 · a0)
    have u12 := yes (c464 h u11 u6 ·)
    have u13 := (c265 h u12 u10 ·)
    have u14 := (c280 h u12 u9 ·)
    have u15 := (c424 h u12 u8 ·)
    have u16 := (c490 h u12 u7 ·)
    have u17 := (c263 h · u13 u1 a2)
    have u18 := yes (c422 h u2 u15 a0 u17 ·)
    have u19 := (c278 h u18 u14 u3 ·)
    have u20 := (c488 h u18 u16 u4 ·)
    have u21 := yes (c275 h u19 ·)
    exact c487 h u21 u20

theorem c762 : W m 493 2 4 → ¬ E m 1 3 4 → ¬ E m 1 2 4 → ¬ W m 493 1 4 → ¬ E m 1 1 4 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c741 h ·)
    have u1 := yes (c145 h a3 a0 · a4 a2 a1)
    exact c144 h u1 a0 u0 a3

theorem c763 : E m 2 2 4 → E m 3 2 3 → E m 0 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c733 h ·)
    have u1 := (c736 h ·)
    have u2 := yes (c753 h ·)
    have u3 := yes (c259 h a2 ·)
    have u4 := yes (c761 h · a1 u3)
    have u5 := yes (c553 h u4 · u2)
    have u6 := (c57 h u4 ·)
    have u7 := (c48 h u4 ·)
    have u8 := (c561 h a1 ·)
    have u9 := yes (c147 h a1 ·)
    have u10 := (c30 h a2 ·)
    have u11 := (c25 h a2 ·)
    have u12 := (c143 h · u0 u1 u11 u10)
    have u13 := yes (c551 h a2 ·)
    have u14 := (c560 h a0 u8 u5 ·)
    have u15 := yes (c146 h a0 u9 ·)
    have u16 := (c556 h · u14 u13)
    exact c762 h u15 u16 u6 u12 u7

theorem c764 : E m 3 2 3 → E m 0 2 3 → False :=
  by
    intro a0 a1
    have u0 := yes (c743 h ·)
    have u1 := yes (c748 h ·)
    have u2 := yes (c259 h a1 ·)
    have u3 := (c269 h a0 ·)
    have u4 := (c429 h a0 ·)
    have u5 := yes (c761 h · a0 u2)
    have u6 := yes (c262 h u5 · u0)
    have u7 := yes (c419 h u5 · u1)
    have u8 := (c763 h · a0 a1)
    have u9 := (c266 h · u3 u6)
    exact c428 h u7 u4 u9 u8

theorem c765 : E m 1 1 2 → ¬ W m 497 3 2 → False :=
  by
    intro a0 a1
    have u0 := yes (c743 h ·)
    have u1 := yes (c746 h ·)
    have u2 := yes (c747 h ·)
    have u3 := yes (c760 h ·)
    have u4 := yes (c262 h a0 · u0)
    have u5 := yes (c353 h a0 · u1)
    have u6 := yes (c370 h a0 · u2)
    have u7 := yes (c229 h a0 · u3)
    have u8 := yes (c379 h u6 a1 ·)
    have u9 := yes (c231 h u8 · u7)
    have u10 := yes (c266 h u8 · u4)
    have u11 := yes (c354 h u8 · u5)
    have u12 := (c234 h · u9)
    have u13 := yes (c270 h u10 u12 ·)
    exact c355 h u13 u11

theorem c766 : E m 2 2 3 → ¬ W m 503 2 2 → ¬ E m 1 1 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c754 h ·)
    have u1 := (c132 h u0 · a2)
    have u2 := (c93 h · a0)
    have u3 := (c480 h a0 · a1)
    have u4 := yes (c680 h u2 a2 u1 ·)
    exact c483 h u4 u3

theorem c767 : ¬ E m 2 1 2 → ¬ E m 1 0 2 → E m 0 2 3 → ¬ E m 1 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c733 h ·)
    have u1 := (c736 h ·)
    have u2 := (c754 h ·)
    have u3 := (c756 h ·)
    have u4 := (c757 h ·)
    have u5 := yes (c753 h ·)
    have u6 := yes (c595 h a2 ·)
    have u7 := (c25 h a2 ·)
    have u8 := (c30 h a2 ·)
    have u9 := (c652 h · u7 u8)
    have u10 := (c764 h · a2)
    have u11 := yes (c660 h · u10)
    have u12 := (c381 h · u10)
    have u13 := (c765 h · u12)
    have u14 := (c472 h a2 ·)
    have u15 := (c476 h u14 · a1 u13)
    have u16 := (c766 h · u15 u13)
    have u17 := yes (c658 h · u11 u16)
    have u18 := (c653 h · u17 u9)
    have u19 := yes (c600 h u6 · u18)
    have u20 := (c246 h u3 · a1 u13)
    have u21 := (c132 h u2 · u13)
    have u22 := (c160 h · u0 u1 u7 u8)
    have u23 := yes (c648 h a2 ·)
    have u24 := yes (c551 h a2 ·)
    have u25 := (c122 h a2 ·)
    have u26 := yes (c680 h a0 u13 u21 ·)
    have u27 := (c111 h u26 ·)
    have u28 := (c115 h u26 ·)
    have u29 := (c187 h u26 ·)
    have u30 := yes (c254 h u26 ·)
    have u31 := yes (c141 h · u27 u10)
    have u32 := yes (c674 h · u29 u27 u10)
    have u33 := (c659 h · u10 u28)
    have u34 := yes (c251 h u20 u30 · a0)
    have u35 := (c76 h u34 ·)
    have u36 := (c88 h u34 ·)
    have u37 := (c657 h · u33 u16 u36)
    have u38 := yes (c654 h u23 u37 a3 ·)
    have u39 := (c168 h u38 · u4 u22)
    have u40 := (c181 h · u32 u39)
    have u41 := yes (c604 h u19 · u40)
    have u42 := yes (c608 h u41 ·)
    have u43 := yes (c189 h u42 ·)
    have u44 := (c563 h u42 ·)
    have u45 := yes (c185 h u39 u43 u35 · u36 u40)
    have u46 := (c85 h · u45)
    have u47 := (c559 h u45 u44 ·)
    have u48 := yes (c138 h · u31 u46 u16)
    have u49 := (c554 h · u47 u5 u24)
    exact c133 h u25 u48 u49 a3

theorem c768 : ¬ E m 1 0 2 → E m 0 2 3 → ¬ E m 1 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c758 h ·)
    have u1 := yes (c759 h ·)
    have u2 := (c764 h · a1)
    have u3 := (c381 h · u2)
    have u4 := (c765 h · u3)
    have u5 := (c140 h · u2)
    have u6 := (c472 h a1 ·)
    have u7 := (c322 h a1 ·)
    have u8 := (c476 h u6 · a0 u4)
    have u9 := (c327 h u0 · a0 u4)
    have u10 := yes (c767 h · a0 a1 a2)
    have u11 := (c134 h u10 u5 ·)
    have u12 := (c478 h u10 · u8)
    have u13 := yes (c130 h u1 u11 u4 ·)
    have u14 := (c482 h · u12)
    have u15 := yes (c484 h u12 ·)
    have u16 := (c326 h u13 · u7)
    have u17 := (c107 h u15 ·)
    have u18 := (c329 h u10 · u16 u9)
    exact c333 h u18 u17 u14

theorem c769 : E m 2 1 2 → W m 492 2 2 → ¬ E m 3 2 3 → W m 329 1 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c759 h ·)
    have u1 := yes (c753 h ·)
    have u2 := (c381 h · a2)
    have u3 := (c765 h · u2)
    have u4 := (c140 h · a2)
    have u5 := (c93 h a0 ·)
    have u6 := (c94 h a0 ·)
    have u7 := (c134 h a0 u4 ·)
    have u8 := yes (c657 h a1 · u5 u6)
    have u9 := yes (c130 h u0 u7 u3 ·)
    have u10 := yes (c659 h u8 a2 ·)
    have u11 := yes (c554 h u9 · u1 a3)
    have u12 := (c562 h u10 ·)
    exact c557 h a0 u12 u11

theorem c770 : E m 1 1 3 → ¬ W m 492 3 2 → ¬ W m 403 3 2 → ¬ W m 489 3 1 → ¬ E m 2 1 2 → W m 492 2 2 → W m 403 2 2 → W m 489 1 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := yes (c742 h ·)
    have u1 := yes (c752 h ·)
    have u2 := yes (c166 h a0 · a7)
    have u3 := yes (c165 h a0 · u0 a7)
    have u4 := yes (c505 h a0 · u1)
    have u5 := (c178 h · a3 u3 u2)
    have u6 := (c511 h · a2 a6 u4)
    have u7 := yes (c183 h u3 a3 a4 u5 ·)
    have u8 := yes (c657 h a5 a1 u6 ·)
    exact c106 h u7 u8

theorem c771 : E m 0 2 3 → ¬ E m 1 2 3 → False :=
  by
    intro a0 a1
    have u0 := (c754 h ·)
    have u1 := yes (c751 h ·)
    have u2 := yes (c747 h ·)
    have u3 := yes (c752 h ·)
    have u4 := yes (c742 h ·)
    have u5 := (c25 h a0 ·)
    have u6 := (c30 h a0 ·)
    have u7 := (c122 h a0 ·)
    have u8 := yes (c155 h a0 ·)
    have u9 := yes (c551 h a0 ·)
    have u10 := yes (c648 h a0 ·)
    have u11 := (c652 h · u5 u6)
    have u12 := (c764 h · a0)
    have u13 := (c381 h · u12)
    have u14 := yes (c660 h · u12)
    have u15 := (c765 h · u13)
    have u16 := (c132 h u0 · u15)
    have u17 := yes (c768 h · a0 a1)
    have u18 := (c51 h u17 ·)
    have u19 := yes (c501 h u17 · u1)
    have u20 := yes (c654 h u10 · a1 u18)
    have u21 := (c769 h · u20 u12 u9)
    have u22 := yes (c680 h u21 u15 u16 ·)
    have u23 := (c111 h u22 ·)
    have u24 := (c115 h u22 ·)
    have u25 := (c187 h u22 ·)
    have u26 := (c380 h u22 ·)
    have u27 := (c513 h u22 ·)
    have u28 := yes (c141 h · u23 u12)
    have u29 := (c659 h · u12 u24)
    have u30 := (c770 h · u29 u27 u25 u21 u20 u19 u8)
    have u31 := yes (c373 h u2 · u15 u30)
    have u32 := (c133 h u7 · u30 a1)
    have u33 := yes (c378 h u31 u26 u21 ·)
    have u34 := (c135 h · u28 u16 u32)
    have u35 := yes (c658 h · u14 u34)
    have u36 := yes (c657 h u20 u29 u34 ·)
    have u37 := (c653 h · u35 u11)
    have u38 := (c512 h u36 u27 u19 ·)
    have u39 := yes (c175 h u8 · u37)
    have u40 := (c506 h · u38 u3)
    have u41 := (c178 h u33 u25 · u39)
    exact c172 h u4 u41 u15 u30 u40

theorem c772 : ¬ E m 2 2 3 → ¬ E m 1 1 3 → ¬ E m 2 1 2 → ¬ E m 1 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c732 h ·)
    have u1 := (c735 h ·)
    have u2 := yes (c755 h ·)
    have u3 := yes (c751 h ·)
    have u4 := (c758 h ·)
    have u5 := (c771 h · a3)
    have u6 := (c579 h · u1 u5)
    have u7 := (c584 h u6 · a1 a3)
    have u8 := yes (c447 h · u5)
    have u9 := yes (c448 h u8 · a3)
    have u10 := (c324 h · u0 u1 u5)
    have u11 := yes (c449 h u9 · a0)
    have u12 := yes (c450 h u11 ·)
    have u13 := (c114 h · u12)
    have u14 := yes (c332 h u12 ·)
    have u15 := (c515 h u12 ·)
    have u16 := yes (c592 h u12 ·)
    have u17 := (c195 h · u13)
    have u18 := yes (c589 h u7 u16 · a0)
    have u19 := (c194 h · u17 a2)
    have u20 := (c510 h u18 u15 ·)
    have u21 := yes (c193 h u2 u19 ·)
    have u22 := (c502 h · u20 u3)
    have u23 := (c325 h u21 · u4)
    have u24 := (c328 h u10 · u22 a1 a3)
    exact c330 h u18 u14 u23 u24

theorem c773 : ¬ E m 1 1 3 → ¬ E m 2 1 2 → ¬ E m 1 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c735 h ·)
    have u1 := yes (c747 h ·)
    have u2 := (c771 h · a2)
    have u3 := (c579 h · u0 u2)
    have u4 := (c584 h u3 · a0 a2)
    have u5 := yes (c772 h · a0 a1 a2)
    have u6 := (c99 h · u5)
    have u7 := (c585 h u5 · u4)
    have u8 := (c591 h · u7)
    have u9 := yes (c594 h u7 ·)
    have u10 := (c381 h · u8)
    have u11 := (c380 h u9 ·)
    have u12 := (c765 h · u10)
    have u13 := (c378 h · u11 a1 u6)
    exact c373 h u1 u13 u12 a0

theorem c774 : ¬ E m 2 1 2 → ¬ E m 1 2 3 → False :=
  by
    intro a0 a1
    have u0 := yes (c748 h ·)
    have u1 := yes (c745 h ·)
    have u2 := (c754 h ·)
    have u3 := (c771 h · a1)
    have u4 := yes (c447 h · u3)
    have u5 := yes (c448 h u4 · a1)
    have u6 := yes (c773 h · a0 a1)
    have u7 := (c47 h · u6)
    have u8 := yes (c421 h u6 · u0)
    have u9 := yes (c345 h u6 · u1)
    have u10 := (c132 h u2 · u7)
    have u11 := yes (c680 h a0 u7 u10 ·)
    have u12 := (c114 h u11 ·)
    have u13 := (c450 h · u12)
    have u14 := yes (c449 h u5 u13 ·)
    have u15 := yes (c427 h u14 · u8)
    have u16 := yes (c349 h u14 · u9)
    have u17 := yes (c430 h u15 ·)
    exact c351 h u17 u16

theorem c775 : ¬ E m 1 2 3 → False :=
  by
    intro a0
    have u0 := (c735 h ·)
    have u1 := (c732 h ·)
    have u2 := yes (c760 h ·)
    have u3 := yes (c751 h ·)
    have u4 := (c758 h ·)
    have u5 := (c771 h · a0)
    have u6 := yes (c447 h · u5)
    have u7 := (c579 h · u0 u5)
    have u8 := (c324 h · u1 u0 u5)
    have u9 := yes (c448 h u6 · a0)
    have u10 := yes (c774 h · a0)
    have u11 := (c84 h u10 ·)
    have u12 := (c93 h u10 ·)
    have u13 := yes (c449 h u9 · u12)
    have u14 := yes (c450 h u13 ·)
    have u15 := (c233 h u14 ·)
    have u16 := yes (c331 h u14 ·)
    have u17 := (c514 h u14 ·)
    have u18 := yes (c592 h u14 ·)
    have u19 := (c230 h u10 u15 ·)
    have u20 := (c509 h u10 u17 ·)
    have u21 := yes (c589 h · u18 u11 u12)
    have u22 := (c229 h · u19 u2)
    have u23 := (c501 h · u20 u3)
    have u24 := yes (c584 h u7 u21 · a0)
    have u25 := (c327 h u4 · u23 u22)
    have u26 := (c326 h u24 · u8)
    exact c329 h u10 u16 u26 u25

theorem c776 : E m 1 0 2 → False :=
  by
    intro a0
    have u0 := yes (c775 h ·)
    exact c50 h a0 u0

theorem c777 : E m 1 1 2 → False :=
  by
    intro a0
    have u0 := yes (c775 h ·)
    exact c56 h a0 u0

theorem c778 : E m 1 2 4 → False :=
  by
    intro a0
    have u0 := yes (c775 h ·)
    exact c62 h u0 a0

theorem c779 : E m 1 1 3 → False :=
  by
    intro a0
    have u0 := yes (c775 h ·)
    exact c66 h a0 u0

theorem c780 : E m 1 3 4 → False :=
  by
    intro a0
    have u0 := yes (c775 h ·)
    exact c68 h u0 a0

theorem c781 : W m 498 2 2 → False :=
  by
    intro a0
    have u0 := yes (c775 h ·)
    have u1 := (c754 h ·)
    exact c127 h u0 a0 u1

theorem c782 : W m 507 2 2 → False :=
  by
    intro a0
    have u0 := (c776 h ·)
    have u1 := (c777 h ·)
    have u2 := (c756 h ·)
    exact c246 h u2 a0 u0 u1

theorem c783 : ¬ W m 497 2 1 → False :=
  by
    intro a0
    have u0 := (c777 h ·)
    have u1 := (c779 h ·)
    have u2 := yes (c747 h ·)
    exact c373 h u2 a0 u0 u1

theorem c784 : ¬ W m 498 2 1 → False :=
  by
    intro a0
    have u0 := (c777 h ·)
    have u1 := (c779 h ·)
    have u2 := yes (c759 h ·)
    exact c130 h u2 a0 u0 u1

theorem c785 : E m 2 1 2 → False :=
  by
    intro a0
    have u0 := yes (c783 h ·)
    have u1 := yes (c748 h ·)
    have u2 := (c777 h ·)
    have u3 := (c779 h ·)
    have u4 := yes (c744 h ·)
    have u5 := yes (c750 h ·)
    have u6 := yes (c376 h a0 · u0)
    have u7 := yes (c381 h u6 ·)
    have u8 := (c282 h u7 ·)
    have u9 := (c429 h u7 ·)
    have u10 := (c492 h u7 ·)
    have u11 := (c280 h a0 u8 ·)
    have u12 := (c424 h a0 u9 ·)
    have u13 := (c490 h a0 u10 ·)
    have u14 := yes (c422 h u1 u12 u2 u3 ·)
    have u15 := (c278 h u14 u11 u4 ·)
    have u16 := (c488 h u14 u13 u5 ·)
    have u17 := yes (c275 h u15 ·)
    exact c487 h u17 u16

theorem c786 : ¬ E m 3 1 2 → False :=
  by
    intro a0
    have u0 := (c785 h ·)
    have u1 := (c777 h ·)
    have u2 := (c781 h ·)
    exact c680 h u0 u1 u2 a0

theorem c787 : E m 3 2 4 → False :=
  by
    intro a0
    have u0 := yes (c786 h ·)
    exact c115 h u0 a0

theorem c788 : W m 498 3 1 → False :=
  by
    intro a0
    have u0 := yes (c786 h ·)
    exact c139 h u0 a0

theorem c789 : ¬ W m 507 3 2 → False :=
  by
    intro a0
    have u0 := yes (c786 h ·)
    exact c254 h u0 a0

theorem c790 : ¬ E m 2 1 3 → False :=
  by
    intro a0
    have u0 := (c788 h ·)
    have u1 := (c785 h ·)
    have u2 := yes (c784 h ·)
    exact c136 h u2 u0 u1 a0

theorem c791 : ¬ E m 2 0 2 → False :=
  by
    intro a0
    have u0 := yes (c789 h ·)
    have u1 := (c785 h ·)
    have u2 := (c782 h ·)
    exact c251 h u2 u0 a0 u1

theorem c792 : E m 2 3 4 → False :=
  by
    intro a0
    have u0 := yes (c790 h ·)
    exact c100 h u0 a0

theorem c793 : E m 2 3 5 → False :=
  by
    intro a0
    have u0 := yes (c790 h ·)
    exact c101 h u0 a0

theorem c794 : E m 2 3 6 → False :=
  by
    intro a0
    have u0 := yes (c790 h ·)
    exact c102 h u0 a0

theorem c795 : E m 2 3 7 → False :=
  by
    intro a0
    have u0 := yes (c790 h ·)
    exact c103 h u0 a0

theorem c796 : E m 2 3 8 → False :=
  by
    intro a0
    have u0 := yes (c790 h ·)
    exact c104 h u0 a0

theorem c797 : E m 2 2 4 → False :=
  by
    intro a0
    have u0 := yes (c791 h ·)
    exact c88 h u0 a0

theorem c798 : ¬ E m 3 3 4 → False :=
  by
    intro a0
    have u0 := (c787 h ·)
    have u1 := (c792 h ·)
    have u2 := (c797 h ·)
    have u3 := (c780 h ·)
    have u4 := (c778 h ·)
    have u5 := (c613 h · a0)
    have u6 := yes (c609 h · u0 a0)
    have u7 := (c612 h · u5 u1)
    have u8 := yes (c605 h · u6 u2 u1)
    have u9 := (c611 h · u7 u3)
    have u10 := yes (c601 h · u8 u4 u3)
    have u11 := yes (c610 h u9 ·)
    exact c596 h u11 u10

theorem c799 : W m 228 3 3 → False :=
  by
    intro a0
    have u0 := yes (c798 h ·)
    exact c226 h u0 a0

theorem c800 : W m 452 3 3 → False :=
  by
    intro a0
    have u0 := yes (c798 h ·)
    exact c570 h u0 a0

theorem c801 : W m 212 3 3 → False :=
  by
    intro a0
    have u0 := yes (c798 h ·)
    exact c673 h u0 a0

theorem c802 : W m 228 2 3 → False :=
  by
    intro a0
    have u0 := (c799 h ·)
    have u1 := (c792 h ·)
    have u2 := (c794 h ·)
    have u3 := (c793 h ·)
    have u4 := (c795 h ·)
    have u5 := (c796 h ·)
    exact c225 h a0 u0 u1 u3 u2 u4 u5

theorem c803 : W m 452 2 3 → False :=
  by
    intro a0
    have u0 := (c800 h ·)
    have u1 := (c792 h ·)
    have u2 := (c793 h ·)
    exact c569 h a0 u0 u1 u2

theorem c804 : W m 212 2 3 → False :=
  by
    intro a0
    have u0 := (c801 h ·)
    have u1 := (c792 h ·)
    have u2 := (c794 h ·)
    have u3 := (c793 h ·)
    have u4 := (c795 h ·)
    have u5 := (c796 h ·)
    exact c672 h a0 u0 u1 u3 u2 u4 u5

theorem c805 : W m 228 1 2 → False :=
  by
    intro a0
    have u0 := (c802 h ·)
    have u1 := yes (c775 h ·)
    exact c221 h u1 u0 a0

theorem c806 : W m 228 1 3 → False :=
  by
    intro a0
    have u0 := (c802 h ·)
    have u1 := yes (c775 h ·)
    exact c222 h u1 u0 a0

theorem c807 : W m 452 1 2 → False :=
  by
    intro a0
    have u0 := (c803 h ·)
    have u1 := yes (c775 h ·)
    exact c565 h u1 u0 a0

theorem c808 : W m 212 1 2 → False :=
  by
    intro a0
    have u0 := (c804 h ·)
    have u1 := yes (c775 h ·)
    exact c671 h u1 u0 a0

theorem c809 : E m 0 2 5 → False :=
  by
    intro a0
    have u0 := (c805 h ·)
    exact c214 h a0 u0

theorem c810 : E m 0 2 3 → False :=
  by
    intro a0
    have u0 := (c806 h ·)
    exact c213 h a0 u0

theorem c811 : E m 0 2 4 → False :=
  by
    intro a0
    have u0 := (c808 h ·)
    exact c670 h a0 u0

theorem c812 : False :=
  by
    have u0 := (c809 h ·)
    have u1 := (c811 h ·)
    have u2 := (c807 h ·)
    have u3 := (c810 h ·)
    exact c564 h u2 u3 u1 u0

end DepthNineCase11

theorem Bounds.d9_prefix_11 : Bounds.d9_prefix_11.Statement := fun _ => DepthNineCase11.c812
