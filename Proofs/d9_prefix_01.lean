import Bounds.DepthNineStatements
open NinePrefix
namespace DepthNineCase01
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

private theorem finalYes {m : Layers} (h : (CompletesAt 1) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 1 x = r) (hi : i < 9) (one : outputOne x i) : W m r 4 i := by
  subst r
  exact (h x hx i hi).mpr one

private theorem finalNo {m : Layers} (h : (CompletesAt 1) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 1 x = r) (hi : i < 9) (zero : ¬ outputOne x i) : ¬ W m r 4 i := by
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
private theorem f0 (h : (CompletesAt 1) m) : ¬ W m 358 4 3 :=
  finalNo h (x := 206) (by decide) (by decide) (by decide) (by decide)

private theorem f1 (h : (CompletesAt 1) m) : W m 358 4 4 :=
  finalYes h (x := 206) (by decide) (by decide) (by decide) (by decide)

private theorem f2 (h : (CompletesAt 1) m) : ¬ W m 100 4 4 :=
  finalNo h (x := 76) (by decide) (by decide) (by decide) (by decide)

private theorem f3 (h : (CompletesAt 1) m) : ¬ W m 100 4 5 :=
  finalNo h (x := 76) (by decide) (by decide) (by decide) (by decide)

private theorem f4 (h : (CompletesAt 1) m) : ¬ W m 260 4 6 :=
  finalNo h (x := 130) (by decide) (by decide) (by decide) (by decide)

private theorem f5 (h : (CompletesAt 1) m) : ¬ W m 487 4 1 :=
  finalNo h (x := 463) (by decide) (by decide) (by decide) (by decide)

private theorem f6 (h : (CompletesAt 1) m) : W m 487 4 2 :=
  finalYes h (x := 463) (by decide) (by decide) (by decide) (by decide)

private theorem f7 (h : (CompletesAt 1) m) : W m 374 4 3 :=
  finalYes h (x := 222) (by decide) (by decide) (by decide) (by decide)

private theorem f8 (h : (CompletesAt 1) m) : ¬ W m 341 4 2 :=
  finalNo h (x := 341) (by decide) (by decide) (by decide) (by decide)

private theorem f9 (h : (CompletesAt 1) m) : ¬ W m 341 4 3 :=
  finalNo h (x := 341) (by decide) (by decide) (by decide) (by decide)

private theorem f10 (h : (CompletesAt 1) m) : ¬ W m 342 4 3 :=
  finalNo h (x := 214) (by decide) (by decide) (by decide) (by decide)

private theorem f11 (h : (CompletesAt 1) m) : ¬ W m 340 4 4 :=
  finalNo h (x := 85) (by decide) (by decide) (by decide) (by decide)

private theorem f12 (h : (CompletesAt 1) m) : W m 382 4 2 :=
  finalYes h (x := 254) (by decide) (by decide) (by decide) (by decide)

private theorem f13 (h : (CompletesAt 1) m) : ¬ W m 124 4 3 :=
  finalNo h (x := 124) (by decide) (by decide) (by decide) (by decide)

private theorem f14 (h : (CompletesAt 1) m) : ¬ W m 124 4 2 :=
  finalNo h (x := 124) (by decide) (by decide) (by decide) (by decide)

private theorem f15 (h : (CompletesAt 1) m) : W m 503 4 1 :=
  finalYes h (x := 479) (by decide) (by decide) (by decide) (by decide)

private theorem f16 (h : (CompletesAt 1) m) : ¬ W m 325 4 4 :=
  finalNo h (x := 325) (by decide) (by decide) (by decide) (by decide)

private theorem f17 (h : (CompletesAt 1) m) : ¬ W m 404 4 3 :=
  finalNo h (x := 147) (by decide) (by decide) (by decide) (by decide)

private theorem f18 (h : (CompletesAt 1) m) : ¬ W m 404 4 4 :=
  finalNo h (x := 147) (by decide) (by decide) (by decide) (by decide)

private theorem f19 (h : (CompletesAt 1) m) : ¬ W m 453 4 2 :=
  finalNo h (x := 327) (by decide) (by decide) (by decide) (by decide)

private theorem f20 (h : (CompletesAt 1) m) : ¬ W m 453 4 3 :=
  finalNo h (x := 327) (by decide) (by decide) (by decide) (by decide)

private theorem f21 (h : (CompletesAt 1) m) : ¬ W m 449 4 4 :=
  finalNo h (x := 263) (by decide) (by decide) (by decide) (by decide)

private theorem f22 (h : (CompletesAt 1) m) : ¬ W m 452 4 4 :=
  finalNo h (x := 71) (by decide) (by decide) (by decide) (by decide)

private theorem f23 (h : (CompletesAt 1) m) : ¬ W m 500 4 2 :=
  finalNo h (x := 95) (by decide) (by decide) (by decide) (by decide)

private theorem f24 (h : (CompletesAt 1) m) : ¬ W m 373 4 2 :=
  finalNo h (x := 349) (by decide) (by decide) (by decide) (by decide)

private theorem f25 (h : (CompletesAt 1) m) : ¬ W m 505 4 1 :=
  finalNo h (x := 319) (by decide) (by decide) (by decide) (by decide)

private theorem f26 (h : (CompletesAt 1) m) : ¬ W m 469 4 2 :=
  finalNo h (x := 343) (by decide) (by decide) (by decide) (by decide)

private theorem f27 (h : (CompletesAt 1) m) : ¬ W m 465 4 3 :=
  finalNo h (x := 279) (by decide) (by decide) (by decide) (by decide)

private theorem f28 (h : (CompletesAt 1) m) : ¬ W m 356 4 4 :=
  finalNo h (x := 77) (by decide) (by decide) (by decide) (by decide)

private theorem f29 (h : (CompletesAt 1) m) : ¬ W m 464 4 4 :=
  finalNo h (x := 23) (by decide) (by decide) (by decide) (by decide)

private theorem f30 (h : (CompletesAt 1) m) : ¬ W m 337 4 4 :=
  finalNo h (x := 277) (by decide) (by decide) (by decide) (by decide)

private theorem f31 (h : (CompletesAt 1) m) : ¬ W m 380 4 2 :=
  finalNo h (x := 125) (by decide) (by decide) (by decide) (by decide)

private theorem f32 (h : (CompletesAt 1) m) : ¬ W m 381 4 1 :=
  finalNo h (x := 381) (by decide) (by decide) (by decide) (by decide)

private theorem f33 (h : (CompletesAt 1) m) : W m 381 4 2 :=
  finalYes h (x := 381) (by decide) (by decide) (by decide) (by decide)

private theorem f34 (h : (CompletesAt 1) m) : ¬ W m 385 4 5 :=
  finalNo h (x := 259) (by decide) (by decide) (by decide) (by decide)

private theorem f35 (h : (CompletesAt 1) m) : ¬ W m 353 4 3 :=
  finalNo h (x := 269) (by decide) (by decide) (by decide) (by decide)

private theorem f36 (h : (CompletesAt 1) m) : ¬ W m 353 4 4 :=
  finalNo h (x := 269) (by decide) (by decide) (by decide) (by decide)

private theorem f37 (h : (CompletesAt 1) m) : ¬ W m 120 4 4 :=
  finalNo h (x := 60) (by decide) (by decide) (by decide) (by decide)

private theorem f38 (h : (CompletesAt 1) m) : ¬ W m 377 4 2 :=
  finalNo h (x := 317) (by decide) (by decide) (by decide) (by decide)

private theorem f39 (h : (CompletesAt 1) m) : ¬ W m 273 4 5 :=
  finalNo h (x := 273) (by decide) (by decide) (by decide) (by decide)

private theorem f40 (h : (CompletesAt 1) m) : ¬ W m 468 4 3 :=
  finalNo h (x := 87) (by decide) (by decide) (by decide) (by decide)

private theorem f41 (h : (CompletesAt 1) m) : ¬ W m 401 4 4 :=
  finalNo h (x := 275) (by decide) (by decide) (by decide) (by decide)

private theorem f42 (h : (CompletesAt 1) m) : ¬ W m 324 4 5 :=
  finalNo h (x := 69) (by decide) (by decide) (by decide) (by decide)

private theorem f43 (h : (CompletesAt 1) m) : ¬ W m 369 4 3 :=
  finalNo h (x := 285) (by decide) (by decide) (by decide) (by decide)

private theorem f44 (h : (CompletesAt 1) m) : ¬ W m 509 4 0 :=
  finalNo h (x := 383) (by decide) (by decide) (by decide) (by decide)

private theorem f45 (h : (CompletesAt 1) m) : ¬ W m 455 4 2 :=
  finalNo h (x := 455) (by decide) (by decide) (by decide) (by decide)

private theorem f46 (h : (CompletesAt 1) m) : ¬ W m 388 4 5 :=
  finalNo h (x := 131) (by decide) (by decide) (by decide) (by decide)

private theorem f47 (h : (CompletesAt 1) m) : ¬ W m 497 4 2 :=
  finalNo h (x := 287) (by decide) (by decide) (by decide) (by decide)

private theorem f48 (h : (CompletesAt 1) m) : W m 477 4 2 :=
  finalYes h (x := 443) (by decide) (by decide) (by decide) (by decide)

private theorem f49 (h : (CompletesAt 1) m) : ¬ W m 372 4 3 :=
  finalNo h (x := 93) (by decide) (by decide) (by decide) (by decide)

private theorem f50 (h : (CompletesAt 1) m) : ¬ W m 326 4 4 :=
  finalNo h (x := 198) (by decide) (by decide) (by decide) (by decide)

private theorem f51 (h : (CompletesAt 1) m) : ¬ W m 88 4 5 :=
  finalNo h (x := 56) (by decide) (by decide) (by decide) (by decide)

private theorem f52 (h : (CompletesAt 1) m) : ¬ W m 484 4 3 :=
  finalNo h (x := 79) (by decide) (by decide) (by decide) (by decide)

private theorem f53 (h : (CompletesAt 1) m) : W m 484 4 4 :=
  finalYes h (x := 79) (by decide) (by decide) (by decide) (by decide)

private theorem f54 (h : (CompletesAt 1) m) : ¬ W m 486 4 2 :=
  finalNo h (x := 207) (by decide) (by decide) (by decide) (by decide)

private theorem f55 (h : (CompletesAt 1) m) : W m 486 4 3 :=
  finalYes h (x := 207) (by decide) (by decide) (by decide) (by decide)

private theorem f56 (h : (CompletesAt 1) m) : W m 472 4 4 :=
  finalYes h (x := 59) (by decide) (by decide) (by decide) (by decide)

private theorem f57 (h : (CompletesAt 1) m) : ¬ W m 472 4 3 :=
  finalNo h (x := 59) (by decide) (by decide) (by decide) (by decide)

private theorem f58 (h : (CompletesAt 1) m) : ¬ W m 501 4 1 :=
  finalNo h (x := 351) (by decide) (by decide) (by decide) (by decide)

private theorem f59 (h : (CompletesAt 1) m) : W m 501 4 2 :=
  finalYes h (x := 351) (by decide) (by decide) (by decide) (by decide)

private theorem f60 (h : (CompletesAt 1) m) : W m 470 4 3 :=
  finalYes h (x := 215) (by decide) (by decide) (by decide) (by decide)

private theorem f61 (h : (CompletesAt 1) m) : ¬ W m 345 4 3 :=
  finalNo h (x := 313) (by decide) (by decide) (by decide) (by decide)

private theorem f62 (h : (CompletesAt 1) m) : ¬ W m 454 4 3 :=
  finalNo h (x := 199) (by decide) (by decide) (by decide) (by decide)

private theorem f63 (h : (CompletesAt 1) m) : ¬ W m 476 4 2 :=
  finalNo h (x := 187) (by decide) (by decide) (by decide) (by decide)

private theorem f64 (h : (CompletesAt 1) m) : W m 476 4 3 :=
  finalYes h (x := 187) (by decide) (by decide) (by decide) (by decide)

private theorem f65 (h : (CompletesAt 1) m) : ¬ W m 473 4 2 :=
  finalNo h (x := 315) (by decide) (by decide) (by decide) (by decide)

private theorem f66 (h : (CompletesAt 1) m) : W m 502 4 2 :=
  finalYes h (x := 223) (by decide) (by decide) (by decide) (by decide)

private theorem f67 (h : (CompletesAt 1) m) : W m 471 4 2 :=
  finalYes h (x := 471) (by decide) (by decide) (by decide) (by decide)

private theorem f68 (h : (CompletesAt 1) m) : W m 471 4 3 :=
  finalYes h (x := 471) (by decide) (by decide) (by decide) (by decide)

private theorem f69 (h : (CompletesAt 1) m) : ¬ W m 257 4 6 :=
  finalNo h (x := 257) (by decide) (by decide) (by decide) (by decide)

private theorem f70 (h : (CompletesAt 1) m) : ¬ W m 485 4 2 :=
  finalNo h (x := 335) (by decide) (by decide) (by decide) (by decide)

private theorem f71 (h : (CompletesAt 1) m) : ¬ W m 481 4 3 :=
  finalNo h (x := 271) (by decide) (by decide) (by decide) (by decide)

private theorem b0 {t : Nat} (lim : 1 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b1 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 7) (a6 : ¬ E m t 5 6) (a7 : ¬ E m t 5 7) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  have h7 : m.partner t 5 ≠ 7 := fun v => a7 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b2 {t : Nat} (lim : 1 ≤ m.partner t 1 ∧ m.partner t 1 < 1) : False := by
  omega

private theorem b3 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 7) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) (a6 : ¬ E m t 2 6) (a7 : ¬ E m t 2 7) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  have h6 : m.partner t 2 ≠ 6 := fun v => a6 ((edge m (by decide : 2 < 9)).mpr v)
  have h7 : m.partner t 2 ≠ 7 := fun v => a7 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b4 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 7) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) (a7 : ¬ E m t 3 7) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  have h7 : m.partner t 3 ≠ 7 := fun v => a7 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b5 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 8) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) (a6 : ¬ E m t 2 6) (a7 : ¬ E m t 2 7) (a8 : ¬ E m t 2 8) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  have h6 : m.partner t 2 ≠ 6 := fun v => a6 ((edge m (by decide : 2 < 9)).mpr v)
  have h7 : m.partner t 2 ≠ 7 := fun v => a7 ((edge m (by decide : 2 < 9)).mpr v)
  have h8 : m.partner t 2 ≠ 8 := fun v => a8 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b6 {t : Nat} (lim : 0 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a0 : ¬ E m t 0 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h0 : m.partner t 3 ≠ 0 := fun v => a0 ((show E m t 3 0 from (edge m (by decide : 3 < 9)).mpr v))
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b7 {t : Nat} (lim : 0 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a0 : ¬ E m t 0 4) (a1 : ¬ E m t 1 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h0 : m.partner t 4 ≠ 0 := fun v => a0 ((show E m t 4 0 from (edge m (by decide : 4 < 9)).mpr v))
  have h1 : m.partner t 4 ≠ 1 := fun v => a1 ((show E m t 4 1 from (edge m (by decide : 4 < 9)).mpr v))
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b8 {t : Nat} (lim : 0 ≤ m.partner t 1 ∧ m.partner t 1 < 1) (a0 : ¬ E m t 0 1) : False := by
  have h0 : m.partner t 1 ≠ 0 := fun v => a0 ((show E m t 1 0 from (edge m (by decide : 1 < 9)).mpr v))
  omega

private theorem b9 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 4) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b10 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 4) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) (a3 : ¬ E m t 0 3) (a4 : ¬ E m t 0 4) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  have h3 : m.partner t 0 ≠ 3 := fun v => a3 ((edge m (by decide : 0 < 9)).mpr v)
  have h4 : m.partner t 0 ≠ 4 := fun v => a4 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b11 {t : Nat} (lim : 0 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a0 : ¬ E m t 0 2) (a1 : ¬ E m t 1 2) : False := by
  have h0 : m.partner t 2 ≠ 0 := fun v => a0 ((show E m t 2 0 from (edge m (by decide : 2 < 9)).mpr v))
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b12 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 4) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b13 {t : Nat} (lim : 1 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a1 : ¬ E m t 1 3) (a2 : ¬ E m t 2 3) : False := by
  have h1 : m.partner t 3 ≠ 1 := fun v => a1 ((show E m t 3 1 from (edge m (by decide : 3 < 9)).mpr v))
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b14 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 7) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b15 {t : Nat} (lim : 1 ≤ m.partner t 2 ∧ m.partner t 2 < 2) (a1 : ¬ E m t 1 2) : False := by
  have h1 : m.partner t 2 ≠ 1 := fun v => a1 ((show E m t 2 1 from (edge m (by decide : 2 < 9)).mpr v))
  omega

private theorem b16 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 8) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) (a6 : ¬ E m t 3 6) (a7 : ¬ E m t 3 7) (a8 : ¬ E m t 3 8) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  have h6 : m.partner t 3 ≠ 6 := fun v => a6 ((edge m (by decide : 3 < 9)).mpr v)
  have h7 : m.partner t 3 ≠ 7 := fun v => a7 ((edge m (by decide : 3 < 9)).mpr v)
  have h8 : m.partner t 3 ≠ 8 := fun v => a8 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b17 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 6) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) (a6 : ¬ E m t 2 6) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  have h6 : m.partner t 2 ≠ 6 := fun v => a6 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b18 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 5) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) (a3 : ¬ E m t 0 3) (a4 : ¬ E m t 0 4) (a5 : ¬ E m t 0 5) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  have h3 : m.partner t 0 ≠ 3 := fun v => a3 ((edge m (by decide : 0 < 9)).mpr v)
  have h4 : m.partner t 0 ≠ 4 := fun v => a4 ((edge m (by decide : 0 < 9)).mpr v)
  have h5 : m.partner t 0 ≠ 5 := fun v => a5 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b19 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 5) (a3 : ¬ E m t 2 3) (a4 : ¬ E m t 2 4) (a5 : ¬ E m t 2 5) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  have h4 : m.partner t 2 ≠ 4 := fun v => a4 ((edge m (by decide : 2 < 9)).mpr v)
  have h5 : m.partner t 2 ≠ 5 := fun v => a5 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b20 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 5) (a4 : ¬ E m t 3 4) (a5 : ¬ E m t 3 5) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  have h5 : m.partner t 3 ≠ 5 := fun v => a5 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b21 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 5) (a5 : ¬ E m t 4 5) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b22 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 3) (a3 : ¬ E m t 2 3) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b23 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 2) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b24 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 2) (a2 : ¬ E m t 1 2) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b25 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 6) (a6 : ¬ E m t 5 6) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b26 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 6) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b27 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 1) (a1 : ¬ E m t 0 1) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b28 {t : Nat} (lim : 0 ≤ m.partner t 0 ∧ m.partner t 0 < 0) : False := by
  omega

private theorem b29 {t : Nat} (lim : 0 < m.partner t 0 ∧ m.partner t 0 ≤ 3) (a1 : ¬ E m t 0 1) (a2 : ¬ E m t 0 2) (a3 : ¬ E m t 0 3) : False := by
  have h1 : m.partner t 0 ≠ 1 := fun v => a1 ((edge m (by decide : 0 < 9)).mpr v)
  have h2 : m.partner t 0 ≠ 2 := fun v => a2 ((edge m (by decide : 0 < 9)).mpr v)
  have h3 : m.partner t 0 ≠ 3 := fun v => a3 ((edge m (by decide : 0 < 9)).mpr v)
  omega

private theorem b30 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 3) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b31 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 3) : False := by
  omega

private theorem b32 {t : Nat} (lim : 0 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a0 : ¬ E m t 0 5) (a1 : ¬ E m t 1 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h0 : m.partner t 5 ≠ 0 := fun v => a0 ((show E m t 5 0 from (edge m (by decide : 5 < 9)).mpr v))
  have h1 : m.partner t 5 ≠ 1 := fun v => a1 ((show E m t 5 1 from (edge m (by decide : 5 < 9)).mpr v))
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b33 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 7) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) (a5 : ¬ E m t 1 5) (a6 : ¬ E m t 1 6) (a7 : ¬ E m t 1 7) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  have h5 : m.partner t 1 ≠ 5 := fun v => a5 ((edge m (by decide : 1 < 9)).mpr v)
  have h6 : m.partner t 1 ≠ 6 := fun v => a6 ((edge m (by decide : 1 < 9)).mpr v)
  have h7 : m.partner t 1 ≠ 7 := fun v => a7 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b34 {t : Nat} (lim : 2 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a2 : ¬ E m t 2 3) : False := by
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b35 {t : Nat} (lim : 2 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b36 {t : Nat} (lim : 3 < m.partner t 3 ∧ m.partner t 3 ≤ 4) (a4 : ¬ E m t 3 4) : False := by
  have h4 : m.partner t 3 ≠ 4 := fun v => a4 ((edge m (by decide : 3 < 9)).mpr v)
  omega

private theorem b37 {t : Nat} (lim : 2 ≤ m.partner t 2 ∧ m.partner t 2 < 2) : False := by
  omega

private theorem b38 {t : Nat} (lim : 3 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b39 {t : Nat} (lim : 3 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a3 : ¬ E m t 3 4) : False := by
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b40 {t : Nat} (lim : 1 < m.partner t 1 ∧ m.partner t 1 ≤ 5) (a2 : ¬ E m t 1 2) (a3 : ¬ E m t 1 3) (a4 : ¬ E m t 1 4) (a5 : ¬ E m t 1 5) : False := by
  have h2 : m.partner t 1 ≠ 2 := fun v => a2 ((edge m (by decide : 1 < 9)).mpr v)
  have h3 : m.partner t 1 ≠ 3 := fun v => a3 ((edge m (by decide : 1 < 9)).mpr v)
  have h4 : m.partner t 1 ≠ 4 := fun v => a4 ((edge m (by decide : 1 < 9)).mpr v)
  have h5 : m.partner t 1 ≠ 5 := fun v => a5 ((edge m (by decide : 1 < 9)).mpr v)
  omega

private theorem b41 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 5) : False := by
  omega

variable (h : (CompletesAt 1) m)
include h

theorem c0 : E m 0 0 1 → E m 0 0 2 → False :=
  fun a0 a1 => X 0 1 2 0 lt09 (by decide) a0 a1

theorem c1 : E m 0 0 1 → E m 0 0 3 → False :=
  fun a0 a1 => X 0 1 3 0 lt09 (by decide) a0 a1

theorem c2 : E m 0 0 2 → E m 0 0 3 → False :=
  fun a0 a1 => X 0 2 3 0 lt09 (by decide) a0 a1

theorem c3 : E m 0 0 2 → E m 0 0 4 → False :=
  fun a0 a1 => X 0 2 4 0 lt09 (by decide) a0 a1

theorem c4 : E m 0 0 2 → E m 0 0 5 → False :=
  fun a0 a1 => X 0 2 5 0 lt09 (by decide) a0 a1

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

theorem c11 : E m 0 1 3 → E m 0 1 4 → False :=
  fun a0 a1 => X 1 3 4 0 lt19 (by decide) a0 a1

theorem c12 : E m 0 1 3 → E m 0 1 5 → False :=
  fun a0 a1 => X 1 3 5 0 lt19 (by decide) a0 a1

theorem c13 : E m 0 0 2 → E m 0 1 2 → False :=
  fun a0 a1 => X 2 0 1 0 lt29 (by decide) a0 a1

theorem c14 : E m 0 0 2 → E m 0 2 3 → False :=
  fun a0 a1 => X 2 0 3 0 lt29 (by decide) a0 a1

theorem c15 : E m 0 0 2 → E m 0 2 4 → False :=
  fun a0 a1 => X 2 0 4 0 lt29 (by decide) a0 a1

theorem c16 : E m 0 0 2 → E m 0 2 5 → False :=
  fun a0 a1 => X 2 0 5 0 lt29 (by decide) a0 a1

theorem c17 : E m 0 0 2 → E m 0 2 6 → False :=
  fun a0 a1 => X 2 0 6 0 lt29 (by decide) a0 a1

theorem c18 : E m 0 0 2 → E m 0 2 7 → False :=
  fun a0 a1 => X 2 0 7 0 lt29 (by decide) a0 a1

theorem c19 : E m 0 0 2 → E m 0 2 8 → False :=
  fun a0 a1 => X 2 0 8 0 lt29 (by decide) a0 a1

theorem c20 : E m 0 1 2 → E m 0 2 3 → False :=
  fun a0 a1 => X 2 1 3 0 lt29 (by decide) a0 a1

theorem c21 : E m 0 2 3 → E m 0 2 5 → False :=
  fun a0 a1 => X 2 3 5 0 lt29 (by decide) a0 a1

theorem c22 : E m 0 0 3 → E m 0 1 3 → False :=
  fun a0 a1 => X 3 0 1 0 lt39 (by decide) a0 a1

theorem c23 : E m 0 0 3 → E m 0 2 3 → False :=
  fun a0 a1 => X 3 0 2 0 lt39 (by decide) a0 a1

theorem c24 : E m 0 0 3 → E m 0 3 4 → False :=
  fun a0 a1 => X 3 0 4 0 lt39 (by decide) a0 a1

theorem c25 : E m 0 0 3 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 0 5 0 lt39 (by decide) a0 a1

theorem c26 : E m 0 0 3 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 0 6 0 lt39 (by decide) a0 a1

theorem c27 : E m 0 0 3 → E m 0 3 7 → False :=
  fun a0 a1 => X 3 0 7 0 lt39 (by decide) a0 a1

theorem c28 : E m 0 0 3 → E m 0 3 8 → False :=
  fun a0 a1 => X 3 0 8 0 lt39 (by decide) a0 a1

theorem c29 : E m 0 1 3 → E m 0 2 3 → False :=
  fun a0 a1 => X 3 1 2 0 lt39 (by decide) a0 a1

theorem c30 : E m 0 1 3 → E m 0 3 4 → False :=
  fun a0 a1 => X 3 1 4 0 lt39 (by decide) a0 a1

theorem c31 : E m 0 1 3 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 1 5 0 lt39 (by decide) a0 a1

theorem c32 : E m 0 1 3 → E m 0 3 6 → False :=
  fun a0 a1 => X 3 1 6 0 lt39 (by decide) a0 a1

theorem c33 : E m 0 1 3 → E m 0 3 7 → False :=
  fun a0 a1 => X 3 1 7 0 lt39 (by decide) a0 a1

theorem c34 : E m 0 1 3 → E m 0 3 8 → False :=
  fun a0 a1 => X 3 1 8 0 lt39 (by decide) a0 a1

theorem c35 : E m 0 2 3 → E m 0 3 5 → False :=
  fun a0 a1 => X 3 2 5 0 lt39 (by decide) a0 a1

theorem c36 : E m 0 0 4 → E m 0 1 4 → False :=
  fun a0 a1 => X 4 0 1 0 lt49 (by decide) a0 a1

theorem c37 : E m 0 0 4 → E m 0 2 4 → False :=
  fun a0 a1 => X 4 0 2 0 lt49 (by decide) a0 a1

theorem c38 : E m 0 0 4 → E m 0 3 4 → False :=
  fun a0 a1 => X 4 0 3 0 lt49 (by decide) a0 a1

theorem c39 : E m 0 1 4 → E m 0 2 4 → False :=
  fun a0 a1 => X 4 1 2 0 lt49 (by decide) a0 a1

theorem c40 : E m 0 2 4 → E m 0 3 4 → False :=
  fun a0 a1 => X 4 2 3 0 lt49 (by decide) a0 a1

theorem c41 : E m 0 0 5 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 0 7 0 lt59 (by decide) a0 a1

theorem c42 : E m 0 1 5 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 1 7 0 lt59 (by decide) a0 a1

theorem c43 : E m 0 2 5 → E m 0 4 5 → False :=
  fun a0 a1 => X 5 2 4 0 lt59 (by decide) a0 a1

theorem c44 : E m 1 0 1 → E m 1 0 3 → False :=
  fun a0 a1 => X 0 1 3 1 lt09 (by decide) a0 a1

theorem c45 : E m 1 0 2 → E m 1 0 3 → False :=
  fun a0 a1 => X 0 2 3 1 lt09 (by decide) a0 a1

theorem c46 : E m 1 0 1 → E m 1 1 2 → False :=
  fun a0 a1 => X 1 0 2 1 lt19 (by decide) a0 a1

theorem c47 : E m 1 0 1 → E m 1 1 3 → False :=
  fun a0 a1 => X 1 0 3 1 lt19 (by decide) a0 a1

theorem c48 : E m 1 0 1 → E m 1 1 4 → False :=
  fun a0 a1 => X 1 0 4 1 lt19 (by decide) a0 a1

theorem c49 : E m 1 1 2 → E m 1 1 3 → False :=
  fun a0 a1 => X 1 2 3 1 lt19 (by decide) a0 a1

theorem c50 : E m 1 0 2 → E m 1 1 2 → False :=
  fun a0 a1 => X 2 0 1 1 lt29 (by decide) a0 a1

theorem c51 : E m 1 0 2 → E m 1 2 3 → False :=
  fun a0 a1 => X 2 0 3 1 lt29 (by decide) a0 a1

theorem c52 : E m 1 0 2 → E m 1 2 4 → False :=
  fun a0 a1 => X 2 0 4 1 lt29 (by decide) a0 a1

theorem c53 : E m 1 0 2 → E m 1 2 5 → False :=
  fun a0 a1 => X 2 0 5 1 lt29 (by decide) a0 a1

theorem c54 : E m 1 0 2 → E m 1 2 6 → False :=
  fun a0 a1 => X 2 0 6 1 lt29 (by decide) a0 a1

theorem c55 : E m 1 0 2 → E m 1 2 7 → False :=
  fun a0 a1 => X 2 0 7 1 lt29 (by decide) a0 a1

theorem c56 : E m 1 0 2 → E m 1 2 8 → False :=
  fun a0 a1 => X 2 0 8 1 lt29 (by decide) a0 a1

theorem c57 : E m 1 1 2 → E m 1 2 3 → False :=
  fun a0 a1 => X 2 1 3 1 lt29 (by decide) a0 a1

theorem c58 : E m 1 1 2 → E m 1 2 4 → False :=
  fun a0 a1 => X 2 1 4 1 lt29 (by decide) a0 a1

theorem c59 : E m 1 1 2 → E m 1 2 5 → False :=
  fun a0 a1 => X 2 1 5 1 lt29 (by decide) a0 a1

theorem c60 : E m 1 1 2 → E m 1 2 6 → False :=
  fun a0 a1 => X 2 1 6 1 lt29 (by decide) a0 a1

theorem c61 : E m 1 1 2 → E m 1 2 7 → False :=
  fun a0 a1 => X 2 1 7 1 lt29 (by decide) a0 a1

theorem c62 : E m 1 1 2 → E m 1 2 8 → False :=
  fun a0 a1 => X 2 1 8 1 lt29 (by decide) a0 a1

theorem c63 : E m 1 2 3 → E m 1 2 4 → False :=
  fun a0 a1 => X 2 3 4 1 lt29 (by decide) a0 a1

theorem c64 : E m 1 0 3 → E m 1 1 3 → False :=
  fun a0 a1 => X 3 0 1 1 lt39 (by decide) a0 a1

theorem c65 : E m 1 0 3 → E m 1 2 3 → False :=
  fun a0 a1 => X 3 0 2 1 lt39 (by decide) a0 a1

theorem c66 : E m 1 0 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 0 4 1 lt39 (by decide) a0 a1

theorem c67 : E m 1 1 3 → E m 1 2 3 → False :=
  fun a0 a1 => X 3 1 2 1 lt39 (by decide) a0 a1

theorem c68 : E m 1 2 3 → E m 1 3 4 → False :=
  fun a0 a1 => X 3 2 4 1 lt39 (by decide) a0 a1

theorem c69 : E m 1 2 3 → E m 1 3 5 → False :=
  fun a0 a1 => X 3 2 5 1 lt39 (by decide) a0 a1

theorem c70 : E m 1 2 3 → E m 1 3 6 → False :=
  fun a0 a1 => X 3 2 6 1 lt39 (by decide) a0 a1

theorem c71 : E m 1 2 3 → E m 1 3 7 → False :=
  fun a0 a1 => X 3 2 7 1 lt39 (by decide) a0 a1

theorem c72 : E m 1 2 3 → E m 1 3 8 → False :=
  fun a0 a1 => X 3 2 8 1 lt39 (by decide) a0 a1

theorem c73 : E m 1 0 4 → E m 1 2 4 → False :=
  fun a0 a1 => X 4 0 2 1 lt49 (by decide) a0 a1

theorem c74 : E m 1 1 4 → E m 1 3 4 → False :=
  fun a0 a1 => X 4 1 3 1 lt49 (by decide) a0 a1

theorem c75 : E m 1 0 5 → E m 1 3 5 → False :=
  fun a0 a1 => X 5 0 3 1 lt59 (by decide) a0 a1

theorem c76 : E m 1 2 5 → E m 1 3 5 → False :=
  fun a0 a1 => X 5 2 3 1 lt59 (by decide) a0 a1

theorem c77 : E m 1 2 5 → E m 1 4 5 → False :=
  fun a0 a1 => X 5 2 4 1 lt59 (by decide) a0 a1

theorem c78 : E m 2 0 1 → E m 2 0 2 → False :=
  fun a0 a1 => X 0 1 2 2 lt09 (by decide) a0 a1

theorem c79 : E m 2 0 1 → E m 2 0 3 → False :=
  fun a0 a1 => X 0 1 3 2 lt09 (by decide) a0 a1

theorem c80 : E m 2 0 1 → E m 2 1 2 → False :=
  fun a0 a1 => X 1 0 2 2 lt19 (by decide) a0 a1

theorem c81 : E m 2 0 1 → E m 2 1 3 → False :=
  fun a0 a1 => X 1 0 3 2 lt19 (by decide) a0 a1

theorem c82 : E m 2 0 1 → E m 2 1 4 → False :=
  fun a0 a1 => X 1 0 4 2 lt19 (by decide) a0 a1

theorem c83 : E m 2 0 2 → E m 2 1 2 → False :=
  fun a0 a1 => X 2 0 1 2 lt29 (by decide) a0 a1

theorem c84 : E m 2 0 2 → E m 2 2 3 → False :=
  fun a0 a1 => X 2 0 3 2 lt29 (by decide) a0 a1

theorem c85 : E m 2 0 2 → E m 2 2 4 → False :=
  fun a0 a1 => X 2 0 4 2 lt29 (by decide) a0 a1

theorem c86 : E m 2 0 2 → E m 2 2 5 → False :=
  fun a0 a1 => X 2 0 5 2 lt29 (by decide) a0 a1

theorem c87 : E m 2 0 2 → E m 2 2 6 → False :=
  fun a0 a1 => X 2 0 6 2 lt29 (by decide) a0 a1

theorem c88 : E m 2 0 2 → E m 2 2 7 → False :=
  fun a0 a1 => X 2 0 7 2 lt29 (by decide) a0 a1

theorem c89 : E m 2 0 2 → E m 2 2 8 → False :=
  fun a0 a1 => X 2 0 8 2 lt29 (by decide) a0 a1

theorem c90 : E m 2 1 2 → E m 2 2 3 → False :=
  fun a0 a1 => X 2 1 3 2 lt29 (by decide) a0 a1

theorem c91 : E m 2 1 2 → E m 2 2 4 → False :=
  fun a0 a1 => X 2 1 4 2 lt29 (by decide) a0 a1

theorem c92 : E m 2 1 2 → E m 2 2 5 → False :=
  fun a0 a1 => X 2 1 5 2 lt29 (by decide) a0 a1

theorem c93 : E m 2 1 2 → E m 2 2 6 → False :=
  fun a0 a1 => X 2 1 6 2 lt29 (by decide) a0 a1

theorem c94 : E m 2 1 2 → E m 2 2 7 → False :=
  fun a0 a1 => X 2 1 7 2 lt29 (by decide) a0 a1

theorem c95 : E m 2 1 2 → E m 2 2 8 → False :=
  fun a0 a1 => X 2 1 8 2 lt29 (by decide) a0 a1

theorem c96 : E m 2 2 3 → E m 2 2 4 → False :=
  fun a0 a1 => X 2 3 4 2 lt29 (by decide) a0 a1

theorem c97 : E m 2 0 3 → E m 2 1 3 → False :=
  fun a0 a1 => X 3 0 1 2 lt39 (by decide) a0 a1

theorem c98 : E m 2 0 3 → E m 2 2 3 → False :=
  fun a0 a1 => X 3 0 2 2 lt39 (by decide) a0 a1

theorem c99 : E m 2 0 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 0 4 2 lt39 (by decide) a0 a1

theorem c100 : E m 2 0 3 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 0 5 2 lt39 (by decide) a0 a1

theorem c101 : E m 2 0 3 → E m 2 3 6 → False :=
  fun a0 a1 => X 3 0 6 2 lt39 (by decide) a0 a1

theorem c102 : E m 2 0 3 → E m 2 3 7 → False :=
  fun a0 a1 => X 3 0 7 2 lt39 (by decide) a0 a1

theorem c103 : E m 2 0 3 → E m 2 3 8 → False :=
  fun a0 a1 => X 3 0 8 2 lt39 (by decide) a0 a1

theorem c104 : E m 2 1 3 → E m 2 2 3 → False :=
  fun a0 a1 => X 3 1 2 2 lt39 (by decide) a0 a1

theorem c105 : E m 2 1 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 1 4 2 lt39 (by decide) a0 a1

theorem c106 : E m 2 1 3 → E m 2 3 5 → False :=
  fun a0 a1 => X 3 1 5 2 lt39 (by decide) a0 a1

theorem c107 : E m 2 1 3 → E m 2 3 6 → False :=
  fun a0 a1 => X 3 1 6 2 lt39 (by decide) a0 a1

theorem c108 : E m 2 1 3 → E m 2 3 7 → False :=
  fun a0 a1 => X 3 1 7 2 lt39 (by decide) a0 a1

theorem c109 : E m 2 1 3 → E m 2 3 8 → False :=
  fun a0 a1 => X 3 1 8 2 lt39 (by decide) a0 a1

theorem c110 : E m 2 2 3 → E m 2 3 4 → False :=
  fun a0 a1 => X 3 2 4 2 lt39 (by decide) a0 a1

theorem c111 : E m 2 2 3 → E m 2 3 8 → False :=
  fun a0 a1 => X 3 2 8 2 lt39 (by decide) a0 a1

theorem c112 : E m 2 0 4 → E m 2 2 4 → False :=
  fun a0 a1 => X 4 0 2 2 lt49 (by decide) a0 a1

theorem c113 : E m 2 1 4 → E m 2 4 5 → False :=
  fun a0 a1 => X 4 1 5 2 lt49 (by decide) a0 a1

theorem c114 : E m 2 2 4 → E m 2 3 4 → False :=
  fun a0 a1 => X 4 2 3 2 lt49 (by decide) a0 a1

theorem c115 : E m 2 2 5 → E m 2 4 5 → False :=
  fun a0 a1 => X 5 2 4 2 lt59 (by decide) a0 a1

theorem c116 : E m 3 0 1 → E m 3 0 2 → False :=
  fun a0 a1 => X 0 1 2 3 lt09 (by decide) a0 a1

theorem c117 : E m 3 0 1 → E m 3 1 2 → False :=
  fun a0 a1 => X 1 0 2 3 lt19 (by decide) a0 a1

theorem c118 : E m 3 1 2 → E m 3 1 3 → False :=
  fun a0 a1 => X 1 2 3 3 lt19 (by decide) a0 a1

theorem c119 : E m 3 1 2 → E m 3 1 4 → False :=
  fun a0 a1 => X 1 2 4 3 lt19 (by decide) a0 a1

theorem c120 : E m 3 1 2 → E m 3 2 3 → False :=
  fun a0 a1 => X 2 1 3 3 lt29 (by decide) a0 a1

theorem c121 : E m 3 1 2 → E m 3 2 4 → False :=
  fun a0 a1 => X 2 1 4 3 lt29 (by decide) a0 a1

theorem c122 : E m 3 1 2 → E m 3 2 5 → False :=
  fun a0 a1 => X 2 1 5 3 lt29 (by decide) a0 a1

theorem c123 : E m 3 1 2 → E m 3 2 6 → False :=
  fun a0 a1 => X 2 1 6 3 lt29 (by decide) a0 a1

theorem c124 : E m 3 1 2 → E m 3 2 7 → False :=
  fun a0 a1 => X 2 1 7 3 lt29 (by decide) a0 a1

theorem c125 : E m 3 1 2 → E m 3 2 8 → False :=
  fun a0 a1 => X 2 1 8 3 lt29 (by decide) a0 a1

theorem c126 : E m 3 2 4 → E m 3 2 5 → False :=
  fun a0 a1 => X 2 4 5 3 lt29 (by decide) a0 a1

theorem c127 : E m 3 1 3 → E m 3 2 3 → False :=
  fun a0 a1 => X 3 1 2 3 lt39 (by decide) a0 a1

theorem c128 : E m 3 2 3 → E m 3 3 4 → False :=
  fun a0 a1 => X 3 2 4 3 lt39 (by decide) a0 a1

theorem c129 : E m 3 2 3 → E m 3 3 5 → False :=
  fun a0 a1 => X 3 2 5 3 lt39 (by decide) a0 a1

theorem c130 : E m 3 2 4 → E m 3 3 4 → False :=
  fun a0 a1 => X 4 2 3 3 lt49 (by decide) a0 a1

theorem c131 : E m 3 3 5 → E m 3 4 5 → False :=
  fun a0 a1 => X 5 3 4 3 lt59 (by decide) a0 a1

theorem c132 : E m 0 1 2 → ¬ W m 358 1 1 → False :=
  fun a0 a1 => G2 358 0 1 2 lt12 lt29 a0 a1 rfl rfl

theorem c133 : E m 0 1 3 → W m 358 1 1 → False :=
  fun a0 a1 => G1 358 0 1 3 lt13 lt39 a0 a1 bitZero

theorem c134 : E m 0 1 3 → ¬ W m 358 1 3 → False :=
  fun a0 a1 => G3 358 0 1 3 lt13 lt39 a0 a1 rfl

theorem c135 : E m 0 1 5 → ¬ W m 358 1 1 → False :=
  fun a0 a1 => G2 358 0 1 5 lt15 lt59 a0 a1 rfl rfl

theorem c136 : E m 0 2 5 → ¬ W m 358 1 2 → False :=
  fun a0 a1 => G2 358 0 2 5 lt25 lt59 a0 a1 rfl rfl

theorem c137 : E m 0 2 6 → ¬ W m 358 1 2 → False :=
  fun a0 a1 => G2 358 0 2 6 lt26 lt69 a0 a1 rfl rfl

theorem c138 : E m 0 5 6 → ¬ W m 358 1 5 → False :=
  fun a0 a1 => G2 358 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c139 : W m 358 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b0 (t := 0) (rises (r := 358) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c140 : ¬ W m 358 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b1 (t := 0) (drops (r := 358) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c141 : E m 1 1 3 → ¬ W m 358 2 3 → W m 358 1 1 → False :=
  fun a0 a1 a2 => G3 358 1 1 3 lt13 lt39 a0 a1 a2

theorem c142 : E m 1 3 5 → ¬ W m 358 2 3 → W m 358 1 3 → W m 358 1 5 → False :=
  fun a0 a1 a2 a3 => G2 358 1 3 5 lt35 lt59 a0 a1 a2 a3

theorem c143 : ¬ W m 358 1 1 → W m 358 2 1 → False :=
  fun a0 a1 => b2 (t := 1) (rises (r := 358) (i := 1) (b := 1) (by decide) (by decide) a0 a1)

theorem c144 : W m 358 1 2 → ¬ W m 358 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → ¬ E m 1 2 7 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b3 (t := 1) (drops (r := 358) (i := 2) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c145 : ¬ W m 358 1 4 → W m 358 2 4 → ¬ E m 1 1 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b0 (t := 1) (rises (r := 358) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c146 : E m 2 1 2 → ¬ W m 358 3 2 → W m 358 2 2 → False :=
  fun a0 a1 a2 => G4 358 2 1 2 lt12 lt29 a0 a1 a2

theorem c147 : E m 2 1 4 → W m 358 3 4 → ¬ W m 358 2 1 → ¬ W m 358 2 4 → False :=
  fun a0 a1 a2 a3 => G5 358 2 1 4 lt14 lt49 a0 a1 a2 a3

theorem c148 : W m 358 2 3 → ¬ W m 358 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b4 (t := 2) (drops (r := 358) (i := 3) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c149 : E m 3 2 3 → W m 358 3 2 → False :=
  fun a0 a1 => G3 358 3 2 3 lt23 lt39 a0 (f0 h) a1

theorem c150 : E m 3 2 3 → W m 358 3 3 → False :=
  fun a0 a1 => G4 358 3 2 3 lt23 lt39 a0 (f0 h) a1

theorem c151 : ¬ W m 358 3 4 → ¬ E m 3 1 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 a3 => b0 (t := 3) (rises (r := 358) (i := 4) (b := 1) (by decide) (by decide) a0 (f1 h)) a1 a2 a3

theorem c152 : E m 0 2 5 → ¬ W m 100 1 2 → False :=
  fun a0 a1 => G2 100 0 2 5 lt25 lt59 a0 a1 rfl rfl

theorem c153 : E m 0 2 6 → ¬ W m 100 1 2 → False :=
  fun a0 a1 => G2 100 0 2 6 lt26 lt69 a0 a1 rfl rfl

theorem c154 : ¬ W m 100 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → ¬ E m 0 2 7 → ¬ E m 0 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b5 (t := 0) (drops (r := 100) (i := 2) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5 a6

theorem c155 : E m 1 2 4 → ¬ W m 100 2 4 → W m 100 1 2 → False :=
  fun a0 a1 a2 => G3 100 1 2 4 lt24 lt49 a0 a1 a2

theorem c156 : W m 100 1 2 → ¬ W m 100 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → ¬ E m 1 2 7 → ¬ E m 1 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b5 (t := 1) (drops (r := 100) (i := 2) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c157 : E m 2 2 3 → ¬ W m 100 3 3 → W m 100 2 2 → False :=
  fun a0 a1 a2 => G3 100 2 2 3 lt23 lt39 a0 a1 a2

theorem c158 : E m 2 4 5 → ¬ W m 100 3 5 → W m 100 2 4 → False :=
  fun a0 a1 a2 => G3 100 2 4 5 lt45 lt59 a0 a1 a2

theorem c159 : E m 3 3 4 → W m 100 3 3 → False :=
  fun a0 a1 => G3 100 3 3 4 lt34 lt49 a0 (f2 h) a1

theorem c160 : E m 3 3 5 → W m 100 3 5 → False :=
  fun a0 a1 => G4 100 3 3 5 lt35 lt59 a0 (f3 h) a1

theorem c161 : ¬ W m 260 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → ¬ E m 0 2 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b3 (t := 0) (drops (r := 260) (i := 2) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c162 : E m 1 2 3 → ¬ W m 260 2 3 → W m 260 1 2 → False :=
  fun a0 a1 a2 => G3 260 1 2 3 lt23 lt39 a0 a1 a2

theorem c163 : E m 2 3 5 → ¬ W m 260 3 5 → W m 260 2 3 → False :=
  fun a0 a1 a2 => G3 260 2 3 5 lt35 lt59 a0 a1 a2

theorem c164 : E m 3 5 6 → W m 260 3 5 → False :=
  fun a0 a1 => G3 260 3 5 6 lt56 lt69 a0 (f4 h) a1

theorem c165 : E m 0 0 2 → ¬ W m 487 1 0 → False :=
  fun a0 a1 => G2 487 0 0 2 lt02 lt29 a0 a1 rfl rfl

theorem c166 : E m 0 0 2 → ¬ W m 487 1 2 → False :=
  fun a0 a1 => G3 487 0 0 2 lt02 lt29 a0 a1 rfl

theorem c167 : E m 0 0 3 → W m 487 1 0 → False :=
  fun a0 a1 => G1 487 0 0 3 lt03 lt39 a0 a1 bitZero

theorem c168 : E m 0 1 3 → W m 487 1 1 → False :=
  fun a0 a1 => G1 487 0 1 3 lt13 lt39 a0 a1 bitZero

theorem c169 : E m 0 1 3 → ¬ W m 487 1 3 → False :=
  fun a0 a1 => G3 487 0 1 3 lt13 lt39 a0 a1 rfl

theorem c170 : E m 0 1 4 → W m 487 1 1 → False :=
  fun a0 a1 => G1 487 0 1 4 lt14 lt49 a0 a1 bitZero

theorem c171 : E m 0 2 4 → W m 487 1 2 → False :=
  fun a0 a1 => G1 487 0 2 4 lt24 lt49 a0 a1 bitZero

theorem c172 : E m 0 3 4 → W m 487 1 4 → False :=
  fun a0 a1 => G5 487 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c173 : W m 487 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b6 (t := 0) (rises (r := 487) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c174 : W m 487 1 4 → ¬ E m 0 0 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b7 (t := 0) (rises (r := 487) (i := 4) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c175 : E m 1 0 2 → ¬ W m 487 2 0 → W m 487 1 0 → W m 487 1 2 → False :=
  fun a0 a1 a2 a3 => G2 487 1 0 2 lt02 lt29 a0 a1 a2 a3

theorem c176 : E m 1 0 2 → ¬ W m 487 2 2 → W m 487 1 0 → False :=
  fun a0 a1 a2 => G3 487 1 0 2 lt02 lt29 a0 a1 a2

theorem c177 : E m 1 0 2 → W m 487 2 2 → ¬ W m 487 1 0 → ¬ W m 487 1 2 → False :=
  fun a0 a1 a2 a3 => G5 487 1 0 2 lt02 lt29 a0 a1 a2 a3

theorem c178 : E m 1 0 3 → ¬ W m 487 2 0 → W m 487 1 0 → W m 487 1 3 → False :=
  fun a0 a1 a2 a3 => G2 487 1 0 3 lt03 lt39 a0 a1 a2 a3

theorem c179 : E m 1 0 3 → ¬ W m 487 2 3 → W m 487 1 0 → False :=
  fun a0 a1 a2 => G3 487 1 0 3 lt03 lt39 a0 a1 a2

theorem c180 : E m 1 1 3 → W m 487 2 3 → ¬ W m 487 1 1 → ¬ W m 487 1 3 → False :=
  fun a0 a1 a2 a3 => G5 487 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c181 : E m 1 2 4 → W m 487 2 2 → ¬ W m 487 1 4 → False :=
  fun a0 a1 a2 => G1 487 1 2 4 lt24 lt49 a0 a1 a2

theorem c182 : ¬ W m 487 1 1 → W m 487 2 1 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b8 (t := 1) (rises (r := 487) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c183 : W m 487 1 2 → ¬ W m 487 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b9 (t := 1) (drops (r := 487) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c184 : E m 2 0 1 → W m 487 3 0 → ¬ W m 487 2 1 → False :=
  fun a0 a1 a2 => G1 487 2 0 1 lt01 lt19 a0 a1 a2

theorem c185 : E m 2 0 1 → ¬ W m 487 3 1 → W m 487 2 0 → False :=
  fun a0 a1 a2 => G3 487 2 0 1 lt01 lt19 a0 a1 a2

theorem c186 : E m 2 0 2 → ¬ W m 487 3 0 → W m 487 2 0 → W m 487 2 2 → False :=
  fun a0 a1 a2 a3 => G2 487 2 0 2 lt02 lt29 a0 a1 a2 a3

theorem c187 : E m 2 1 2 → W m 487 3 2 → ¬ W m 487 2 1 → ¬ W m 487 2 2 → False :=
  fun a0 a1 a2 a3 => G5 487 2 1 2 lt12 lt29 a0 a1 a2 a3

theorem c188 : E m 2 2 3 → W m 487 3 2 → ¬ W m 487 2 2 → False :=
  fun a0 a1 a2 => G0 487 2 2 3 lt23 lt39 a0 a1 a2

theorem c189 : E m 2 2 4 → ¬ W m 487 3 4 → W m 487 2 2 → False :=
  fun a0 a1 a2 => G3 487 2 2 4 lt24 lt49 a0 a1 a2

theorem c190 : W m 487 2 0 → ¬ W m 487 3 0 → ¬ E m 2 0 1 → ¬ E m 2 0 2 → ¬ E m 2 0 3 → ¬ E m 2 0 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b10 (t := 2) (drops (r := 487) (i := 0) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c191 : ¬ W m 487 2 2 → W m 487 3 2 → ¬ E m 2 0 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 a3 => b11 (t := 2) (rises (r := 487) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c192 : E m 3 0 1 → W m 487 3 0 → False :=
  fun a0 a1 => G3 487 3 0 1 lt01 lt19 a0 (f5 h) a1

theorem c193 : E m 3 0 2 → ¬ W m 487 3 0 → ¬ W m 487 3 2 → False :=
  fun a0 a1 a2 => G5 487 3 0 2 lt02 lt29 a0 (f6 h) a1 a2

theorem c194 : E m 3 1 4 → W m 487 3 1 → W m 487 3 4 → False :=
  fun a0 a1 a2 => G2 487 3 1 4 lt14 lt49 a0 (f5 h) a1 a2

theorem c195 : E m 3 2 3 → ¬ W m 487 3 2 → False :=
  fun a0 a1 => G0 487 3 2 3 lt23 lt39 a0 (f6 h) a1

theorem c196 : W m 487 3 1 → ¬ E m 3 1 2 → ¬ E m 3 1 3 → ¬ E m 3 1 4 → False :=
  fun a0 a1 a2 a3 => b12 (t := 3) (drops (r := 487) (i := 1) (b := 4) (by decide) (by decide) a0 (f5 h)) a1 a2 a3

theorem c197 : ¬ W m 487 3 2 → ¬ E m 3 0 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 a2 => b11 (t := 3) (rises (r := 487) (i := 2) (b := 0) (by decide) (by decide) a0 (f6 h)) a1 a2

theorem c198 : E m 0 2 3 → W m 374 1 2 → False :=
  fun a0 a1 => G1 374 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c199 : E m 0 2 7 → W m 374 1 2 → False :=
  fun a0 a1 => G1 374 0 2 7 lt27 lt79 a0 a1 bitZero

theorem c200 : E m 0 5 7 → W m 374 1 5 → False :=
  fun a0 a1 => G1 374 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c201 : W m 374 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b13 (t := 0) (rises (r := 374) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c202 : E m 1 2 3 → W m 374 2 3 → ¬ W m 374 1 2 → ¬ W m 374 1 3 → False :=
  fun a0 a1 a2 a3 => G5 374 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c203 : E m 1 2 5 → W m 374 2 5 → ¬ W m 374 1 2 → ¬ W m 374 1 5 → False :=
  fun a0 a1 a2 a3 => G5 374 1 2 5 lt25 lt59 a0 a1 a2 a3

theorem c204 : ¬ W m 374 1 3 → W m 374 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b13 (t := 1) (rises (r := 374) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c205 : E m 2 3 4 → W m 374 3 3 → ¬ W m 374 2 3 → False :=
  fun a0 a1 a2 => G0 374 2 3 4 lt34 lt49 a0 a1 a2

theorem c206 : E m 2 3 5 → W m 374 3 3 → ¬ W m 374 2 3 → False :=
  fun a0 a1 a2 => G0 374 2 3 5 lt35 lt59 a0 a1 a2

theorem c207 : E m 2 3 5 → W m 374 3 3 → ¬ W m 374 2 5 → False :=
  fun a0 a1 a2 => G1 374 2 3 5 lt35 lt59 a0 a1 a2

theorem c208 : E m 2 3 6 → W m 374 3 3 → ¬ W m 374 2 3 → False :=
  fun a0 a1 a2 => G0 374 2 3 6 lt36 lt69 a0 a1 a2

theorem c209 : E m 2 3 7 → W m 374 3 3 → ¬ W m 374 2 3 → False :=
  fun a0 a1 a2 => G0 374 2 3 7 lt37 lt79 a0 a1 a2

theorem c210 : ¬ W m 374 2 3 → W m 374 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b13 (t := 2) (rises (r := 374) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c211 : ¬ W m 374 3 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 => b13 (t := 3) (rises (r := 374) (i := 3) (b := 1) (by decide) (by decide) a0 (f7 h)) a1 a2

theorem c212 : E m 0 0 2 → ¬ W m 341 1 0 → False :=
  fun a0 a1 => G2 341 0 0 2 lt02 lt29 a0 a1 rfl rfl

theorem c213 : E m 0 0 2 → ¬ W m 341 1 2 → False :=
  fun a0 a1 => G3 341 0 0 2 lt02 lt29 a0 a1 rfl

theorem c214 : E m 0 0 3 → ¬ W m 341 1 3 → False :=
  fun a0 a1 => G3 341 0 0 3 lt03 lt39 a0 a1 rfl

theorem c215 : E m 0 0 4 → ¬ W m 341 1 0 → False :=
  fun a0 a1 => G2 341 0 0 4 lt04 lt49 a0 a1 rfl rfl

theorem c216 : E m 0 2 3 → ¬ W m 341 1 3 → False :=
  fun a0 a1 => G3 341 0 2 3 lt23 lt39 a0 a1 rfl

theorem c217 : E m 0 2 4 → ¬ W m 341 1 2 → False :=
  fun a0 a1 => G2 341 0 2 4 lt24 lt49 a0 a1 rfl rfl

theorem c218 : E m 0 2 4 → ¬ W m 341 1 4 → False :=
  fun a0 a1 => G3 341 0 2 4 lt24 lt49 a0 a1 rfl

theorem c219 : E m 0 2 5 → W m 341 1 2 → False :=
  fun a0 a1 => G1 341 0 2 5 lt25 lt59 a0 a1 bitZero

theorem c220 : E m 0 2 6 → ¬ W m 341 1 2 → False :=
  fun a0 a1 => G2 341 0 2 6 lt26 lt69 a0 a1 rfl rfl

theorem c221 : E m 0 2 7 → W m 341 1 2 → False :=
  fun a0 a1 => G1 341 0 2 7 lt27 lt79 a0 a1 bitZero

theorem c222 : E m 0 4 6 → ¬ W m 341 1 4 → False :=
  fun a0 a1 => G2 341 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c223 : ¬ W m 341 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → ¬ E m 0 2 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b3 (t := 0) (drops (r := 341) (i := 2) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c224 : ¬ W m 341 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b14 (t := 0) (drops (r := 341) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c225 : E m 1 0 1 → ¬ W m 341 2 1 → W m 341 1 0 → False :=
  fun a0 a1 a2 => G3 341 1 0 1 lt01 lt19 a0 a1 a2

theorem c226 : E m 1 0 2 → ¬ W m 341 2 0 → W m 341 1 0 → W m 341 1 2 → False :=
  fun a0 a1 a2 a3 => G2 341 1 0 2 lt02 lt29 a0 a1 a2 a3

theorem c227 : E m 1 0 2 → ¬ W m 341 2 2 → W m 341 1 2 → False :=
  fun a0 a1 a2 => G4 341 1 0 2 lt02 lt29 a0 a1 a2

theorem c228 : E m 1 0 3 → ¬ W m 341 2 0 → W m 341 1 0 → W m 341 1 3 → False :=
  fun a0 a1 a2 a3 => G2 341 1 0 3 lt03 lt39 a0 a1 a2 a3

theorem c229 : E m 1 0 3 → ¬ W m 341 2 3 → W m 341 1 0 → False :=
  fun a0 a1 a2 => G3 341 1 0 3 lt03 lt39 a0 a1 a2

theorem c230 : E m 1 2 4 → ¬ W m 341 2 2 → W m 341 1 2 → W m 341 1 4 → False :=
  fun a0 a1 a2 a3 => G2 341 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c231 : E m 1 2 4 → ¬ W m 341 2 4 → W m 341 1 2 → False :=
  fun a0 a1 a2 => G3 341 1 2 4 lt24 lt49 a0 a1 a2

theorem c232 : E m 1 3 4 → ¬ W m 341 2 3 → W m 341 1 3 → W m 341 1 4 → False :=
  fun a0 a1 a2 a3 => G2 341 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c233 : W m 341 1 2 → ¬ W m 341 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → ¬ E m 1 2 7 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b3 (t := 1) (drops (r := 341) (i := 2) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c234 : E m 2 0 1 → ¬ W m 341 3 1 → W m 341 2 0 → False :=
  fun a0 a1 a2 => G3 341 2 0 1 lt01 lt19 a0 a1 a2

theorem c235 : E m 2 0 2 → ¬ W m 341 3 2 → W m 341 2 2 → False :=
  fun a0 a1 a2 => G4 341 2 0 2 lt02 lt29 a0 a1 a2

theorem c236 : E m 2 0 3 → ¬ W m 341 3 3 → W m 341 2 3 → False :=
  fun a0 a1 a2 => G4 341 2 0 3 lt03 lt39 a0 a1 a2

theorem c237 : E m 2 1 2 → ¬ W m 341 3 2 → W m 341 2 1 → False :=
  fun a0 a1 a2 => G3 341 2 1 2 lt12 lt29 a0 a1 a2

theorem c238 : E m 2 1 2 → ¬ W m 341 3 2 → W m 341 2 2 → False :=
  fun a0 a1 a2 => G4 341 2 1 2 lt12 lt29 a0 a1 a2

theorem c239 : E m 2 1 3 → ¬ W m 341 3 3 → W m 341 2 1 → False :=
  fun a0 a1 a2 => G3 341 2 1 3 lt13 lt39 a0 a1 a2

theorem c240 : E m 2 1 3 → ¬ W m 341 3 3 → W m 341 2 3 → False :=
  fun a0 a1 a2 => G4 341 2 1 3 lt13 lt39 a0 a1 a2

theorem c241 : E m 2 1 4 → ¬ W m 341 3 1 → W m 341 2 1 → W m 341 2 4 → False :=
  fun a0 a1 a2 a3 => G2 341 2 1 4 lt14 lt49 a0 a1 a2 a3

theorem c242 : E m 2 2 3 → ¬ W m 341 3 2 → W m 341 2 2 → W m 341 2 3 → False :=
  fun a0 a1 a2 a3 => G2 341 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c243 : E m 3 1 2 → W m 341 3 1 → False :=
  fun a0 a1 => G3 341 3 1 2 lt12 lt29 a0 (f8 h) a1

theorem c244 : E m 3 1 2 → W m 341 3 2 → False :=
  fun a0 a1 => G4 341 3 1 2 lt12 lt29 a0 (f8 h) a1

theorem c245 : E m 3 2 3 → W m 341 3 2 → False :=
  fun a0 a1 => G3 341 3 2 3 lt23 lt39 a0 (f9 h) a1

theorem c246 : E m 3 2 3 → W m 341 3 3 → False :=
  fun a0 a1 => G4 341 3 2 3 lt23 lt39 a0 (f9 h) a1

theorem c247 : E m 0 1 3 → ¬ W m 342 1 3 → False :=
  fun a0 a1 => G3 342 0 1 3 lt13 lt39 a0 a1 rfl

theorem c248 : E m 0 1 4 → ¬ W m 342 1 1 → False :=
  fun a0 a1 => G2 342 0 1 4 lt14 lt49 a0 a1 rfl rfl

theorem c249 : E m 0 2 4 → ¬ W m 342 1 2 → False :=
  fun a0 a1 => G2 342 0 2 4 lt24 lt49 a0 a1 rfl rfl

theorem c250 : ¬ W m 342 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → ¬ E m 0 2 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b3 (t := 0) (drops (r := 342) (i := 2) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c251 : ¬ W m 342 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b14 (t := 0) (drops (r := 342) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c252 : E m 1 1 3 → ¬ W m 342 2 3 → W m 342 1 1 → False :=
  fun a0 a1 a2 => G3 342 1 1 3 lt13 lt39 a0 a1 a2

theorem c253 : E m 1 2 3 → ¬ W m 342 2 2 → W m 342 1 2 → W m 342 1 3 → False :=
  fun a0 a1 a2 a3 => G2 342 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c254 : E m 1 2 4 → ¬ W m 342 2 2 → W m 342 1 2 → W m 342 1 4 → False :=
  fun a0 a1 a2 a3 => G2 342 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c255 : E m 2 1 2 → ¬ W m 342 3 2 → W m 342 2 2 → False :=
  fun a0 a1 a2 => G4 342 2 1 2 lt12 lt29 a0 a1 a2

theorem c256 : W m 342 2 2 → ¬ W m 342 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → ¬ E m 2 2 7 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b3 (t := 2) (drops (r := 342) (i := 2) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c257 : W m 342 2 3 → ¬ W m 342 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b4 (t := 2) (drops (r := 342) (i := 3) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c258 : E m 3 2 3 → W m 342 3 2 → False :=
  fun a0 a1 => G3 342 3 2 3 lt23 lt39 a0 (f10 h) a1

theorem c259 : E m 3 2 3 → W m 342 3 3 → False :=
  fun a0 a1 => G4 342 3 2 3 lt23 lt39 a0 (f10 h) a1

theorem c260 : E m 0 2 4 → ¬ W m 340 1 2 → False :=
  fun a0 a1 => G2 340 0 2 4 lt24 lt49 a0 a1 rfl rfl

theorem c261 : W m 340 1 2 → ¬ W m 340 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → ¬ E m 1 2 7 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b3 (t := 1) (drops (r := 340) (i := 2) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c262 : E m 2 2 3 → ¬ W m 340 3 3 → W m 340 2 2 → False :=
  fun a0 a1 a2 => G3 340 2 2 3 lt23 lt39 a0 a1 a2

theorem c263 : E m 3 3 4 → W m 340 3 3 → False :=
  fun a0 a1 => G3 340 3 3 4 lt34 lt49 a0 (f11 h) a1

theorem c264 : E m 0 2 7 → W m 382 1 2 → False :=
  fun a0 a1 => G1 382 0 2 7 lt27 lt79 a0 a1 bitZero

theorem c265 : E m 0 3 7 → W m 382 1 3 → False :=
  fun a0 a1 => G1 382 0 3 7 lt37 lt79 a0 a1 bitZero

theorem c266 : E m 0 4 7 → W m 382 1 4 → False :=
  fun a0 a1 => G1 382 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c267 : E m 0 5 7 → W m 382 1 5 → False :=
  fun a0 a1 => G1 382 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c268 : E m 1 2 3 → W m 382 2 2 → ¬ W m 382 1 3 → False :=
  fun a0 a1 a2 => G1 382 1 2 3 lt23 lt39 a0 a1 a2

theorem c269 : E m 1 2 4 → W m 382 2 2 → ¬ W m 382 1 2 → False :=
  fun a0 a1 a2 => G0 382 1 2 4 lt24 lt49 a0 a1 a2

theorem c270 : E m 1 2 4 → W m 382 2 2 → ¬ W m 382 1 4 → False :=
  fun a0 a1 a2 => G1 382 1 2 4 lt24 lt49 a0 a1 a2

theorem c271 : E m 1 2 5 → W m 382 2 2 → ¬ W m 382 1 5 → False :=
  fun a0 a1 a2 => G1 382 1 2 5 lt25 lt59 a0 a1 a2

theorem c272 : E m 1 3 5 → W m 382 2 3 → ¬ W m 382 1 5 → False :=
  fun a0 a1 a2 => G1 382 1 3 5 lt35 lt59 a0 a1 a2

theorem c273 : ¬ W m 382 1 2 → W m 382 2 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b15 (t := 1) (rises (r := 382) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c274 : ¬ W m 382 1 3 → W m 382 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b13 (t := 1) (rises (r := 382) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c275 : ¬ W m 382 2 2 → W m 382 3 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b15 (t := 2) (rises (r := 382) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c276 : ¬ W m 382 2 3 → W m 382 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b13 (t := 2) (rises (r := 382) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c277 : E m 3 2 3 → ¬ W m 382 3 2 → False :=
  fun a0 a1 => G0 382 3 2 3 lt23 lt39 a0 (f12 h) a1

theorem c278 : E m 3 2 3 → ¬ W m 382 3 3 → False :=
  fun a0 a1 => G1 382 3 2 3 lt23 lt39 a0 (f12 h) a1

theorem c279 : E m 3 2 4 → ¬ W m 382 3 2 → False :=
  fun a0 a1 => G0 382 3 2 4 lt24 lt49 a0 (f12 h) a1

theorem c280 : ¬ W m 382 3 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b15 (t := 3) (rises (r := 382) (i := 2) (b := 1) (by decide) (by decide) a0 (f12 h)) a1

theorem c281 : E m 0 2 3 → ¬ W m 124 1 2 → False :=
  fun a0 a1 => G2 124 0 2 3 lt23 lt39 a0 a1 rfl rfl

theorem c282 : E m 0 2 3 → ¬ W m 124 1 3 → False :=
  fun a0 a1 => G3 124 0 2 3 lt23 lt39 a0 a1 rfl

theorem c283 : E m 0 2 4 → ¬ W m 124 1 2 → False :=
  fun a0 a1 => G2 124 0 2 4 lt24 lt49 a0 a1 rfl rfl

theorem c284 : E m 0 2 5 → ¬ W m 124 1 2 → False :=
  fun a0 a1 => G2 124 0 2 5 lt25 lt59 a0 a1 rfl rfl

theorem c285 : E m 0 2 6 → ¬ W m 124 1 2 → False :=
  fun a0 a1 => G2 124 0 2 6 lt26 lt69 a0 a1 rfl rfl

theorem c286 : E m 0 2 7 → W m 124 1 2 → False :=
  fun a0 a1 => G1 124 0 2 7 lt27 lt79 a0 a1 bitZero

theorem c287 : E m 0 3 4 → ¬ W m 124 1 3 → False :=
  fun a0 a1 => G2 124 0 3 4 lt34 lt49 a0 a1 rfl rfl

theorem c288 : E m 0 3 5 → ¬ W m 124 1 3 → False :=
  fun a0 a1 => G2 124 0 3 5 lt35 lt59 a0 a1 rfl rfl

theorem c289 : E m 0 3 6 → ¬ W m 124 1 3 → False :=
  fun a0 a1 => G2 124 0 3 6 lt36 lt69 a0 a1 rfl rfl

theorem c290 : E m 0 4 5 → ¬ W m 124 1 4 → False :=
  fun a0 a1 => G2 124 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c291 : E m 0 4 5 → ¬ W m 124 1 5 → False :=
  fun a0 a1 => G3 124 0 4 5 lt45 lt59 a0 a1 rfl

theorem c292 : E m 0 4 6 → ¬ W m 124 1 4 → False :=
  fun a0 a1 => G2 124 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c293 : E m 0 5 6 → ¬ W m 124 1 5 → False :=
  fun a0 a1 => G2 124 0 5 6 lt56 lt69 a0 a1 rfl rfl

theorem c294 : ¬ W m 124 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → ¬ E m 0 3 7 → ¬ E m 0 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b16 (t := 0) (drops (r := 124) (i := 3) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c295 : E m 1 2 3 → ¬ W m 124 2 2 → W m 124 1 2 → W m 124 1 3 → False :=
  fun a0 a1 a2 a3 => G2 124 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c296 : E m 1 2 4 → ¬ W m 124 2 2 → W m 124 1 2 → W m 124 1 4 → False :=
  fun a0 a1 a2 a3 => G2 124 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c297 : E m 1 2 5 → ¬ W m 124 2 2 → W m 124 1 2 → W m 124 1 5 → False :=
  fun a0 a1 a2 a3 => G2 124 1 2 5 lt25 lt59 a0 a1 a2 a3

theorem c298 : E m 1 3 4 → ¬ W m 124 2 3 → W m 124 1 3 → W m 124 1 4 → False :=
  fun a0 a1 a2 a3 => G2 124 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c299 : E m 1 3 5 → ¬ W m 124 2 5 → W m 124 1 3 → False :=
  fun a0 a1 a2 => G3 124 1 3 5 lt35 lt59 a0 a1 a2

theorem c300 : W m 124 1 2 → ¬ W m 124 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → ¬ E m 1 2 7 → ¬ E m 1 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b5 (t := 1) (drops (r := 124) (i := 2) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c301 : E m 2 2 5 → ¬ W m 124 3 2 → W m 124 2 2 → W m 124 2 5 → False :=
  fun a0 a1 a2 a3 => G2 124 2 2 5 lt25 lt59 a0 a1 a2 a3

theorem c302 : W m 124 2 2 → ¬ W m 124 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → ¬ E m 2 2 7 → ¬ E m 2 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b5 (t := 2) (drops (r := 124) (i := 2) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c303 : W m 124 2 3 → ¬ W m 124 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → ¬ E m 2 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b16 (t := 2) (drops (r := 124) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c304 : E m 3 2 3 → W m 124 3 2 → False :=
  fun a0 a1 => G3 124 3 2 3 lt23 lt39 a0 (f13 h) a1

theorem c305 : E m 3 2 3 → W m 124 3 3 → False :=
  fun a0 a1 => G4 124 3 2 3 lt23 lt39 a0 (f13 h) a1

theorem c306 : W m 124 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → ¬ E m 3 2 5 → ¬ E m 3 2 6 → ¬ E m 3 2 7 → ¬ E m 3 2 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b5 (t := 3) (drops (r := 124) (i := 2) (b := 8) (by decide) (by decide) a0 (f14 h)) a1 a2 a3 a4 a5 a6

theorem c307 : E m 0 2 3 → W m 503 1 2 → False :=
  fun a0 a1 => G1 503 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c308 : W m 503 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b6 (t := 0) (rises (r := 503) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c309 : E m 1 2 3 → W m 503 2 2 → ¬ W m 503 1 3 → False :=
  fun a0 a1 a2 => G1 503 1 2 3 lt23 lt39 a0 a1 a2

theorem c310 : ¬ W m 503 1 2 → W m 503 2 2 → ¬ E m 1 0 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 a3 => b11 (t := 1) (rises (r := 503) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c311 : ¬ W m 503 1 3 → W m 503 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b6 (t := 1) (rises (r := 503) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c312 : E m 2 1 3 → W m 503 3 1 → ¬ W m 503 2 3 → False :=
  fun a0 a1 a2 => G1 503 2 1 3 lt13 lt39 a0 a1 a2

theorem c313 : E m 2 2 3 → W m 503 3 2 → ¬ W m 503 2 3 → False :=
  fun a0 a1 a2 => G1 503 2 2 3 lt23 lt39 a0 a1 a2

theorem c314 : ¬ W m 503 2 2 → W m 503 3 2 → ¬ E m 2 0 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 a3 => b11 (t := 2) (rises (r := 503) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c315 : E m 3 1 2 → ¬ W m 503 3 2 → False :=
  fun a0 a1 => G1 503 3 1 2 lt12 lt29 a0 (f15 h) a1

theorem c316 : ¬ W m 503 3 1 → ¬ E m 3 0 1 → False :=
  fun a0 a1 => b8 (t := 3) (rises (r := 503) (i := 1) (b := 0) (by decide) (by decide) a0 (f15 h)) a1

theorem c317 : E m 0 0 1 → ¬ W m 325 1 1 → False :=
  fun a0 a1 => G3 325 0 0 1 lt01 lt19 a0 a1 rfl

theorem c318 : E m 0 0 2 → ¬ W m 325 1 0 → False :=
  fun a0 a1 => G2 325 0 0 2 lt02 lt29 a0 a1 rfl rfl

theorem c319 : E m 0 0 3 → ¬ W m 325 1 3 → False :=
  fun a0 a1 => G3 325 0 0 3 lt03 lt39 a0 a1 rfl

theorem c320 : E m 1 0 1 → ¬ W m 325 2 1 → W m 325 1 0 → False :=
  fun a0 a1 a2 => G3 325 1 0 1 lt01 lt19 a0 a1 a2

theorem c321 : E m 1 0 1 → ¬ W m 325 2 1 → W m 325 1 1 → False :=
  fun a0 a1 a2 => G4 325 1 0 1 lt01 lt19 a0 a1 a2

theorem c322 : E m 1 0 3 → ¬ W m 325 2 3 → W m 325 1 0 → False :=
  fun a0 a1 a2 => G3 325 1 0 3 lt03 lt39 a0 a1 a2

theorem c323 : E m 1 1 3 → ¬ W m 325 2 3 → W m 325 1 3 → False :=
  fun a0 a1 a2 => G4 325 1 1 3 lt13 lt39 a0 a1 a2

theorem c324 : E m 1 2 3 → ¬ W m 325 2 3 → W m 325 1 3 → False :=
  fun a0 a1 a2 => G4 325 1 2 3 lt23 lt39 a0 a1 a2

theorem c325 : E m 2 1 3 → ¬ W m 325 3 3 → W m 325 2 1 → False :=
  fun a0 a1 a2 => G3 325 2 1 3 lt13 lt39 a0 a1 a2

theorem c326 : E m 2 1 4 → ¬ W m 325 3 4 → W m 325 2 1 → False :=
  fun a0 a1 a2 => G3 325 2 1 4 lt14 lt49 a0 a1 a2

theorem c327 : E m 2 2 3 → ¬ W m 325 3 3 → W m 325 2 3 → False :=
  fun a0 a1 a2 => G4 325 2 2 3 lt23 lt39 a0 a1 a2

theorem c328 : E m 3 3 4 → W m 325 3 3 → False :=
  fun a0 a1 => G3 325 3 3 4 lt34 lt49 a0 (f16 h) a1

theorem c329 : E m 3 3 4 → W m 325 3 4 → False :=
  fun a0 a1 => G4 325 3 3 4 lt34 lt49 a0 (f16 h) a1

theorem c330 : ¬ W m 404 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → False :=
  fun a0 a1 a2 a3 a4 => b17 (t := 0) (drops (r := 404) (i := 2) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c331 : W m 404 1 2 → ¬ W m 404 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → ¬ E m 1 2 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b17 (t := 1) (drops (r := 404) (i := 2) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c332 : E m 2 2 3 → ¬ W m 404 3 3 → W m 404 2 2 → False :=
  fun a0 a1 a2 => G3 404 2 2 3 lt23 lt39 a0 a1 a2

theorem c333 : W m 404 2 2 → ¬ W m 404 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b17 (t := 2) (drops (r := 404) (i := 2) (b := 6) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c334 : E m 3 2 3 → W m 404 3 2 → False :=
  fun a0 a1 => G3 404 3 2 3 lt23 lt39 a0 (f17 h) a1

theorem c335 : E m 3 3 4 → W m 404 3 3 → False :=
  fun a0 a1 => G3 404 3 3 4 lt34 lt49 a0 (f18 h) a1

theorem c336 : E m 0 0 1 → ¬ W m 453 1 1 → False :=
  fun a0 a1 => G3 453 0 0 1 lt01 lt19 a0 a1 rfl

theorem c337 : E m 0 0 2 → ¬ W m 453 1 0 → False :=
  fun a0 a1 => G2 453 0 0 2 lt02 lt29 a0 a1 rfl rfl

theorem c338 : E m 0 0 3 → ¬ W m 453 1 3 → False :=
  fun a0 a1 => G3 453 0 0 3 lt03 lt39 a0 a1 rfl

theorem c339 : E m 0 2 3 → ¬ W m 453 1 3 → False :=
  fun a0 a1 => G3 453 0 2 3 lt23 lt39 a0 a1 rfl

theorem c340 : ¬ W m 453 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → ¬ E m 0 0 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b18 (t := 0) (drops (r := 453) (i := 0) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c341 : ¬ W m 453 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → False :=
  fun a0 a1 a2 a3 => b19 (t := 0) (drops (r := 453) (i := 2) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c342 : E m 1 0 1 → ¬ W m 453 2 1 → W m 453 1 0 → False :=
  fun a0 a1 a2 => G3 453 1 0 1 lt01 lt19 a0 a1 a2

theorem c343 : E m 1 0 1 → ¬ W m 453 2 1 → W m 453 1 1 → False :=
  fun a0 a1 a2 => G4 453 1 0 1 lt01 lt19 a0 a1 a2

theorem c344 : E m 1 0 2 → ¬ W m 453 2 2 → W m 453 1 2 → False :=
  fun a0 a1 a2 => G4 453 1 0 2 lt02 lt29 a0 a1 a2

theorem c345 : E m 1 0 3 → ¬ W m 453 2 0 → W m 453 1 0 → W m 453 1 3 → False :=
  fun a0 a1 a2 a3 => G2 453 1 0 3 lt03 lt39 a0 a1 a2 a3

theorem c346 : E m 1 0 3 → ¬ W m 453 2 3 → W m 453 1 0 → False :=
  fun a0 a1 a2 => G3 453 1 0 3 lt03 lt39 a0 a1 a2

theorem c347 : E m 1 3 4 → ¬ W m 453 2 4 → W m 453 1 3 → False :=
  fun a0 a1 a2 => G3 453 1 3 4 lt34 lt49 a0 a1 a2

theorem c348 : E m 2 0 1 → ¬ W m 453 3 1 → W m 453 2 0 → False :=
  fun a0 a1 a2 => G3 453 2 0 1 lt01 lt19 a0 a1 a2

theorem c349 : E m 2 1 2 → ¬ W m 453 3 2 → W m 453 2 1 → False :=
  fun a0 a1 a2 => G3 453 2 1 2 lt12 lt29 a0 a1 a2

theorem c350 : E m 2 1 3 → ¬ W m 453 3 3 → W m 453 2 1 → False :=
  fun a0 a1 a2 => G3 453 2 1 3 lt13 lt39 a0 a1 a2

theorem c351 : E m 2 2 3 → ¬ W m 453 3 3 → W m 453 2 3 → False :=
  fun a0 a1 a2 => G4 453 2 2 3 lt23 lt39 a0 a1 a2

theorem c352 : E m 2 2 4 → ¬ W m 453 3 2 → W m 453 2 2 → W m 453 2 4 → False :=
  fun a0 a1 a2 a3 => G2 453 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c353 : E m 3 1 2 → W m 453 3 1 → False :=
  fun a0 a1 => G3 453 3 1 2 lt12 lt29 a0 (f19 h) a1

theorem c354 : E m 3 2 3 → W m 453 3 2 → False :=
  fun a0 a1 => G3 453 3 2 3 lt23 lt39 a0 (f20 h) a1

theorem c355 : W m 453 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b20 (t := 3) (drops (r := 453) (i := 3) (b := 5) (by decide) (by decide) a0 (f20 h)) a1 a2

theorem c356 : E m 0 0 1 → ¬ W m 449 1 1 → False :=
  fun a0 a1 => G3 449 0 0 1 lt01 lt19 a0 a1 rfl

theorem c357 : E m 0 0 2 → ¬ W m 449 1 2 → False :=
  fun a0 a1 => G3 449 0 0 2 lt02 lt29 a0 a1 rfl

theorem c358 : E m 0 0 3 → ¬ W m 449 1 3 → False :=
  fun a0 a1 => G3 449 0 0 3 lt03 lt39 a0 a1 rfl

theorem c359 : ¬ W m 449 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → ¬ E m 0 0 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b18 (t := 0) (drops (r := 449) (i := 0) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c360 : E m 1 0 2 → ¬ W m 449 2 2 → W m 449 1 0 → False :=
  fun a0 a1 a2 => G3 449 1 0 2 lt02 lt29 a0 a1 a2

theorem c361 : E m 1 0 3 → ¬ W m 449 2 3 → W m 449 1 0 → False :=
  fun a0 a1 a2 => G3 449 1 0 3 lt03 lt39 a0 a1 a2

theorem c362 : E m 1 1 2 → ¬ W m 449 2 2 → W m 449 1 1 → False :=
  fun a0 a1 a2 => G3 449 1 1 2 lt12 lt29 a0 a1 a2

theorem c363 : E m 1 1 3 → ¬ W m 449 2 3 → W m 449 1 1 → False :=
  fun a0 a1 a2 => G3 449 1 1 3 lt13 lt39 a0 a1 a2

theorem c364 : E m 1 2 3 → ¬ W m 449 2 3 → W m 449 1 2 → False :=
  fun a0 a1 a2 => G3 449 1 2 3 lt23 lt39 a0 a1 a2

theorem c365 : E m 1 2 3 → ¬ W m 449 2 3 → W m 449 1 3 → False :=
  fun a0 a1 a2 => G4 449 1 2 3 lt23 lt39 a0 a1 a2

theorem c366 : E m 1 2 4 → ¬ W m 449 2 4 → W m 449 1 2 → False :=
  fun a0 a1 a2 => G3 449 1 2 4 lt24 lt49 a0 a1 a2

theorem c367 : W m 449 1 3 → ¬ W m 449 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b20 (t := 1) (drops (r := 449) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c368 : E m 2 2 3 → ¬ W m 449 3 3 → W m 449 2 2 → False :=
  fun a0 a1 a2 => G3 449 2 2 3 lt23 lt39 a0 a1 a2

theorem c369 : E m 2 2 3 → ¬ W m 449 3 3 → W m 449 2 3 → False :=
  fun a0 a1 a2 => G4 449 2 2 3 lt23 lt39 a0 a1 a2

theorem c370 : E m 2 2 4 → ¬ W m 449 3 4 → W m 449 2 2 → False :=
  fun a0 a1 a2 => G3 449 2 2 4 lt24 lt49 a0 a1 a2

theorem c371 : E m 2 3 4 → ¬ W m 449 3 4 → W m 449 2 3 → False :=
  fun a0 a1 a2 => G3 449 2 3 4 lt34 lt49 a0 a1 a2

theorem c372 : W m 449 2 3 → ¬ W m 449 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b20 (t := 2) (drops (r := 449) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c373 : W m 449 2 4 → ¬ W m 449 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b21 (t := 2) (drops (r := 449) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c374 : E m 3 3 4 → W m 449 3 3 → False :=
  fun a0 a1 => G3 449 3 3 4 lt34 lt49 a0 (f21 h) a1

theorem c375 : W m 449 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b21 (t := 3) (drops (r := 449) (i := 4) (b := 5) (by decide) (by decide) a0 (f21 h)) a1

theorem c376 : ¬ W m 452 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → False :=
  fun a0 a1 a2 a3 => b19 (t := 0) (drops (r := 452) (i := 2) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c377 : E m 1 2 3 → ¬ W m 452 2 3 → W m 452 1 2 → False :=
  fun a0 a1 a2 => G3 452 1 2 3 lt23 lt39 a0 a1 a2

theorem c378 : E m 1 2 4 → ¬ W m 452 2 4 → W m 452 1 2 → False :=
  fun a0 a1 a2 => G3 452 1 2 4 lt24 lt49 a0 a1 a2

theorem c379 : E m 2 3 4 → ¬ W m 452 3 4 → W m 452 2 3 → False :=
  fun a0 a1 a2 => G3 452 2 3 4 lt34 lt49 a0 a1 a2

theorem c380 : W m 452 2 3 → ¬ W m 452 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b20 (t := 2) (drops (r := 452) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c381 : W m 452 2 4 → ¬ W m 452 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b21 (t := 2) (drops (r := 452) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c382 : E m 3 3 4 → W m 452 3 3 → False :=
  fun a0 a1 => G3 452 3 3 4 lt34 lt49 a0 (f22 h) a1

theorem c383 : E m 3 3 4 → W m 452 3 4 → False :=
  fun a0 a1 => G4 452 3 3 4 lt34 lt49 a0 (f22 h) a1

theorem c384 : W m 452 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b21 (t := 3) (drops (r := 452) (i := 4) (b := 5) (by decide) (by decide) a0 (f22 h)) a1

theorem c385 : ¬ W m 500 1 2 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b22 (t := 0) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) rfl a0) a1

theorem c386 : W m 500 1 2 → ¬ W m 500 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b22 (t := 1) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c387 : W m 500 2 2 → ¬ W m 500 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b22 (t := 2) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c388 : W m 500 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b22 (t := 3) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 (f23 h)) a1

theorem c389 : E m 0 0 2 → ¬ W m 373 1 0 → False :=
  fun a0 a1 => G2 373 0 0 2 lt02 lt29 a0 a1 rfl rfl

theorem c390 : E m 0 0 5 → ¬ W m 373 1 0 → False :=
  fun a0 a1 => G2 373 0 0 5 lt05 lt59 a0 a1 rfl rfl

theorem c391 : E m 0 2 3 → ¬ W m 373 1 3 → False :=
  fun a0 a1 => G3 373 0 2 3 lt23 lt39 a0 a1 rfl

theorem c392 : E m 0 2 4 → ¬ W m 373 1 2 → False :=
  fun a0 a1 => G2 373 0 2 4 lt24 lt49 a0 a1 rfl rfl

theorem c393 : E m 0 4 5 → ¬ W m 373 1 4 → False :=
  fun a0 a1 => G2 373 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c394 : E m 1 0 2 → ¬ W m 373 2 0 → W m 373 1 0 → W m 373 1 2 → False :=
  fun a0 a1 a2 a3 => G2 373 1 0 2 lt02 lt29 a0 a1 a2 a3

theorem c395 : E m 1 0 3 → ¬ W m 373 2 0 → W m 373 1 0 → W m 373 1 3 → False :=
  fun a0 a1 a2 a3 => G2 373 1 0 3 lt03 lt39 a0 a1 a2 a3

theorem c396 : E m 1 0 4 → ¬ W m 373 2 0 → W m 373 1 0 → W m 373 1 4 → False :=
  fun a0 a1 a2 a3 => G2 373 1 0 4 lt04 lt49 a0 a1 a2 a3

theorem c397 : E m 2 0 1 → ¬ W m 373 3 1 → W m 373 2 0 → False :=
  fun a0 a1 a2 => G3 373 2 0 1 lt01 lt19 a0 a1 a2

theorem c398 : E m 3 1 2 → W m 373 3 1 → False :=
  fun a0 a1 => G3 373 3 1 2 lt12 lt29 a0 (f24 h) a1

theorem c399 : E m 0 0 1 → W m 505 1 0 → False :=
  fun a0 a1 => G1 505 0 0 1 lt01 lt19 a0 a1 bitZero

theorem c400 : E m 0 0 1 → ¬ W m 505 1 1 → False :=
  fun a0 a1 => G3 505 0 0 1 lt01 lt19 a0 a1 rfl

theorem c401 : ¬ W m 505 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → False :=
  fun a0 a1 a2 => b23 (t := 0) (drops (r := 505) (i := 0) (b := 2) (by decide) (by decide) rfl a0) a1 a2

theorem c402 : E m 1 0 1 → ¬ W m 505 2 1 → W m 505 1 0 → False :=
  fun a0 a1 a2 => G3 505 1 0 1 lt01 lt19 a0 a1 a2

theorem c403 : E m 1 0 1 → ¬ W m 505 2 1 → W m 505 1 1 → False :=
  fun a0 a1 a2 => G4 505 1 0 1 lt01 lt19 a0 a1 a2

theorem c404 : W m 505 1 0 → ¬ W m 505 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → False :=
  fun a0 a1 a2 a3 => b23 (t := 1) (drops (r := 505) (i := 0) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c405 : W m 505 1 1 → ¬ W m 505 2 1 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b24 (t := 1) (drops (r := 505) (i := 1) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c406 : E m 2 0 1 → ¬ W m 505 3 1 → W m 505 2 0 → False :=
  fun a0 a1 a2 => G3 505 2 0 1 lt01 lt19 a0 a1 a2

theorem c407 : E m 2 0 1 → ¬ W m 505 3 1 → W m 505 2 1 → False :=
  fun a0 a1 a2 => G4 505 2 0 1 lt01 lt19 a0 a1 a2

theorem c408 : E m 2 1 2 → ¬ W m 505 3 2 → W m 505 2 1 → False :=
  fun a0 a1 a2 => G3 505 2 1 2 lt12 lt29 a0 a1 a2

theorem c409 : W m 505 2 0 → ¬ W m 505 3 0 → ¬ E m 2 0 1 → ¬ E m 2 0 2 → False :=
  fun a0 a1 a2 a3 => b23 (t := 2) (drops (r := 505) (i := 0) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c410 : W m 505 2 1 → ¬ W m 505 3 1 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b24 (t := 2) (drops (r := 505) (i := 1) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c411 : E m 3 0 1 → W m 505 3 0 → False :=
  fun a0 a1 => G3 505 3 0 1 lt01 lt19 a0 (f25 h) a1

theorem c412 : E m 3 0 1 → W m 505 3 1 → False :=
  fun a0 a1 => G4 505 3 0 1 lt01 lt19 a0 (f25 h) a1

theorem c413 : E m 3 1 2 → W m 505 3 1 → W m 505 3 2 → False :=
  fun a0 a1 a2 => G2 505 3 1 2 lt12 lt29 a0 (f25 h) a1 a2

theorem c414 : W m 505 3 1 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b24 (t := 3) (drops (r := 505) (i := 1) (b := 2) (by decide) (by decide) a0 (f25 h)) a1

theorem c415 : E m 0 0 2 → ¬ W m 469 1 0 → False :=
  fun a0 a1 => G2 469 0 0 2 lt02 lt29 a0 a1 rfl rfl

theorem c416 : E m 0 2 4 → ¬ W m 469 1 2 → False :=
  fun a0 a1 => G2 469 0 2 4 lt24 lt49 a0 a1 rfl rfl

theorem c417 : ¬ W m 469 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → ¬ E m 0 0 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b18 (t := 0) (drops (r := 469) (i := 0) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c418 : ¬ W m 469 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b21 (t := 0) (drops (r := 469) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c419 : E m 1 0 2 → ¬ W m 469 2 0 → W m 469 1 0 → W m 469 1 2 → False :=
  fun a0 a1 a2 a3 => G2 469 1 0 2 lt02 lt29 a0 a1 a2 a3

theorem c420 : E m 1 0 4 → ¬ W m 469 2 0 → W m 469 1 0 → W m 469 1 4 → False :=
  fun a0 a1 a2 a3 => G2 469 1 0 4 lt04 lt49 a0 a1 a2 a3

theorem c421 : E m 2 0 1 → ¬ W m 469 3 1 → W m 469 2 0 → False :=
  fun a0 a1 a2 => G3 469 2 0 1 lt01 lt19 a0 a1 a2

theorem c422 : E m 3 1 2 → W m 469 3 1 → False :=
  fun a0 a1 => G3 469 3 1 2 lt12 lt29 a0 (f26 h) a1

theorem c423 : E m 0 0 1 → ¬ W m 465 1 1 → False :=
  fun a0 a1 => G3 465 0 0 1 lt01 lt19 a0 a1 rfl

theorem c424 : E m 0 0 2 → ¬ W m 465 1 2 → False :=
  fun a0 a1 => G3 465 0 0 2 lt02 lt29 a0 a1 rfl

theorem c425 : E m 0 0 4 → ¬ W m 465 1 0 → False :=
  fun a0 a1 => G2 465 0 0 4 lt04 lt49 a0 a1 rfl rfl

theorem c426 : ¬ W m 465 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b21 (t := 0) (drops (r := 465) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c427 : E m 1 0 2 → ¬ W m 465 2 2 → W m 465 1 0 → False :=
  fun a0 a1 a2 => G3 465 1 0 2 lt02 lt29 a0 a1 a2

theorem c428 : E m 1 1 4 → ¬ W m 465 2 1 → W m 465 1 1 → W m 465 1 4 → False :=
  fun a0 a1 a2 a3 => G2 465 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c429 : W m 465 1 2 → ¬ W m 465 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b19 (t := 1) (drops (r := 465) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c430 : W m 465 1 4 → ¬ W m 465 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b21 (t := 1) (drops (r := 465) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c431 : E m 2 1 2 → ¬ W m 465 3 2 → W m 465 2 1 → False :=
  fun a0 a1 a2 => G3 465 2 1 2 lt12 lt29 a0 a1 a2

theorem c432 : E m 2 2 3 → ¬ W m 465 3 3 → W m 465 2 2 → False :=
  fun a0 a1 a2 => G3 465 2 2 3 lt23 lt39 a0 a1 a2

theorem c433 : E m 2 2 4 → ¬ W m 465 3 2 → W m 465 2 2 → W m 465 2 4 → False :=
  fun a0 a1 a2 a3 => G2 465 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c434 : E m 3 2 3 → W m 465 3 2 → False :=
  fun a0 a1 => G3 465 3 2 3 lt23 lt39 a0 (f27 h) a1

theorem c435 : W m 465 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b20 (t := 3) (drops (r := 465) (i := 3) (b := 5) (by decide) (by decide) a0 (f27 h)) a1 a2

theorem c436 : E m 0 2 5 → ¬ W m 356 1 2 → False :=
  fun a0 a1 => G2 356 0 2 5 lt25 lt59 a0 a1 rfl rfl

theorem c437 : E m 1 2 3 → ¬ W m 356 2 3 → W m 356 1 2 → False :=
  fun a0 a1 a2 => G3 356 1 2 3 lt23 lt39 a0 a1 a2

theorem c438 : W m 356 2 3 → ¬ W m 356 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b4 (t := 2) (drops (r := 356) (i := 3) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c439 : E m 3 3 4 → W m 356 3 3 → False :=
  fun a0 a1 => G3 356 3 3 4 lt34 lt49 a0 (f28 h) a1

theorem c440 : ¬ W m 464 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b21 (t := 0) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c441 : W m 464 1 4 → ¬ W m 464 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b21 (t := 1) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c442 : W m 464 2 4 → ¬ W m 464 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b21 (t := 2) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c443 : W m 464 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b21 (t := 3) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 (f29 h)) a1

theorem c444 : E m 0 0 3 → ¬ W m 337 1 3 → False :=
  fun a0 a1 => G3 337 0 0 3 lt03 lt39 a0 a1 rfl

theorem c445 : E m 0 0 4 → ¬ W m 337 1 0 → False :=
  fun a0 a1 => G2 337 0 0 4 lt04 lt49 a0 a1 rfl rfl

theorem c446 : E m 0 1 4 → ¬ W m 337 1 4 → False :=
  fun a0 a1 => G4 337 0 1 4 lt14 lt49 a0 a1 rfl

theorem c447 : E m 0 4 6 → ¬ W m 337 1 4 → False :=
  fun a0 a1 => G2 337 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c448 : E m 1 0 2 → ¬ W m 337 2 2 → W m 337 1 0 → False :=
  fun a0 a1 a2 => G3 337 1 0 2 lt02 lt29 a0 a1 a2

theorem c449 : E m 1 3 4 → ¬ W m 337 2 3 → W m 337 1 3 → W m 337 1 4 → False :=
  fun a0 a1 a2 a3 => G2 337 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c450 : E m 2 2 3 → ¬ W m 337 3 3 → W m 337 2 2 → False :=
  fun a0 a1 a2 => G3 337 2 2 3 lt23 lt39 a0 a1 a2

theorem c451 : E m 2 2 3 → ¬ W m 337 3 3 → W m 337 2 3 → False :=
  fun a0 a1 a2 => G4 337 2 2 3 lt23 lt39 a0 a1 a2

theorem c452 : E m 3 3 4 → W m 337 3 3 → False :=
  fun a0 a1 => G3 337 3 3 4 lt34 lt49 a0 (f30 h) a1

theorem c453 : E m 0 2 3 → ¬ W m 380 1 2 → False :=
  fun a0 a1 => G2 380 0 2 3 lt23 lt39 a0 a1 rfl rfl

theorem c454 : E m 0 2 5 → ¬ W m 380 1 2 → False :=
  fun a0 a1 => G2 380 0 2 5 lt25 lt59 a0 a1 rfl rfl

theorem c455 : ¬ W m 380 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → ¬ E m 0 3 7 → False :=
  fun a0 a1 a2 a3 a4 => b4 (t := 0) (drops (r := 380) (i := 3) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c456 : ¬ W m 380 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b1 (t := 0) (drops (r := 380) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c457 : E m 1 2 3 → ¬ W m 380 2 2 → W m 380 1 2 → W m 380 1 3 → False :=
  fun a0 a1 a2 a3 => G2 380 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c458 : E m 1 2 5 → ¬ W m 380 2 2 → W m 380 1 2 → W m 380 1 5 → False :=
  fun a0 a1 a2 a3 => G2 380 1 2 5 lt25 lt59 a0 a1 a2 a3

theorem c459 : W m 380 2 2 → ¬ W m 380 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → ¬ E m 2 2 7 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b3 (t := 2) (drops (r := 380) (i := 2) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c460 : W m 380 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → ¬ E m 3 2 5 → ¬ E m 3 2 6 → ¬ E m 3 2 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b3 (t := 3) (drops (r := 380) (i := 2) (b := 7) (by decide) (by decide) a0 (f31 h)) a1 a2 a3 a4 a5

theorem c461 : E m 0 0 2 → ¬ W m 381 1 0 → False :=
  fun a0 a1 => G2 381 0 0 2 lt02 lt29 a0 a1 rfl rfl

theorem c462 : E m 0 0 2 → ¬ W m 381 1 2 → False :=
  fun a0 a1 => G3 381 0 0 2 lt02 lt29 a0 a1 rfl

theorem c463 : E m 0 1 3 → ¬ W m 381 1 3 → False :=
  fun a0 a1 => G4 381 0 1 3 lt13 lt39 a0 a1 rfl

theorem c464 : E m 0 4 5 → ¬ W m 381 1 4 → False :=
  fun a0 a1 => G2 381 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c465 : E m 0 4 6 → ¬ W m 381 1 4 → False :=
  fun a0 a1 => G2 381 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c466 : E m 0 4 7 → W m 381 1 4 → False :=
  fun a0 a1 => G1 381 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c467 : W m 381 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b8 (t := 0) (rises (r := 381) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c468 : ¬ W m 381 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b14 (t := 0) (drops (r := 381) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c469 : E m 1 0 3 → ¬ W m 381 2 0 → W m 381 1 0 → W m 381 1 3 → False :=
  fun a0 a1 a2 a3 => G2 381 1 0 3 lt03 lt39 a0 a1 a2 a3

theorem c470 : E m 1 2 4 → W m 381 2 2 → ¬ W m 381 1 4 → False :=
  fun a0 a1 a2 => G1 381 1 2 4 lt24 lt49 a0 a1 a2

theorem c471 : E m 1 2 4 → ¬ W m 381 2 2 → W m 381 1 2 → W m 381 1 4 → False :=
  fun a0 a1 a2 a3 => G2 381 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c472 : ¬ W m 381 1 1 → W m 381 2 1 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b8 (t := 1) (rises (r := 381) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c473 : E m 2 0 2 → ¬ W m 381 3 0 → W m 381 2 0 → W m 381 2 2 → False :=
  fun a0 a1 a2 a3 => G2 381 2 0 2 lt02 lt29 a0 a1 a2 a3

theorem c474 : E m 2 1 2 → W m 381 3 2 → ¬ W m 381 2 1 → ¬ W m 381 2 2 → False :=
  fun a0 a1 a2 a3 => G5 381 2 1 2 lt12 lt29 a0 a1 a2 a3

theorem c475 : E m 3 0 1 → W m 381 3 0 → False :=
  fun a0 a1 => G3 381 3 0 1 lt01 lt19 a0 (f32 h) a1

theorem c476 : ¬ W m 381 3 2 → ¬ E m 3 0 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 a2 => b11 (t := 3) (rises (r := 381) (i := 2) (b := 0) (by decide) (by decide) a0 (f33 h)) a1 a2

theorem c477 : E m 0 0 1 → ¬ W m 385 1 1 → False :=
  fun a0 a1 => G3 385 0 0 1 lt01 lt19 a0 a1 rfl

theorem c478 : E m 0 0 2 → ¬ W m 385 1 2 → False :=
  fun a0 a1 => G3 385 0 0 2 lt02 lt29 a0 a1 rfl

theorem c479 : E m 0 0 3 → ¬ W m 385 1 3 → False :=
  fun a0 a1 => G3 385 0 0 3 lt03 lt39 a0 a1 rfl

theorem c480 : E m 1 0 1 → ¬ W m 385 2 1 → W m 385 1 1 → False :=
  fun a0 a1 a2 => G4 385 1 0 1 lt01 lt19 a0 a1 a2

theorem c481 : E m 1 1 2 → ¬ W m 385 2 2 → W m 385 1 1 → False :=
  fun a0 a1 a2 => G3 385 1 1 2 lt12 lt29 a0 a1 a2

theorem c482 : E m 1 1 3 → ¬ W m 385 2 3 → W m 385 1 1 → False :=
  fun a0 a1 a2 => G3 385 1 1 3 lt13 lt39 a0 a1 a2

theorem c483 : E m 1 2 3 → ¬ W m 385 2 3 → W m 385 1 2 → False :=
  fun a0 a1 a2 => G3 385 1 2 3 lt23 lt39 a0 a1 a2

theorem c484 : E m 1 2 3 → ¬ W m 385 2 3 → W m 385 1 3 → False :=
  fun a0 a1 a2 => G4 385 1 2 3 lt23 lt39 a0 a1 a2

theorem c485 : E m 2 1 3 → ¬ W m 385 3 3 → W m 385 2 1 → False :=
  fun a0 a1 a2 => G3 385 2 1 3 lt13 lt39 a0 a1 a2

theorem c486 : E m 2 2 4 → ¬ W m 385 3 4 → W m 385 2 2 → False :=
  fun a0 a1 a2 => G3 385 2 2 4 lt24 lt49 a0 a1 a2

theorem c487 : E m 2 3 4 → ¬ W m 385 3 4 → W m 385 2 3 → False :=
  fun a0 a1 a2 => G3 385 2 3 4 lt34 lt49 a0 a1 a2

theorem c488 : E m 2 3 5 → ¬ W m 385 3 5 → W m 385 2 3 → False :=
  fun a0 a1 a2 => G3 385 2 3 5 lt35 lt59 a0 a1 a2

theorem c489 : E m 3 3 5 → W m 385 3 3 → False :=
  fun a0 a1 => G3 385 3 3 5 lt35 lt59 a0 (f34 h) a1

theorem c490 : E m 3 4 5 → W m 385 3 4 → False :=
  fun a0 a1 => G3 385 3 4 5 lt45 lt59 a0 (f34 h) a1

theorem c491 : W m 385 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b25 (t := 3) (drops (r := 385) (i := 5) (b := 6) (by decide) (by decide) a0 (f34 h)) a1

theorem c492 : E m 0 0 5 → ¬ W m 353 1 0 → False :=
  fun a0 a1 => G2 353 0 0 5 lt05 lt59 a0 a1 rfl rfl

theorem c493 : E m 1 0 1 → ¬ W m 353 2 1 → W m 353 1 0 → False :=
  fun a0 a1 a2 => G3 353 1 0 1 lt01 lt19 a0 a1 a2

theorem c494 : E m 1 0 2 → ¬ W m 353 2 2 → W m 353 1 0 → False :=
  fun a0 a1 a2 => G3 353 1 0 2 lt02 lt29 a0 a1 a2

theorem c495 : E m 1 0 3 → ¬ W m 353 2 3 → W m 353 1 0 → False :=
  fun a0 a1 a2 => G3 353 1 0 3 lt03 lt39 a0 a1 a2

theorem c496 : E m 2 1 2 → ¬ W m 353 3 2 → W m 353 2 1 → False :=
  fun a0 a1 a2 => G3 353 2 1 2 lt12 lt29 a0 a1 a2

theorem c497 : E m 2 2 3 → ¬ W m 353 3 3 → W m 353 2 2 → False :=
  fun a0 a1 a2 => G3 353 2 2 3 lt23 lt39 a0 a1 a2

theorem c498 : E m 2 2 3 → ¬ W m 353 3 3 → W m 353 2 3 → False :=
  fun a0 a1 a2 => G4 353 2 2 3 lt23 lt39 a0 a1 a2

theorem c499 : E m 3 2 3 → W m 353 3 2 → False :=
  fun a0 a1 => G3 353 3 2 3 lt23 lt39 a0 (f35 h) a1

theorem c500 : E m 3 3 4 → W m 353 3 3 → False :=
  fun a0 a1 => G3 353 3 3 4 lt34 lt49 a0 (f36 h) a1

theorem c501 : E m 0 4 5 → ¬ W m 120 1 4 → False :=
  fun a0 a1 => G2 120 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c502 : ¬ W m 120 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → ¬ E m 0 3 7 → ¬ E m 0 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b16 (t := 0) (drops (r := 120) (i := 3) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c503 : E m 1 3 4 → ¬ W m 120 2 3 → W m 120 1 3 → W m 120 1 4 → False :=
  fun a0 a1 a2 a3 => G2 120 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c504 : W m 120 2 3 → ¬ W m 120 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → ¬ E m 2 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b16 (t := 2) (drops (r := 120) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c505 : E m 3 3 4 → W m 120 3 3 → False :=
  fun a0 a1 => G3 120 3 3 4 lt34 lt49 a0 (f37 h) a1

theorem c506 : E m 0 0 3 → ¬ W m 377 1 0 → False :=
  fun a0 a1 => G2 377 0 0 3 lt03 lt39 a0 a1 rfl rfl

theorem c507 : E m 0 0 3 → ¬ W m 377 1 3 → False :=
  fun a0 a1 => G3 377 0 0 3 lt03 lt39 a0 a1 rfl

theorem c508 : E m 0 0 4 → ¬ W m 377 1 0 → False :=
  fun a0 a1 => G2 377 0 0 4 lt04 lt49 a0 a1 rfl rfl

theorem c509 : E m 0 3 5 → ¬ W m 377 1 3 → False :=
  fun a0 a1 => G2 377 0 3 5 lt35 lt59 a0 a1 rfl rfl

theorem c510 : E m 1 0 1 → ¬ W m 377 2 1 → W m 377 1 0 → False :=
  fun a0 a1 a2 => G3 377 1 0 1 lt01 lt19 a0 a1 a2

theorem c511 : E m 1 0 3 → ¬ W m 377 2 0 → W m 377 1 0 → W m 377 1 3 → False :=
  fun a0 a1 a2 a3 => G2 377 1 0 3 lt03 lt39 a0 a1 a2 a3

theorem c512 : E m 1 3 5 → ¬ W m 377 2 5 → W m 377 1 3 → False :=
  fun a0 a1 a2 => G3 377 1 3 5 lt35 lt59 a0 a1 a2

theorem c513 : E m 2 0 1 → ¬ W m 377 3 1 → W m 377 2 0 → False :=
  fun a0 a1 a2 => G3 377 2 0 1 lt01 lt19 a0 a1 a2

theorem c514 : E m 2 1 5 → ¬ W m 377 3 1 → W m 377 2 1 → W m 377 2 5 → False :=
  fun a0 a1 a2 a3 => G2 377 2 1 5 lt15 lt59 a0 a1 a2 a3

theorem c515 : E m 3 1 2 → W m 377 3 1 → False :=
  fun a0 a1 => G3 377 3 1 2 lt12 lt29 a0 (f38 h) a1

theorem c516 : E m 0 0 4 → ¬ W m 273 1 0 → False :=
  fun a0 a1 => G2 273 0 0 4 lt04 lt49 a0 a1 rfl rfl

theorem c517 : E m 1 0 2 → ¬ W m 273 2 2 → W m 273 1 0 → False :=
  fun a0 a1 a2 => G3 273 1 0 2 lt02 lt29 a0 a1 a2

theorem c518 : E m 2 2 3 → ¬ W m 273 3 3 → W m 273 2 2 → False :=
  fun a0 a1 a2 => G3 273 2 2 3 lt23 lt39 a0 a1 a2

theorem c519 : E m 3 3 5 → W m 273 3 3 → False :=
  fun a0 a1 => G3 273 3 3 5 lt35 lt59 a0 (f39 h) a1

theorem c520 : E m 0 2 4 → ¬ W m 468 1 2 → False :=
  fun a0 a1 => G2 468 0 2 4 lt24 lt49 a0 a1 rfl rfl

theorem c521 : W m 468 1 2 → ¬ W m 468 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b19 (t := 1) (drops (r := 468) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c522 : W m 468 2 2 → ¬ W m 468 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b19 (t := 2) (drops (r := 468) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c523 : E m 3 2 3 → W m 468 3 2 → False :=
  fun a0 a1 => G3 468 3 2 3 lt23 lt39 a0 (f40 h) a1

theorem c524 : E m 0 0 3 → ¬ W m 401 1 3 → False :=
  fun a0 a1 => G3 401 0 0 3 lt03 lt39 a0 a1 rfl

theorem c525 : ¬ W m 401 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b26 (t := 0) (drops (r := 401) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c526 : E m 1 3 4 → ¬ W m 401 2 3 → W m 401 1 3 → W m 401 1 4 → False :=
  fun a0 a1 a2 a3 => G2 401 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c527 : E m 2 2 3 → ¬ W m 401 3 3 → W m 401 2 3 → False :=
  fun a0 a1 a2 => G4 401 2 2 3 lt23 lt39 a0 a1 a2

theorem c528 : E m 3 3 4 → W m 401 3 3 → False :=
  fun a0 a1 => G3 401 3 3 4 lt34 lt49 a0 (f41 h) a1

theorem c529 : E m 0 2 6 → ¬ W m 324 1 2 → False :=
  fun a0 a1 => G2 324 0 2 6 lt26 lt69 a0 a1 rfl rfl

theorem c530 : E m 1 2 3 → ¬ W m 324 2 3 → W m 324 1 2 → False :=
  fun a0 a1 a2 => G3 324 1 2 3 lt23 lt39 a0 a1 a2

theorem c531 : E m 2 3 4 → ¬ W m 324 3 4 → W m 324 2 3 → False :=
  fun a0 a1 a2 => G3 324 2 3 4 lt34 lt49 a0 a1 a2

theorem c532 : E m 3 4 5 → W m 324 3 4 → False :=
  fun a0 a1 => G3 324 3 4 5 lt45 lt59 a0 (f42 h) a1

theorem c533 : E m 0 0 1 → ¬ W m 369 1 1 → False :=
  fun a0 a1 => G3 369 0 0 1 lt01 lt19 a0 a1 rfl

theorem c534 : E m 0 4 5 → ¬ W m 369 1 4 → False :=
  fun a0 a1 => G2 369 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c535 : E m 1 1 4 → ¬ W m 369 2 1 → W m 369 1 1 → W m 369 1 4 → False :=
  fun a0 a1 a2 a3 => G2 369 1 1 4 lt14 lt49 a0 a1 a2 a3

theorem c536 : E m 2 1 2 → ¬ W m 369 3 2 → W m 369 2 1 → False :=
  fun a0 a1 a2 => G3 369 2 1 2 lt12 lt29 a0 a1 a2

theorem c537 : E m 3 2 3 → W m 369 3 2 → False :=
  fun a0 a1 => G3 369 3 2 3 lt23 lt39 a0 (f43 h) a1

theorem c538 : ¬ W m 509 1 0 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b27 (t := 0) (drops (r := 509) (i := 0) (b := 1) (by decide) (by decide) rfl a0) a1

theorem c539 : W m 509 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b8 (t := 0) (rises (r := 509) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c540 : E m 1 0 1 → W m 509 2 0 → ¬ W m 509 1 1 → False :=
  fun a0 a1 a2 => G1 509 1 0 1 lt01 lt19 a0 a1 a2

theorem c541 : W m 509 1 0 → ¬ W m 509 2 0 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b27 (t := 1) (drops (r := 509) (i := 0) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c542 : E m 2 0 1 → ¬ W m 509 3 1 → W m 509 2 0 → False :=
  fun a0 a1 a2 => G3 509 2 0 1 lt01 lt19 a0 a1 a2

theorem c543 : W m 509 2 0 → ¬ W m 509 3 0 → ¬ E m 2 0 1 → False :=
  fun a0 a1 a2 => b27 (t := 2) (drops (r := 509) (i := 0) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c544 : ¬ W m 509 2 0 → W m 509 3 0 → False :=
  fun a0 a1 => b28 (t := 2) (rises (r := 509) (i := 0) (b := 0) (by decide) (by decide) a0 a1)

theorem c545 : E m 3 0 1 → W m 509 3 0 → W m 509 3 1 → False :=
  fun a0 a1 a2 => G2 509 3 0 1 lt01 lt19 a0 (f44 h) a1 a2

theorem c546 : W m 509 3 0 → ¬ E m 3 0 1 → False :=
  fun a0 a1 => b27 (t := 3) (drops (r := 509) (i := 0) (b := 1) (by decide) (by decide) a0 (f44 h)) a1

theorem c547 : E m 0 0 1 → ¬ W m 455 1 0 → False :=
  fun a0 a1 => G2 455 0 0 1 lt01 lt19 a0 a1 rfl rfl

theorem c548 : E m 0 0 1 → ¬ W m 455 1 1 → False :=
  fun a0 a1 => G3 455 0 0 1 lt01 lt19 a0 a1 rfl

theorem c549 : E m 0 0 2 → ¬ W m 455 1 0 → False :=
  fun a0 a1 => G2 455 0 0 2 lt02 lt29 a0 a1 rfl rfl

theorem c550 : E m 0 1 3 → ¬ W m 455 1 3 → False :=
  fun a0 a1 => G3 455 0 1 3 lt13 lt39 a0 a1 rfl

theorem c551 : E m 0 2 3 → ¬ W m 455 1 3 → False :=
  fun a0 a1 => G3 455 0 2 3 lt23 lt39 a0 a1 rfl

theorem c552 : E m 1 0 1 → ¬ W m 455 2 1 → W m 455 1 0 → False :=
  fun a0 a1 a2 => G3 455 1 0 1 lt01 lt19 a0 a1 a2

theorem c553 : E m 1 0 2 → ¬ W m 455 2 2 → W m 455 1 0 → False :=
  fun a0 a1 a2 => G3 455 1 0 2 lt02 lt29 a0 a1 a2

theorem c554 : E m 1 1 4 → ¬ W m 455 2 4 → W m 455 1 1 → False :=
  fun a0 a1 a2 => G3 455 1 1 4 lt14 lt49 a0 a1 a2

theorem c555 : E m 1 3 4 → ¬ W m 455 2 4 → W m 455 1 3 → False :=
  fun a0 a1 a2 => G3 455 1 3 4 lt34 lt49 a0 a1 a2

theorem c556 : E m 2 1 2 → ¬ W m 455 3 2 → W m 455 2 2 → False :=
  fun a0 a1 a2 => G4 455 2 1 2 lt12 lt29 a0 a1 a2

theorem c557 : E m 2 1 4 → ¬ W m 455 3 1 → W m 455 2 1 → W m 455 2 4 → False :=
  fun a0 a1 a2 a3 => G2 455 2 1 4 lt14 lt49 a0 a1 a2 a3

theorem c558 : E m 2 2 4 → ¬ W m 455 3 2 → W m 455 2 2 → W m 455 2 4 → False :=
  fun a0 a1 a2 a3 => G2 455 2 2 4 lt24 lt49 a0 a1 a2 a3

theorem c559 : W m 455 2 2 → ¬ W m 455 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b19 (t := 2) (drops (r := 455) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c560 : E m 3 1 2 → W m 455 3 1 → False :=
  fun a0 a1 => G3 455 3 1 2 lt12 lt29 a0 (f45 h) a1

theorem c561 : E m 3 1 2 → W m 455 3 2 → False :=
  fun a0 a1 => G4 455 3 1 2 lt12 lt29 a0 (f45 h) a1

theorem c562 : ¬ W m 388 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → False :=
  fun a0 a1 a2 a3 a4 => b17 (t := 0) (drops (r := 388) (i := 2) (b := 6) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c563 : E m 1 2 3 → ¬ W m 388 2 3 → W m 388 1 2 → False :=
  fun a0 a1 a2 => G3 388 1 2 3 lt23 lt39 a0 a1 a2

theorem c564 : E m 2 3 4 → ¬ W m 388 3 4 → W m 388 2 3 → False :=
  fun a0 a1 a2 => G3 388 2 3 4 lt34 lt49 a0 a1 a2

theorem c565 : E m 2 3 5 → ¬ W m 388 3 5 → W m 388 2 3 → False :=
  fun a0 a1 a2 => G3 388 2 3 5 lt35 lt59 a0 a1 a2

theorem c566 : E m 3 4 5 → W m 388 3 4 → False :=
  fun a0 a1 => G3 388 3 4 5 lt45 lt59 a0 (f46 h) a1

theorem c567 : W m 388 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b25 (t := 3) (drops (r := 388) (i := 5) (b := 6) (by decide) (by decide) a0 (f46 h)) a1

theorem c568 : E m 0 0 1 → W m 497 1 0 → False :=
  fun a0 a1 => G1 497 0 0 1 lt01 lt19 a0 a1 bitZero

theorem c569 : E m 0 0 1 → ¬ W m 497 1 1 → False :=
  fun a0 a1 => G3 497 0 0 1 lt01 lt19 a0 a1 rfl

theorem c570 : E m 0 0 2 → ¬ W m 497 1 2 → False :=
  fun a0 a1 => G3 497 0 0 2 lt02 lt29 a0 a1 rfl

theorem c571 : E m 0 0 3 → W m 497 1 0 → False :=
  fun a0 a1 => G1 497 0 0 3 lt03 lt39 a0 a1 bitZero

theorem c572 : E m 0 1 2 → W m 497 1 1 → False :=
  fun a0 a1 => G0 497 0 1 2 lt12 lt29 a0 a1 bitZero

theorem c573 : E m 0 1 3 → W m 497 1 1 → False :=
  fun a0 a1 => G0 497 0 1 3 lt13 lt39 a0 a1 bitZero

theorem c574 : ¬ W m 497 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → False :=
  fun a0 a1 a2 a3 => b29 (t := 0) (drops (r := 497) (i := 0) (b := 3) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c575 : W m 497 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b8 (t := 0) (rises (r := 497) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c576 : W m 497 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b11 (t := 0) (rises (r := 497) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c577 : E m 1 0 1 → ¬ W m 497 2 1 → W m 497 1 0 → False :=
  fun a0 a1 a2 => G3 497 1 0 1 lt01 lt19 a0 a1 a2

theorem c578 : E m 1 0 1 → ¬ W m 497 2 1 → W m 497 1 1 → False :=
  fun a0 a1 a2 => G4 497 1 0 1 lt01 lt19 a0 a1 a2

theorem c579 : E m 1 0 1 → W m 497 2 1 → ¬ W m 497 1 0 → ¬ W m 497 1 1 → False :=
  fun a0 a1 a2 a3 => G5 497 1 0 1 lt01 lt19 a0 a1 a2 a3

theorem c580 : E m 1 0 2 → ¬ W m 497 2 2 → W m 497 1 0 → False :=
  fun a0 a1 a2 => G3 497 1 0 2 lt02 lt29 a0 a1 a2

theorem c581 : E m 1 1 2 → W m 497 2 1 → ¬ W m 497 1 2 → False :=
  fun a0 a1 a2 => G1 497 1 1 2 lt12 lt29 a0 a1 a2

theorem c582 : E m 1 1 2 → ¬ W m 497 2 2 → W m 497 1 1 → False :=
  fun a0 a1 a2 => G3 497 1 1 2 lt12 lt29 a0 a1 a2

theorem c583 : E m 1 1 3 → ¬ W m 497 2 3 → W m 497 1 1 → False :=
  fun a0 a1 a2 => G3 497 1 1 3 lt13 lt39 a0 a1 a2

theorem c584 : W m 497 1 0 → ¬ W m 497 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → ¬ E m 1 0 3 → False :=
  fun a0 a1 a2 a3 a4 => b29 (t := 1) (drops (r := 497) (i := 0) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c585 : W m 497 1 1 → ¬ W m 497 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → False :=
  fun a0 a1 a2 a3 => b30 (t := 1) (drops (r := 497) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c586 : ¬ W m 497 1 1 → W m 497 2 1 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b8 (t := 1) (rises (r := 497) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c587 : W m 497 1 2 → ¬ W m 497 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b22 (t := 1) (drops (r := 497) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c588 : E m 2 0 1 → ¬ W m 497 3 1 → W m 497 2 0 → False :=
  fun a0 a1 a2 => G3 497 2 0 1 lt01 lt19 a0 a1 a2

theorem c589 : E m 2 0 1 → ¬ W m 497 3 1 → W m 497 2 1 → False :=
  fun a0 a1 a2 => G4 497 2 0 1 lt01 lt19 a0 a1 a2

theorem c590 : E m 2 0 2 → ¬ W m 497 3 2 → W m 497 2 0 → False :=
  fun a0 a1 a2 => G3 497 2 0 2 lt02 lt29 a0 a1 a2

theorem c591 : E m 2 0 2 → ¬ W m 497 3 2 → W m 497 2 2 → False :=
  fun a0 a1 a2 => G4 497 2 0 2 lt02 lt29 a0 a1 a2

theorem c592 : E m 2 1 2 → ¬ W m 497 3 2 → W m 497 2 1 → False :=
  fun a0 a1 a2 => G3 497 2 1 2 lt12 lt29 a0 a1 a2

theorem c593 : E m 2 1 2 → ¬ W m 497 3 2 → W m 497 2 2 → False :=
  fun a0 a1 a2 => G4 497 2 1 2 lt12 lt29 a0 a1 a2

theorem c594 : W m 497 2 1 → ¬ W m 497 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → False :=
  fun a0 a1 a2 a3 => b30 (t := 2) (drops (r := 497) (i := 1) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c595 : W m 497 2 2 → ¬ W m 497 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b22 (t := 2) (drops (r := 497) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c596 : W m 497 2 3 → ¬ W m 497 3 3 → False :=
  fun a0 a1 => b31 (t := 2) (drops (r := 497) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c597 : E m 3 0 2 → W m 497 3 2 → False :=
  fun a0 a1 => G4 497 3 0 2 lt02 lt29 a0 (f47 h) a1

theorem c598 : E m 3 1 2 → W m 497 3 1 → False :=
  fun a0 a1 => G3 497 3 1 2 lt12 lt29 a0 (f47 h) a1

theorem c599 : E m 3 1 2 → W m 497 3 2 → False :=
  fun a0 a1 => G4 497 3 1 2 lt12 lt29 a0 (f47 h) a1

theorem c600 : E m 3 2 3 → W m 497 3 2 → W m 497 3 3 → False :=
  fun a0 a1 a2 => G2 497 3 2 3 lt23 lt39 a0 (f47 h) a1 a2

theorem c601 : W m 497 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b22 (t := 3) (drops (r := 497) (i := 2) (b := 3) (by decide) (by decide) a0 (f47 h)) a1

theorem c602 : E m 0 4 5 → W m 477 1 4 → False :=
  fun a0 a1 => G1 477 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c603 : W m 477 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b8 (t := 0) (rises (r := 477) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c604 : W m 477 1 5 → ¬ E m 0 0 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b32 (t := 0) (rises (r := 477) (i := 5) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c605 : E m 1 2 4 → W m 477 2 2 → ¬ W m 477 1 4 → False :=
  fun a0 a1 a2 => G1 477 1 2 4 lt24 lt49 a0 a1 a2

theorem c606 : E m 1 2 5 → W m 477 2 2 → ¬ W m 477 1 5 → False :=
  fun a0 a1 a2 => G1 477 1 2 5 lt25 lt59 a0 a1 a2

theorem c607 : E m 1 4 5 → W m 477 2 4 → ¬ W m 477 1 5 → False :=
  fun a0 a1 a2 => G1 477 1 4 5 lt45 lt59 a0 a1 a2

theorem c608 : ¬ W m 477 1 1 → W m 477 2 1 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b8 (t := 1) (rises (r := 477) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c609 : E m 2 1 2 → W m 477 3 2 → ¬ W m 477 2 1 → ¬ W m 477 2 2 → False :=
  fun a0 a1 a2 a3 => G5 477 2 1 2 lt12 lt29 a0 a1 a2 a3

theorem c610 : E m 2 2 4 → W m 477 3 2 → ¬ W m 477 2 2 → False :=
  fun a0 a1 a2 => G0 477 2 2 4 lt24 lt49 a0 a1 a2

theorem c611 : E m 2 2 4 → W m 477 3 2 → ¬ W m 477 2 4 → False :=
  fun a0 a1 a2 => G1 477 2 2 4 lt24 lt49 a0 a1 a2

theorem c612 : ¬ W m 477 3 2 → ¬ E m 3 0 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 a2 => b11 (t := 3) (rises (r := 477) (i := 2) (b := 0) (by decide) (by decide) a0 (f48 h)) a1 a2

theorem c613 : E m 0 2 4 → ¬ W m 372 1 2 → False :=
  fun a0 a1 => G2 372 0 2 4 lt24 lt49 a0 a1 rfl rfl

theorem c614 : E m 0 2 5 → ¬ W m 372 1 2 → False :=
  fun a0 a1 => G2 372 0 2 5 lt25 lt59 a0 a1 rfl rfl

theorem c615 : E m 0 4 5 → ¬ W m 372 1 4 → False :=
  fun a0 a1 => G2 372 0 4 5 lt45 lt59 a0 a1 rfl rfl

theorem c616 : ¬ W m 372 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → ¬ E m 0 2 6 → ¬ E m 0 2 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b3 (t := 0) (drops (r := 372) (i := 2) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c617 : ¬ W m 372 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b14 (t := 0) (drops (r := 372) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c618 : ¬ W m 372 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b1 (t := 0) (drops (r := 372) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c619 : E m 1 2 4 → ¬ W m 372 2 2 → W m 372 1 2 → W m 372 1 4 → False :=
  fun a0 a1 a2 a3 => G2 372 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c620 : E m 1 2 5 → ¬ W m 372 2 2 → W m 372 1 2 → W m 372 1 5 → False :=
  fun a0 a1 a2 a3 => G2 372 1 2 5 lt25 lt59 a0 a1 a2 a3

theorem c621 : W m 372 2 2 → ¬ W m 372 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → ¬ E m 2 2 6 → ¬ E m 2 2 7 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b3 (t := 2) (drops (r := 372) (i := 2) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c622 : E m 3 2 3 → W m 372 3 2 → False :=
  fun a0 a1 => G3 372 3 2 3 lt23 lt39 a0 (f49 h) a1

theorem c623 : E m 0 1 3 → ¬ W m 326 1 3 → False :=
  fun a0 a1 => G3 326 0 1 3 lt13 lt39 a0 a1 rfl

theorem c624 : ¬ W m 326 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 5 → ¬ E m 0 1 6 → ¬ E m 0 1 7 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b33 (t := 0) (drops (r := 326) (i := 1) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5 a6

theorem c625 : E m 1 1 2 → ¬ W m 326 2 2 → W m 326 1 1 → False :=
  fun a0 a1 a2 => G3 326 1 1 2 lt12 lt29 a0 a1 a2

theorem c626 : W m 326 1 3 → ¬ W m 326 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → ¬ E m 1 3 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b4 (t := 1) (drops (r := 326) (i := 3) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c627 : E m 2 1 3 → ¬ W m 326 3 3 → W m 326 2 3 → False :=
  fun a0 a1 a2 => G4 326 2 1 3 lt13 lt39 a0 a1 a2

theorem c628 : E m 2 2 3 → ¬ W m 326 3 3 → W m 326 2 2 → False :=
  fun a0 a1 a2 => G3 326 2 2 3 lt23 lt39 a0 a1 a2

theorem c629 : E m 3 3 4 → W m 326 3 3 → False :=
  fun a0 a1 => G3 326 3 3 4 lt34 lt49 a0 (f50 h) a1

theorem c630 : ¬ W m 88 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → ¬ E m 0 3 6 → ¬ E m 0 3 7 → ¬ E m 0 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b16 (t := 0) (drops (r := 88) (i := 3) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4 a5

theorem c631 : W m 88 1 3 → ¬ W m 88 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → ¬ E m 1 3 6 → ¬ E m 1 3 7 → ¬ E m 1 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b16 (t := 1) (drops (r := 88) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c632 : W m 88 2 3 → ¬ W m 88 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → ¬ E m 2 3 6 → ¬ E m 2 3 7 → ¬ E m 2 3 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b16 (t := 2) (drops (r := 88) (i := 3) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c633 : E m 3 3 5 → W m 88 3 3 → False :=
  fun a0 a1 => G3 88 3 3 5 lt35 lt59 a0 (f51 h) a1

theorem c634 : E m 0 2 3 → ¬ W m 484 1 3 → False :=
  fun a0 a1 => G3 484 0 2 3 lt23 lt39 a0 a1 rfl

theorem c635 : ¬ W m 484 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b9 (t := 0) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c636 : W m 484 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b34 (t := 0) (rises (r := 484) (i := 3) (b := 2) (by decide) (by decide) bitZero a0) a1

theorem c637 : W m 484 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 => b35 (t := 0) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) bitZero a0) a1 a2

theorem c638 : E m 1 2 3 → W m 484 2 2 → ¬ W m 484 1 3 → False :=
  fun a0 a1 a2 => G1 484 1 2 3 lt23 lt39 a0 a1 a2

theorem c639 : E m 1 2 3 → ¬ W m 484 2 3 → W m 484 1 2 → False :=
  fun a0 a1 a2 => G3 484 1 2 3 lt23 lt39 a0 a1 a2

theorem c640 : E m 1 3 4 → W m 484 2 4 → ¬ W m 484 1 3 → ¬ W m 484 1 4 → False :=
  fun a0 a1 a2 a3 => G5 484 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c641 : W m 484 1 2 → ¬ W m 484 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b9 (t := 1) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c642 : W m 484 1 3 → ¬ W m 484 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b36 (t := 1) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c643 : ¬ W m 484 1 4 → W m 484 2 4 → ¬ E m 1 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 a3 => b35 (t := 1) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c644 : E m 2 2 3 → ¬ W m 484 3 3 → W m 484 2 2 → False :=
  fun a0 a1 a2 => G3 484 2 2 3 lt23 lt39 a0 a1 a2

theorem c645 : W m 484 2 2 → ¬ W m 484 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b9 (t := 2) (drops (r := 484) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c646 : ¬ W m 484 2 2 → W m 484 3 2 → False :=
  fun a0 a1 => b37 (t := 2) (rises (r := 484) (i := 2) (b := 2) (by decide) (by decide) a0 a1)

theorem c647 : W m 484 2 3 → ¬ W m 484 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b36 (t := 2) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c648 : ¬ W m 484 2 4 → W m 484 3 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 => b35 (t := 2) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 a1) a2 a3

theorem c649 : E m 3 2 3 → W m 484 3 2 → False :=
  fun a0 a1 => G3 484 3 2 3 lt23 lt39 a0 (f52 h) a1

theorem c650 : E m 3 2 3 → W m 484 3 3 → False :=
  fun a0 a1 => G4 484 3 2 3 lt23 lt39 a0 (f52 h) a1

theorem c651 : E m 3 2 4 → ¬ W m 484 3 2 → ¬ W m 484 3 4 → False :=
  fun a0 a1 a2 => G5 484 3 2 4 lt24 lt49 a0 (f53 h) a1 a2

theorem c652 : W m 484 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b36 (t := 3) (drops (r := 484) (i := 3) (b := 4) (by decide) (by decide) a0 (f52 h)) a1

theorem c653 : ¬ W m 484 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b35 (t := 3) (rises (r := 484) (i := 4) (b := 2) (by decide) (by decide) a0 (f53 h)) a1 a2

theorem c654 : E m 0 1 2 → ¬ W m 486 1 1 → False :=
  fun a0 a1 => G2 486 0 1 2 lt12 lt29 a0 a1 rfl rfl

theorem c655 : E m 0 1 3 → ¬ W m 486 1 3 → False :=
  fun a0 a1 => G3 486 0 1 3 lt13 lt39 a0 a1 rfl

theorem c656 : E m 0 2 4 → W m 486 1 2 → False :=
  fun a0 a1 => G1 486 0 2 4 lt24 lt49 a0 a1 bitZero

theorem c657 : ¬ W m 486 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → False :=
  fun a0 a1 a2 a3 => b12 (t := 0) (drops (r := 486) (i := 1) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c658 : ¬ W m 486 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b9 (t := 0) (drops (r := 486) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c659 : W m 486 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b13 (t := 0) (rises (r := 486) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c660 : W m 486 1 4 → ¬ E m 0 1 4 → ¬ E m 0 2 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 a2 a3 => b0 (t := 0) (rises (r := 486) (i := 4) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c661 : E m 1 1 2 → ¬ W m 486 2 2 → W m 486 1 1 → False :=
  fun a0 a1 a2 => G3 486 1 1 2 lt12 lt29 a0 a1 a2

theorem c662 : E m 1 2 3 → ¬ W m 486 2 2 → W m 486 1 2 → W m 486 1 3 → False :=
  fun a0 a1 a2 a3 => G2 486 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c663 : E m 1 3 4 → W m 486 2 4 → ¬ W m 486 1 3 → ¬ W m 486 1 4 → False :=
  fun a0 a1 a2 a3 => G5 486 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c664 : W m 486 1 1 → ¬ W m 486 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b12 (t := 1) (drops (r := 486) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c665 : ¬ W m 486 1 2 → W m 486 2 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b15 (t := 1) (rises (r := 486) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c666 : ¬ W m 486 1 3 → W m 486 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b13 (t := 1) (rises (r := 486) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c667 : E m 2 2 3 → W m 486 3 3 → ¬ W m 486 2 2 → ¬ W m 486 2 3 → False :=
  fun a0 a1 a2 a3 => G5 486 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c668 : W m 486 2 1 → ¬ W m 486 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → ¬ E m 2 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b12 (t := 2) (drops (r := 486) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c669 : W m 486 2 2 → ¬ W m 486 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b9 (t := 2) (drops (r := 486) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c670 : ¬ W m 486 2 4 → W m 486 3 4 → ¬ E m 2 1 4 → ¬ E m 2 2 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 a3 a4 => b0 (t := 2) (rises (r := 486) (i := 4) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c671 : E m 3 1 2 → W m 486 3 1 → False :=
  fun a0 a1 => G3 486 3 1 2 lt12 lt29 a0 (f54 h) a1

theorem c672 : E m 3 3 4 → ¬ W m 486 3 4 → False :=
  fun a0 a1 => G1 486 3 3 4 lt34 lt49 a0 (f55 h) a1

theorem c673 : W m 486 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → False :=
  fun a0 a1 a2 => b9 (t := 3) (drops (r := 486) (i := 2) (b := 4) (by decide) (by decide) a0 (f54 h)) a1 a2

theorem c674 : ¬ W m 486 3 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 => b13 (t := 3) (rises (r := 486) (i := 3) (b := 1) (by decide) (by decide) a0 (f55 h)) a1 a2

theorem c675 : E m 0 4 5 → W m 472 1 4 → False :=
  fun a0 a1 => G1 472 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c676 : ¬ W m 472 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → False :=
  fun a0 a1 a2 => b20 (t := 0) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) rfl a0) a1 a2

theorem c677 : ¬ W m 472 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b21 (t := 0) (drops (r := 472) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c678 : W m 472 1 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 => b38 (t := 0) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) bitZero a0) a1 a2

theorem c679 : E m 1 3 4 → ¬ W m 472 2 3 → W m 472 1 3 → W m 472 1 4 → False :=
  fun a0 a1 a2 a3 => G2 472 1 3 4 lt34 lt49 a0 a1 a2 a3

theorem c680 : W m 472 1 4 → ¬ W m 472 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b21 (t := 1) (drops (r := 472) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c681 : ¬ W m 472 1 4 → W m 472 2 4 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b39 (t := 1) (rises (r := 472) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c682 : ¬ W m 472 1 5 → W m 472 2 5 → ¬ E m 1 3 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 a3 => b38 (t := 1) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c683 : E m 2 4 5 → W m 472 3 4 → ¬ W m 472 2 5 → False :=
  fun a0 a1 a2 => G1 472 2 4 5 lt45 lt59 a0 a1 a2

theorem c684 : W m 472 2 3 → ¬ W m 472 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b20 (t := 2) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c685 : W m 472 2 4 → ¬ W m 472 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b21 (t := 2) (drops (r := 472) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c686 : ¬ W m 472 2 4 → W m 472 3 4 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b39 (t := 2) (rises (r := 472) (i := 4) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c687 : ¬ W m 472 2 5 → W m 472 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b38 (t := 2) (rises (r := 472) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c688 : E m 3 4 5 → ¬ W m 472 3 5 → False :=
  fun a0 a1 => G1 472 3 4 5 lt45 lt59 a0 (f56 h) a1

theorem c689 : W m 472 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b20 (t := 3) (drops (r := 472) (i := 3) (b := 5) (by decide) (by decide) a0 (f57 h)) a1 a2

theorem c690 : ¬ W m 472 3 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b39 (t := 3) (rises (r := 472) (i := 4) (b := 3) (by decide) (by decide) a0 (f56 h)) a1

theorem c691 : E m 0 0 1 → W m 501 1 0 → False :=
  fun a0 a1 => G1 501 0 0 1 lt01 lt19 a0 a1 bitZero

theorem c692 : E m 0 0 2 → ¬ W m 501 1 0 → False :=
  fun a0 a1 => G2 501 0 0 2 lt02 lt29 a0 a1 rfl rfl

theorem c693 : E m 0 0 2 → ¬ W m 501 1 2 → False :=
  fun a0 a1 => G3 501 0 0 2 lt02 lt29 a0 a1 rfl

theorem c694 : E m 0 0 3 → W m 501 1 0 → False :=
  fun a0 a1 => G1 501 0 0 3 lt03 lt39 a0 a1 bitZero

theorem c695 : E m 0 1 3 → W m 501 1 3 → False :=
  fun a0 a1 => G5 501 0 1 3 lt13 lt39 a0 a1 bitZero bitZero

theorem c696 : E m 0 2 3 → W m 501 1 2 → False :=
  fun a0 a1 => G1 501 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c697 : E m 0 2 3 → ¬ W m 501 1 3 → False :=
  fun a0 a1 => G3 501 0 2 3 lt23 lt39 a0 a1 rfl

theorem c698 : ¬ W m 501 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → False :=
  fun a0 a1 a2 a3 => b29 (t := 0) (drops (r := 501) (i := 0) (b := 3) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c699 : W m 501 1 1 → ¬ E m 0 0 1 → False :=
  fun a0 a1 => b8 (t := 0) (rises (r := 501) (i := 1) (b := 0) (by decide) (by decide) bitZero a0) a1

theorem c700 : ¬ W m 501 1 2 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b22 (t := 0) (drops (r := 501) (i := 2) (b := 3) (by decide) (by decide) rfl a0) a1

theorem c701 : W m 501 1 3 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 a3 => b6 (t := 0) (rises (r := 501) (i := 3) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c702 : E m 1 0 1 → W m 501 2 0 → ¬ W m 501 1 1 → False :=
  fun a0 a1 a2 => G1 501 1 0 1 lt01 lt19 a0 a1 a2

theorem c703 : E m 1 0 2 → W m 501 2 0 → ¬ W m 501 1 2 → False :=
  fun a0 a1 a2 => G1 501 1 0 2 lt02 lt29 a0 a1 a2

theorem c704 : E m 1 0 2 → ¬ W m 501 2 0 → W m 501 1 0 → W m 501 1 2 → False :=
  fun a0 a1 a2 a3 => G2 501 1 0 2 lt02 lt29 a0 a1 a2 a3

theorem c705 : E m 1 0 2 → ¬ W m 501 2 2 → W m 501 1 2 → False :=
  fun a0 a1 a2 => G4 501 1 0 2 lt02 lt29 a0 a1 a2

theorem c706 : E m 1 0 3 → W m 501 2 0 → ¬ W m 501 1 3 → False :=
  fun a0 a1 a2 => G1 501 1 0 3 lt03 lt39 a0 a1 a2

theorem c707 : E m 1 0 3 → ¬ W m 501 2 0 → W m 501 1 0 → W m 501 1 3 → False :=
  fun a0 a1 a2 a3 => G2 501 1 0 3 lt03 lt39 a0 a1 a2 a3

theorem c708 : E m 1 0 3 → ¬ W m 501 2 3 → W m 501 1 0 → False :=
  fun a0 a1 a2 => G3 501 1 0 3 lt03 lt39 a0 a1 a2

theorem c709 : E m 1 1 3 → W m 501 2 3 → ¬ W m 501 1 1 → ¬ W m 501 1 3 → False :=
  fun a0 a1 a2 a3 => G5 501 1 1 3 lt13 lt39 a0 a1 a2 a3

theorem c710 : W m 501 1 0 → ¬ W m 501 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → ¬ E m 1 0 3 → False :=
  fun a0 a1 a2 a3 a4 => b29 (t := 1) (drops (r := 501) (i := 0) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c711 : ¬ W m 501 1 0 → W m 501 2 0 → False :=
  fun a0 a1 => b28 (t := 1) (rises (r := 501) (i := 0) (b := 0) (by decide) (by decide) a0 a1)

theorem c712 : ¬ W m 501 1 1 → W m 501 2 1 → ¬ E m 1 0 1 → False :=
  fun a0 a1 a2 => b8 (t := 1) (rises (r := 501) (i := 1) (b := 0) (by decide) (by decide) a0 a1) a2

theorem c713 : W m 501 1 2 → ¬ W m 501 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b22 (t := 1) (drops (r := 501) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c714 : W m 501 1 3 → ¬ W m 501 2 3 → False :=
  fun a0 a1 => b31 (t := 1) (drops (r := 501) (i := 3) (b := 3) (by decide) (by decide) a0 a1)

theorem c715 : ¬ W m 501 1 3 → W m 501 2 3 → ¬ E m 1 0 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b6 (t := 1) (rises (r := 501) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c716 : E m 2 0 1 → W m 501 3 0 → ¬ W m 501 2 1 → False :=
  fun a0 a1 a2 => G1 501 2 0 1 lt01 lt19 a0 a1 a2

theorem c717 : E m 2 0 1 → ¬ W m 501 3 1 → W m 501 2 0 → False :=
  fun a0 a1 a2 => G3 501 2 0 1 lt01 lt19 a0 a1 a2

theorem c718 : E m 2 0 2 → ¬ W m 501 3 0 → W m 501 2 0 → W m 501 2 2 → False :=
  fun a0 a1 a2 a3 => G2 501 2 0 2 lt02 lt29 a0 a1 a2 a3

theorem c719 : E m 2 0 3 → ¬ W m 501 3 0 → W m 501 2 0 → W m 501 2 3 → False :=
  fun a0 a1 a2 a3 => G2 501 2 0 3 lt03 lt39 a0 a1 a2 a3

theorem c720 : E m 2 0 3 → W m 501 3 3 → ¬ W m 501 2 0 → ¬ W m 501 2 3 → False :=
  fun a0 a1 a2 a3 => G5 501 2 0 3 lt03 lt39 a0 a1 a2 a3

theorem c721 : E m 2 1 2 → ¬ W m 501 3 2 → W m 501 2 2 → False :=
  fun a0 a1 a2 => G4 501 2 1 2 lt12 lt29 a0 a1 a2

theorem c722 : E m 2 1 3 → W m 501 3 3 → ¬ W m 501 2 1 → ¬ W m 501 2 3 → False :=
  fun a0 a1 a2 a3 => G5 501 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c723 : E m 2 2 3 → W m 501 3 2 → ¬ W m 501 2 3 → False :=
  fun a0 a1 a2 => G1 501 2 2 3 lt23 lt39 a0 a1 a2

theorem c724 : E m 2 2 3 → ¬ W m 501 3 2 → W m 501 2 2 → W m 501 2 3 → False :=
  fun a0 a1 a2 a3 => G2 501 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c725 : E m 2 2 3 → ¬ W m 501 3 3 → W m 501 2 2 → False :=
  fun a0 a1 a2 => G3 501 2 2 3 lt23 lt39 a0 a1 a2

theorem c726 : W m 501 2 0 → ¬ W m 501 3 0 → ¬ E m 2 0 1 → ¬ E m 2 0 2 → ¬ E m 2 0 3 → False :=
  fun a0 a1 a2 a3 a4 => b29 (t := 2) (drops (r := 501) (i := 0) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c727 : ¬ W m 501 2 0 → W m 501 3 0 → False :=
  fun a0 a1 => b28 (t := 2) (rises (r := 501) (i := 0) (b := 0) (by decide) (by decide) a0 a1)

theorem c728 : W m 501 2 2 → ¬ W m 501 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b22 (t := 2) (drops (r := 501) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c729 : ¬ W m 501 2 3 → W m 501 3 3 → ¬ E m 2 0 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 a4 => b6 (t := 2) (rises (r := 501) (i := 3) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c730 : E m 3 0 1 → W m 501 3 0 → False :=
  fun a0 a1 => G3 501 3 0 1 lt01 lt19 a0 (f58 h) a1

theorem c731 : E m 3 0 2 → ¬ W m 501 3 0 → ¬ W m 501 3 2 → False :=
  fun a0 a1 a2 => G5 501 3 0 2 lt02 lt29 a0 (f59 h) a1 a2

theorem c732 : E m 3 1 2 → W m 501 3 1 → W m 501 3 2 → False :=
  fun a0 a1 a2 => G2 501 3 1 2 lt12 lt29 a0 (f58 h) a1 a2

theorem c733 : E m 3 1 3 → W m 501 3 1 → W m 501 3 3 → False :=
  fun a0 a1 a2 => G2 501 3 1 3 lt13 lt39 a0 (f58 h) a1 a2

theorem c734 : E m 3 2 3 → ¬ W m 501 3 3 → False :=
  fun a0 a1 => G1 501 3 2 3 lt23 lt39 a0 (f59 h) a1

theorem c735 : W m 501 3 1 → ¬ E m 3 1 2 → ¬ E m 3 1 3 → False :=
  fun a0 a1 a2 => b30 (t := 3) (drops (r := 501) (i := 1) (b := 3) (by decide) (by decide) a0 (f58 h)) a1 a2

theorem c736 : ¬ W m 501 3 2 → ¬ E m 3 0 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 a2 => b11 (t := 3) (rises (r := 501) (i := 2) (b := 0) (by decide) (by decide) a0 (f59 h)) a1 a2

theorem c737 : E m 0 2 5 → W m 470 1 2 → False :=
  fun a0 a1 => G1 470 0 2 5 lt25 lt59 a0 a1 bitZero

theorem c738 : W m 470 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b13 (t := 0) (rises (r := 470) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c739 : E m 1 2 3 → W m 470 2 3 → ¬ W m 470 1 2 → ¬ W m 470 1 3 → False :=
  fun a0 a1 a2 a3 => G5 470 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c740 : ¬ W m 470 1 2 → W m 470 2 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b15 (t := 1) (rises (r := 470) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c741 : ¬ W m 470 1 3 → W m 470 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b13 (t := 1) (rises (r := 470) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c742 : E m 2 2 3 → W m 470 3 3 → ¬ W m 470 2 2 → ¬ W m 470 2 3 → False :=
  fun a0 a1 a2 a3 => G5 470 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c743 : E m 2 3 4 → W m 470 3 3 → ¬ W m 470 2 3 → False :=
  fun a0 a1 a2 => G0 470 2 3 4 lt34 lt49 a0 a1 a2

theorem c744 : E m 2 3 5 → W m 470 3 3 → ¬ W m 470 2 3 → False :=
  fun a0 a1 a2 => G0 470 2 3 5 lt35 lt59 a0 a1 a2

theorem c745 : ¬ W m 470 2 3 → W m 470 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b13 (t := 2) (rises (r := 470) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c746 : ¬ W m 470 3 3 → ¬ E m 3 1 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 a2 => b13 (t := 3) (rises (r := 470) (i := 3) (b := 1) (by decide) (by decide) a0 (f60 h)) a1 a2

theorem c747 : E m 0 0 1 → ¬ W m 345 1 1 → False :=
  fun a0 a1 => G3 345 0 0 1 lt01 lt19 a0 a1 rfl

theorem c748 : E m 0 0 3 → ¬ W m 345 1 0 → False :=
  fun a0 a1 => G2 345 0 0 3 lt03 lt39 a0 a1 rfl rfl

theorem c749 : E m 0 1 3 → ¬ W m 345 1 3 → False :=
  fun a0 a1 => G4 345 0 1 3 lt13 lt39 a0 a1 rfl

theorem c750 : E m 1 0 1 → ¬ W m 345 2 1 → W m 345 1 0 → False :=
  fun a0 a1 a2 => G3 345 1 0 1 lt01 lt19 a0 a1 a2

theorem c751 : E m 1 0 1 → ¬ W m 345 2 1 → W m 345 1 1 → False :=
  fun a0 a1 a2 => G4 345 1 0 1 lt01 lt19 a0 a1 a2

theorem c752 : E m 1 0 2 → ¬ W m 345 2 2 → W m 345 1 0 → False :=
  fun a0 a1 a2 => G3 345 1 0 2 lt02 lt29 a0 a1 a2

theorem c753 : E m 1 1 3 → ¬ W m 345 2 3 → W m 345 1 3 → False :=
  fun a0 a1 a2 => G4 345 1 1 3 lt13 lt39 a0 a1 a2

theorem c754 : E m 2 0 3 → ¬ W m 345 3 3 → W m 345 2 3 → False :=
  fun a0 a1 a2 => G4 345 2 0 3 lt03 lt39 a0 a1 a2

theorem c755 : E m 2 1 2 → ¬ W m 345 3 2 → W m 345 2 1 → False :=
  fun a0 a1 a2 => G3 345 2 1 2 lt12 lt29 a0 a1 a2

theorem c756 : E m 2 1 2 → ¬ W m 345 3 2 → W m 345 2 2 → False :=
  fun a0 a1 a2 => G4 345 2 1 2 lt12 lt29 a0 a1 a2

theorem c757 : E m 2 2 3 → ¬ W m 345 3 3 → W m 345 2 2 → False :=
  fun a0 a1 a2 => G3 345 2 2 3 lt23 lt39 a0 a1 a2

theorem c758 : E m 3 1 3 → W m 345 3 3 → False :=
  fun a0 a1 => G4 345 3 1 3 lt13 lt39 a0 (f61 h) a1

theorem c759 : E m 3 2 3 → W m 345 3 2 → False :=
  fun a0 a1 => G3 345 3 2 3 lt23 lt39 a0 (f61 h) a1

theorem c760 : E m 3 2 3 → W m 345 3 3 → False :=
  fun a0 a1 => G4 345 3 2 3 lt23 lt39 a0 (f61 h) a1

theorem c761 : E m 0 1 3 → ¬ W m 454 1 3 → False :=
  fun a0 a1 => G3 454 0 1 3 lt13 lt39 a0 a1 rfl

theorem c762 : ¬ W m 454 1 1 → ¬ E m 0 1 2 → ¬ E m 0 1 3 → ¬ E m 0 1 4 → ¬ E m 0 1 5 → False :=
  fun a0 a1 a2 a3 a4 => b40 (t := 0) (drops (r := 454) (i := 1) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c763 : E m 1 1 3 → ¬ W m 454 2 3 → W m 454 1 1 → False :=
  fun a0 a1 a2 => G3 454 1 1 3 lt13 lt39 a0 a1 a2

theorem c764 : W m 454 1 3 → ¬ W m 454 2 3 → ¬ E m 1 3 4 → ¬ E m 1 3 5 → False :=
  fun a0 a1 a2 a3 => b20 (t := 1) (drops (r := 454) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c765 : E m 2 1 3 → ¬ W m 454 3 3 → W m 454 2 3 → False :=
  fun a0 a1 a2 => G4 454 2 1 3 lt13 lt39 a0 a1 a2

theorem c766 : W m 454 2 3 → ¬ W m 454 3 3 → ¬ E m 2 3 4 → ¬ E m 2 3 5 → False :=
  fun a0 a1 a2 a3 => b20 (t := 2) (drops (r := 454) (i := 3) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c767 : E m 3 2 3 → W m 454 3 3 → False :=
  fun a0 a1 => G4 454 3 2 3 lt23 lt39 a0 (f62 h) a1

theorem c768 : W m 454 3 3 → ¬ E m 3 3 4 → ¬ E m 3 3 5 → False :=
  fun a0 a1 a2 => b20 (t := 3) (drops (r := 454) (i := 3) (b := 5) (by decide) (by decide) a0 (f62 h)) a1 a2

theorem c769 : E m 0 2 3 → ¬ W m 476 1 2 → False :=
  fun a0 a1 => G2 476 0 2 3 lt23 lt39 a0 a1 rfl rfl

theorem c770 : E m 0 2 3 → ¬ W m 476 1 3 → False :=
  fun a0 a1 => G3 476 0 2 3 lt23 lt39 a0 a1 rfl

theorem c771 : E m 0 2 4 → ¬ W m 476 1 2 → False :=
  fun a0 a1 => G2 476 0 2 4 lt24 lt49 a0 a1 rfl rfl

theorem c772 : E m 0 3 5 → W m 476 1 3 → False :=
  fun a0 a1 => G1 476 0 3 5 lt35 lt59 a0 a1 bitZero

theorem c773 : E m 0 4 5 → ¬ W m 476 1 5 → False :=
  fun a0 a1 => G3 476 0 4 5 lt45 lt59 a0 a1 rfl

theorem c774 : ¬ W m 476 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → ¬ E m 0 2 5 → False :=
  fun a0 a1 a2 a3 => b19 (t := 0) (drops (r := 476) (i := 2) (b := 5) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c775 : ¬ W m 476 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → False :=
  fun a0 a1 a2 => b20 (t := 0) (drops (r := 476) (i := 3) (b := 5) (by decide) (by decide) rfl a0) a1 a2

theorem c776 : ¬ W m 476 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b21 (t := 0) (drops (r := 476) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c777 : E m 1 2 3 → ¬ W m 476 2 2 → W m 476 1 2 → W m 476 1 3 → False :=
  fun a0 a1 a2 a3 => G2 476 1 2 3 lt23 lt39 a0 a1 a2 a3

theorem c778 : E m 1 2 3 → ¬ W m 476 2 3 → W m 476 1 2 → False :=
  fun a0 a1 a2 => G3 476 1 2 3 lt23 lt39 a0 a1 a2

theorem c779 : E m 1 2 4 → ¬ W m 476 2 2 → W m 476 1 2 → W m 476 1 4 → False :=
  fun a0 a1 a2 a3 => G2 476 1 2 4 lt24 lt49 a0 a1 a2 a3

theorem c780 : E m 1 4 5 → ¬ W m 476 2 5 → W m 476 1 4 → False :=
  fun a0 a1 a2 => G3 476 1 4 5 lt45 lt59 a0 a1 a2

theorem c781 : W m 476 1 2 → ¬ W m 476 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → ¬ E m 1 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b19 (t := 1) (drops (r := 476) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c782 : ¬ W m 476 1 3 → W m 476 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b34 (t := 1) (rises (r := 476) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c783 : W m 476 1 5 → ¬ W m 476 2 5 → False :=
  fun a0 a1 => b41 (t := 1) (drops (r := 476) (i := 5) (b := 5) (by decide) (by decide) a0 a1)

theorem c784 : E m 2 2 5 → ¬ W m 476 3 2 → W m 476 2 2 → W m 476 2 5 → False :=
  fun a0 a1 a2 a3 => G2 476 2 2 5 lt25 lt59 a0 a1 a2 a3

theorem c785 : E m 2 3 4 → ¬ W m 476 3 4 → W m 476 2 3 → False :=
  fun a0 a1 a2 => G3 476 2 3 4 lt34 lt49 a0 a1 a2

theorem c786 : E m 2 3 5 → ¬ W m 476 3 5 → W m 476 2 3 → False :=
  fun a0 a1 a2 => G3 476 2 3 5 lt35 lt59 a0 a1 a2

theorem c787 : W m 476 2 2 → ¬ W m 476 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → ¬ E m 2 2 5 → False :=
  fun a0 a1 a2 a3 a4 => b19 (t := 2) (drops (r := 476) (i := 2) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c788 : ¬ W m 476 2 3 → W m 476 3 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b34 (t := 2) (rises (r := 476) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c789 : E m 3 2 4 → W m 476 3 2 → W m 476 3 4 → False :=
  fun a0 a1 a2 => G2 476 3 2 4 lt24 lt49 a0 (f63 h) a1 a2

theorem c790 : E m 3 2 5 → W m 476 3 2 → W m 476 3 5 → False :=
  fun a0 a1 a2 => G2 476 3 2 5 lt25 lt59 a0 (f63 h) a1 a2

theorem c791 : W m 476 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → ¬ E m 3 2 5 → False :=
  fun a0 a1 a2 a3 => b19 (t := 3) (drops (r := 476) (i := 2) (b := 5) (by decide) (by decide) a0 (f63 h)) a1 a2 a3

theorem c792 : ¬ W m 476 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b34 (t := 3) (rises (r := 476) (i := 3) (b := 2) (by decide) (by decide) a0 (f64 h)) a1

theorem c793 : E m 0 0 3 → ¬ W m 473 1 0 → False :=
  fun a0 a1 => G2 473 0 0 3 lt03 lt39 a0 a1 rfl rfl

theorem c794 : E m 0 0 4 → ¬ W m 473 1 0 → False :=
  fun a0 a1 => G2 473 0 0 4 lt04 lt49 a0 a1 rfl rfl

theorem c795 : ¬ W m 473 1 3 → ¬ E m 0 3 4 → ¬ E m 0 3 5 → False :=
  fun a0 a1 a2 => b20 (t := 0) (drops (r := 473) (i := 3) (b := 5) (by decide) (by decide) rfl a0) a1 a2

theorem c796 : E m 1 0 1 → ¬ W m 473 2 1 → W m 473 1 0 → False :=
  fun a0 a1 a2 => G3 473 1 0 1 lt01 lt19 a0 a1 a2

theorem c797 : E m 1 0 3 → ¬ W m 473 2 0 → W m 473 1 0 → W m 473 1 3 → False :=
  fun a0 a1 a2 a3 => G2 473 1 0 3 lt03 lt39 a0 a1 a2 a3

theorem c798 : W m 473 1 0 → ¬ W m 473 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → ¬ E m 1 0 3 → ¬ E m 1 0 4 → ¬ E m 1 0 5 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b18 (t := 1) (drops (r := 473) (i := 0) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c799 : E m 2 0 1 → ¬ W m 473 3 1 → W m 473 2 0 → False :=
  fun a0 a1 a2 => G3 473 2 0 1 lt01 lt19 a0 a1 a2

theorem c800 : W m 473 2 1 → ¬ W m 473 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → ¬ E m 2 1 4 → ¬ E m 2 1 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b40 (t := 2) (drops (r := 473) (i := 1) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c801 : E m 3 1 2 → W m 473 3 1 → False :=
  fun a0 a1 => G3 473 3 1 2 lt12 lt29 a0 (f65 h) a1

theorem c802 : E m 0 2 3 → W m 502 1 2 → False :=
  fun a0 a1 => G1 502 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c803 : W m 502 1 3 → ¬ E m 0 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 a2 => b13 (t := 0) (rises (r := 502) (i := 3) (b := 1) (by decide) (by decide) bitZero a0) a1 a2

theorem c804 : E m 1 2 3 → W m 502 2 2 → ¬ W m 502 1 3 → False :=
  fun a0 a1 a2 => G1 502 1 2 3 lt23 lt39 a0 a1 a2

theorem c805 : ¬ W m 502 1 2 → W m 502 2 2 → ¬ E m 1 1 2 → False :=
  fun a0 a1 a2 => b15 (t := 1) (rises (r := 502) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c806 : ¬ W m 502 1 3 → W m 502 2 3 → ¬ E m 1 1 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 a3 => b13 (t := 1) (rises (r := 502) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c807 : E m 2 2 3 → W m 502 3 2 → ¬ W m 502 2 3 → False :=
  fun a0 a1 a2 => G1 502 2 2 3 lt23 lt39 a0 a1 a2

theorem c808 : ¬ W m 502 2 2 → W m 502 3 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 => b15 (t := 2) (rises (r := 502) (i := 2) (b := 1) (by decide) (by decide) a0 a1) a2

theorem c809 : ¬ W m 502 2 3 → W m 502 3 3 → ¬ E m 2 1 3 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 a3 => b13 (t := 2) (rises (r := 502) (i := 3) (b := 1) (by decide) (by decide) a0 a1) a2 a3

theorem c810 : E m 3 2 3 → ¬ W m 502 3 2 → False :=
  fun a0 a1 => G0 502 3 2 3 lt23 lt39 a0 (f66 h) a1

theorem c811 : E m 3 2 3 → ¬ W m 502 3 3 → False :=
  fun a0 a1 => G1 502 3 2 3 lt23 lt39 a0 (f66 h) a1

theorem c812 : ¬ W m 502 3 2 → ¬ E m 3 1 2 → False :=
  fun a0 a1 => b15 (t := 3) (rises (r := 502) (i := 2) (b := 1) (by decide) (by decide) a0 (f66 h)) a1

theorem c813 : E m 0 0 3 → W m 471 1 0 → False :=
  fun a0 a1 => G1 471 0 0 3 lt03 lt39 a0 a1 bitZero

theorem c814 : E m 0 2 3 → W m 471 1 2 → False :=
  fun a0 a1 => G1 471 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c815 : E m 0 2 5 → W m 471 1 2 → False :=
  fun a0 a1 => G1 471 0 2 5 lt25 lt59 a0 a1 bitZero

theorem c816 : W m 471 1 5 → ¬ E m 0 0 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b32 (t := 0) (rises (r := 471) (i := 5) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c817 : E m 1 0 2 → W m 471 2 2 → ¬ W m 471 1 0 → ¬ W m 471 1 2 → False :=
  fun a0 a1 a2 a3 => G5 471 1 0 2 lt02 lt29 a0 a1 a2 a3

theorem c818 : E m 1 2 5 → W m 471 2 5 → ¬ W m 471 1 2 → ¬ W m 471 1 5 → False :=
  fun a0 a1 a2 a3 => G5 471 1 2 5 lt25 lt59 a0 a1 a2 a3

theorem c819 : E m 2 4 5 → W m 471 3 4 → ¬ W m 471 2 5 → False :=
  fun a0 a1 a2 => G1 471 2 4 5 lt45 lt59 a0 a1 a2

theorem c820 : ¬ W m 471 2 2 → W m 471 3 2 → ¬ E m 2 0 2 → ¬ E m 2 1 2 → False :=
  fun a0 a1 a2 a3 => b11 (t := 2) (rises (r := 471) (i := 2) (b := 0) (by decide) (by decide) a0 a1) a2 a3

theorem c821 : E m 3 2 3 → ¬ W m 471 3 2 → False :=
  fun a0 a1 => G0 471 3 2 3 lt23 lt39 a0 (f67 h) a1

theorem c822 : E m 3 3 4 → ¬ W m 471 3 4 → False :=
  fun a0 a1 => G1 471 3 3 4 lt34 lt49 a0 (f68 h) a1

theorem c823 : E m 0 0 1 → ¬ W m 257 1 1 → False :=
  fun a0 a1 => G3 257 0 0 1 lt01 lt19 a0 a1 rfl

theorem c824 : E m 0 0 3 → ¬ W m 257 1 3 → False :=
  fun a0 a1 => G3 257 0 0 3 lt03 lt39 a0 a1 rfl

theorem c825 : E m 1 1 3 → ¬ W m 257 2 3 → W m 257 1 1 → False :=
  fun a0 a1 a2 => G3 257 1 1 3 lt13 lt39 a0 a1 a2

theorem c826 : E m 1 2 3 → ¬ W m 257 2 3 → W m 257 1 3 → False :=
  fun a0 a1 a2 => G4 257 1 2 3 lt23 lt39 a0 a1 a2

theorem c827 : E m 2 3 5 → ¬ W m 257 3 5 → W m 257 2 3 → False :=
  fun a0 a1 a2 => G3 257 2 3 5 lt35 lt59 a0 a1 a2

theorem c828 : E m 3 5 6 → W m 257 3 5 → False :=
  fun a0 a1 => G3 257 3 5 6 lt56 lt69 a0 (f69 h) a1

theorem c829 : E m 0 0 1 → ¬ W m 485 1 1 → False :=
  fun a0 a1 => G3 485 0 0 1 lt01 lt19 a0 a1 rfl

theorem c830 : E m 0 0 2 → ¬ W m 485 1 0 → False :=
  fun a0 a1 => G2 485 0 0 2 lt02 lt29 a0 a1 rfl rfl

theorem c831 : E m 0 0 2 → ¬ W m 485 1 2 → False :=
  fun a0 a1 => G3 485 0 0 2 lt02 lt29 a0 a1 rfl

theorem c832 : E m 0 0 3 → ¬ W m 485 1 3 → False :=
  fun a0 a1 => G3 485 0 0 3 lt03 lt39 a0 a1 rfl

theorem c833 : E m 0 2 3 → ¬ W m 485 1 3 → False :=
  fun a0 a1 => G3 485 0 2 3 lt23 lt39 a0 a1 rfl

theorem c834 : ¬ W m 485 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 0) (drops (r := 485) (i := 0) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c835 : ¬ W m 485 1 2 → ¬ E m 0 2 3 → ¬ E m 0 2 4 → False :=
  fun a0 a1 a2 => b9 (t := 0) (drops (r := 485) (i := 2) (b := 4) (by decide) (by decide) rfl a0) a1 a2

theorem c836 : E m 1 0 1 → ¬ W m 485 2 1 → W m 485 1 0 → False :=
  fun a0 a1 a2 => G3 485 1 0 1 lt01 lt19 a0 a1 a2

theorem c837 : E m 1 0 2 → ¬ W m 485 2 0 → W m 485 1 0 → W m 485 1 2 → False :=
  fun a0 a1 a2 a3 => G2 485 1 0 2 lt02 lt29 a0 a1 a2 a3

theorem c838 : E m 1 0 3 → ¬ W m 485 2 0 → W m 485 1 0 → W m 485 1 3 → False :=
  fun a0 a1 a2 a3 => G2 485 1 0 3 lt03 lt39 a0 a1 a2 a3

theorem c839 : E m 1 0 3 → ¬ W m 485 2 3 → W m 485 1 0 → False :=
  fun a0 a1 a2 => G3 485 1 0 3 lt03 lt39 a0 a1 a2

theorem c840 : E m 1 1 2 → ¬ W m 485 2 2 → W m 485 1 1 → False :=
  fun a0 a1 a2 => G3 485 1 1 2 lt12 lt29 a0 a1 a2

theorem c841 : W m 485 1 0 → ¬ W m 485 2 0 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → ¬ E m 1 0 3 → ¬ E m 1 0 4 → False :=
  fun a0 a1 a2 a3 a4 a5 => b10 (t := 1) (drops (r := 485) (i := 0) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c842 : W m 485 1 1 → ¬ W m 485 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b12 (t := 1) (drops (r := 485) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c843 : W m 485 1 2 → ¬ W m 485 2 2 → ¬ E m 1 2 3 → ¬ E m 1 2 4 → False :=
  fun a0 a1 a2 a3 => b9 (t := 1) (drops (r := 485) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c844 : W m 485 1 3 → ¬ W m 485 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b36 (t := 1) (drops (r := 485) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c845 : E m 2 0 1 → ¬ W m 485 3 1 → W m 485 2 0 → False :=
  fun a0 a1 a2 => G3 485 2 0 1 lt01 lt19 a0 a1 a2

theorem c846 : E m 2 0 2 → ¬ W m 485 3 2 → W m 485 2 0 → False :=
  fun a0 a1 a2 => G3 485 2 0 2 lt02 lt29 a0 a1 a2

theorem c847 : E m 2 0 2 → ¬ W m 485 3 2 → W m 485 2 2 → False :=
  fun a0 a1 a2 => G4 485 2 0 2 lt02 lt29 a0 a1 a2

theorem c848 : E m 2 1 3 → ¬ W m 485 3 1 → W m 485 2 1 → W m 485 2 3 → False :=
  fun a0 a1 a2 a3 => G2 485 2 1 3 lt13 lt39 a0 a1 a2 a3

theorem c849 : E m 2 2 3 → ¬ W m 485 3 2 → W m 485 2 2 → W m 485 2 3 → False :=
  fun a0 a1 a2 a3 => G2 485 2 2 3 lt23 lt39 a0 a1 a2 a3

theorem c850 : W m 485 2 1 → ¬ W m 485 3 1 → ¬ E m 2 1 2 → ¬ E m 2 1 3 → ¬ E m 2 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b12 (t := 2) (drops (r := 485) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c851 : E m 3 1 2 → W m 485 3 1 → False :=
  fun a0 a1 => G3 485 3 1 2 lt12 lt29 a0 (f70 h) a1

theorem c852 : E m 3 1 2 → W m 485 3 2 → False :=
  fun a0 a1 => G4 485 3 1 2 lt12 lt29 a0 (f70 h) a1

theorem c853 : W m 485 3 2 → ¬ E m 3 2 3 → ¬ E m 3 2 4 → False :=
  fun a0 a1 a2 => b9 (t := 3) (drops (r := 485) (i := 2) (b := 4) (by decide) (by decide) a0 (f70 h)) a1 a2

theorem c854 : E m 0 0 1 → W m 481 1 0 → False :=
  fun a0 a1 => G1 481 0 0 1 lt01 lt19 a0 a1 bitZero

theorem c855 : E m 0 0 1 → ¬ W m 481 1 1 → False :=
  fun a0 a1 => G3 481 0 0 1 lt01 lt19 a0 a1 rfl

theorem c856 : E m 0 0 2 → ¬ W m 481 1 2 → False :=
  fun a0 a1 => G3 481 0 0 2 lt02 lt29 a0 a1 rfl

theorem c857 : E m 0 0 3 → W m 481 1 0 → False :=
  fun a0 a1 => G1 481 0 0 3 lt03 lt39 a0 a1 bitZero

theorem c858 : E m 0 0 3 → ¬ W m 481 1 3 → False :=
  fun a0 a1 => G3 481 0 0 3 lt03 lt39 a0 a1 rfl

theorem c859 : E m 0 0 4 → W m 481 1 0 → False :=
  fun a0 a1 => G1 481 0 0 4 lt04 lt49 a0 a1 bitZero

theorem c860 : E m 0 1 2 → W m 481 1 2 → False :=
  fun a0 a1 => G5 481 0 1 2 lt12 lt29 a0 a1 bitZero bitZero

theorem c861 : ¬ W m 481 1 0 → ¬ E m 0 0 1 → ¬ E m 0 0 2 → ¬ E m 0 0 3 → ¬ E m 0 0 4 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 0) (drops (r := 481) (i := 0) (b := 4) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c862 : W m 481 1 2 → ¬ E m 0 0 2 → ¬ E m 0 1 2 → False :=
  fun a0 a1 a2 => b11 (t := 0) (rises (r := 481) (i := 2) (b := 0) (by decide) (by decide) bitZero a0) a1 a2

theorem c863 : E m 1 0 2 → ¬ W m 481 2 2 → W m 481 1 0 → False :=
  fun a0 a1 a2 => G3 481 1 0 2 lt02 lt29 a0 a1 a2

theorem c864 : E m 1 0 2 → W m 481 2 2 → ¬ W m 481 1 0 → ¬ W m 481 1 2 → False :=
  fun a0 a1 a2 a3 => G5 481 1 0 2 lt02 lt29 a0 a1 a2 a3

theorem c865 : E m 1 0 3 → ¬ W m 481 2 3 → W m 481 1 0 → False :=
  fun a0 a1 a2 => G3 481 1 0 3 lt03 lt39 a0 a1 a2

theorem c866 : E m 1 1 2 → ¬ W m 481 2 2 → W m 481 1 1 → False :=
  fun a0 a1 a2 => G3 481 1 1 2 lt12 lt29 a0 a1 a2

theorem c867 : E m 1 1 3 → ¬ W m 481 2 3 → W m 481 1 1 → False :=
  fun a0 a1 a2 => G3 481 1 1 3 lt13 lt39 a0 a1 a2

theorem c868 : E m 1 1 3 → ¬ W m 481 2 3 → W m 481 1 3 → False :=
  fun a0 a1 a2 => G4 481 1 1 3 lt13 lt39 a0 a1 a2

theorem c869 : E m 1 2 3 → ¬ W m 481 2 3 → W m 481 1 2 → False :=
  fun a0 a1 a2 => G3 481 1 2 3 lt23 lt39 a0 a1 a2

theorem c870 : E m 1 2 3 → ¬ W m 481 2 3 → W m 481 1 3 → False :=
  fun a0 a1 a2 => G4 481 1 2 3 lt23 lt39 a0 a1 a2

theorem c871 : W m 481 1 1 → ¬ W m 481 2 1 → ¬ E m 1 1 2 → ¬ E m 1 1 3 → ¬ E m 1 1 4 → False :=
  fun a0 a1 a2 a3 a4 => b12 (t := 1) (drops (r := 481) (i := 1) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c872 : W m 481 1 3 → ¬ W m 481 2 3 → ¬ E m 1 3 4 → False :=
  fun a0 a1 a2 => b36 (t := 1) (drops (r := 481) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c873 : E m 2 1 2 → ¬ W m 481 3 2 → W m 481 2 1 → False :=
  fun a0 a1 a2 => G3 481 2 1 2 lt12 lt29 a0 a1 a2

theorem c874 : E m 2 2 3 → ¬ W m 481 3 3 → W m 481 2 2 → False :=
  fun a0 a1 a2 => G3 481 2 2 3 lt23 lt39 a0 a1 a2

theorem c875 : E m 2 2 3 → ¬ W m 481 3 3 → W m 481 2 3 → False :=
  fun a0 a1 a2 => G4 481 2 2 3 lt23 lt39 a0 a1 a2

theorem c876 : W m 481 2 2 → ¬ W m 481 3 2 → ¬ E m 2 2 3 → ¬ E m 2 2 4 → False :=
  fun a0 a1 a2 a3 => b9 (t := 2) (drops (r := 481) (i := 2) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c877 : W m 481 2 3 → ¬ W m 481 3 3 → ¬ E m 2 3 4 → False :=
  fun a0 a1 a2 => b36 (t := 2) (drops (r := 481) (i := 3) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c878 : E m 3 2 3 → W m 481 3 2 → False :=
  fun a0 a1 => G3 481 3 2 3 lt23 lt39 a0 (f71 h) a1

theorem c879 : E m 3 2 3 → W m 481 3 3 → False :=
  fun a0 a1 => G4 481 3 2 3 lt23 lt39 a0 (f71 h) a1

theorem c880 : W m 481 3 3 → ¬ E m 3 3 4 → False :=
  fun a0 a1 => b36 (t := 3) (drops (r := 481) (i := 3) (b := 4) (by decide) (by decide) a0 (f71 h)) a1

theorem c881 : E m 1 2 3 → ¬ W m 509 2 0 → ¬ W m 497 2 1 → ¬ W m 481 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c57 h · a0)
    have u1 := (c67 h · a0)
    have u2 := (c869 h a0 a3 ·)
    have u3 := (c870 h a0 a3 ·)
    have u4 := (c585 h · a2 u0 u1)
    have u5 := (c856 h · u2)
    have u6 := (c858 h · u3)
    have u7 := (c569 h · u4)
    have u8 := yes (c538 h · u7)
    have u9 := yes (c574 h · u7 u5 u6)
    have u10 := yes (c541 h u8 a1 ·)
    exact c577 h u10 a2 u9

theorem c882 : E m 0 0 2 → ¬ W m 501 2 0 → ¬ W m 487 2 0 → ¬ E m 1 0 1 → W m 502 2 3 → ¬ E m 0 2 3 → ¬ E m 1 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c165 h a0 ·)
    have u1 := yes (c166 h a0 ·)
    have u2 := yes (c692 h a0 ·)
    have u3 := (c175 h · a2 u0 u1)
    have u4 := yes (c710 h u2 a1 a3 u3 ·)
    have u5 := (c64 h u4 ·)
    have u6 := (c178 h u4 a2 u0 ·)
    have u7 := yes (c806 h · a4 u5 a6)
    have u8 := (c169 h · u6)
    exact c803 h u7 u8 a5

theorem c883 : E m 0 0 1 → E m 1 1 2 → ¬ W m 497 3 2 → ¬ W m 481 3 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c569 h a0 ·)
    have u1 := yes (c855 h a0 ·)
    have u2 := yes (c582 h a1 · u0)
    have u3 := yes (c866 h a1 · u1)
    have u4 := yes (c595 h u2 a2 ·)
    exact c874 h u4 a3 u3

theorem c884 : E m 2 3 4 → W m 385 2 3 → W m 449 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c371 h a0 · a2)
    have u1 := yes (c487 h a0 · a1)
    have u2 := yes (c375 h u0 ·)
    exact c490 h u2 u1

theorem c885 : E m 1 2 3 → E m 0 0 2 → False :=
  by
    intro a0 a1
    have u0 := (c17 h a1 ·)
    have u1 := (c16 h a1 ·)
    have u2 := (c15 h a1 ·)
    have u3 := (c14 h a1 ·)
    have u4 := (c18 h a1 ·)
    have u5 := yes (c161 h · u3 u2 u1 u0 u4)
    have u6 := yes (c635 h · u3 u2)
    have u7 := yes (c478 h a1 ·)
    have u8 := yes (c357 h a1 ·)
    have u9 := yes (c364 h a0 · u8)
    have u10 := yes (c483 h a0 · u7)
    have u11 := yes (c639 h a0 · u6)
    have u12 := yes (c162 h a0 · u5)
    have u13 := (c884 h · u10 u9)
    have u14 := yes (c647 h u11 · u13)
    have u15 := yes (c652 h u14 ·)
    have u16 := (c374 h u15 ·)
    have u17 := yes (c372 h u9 u16 u13 ·)
    have u18 := yes (c163 h u17 · u12)
    have u19 := yes (c488 h u17 · u10)
    have u20 := (c164 h · u18)
    exact c491 h u19 u20

theorem c886 : E m 0 1 4 → W m 502 2 3 → W m 487 2 3 → E m 0 0 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c885 h · a3)
    have u1 := (c14 h a3 ·)
    have u2 := (c2 h a3 ·)
    have u3 := (c11 h · a0)
    have u4 := (c170 h a0 ·)
    have u5 := (c803 h · u3 u1)
    have u6 := (c173 h · u2 u3 u1)
    have u7 := (c180 h · a2 u4 u6)
    exact c806 h u5 a1 u7 u0

theorem c887 : ¬ E m 1 1 3 → ¬ E m 0 1 4 → W m 502 2 3 → W m 501 2 3 → W m 487 2 2 → E m 2 2 3 → E m 0 0 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c885 h · a6)
    have u1 := (c14 h a6 ·)
    have u2 := (c15 h a6 ·)
    have u3 := yes (c635 h · u1 u2)
    have u4 := yes (c318 h a6 ·)
    have u5 := (c3 h a6 ·)
    have u6 := yes (c806 h · a2 a0 u0)
    have u7 := yes (c803 h u6 · u1)
    have u8 := (c30 h u7 ·)
    have u9 := (c695 h u7 ·)
    have u10 := (c174 h · u5 a1 u2 u8)
    have u11 := yes (c715 h u9 a3 · a0 u0)
    have u12 := (c181 h · a4 u10)
    have u13 := yes (c322 h u11 · u4)
    have u14 := yes (c641 h u3 · u0 u12)
    have u15 := yes (c327 h a5 · u13)
    have u16 := yes (c644 h a5 · u14)
    have u17 := (c328 h · u15)
    exact c652 h u16 u17

theorem c888 : W m 501 1 3 → E m 0 0 2 → False :=
  by
    intro a0 a1
    have u0 := (c14 h a1 ·)
    have u1 := (c2 h a1 ·)
    have u2 := (c695 h · a0)
    exact c701 h a0 u1 u2 u0

theorem c889 : E m 1 1 3 → W m 501 3 2 → ¬ W m 509 3 0 → E m 0 0 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c888 h · a3)
    have u1 := (c14 h a3 ·)
    have u2 := yes (c385 h · u1)
    have u3 := (c885 h · a3)
    have u4 := yes (c386 h u2 · u3)
    have u5 := (c0 h · a3)
    have u6 := (c699 h · u5)
    have u7 := yes (c538 h · u5)
    have u8 := (c47 h · a0)
    have u9 := (c709 h a0 · u6 u0)
    have u10 := yes (c541 h u7 · u8)
    have u11 := (c723 h · a1 u9)
    have u12 := yes (c543 h u10 a2 ·)
    have u13 := yes (c387 h u4 · u11)
    have u14 := (c79 h u12 ·)
    have u15 := (c81 h u12 ·)
    have u16 := yes (c388 h u13 ·)
    have u17 := (c729 h u9 · u14 u15 u11)
    exact c734 h u16 u17

theorem c890 : ¬ E m 1 0 1 → W m 501 3 3 → ¬ E m 2 2 3 → ¬ W m 501 2 3 → ¬ W m 509 3 0 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c699 h · a5)
    have u1 := yes (c538 h · a5)
    have u2 := yes (c541 h u1 · a0)
    have u3 := (c712 h u0 · a0)
    have u4 := yes (c543 h u2 a4 ·)
    have u5 := (c722 h · a1 u3 a3)
    have u6 := (c79 h u4 ·)
    exact c729 h a3 a1 u6 u5 a2

theorem c891 : ¬ W m 501 2 3 → W m 501 3 2 → ¬ W m 509 3 0 → E m 0 0 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c14 h a3 ·)
    have u1 := yes (c385 h · u0)
    have u2 := (c885 h · a3)
    have u3 := yes (c386 h u1 · u2)
    have u4 := (c0 h · a3)
    have u5 := (c699 h · u4)
    have u6 := yes (c212 h a3 ·)
    have u7 := (c723 h · a1 a0)
    have u8 := yes (c387 h u3 · u7)
    have u9 := yes (c388 h u8 ·)
    have u10 := (c246 h u9 ·)
    have u11 := yes (c734 h u9 ·)
    have u12 := yes (c890 h · u11 u7 a0 a2 u4)
    have u13 := (c702 h u12 · u5)
    have u14 := yes (c225 h u12 · u6)
    have u15 := (c720 h · u11 u13 a0)
    have u16 := (c239 h · u10 u14)
    exact c729 h a0 u11 u15 u16 u7

theorem c892 : ¬ E m 2 2 3 → W m 487 2 2 → E m 2 0 1 → ¬ W m 501 2 0 → W m 487 2 3 → ¬ E m 1 0 1 → ¬ E m 1 1 3 → ¬ E m 3 1 2 → E m 0 0 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c81 h a2 ·)
    have u1 := (c14 h a8 ·)
    have u2 := yes (c385 h · u1)
    have u3 := (c885 h · a8)
    have u4 := yes (c386 h u2 · u3)
    have u5 := (c15 h a8 ·)
    have u6 := yes (c635 h · u1 u5)
    have u7 := (c3 h a8 ·)
    have u8 := yes (c387 h u4 · a0)
    have u9 := yes (c388 h u8 ·)
    have u10 := (c127 h · u9)
    have u11 := (c649 h u9 ·)
    have u12 := yes (c811 h u9 ·)
    have u13 := yes (c809 h · u12 u0 a0)
    have u14 := (c886 h · u13 a4 a8)
    have u15 := yes (c806 h · u13 a6 u3)
    have u16 := yes (c882 h a8 a3 · a5 u13 u1 u3)
    have u17 := yes (c803 h u15 · u1)
    have u18 := yes (c185 h a2 · u16)
    have u19 := (c30 h u17 ·)
    have u20 := yes (c196 h u18 a7 u10 ·)
    have u21 := (c174 h · u7 u14 u5 u19)
    have u22 := (c194 h u20 u18 ·)
    have u23 := (c181 h · a1 u21)
    have u24 := (c189 h · u22 a1)
    have u25 := yes (c641 h u6 · u3 u23)
    exact c645 h u25 u11 a0 u24

theorem c893 : ¬ E m 3 0 2 → ¬ E m 3 1 2 → ¬ W m 509 3 0 → E m 0 0 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c812 h · a1)
    have u1 := (c888 h · a3)
    have u2 := (c885 h · a3)
    have u3 := (c0 h · a3)
    have u4 := yes (c538 h · u3)
    have u5 := yes (c165 h a3 ·)
    have u6 := yes (c197 h · a0 a1)
    have u7 := yes (c736 h · a0 a1)
    have u8 := (c889 h · u7 a2 a3)
    have u9 := yes (c891 h · u7 a2 a3)
    have u10 := yes (c715 h u1 u9 · u8 u2)
    have u11 := (c44 h · u10)
    have u12 := yes (c179 h u10 · u5)
    have u13 := (c706 h u10 · u1)
    have u14 := yes (c541 h u4 · u11)
    have u15 := yes (c543 h u14 a2 ·)
    have u16 := (c78 h u15 ·)
    have u17 := (c80 h u15 ·)
    have u18 := yes (c191 h · u6 u16 u17)
    have u19 := yes (c892 h · u18 u15 u13 u12 u11 u8 a1 a3)
    have u20 := yes (c807 h u19 u0 ·)
    have u21 := (c886 h · u20 u12 a3)
    exact c887 h u8 u21 u20 u9 u18 u19 a3

theorem c894 : W m 501 3 2 → ¬ E m 3 1 2 → ¬ W m 509 3 0 → E m 0 0 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c812 h · a1)
    have u1 := yes (c570 h a3 ·)
    have u2 := (c885 h · a3)
    have u3 := yes (c587 h u1 · u2)
    have u4 := yes (c893 h · a1 a2 a3)
    have u5 := (c597 h u4 ·)
    have u6 := yes (c595 h u3 u5 ·)
    have u7 := yes (c807 h u6 u0 ·)
    have u8 := (c593 h · u5 u3)
    have u9 := (c591 h · u5 u3)
    have u10 := (c888 h · a3)
    have u11 := (c0 h · a3)
    have u12 := yes (c538 h · u11)
    have u13 := (c14 h a3 ·)
    have u14 := (c889 h · a0 a2 a3)
    have u15 := yes (c891 h · a0 a2 a3)
    have u16 := yes (c806 h · u7 u14 u2)
    have u17 := yes (c715 h u10 u15 · u14 u2)
    have u18 := yes (c803 h u16 · u13)
    have u19 := (c44 h · u17)
    have u20 := (c11 h u18 ·)
    have u21 := (c168 h u18 ·)
    have u22 := yes (c541 h u12 · u19)
    have u23 := (c887 h u14 u20 u7 u15 · u6 a3)
    have u24 := (c182 h u21 · u19)
    have u25 := yes (c543 h u22 a2 ·)
    have u26 := (c191 h u23 · u9 u8)
    have u27 := (c184 h u25 · u24)
    exact c193 h u4 u27 u26

theorem c895 : W m 501 3 0 → ¬ W m 509 3 0 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2
    have u0 := (c699 h · a2)
    have u1 := yes (c538 h · a2)
    have u2 := yes (c727 h · a0)
    have u3 := (c702 h · u2 u0)
    have u4 := yes (c541 h u1 · u3)
    have u5 := (c712 h u0 · u3)
    have u6 := yes (c543 h u4 a1 ·)
    exact c716 h u6 a0 u5

theorem c896 : ¬ E m 1 0 1 → ¬ W m 501 3 2 → ¬ W m 509 3 0 → E m 0 0 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c0 h · a3)
    have u1 := (c895 h · a2 u0)
    have u2 := (c731 h · u1 a1)
    have u3 := yes (c736 h a1 u2 ·)
    have u4 := (c851 h u3 ·)
    have u5 := (c422 h u3 ·)
    have u6 := (c398 h u3 ·)
    have u7 := (c243 h u3 ·)
    have u8 := yes (c692 h a3 ·)
    have u9 := yes (c693 h a3 ·)
    have u10 := (c885 h · a3)
    have u11 := yes (c713 h u9 · u10)
    have u12 := yes (c728 h u11 a1 ·)
    have u13 := (c724 h u12 a1 u11 ·)
    have u14 := (c708 h · u13 u8)
    have u15 := yes (c538 h · u0)
    have u16 := yes (c830 h a3 ·)
    have u17 := yes (c415 h a3 ·)
    have u18 := yes (c389 h a3 ·)
    have u19 := yes (c213 h a3 ·)
    have u20 := yes (c212 h a3 ·)
    have u21 := yes (c541 h u15 · a0)
    have u22 := yes (c543 h u21 a2 ·)
    have u23 := (c234 h u22 u7 ·)
    have u24 := (c397 h u22 u6 ·)
    have u25 := (c421 h u22 u5 ·)
    have u26 := (c845 h u22 u4 ·)
    have u27 := (c226 h · u23 u20 u19)
    have u28 := yes (c841 h u16 u26 a0 u27 u14 ·)
    have u29 := (c396 h u28 u24 u18 ·)
    have u30 := (c420 h u28 u25 u17 ·)
    have u31 := (c393 h · u29)
    exact c418 h u30 u31

theorem c897 : ¬ W m 501 3 2 → ¬ W m 509 3 0 → E m 0 0 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c0 h · a2)
    have u1 := (c895 h · a1 u0)
    have u2 := yes (c693 h a2 ·)
    have u3 := (c885 h · a2)
    have u4 := yes (c713 h u2 · u3)
    have u5 := yes (c830 h a2 ·)
    have u6 := yes (c692 h a2 ·)
    have u7 := yes (c549 h a2 ·)
    have u8 := yes (c318 h a2 ·)
    have u9 := yes (c213 h a2 ·)
    have u10 := yes (c212 h a2 ·)
    have u11 := (c15 h a2 ·)
    have u12 := (c14 h a2 ·)
    have u13 := (c2 h a2 ·)
    have u14 := (c721 h · a0 u4)
    have u15 := yes (c728 h u4 a0 ·)
    have u16 := (c731 h · u1 a0)
    have u17 := (c104 h · u15)
    have u18 := (c724 h u15 a0 u4 ·)
    have u19 := yes (c736 h a0 u16 ·)
    have u20 := (c708 h · u18 u6)
    have u21 := (c119 h u19 ·)
    have u22 := (c121 h u19 ·)
    have u23 := (c243 h u19 ·)
    have u24 := yes (c315 h u19 ·)
    have u25 := (c560 h u19 ·)
    have u26 := (c851 h u19 ·)
    have u27 := yes (c313 h u15 u24 ·)
    have u28 := yes (c896 h · a0 a1 a2)
    have u29 := (c47 h u28 ·)
    have u30 := (c48 h u28 ·)
    have u31 := yes (c836 h u28 · u5)
    have u32 := yes (c552 h u28 · u7)
    have u33 := yes (c225 h u28 · u10)
    have u34 := yes (c320 h u28 · u8)
    have u35 := yes (c311 h · u27 u20 u29 u3)
    have u36 := yes (c850 h u31 u26 u14 u17 ·)
    have u37 := yes (c308 h u35 u13 · u12)
    have u38 := (c241 h u36 u23 u33 ·)
    have u39 := yes (c326 h u36 · u34)
    have u40 := (c557 h u36 u25 u32 ·)
    have u41 := (c11 h u37 ·)
    have u42 := (c30 h u37 ·)
    have u43 := (c133 h u37 ·)
    have u44 := yes (c550 h u37 ·)
    have u45 := (c231 h · u38 u9)
    have u46 := (c329 h · u39)
    have u47 := (c555 h · u40 u44)
    have u48 := (c139 h · u41 u11 u42)
    have u49 := (c143 h u43 ·)
    have u50 := yes (c151 h · u21 u22 u46)
    have u51 := (c145 h u48 · u30 u45 u47)
    exact c147 h u36 u50 u49 u51

theorem c898 : ¬ W m 509 3 0 → E m 0 0 2 → False :=
  by
    intro a0 a1
    have u0 := (c888 h · a1)
    have u1 := yes (c570 h a1 ·)
    have u2 := (c885 h · a1)
    have u3 := yes (c587 h u1 · u2)
    have u4 := (c18 h a1 ·)
    have u5 := (c17 h a1 ·)
    have u6 := (c16 h a1 ·)
    have u7 := (c15 h a1 ·)
    have u8 := (c14 h a1 ·)
    have u9 := (c19 h a1 ·)
    have u10 := yes (c154 h · u8 u7 u6 u5 u4 u9)
    have u11 := yes (c831 h a1 ·)
    have u12 := yes (c830 h a1 ·)
    have u13 := yes (c357 h a1 ·)
    have u14 := yes (c337 h a1 ·)
    have u15 := yes (c318 h a1 ·)
    have u16 := yes (c897 h · a0 a1)
    have u17 := (c889 h · u16 a0 a1)
    have u18 := yes (c891 h · u16 a0 a1)
    have u19 := yes (c894 h u16 · a0 a1)
    have u20 := yes (c715 h u0 u18 · u17 u2)
    have u21 := (c599 h u19 ·)
    have u22 := (c852 h u19 ·)
    have u23 := yes (c322 h u20 · u15)
    have u24 := yes (c346 h u20 · u14)
    have u25 := yes (c839 h u20 · u12)
    have u26 := yes (c595 h u3 u21 ·)
    have u27 := yes (c327 h u26 · u23)
    have u28 := yes (c351 h u26 · u24)
    have u29 := (c849 h u26 u22 · u25)
    have u30 := (c328 h · u27)
    have u31 := yes (c355 h u28 u30 ·)
    have u32 := yes (c843 h u11 u29 u2 ·)
    have u33 := (c131 h u31 ·)
    have u34 := (c160 h u31 ·)
    have u35 := yes (c155 h u32 · u10)
    have u36 := yes (c366 h u32 · u13)
    have u37 := (c375 h · u33)
    have u38 := (c158 h · u34 u35)
    exact c373 h u36 u37 u38

theorem c899 : E m 2 2 3 → E m 1 0 3 → E m 0 0 2 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c692 h a2 ·)
    have u1 := yes (c708 h a1 · u0)
    have u2 := yes (c165 h a2 ·)
    have u3 := yes (c179 h a1 · u2)
    have u4 := (c64 h a1 ·)
    have u5 := yes (c898 h · a2)
    have u6 := yes (c546 h u5 ·)
    have u7 := (c116 h u6 ·)
    have u8 := (c117 h u6 ·)
    have u9 := yes (c197 h · u7 u8)
    have u10 := yes (c812 h · u8)
    have u11 := yes (c807 h a0 u10 ·)
    have u12 := yes (c188 h a0 u9 ·)
    have u13 := (c886 h · u11 u3 a2)
    exact c887 h u4 u13 u11 u1 u12 a0 a2

theorem c900 : W m 487 2 2 → E m 1 0 3 → E m 0 0 2 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c165 h a2 ·)
    have u1 := yes (c179 h a1 · u0)
    have u2 := (c899 h · a1 a2)
    have u3 := yes (c212 h a2 ·)
    have u4 := yes (c229 h a1 · u3)
    have u5 := (c14 h a2 ·)
    have u6 := yes (c385 h · u5)
    have u7 := (c885 h · a2)
    have u8 := yes (c386 h u6 · u7)
    have u9 := yes (c387 h u8 · u2)
    have u10 := yes (c388 h u9 ·)
    have u11 := (c246 h u10 ·)
    have u12 := (c240 h · u11 u4)
    have u13 := yes (c811 h u10 ·)
    have u14 := yes (c809 h · u13 u12 u2)
    have u15 := (c886 h · u14 u1 a2)
    have u16 := (c3 h a2 ·)
    have u17 := (c15 h a2 ·)
    have u18 := (c64 h a1 ·)
    have u19 := yes (c806 h · u14 u18 u7)
    have u20 := yes (c803 h u19 · u5)
    have u21 := (c30 h u20 ·)
    have u22 := (c174 h · u16 u15 u17 u21)
    have u23 := (c888 h · a2)
    have u24 := (c706 h a1 · u23)
    have u25 := (c0 h · a2)
    have u26 := (c539 h · u25)
    have u27 := yes (c898 h · a2)
    have u28 := yes (c544 h · u27)
    have u29 := (c540 h · u28 u26)
    have u30 := yes (c882 h a2 u24 · u29 u14 u5 u7)
    have u31 := (c236 h · u11 u4)
    have u32 := (c649 h u10 ·)
    have u33 := yes (c546 h u27 ·)
    have u34 := (c545 h u33 u27 ·)
    have u35 := (c542 h · u34 u28)
    have u36 := (c192 h u33 ·)
    have u37 := yes (c635 h · u5 u17)
    have u38 := (c186 h · u36 u30 a0)
    have u39 := (c181 h · a0 u22)
    have u40 := yes (c190 h u30 u36 u35 u38 u31 ·)
    have u41 := yes (c641 h u37 · u7 u39)
    have u42 := (c112 h u40 ·)
    exact c645 h u41 u32 u2 u42

theorem c901 : E m 1 0 3 → E m 0 0 2 → False :=
  by
    intro a0 a1
    have u0 := yes (c898 h · a1)
    have u1 := yes (c546 h u0 ·)
    have u2 := (c116 h u1 ·)
    have u3 := (c117 h u1 ·)
    have u4 := yes (c197 h · u2 u3)
    have u5 := yes (c280 h · u3)
    have u6 := (c475 h u1 ·)
    have u7 := (c0 h · a1)
    have u8 := (c539 h · u7)
    have u9 := yes (c544 h · u0)
    have u10 := (c540 h · u9 u8)
    have u11 := (c14 h a1 ·)
    have u12 := yes (c385 h · u11)
    have u13 := (c885 h · a1)
    have u14 := yes (c386 h u12 · u13)
    have u15 := yes (c462 h a1 ·)
    have u16 := yes (c461 h a1 ·)
    have u17 := yes (c212 h a1 ·)
    have u18 := yes (c166 h a1 ·)
    have u19 := (c64 h a0 ·)
    have u20 := yes (c229 h a0 · u17)
    have u21 := (c899 h · a0 a1)
    have u22 := yes (c387 h u14 · u21)
    have u23 := yes (c388 h u22 ·)
    have u24 := (c246 h u23 ·)
    have u25 := yes (c811 h u23 ·)
    have u26 := (c240 h · u24 u20)
    have u27 := yes (c809 h · u25 u26 u21)
    have u28 := yes (c806 h · u27 u19 u13)
    have u29 := yes (c803 h u28 · u11)
    have u30 := (c168 h u29 ·)
    have u31 := yes (c463 h u29 ·)
    have u32 := (c182 h u30 · u10)
    have u33 := yes (c469 h a0 · u16 u31)
    have u34 := (c900 h · a0 a1)
    have u35 := yes (c183 h u18 u34 u13 ·)
    have u36 := (c187 h · u4 u32 u34)
    have u37 := yes (c275 h · u5 u36)
    have u38 := yes (c191 h u34 u4 · u36)
    have u39 := yes (c270 h u35 u37 ·)
    have u40 := (c473 h u38 u6 u33 ·)
    have u41 := (c266 h · u39)
    have u42 := (c471 h u35 u40 u15 ·)
    have u43 := (c464 h · u42)
    have u44 := (c465 h · u42)
    exact c468 h u42 u43 u44 u41

theorem c902 : ¬ W m 487 2 2 → E m 3 2 3 → E m 0 0 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c258 h a1 ·)
    have u1 := (c245 h a1 ·)
    have u2 := (c901 h · a2)
    have u3 := yes (c898 h · a2)
    have u4 := yes (c546 h u3 ·)
    have u5 := (c116 h u4 ·)
    have u6 := (c117 h u4 ·)
    have u7 := yes (c612 h · u5 u6)
    have u8 := yes (c476 h · u5 u6)
    have u9 := yes (c197 h · u5 u6)
    have u10 := (c0 h · a2)
    have u11 := (c603 h · u10)
    have u12 := (c539 h · u10)
    have u13 := yes (c544 h · u3)
    have u14 := (c540 h · u13 u12)
    have u15 := (c608 h u11 · u14)
    have u16 := (c467 h · u10)
    have u17 := (c472 h u16 · u14)
    have u18 := (c730 h u4 ·)
    have u19 := yes (c693 h a2 ·)
    have u20 := (c885 h · a2)
    have u21 := yes (c713 h u19 · u20)
    have u22 := (c17 h a2 ·)
    have u23 := (c16 h a2 ·)
    have u24 := (c15 h a2 ·)
    have u25 := (c14 h a2 ·)
    have u26 := (c18 h a2 ·)
    have u27 := yes (c250 h · u25 u24 u23 u22 u26)
    have u28 := yes (c692 h a2 ·)
    have u29 := yes (c213 h a2 ·)
    have u30 := yes (c166 h a2 ·)
    have u31 := yes (c165 h a2 ·)
    have u32 := (c176 h · a0 u31)
    have u33 := yes (c183 h u30 a0 u20 ·)
    have u34 := yes (c710 h u28 · u14 u32 u2)
    have u35 := (c718 h · u18 u34 u21)
    have u36 := yes (c191 h a0 u9 u35 ·)
    have u37 := yes (c474 h u36 u8 u17 ·)
    have u38 := yes (c609 h u36 u7 u15 ·)
    have u39 := (c238 h u36 u1 ·)
    have u40 := (c255 h u36 u0 ·)
    have u41 := yes (c470 h u33 u37 ·)
    have u42 := yes (c605 h u33 u38 ·)
    have u43 := (c230 h u33 u39 u29 ·)
    have u44 := (c254 h u33 u40 u27 ·)
    have u45 := (c466 h · u41)
    have u46 := (c602 h · u42)
    have u47 := (c222 h · u43)
    exact c251 h u44 u46 u47 u45

theorem c903 : E m 1 2 4 → ¬ E m 2 2 3 → E m 0 0 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c14 h a2 ·)
    have u1 := yes (c385 h · u0)
    have u2 := (c885 h · a2)
    have u3 := yes (c386 h u1 · u2)
    have u4 := yes (c387 h u3 · a1)
    have u5 := yes (c388 h u4 ·)
    have u6 := yes (c902 h · u5 a2)
    have u7 := yes (c811 h u5 ·)
    have u8 := (c259 h u5 ·)
    have u9 := (c901 h · a2)
    have u10 := yes (c898 h · a2)
    have u11 := yes (c544 h · u10)
    have u12 := yes (c546 h u10 ·)
    have u13 := (c545 h u12 u10 ·)
    have u14 := (c542 h · u13 u11)
    have u15 := (c730 h u12 ·)
    have u16 := (c0 h · a2)
    have u17 := (c539 h · u16)
    have u18 := (c540 h · u11 u17)
    have u19 := yes (c693 h a2 ·)
    have u20 := yes (c713 h u19 · u2)
    have u21 := yes (c692 h a2 ·)
    have u22 := (c15 h a2 ·)
    have u23 := (c3 h a2 ·)
    have u24 := (c52 h · a0)
    have u25 := yes (c181 h a0 u6 ·)
    have u26 := yes (c710 h u21 · u18 u24 u9)
    have u27 := (c172 h · u25)
    have u28 := (c718 h · u15 u26 u20)
    have u29 := yes (c726 h u26 u15 u14 u28 ·)
    have u30 := yes (c174 h u25 u23 · u22 u27)
    have u31 := (c97 h u29 ·)
    have u32 := (c99 h u29 ·)
    have u33 := (c100 h u29 ·)
    have u34 := (c101 h u29 ·)
    have u35 := (c102 h u29 ·)
    have u36 := (c11 h · u30)
    have u37 := yes (c248 h u30 ·)
    have u38 := yes (c809 h · u7 u31 a1)
    have u39 := (c257 h · u8 u32 u33 u34 u35)
    have u40 := (c803 h · u36 u0)
    have u41 := (c252 h · u39 u37)
    exact c806 h u40 u38 u41 u2

theorem c904 : ¬ E m 0 4 5 → E m 0 1 3 → ¬ E m 2 2 3 → E m 0 0 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c31 h a1 ·)
    have u1 := (c12 h a1 ·)
    have u2 := yes (c898 h · a3)
    have u3 := yes (c546 h u2 ·)
    have u4 := (c116 h u3 ·)
    have u5 := (c117 h u3 ·)
    have u6 := yes (c612 h · u4 u5)
    have u7 := (c14 h a3 ·)
    have u8 := yes (c385 h · u7)
    have u9 := (c885 h · a3)
    have u10 := yes (c386 h u8 · u9)
    have u11 := yes (c387 h u10 · a2)
    have u12 := yes (c388 h u11 ·)
    have u13 := (c649 h u12 ·)
    have u14 := (c15 h a3 ·)
    have u15 := yes (c635 h · u7 u14)
    have u16 := (c903 h · a2 a3)
    have u17 := yes (c641 h u15 · u9 u16)
    have u18 := yes (c645 h u17 u13 a2 ·)
    have u19 := yes (c611 h u18 u6 ·)
    have u20 := yes (c610 h u18 u6 ·)
    have u21 := (c434 h u12 ·)
    have u22 := yes (c424 h a3 ·)
    have u23 := (c16 h a3 ·)
    have u24 := (c4 h a3 ·)
    have u25 := yes (c426 h · a0)
    have u26 := (c604 h · u24 u1 u23 u0 a0)
    have u27 := (c607 h · u19 u26)
    have u28 := (c606 h · u20 u26)
    have u29 := yes (c430 h u25 · u27)
    have u30 := yes (c429 h u22 · u9 u16 u28)
    exact c433 h u18 u21 u30 u29

theorem c905 : ¬ E m 1 1 3 → E m 2 0 3 → ¬ E m 2 2 3 → E m 0 0 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c103 h a1 ·)
    have u1 := (c102 h a1 ·)
    have u2 := (c100 h a1 ·)
    have u3 := (c14 h a3 ·)
    have u4 := yes (c385 h · u3)
    have u5 := (c885 h · a3)
    have u6 := yes (c386 h u4 · u5)
    have u7 := yes (c387 h u6 · a2)
    have u8 := yes (c388 h u7 ·)
    have u9 := (c649 h u8 ·)
    have u10 := (c15 h a3 ·)
    have u11 := yes (c635 h · u3 u10)
    have u12 := (c903 h · a2 a3)
    have u13 := yes (c641 h u11 · u5 u12)
    have u14 := yes (c645 h u13 u9 a2 ·)
    have u15 := (c114 h u14 ·)
    have u16 := (c305 h u8 ·)
    have u17 := (c101 h a1 ·)
    have u18 := (c303 h · u16 u15 u2 u17 u1 u0)
    have u19 := yes (c811 h u8 ·)
    have u20 := (c97 h a1 ·)
    have u21 := yes (c809 h · u19 u20 a2)
    have u22 := yes (c278 h u8 ·)
    have u23 := yes (c276 h · u22 u20 a2)
    have u24 := (c128 h u8 ·)
    have u25 := yes (c690 h · u24)
    have u26 := yes (c686 h · u25 u15)
    have u27 := yes (c274 h · u23 a0 u5)
    have u28 := yes (c806 h · u21 a0 u5)
    have u29 := (c265 h · u27)
    have u30 := yes (c803 h u28 · u3)
    have u31 := (c30 h u30 ·)
    have u32 := (c31 h u30 ·)
    have u33 := (c32 h u30 ·)
    have u34 := (c34 h u30 ·)
    have u35 := yes (c294 h · u31 u32 u33 u29 u34)
    have u36 := yes (c904 h · u30 a2 a3)
    have u37 := yes (c290 h u36 ·)
    have u38 := (c675 h u36 ·)
    have u39 := (c298 h · u18 u35 u37)
    exact c681 h u38 u26 u39

theorem c906 : E m 2 0 3 → ¬ E m 2 2 3 → E m 0 0 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c14 h a2 ·)
    have u1 := yes (c385 h · u0)
    have u2 := (c885 h · a2)
    have u3 := yes (c386 h u1 · u2)
    have u4 := yes (c387 h u3 · a1)
    have u5 := yes (c388 h u4 ·)
    have u6 := (c649 h u5 ·)
    have u7 := (c15 h a2 ·)
    have u8 := yes (c635 h · u0 u7)
    have u9 := (c903 h · a1 a2)
    have u10 := yes (c641 h u8 · u2 u9)
    have u11 := yes (c645 h u10 u6 a1 ·)
    have u12 := (c114 h u11 ·)
    have u13 := (c767 h u5 ·)
    have u14 := (c760 h u5 ·)
    have u15 := (c259 h u5 ·)
    have u16 := (c150 h u5 ·)
    have u17 := (c13 h a2 ·)
    have u18 := (c100 h a0 ·)
    have u19 := (c101 h a0 ·)
    have u20 := (c102 h a0 ·)
    have u21 := (c754 h a0 u14 ·)
    have u22 := (c148 h · u16 u12 u18 u19 u20)
    have u23 := (c257 h · u15 u12 u18 u19 u20)
    have u24 := (c766 h · u13 u12 u18)
    have u25 := yes (c905 h · a0 a1 a2)
    have u26 := (c753 h u25 u21 ·)
    have u27 := (c141 h u25 u22 ·)
    have u28 := (c252 h u25 u23 ·)
    have u29 := (c763 h u25 u24 ·)
    have u30 := (c749 h · u26)
    have u31 := (c135 h · u27)
    have u32 := (c248 h · u28)
    exact c762 h u29 u17 u30 u32 u31

theorem c907 : ¬ W m 501 2 0 → E m 0 0 2 → False :=
  by
    intro a0 a1
    have u0 := (c901 h · a1)
    have u1 := (c0 h · a1)
    have u2 := (c539 h · u1)
    have u3 := yes (c898 h · a1)
    have u4 := yes (c544 h · u3)
    have u5 := (c540 h · u4 u2)
    have u6 := yes (c693 h a1 ·)
    have u7 := yes (c692 h a1 ·)
    have u8 := yes (c710 h u7 a0 u5 · u0)
    exact c704 h u8 a0 u7 u6

theorem c908 : E m 0 0 2 → False :=
  by
    intro a0
    have u0 := yes (c693 h a0 ·)
    have u1 := (c885 h · a0)
    have u2 := yes (c713 h u0 · u1)
    have u3 := yes (c898 h · a0)
    have u4 := yes (c544 h · u3)
    have u5 := yes (c546 h u3 ·)
    have u6 := (c730 h u5 ·)
    have u7 := (c545 h u5 u3 ·)
    have u8 := (c542 h · u7 u4)
    have u9 := yes (c907 h · a0)
    have u10 := (c718 h · u6 u9 u2)
    have u11 := yes (c726 h u9 u6 u8 u10 ·)
    have u12 := (c98 h u11 ·)
    exact c906 h u11 u12 a0

theorem c909 : ¬ E m 0 1 3 → W m 502 2 3 → ¬ W m 454 2 3 → ¬ W m 342 2 3 → ¬ W m 358 2 3 → ¬ E m 1 2 3 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c803 h · a0 a6)
    have u1 := yes (c806 h u0 a1 · a5)
    have u2 := (c141 h u1 a4 ·)
    have u3 := (c252 h u1 a3 ·)
    have u4 := (c763 h u1 a2 ·)
    have u5 := (c132 h · u2)
    have u6 := (c135 h · u2)
    have u7 := (c248 h · u3)
    exact c762 h u4 u5 a0 u7 u6

theorem c910 : E m 0 4 5 → W m 124 1 3 → W m 472 2 4 → ¬ W m 124 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c290 h a0 ·)
    have u1 := (c675 h a0 ·)
    have u2 := (c298 h · a3 a1 u0)
    exact c681 h u1 a2 u2

theorem c911 : ¬ E m 2 0 1 → W m 501 2 0 → ¬ W m 501 3 0 → ¬ E m 2 0 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c908 h ·)
    have u1 := yes (c711 h · a1)
    have u2 := (c691 h · u1)
    have u3 := yes (c538 h · u2)
    have u4 := (c699 h · u2)
    have u5 := (c702 h · a1 u4)
    have u6 := yes (c541 h u3 · u5)
    have u7 := (c694 h · u1)
    have u8 := yes (c574 h · u2 u0 u7)
    have u9 := yes (c401 h · u2 u0)
    have u10 := yes (c543 h u6 · a0)
    have u11 := yes (c726 h a1 a2 a0 a3 ·)
    have u12 := yes (c546 h u10 ·)
    have u13 := (c97 h u11 ·)
    have u14 := (c98 h u11 ·)
    have u15 := (c99 h u11 ·)
    have u16 := (c100 h u11 ·)
    have u17 := (c101 h u11 ·)
    have u18 := (c102 h u11 ·)
    have u19 := (c103 h u11 ·)
    have u20 := (c719 h u11 a2 a1 ·)
    have u21 := (c411 h u12 ·)
    have u22 := (c714 h · u20)
    have u23 := (c409 h · u21 a0 a3)
    have u24 := (c697 h · u22)
    have u25 := yes (c404 h u9 u23 u5 ·)
    have u26 := (c51 h u25 ·)
    have u27 := yes (c580 h u25 · u8)
    have u28 := yes (c595 h u27 · u14)
    have u29 := yes (c601 h u28 ·)
    have u30 := (c128 h u29 ·)
    have u31 := (c129 h u29 ·)
    have u32 := (c150 h u29 ·)
    have u33 := (c259 h u29 ·)
    have u34 := yes (c278 h u29 ·)
    have u35 := (c305 h u29 ·)
    have u36 := (c767 h u29 ·)
    have u37 := yes (c811 h u29 ·)
    have u38 := yes (c690 h · u30)
    have u39 := (c689 h · u30 u31)
    have u40 := (c148 h · u32 u15 u16 u17 u18)
    have u41 := (c257 h · u33 u15 u16 u17 u18)
    have u42 := yes (c276 h · u34 u13 u14)
    have u43 := (c303 h · u35 u15 u16 u17 u18 u19)
    have u44 := (c766 h · u36 u15 u16)
    have u45 := yes (c809 h · u37 u13 u14)
    have u46 := yes (c686 h · u38 u15)
    have u47 := (c684 h · u39 u15 u16)
    have u48 := yes (c909 h · u45 u44 u41 u40 u26 u24)
    have u49 := (c30 h u48 ·)
    have u50 := (c31 h u48 ·)
    have u51 := (c32 h u48 ·)
    have u52 := (c33 h u48 ·)
    have u53 := (c34 h u48 ·)
    have u54 := yes (c134 h u48 ·)
    have u55 := yes (c761 h u48 ·)
    have u56 := yes (c676 h · u49 u50)
    have u57 := yes (c294 h · u49 u50 u51 u52 u53)
    have u58 := (c910 h · u57 u46 u43)
    have u59 := yes (c677 h · u58)
    have u60 := (c679 h · u47 u56 u59)
    have u61 := yes (c764 h u55 u44 u60 ·)
    have u62 := (c142 h u61 u40 u54 ·)
    have u63 := yes (c272 h u61 u42 ·)
    have u64 := (c138 h · u62)
    have u65 := yes (c140 h u62 u64 ·)
    exact c267 h u65 u63

theorem c912 : ¬ E m 2 2 3 → W m 497 2 2 → W m 501 2 2 → W m 501 3 1 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c728 h a2 · a0)
    have u1 := yes (c595 h a1 · a0)
    have u2 := (c732 h · a3 u0)
    have u3 := yes (c601 h u1 ·)
    have u4 := yes (c735 h a3 u2 ·)
    exact c127 h u4 u3

theorem c913 : ¬ E m 1 0 2 → ¬ E m 1 0 3 → E m 2 0 1 → ¬ E m 1 0 1 → W m 497 1 0 → W m 505 1 0 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c404 h a5 · a3 a0)
    have u1 := yes (c584 h a4 · a3 a0 a1)
    have u2 := yes (c406 h a2 · u0)
    have u3 := yes (c588 h a2 · u1)
    have u4 := yes (c414 h u2 ·)
    exact c598 h u4 u3

theorem c914 : ¬ W m 472 2 5 → W m 472 3 4 → W m 464 2 4 → ¬ E m 2 3 5 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c683 h · a1 a0)
    have u1 := (c687 h a0 · a3 u0)
    have u2 := yes (c442 h a2 · u0)
    have u3 := (c688 h · u1)
    exact c443 h u2 u3

theorem c915 : E m 0 2 4 → ¬ W m 469 2 0 → ¬ W m 373 2 0 → E m 1 0 2 → W m 501 1 0 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c908 h ·)
    have u1 := (c694 h · a4)
    have u2 := (c691 h · a4)
    have u3 := (c37 h · a0)
    have u4 := yes (c392 h a0 ·)
    have u5 := yes (c416 h a0 ·)
    have u6 := (c394 h a3 a2 · u4)
    have u7 := (c419 h a3 a1 · u5)
    have u8 := (c390 h · u6)
    exact c417 h u7 u2 u0 u1 u3 u8

theorem c916 : E m 1 0 2 → ¬ E m 0 2 3 → W m 501 3 1 → E m 2 0 1 → W m 501 1 0 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c908 h ·)
    have u1 := yes (c700 h · a1)
    have u2 := (c691 h · a4)
    have u3 := (c694 h · a4)
    have u4 := yes (c574 h · u2 u0 u3)
    have u5 := (c51 h a0 ·)
    have u6 := (c52 h a0 ·)
    have u7 := yes (c705 h a0 · u1)
    have u8 := yes (c580 h a0 · u4)
    have u9 := yes (c912 h · u8 u7 a2)
    have u10 := yes (c725 h u9 · u7)
    have u11 := (c733 h · a2 u10)
    have u12 := yes (c735 h a2 · u11)
    have u13 := (c398 h u12 ·)
    have u14 := (c422 h u12 ·)
    have u15 := (c851 h u12 ·)
    have u16 := (c397 h a3 u13 ·)
    have u17 := (c421 h a3 u14 ·)
    have u18 := (c845 h a3 u15 ·)
    have u19 := (c915 h · u17 u16 a0 a4)
    have u20 := yes (c635 h · a1 u19)
    have u21 := yes (c835 h · a1 u19)
    have u22 := yes (c641 h u20 · u5 u6)
    have u23 := (c837 h a0 u18 · u21)
    have u24 := yes (c644 h u9 · u22)
    have u25 := yes (c834 h u23 u2 u0 u3 ·)
    have u26 := yes (c652 h u24 ·)
    have u27 := yes (c445 h u25 ·)
    have u28 := (c452 h u26 ·)
    have u29 := yes (c448 h a0 · u27)
    exact c450 h u9 u28 u29

theorem c917 : ¬ E m 0 2 3 → E m 2 0 1 → W m 501 2 0 → False :=
  by
    intro a0 a1 a2
    have u0 := (c908 h ·)
    have u1 := yes (c717 h a1 · a2)
    have u2 := yes (c711 h · a2)
    have u3 := (c691 h · u2)
    have u4 := (c699 h · u3)
    have u5 := (c702 h · a2 u4)
    have u6 := (c694 h · u2)
    have u7 := yes (c574 h · u3 u0 u6)
    have u8 := yes (c401 h · u3 u0)
    have u9 := (c916 h · a0 u1 a1 u2)
    have u10 := yes (c913 h u9 · a1 u5 u7 u8)
    have u11 := yes (c706 h u10 a2 ·)
    have u12 := (c695 h · u11)
    exact c701 h u11 u6 u12 a0

theorem c918 : W m 501 2 0 → ¬ W m 501 3 0 → ¬ E m 2 0 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c908 h ·)
    have u1 := yes (c711 h · a0)
    have u2 := (c691 h · u1)
    have u3 := (c694 h · u1)
    have u4 := (c699 h · u2)
    have u5 := yes (c401 h · u2 u0)
    have u6 := yes (c574 h · u2 u0 u3)
    have u7 := (c702 h · a0 u4)
    have u8 := yes (c911 h · a0 a1 a2)
    have u9 := yes (c917 h · u8 a0)
    have u10 := yes (c216 h u9 ·)
    have u11 := yes (c339 h u9 ·)
    have u12 := yes (c391 h u9 ·)
    have u13 := (c696 h u9 ·)
    have u14 := (c703 h · a0 u13)
    have u15 := yes (c404 h u5 · u7 u14)
    have u16 := yes (c913 h u14 · u8 u7 u6 u5)
    have u17 := yes (c406 h u8 · u15)
    have u18 := yes (c414 h u17 ·)
    have u19 := (c243 h u18 ·)
    have u20 := (c353 h u18 ·)
    have u21 := (c398 h u18 ·)
    have u22 := (c234 h u8 u19 ·)
    have u23 := (c348 h u8 u20 ·)
    have u24 := (c397 h u8 u21 ·)
    have u25 := (c228 h u16 u22 · u10)
    have u26 := (c345 h u16 u23 · u11)
    have u27 := (c395 h u16 u24 · u12)
    have u28 := (c215 h · u25)
    have u29 := yes (c340 h u26 u2 u0 u3 u28 ·)
    exact c390 h u29 u27

theorem c919 : E m 1 0 1 → E m 2 0 1 → W m 497 1 0 → False :=
  by
    intro a0 a1 a2
    have u0 := (c908 h ·)
    have u1 := (c568 h · a2)
    have u2 := yes (c401 h · u1 u0)
    have u3 := yes (c402 h a0 · u2)
    have u4 := yes (c577 h a0 · a2)
    have u5 := yes (c407 h a1 · u3)
    have u6 := yes (c589 h a1 · u4)
    have u7 := yes (c414 h u5 ·)
    exact c598 h u7 u6

theorem c920 : ¬ E m 0 0 4 → E m 2 2 3 → E m 1 0 3 → W m 497 1 0 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c908 h ·)
    have u1 := (c571 h · a3)
    have u2 := (c568 h · a3)
    have u3 := yes (c861 h · u2 u0 u1 a0)
    have u4 := yes (c865 h a2 · u3)
    have u5 := yes (c875 h a1 · u4)
    have u6 := yes (c880 h u5 ·)
    have u7 := (c374 h u6 ·)
    have u8 := (c500 h u6 ·)
    have u9 := (c369 h a1 u7 ·)
    have u10 := (c498 h a1 u8 ·)
    have u11 := (c361 h a2 u9 ·)
    have u12 := (c495 h a2 u10 ·)
    have u13 := yes (c359 h u11 u2 u0 u1 a0 ·)
    exact c492 h u13 u12

theorem c921 : E m 2 0 1 → W m 497 1 0 → ¬ E m 1 0 2 → ¬ W m 501 2 0 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c908 h ·)
    have u1 := (c568 h · a1)
    have u2 := (c571 h · a1)
    have u3 := yes (c698 h · u1 u0 u2)
    have u4 := yes (c401 h · u1 u0)
    have u5 := (c919 h · a0 a1)
    have u6 := yes (c404 h u4 · u5 a2)
    have u7 := yes (c710 h u3 a3 u5 a2 ·)
    have u8 := yes (c406 h a0 · u6)
    have u9 := (c65 h u7 ·)
    have u10 := (c707 h u7 a3 u3 ·)
    have u11 := yes (c414 h u8 ·)
    have u12 := (c697 h · u10)
    have u13 := (c120 h u11 ·)
    have u14 := (c515 h u11 ·)
    have u15 := (c801 h u11 ·)
    have u16 := yes (c385 h · u12)
    have u17 := (c388 h · u13)
    have u18 := (c513 h a0 u14 ·)
    have u19 := (c799 h a0 u15 ·)
    have u20 := yes (c386 h u16 · u9)
    have u21 := yes (c387 h u20 u17 ·)
    have u22 := yes (c920 h · u21 u7 a1)
    have u23 := (c38 h u22 ·)
    have u24 := yes (c508 h u22 ·)
    have u25 := yes (c794 h u22 ·)
    have u26 := (c511 h u7 u18 u24 ·)
    have u27 := (c797 h u7 u19 u25 ·)
    have u28 := (c509 h · u26)
    exact c795 h u27 u23 u28

theorem c922 : ¬ E m 1 0 1 → ¬ E m 2 0 1 → W m 505 1 0 → W m 509 1 0 → ¬ E m 1 0 2 → ¬ E m 2 0 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c541 h a3 · a0)
    have u1 := yes (c404 h a2 · a0 a4)
    have u2 := yes (c543 h u0 · a1)
    have u3 := yes (c409 h u1 · a1 a5)
    have u4 := yes (c546 h u2 ·)
    exact c411 h u4 u3

theorem c923 : E m 2 1 2 → W m 497 2 1 → E m 1 0 1 → ¬ E m 0 0 3 → ¬ E m 0 0 1 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c908 h ·)
    have u1 := yes (c592 h a0 · a1)
    have u2 := yes (c601 h u1 ·)
    have u3 := (c245 h u2 ·)
    have u4 := (c354 h u2 ·)
    have u5 := (c499 h u2 ·)
    have u6 := (c237 h a0 u3 ·)
    have u7 := (c349 h a0 u4 ·)
    have u8 := (c496 h a0 u5 ·)
    have u9 := (c225 h a2 u6 ·)
    have u10 := (c342 h a2 u7 ·)
    have u11 := (c493 h a2 u8 ·)
    have u12 := (c215 h · u9)
    have u13 := yes (c340 h u10 a4 u0 a3 u12 ·)
    exact c492 h u13 u11

theorem c924 : W m 497 1 0 → ¬ E m 1 0 2 → ¬ W m 501 2 0 → ¬ E m 2 0 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c908 h ·)
    have u1 := (c568 h · a0)
    have u2 := (c571 h · a0)
    have u3 := yes (c538 h · u1)
    have u4 := yes (c401 h · u1 u0)
    have u5 := (c921 h · a0 a1 a2)
    have u6 := yes (c922 h · u5 u4 u3 a1 a3)
    have u7 := (c46 h u6 ·)
    have u8 := yes (c402 h u6 · u4)
    have u9 := yes (c577 h u6 · a0)
    have u10 := (c923 h · u9 u6 u2 u1)
    have u11 := yes (c410 h u8 · u10)
    have u12 := yes (c414 h u11 ·)
    have u13 := (c120 h u12 ·)
    have u14 := yes (c315 h u12 ·)
    have u15 := (c598 h u12 ·)
    have u16 := (c388 h · u13)
    have u17 := yes (c314 h · u14 a3 u10)
    have u18 := yes (c594 h u9 u15 u10 ·)
    have u19 := yes (c310 h · u17 a1 u7)
    have u20 := (c104 h u18 ·)
    have u21 := (c105 h u18 ·)
    have u22 := (c106 h u18 ·)
    have u23 := (c107 h u18 ·)
    have u24 := (c108 h u18 ·)
    have u25 := (c109 h u18 ·)
    have u26 := (c307 h · u19)
    have u27 := (c387 h · u16 u20)
    have u28 := yes (c385 h · u26)
    have u29 := yes (c386 h u28 u27 ·)
    have u30 := (c68 h u29 ·)
    have u31 := (c69 h u29 ·)
    have u32 := (c70 h u29 ·)
    have u33 := (c71 h u29 ·)
    have u34 := (c72 h u29 ·)
    have u35 := yes (c309 h u29 u17 ·)
    have u36 := yes (c308 h u35 u2 · u26)
    have u37 := (c30 h u36 ·)
    have u38 := (c31 h u36 ·)
    have u39 := (c32 h u36 ·)
    have u40 := (c33 h u36 ·)
    have u41 := (c34 h u36 ·)
    have u42 := yes (c623 h u36 ·)
    have u43 := yes (c761 h u36 ·)
    have u44 := yes (c630 h · u37 u38 u39 u40 u41)
    have u45 := yes (c626 h u42 · u30 u31 u32 u33)
    have u46 := yes (c764 h u43 · u30 u31)
    have u47 := yes (c631 h u44 · u30 u31 u32 u33 u34)
    have u48 := yes (c627 h u18 · u45)
    have u49 := yes (c765 h u18 · u46)
    have u50 := yes (c632 h u47 · u21 u22 u23 u24 u25)
    have u51 := (c629 h · u48)
    have u52 := yes (c768 h u49 u51 ·)
    exact c633 h u52 u50

theorem c925 : E m 1 2 3 → W m 257 1 3 → W m 385 1 3 → W m 449 1 3 → ¬ W m 497 2 1 → ¬ W m 509 2 0 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c881 h a0 a5 a4 ·)
    have u1 := yes (c365 h a0 · a3)
    have u2 := yes (c484 h a0 · a2)
    have u3 := yes (c826 h a0 · a1)
    have u4 := (c884 h · u2 u1)
    have u5 := yes (c877 h u0 · u4)
    have u6 := yes (c880 h u5 ·)
    have u7 := (c374 h u6 ·)
    have u8 := yes (c372 h u1 u7 u4 ·)
    have u9 := yes (c488 h u8 · u2)
    have u10 := yes (c827 h u8 · u3)
    have u11 := yes (c491 h u9 ·)
    exact c828 h u11 u10

theorem c926 : ¬ E m 1 3 4 → E m 3 3 4 → W m 452 1 2 → W m 485 1 2 → E m 2 2 3 → ¬ E m 2 1 2 → ¬ W m 485 3 2 → ¬ W m 473 3 1 → ¬ W m 377 3 1 → ¬ E m 1 2 3 → W m 473 2 1 → W m 377 2 1 → W m 485 1 3 → W m 377 1 3 → W m 449 1 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
    have u0 := (c374 h a1 ·)
    have u1 := (c369 h a4 u0 ·)
    have u2 := (c383 h a1 ·)
    have u3 := (c104 h · a4)
    have u4 := yes (c844 h a12 · a0)
    have u5 := yes (c367 h a14 u1 a0 ·)
    have u6 := (c849 h a4 a6 · u4)
    have u7 := yes (c512 h u5 · a13)
    have u8 := yes (c843 h a3 u6 a9 ·)
    have u9 := (c514 h · a8 a11 u7)
    have u10 := yes (c378 h u8 · a2)
    have u11 := yes (c800 h a10 a7 a5 u3 · u9)
    have u12 := yes (c381 h u10 u2 ·)
    exact c113 h u11 u12

theorem c927 : E m 3 3 4 → W m 452 1 2 → W m 485 1 2 → ¬ E m 2 3 7 → ¬ E m 2 3 6 → ¬ E m 2 3 5 → ¬ E m 2 3 4 → E m 2 2 3 → ¬ E m 2 1 2 → ¬ W m 485 3 2 → ¬ W m 473 3 1 → ¬ W m 377 3 1 → ¬ E m 1 2 3 → W m 473 2 1 → W m 377 2 1 → W m 120 1 3 → W m 485 1 3 → W m 401 1 3 → W m 377 1 3 → W m 337 1 3 → W m 449 1 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
    have u0 := (c111 h a7 ·)
    have u1 := (c452 h a0 ·)
    have u2 := (c505 h a0 ·)
    have u3 := (c528 h a0 ·)
    have u4 := (c451 h a7 u1 ·)
    have u5 := (c504 h · u2 a6 a5 a4 a3 u0)
    have u6 := (c527 h a7 u3 ·)
    have u7 := yes (c926 h · a0 a1 a2 a7 a8 a9 a10 a11 a12 a13 a14 a16 a18 a20)
    have u8 := (c449 h u7 u4 a19 ·)
    have u9 := (c503 h u7 u5 a15 ·)
    have u10 := (c526 h u7 u6 a17 ·)
    have u11 := (c447 h · u8)
    have u12 := (c501 h · u9)
    exact c525 h u10 u12 u11

theorem c928 : W m 505 3 1 → ¬ W m 470 2 3 → ¬ W m 486 2 3 → ¬ W m 374 2 3 → ¬ E m 1 2 3 → W m 473 2 1 → W m 377 2 1 → W m 120 1 3 → W m 481 1 3 → W m 485 1 3 → W m 401 1 3 → W m 377 1 3 → W m 337 1 3 → W m 449 1 3 → ¬ E m 0 3 4 → ¬ E m 0 2 3 → W m 505 2 1 → ¬ E m 1 1 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17
    have u0 := yes (c385 h · a15)
    have u1 := yes (c386 h u0 · a4)
    have u2 := (c636 h · a15)
    have u3 := yes (c414 h a0 ·)
    have u4 := (c118 h u3 ·)
    have u5 := (c120 h u3 ·)
    have u6 := (c121 h u3 ·)
    have u7 := (c413 h u3 a0 ·)
    have u8 := (c515 h u3 ·)
    have u9 := (c801 h u3 ·)
    have u10 := (c852 h u3 ·)
    have u11 := (c388 h · u5)
    have u12 := yes (c211 h · u4 u5)
    have u13 := yes (c674 h · u4 u5)
    have u14 := yes (c746 h · u4 u5)
    have u15 := (c408 h · u7 a16)
    have u16 := yes (c387 h u1 u11 ·)
    have u17 := (c205 h · u12 a3)
    have u18 := (c206 h · u12 a3)
    have u19 := (c208 h · u12 a3)
    have u20 := (c209 h · u12 a3)
    have u21 := yes (c667 h u16 u13 · a2)
    have u22 := yes (c742 h u16 u14 · a1)
    have u23 := (c96 h u16 ·)
    have u24 := yes (c665 h · u21 a17)
    have u25 := yes (c740 h · u22 a17)
    have u26 := (c656 h · u24)
    have u27 := (c737 h · u25)
    have u28 := yes (c835 h · a15 u26)
    have u29 := (c637 h · u26 a14)
    have u30 := yes (c376 h · a15 u26 u27)
    have u31 := (c927 h · u30 u28 u20 u19 u18 u17 u16 u15 u10 u9 u8 a4 a5 a6 a7 a9 a10 a11 a12 a13)
    have u32 := (c880 h · u31)
    have u33 := yes (c653 h · u6 u31)
    have u34 := (c875 h u16 u32 ·)
    have u35 := yes (c648 h · u33 u23 u17)
    have u36 := yes (c872 h a8 u34 ·)
    exact c640 h u36 u35 u2 u29

theorem c929 : W m 505 1 0 → E m 1 0 1 → ¬ W m 497 1 0 → False :=
  by
    intro a0 a1 a2
    have u0 := (c908 h ·)
    have u1 := (c47 h a1 ·)
    have u2 := (c46 h a1 ·)
    have u3 := (c399 h · a0)
    have u4 := yes (c402 h a1 · a0)
    have u5 := (c539 h · u3)
    have u6 := (c575 h · u3)
    have u7 := yes (c574 h a2 u3 u0 ·)
    have u8 := (c540 h a1 · u5)
    have u9 := (c579 h a1 · a2 u6)
    have u10 := (c22 h u7 ·)
    have u11 := (c23 h u7 ·)
    have u12 := (c24 h u7 ·)
    have u13 := (c25 h u7 ·)
    have u14 := (c26 h u7 ·)
    have u15 := (c27 h u7 ·)
    have u16 := (c28 h u7 ·)
    have u17 := yes (c358 h u7 ·)
    have u18 := yes (c444 h u7 ·)
    have u19 := yes (c479 h u7 ·)
    have u20 := yes (c506 h u7 ·)
    have u21 := yes (c507 h u7 ·)
    have u22 := yes (c524 h u7 ·)
    have u23 := yes (c748 h u7 ·)
    have u24 := yes (c793 h u7 ·)
    have u25 := yes (c824 h u7 ·)
    have u26 := yes (c832 h u7 ·)
    have u27 := yes (c858 h u7 ·)
    have u28 := (c201 h · u10 u11)
    have u29 := (c659 h · u10 u11)
    have u30 := (c738 h · u10 u11)
    have u31 := yes (c385 h · u11)
    have u32 := yes (c502 h · u12 u13 u14 u15 u16)
    have u33 := yes (c510 h a1 · u20)
    have u34 := yes (c750 h a1 · u23)
    have u35 := yes (c796 h a1 · u24)
    have u36 := (c925 h · u25 u19 u17 u9 u8)
    have u37 := yes (c386 h u31 · u36)
    have u38 := (c204 h u28 · u1 u36)
    have u39 := (c666 h u29 · u1 u36)
    have u40 := (c741 h u30 · u1 u36)
    have u41 := (c928 h · u40 u39 u38 u36 u35 u33 u32 u27 u26 u22 u21 u18 u17 u12 u11 u4 u2)
    have u42 := yes (c410 h u4 u41 ·)
    have u43 := (c90 h u42 ·)
    have u44 := yes (c755 h u42 · u34)
    have u45 := yes (c387 h u37 · u43)
    have u46 := (c759 h · u44)
    exact c388 h u45 u46

theorem c930 : E m 2 1 2 → W m 345 2 1 → W m 497 2 1 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c592 h a0 · a2)
    have u1 := yes (c755 h a0 · a1)
    have u2 := yes (c601 h u0 ·)
    exact c759 h u2 u1

theorem c931 : E m 1 0 1 → ¬ W m 497 1 0 → False :=
  by
    intro a0 a1
    have u0 := (c908 h ·)
    have u1 := (c929 h · a0 a1)
    have u2 := yes (c401 h u1 · u0)
    have u3 := yes (c317 h u2 ·)
    have u4 := yes (c336 h u2 ·)
    have u5 := yes (c400 h u2 ·)
    have u6 := yes (c477 h u2 ·)
    have u7 := yes (c569 h u2 ·)
    have u8 := yes (c747 h u2 ·)
    have u9 := yes (c321 h a0 · u3)
    have u10 := yes (c343 h a0 · u4)
    have u11 := yes (c403 h a0 · u5)
    have u12 := yes (c480 h a0 · u6)
    have u13 := yes (c578 h a0 · u7)
    have u14 := yes (c751 h a0 · u8)
    have u15 := (c930 h · u14 u13)
    have u16 := yes (c410 h u11 · u15)
    have u17 := yes (c414 h u16 ·)
    have u18 := (c598 h u17 ·)
    have u19 := yes (c594 h u13 u18 u15 ·)
    have u20 := yes (c325 h u19 · u9)
    have u21 := yes (c350 h u19 · u10)
    have u22 := yes (c485 h u19 · u12)
    have u23 := (c328 h · u20)
    have u24 := yes (c355 h u21 u23 ·)
    exact c489 h u24 u22

theorem c932 : ¬ E m 2 1 2 → W m 505 2 1 → ¬ E m 1 1 2 → ¬ E m 0 0 3 → ¬ E m 0 1 3 → W m 497 2 1 → ¬ E m 1 0 2 → ¬ E m 2 0 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := yes (c410 h a1 · a0)
    have u1 := yes (c414 h u0 ·)
    have u2 := (c120 h u1 ·)
    have u3 := yes (c315 h u1 ·)
    have u4 := (c598 h u1 ·)
    have u5 := (c388 h · u2)
    have u6 := yes (c314 h · u3 a7 a0)
    have u7 := yes (c594 h a5 u4 a0 ·)
    have u8 := yes (c310 h · u6 a6 a2)
    have u9 := (c104 h u7 ·)
    have u10 := (c307 h · u8)
    have u11 := (c387 h · u5 u9)
    have u12 := yes (c385 h · u10)
    have u13 := (c308 h · a3 a4 u10)
    have u14 := yes (c386 h u12 u11 ·)
    exact c309 h u14 u6 u13

theorem c933 : W m 497 2 1 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → ¬ E m 2 0 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c908 h ·)
    have u1 := yes (c586 h · a0 a1)
    have u2 := (c572 h · u1)
    have u3 := (c573 h · u1)
    have u4 := yes (c575 h u1 ·)
    have u5 := (c576 h · u0 u2)
    have u6 := (c1 h u4 ·)
    have u7 := yes (c400 h u4 ·)
    have u8 := yes (c423 h u4 ·)
    have u9 := yes (c533 h u4 ·)
    have u10 := yes (c855 h u4 ·)
    have u11 := (c581 h · a0 u5)
    have u12 := yes (c405 h u7 · u11)
    have u13 := yes (c932 h · u12 u11 u6 u3 a0 a2 a3)
    have u14 := yes (c592 h u13 · a0)
    have u15 := yes (c601 h u14 ·)
    have u16 := (c434 h u15 ·)
    have u17 := (c537 h u15 ·)
    have u18 := (c600 h u15 u14 ·)
    have u19 := (c878 h u15 ·)
    have u20 := (c431 h u13 u16 ·)
    have u21 := (c536 h u13 u17 ·)
    have u22 := (c596 h · u18)
    have u23 := (c873 h u13 u19 ·)
    have u24 := (c583 h · u22 u1)
    have u25 := yes (c871 h u10 u23 u11 u24 ·)
    have u26 := (c428 h u25 u20 u8 ·)
    have u27 := (c535 h u25 u21 u9 ·)
    have u28 := yes (c426 h u26 ·)
    exact c534 h u28 u27

theorem c934 : E m 1 1 3 → E m 0 0 1 → False :=
  by
    intro a0 a1
    have u0 := yes (c855 h a1 ·)
    have u1 := yes (c823 h a1 ·)
    have u2 := yes (c477 h a1 ·)
    have u3 := yes (c356 h a1 ·)
    have u4 := yes (c867 h a0 · u0)
    have u5 := yes (c363 h a0 · u3)
    have u6 := yes (c482 h a0 · u2)
    have u7 := yes (c825 h a0 · u1)
    have u8 := (c884 h · u6 u5)
    have u9 := yes (c877 h u4 · u8)
    have u10 := yes (c880 h u9 ·)
    have u11 := (c374 h u10 ·)
    have u12 := yes (c372 h u5 u11 u8 ·)
    have u13 := yes (c488 h u12 · u6)
    have u14 := yes (c827 h u12 · u7)
    have u15 := yes (c491 h u13 ·)
    exact c828 h u15 u14

theorem c935 : W m 497 1 1 → E m 2 1 2 → ¬ W m 497 2 1 → False :=
  by
    intro a0 a1 a2
    have u0 := (c91 h a1 ·)
    have u1 := (c90 h a1 ·)
    have u2 := yes (c575 h a0 ·)
    have u3 := yes (c855 h u2 ·)
    have u4 := (c934 h · u2)
    have u5 := yes (c585 h a0 a2 · u4)
    have u6 := yes (c866 h u5 · u3)
    have u7 := yes (c582 h u5 · a0)
    have u8 := yes (c876 h u6 · u1 u0)
    have u9 := yes (c595 h u7 · u1)
    have u10 := (c878 h · u8)
    exact c601 h u9 u10

theorem c936 : E m 2 1 2 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → ¬ E m 2 0 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c908 h ·)
    have u1 := (c933 h · a1 a2 a3)
    have u2 := (c80 h · a0)
    have u3 := (c935 h · a0 u1)
    have u4 := (c569 h · u3)
    have u5 := yes (c538 h · u4)
    have u6 := yes (c401 h · u4 u0)
    exact c922 h a1 u2 u6 u5 a2 a3

theorem c937 : W m 481 1 2 → False :=
  by
    intro a0
    have u0 := (c908 h ·)
    have u1 := (c860 h · a0)
    exact c862 h a0 u0 u1

theorem c938 : E m 3 3 4 → E m 2 2 3 → ¬ E m 1 2 8 → ¬ E m 1 2 7 → ¬ E m 1 2 6 → ¬ E m 1 2 5 → ¬ E m 1 2 4 → ¬ E m 1 2 3 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c159 h a0 ·)
    have u1 := (c263 h a0 ·)
    have u2 := (c335 h a0 ·)
    have u3 := (c157 h a1 u0 ·)
    have u4 := (c262 h a1 u1 ·)
    have u5 := (c332 h a1 u2 ·)
    have u6 := (c156 h · u3 a7 a6 a5 a4 a3 a2)
    have u7 := (c261 h · u4 a7 a6 a5 a4 a3)
    have u8 := (c331 h · u5 a7 a6 a5 a4)
    have u9 := (c152 h · u6)
    have u10 := (c153 h · u6)
    have u11 := (c260 h · u7)
    exact c330 h u8 a8 u11 u9 u10

theorem c939 : E m 1 1 2 → W m 374 3 3 → ¬ W m 341 3 2 → ¬ W m 374 1 3 → ¬ E m 2 1 3 → W m 481 1 3 → W m 341 1 3 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c49 h a0 ·)
    have u1 := (c57 h a0 ·)
    have u2 := (c58 h a0 ·)
    have u3 := (c59 h a0 ·)
    have u4 := (c60 h a0 ·)
    have u5 := (c61 h a0 ·)
    have u6 := (c62 h a0 ·)
    have u7 := (c204 h a3 · u0 u1)
    have u8 := yes (c210 h u7 a1 a4 ·)
    have u9 := (c938 h · u8 u6 u5 u4 u3 u2 u1 a7)
    have u10 := (c652 h · u9)
    have u11 := (c880 h · u9)
    have u12 := (c644 h u8 u10 ·)
    have u13 := (c875 h u8 u11 ·)
    have u14 := (c641 h · u12 u1 u2)
    have u15 := yes (c872 h a5 u13 ·)
    have u16 := yes (c635 h u14 a7 ·)
    have u17 := yes (c217 h u16 ·)
    have u18 := yes (c218 h u16 ·)
    have u19 := yes (c233 h u17 · u1 u2 u3 u4 u5)
    have u20 := yes (c232 h u15 · a6 u18)
    exact c242 h u8 a2 u19 u20

theorem c940 : ¬ E m 3 3 4 → E m 2 2 3 → ¬ E m 1 1 2 → ¬ W m 486 2 1 → ¬ E m 3 2 4 → ¬ W m 484 1 3 → W m 481 1 3 → ¬ E m 0 3 4 → ¬ E m 0 1 3 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c110 h a1 ·)
    have u1 := (c96 h a1 ·)
    have u2 := (c880 h · a0)
    have u3 := yes (c653 h · a4 a0)
    have u4 := (c875 h a1 u2 ·)
    have u5 := yes (c648 h · u3 u1 u0)
    have u6 := yes (c872 h a6 u4 ·)
    have u7 := (c868 h · u4 a6)
    have u8 := (c74 h · u6)
    have u9 := yes (c640 h u6 u5 a5 ·)
    have u10 := (c664 h · a3 a2 u7 u8)
    have u11 := yes (c637 h u9 · a7)
    have u12 := (c654 h · u10)
    have u13 := yes (c657 h u10 u12 a8 ·)
    exact c39 h u13 u11

theorem c941 : E m 1 3 4 → ¬ E m 0 2 4 → W m 486 2 4 → ¬ W m 337 2 3 → E m 0 0 3 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c22 h a4 ·)
    have u1 := (c23 h a4 ·)
    have u2 := (c659 h · u0 u1)
    have u3 := yes (c444 h a4 ·)
    have u4 := (c24 h a4 ·)
    have u5 := yes (c663 h a0 a2 u2 ·)
    have u6 := (c449 h a0 a3 u3 ·)
    have u7 := yes (c660 h u5 · a1 u4)
    exact c446 h u7 u6

theorem c942 : E m 2 2 3 → ¬ E m 1 1 2 → ¬ E m 1 0 3 → ¬ W m 473 2 0 → ¬ W m 486 2 1 → W m 486 3 3 → ¬ W m 485 3 2 → ¬ E m 3 2 4 → ¬ E m 2 1 4 → E m 0 0 3 → ¬ E m 1 0 1 → ¬ E m 1 0 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    have u0 := (c22 h a9 ·)
    have u1 := (c23 h a9 ·)
    have u2 := (c659 h · u0 u1)
    have u3 := (c636 h · u1)
    have u4 := yes (c858 h a9 ·)
    have u5 := yes (c832 h a9 ·)
    have u6 := yes (c793 h a9 ·)
    have u7 := yes (c358 h a9 ·)
    have u8 := yes (c319 h a9 ·)
    have u9 := (c24 h a9 ·)
    have u10 := (c96 h a0 ·)
    have u11 := (c110 h a0 ·)
    have u12 := yes (c940 h · a0 a1 a4 a7 u3 u4 u9 u0)
    have u13 := (c328 h u12 ·)
    have u14 := (c374 h u12 ·)
    have u15 := (c452 h u12 ·)
    have u16 := yes (c672 h u12 ·)
    have u17 := (c327 h a0 u13 ·)
    have u18 := (c369 h a0 u14 ·)
    have u19 := (c451 h a0 u15 ·)
    have u20 := yes (c670 h · u16 a8 u10 u11)
    have u21 := (c323 h · u17 u8)
    have u22 := (c324 h · u17 u8)
    have u23 := (c666 h u2 · u21 u22)
    have u24 := yes (c667 h a0 a5 · u23)
    have u25 := yes (c665 h · u24 a1)
    have u26 := (c656 h · u25)
    have u27 := yes (c835 h · u1 u26)
    have u28 := (c941 h · u26 u20 u19 a9)
    have u29 := yes (c844 h u5 · u28)
    have u30 := yes (c367 h u7 u18 u28 ·)
    have u31 := (c849 h a0 a6 · u29)
    have u32 := (c75 h · u30)
    have u33 := yes (c843 h u27 u31 u22 ·)
    have u34 := yes (c798 h u6 a3 a10 a11 a2 · u32)
    exact c73 h u34 u33

theorem c943 : ¬ E m 0 0 1 → ¬ W m 497 1 0 → ¬ E m 1 0 2 → ¬ E m 2 0 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c908 h ·)
    have u1 := (c931 h · a1)
    have u2 := (c936 h · u1 a2 a3)
    have u3 := yes (c538 h · a0)
    have u4 := yes (c401 h · a0 u0)
    have u5 := yes (c574 h a1 a0 u0 ·)
    have u6 := yes (c404 h u4 · u1 a2)
    have u7 := yes (c922 h u1 · u4 u3 a2 a3)
    have u8 := (c22 h u5 ·)
    have u9 := (c23 h u5 ·)
    have u10 := yes (c214 h u5 ·)
    have u11 := yes (c358 h u5 ·)
    have u12 := yes (c479 h u5 ·)
    have u13 := yes (c506 h u5 ·)
    have u14 := yes (c507 h u5 ·)
    have u15 := yes (c824 h u5 ·)
    have u16 := yes (c858 h u5 ·)
    have u17 := yes (c406 h u7 · u6)
    have u18 := (c81 h u7 ·)
    have u19 := (c82 h u7 ·)
    have u20 := yes (c385 h · u9)
    have u21 := (c201 h · u8 u9)
    have u22 := yes (c414 h u17 ·)
    have u23 := (c118 h u22 ·)
    have u24 := (c120 h u22 ·)
    have u25 := (c121 h u22 ·)
    have u26 := (c244 h u22 ·)
    have u27 := (c515 h u22 ·)
    have u28 := (c671 h u22 ·)
    have u29 := (c801 h u22 ·)
    have u30 := (c852 h u22 ·)
    have u31 := (c388 h · u24)
    have u32 := yes (c211 h · u23 u24)
    have u33 := yes (c674 h · u23 u24)
    have u34 := (c513 h u7 u27 ·)
    have u35 := (c668 h · u28 u2 u18 u19)
    have u36 := (c799 h u7 u29 ·)
    have u37 := (c511 h · u34 u13 u14)
    have u38 := (c939 h · u32 u26 u21 u18 u16 u10 u9)
    have u39 := (c942 h · u38 u37 u36 u35 u33 u30 u25 u19 u5 u1 a2)
    have u40 := (c387 h · u31 u39)
    have u41 := yes (c386 h u20 u40 ·)
    have u42 := yes (c365 h u41 · u11)
    have u43 := yes (c484 h u41 · u12)
    have u44 := yes (c826 h u41 · u15)
    have u45 := yes (c870 h u41 · u16)
    have u46 := (c884 h · u43 u42)
    have u47 := yes (c877 h u45 · u46)
    have u48 := yes (c880 h u47 ·)
    have u49 := (c374 h u48 ·)
    have u50 := yes (c372 h u42 u49 u46 ·)
    have u51 := yes (c488 h u50 · u43)
    have u52 := yes (c827 h u50 · u44)
    have u53 := yes (c491 h u51 ·)
    exact c828 h u53 u52

theorem c944 : E m 2 2 4 → W m 385 2 2 → W m 449 2 2 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c370 h a0 · a2)
    have u1 := yes (c486 h a0 · a1)
    have u2 := yes (c375 h u0 ·)
    exact c490 h u2 u1

theorem c945 : ¬ E m 2 2 3 → ¬ E m 2 2 4 → W m 497 2 2 → W m 481 2 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c595 h a2 · a0)
    have u1 := yes (c876 h a3 · a0 a1)
    have u2 := yes (c601 h u0 ·)
    exact c878 h u2 u1

theorem c946 : ¬ E m 1 0 2 → ¬ W m 501 2 0 → ¬ E m 2 0 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c924 h · a0 a1 a2)
    have u1 := (c931 h · u0)
    have u2 := (c933 h · u1 a0 a2)
    have u3 := yes (c943 h · u0 a0 a2)
    have u4 := (c5 h u3 ·)
    have u5 := (c6 h u3 ·)
    have u6 := (c7 h u3 ·)
    have u7 := (c8 h u3 ·)
    have u8 := (c9 h u3 ·)
    have u9 := (c10 h u3 ·)
    have u10 := yes (c356 h u3 ·)
    have u11 := yes (c477 h u3 ·)
    have u12 := yes (c569 h u3 ·)
    have u13 := yes (c855 h u3 ·)
    have u14 := (c934 h · u3)
    have u15 := yes (c624 h · u4 u5 u6 u7 u8 u9)
    have u16 := yes (c585 h u12 u2 · u14)
    have u17 := yes (c625 h u16 · u15)
    have u18 := yes (c866 h u16 · u13)
    have u19 := yes (c582 h u16 · u12)
    have u20 := yes (c362 h u16 · u10)
    have u21 := yes (c481 h u16 · u11)
    have u22 := (c944 h · u21 u20)
    have u23 := yes (c945 h · u22 u19 u18)
    have u24 := yes (c628 h u23 · u17)
    have u25 := yes (c874 h u23 · u18)
    have u26 := (c629 h · u24)
    exact c880 h u25 u26

theorem c947 : W m 481 2 2 → E m 2 2 3 → E m 1 0 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c937 h ·)
    have u1 := (c908 h ·)
    have u2 := yes (c864 h a2 a0 · u0)
    have u3 := yes (c874 h a1 · a0)
    have u4 := (c854 h · u2)
    have u5 := (c857 h · u2)
    have u6 := (c859 h · u2)
    have u7 := yes (c880 h u3 ·)
    have u8 := (c374 h u7 ·)
    have u9 := (c500 h u7 ·)
    have u10 := (c368 h a1 u8 ·)
    have u11 := (c497 h a1 u9 ·)
    have u12 := (c360 h a2 u10 ·)
    have u13 := (c494 h a2 u11 ·)
    have u14 := yes (c359 h u12 u4 u1 u5 u6 ·)
    exact c492 h u14 u13

theorem c948 : E m 3 3 4 → ¬ E m 0 0 1 → E m 2 2 3 → E m 1 0 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c908 h ·)
    have u1 := (c947 h · a2 a3)
    have u2 := (c863 h a3 u1 ·)
    have u3 := (c56 h a3 ·)
    have u4 := (c55 h a3 ·)
    have u5 := (c54 h a3 ·)
    have u6 := (c53 h a3 ·)
    have u7 := (c52 h a3 ·)
    have u8 := (c51 h a3 ·)
    have u9 := (c452 h a0 ·)
    have u10 := yes (c938 h a0 a2 u3 u4 u5 u6 u7 u8 ·)
    have u11 := (c450 h a2 u9 ·)
    have u12 := (c23 h · u10)
    have u13 := (c448 h a3 u11 ·)
    have u14 := yes (c861 h u2 a1 u0 u12 ·)
    exact c445 h u14 u13

theorem c949 : E m 0 0 4 → ¬ E m 3 3 4 → E m 2 2 3 → E m 1 0 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c425 h a0 ·)
    have u1 := yes (c516 h a0 ·)
    have u2 := yes (c427 h a3 · u0)
    have u3 := yes (c517 h a3 · u1)
    have u4 := yes (c432 h a2 · u2)
    have u5 := yes (c518 h a2 · u3)
    have u6 := yes (c435 h u4 a1 ·)
    exact c519 h u6 u5

theorem c950 : ¬ E m 0 0 1 → E m 2 2 3 → E m 1 0 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c908 h ·)
    have u1 := (c947 h · a1 a2)
    have u2 := (c863 h a2 u1 ·)
    have u3 := (c52 h a2 ·)
    have u4 := (c51 h a2 ·)
    have u5 := (c50 h a2 ·)
    have u6 := (c948 h · a0 a1 a2)
    have u7 := (c652 h · u6)
    have u8 := (c880 h · u6)
    have u9 := (c644 h a1 u7 ·)
    have u10 := (c875 h a1 u8 ·)
    have u11 := (c641 h · u9 u4 u3)
    have u12 := (c949 h · u6 a1 a2)
    have u13 := yes (c861 h u2 a0 u0 · u12)
    have u14 := (c22 h u13 ·)
    have u15 := (c23 h u13 ·)
    have u16 := yes (c748 h u13 ·)
    have u17 := yes (c858 h u13 ·)
    have u18 := (c659 h · u14 u15)
    have u19 := yes (c635 h u11 u15 ·)
    have u20 := yes (c752 h a2 · u16)
    have u21 := (c868 h · u10 u17)
    have u22 := (c666 h u18 · u21 u4)
    have u23 := (c656 h u19 ·)
    have u24 := yes (c757 h a1 · u20)
    have u25 := (c665 h u23 · u5)
    have u26 := (c758 h · u24)
    have u27 := (c760 h · u24)
    have u28 := (c667 h a1 · u25 u22)
    exact c674 h u28 u26 u27

theorem c951 : E m 2 2 3 → E m 1 0 2 → False :=
  by
    intro a0 a1
    have u0 := (c50 h a1 ·)
    have u1 := (c90 h · a0)
    have u2 := (c104 h · a0)
    have u3 := yes (c950 h · a0 a1)
    have u4 := yes (c400 h u3 ·)
    have u5 := yes (c569 h u3 ·)
    have u6 := (c934 h · u3)
    have u7 := yes (c405 h u4 · u0)
    have u8 := yes (c585 h u5 · u0 u6)
    have u9 := yes (c410 h u7 · u1)
    have u10 := yes (c594 h u8 · u1 u2)
    have u11 := yes (c414 h u9 ·)
    exact c598 h u11 u10

theorem c952 : E m 3 1 2 → ¬ E m 2 1 3 → W m 497 2 1 → W m 455 2 2 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c561 h a0 ·)
    have u1 := (c598 h a0 ·)
    have u2 := (c556 h · u0 a3)
    exact c594 h a2 u1 u2 a1

theorem c953 : E m 2 1 2 → W m 497 2 1 → E m 1 0 2 → False :=
  by
    intro a0 a1 a2
    have u0 := (c951 h · a2)
    have u1 := (c56 h a2 ·)
    have u2 := (c55 h a2 ·)
    have u3 := (c54 h a2 ·)
    have u4 := (c53 h a2 ·)
    have u5 := (c52 h a2 ·)
    have u6 := (c51 h a2 ·)
    have u7 := (c91 h a0 ·)
    have u8 := (c92 h a0 ·)
    have u9 := (c93 h a0 ·)
    have u10 := (c94 h a0 ·)
    have u11 := (c95 h a0 ·)
    have u12 := yes (c592 h a0 · a1)
    have u13 := yes (c601 h u12 ·)
    have u14 := (c149 h u13 ·)
    have u15 := (c245 h u13 ·)
    have u16 := (c304 h u13 ·)
    have u17 := (c334 h u13 ·)
    have u18 := (c146 h a0 u14 ·)
    have u19 := (c238 h a0 u15 ·)
    have u20 := (c302 h · u16 u0 u7 u8 u9 u10 u11)
    have u21 := (c333 h · u17 u0 u7 u8 u9)
    have u22 := (c144 h · u18 u6 u5 u4 u3 u2)
    have u23 := (c227 h a2 u19 ·)
    have u24 := (c300 h · u20 u6 u5 u4 u3 u2 u1)
    have u25 := (c331 h · u21 u6 u5 u4 u3)
    have u26 := (c136 h · u22)
    have u27 := (c137 h · u22)
    have u28 := (c217 h · u23)
    have u29 := (c281 h · u24)
    exact c330 h u25 u29 u28 u26 u27

theorem c954 : E m 2 2 5 → W m 476 2 2 → W m 124 2 2 → W m 124 1 3 → ¬ E m 0 3 5 → ¬ E m 2 3 5 → ¬ W m 476 3 2 → ¬ W m 124 3 2 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c115 h a0 ·)
    have u1 := (c301 h a0 a7 a2 ·)
    have u2 := (c784 h a0 a6 a1 ·)
    have u3 := (c299 h · u1 a3)
    have u4 := (c783 h · u2)
    have u5 := (c773 h · u4)
    have u6 := yes (c440 h · u5)
    have u7 := yes (c677 h · u5)
    have u8 := yes (c776 h · u5)
    have u9 := (c678 h · a4 u5)
    have u10 := (c780 h · u2 u8)
    have u11 := (c682 h u9 · u3 u10)
    have u12 := yes (c441 h u6 · u10)
    have u13 := yes (c680 h u7 · u10)
    have u14 := (c914 h u11 · u12 a5)
    exact c685 h u13 u14 u0

theorem c955 : E m 0 0 1 → E m 1 0 2 → False :=
  by
    intro a0 a1
    have u0 := (c951 h · a1)
    have u1 := (c56 h a1 ·)
    have u2 := (c55 h a1 ·)
    have u3 := (c54 h a1 ·)
    have u4 := (c53 h a1 ·)
    have u5 := (c52 h a1 ·)
    have u6 := (c51 h a1 ·)
    have u7 := (c50 h a1 ·)
    have u8 := (c45 h a1 ·)
    have u9 := (c1 h a0 ·)
    have u10 := (c6 h a0 ·)
    have u11 := yes (c400 h a0 ·)
    have u12 := yes (c547 h a0 ·)
    have u13 := yes (c548 h a0 ·)
    have u14 := yes (c569 h a0 ·)
    have u15 := yes (c829 h a0 ·)
    have u16 := (c934 h · a0)
    have u17 := yes (c405 h u11 · u7)
    have u18 := yes (c553 h a1 · u12)
    have u19 := yes (c585 h u14 · u7 u16)
    have u20 := (c953 h · u19 a1)
    have u21 := yes (c410 h u17 · u20)
    have u22 := (c412 h · u21)
    have u23 := yes (c414 h u21 ·)
    have u24 := yes (c316 h · u22)
    have u25 := (c120 h u23 ·)
    have u26 := (c121 h u23 ·)
    have u27 := (c122 h u23 ·)
    have u28 := (c123 h u23 ·)
    have u29 := (c124 h u23 ·)
    have u30 := (c125 h u23 ·)
    have u31 := (c561 h u23 ·)
    have u32 := (c851 h u23 ·)
    have u33 := yes (c952 h u23 · u19 u18)
    have u34 := yes (c792 h · u25)
    have u35 := (c306 h · u25 u26 u27 u28 u29 u30)
    have u36 := (c791 h · u25 u26 u27)
    have u37 := (c106 h u33 ·)
    have u38 := yes (c312 h u33 u24 ·)
    have u39 := yes (c788 h · u34 u0)
    have u40 := yes (c311 h · u38 u8 u16 u6)
    have u41 := yes (c782 h · u39 u6)
    have u42 := yes (c308 h u40 u9 u10 ·)
    have u43 := (c772 h · u41)
    have u44 := yes (c281 h u42 ·)
    have u45 := yes (c282 h u42 ·)
    have u46 := yes (c551 h u42 ·)
    have u47 := yes (c769 h u42 ·)
    have u48 := yes (c833 h u42 ·)
    have u49 := yes (c300 h u44 · u6 u5 u4 u3 u2 u1)
    have u50 := yes (c781 h u47 · u6 u5 u4)
    have u51 := (c954 h · u50 u49 u45 u43 u37 u36 u35)
    have u52 := yes (c559 h u18 u31 u0 · u51)
    have u53 := (c558 h u52 u31 u18 ·)
    have u54 := (c555 h · u53 u46)
    have u55 := (c554 h · u53 u13)
    have u56 := yes (c844 h u48 · u54)
    have u57 := yes (c842 h u15 · u7 u16 u55)
    exact c848 h u33 u32 u57 u56

theorem c956 : E m 0 2 3 → E m 1 0 2 → False :=
  by
    intro a0 a1
    have u0 := (c908 h ·)
    have u1 := (c955 h · a1)
    have u2 := (c951 h · a1)
    have u3 := (c56 h a1 ·)
    have u4 := (c55 h a1 ·)
    have u5 := (c54 h a1 ·)
    have u6 := (c53 h a1 ·)
    have u7 := (c52 h a1 ·)
    have u8 := (c51 h a1 ·)
    have u9 := (c50 h a1 ·)
    have u10 := (c23 h · a0)
    have u11 := yes (c281 h a0 ·)
    have u12 := (c802 h a0 ·)
    have u13 := yes (c574 h · u1 u0 u10)
    have u14 := yes (c300 h u11 · u8 u7 u6 u5 u4 u3)
    have u15 := (c805 h u12 · u9)
    have u16 := yes (c580 h a1 · u13)
    have u17 := yes (c595 h u16 · u2)
    have u18 := (c599 h · u17)
    have u19 := yes (c601 h u17 ·)
    have u20 := yes (c812 h · u18)
    have u21 := (c304 h u19 ·)
    have u22 := yes (c808 h u15 u20 ·)
    have u23 := (c91 h u22 ·)
    have u24 := (c92 h u22 ·)
    have u25 := (c93 h u22 ·)
    have u26 := (c94 h u22 ·)
    have u27 := (c95 h u22 ·)
    exact c302 h u14 u21 u2 u23 u24 u25 u26 u27

theorem c957 : ¬ W m 501 2 0 → ¬ E m 2 0 2 → False :=
  by
    intro a0 a1
    have u0 := (c908 h ·)
    have u1 := yes (c946 h · a0 a1)
    have u2 := (c51 h u1 ·)
    have u3 := (c52 h u1 ·)
    have u4 := (c951 h · u1)
    have u5 := (c955 h · u1)
    have u6 := (c956 h · u1)
    have u7 := yes (c385 h · u6)
    have u8 := yes (c700 h · u6)
    have u9 := yes (c386 h u7 · u2)
    have u10 := (c704 h u1 a0 · u8)
    have u11 := yes (c387 h u9 · u4)
    have u12 := yes (c698 h u10 u5 u0 ·)
    have u13 := yes (c388 h u11 ·)
    have u14 := (c167 h u12 ·)
    have u15 := yes (c338 h u12 ·)
    have u16 := yes (c748 h u12 ·)
    have u17 := (c813 h u12 ·)
    have u18 := yes (c858 h u12 ·)
    have u19 := yes (c195 h u13 ·)
    have u20 := (c354 h u13 ·)
    have u21 := (c649 h u13 ·)
    have u22 := (c759 h u13 ·)
    have u23 := yes (c821 h u13 ·)
    have u24 := (c879 h u13 ·)
    have u25 := yes (c752 h u1 · u16)
    have u26 := (c756 h · u22 u25)
    have u27 := yes (c820 h · u23 a1 u26)
    have u28 := yes (c191 h · u19 a1 u26)
    have u29 := yes (c817 h u1 u27 u17 ·)
    have u30 := yes (c177 h u1 u28 u14 ·)
    have u31 := (c815 h · u29)
    have u32 := (c171 h · u30)
    have u33 := yes (c341 h · u6 u32 u31)
    have u34 := yes (c635 h · u6 u32)
    have u35 := yes (c344 h u1 · u33)
    have u36 := yes (c641 h u34 · u2 u3)
    have u37 := yes (c645 h u36 u21 u4 ·)
    have u38 := (c114 h u37 ·)
    have u39 := (c352 h u37 u20 u35 ·)
    have u40 := (c877 h · u24 u38)
    have u41 := (c347 h · u39 u15)
    exact c872 h u18 u40 u41

theorem c958 : ¬ E m 2 0 2 → False :=
  by
    intro a0
    have u0 := yes (c957 h · a0)
    have u1 := yes (c711 h · u0)
    have u2 := yes (c918 h u0 · a0)
    have u3 := (c691 h · u1)
    have u4 := (c730 h · u2)
    have u5 := yes (c895 h u2 · u3)
    exact c546 h u5 u4

theorem c959 : E m 2 1 2 → False :=
  by
    intro a0
    have u0 := yes (c958 h ·)
    exact c83 h u0 a0

theorem c960 : E m 2 2 3 → False :=
  by
    intro a0
    have u0 := yes (c958 h ·)
    exact c84 h u0 a0

theorem c961 : E m 2 2 4 → False :=
  by
    intro a0
    have u0 := yes (c958 h ·)
    exact c85 h u0 a0

theorem c962 : E m 2 2 5 → False :=
  by
    intro a0
    have u0 := yes (c958 h ·)
    exact c86 h u0 a0

theorem c963 : E m 2 2 6 → False :=
  by
    intro a0
    have u0 := yes (c958 h ·)
    exact c87 h u0 a0

theorem c964 : E m 2 2 7 → False :=
  by
    intro a0
    have u0 := yes (c958 h ·)
    exact c88 h u0 a0

theorem c965 : E m 2 2 8 → False :=
  by
    intro a0
    have u0 := yes (c958 h ·)
    exact c89 h u0 a0

theorem c966 : ¬ E m 1 2 4 → ¬ E m 1 2 3 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c959 h ·)
    have u1 := (c965 h ·)
    have u2 := (c962 h ·)
    have u3 := (c963 h ·)
    have u4 := (c964 h ·)
    have u5 := (c961 h ·)
    have u6 := (c960 h ·)
    have u7 := yes (c385 h · a2)
    have u8 := yes (c386 h u7 · a1)
    have u9 := yes (c387 h u8 · u6)
    have u10 := yes (c388 h u9 ·)
    have u11 := (c649 h u10 ·)
    have u12 := (c645 h · u11 u6 u5)
    have u13 := (c622 h u10 ·)
    have u14 := (c621 h · u13 u6 u5 u2 u3 u4)
    have u15 := (c523 h u10 ·)
    have u16 := (c522 h · u15 u6 u5 u2)
    have u17 := (c304 h u10 ·)
    have u18 := (c302 h · u17 u6 u5 u2 u3 u4 u1)
    have u19 := yes (c277 h u10 ·)
    have u20 := yes (c275 h · u19 u0)
    have u21 := (c641 h · u12 a1 a0)
    have u22 := yes (c635 h u21 a2 ·)
    have u23 := yes (c283 h u22 ·)
    have u24 := yes (c520 h u22 ·)
    have u25 := yes (c613 h u22 ·)
    have u26 := yes (c521 h u24 u16 a1 a0 ·)
    have u27 := yes (c271 h u26 u20 ·)
    have u28 := (c297 h u26 u18 u23 ·)
    have u29 := (c620 h u26 u14 u25 ·)
    have u30 := (c267 h · u27)
    have u31 := (c293 h · u28)
    exact c618 h u29 u31 u30

theorem c967 : E m 0 2 4 → E m 1 2 4 → ¬ W m 341 2 2 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c217 h a0 ·)
    have u1 := yes (c218 h a0 ·)
    exact c230 h a1 a2 u0 u1

theorem c968 : W m 341 1 2 → ¬ E m 1 2 3 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c965 h ·)
    have u1 := (c962 h ·)
    have u2 := (c961 h ·)
    have u3 := (c963 h ·)
    have u4 := (c964 h ·)
    have u5 := (c959 h ·)
    have u6 := (c960 h ·)
    have u7 := yes (c958 h ·)
    have u8 := yes (c385 h · a2)
    have u9 := yes (c386 h u8 · a1)
    have u10 := yes (c387 h u9 · u6)
    have u11 := yes (c388 h u10 ·)
    have u12 := (c245 h u11 ·)
    have u13 := (c235 h u7 u12 ·)
    have u14 := yes (c966 h · a1 a2)
    have u15 := (c967 h · u14 u13)
    have u16 := yes (c277 h u11 ·)
    have u17 := yes (c275 h · u16 u5)
    have u18 := yes (c269 h u14 u17 ·)
    have u19 := (c264 h · u18)
    have u20 := yes (c270 h u14 u17 ·)
    have u21 := (c266 h · u20)
    have u22 := (c622 h u11 ·)
    have u23 := (c621 h · u22 u6 u2 u1 u3 u4)
    have u24 := (c304 h u11 ·)
    have u25 := (c302 h · u24 u6 u2 u1 u3 u4 u0)
    have u26 := (c219 h · a0)
    have u27 := (c230 h u14 u13 a0 ·)
    have u28 := (c222 h · u27)
    have u29 := yes (c224 h u27 · u28 u21)
    have u30 := yes (c290 h u29 ·)
    have u31 := yes (c615 h u29 ·)
    have u32 := (c296 h u14 u25 · u30)
    have u33 := (c619 h u14 u23 · u31)
    have u34 := (c285 h · u32)
    exact c616 h u33 a2 u15 u26 u34 u19

theorem c969 : ¬ E m 1 2 3 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1
    have u0 := yes (c958 h ·)
    have u1 := (c959 h ·)
    have u2 := (c965 h ·)
    have u3 := (c964 h ·)
    have u4 := (c963 h ·)
    have u5 := (c961 h ·)
    have u6 := (c962 h ·)
    have u7 := (c960 h ·)
    have u8 := yes (c385 h · a1)
    have u9 := yes (c386 h u8 · a0)
    have u10 := yes (c387 h u9 · u7)
    have u11 := yes (c388 h u10 ·)
    have u12 := (c245 h u11 ·)
    have u13 := yes (c277 h u11 ·)
    have u14 := (c304 h u11 ·)
    have u15 := (c622 h u11 ·)
    have u16 := (c235 h u0 u12 ·)
    have u17 := yes (c275 h · u13 u1)
    have u18 := (c302 h · u14 u7 u5 u6 u4 u3 u2)
    have u19 := (c621 h · u15 u7 u5 u6 u4 u3)
    have u20 := yes (c966 h · a0 a1)
    have u21 := yes (c270 h u20 u17 ·)
    have u22 := yes (c269 h u20 u17 ·)
    have u23 := (c266 h · u21)
    have u24 := (c264 h · u22)
    have u25 := (c967 h · u20 u16)
    have u26 := (c968 h · a0 a1)
    have u27 := (c220 h · u26)
    have u28 := yes (c223 h u26 a1 u25 · u27 u24)
    have u29 := (c43 h u28 ·)
    have u30 := yes (c284 h u28 ·)
    have u31 := yes (c614 h u28 ·)
    have u32 := (c296 h u20 u18 u30 ·)
    have u33 := (c619 h u20 u19 u31 ·)
    have u34 := (c292 h · u32)
    exact c617 h u33 u29 u34 u23

theorem c970 : E m 0 3 7 → E m 0 2 5 → W m 484 2 3 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c959 h ·)
    have u1 := (c960 h ·)
    have u2 := yes (c969 h · a3)
    have u3 := yes (c436 h a1 ·)
    have u4 := yes (c437 h u2 · u3)
    have u5 := (c737 h a1 ·)
    have u6 := (c33 h · a0)
    have u7 := (c265 h a0 ·)
    have u8 := (c738 h · u6 a3)
    have u9 := (c268 h u2 · u7)
    have u10 := (c739 h u2 · u5 u8)
    have u11 := (c275 h u9 · u0)
    have u12 := (c277 h · u11)
    have u13 := yes (c280 h u11 ·)
    have u14 := (c118 h u13 ·)
    have u15 := yes (c746 h · u14 u12)
    have u16 := yes (c745 h u10 u15 · u1)
    have u17 := (c743 h · u15 u10)
    have u18 := (c744 h · u15 u10)
    have u19 := (c107 h u16 ·)
    have u20 := (c108 h u16 ·)
    have u21 := yes (c647 h a2 · u17)
    have u22 := yes (c438 h u4 · u17 u18 u19 u20)
    have u23 := yes (c652 h u21 ·)
    exact c439 h u23 u22

theorem c971 : W m 124 1 2 → ¬ W m 124 2 2 → ¬ W m 341 1 2 → ¬ E m 0 2 4 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c964 h ·)
    have u1 := (c963 h ·)
    have u2 := (c960 h ·)
    have u3 := (c962 h ·)
    have u4 := (c961 h ·)
    have u5 := (c959 h ·)
    have u6 := (c220 h · a2)
    have u7 := yes (c969 h · a4)
    have u8 := yes (c635 h · a4 a3)
    have u9 := yes (c639 h u7 · u8)
    have u10 := (c286 h · a0)
    have u11 := (c295 h u7 a1 a0 ·)
    have u12 := yes (c223 h a2 a4 a3 · u6 u10)
    have u13 := (c287 h · u11)
    have u14 := (c288 h · u11)
    have u15 := (c289 h · u11)
    have u16 := yes (c454 h u12 ·)
    have u17 := (c970 h · u12 u9 a4)
    have u18 := yes (c455 h · u13 u14 u15 u17)
    have u19 := yes (c294 h u11 u13 u14 u15 u17 ·)
    have u20 := yes (c457 h u7 · u16 u18)
    have u21 := (c34 h · u19)
    have u22 := yes (c459 h u20 · u2 u4 u3 u1 u0)
    have u23 := (c803 h · u21 a4)
    have u24 := (c804 h u7 · u23)
    have u25 := (c808 h u24 · u5)
    have u26 := (c810 h · u25)
    have u27 := yes (c812 h u25 ·)
    have u28 := (c121 h u27 ·)
    have u29 := (c122 h u27 ·)
    have u30 := (c123 h u27 ·)
    have u31 := (c124 h u27 ·)
    exact c460 h u22 u26 u28 u29 u30 u31

theorem c972 : ¬ E m 0 2 5 → ¬ W m 341 1 2 → ¬ E m 0 2 4 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c959 h ·)
    have u1 := (c961 h ·)
    have u2 := (c960 h ·)
    have u3 := (c220 h · a1)
    have u4 := yes (c969 h · a3)
    have u5 := yes (c635 h · a3 a2)
    have u6 := yes (c639 h u4 · u5)
    have u7 := yes (c658 h · a3 a2)
    have u8 := (c57 h · u4)
    have u9 := yes (c376 h · a3 a2 a0)
    have u10 := yes (c223 h a1 a3 a2 a0 u3 ·)
    have u11 := yes (c377 h u4 · u9)
    have u12 := (c199 h u10 ·)
    have u13 := (c264 h u10 ·)
    have u14 := (c273 h u13 · u8)
    have u15 := (c275 h u14 · u0)
    have u16 := (c277 h · u15)
    have u17 := (c279 h · u15)
    have u18 := yes (c280 h u15 ·)
    have u19 := (c673 h · u16 u17)
    have u20 := (c118 h u18 ·)
    have u21 := (c669 h · u19 u2 u1)
    have u22 := yes (c211 h · u20 u16)
    have u23 := (c662 h u4 u21 u7 ·)
    have u24 := (c655 h · u23)
    have u25 := (c201 h · u24 a3)
    have u26 := (c202 h u4 · u12 u25)
    have u27 := (c205 h · u22 u26)
    have u28 := (c206 h · u22 u26)
    have u29 := yes (c647 h u6 · u27)
    have u30 := yes (c380 h u11 · u27 u28)
    have u31 := yes (c652 h u29 ·)
    exact c382 h u31 u30

theorem c973 : E m 3 1 2 → W m 124 3 2 → False :=
  by
    intro a0 a1
    have u0 := (c304 h · a1)
    have u1 := (c121 h a0 ·)
    have u2 := (c122 h a0 ·)
    have u3 := (c123 h a0 ·)
    have u4 := (c124 h a0 ·)
    have u5 := (c125 h a0 ·)
    exact c306 h a1 u0 u1 u2 u3 u4 u5

theorem c974 : W m 124 3 2 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1
    have u0 := yes (c958 h ·)
    have u1 := (c959 h ·)
    have u2 := (c908 h ·)
    have u3 := yes (c969 h · a1)
    have u4 := (c65 h · u3)
    have u5 := (c57 h · u3)
    have u6 := (c51 h · u3)
    have u7 := (c304 h · a0)
    have u8 := (c601 h · u7)
    have u9 := (c590 h u0 u8 ·)
    have u10 := (c973 h · a0)
    have u11 := (c414 h · u10)
    have u12 := yes (c812 h · u10)
    have u13 := (c410 h · u11 u1)
    have u14 := yes (c808 h · u12 u1)
    have u15 := (c405 h · u13 u5)
    have u16 := yes (c804 h u3 u14 ·)
    have u17 := (c400 h · u15)
    have u18 := yes (c803 h u16 · a1)
    have u19 := yes (c401 h · u17 u2)
    have u20 := (c22 h · u18)
    have u21 := (c402 h · u13 u19)
    have u22 := yes (c574 h · u17 u2 u20)
    exact c584 h u22 u9 u21 u6 u4

theorem c975 : ¬ E m 3 1 2 → ¬ W m 497 2 0 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c959 h ·)
    have u1 := (c908 h ·)
    have u2 := yes (c969 h · a2)
    have u3 := (c65 h · u2)
    have u4 := (c57 h · u2)
    have u5 := (c51 h · u2)
    have u6 := (c414 h · a0)
    have u7 := yes (c812 h · a0)
    have u8 := (c410 h · u6 u0)
    have u9 := yes (c808 h · u7 u0)
    have u10 := (c405 h · u8 u4)
    have u11 := yes (c804 h u2 u9 ·)
    have u12 := (c400 h · u10)
    have u13 := yes (c803 h u11 · a2)
    have u14 := yes (c401 h · u12 u1)
    have u15 := (c22 h · u13)
    have u16 := (c402 h · u8 u14)
    have u17 := yes (c574 h · u12 u1 u15)
    exact c584 h u17 a1 u16 u5 u3

theorem c976 : E m 2 3 5 → W m 260 2 3 → W m 388 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c565 h a0 · a2)
    have u1 := yes (c163 h a0 · a1)
    have u2 := yes (c567 h u0 ·)
    exact c164 h u2 u1

theorem c977 : ¬ E m 2 3 4 → ¬ E m 2 3 5 → W m 452 2 3 → W m 484 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c647 h a3 · a0)
    have u1 := yes (c380 h a2 · a0 a1)
    have u2 := yes (c652 h u0 ·)
    exact c382 h u2 u1

theorem c978 : ¬ E m 0 2 6 → ¬ E m 0 2 5 → ¬ E m 0 2 4 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c972 h a1 · a2 a3)
    have u1 := (c221 h · u0)
    have u2 := yes (c969 h · a3)
    have u3 := yes (c376 h · a3 a2 a1)
    have u4 := yes (c377 h u2 · u3)
    have u5 := yes (c635 h · a3 a2)
    have u6 := yes (c639 h u2 · u5)
    have u7 := yes (c562 h · a3 a2 a1 a0)
    have u8 := yes (c161 h · a3 a2 a1 a0 u1)
    have u9 := yes (c563 h u2 · u7)
    have u10 := yes (c162 h u2 · u8)
    have u11 := (c976 h · u10 u9)
    have u12 := yes (c977 h · u11 u4 u6)
    have u13 := yes (c379 h u12 · u4)
    have u14 := yes (c564 h u12 · u9)
    have u15 := yes (c384 h u13 ·)
    exact c566 h u15 u14

theorem c979 : E m 2 3 4 → W m 324 2 3 → W m 452 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c379 h a0 · a2)
    have u1 := yes (c531 h a0 · a1)
    have u2 := yes (c384 h u0 ·)
    exact c532 h u2 u1

theorem c980 : ¬ E m 0 2 5 → ¬ E m 0 2 4 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1 a2
    have u0 := (c963 h ·)
    have u1 := (c964 h ·)
    have u2 := (c965 h ·)
    have u3 := (c960 h ·)
    have u4 := (c962 h ·)
    have u5 := (c961 h ·)
    have u6 := yes (c969 h · a2)
    have u7 := yes (c635 h · a2 a1)
    have u8 := yes (c639 h u6 · u7)
    have u9 := (c974 h · a2)
    have u10 := (c302 h · u9 u3 u5 u4 u0 u1 u2)
    have u11 := (c636 h · a2)
    have u12 := (c638 h u6 · u11)
    have u13 := (c646 h u12 ·)
    have u14 := (c68 h u6 ·)
    have u15 := (c63 h u6 ·)
    have u16 := yes (c376 h · a2 a1 a0)
    have u17 := yes (c774 h · a2 a1 a0)
    have u18 := yes (c377 h u6 · u16)
    have u19 := yes (c778 h u6 · u17)
    have u20 := yes (c978 h · a0 a1 a2)
    have u21 := yes (c285 h u20 ·)
    have u22 := yes (c529 h u20 ·)
    have u23 := (c295 h u6 u10 u21 ·)
    have u24 := yes (c530 h u6 · u22)
    have u25 := (c287 h · u23)
    have u26 := (c288 h · u23)
    have u27 := (c637 h · a1 u25)
    have u28 := yes (c775 h · u25 u26)
    have u29 := (c643 h u27 · u15 u14)
    have u30 := yes (c777 h u6 · u17 u28)
    have u31 := yes (c787 h u30 · u3 u5 u4)
    have u32 := (c979 h · u24 u18)
    have u33 := yes (c647 h u8 · u32)
    have u34 := yes (c977 h u32 · u18 u8)
    have u35 := (c648 h u29 · u5 u32)
    have u36 := (c650 h · u33)
    have u37 := yes (c786 h u34 · u19)
    have u38 := (c651 h · u13 u35)
    have u39 := yes (c791 h u31 u36 u38 ·)
    exact c790 h u39 u31 u37

theorem c981 : ¬ E m 0 2 4 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1
    have u0 := (c961 h ·)
    have u1 := (c960 h ·)
    have u2 := (c963 h ·)
    have u3 := (c964 h ·)
    have u4 := (c962 h ·)
    have u5 := (c965 h ·)
    have u6 := (c974 h · a1)
    have u7 := (c302 h · u6 u1 u0 u4 u2 u3 u5)
    have u8 := yes (c980 h · a0 a1)
    have u9 := (c219 h u8 ·)
    have u10 := yes (c284 h u8 ·)
    exact c971 h u10 u7 u9 a0 a1

theorem c982 : ¬ E m 3 2 3 → ¬ E m 0 2 3 → False :=
  by
    intro a0 a1
    have u0 := (c963 h ·)
    have u1 := (c964 h ·)
    have u2 := (c965 h ·)
    have u3 := (c961 h ·)
    have u4 := (c962 h ·)
    have u5 := (c960 h ·)
    have u6 := yes (c958 h ·)
    have u7 := yes (c981 h · a1)
    have u8 := yes (c771 h u7 ·)
    have u9 := yes (c969 h · a1)
    have u10 := (c40 h u7 ·)
    have u11 := (c974 h · a1)
    have u12 := (c302 h · u11 u5 u3 u4 u0 u1 u2)
    have u13 := yes (c283 h u7 ·)
    have u14 := (c295 h u9 u12 u13 ·)
    have u15 := (c288 h · u14)
    have u16 := yes (c775 h · u10 u15)
    have u17 := yes (c777 h u9 · u8 u16)
    have u18 := yes (c787 h u17 · u5 u3 u4)
    have u19 := (c601 h · a0)
    have u20 := (c590 h u6 u19 ·)
    have u21 := yes (c975 h · u20 a1)
    have u22 := (c121 h u21 ·)
    have u23 := (c122 h u21 ·)
    exact c791 h u18 a0 u22 u23

theorem c983 : ¬ E m 0 2 3 → False :=
  by
    intro a0
    have u0 := (c964 h ·)
    have u1 := (c963 h ·)
    have u2 := (c961 h ·)
    have u3 := (c960 h ·)
    have u4 := (c962 h ·)
    have u5 := (c959 h ·)
    have u6 := yes (c969 h · a0)
    have u7 := yes (c981 h · a0)
    have u8 := yes (c249 h u7 ·)
    have u9 := yes (c982 h · a0)
    have u10 := (c258 h u9 ·)
    have u11 := yes (c810 h u9 ·)
    have u12 := (c256 h · u10 u3 u2 u4 u1 u0)
    have u13 := yes (c808 h · u11 u5)
    have u14 := (c253 h u6 u12 u8 ·)
    have u15 := yes (c804 h u6 u13 ·)
    have u16 := (c247 h · u14)
    exact c803 h u15 u16 a0

theorem c984 : E m 0 1 2 → False :=
  by
    intro a0
    have u0 := yes (c983 h ·)
    exact c20 h a0 u0

theorem c985 : E m 0 2 5 → False :=
  by
    intro a0
    have u0 := yes (c983 h ·)
    exact c21 h u0 a0

theorem c986 : E m 0 0 3 → False :=
  by
    intro a0
    have u0 := yes (c983 h ·)
    exact c23 h a0 u0

theorem c987 : E m 0 1 3 → False :=
  by
    intro a0
    have u0 := yes (c983 h ·)
    exact c29 h a0 u0

theorem c988 : E m 0 3 5 → False :=
  by
    intro a0
    have u0 := yes (c983 h ·)
    exact c35 h u0 a0

theorem c989 : W m 374 1 2 → False :=
  by
    intro a0
    have u0 := yes (c983 h ·)
    exact c198 h u0 a0

theorem c990 : ¬ W m 124 1 2 → False :=
  by
    intro a0
    have u0 := yes (c983 h ·)
    exact c281 h u0 a0

theorem c991 : ¬ W m 124 1 3 → False :=
  by
    intro a0
    have u0 := yes (c983 h ·)
    exact c282 h u0 a0

theorem c992 : ¬ W m 380 1 2 → False :=
  by
    intro a0
    have u0 := yes (c983 h ·)
    exact c453 h u0 a0

theorem c993 : ¬ W m 484 1 3 → False :=
  by
    intro a0
    have u0 := yes (c983 h ·)
    exact c634 h u0 a0

theorem c994 : ¬ W m 476 1 2 → False :=
  by
    intro a0
    have u0 := yes (c983 h ·)
    exact c769 h u0 a0

theorem c995 : ¬ W m 476 1 3 → False :=
  by
    intro a0
    have u0 := yes (c983 h ·)
    exact c770 h u0 a0

theorem c996 : W m 502 1 2 → False :=
  by
    intro a0
    have u0 := yes (c983 h ·)
    exact c802 h u0 a0

theorem c997 : W m 471 1 2 → False :=
  by
    intro a0
    have u0 := yes (c983 h ·)
    exact c814 h u0 a0

theorem c998 : ¬ W m 485 1 3 → False :=
  by
    intro a0
    have u0 := yes (c983 h ·)
    exact c833 h u0 a0

theorem c999 : E m 1 0 2 → False :=
  by
    intro a0
    have u0 := yes (c983 h ·)
    exact c956 h u0 a0

theorem c1000 : E m 3 2 3 → False :=
  by
    intro a0
    have u0 := (c965 h ·)
    have u1 := (c962 h ·)
    have u2 := (c964 h ·)
    have u3 := (c963 h ·)
    have u4 := (c960 h ·)
    have u5 := (c961 h ·)
    have u6 := (c959 h ·)
    have u7 := yes (c991 h ·)
    have u8 := (c996 h ·)
    have u9 := yes (c990 h ·)
    have u10 := (c304 h a0 ·)
    have u11 := yes (c810 h a0 ·)
    have u12 := (c302 h · u10 u4 u5 u1 u3 u2 u0)
    have u13 := yes (c808 h · u11 u6)
    have u14 := (c295 h · u12 u9 u7)
    have u15 := yes (c805 h u8 u13 ·)
    have u16 := (c58 h u15 ·)
    have u17 := (c59 h u15 ·)
    have u18 := (c60 h u15 ·)
    have u19 := (c61 h u15 ·)
    have u20 := (c62 h u15 ·)
    exact c300 h u9 u12 u14 u16 u17 u18 u19 u20

theorem c1001 : W m 497 3 2 → False :=
  by
    intro a0
    have u0 := (c1000 h ·)
    exact c601 h a0 u0

theorem c1002 : ¬ W m 476 3 3 → False :=
  by
    intro a0
    have u0 := (c1000 h ·)
    exact c792 h a0 u0

theorem c1003 : W m 497 2 0 → False :=
  by
    intro a0
    have u0 := (c1001 h ·)
    have u1 := yes (c958 h ·)
    exact c590 h u1 u0 a0

theorem c1004 : ¬ W m 476 2 3 → False :=
  by
    intro a0
    have u0 := yes (c1002 h ·)
    have u1 := (c960 h ·)
    exact c788 h a0 u0 u1

theorem c1005 : W m 476 3 2 → ¬ E m 3 2 5 → False :=
  by
    intro a0 a1
    have u0 := (c986 h ·)
    have u1 := (c908 h ·)
    have u2 := (c1003 h ·)
    have u3 := (c999 h ·)
    have u4 := (c1001 h ·)
    have u5 := yes (c993 h ·)
    have u6 := (c996 h ·)
    have u7 := (c959 h ·)
    have u8 := yes (c1004 h ·)
    have u9 := (c1000 h ·)
    have u10 := yes (c791 h a0 u9 · a1)
    have u11 := (c121 h · u10)
    have u12 := (c130 h u10 ·)
    have u13 := (c789 h u10 a0 ·)
    have u14 := yes (c812 h · u11)
    have u15 := (c652 h · u12)
    have u16 := (c880 h · u12)
    have u17 := (c785 h · u13 u8)
    have u18 := yes (c808 h · u14 u7)
    have u19 := (c647 h · u15 u17)
    have u20 := yes (c805 h u6 u18 ·)
    have u21 := yes (c642 h u5 u19 ·)
    have u22 := (c46 h · u20)
    have u23 := (c883 h · u20 u4 u16)
    have u24 := (c66 h · u21)
    have u25 := (c584 h · u2 u22 u3 u24)
    exact c574 h u25 u23 u1 u0

theorem c1006 : E m 1 1 2 → ¬ W m 476 2 2 → False :=
  by
    intro a0 a1
    have u0 := yes (c995 h ·)
    have u1 := yes (c994 h ·)
    have u2 := (c777 h · a1 u1 u0)
    have u3 := (c58 h a0 ·)
    have u4 := (c59 h a0 ·)
    exact c781 h u1 a1 u2 u3 u4

theorem c1007 : E m 1 2 4 → ¬ W m 476 2 2 → False :=
  by
    intro a0 a1
    have u0 := (c996 h ·)
    have u1 := (c959 h ·)
    have u2 := (c961 h ·)
    have u3 := (c960 h ·)
    have u4 := (c963 h ·)
    have u5 := (c964 h ·)
    have u6 := (c962 h ·)
    have u7 := (c965 h ·)
    have u8 := yes (c990 h ·)
    have u9 := yes (c994 h ·)
    have u10 := (c1006 h · a1)
    have u11 := (c805 h u0 · u10)
    have u12 := (c808 h u11 · u1)
    have u13 := yes (c812 h u12 ·)
    have u14 := (c973 h u13 ·)
    have u15 := (c302 h · u14 u3 u2 u6 u4 u5 u7)
    have u16 := (c296 h a0 u15 u8 ·)
    have u17 := (c779 h a0 a1 u9 ·)
    have u18 := (c290 h · u16)
    exact c776 h u17 u18

theorem c1008 : ¬ E m 3 2 5 → False :=
  by
    intro a0
    have u0 := yes (c995 h ·)
    have u1 := (c996 h ·)
    have u2 := (c959 h ·)
    have u3 := (c1000 h ·)
    have u4 := (c965 h ·)
    have u5 := (c964 h ·)
    have u6 := (c963 h ·)
    have u7 := (c960 h ·)
    have u8 := (c962 h ·)
    have u9 := (c961 h ·)
    have u10 := yes (c994 h ·)
    have u11 := yes (c990 h ·)
    have u12 := yes (c992 h ·)
    have u13 := (c988 h ·)
    have u14 := (c985 h ·)
    have u15 := (c989 h ·)
    have u16 := (c997 h ·)
    have u17 := (c1005 h · a0)
    have u18 := (c787 h · u17 u7 u9 u8)
    have u19 := (c777 h · u18 u10 u0)
    have u20 := (c1006 h · u18)
    have u21 := (c805 h u1 · u20)
    have u22 := (c808 h u21 · u2)
    have u23 := yes (c812 h u22 ·)
    have u24 := (c118 h u23 ·)
    have u25 := (c121 h u23 ·)
    have u26 := (c123 h u23 ·)
    have u27 := (c124 h u23 ·)
    have u28 := (c973 h u23 ·)
    have u29 := yes (c211 h · u24 u3)
    have u30 := (c460 h · u3 u25 a0 u26 u27)
    have u31 := (c302 h · u28 u7 u9 u8 u6 u5 u4)
    have u32 := (c459 h · u30 u7 u9 u8 u6 u5)
    have u33 := (c1007 h · u18)
    have u34 := yes (c781 h u10 u18 u19 u33 ·)
    have u35 := (c76 h u34 ·)
    have u36 := (c77 h u34 ·)
    have u37 := (c297 h u34 u31 u11 ·)
    have u38 := (c458 h u34 u32 u12 ·)
    have u39 := (c291 h · u37)
    have u40 := (c293 h · u37)
    have u41 := yes (c456 h u38 u40 ·)
    have u42 := yes (c440 h · u39)
    have u43 := yes (c677 h · u39)
    have u44 := (c678 h · u13 u39)
    have u45 := (c41 h · u41)
    have u46 := (c42 h · u41)
    have u47 := (c200 h u41 ·)
    have u48 := yes (c441 h u42 · u36)
    have u49 := yes (c680 h u43 · u36)
    have u50 := (c682 h u44 · u35 u36)
    have u51 := (c816 h · u45 u46 u14 u13 u39)
    have u52 := (c203 h u34 · u15 u47)
    have u53 := (c818 h u34 · u16 u51)
    have u54 := (c207 h · u29 u52)
    have u55 := (c914 h u50 · u48 u54)
    have u56 := yes (c685 h u49 u55 ·)
    have u57 := yes (c690 h u55 ·)
    have u58 := (c819 h u56 · u53)
    exact c822 h u57 u58

theorem c1009 : E m 3 1 2 → False :=
  by
    intro a0
    have u0 := yes (c1008 h ·)
    exact c122 h a0 u0

theorem c1010 : E m 3 2 4 → False :=
  by
    intro a0
    have u0 := yes (c1008 h ·)
    exact c126 h a0 u0

theorem c1011 : ¬ W m 502 3 2 → False :=
  by
    intro a0
    have u0 := (c1009 h ·)
    exact c812 h a0 u0

theorem c1012 : W m 486 3 2 → False :=
  by
    intro a0
    have u0 := (c1010 h ·)
    have u1 := (c1000 h ·)
    exact c673 h a0 u1 u0

theorem c1013 : W m 485 3 2 → False :=
  by
    intro a0
    have u0 := (c1010 h ·)
    have u1 := (c1000 h ·)
    exact c853 h a0 u1 u0

theorem c1014 : ¬ W m 502 2 2 → False :=
  by
    intro a0
    have u0 := yes (c1011 h ·)
    have u1 := (c959 h ·)
    exact c808 h a0 u0 u1

theorem c1015 : W m 486 2 2 → False :=
  by
    intro a0
    have u0 := (c1012 h ·)
    have u1 := (c960 h ·)
    have u2 := (c961 h ·)
    exact c669 h a0 u0 u1 u2

theorem c1016 : W m 485 2 2 → False :=
  by
    intro a0
    have u0 := (c1013 h ·)
    have u1 := yes (c958 h ·)
    exact c847 h u1 u0 a0

theorem c1017 : W m 485 2 0 → False :=
  by
    intro a0
    have u0 := (c1013 h ·)
    have u1 := yes (c958 h ·)
    exact c846 h u1 u0 a0

theorem c1018 : ¬ E m 1 1 2 → False :=
  by
    intro a0
    have u0 := yes (c1014 h ·)
    have u1 := (c996 h ·)
    exact c805 h u1 u0 a0

theorem c1019 : W m 486 1 1 → False :=
  by
    intro a0
    have u0 := (c1015 h ·)
    have u1 := yes (c1018 h ·)
    exact c661 h u1 u0 a0

theorem c1020 : W m 485 1 1 → False :=
  by
    intro a0
    have u0 := (c1016 h ·)
    have u1 := yes (c1018 h ·)
    exact c840 h u1 u0 a0

theorem c1021 : E m 1 0 1 → False :=
  by
    intro a0
    have u0 := yes (c1018 h ·)
    exact c46 h a0 u0

theorem c1022 : ¬ E m 0 1 4 → False :=
  by
    intro a0
    have u0 := (c1019 h ·)
    have u1 := (c987 h ·)
    have u2 := (c984 h ·)
    exact c657 h u0 u2 u1 a0

theorem c1023 : E m 0 0 1 → False :=
  by
    intro a0
    have u0 := (c1020 h ·)
    exact c829 h a0 u0

theorem c1024 : E m 0 0 4 → False :=
  by
    intro a0
    have u0 := yes (c1022 h ·)
    exact c36 h a0 u0

theorem c1025 : ¬ W m 497 1 0 → False :=
  by
    intro a0
    have u0 := (c1023 h ·)
    have u1 := (c986 h ·)
    have u2 := (c908 h ·)
    exact c574 h a0 u0 u2 u1

theorem c1026 : ¬ W m 485 1 0 → False :=
  by
    intro a0
    have u0 := (c1024 h ·)
    have u1 := (c986 h ·)
    have u2 := (c908 h ·)
    have u3 := (c1023 h ·)
    exact c834 h a0 u3 u2 u1 u0

theorem c1027 : ¬ E m 1 0 3 → False :=
  by
    intro a0
    have u0 := yes (c1025 h ·)
    have u1 := (c1003 h ·)
    have u2 := (c999 h ·)
    have u3 := (c1021 h ·)
    exact c584 h u0 u1 u3 u2 a0

theorem c1028 : False :=
  by
    have u0 := yes (c1027 h ·)
    have u1 := yes (c1026 h ·)
    have u2 := yes (c998 h ·)
    have u3 := (c1017 h ·)
    exact c838 h u0 u3 u1 u2

end DepthNineCase01

theorem Bounds.d9_prefix_01 : Bounds.d9_prefix_01.Statement := fun _ => DepthNineCase01.c1028
