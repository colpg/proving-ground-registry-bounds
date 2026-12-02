import Bounds.DepthNineStatements
open NinePrefix
namespace DepthNineCase23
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

private theorem finalYes {m : Layers} (h : (CompletesAt 23) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 23 x = r) (hi : i < 9) (one : outputOne x i) : W m r 4 i := by
  subst r
  exact (h x hx i hi).mpr one

private theorem finalNo {m : Layers} (h : (CompletesAt 23) m) {x r i : Nat} (hx : x < 512)
    (hr : startAt 23 x = r) (hi : i < 9) (zero : ¬ outputOne x i) : ¬ W m r 4 i := by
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
private theorem f0 (h : (CompletesAt 23) m) : W m 386 4 6 :=
  finalYes h (x := 131) (by decide) (by decide) (by decide) (by decide)

private theorem f1 (h : (CompletesAt 23) m) : ¬ W m 258 4 6 :=
  finalNo h (x := 257) (by decide) (by decide) (by decide) (by decide)

private theorem f2 (h : (CompletesAt 23) m) : W m 244 4 4 :=
  finalYes h (x := 94) (by decide) (by decide) (by decide) (by decide)

private theorem f3 (h : (CompletesAt 23) m) : W m 244 4 5 :=
  finalYes h (x := 94) (by decide) (by decide) (by decide) (by decide)

private theorem f4 (h : (CompletesAt 23) m) : W m 146 4 6 :=
  finalYes h (x := 146) (by decide) (by decide) (by decide) (by decide)

private theorem f5 (h : (CompletesAt 23) m) : W m 146 4 7 :=
  finalYes h (x := 146) (by decide) (by decide) (by decide) (by decide)

private theorem f6 (h : (CompletesAt 23) m) : W m 214 4 4 :=
  finalYes h (x := 214) (by decide) (by decide) (by decide) (by decide)

private theorem f7 (h : (CompletesAt 23) m) : W m 214 4 5 :=
  finalYes h (x := 214) (by decide) (by decide) (by decide) (by decide)

private theorem f8 (h : (CompletesAt 23) m) : W m 192 4 7 :=
  finalYes h (x := 6) (by decide) (by decide) (by decide) (by decide)

private theorem f9 (h : (CompletesAt 23) m) : ¬ W m 192 4 6 :=
  finalNo h (x := 6) (by decide) (by decide) (by decide) (by decide)

private theorem f10 (h : (CompletesAt 23) m) : ¬ W m 16 4 7 :=
  finalNo h (x := 16) (by decide) (by decide) (by decide) (by decide)

private theorem f11 (h : (CompletesAt 23) m) : W m 340 4 5 :=
  finalYes h (x := 85) (by decide) (by decide) (by decide) (by decide)

private theorem f12 (h : (CompletesAt 23) m) : W m 354 4 5 :=
  finalYes h (x := 269) (by decide) (by decide) (by decide) (by decide)

private theorem f13 (h : (CompletesAt 23) m) : W m 372 4 4 :=
  finalYes h (x := 93) (by decide) (by decide) (by decide) (by decide)

private theorem f14 (h : (CompletesAt 23) m) : W m 372 4 5 :=
  finalYes h (x := 93) (by decide) (by decide) (by decide) (by decide)

private theorem f15 (h : (CompletesAt 23) m) : W m 246 4 3 :=
  finalYes h (x := 222) (by decide) (by decide) (by decide) (by decide)

private theorem f16 (h : (CompletesAt 23) m) : W m 194 4 6 :=
  finalYes h (x := 134) (by decide) (by decide) (by decide) (by decide)

private theorem f17 (h : (CompletesAt 23) m) : W m 370 4 4 :=
  finalYes h (x := 285) (by decide) (by decide) (by decide) (by decide)

private theorem f18 (h : (CompletesAt 23) m) : W m 370 4 5 :=
  finalYes h (x := 285) (by decide) (by decide) (by decide) (by decide)

private theorem f19 (h : (CompletesAt 23) m) : W m 242 4 4 :=
  finalYes h (x := 158) (by decide) (by decide) (by decide) (by decide)

private theorem f20 (h : (CompletesAt 23) m) : W m 234 4 4 :=
  finalYes h (x := 174) (by decide) (by decide) (by decide) (by decide)

private theorem f21 (h : (CompletesAt 23) m) : W m 234 4 5 :=
  finalYes h (x := 174) (by decide) (by decide) (by decide) (by decide)

private theorem f22 (h : (CompletesAt 23) m) : W m 232 4 5 :=
  finalYes h (x := 46) (by decide) (by decide) (by decide) (by decide)

private theorem f23 (h : (CompletesAt 23) m) : W m 208 4 6 :=
  finalYes h (x := 22) (by decide) (by decide) (by decide) (by decide)

private theorem f24 (h : (CompletesAt 23) m) : W m 224 4 6 :=
  finalYes h (x := 14) (by decide) (by decide) (by decide) (by decide)

private theorem f25 (h : (CompletesAt 23) m) : ¬ W m 224 4 5 :=
  finalNo h (x := 14) (by decide) (by decide) (by decide) (by decide)

private theorem f26 (h : (CompletesAt 23) m) : W m 374 4 3 :=
  finalYes h (x := 349) (by decide) (by decide) (by decide) (by decide)

private theorem f27 (h : (CompletesAt 23) m) : ¬ W m 336 4 5 :=
  finalNo h (x := 21) (by decide) (by decide) (by decide) (by decide)

private theorem f28 (h : (CompletesAt 23) m) : W m 336 4 6 :=
  finalYes h (x := 21) (by decide) (by decide) (by decide) (by decide)

private theorem f29 (h : (CompletesAt 23) m) : ¬ W m 336 4 4 :=
  finalNo h (x := 21) (by decide) (by decide) (by decide) (by decide)

private theorem f30 (h : (CompletesAt 23) m) : W m 200 4 6 :=
  finalYes h (x := 42) (by decide) (by decide) (by decide) (by decide)

private theorem f31 (h : (CompletesAt 23) m) : W m 112 4 6 :=
  finalYes h (x := 28) (by decide) (by decide) (by decide) (by decide)

private theorem f32 (h : (CompletesAt 23) m) : ¬ W m 500 4 2 :=
  finalNo h (x := 95) (by decide) (by decide) (by decide) (by decide)

private theorem f33 (h : (CompletesAt 23) m) : ¬ W m 80 4 6 :=
  finalNo h (x := 20) (by decide) (by decide) (by decide) (by decide)

private theorem f34 (h : (CompletesAt 23) m) : W m 80 4 7 :=
  finalYes h (x := 20) (by decide) (by decide) (by decide) (by decide)

private theorem f35 (h : (CompletesAt 23) m) : W m 226 4 5 :=
  finalYes h (x := 142) (by decide) (by decide) (by decide) (by decide)

private theorem f36 (h : (CompletesAt 23) m) : W m 240 4 5 :=
  finalYes h (x := 30) (by decide) (by decide) (by decide) (by decide)

private theorem f37 (h : (CompletesAt 23) m) : W m 116 4 5 :=
  finalYes h (x := 92) (by decide) (by decide) (by decide) (by decide)

private theorem f38 (h : (CompletesAt 23) m) : W m 254 4 2 :=
  finalYes h (x := 254) (by decide) (by decide) (by decide) (by decide)

private theorem f39 (h : (CompletesAt 23) m) : W m 254 4 3 :=
  finalYes h (x := 254) (by decide) (by decide) (by decide) (by decide)

private theorem f40 (h : (CompletesAt 23) m) : W m 254 4 4 :=
  finalYes h (x := 254) (by decide) (by decide) (by decide) (by decide)

private theorem f41 (h : (CompletesAt 23) m) : W m 368 4 5 :=
  finalYes h (x := 29) (by decide) (by decide) (by decide) (by decide)

private theorem f42 (h : (CompletesAt 23) m) : ¬ W m 368 4 4 :=
  finalNo h (x := 29) (by decide) (by decide) (by decide) (by decide)

private theorem f43 (h : (CompletesAt 23) m) : ¬ W m 320 4 6 :=
  finalNo h (x := 5) (by decide) (by decide) (by decide) (by decide)

private theorem f44 (h : (CompletesAt 23) m) : W m 352 4 6 :=
  finalYes h (x := 13) (by decide) (by decide) (by decide) (by decide)

private theorem f45 (h : (CompletesAt 23) m) : ¬ W m 352 4 5 :=
  finalNo h (x := 13) (by decide) (by decide) (by decide) (by decide)

private theorem f46 (h : (CompletesAt 23) m) : W m 387 4 5 :=
  finalYes h (x := 387) (by decide) (by decide) (by decide) (by decide)

private theorem f47 (h : (CompletesAt 23) m) : ¬ W m 144 4 6 :=
  finalNo h (x := 18) (by decide) (by decide) (by decide) (by decide)

private theorem f48 (h : (CompletesAt 23) m) : ¬ W m 464 4 4 :=
  finalNo h (x := 23) (by decide) (by decide) (by decide) (by decide)

private theorem f49 (h : (CompletesAt 23) m) : W m 464 4 5 :=
  finalYes h (x := 23) (by decide) (by decide) (by decide) (by decide)

private theorem f50 (h : (CompletesAt 23) m) : W m 252 4 4 :=
  finalYes h (x := 126) (by decide) (by decide) (by decide) (by decide)

private theorem f51 (h : (CompletesAt 23) m) : W m 252 4 3 :=
  finalYes h (x := 126) (by decide) (by decide) (by decide) (by decide)

private theorem f52 (h : (CompletesAt 23) m) : ¬ W m 96 4 6 :=
  finalNo h (x := 12) (by decide) (by decide) (by decide) (by decide)

private theorem f53 (h : (CompletesAt 23) m) : W m 248 4 4 :=
  finalYes h (x := 62) (by decide) (by decide) (by decide) (by decide)

private theorem f54 (h : (CompletesAt 23) m) : W m 248 4 5 :=
  finalYes h (x := 62) (by decide) (by decide) (by decide) (by decide)

private theorem f55 (h : (CompletesAt 23) m) : W m 322 4 6 :=
  finalYes h (x := 261) (by decide) (by decide) (by decide) (by decide)

private theorem f56 (h : (CompletesAt 23) m) : ¬ W m 272 4 6 :=
  finalNo h (x := 17) (by decide) (by decide) (by decide) (by decide)

private theorem f57 (h : (CompletesAt 23) m) : ¬ W m 64 4 7 :=
  finalNo h (x := 4) (by decide) (by decide) (by decide) (by decide)

private theorem f58 (h : (CompletesAt 23) m) : W m 342 4 4 :=
  finalYes h (x := 341) (by decide) (by decide) (by decide) (by decide)

private theorem f59 (h : (CompletesAt 23) m) : W m 403 4 4 :=
  finalYes h (x := 403) (by decide) (by decide) (by decide) (by decide)

private theorem f60 (h : (CompletesAt 23) m) : ¬ W m 400 4 5 :=
  finalNo h (x := 19) (by decide) (by decide) (by decide) (by decide)

private theorem f61 (h : (CompletesAt 23) m) : ¬ W m 400 4 4 :=
  finalNo h (x := 19) (by decide) (by decide) (by decide) (by decide)

private theorem f62 (h : (CompletesAt 23) m) : W m 400 4 6 :=
  finalYes h (x := 19) (by decide) (by decide) (by decide) (by decide)

private theorem f63 (h : (CompletesAt 23) m) : ¬ W m 128 4 7 :=
  finalNo h (x := 2) (by decide) (by decide) (by decide) (by decide)

private theorem b0 {t : Nat} (lim : 1 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a1 : ¬ E m t 1 6) (a2 : ¬ E m t 2 6) (a3 : ¬ E m t 3 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h1 : m.partner t 6 ≠ 1 := fun v => a1 ((show E m t 6 1 from (edge m (by decide : 6 < 9)).mpr v))
  have h2 : m.partner t 6 ≠ 2 := fun v => a2 ((show E m t 6 2 from (edge m (by decide : 6 < 9)).mpr v))
  have h3 : m.partner t 6 ≠ 3 := fun v => a3 ((show E m t 6 3 from (edge m (by decide : 6 < 9)).mpr v))
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b1 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 7) (a7 : ¬ E m t 6 7) : False := by
  have h7 : m.partner t 6 ≠ 7 := fun v => a7 ((edge m (by decide : 6 < 9)).mpr v)
  omega

private theorem b2 {t : Nat} (lim : 2 ≤ m.partner t 3 ∧ m.partner t 3 < 3) (a2 : ¬ E m t 2 3) : False := by
  have h2 : m.partner t 3 ≠ 2 := fun v => a2 ((show E m t 3 2 from (edge m (by decide : 3 < 9)).mpr v))
  omega

private theorem b3 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 8) (a7 : ¬ E m t 6 7) (a8 : ¬ E m t 6 8) : False := by
  have h7 : m.partner t 6 ≠ 7 := fun v => a7 ((edge m (by decide : 6 < 9)).mpr v)
  have h8 : m.partner t 6 ≠ 8 := fun v => a8 ((edge m (by decide : 6 < 9)).mpr v)
  omega

private theorem b4 {t : Nat} (lim : 7 < m.partner t 7 ∧ m.partner t 7 ≤ 8) (a8 : ¬ E m t 7 8) : False := by
  have h8 : m.partner t 7 ≠ 8 := fun v => a8 ((edge m (by decide : 7 < 9)).mpr v)
  omega

private theorem b5 {t : Nat} (lim : 6 ≤ m.partner t 8 ∧ m.partner t 8 < 8) (a6 : ¬ E m t 6 8) (a7 : ¬ E m t 7 8) : False := by
  have h6 : m.partner t 8 ≠ 6 := fun v => a6 ((show E m t 8 6 from (edge m (by decide : 8 < 9)).mpr v))
  have h7 : m.partner t 8 ≠ 7 := fun v => a7 ((show E m t 8 7 from (edge m (by decide : 8 < 9)).mpr v))
  omega

private theorem b6 {t : Nat} (lim : 6 ≤ m.partner t 7 ∧ m.partner t 7 < 7) (a6 : ¬ E m t 6 7) : False := by
  have h6 : m.partner t 7 ≠ 6 := fun v => a6 ((show E m t 7 6 from (edge m (by decide : 7 < 9)).mpr v))
  omega

private theorem b7 {t : Nat} (lim : 8 < m.partner t 8 ∧ m.partner t 8 ≤ 8) : False := by
  omega

private theorem b8 {t : Nat} (lim : 6 ≤ m.partner t 6 ∧ m.partner t 6 < 6) : False := by
  omega

private theorem b9 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 8) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) (a8 : ¬ E m t 4 8) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  have h8 : m.partner t 4 ≠ 8 := fun v => a8 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b10 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 8) (a6 : ¬ E m t 5 6) (a7 : ¬ E m t 5 7) (a8 : ¬ E m t 5 8) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  have h7 : m.partner t 5 ≠ 7 := fun v => a7 ((edge m (by decide : 5 < 9)).mpr v)
  have h8 : m.partner t 5 ≠ 8 := fun v => a8 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b11 {t : Nat} (lim : 2 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a2 : ¬ E m t 2 6) (a3 : ¬ E m t 3 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h2 : m.partner t 6 ≠ 2 := fun v => a2 ((show E m t 6 2 from (edge m (by decide : 6 < 9)).mpr v))
  have h3 : m.partner t 6 ≠ 3 := fun v => a3 ((show E m t 6 3 from (edge m (by decide : 6 < 9)).mpr v))
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b12 {t : Nat} (lim : 1 ≤ m.partner t 7 ∧ m.partner t 7 < 7) (a1 : ¬ E m t 1 7) (a2 : ¬ E m t 2 7) (a3 : ¬ E m t 3 7) (a4 : ¬ E m t 4 7) (a5 : ¬ E m t 5 7) (a6 : ¬ E m t 6 7) : False := by
  have h1 : m.partner t 7 ≠ 1 := fun v => a1 ((show E m t 7 1 from (edge m (by decide : 7 < 9)).mpr v))
  have h2 : m.partner t 7 ≠ 2 := fun v => a2 ((show E m t 7 2 from (edge m (by decide : 7 < 9)).mpr v))
  have h3 : m.partner t 7 ≠ 3 := fun v => a3 ((show E m t 7 3 from (edge m (by decide : 7 < 9)).mpr v))
  have h4 : m.partner t 7 ≠ 4 := fun v => a4 ((show E m t 7 4 from (edge m (by decide : 7 < 9)).mpr v))
  have h5 : m.partner t 7 ≠ 5 := fun v => a5 ((show E m t 7 5 from (edge m (by decide : 7 < 9)).mpr v))
  have h6 : m.partner t 7 ≠ 6 := fun v => a6 ((show E m t 7 6 from (edge m (by decide : 7 < 9)).mpr v))
  omega

private theorem b13 {t : Nat} (lim : 2 ≤ m.partner t 7 ∧ m.partner t 7 < 7) (a2 : ¬ E m t 2 7) (a3 : ¬ E m t 3 7) (a4 : ¬ E m t 4 7) (a5 : ¬ E m t 5 7) (a6 : ¬ E m t 6 7) : False := by
  have h2 : m.partner t 7 ≠ 2 := fun v => a2 ((show E m t 7 2 from (edge m (by decide : 7 < 9)).mpr v))
  have h3 : m.partner t 7 ≠ 3 := fun v => a3 ((show E m t 7 3 from (edge m (by decide : 7 < 9)).mpr v))
  have h4 : m.partner t 7 ≠ 4 := fun v => a4 ((show E m t 7 4 from (edge m (by decide : 7 < 9)).mpr v))
  have h5 : m.partner t 7 ≠ 5 := fun v => a5 ((show E m t 7 5 from (edge m (by decide : 7 < 9)).mpr v))
  have h6 : m.partner t 7 ≠ 6 := fun v => a6 ((show E m t 7 6 from (edge m (by decide : 7 < 9)).mpr v))
  omega

private theorem b14 {t : Nat} (lim : 2 ≤ m.partner t 2 ∧ m.partner t 2 < 2) : False := by
  omega

private theorem b15 {t : Nat} (lim : 2 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a2 : ¬ E m t 2 4) (a3 : ¬ E m t 3 4) : False := by
  have h2 : m.partner t 4 ≠ 2 := fun v => a2 ((show E m t 4 2 from (edge m (by decide : 4 < 9)).mpr v))
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b16 {t : Nat} (lim : 3 ≤ m.partner t 4 ∧ m.partner t 4 < 4) (a3 : ¬ E m t 3 4) : False := by
  have h3 : m.partner t 4 ≠ 3 := fun v => a3 ((show E m t 4 3 from (edge m (by decide : 4 < 9)).mpr v))
  omega

private theorem b17 {t : Nat} (lim : 3 ≤ m.partner t 8 ∧ m.partner t 8 < 8) (a3 : ¬ E m t 3 8) (a4 : ¬ E m t 4 8) (a5 : ¬ E m t 5 8) (a6 : ¬ E m t 6 8) (a7 : ¬ E m t 7 8) : False := by
  have h3 : m.partner t 8 ≠ 3 := fun v => a3 ((show E m t 8 3 from (edge m (by decide : 8 < 9)).mpr v))
  have h4 : m.partner t 8 ≠ 4 := fun v => a4 ((show E m t 8 4 from (edge m (by decide : 8 < 9)).mpr v))
  have h5 : m.partner t 8 ≠ 5 := fun v => a5 ((show E m t 8 5 from (edge m (by decide : 8 < 9)).mpr v))
  have h6 : m.partner t 8 ≠ 6 := fun v => a6 ((show E m t 8 6 from (edge m (by decide : 8 < 9)).mpr v))
  have h7 : m.partner t 8 ≠ 7 := fun v => a7 ((show E m t 8 7 from (edge m (by decide : 8 < 9)).mpr v))
  omega

private theorem b18 {t : Nat} (lim : 3 ≤ m.partner t 7 ∧ m.partner t 7 < 7) (a3 : ¬ E m t 3 7) (a4 : ¬ E m t 4 7) (a5 : ¬ E m t 5 7) (a6 : ¬ E m t 6 7) : False := by
  have h3 : m.partner t 7 ≠ 3 := fun v => a3 ((show E m t 7 3 from (edge m (by decide : 7 < 9)).mpr v))
  have h4 : m.partner t 7 ≠ 4 := fun v => a4 ((show E m t 7 4 from (edge m (by decide : 7 < 9)).mpr v))
  have h5 : m.partner t 7 ≠ 5 := fun v => a5 ((show E m t 7 5 from (edge m (by decide : 7 < 9)).mpr v))
  have h6 : m.partner t 7 ≠ 6 := fun v => a6 ((show E m t 7 6 from (edge m (by decide : 7 < 9)).mpr v))
  omega

private theorem b19 {t : Nat} (lim : 4 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a4 : ¬ E m t 4 5) : False := by
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b20 {t : Nat} (lim : 4 ≤ m.partner t 8 ∧ m.partner t 8 < 8) (a4 : ¬ E m t 4 8) (a5 : ¬ E m t 5 8) (a6 : ¬ E m t 6 8) (a7 : ¬ E m t 7 8) : False := by
  have h4 : m.partner t 8 ≠ 4 := fun v => a4 ((show E m t 8 4 from (edge m (by decide : 8 < 9)).mpr v))
  have h5 : m.partner t 8 ≠ 5 := fun v => a5 ((show E m t 8 5 from (edge m (by decide : 8 < 9)).mpr v))
  have h6 : m.partner t 8 ≠ 6 := fun v => a6 ((show E m t 8 6 from (edge m (by decide : 8 < 9)).mpr v))
  have h7 : m.partner t 8 ≠ 7 := fun v => a7 ((show E m t 8 7 from (edge m (by decide : 8 < 9)).mpr v))
  omega

private theorem b21 {t : Nat} (lim : 4 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b22 {t : Nat} (lim : 4 ≤ m.partner t 7 ∧ m.partner t 7 < 7) (a4 : ¬ E m t 4 7) (a5 : ¬ E m t 5 7) (a6 : ¬ E m t 6 7) : False := by
  have h4 : m.partner t 7 ≠ 4 := fun v => a4 ((show E m t 7 4 from (edge m (by decide : 7 < 9)).mpr v))
  have h5 : m.partner t 7 ≠ 5 := fun v => a5 ((show E m t 7 5 from (edge m (by decide : 7 < 9)).mpr v))
  have h6 : m.partner t 7 ≠ 6 := fun v => a6 ((show E m t 7 6 from (edge m (by decide : 7 < 9)).mpr v))
  omega

private theorem b23 {t : Nat} (lim : 5 ≤ m.partner t 8 ∧ m.partner t 8 < 8) (a5 : ¬ E m t 5 8) (a6 : ¬ E m t 6 8) (a7 : ¬ E m t 7 8) : False := by
  have h5 : m.partner t 8 ≠ 5 := fun v => a5 ((show E m t 8 5 from (edge m (by decide : 8 < 9)).mpr v))
  have h6 : m.partner t 8 ≠ 6 := fun v => a6 ((show E m t 8 6 from (edge m (by decide : 8 < 9)).mpr v))
  have h7 : m.partner t 8 ≠ 7 := fun v => a7 ((show E m t 8 7 from (edge m (by decide : 8 < 9)).mpr v))
  omega

private theorem b24 {t : Nat} (lim : 5 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a5 : ¬ E m t 5 6) : False := by
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b25 {t : Nat} (lim : 5 ≤ m.partner t 7 ∧ m.partner t 7 < 7) (a5 : ¬ E m t 5 7) (a6 : ¬ E m t 6 7) : False := by
  have h5 : m.partner t 7 ≠ 5 := fun v => a5 ((show E m t 7 5 from (edge m (by decide : 7 < 9)).mpr v))
  have h6 : m.partner t 7 ≠ 6 := fun v => a6 ((show E m t 7 6 from (edge m (by decide : 7 < 9)).mpr v))
  omega

private theorem b26 {t : Nat} (lim : 5 ≤ m.partner t 5 ∧ m.partner t 5 < 5) : False := by
  omega

private theorem b27 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 7) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) (a7 : ¬ E m t 4 7) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  have h7 : m.partner t 4 ≠ 7 := fun v => a7 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b28 {t : Nat} (lim : 3 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b29 {t : Nat} (lim : 2 < m.partner t 2 ∧ m.partner t 2 ≤ 3) (a3 : ¬ E m t 2 3) : False := by
  have h3 : m.partner t 2 ≠ 3 := fun v => a3 ((edge m (by decide : 2 < 9)).mpr v)
  omega

private theorem b30 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 7) (a6 : ¬ E m t 5 6) (a7 : ¬ E m t 5 7) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  have h7 : m.partner t 5 ≠ 7 := fun v => a7 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b31 {t : Nat} (lim : 0 ≤ m.partner t 6 ∧ m.partner t 6 < 6) (a0 : ¬ E m t 0 6) (a1 : ¬ E m t 1 6) (a2 : ¬ E m t 2 6) (a3 : ¬ E m t 3 6) (a4 : ¬ E m t 4 6) (a5 : ¬ E m t 5 6) : False := by
  have h0 : m.partner t 6 ≠ 0 := fun v => a0 ((show E m t 6 0 from (edge m (by decide : 6 < 9)).mpr v))
  have h1 : m.partner t 6 ≠ 1 := fun v => a1 ((show E m t 6 1 from (edge m (by decide : 6 < 9)).mpr v))
  have h2 : m.partner t 6 ≠ 2 := fun v => a2 ((show E m t 6 2 from (edge m (by decide : 6 < 9)).mpr v))
  have h3 : m.partner t 6 ≠ 3 := fun v => a3 ((show E m t 6 3 from (edge m (by decide : 6 < 9)).mpr v))
  have h4 : m.partner t 6 ≠ 4 := fun v => a4 ((show E m t 6 4 from (edge m (by decide : 6 < 9)).mpr v))
  have h5 : m.partner t 6 ≠ 5 := fun v => a5 ((show E m t 6 5 from (edge m (by decide : 6 < 9)).mpr v))
  omega

private theorem b32 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 5) (a5 : ¬ E m t 4 5) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b33 {t : Nat} (lim : 2 ≤ m.partner t 8 ∧ m.partner t 8 < 8) (a2 : ¬ E m t 2 8) (a3 : ¬ E m t 3 8) (a4 : ¬ E m t 4 8) (a5 : ¬ E m t 5 8) (a6 : ¬ E m t 6 8) (a7 : ¬ E m t 7 8) : False := by
  have h2 : m.partner t 8 ≠ 2 := fun v => a2 ((show E m t 8 2 from (edge m (by decide : 8 < 9)).mpr v))
  have h3 : m.partner t 8 ≠ 3 := fun v => a3 ((show E m t 8 3 from (edge m (by decide : 8 < 9)).mpr v))
  have h4 : m.partner t 8 ≠ 4 := fun v => a4 ((show E m t 8 4 from (edge m (by decide : 8 < 9)).mpr v))
  have h5 : m.partner t 8 ≠ 5 := fun v => a5 ((show E m t 8 5 from (edge m (by decide : 8 < 9)).mpr v))
  have h6 : m.partner t 8 ≠ 6 := fun v => a6 ((show E m t 8 6 from (edge m (by decide : 8 < 9)).mpr v))
  have h7 : m.partner t 8 ≠ 7 := fun v => a7 ((show E m t 8 7 from (edge m (by decide : 8 < 9)).mpr v))
  omega

private theorem b34 {t : Nat} (lim : 1 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a1 : ¬ E m t 1 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h1 : m.partner t 5 ≠ 1 := fun v => a1 ((show E m t 5 1 from (edge m (by decide : 5 < 9)).mpr v))
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b35 {t : Nat} (lim : 0 ≤ m.partner t 5 ∧ m.partner t 5 < 5) (a0 : ¬ E m t 0 5) (a1 : ¬ E m t 1 5) (a2 : ¬ E m t 2 5) (a3 : ¬ E m t 3 5) (a4 : ¬ E m t 4 5) : False := by
  have h0 : m.partner t 5 ≠ 0 := fun v => a0 ((show E m t 5 0 from (edge m (by decide : 5 < 9)).mpr v))
  have h1 : m.partner t 5 ≠ 1 := fun v => a1 ((show E m t 5 1 from (edge m (by decide : 5 < 9)).mpr v))
  have h2 : m.partner t 5 ≠ 2 := fun v => a2 ((show E m t 5 2 from (edge m (by decide : 5 < 9)).mpr v))
  have h3 : m.partner t 5 ≠ 3 := fun v => a3 ((show E m t 5 3 from (edge m (by decide : 5 < 9)).mpr v))
  have h4 : m.partner t 5 ≠ 4 := fun v => a4 ((show E m t 5 4 from (edge m (by decide : 5 < 9)).mpr v))
  omega

private theorem b36 {t : Nat} (lim : 4 < m.partner t 4 ∧ m.partner t 4 ≤ 6) (a5 : ¬ E m t 4 5) (a6 : ¬ E m t 4 6) : False := by
  have h5 : m.partner t 4 ≠ 5 := fun v => a5 ((edge m (by decide : 4 < 9)).mpr v)
  have h6 : m.partner t 4 ≠ 6 := fun v => a6 ((edge m (by decide : 4 < 9)).mpr v)
  omega

private theorem b37 {t : Nat} (lim : 4 ≤ m.partner t 4 ∧ m.partner t 4 < 4) : False := by
  omega

private theorem b38 {t : Nat} (lim : 5 < m.partner t 5 ∧ m.partner t 5 ≤ 6) (a6 : ¬ E m t 5 6) : False := by
  have h6 : m.partner t 5 ≠ 6 := fun v => a6 ((edge m (by decide : 5 < 9)).mpr v)
  omega

private theorem b39 {t : Nat} (lim : 6 < m.partner t 6 ∧ m.partner t 6 ≤ 6) : False := by
  omega

private theorem b40 {t : Nat} (lim : 7 ≤ m.partner t 8 ∧ m.partner t 8 < 8) (a7 : ¬ E m t 7 8) : False := by
  have h7 : m.partner t 8 ≠ 7 := fun v => a7 ((show E m t 8 7 from (edge m (by decide : 8 < 9)).mpr v))
  omega

private theorem b41 {t : Nat} (lim : 7 ≤ m.partner t 7 ∧ m.partner t 7 < 7) : False := by
  omega

variable (h : (CompletesAt 23) m)
include h

theorem c0 : E m 0 4 5 → E m 0 4 7 → False :=
  fun a0 a1 => X 4 5 7 0 lt49 (by decide) a0 a1

theorem c1 : E m 0 4 5 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 5 8 0 lt49 (by decide) a0 a1

theorem c2 : E m 0 4 6 → E m 0 4 8 → False :=
  fun a0 a1 => X 4 6 8 0 lt49 (by decide) a0 a1

theorem c3 : E m 0 0 5 → E m 0 5 8 → False :=
  fun a0 a1 => X 5 0 8 0 lt59 (by decide) a0 a1

theorem c4 : E m 0 1 5 → E m 0 5 8 → False :=
  fun a0 a1 => X 5 1 8 0 lt59 (by decide) a0 a1

theorem c5 : E m 0 2 5 → E m 0 5 8 → False :=
  fun a0 a1 => X 5 2 8 0 lt59 (by decide) a0 a1

theorem c6 : E m 0 3 5 → E m 0 5 8 → False :=
  fun a0 a1 => X 5 3 8 0 lt59 (by decide) a0 a1

theorem c7 : E m 0 4 5 → E m 0 5 7 → False :=
  fun a0 a1 => X 5 4 7 0 lt59 (by decide) a0 a1

theorem c8 : E m 0 4 5 → E m 0 5 8 → False :=
  fun a0 a1 => X 5 4 8 0 lt59 (by decide) a0 a1

theorem c9 : E m 0 5 6 → E m 0 5 8 → False :=
  fun a0 a1 => X 5 6 8 0 lt59 (by decide) a0 a1

theorem c10 : E m 0 5 7 → E m 0 5 8 → False :=
  fun a0 a1 => X 5 7 8 0 lt59 (by decide) a0 a1

theorem c11 : E m 0 0 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 0 7 0 lt69 (by decide) a0 a1

theorem c12 : E m 0 1 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 1 7 0 lt69 (by decide) a0 a1

theorem c13 : E m 0 2 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 2 7 0 lt69 (by decide) a0 a1

theorem c14 : E m 0 3 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 3 7 0 lt69 (by decide) a0 a1

theorem c15 : E m 0 4 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 4 7 0 lt69 (by decide) a0 a1

theorem c16 : E m 0 4 6 → E m 0 6 8 → False :=
  fun a0 a1 => X 6 4 8 0 lt69 (by decide) a0 a1

theorem c17 : E m 0 5 6 → E m 0 6 7 → False :=
  fun a0 a1 => X 6 5 7 0 lt69 (by decide) a0 a1

theorem c18 : E m 0 5 6 → E m 0 6 8 → False :=
  fun a0 a1 => X 6 5 8 0 lt69 (by decide) a0 a1

theorem c19 : E m 0 6 7 → E m 0 6 8 → False :=
  fun a0 a1 => X 6 7 8 0 lt69 (by decide) a0 a1

theorem c20 : E m 0 1 7 → E m 0 7 8 → False :=
  fun a0 a1 => X 7 1 8 0 lt79 (by decide) a0 a1

theorem c21 : E m 0 2 7 → E m 0 7 8 → False :=
  fun a0 a1 => X 7 2 8 0 lt79 (by decide) a0 a1

theorem c22 : E m 0 3 7 → E m 0 7 8 → False :=
  fun a0 a1 => X 7 3 8 0 lt79 (by decide) a0 a1

theorem c23 : E m 0 4 7 → E m 0 5 7 → False :=
  fun a0 a1 => X 7 4 5 0 lt79 (by decide) a0 a1

theorem c24 : E m 0 4 7 → E m 0 6 7 → False :=
  fun a0 a1 => X 7 4 6 0 lt79 (by decide) a0 a1

theorem c25 : E m 0 4 7 → E m 0 7 8 → False :=
  fun a0 a1 => X 7 4 8 0 lt79 (by decide) a0 a1

theorem c26 : E m 0 5 7 → E m 0 6 7 → False :=
  fun a0 a1 => X 7 5 6 0 lt79 (by decide) a0 a1

theorem c27 : E m 0 5 7 → E m 0 7 8 → False :=
  fun a0 a1 => X 7 5 8 0 lt79 (by decide) a0 a1

theorem c28 : E m 0 6 7 → E m 0 7 8 → False :=
  fun a0 a1 => X 7 6 8 0 lt79 (by decide) a0 a1

theorem c29 : E m 0 4 8 → E m 0 6 8 → False :=
  fun a0 a1 => X 8 4 6 0 lt89 (by decide) a0 a1

theorem c30 : E m 0 4 8 → E m 0 7 8 → False :=
  fun a0 a1 => X 8 4 7 0 lt89 (by decide) a0 a1

theorem c31 : E m 0 6 8 → E m 0 7 8 → False :=
  fun a0 a1 => X 8 6 7 0 lt89 (by decide) a0 a1

theorem c32 : E m 1 4 5 → E m 1 4 6 → False :=
  fun a0 a1 => X 4 5 6 1 lt49 (by decide) a0 a1

theorem c33 : E m 1 4 5 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 5 7 1 lt49 (by decide) a0 a1

theorem c34 : E m 1 4 6 → E m 1 4 7 → False :=
  fun a0 a1 => X 4 6 7 1 lt49 (by decide) a0 a1

theorem c35 : E m 1 4 7 → E m 1 4 8 → False :=
  fun a0 a1 => X 4 7 8 1 lt49 (by decide) a0 a1

theorem c36 : E m 1 4 5 → E m 1 5 6 → False :=
  fun a0 a1 => X 5 4 6 1 lt59 (by decide) a0 a1

theorem c37 : E m 1 5 6 → E m 1 5 7 → False :=
  fun a0 a1 => X 5 6 7 1 lt59 (by decide) a0 a1

theorem c38 : E m 1 5 6 → E m 1 5 8 → False :=
  fun a0 a1 => X 5 6 8 1 lt59 (by decide) a0 a1

theorem c39 : E m 1 0 6 → E m 1 6 8 → False :=
  fun a0 a1 => X 6 0 8 1 lt69 (by decide) a0 a1

theorem c40 : E m 1 1 6 → E m 1 6 8 → False :=
  fun a0 a1 => X 6 1 8 1 lt69 (by decide) a0 a1

theorem c41 : E m 1 2 6 → E m 1 6 8 → False :=
  fun a0 a1 => X 6 2 8 1 lt69 (by decide) a0 a1

theorem c42 : E m 1 3 6 → E m 1 6 8 → False :=
  fun a0 a1 => X 6 3 8 1 lt69 (by decide) a0 a1

theorem c43 : E m 1 4 6 → E m 1 6 7 → False :=
  fun a0 a1 => X 6 4 7 1 lt69 (by decide) a0 a1

theorem c44 : E m 1 4 6 → E m 1 6 8 → False :=
  fun a0 a1 => X 6 4 8 1 lt69 (by decide) a0 a1

theorem c45 : E m 1 5 6 → E m 1 6 7 → False :=
  fun a0 a1 => X 6 5 7 1 lt69 (by decide) a0 a1

theorem c46 : E m 1 5 6 → E m 1 6 8 → False :=
  fun a0 a1 => X 6 5 8 1 lt69 (by decide) a0 a1

theorem c47 : E m 1 6 7 → E m 1 6 8 → False :=
  fun a0 a1 => X 6 7 8 1 lt69 (by decide) a0 a1

theorem c48 : E m 1 1 7 → E m 1 7 8 → False :=
  fun a0 a1 => X 7 1 8 1 lt79 (by decide) a0 a1

theorem c49 : E m 1 2 7 → E m 1 7 8 → False :=
  fun a0 a1 => X 7 2 8 1 lt79 (by decide) a0 a1

theorem c50 : E m 1 3 7 → E m 1 7 8 → False :=
  fun a0 a1 => X 7 3 8 1 lt79 (by decide) a0 a1

theorem c51 : E m 1 4 7 → E m 1 7 8 → False :=
  fun a0 a1 => X 7 4 8 1 lt79 (by decide) a0 a1

theorem c52 : E m 1 5 7 → E m 1 7 8 → False :=
  fun a0 a1 => X 7 5 8 1 lt79 (by decide) a0 a1

theorem c53 : E m 1 6 7 → E m 1 7 8 → False :=
  fun a0 a1 => X 7 6 8 1 lt79 (by decide) a0 a1

theorem c54 : E m 1 5 8 → E m 1 6 8 → False :=
  fun a0 a1 => X 8 5 6 1 lt89 (by decide) a0 a1

theorem c55 : E m 1 5 8 → E m 1 7 8 → False :=
  fun a0 a1 => X 8 5 7 1 lt89 (by decide) a0 a1

theorem c56 : E m 1 6 8 → E m 1 7 8 → False :=
  fun a0 a1 => X 8 6 7 1 lt89 (by decide) a0 a1

theorem c57 : E m 2 4 5 → E m 2 4 6 → False :=
  fun a0 a1 => X 4 5 6 2 lt49 (by decide) a0 a1

theorem c58 : E m 2 4 5 → E m 2 4 7 → False :=
  fun a0 a1 => X 4 5 7 2 lt49 (by decide) a0 a1

theorem c59 : E m 2 4 5 → E m 2 5 6 → False :=
  fun a0 a1 => X 5 4 6 2 lt59 (by decide) a0 a1

theorem c60 : E m 2 4 5 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 4 7 2 lt59 (by decide) a0 a1

theorem c61 : E m 2 5 6 → E m 2 5 7 → False :=
  fun a0 a1 => X 5 6 7 2 lt59 (by decide) a0 a1

theorem c62 : E m 2 0 6 → E m 2 6 8 → False :=
  fun a0 a1 => X 6 0 8 2 lt69 (by decide) a0 a1

theorem c63 : E m 2 1 6 → E m 2 6 8 → False :=
  fun a0 a1 => X 6 1 8 2 lt69 (by decide) a0 a1

theorem c64 : E m 2 2 6 → E m 2 6 8 → False :=
  fun a0 a1 => X 6 2 8 2 lt69 (by decide) a0 a1

theorem c65 : E m 2 3 6 → E m 2 6 8 → False :=
  fun a0 a1 => X 6 3 8 2 lt69 (by decide) a0 a1

theorem c66 : E m 2 4 6 → E m 2 5 6 → False :=
  fun a0 a1 => X 6 4 5 2 lt69 (by decide) a0 a1

theorem c67 : E m 2 4 6 → E m 2 6 7 → False :=
  fun a0 a1 => X 6 4 7 2 lt69 (by decide) a0 a1

theorem c68 : E m 2 4 6 → E m 2 6 8 → False :=
  fun a0 a1 => X 6 4 8 2 lt69 (by decide) a0 a1

theorem c69 : E m 2 5 6 → E m 2 6 7 → False :=
  fun a0 a1 => X 6 5 7 2 lt69 (by decide) a0 a1

theorem c70 : E m 2 5 6 → E m 2 6 8 → False :=
  fun a0 a1 => X 6 5 8 2 lt69 (by decide) a0 a1

theorem c71 : E m 2 6 7 → E m 2 6 8 → False :=
  fun a0 a1 => X 6 7 8 2 lt69 (by decide) a0 a1

theorem c72 : E m 2 1 7 → E m 2 7 8 → False :=
  fun a0 a1 => X 7 1 8 2 lt79 (by decide) a0 a1

theorem c73 : E m 2 2 7 → E m 2 7 8 → False :=
  fun a0 a1 => X 7 2 8 2 lt79 (by decide) a0 a1

theorem c74 : E m 2 3 7 → E m 2 7 8 → False :=
  fun a0 a1 => X 7 3 8 2 lt79 (by decide) a0 a1

theorem c75 : E m 2 4 7 → E m 2 5 7 → False :=
  fun a0 a1 => X 7 4 5 2 lt79 (by decide) a0 a1

theorem c76 : E m 2 4 7 → E m 2 7 8 → False :=
  fun a0 a1 => X 7 4 8 2 lt79 (by decide) a0 a1

theorem c77 : E m 2 5 7 → E m 2 7 8 → False :=
  fun a0 a1 => X 7 5 8 2 lt79 (by decide) a0 a1

theorem c78 : E m 2 6 7 → E m 2 7 8 → False :=
  fun a0 a1 => X 7 6 8 2 lt79 (by decide) a0 a1

theorem c79 : E m 2 5 8 → E m 2 6 8 → False :=
  fun a0 a1 => X 8 5 6 2 lt89 (by decide) a0 a1

theorem c80 : E m 2 6 8 → E m 2 7 8 → False :=
  fun a0 a1 => X 8 6 7 2 lt89 (by decide) a0 a1

theorem c81 : E m 3 2 3 → E m 3 2 4 → False :=
  fun a0 a1 => X 2 3 4 3 lt29 (by decide) a0 a1

theorem c82 : E m 3 4 5 → E m 3 4 6 → False :=
  fun a0 a1 => X 4 5 6 3 lt49 (by decide) a0 a1

theorem c83 : E m 3 4 5 → E m 3 5 6 → False :=
  fun a0 a1 => X 5 4 6 3 lt59 (by decide) a0 a1

theorem c84 : E m 3 4 5 → E m 3 5 7 → False :=
  fun a0 a1 => X 5 4 7 3 lt59 (by decide) a0 a1

theorem c85 : E m 3 4 5 → E m 3 5 8 → False :=
  fun a0 a1 => X 5 4 8 3 lt59 (by decide) a0 a1

theorem c86 : E m 3 1 6 → E m 3 6 7 → False :=
  fun a0 a1 => X 6 1 7 3 lt69 (by decide) a0 a1

theorem c87 : E m 3 2 6 → E m 3 6 7 → False :=
  fun a0 a1 => X 6 2 7 3 lt69 (by decide) a0 a1

theorem c88 : E m 3 3 6 → E m 3 6 7 → False :=
  fun a0 a1 => X 6 3 7 3 lt69 (by decide) a0 a1

theorem c89 : E m 3 4 6 → E m 3 6 7 → False :=
  fun a0 a1 => X 6 4 7 3 lt69 (by decide) a0 a1

theorem c90 : E m 3 5 6 → E m 3 6 7 → False :=
  fun a0 a1 => X 6 5 7 3 lt69 (by decide) a0 a1

theorem c91 : E m 3 5 6 → E m 3 6 8 → False :=
  fun a0 a1 => X 6 5 8 3 lt69 (by decide) a0 a1

theorem c92 : E m 3 4 7 → E m 3 6 7 → False :=
  fun a0 a1 => X 7 4 6 3 lt79 (by decide) a0 a1

theorem c93 : E m 3 5 7 → E m 3 6 7 → False :=
  fun a0 a1 => X 7 5 6 3 lt79 (by decide) a0 a1

theorem c94 : E m 3 6 7 → E m 3 7 8 → False :=
  fun a0 a1 => X 7 6 8 3 lt79 (by decide) a0 a1

theorem c95 : E m 3 6 8 → E m 3 7 8 → False :=
  fun a0 a1 => X 8 6 7 3 lt89 (by decide) a0 a1

theorem c96 : E m 0 4 6 → W m 386 1 4 → False :=
  fun a0 a1 => G0 386 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c97 : E m 0 4 6 → W m 386 1 6 → False :=
  fun a0 a1 => G5 386 0 4 6 lt46 lt69 a0 a1 bitZero bitZero

theorem c98 : E m 1 4 5 → W m 386 2 4 → ¬ W m 386 1 4 → False :=
  fun a0 a1 a2 => G0 386 1 4 5 lt45 lt59 a0 a1 a2

theorem c99 : ¬ W m 386 1 6 → W m 386 2 6 → ¬ E m 1 1 6 → ¬ E m 1 2 6 → ¬ E m 1 3 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b0 (t := 1) (rises (r := 386) (i := 6) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c100 : E m 2 4 6 → W m 386 3 6 → ¬ W m 386 2 4 → ¬ W m 386 2 6 → False :=
  fun a0 a1 a2 a3 => G5 386 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c101 : ¬ W m 386 3 6 → ¬ E m 3 1 6 → ¬ E m 3 2 6 → ¬ E m 3 3 6 → ¬ E m 3 4 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b0 (t := 3) (rises (r := 386) (i := 6) (b := 1) (by decide) (by decide) a0 (f0 h)) a1 a2 a3 a4 a5

theorem c102 : E m 0 1 6 → ¬ W m 258 1 6 → False :=
  fun a0 a1 => G3 258 0 1 6 lt16 lt69 a0 a1 rfl

theorem c103 : W m 258 1 6 → ¬ W m 258 2 6 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 => b1 (t := 1) (drops (r := 258) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c104 : W m 258 2 6 → ¬ W m 258 3 6 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 => b1 (t := 2) (drops (r := 258) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c105 : E m 3 5 6 → W m 258 3 6 → False :=
  fun a0 a1 => G4 258 3 5 6 lt56 lt69 a0 (f1 h) a1

theorem c106 : W m 258 3 6 → ¬ E m 3 6 7 → False :=
  fun a0 a1 => b1 (t := 3) (drops (r := 258) (i := 6) (b := 7) (by decide) (by decide) a0 (f1 h)) a1

theorem c107 : E m 0 3 8 → W m 244 1 8 → False :=
  fun a0 a1 => G5 244 0 3 8 lt38 lt89 a0 a1 bitZero bitZero

theorem c108 : E m 0 5 8 → W m 244 1 5 → False :=
  fun a0 a1 => G1 244 0 5 8 lt58 lt89 a0 a1 bitZero

theorem c109 : E m 0 6 8 → W m 244 1 6 → False :=
  fun a0 a1 => G1 244 0 6 8 lt68 lt89 a0 a1 bitZero

theorem c110 : E m 0 7 8 → W m 244 1 7 → False :=
  fun a0 a1 => G1 244 0 7 8 lt78 lt89 a0 a1 bitZero

theorem c111 : W m 244 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b2 (t := 0) (rises (r := 244) (i := 3) (b := 2) (by decide) (by decide) bitZero a0) a1

theorem c112 : E m 1 3 7 → W m 244 2 7 → ¬ W m 244 1 3 → ¬ W m 244 1 7 → False :=
  fun a0 a1 a2 a3 => G5 244 1 3 7 lt37 lt79 a0 a1 a2 a3

theorem c113 : E m 1 5 6 → W m 244 2 5 → ¬ W m 244 1 5 → False :=
  fun a0 a1 a2 => G0 244 1 5 6 lt56 lt69 a0 a1 a2

theorem c114 : E m 1 5 7 → W m 244 2 5 → ¬ W m 244 1 7 → False :=
  fun a0 a1 a2 => G1 244 1 5 7 lt57 lt79 a0 a1 a2

theorem c115 : E m 1 6 7 → W m 244 2 6 → ¬ W m 244 1 6 → False :=
  fun a0 a1 a2 => G0 244 1 6 7 lt67 lt79 a0 a1 a2

theorem c116 : E m 1 6 7 → W m 244 2 6 → ¬ W m 244 1 7 → False :=
  fun a0 a1 a2 => G1 244 1 6 7 lt67 lt79 a0 a1 a2

theorem c117 : E m 1 6 8 → W m 244 2 6 → ¬ W m 244 1 8 → False :=
  fun a0 a1 a2 => G1 244 1 6 8 lt68 lt89 a0 a1 a2

theorem c118 : E m 1 7 8 → W m 244 2 7 → ¬ W m 244 1 8 → False :=
  fun a0 a1 a2 => G1 244 1 7 8 lt78 lt89 a0 a1 a2

theorem c119 : E m 2 4 5 → W m 244 3 4 → ¬ W m 244 2 5 → False :=
  fun a0 a1 a2 => G1 244 2 4 5 lt45 lt59 a0 a1 a2

theorem c120 : E m 2 5 6 → W m 244 3 5 → ¬ W m 244 2 5 → False :=
  fun a0 a1 a2 => G0 244 2 5 6 lt56 lt69 a0 a1 a2

theorem c121 : E m 2 5 6 → W m 244 3 5 → ¬ W m 244 2 6 → False :=
  fun a0 a1 a2 => G1 244 2 5 6 lt56 lt69 a0 a1 a2

theorem c122 : E m 2 5 7 → W m 244 3 5 → ¬ W m 244 2 5 → False :=
  fun a0 a1 a2 => G0 244 2 5 7 lt57 lt79 a0 a1 a2

theorem c123 : E m 2 5 7 → W m 244 3 5 → ¬ W m 244 2 7 → False :=
  fun a0 a1 a2 => G1 244 2 5 7 lt57 lt79 a0 a1 a2

theorem c124 : E m 2 6 7 → W m 244 3 6 → ¬ W m 244 2 7 → False :=
  fun a0 a1 a2 => G1 244 2 6 7 lt67 lt79 a0 a1 a2

theorem c125 : E m 3 4 5 → ¬ W m 244 3 4 → False :=
  fun a0 a1 => G0 244 3 4 5 lt45 lt59 a0 (f2 h) a1

theorem c126 : E m 3 4 5 → ¬ W m 244 3 5 → False :=
  fun a0 a1 => G1 244 3 4 5 lt45 lt59 a0 (f2 h) a1

theorem c127 : E m 3 4 6 → ¬ W m 244 3 4 → False :=
  fun a0 a1 => G0 244 3 4 6 lt46 lt69 a0 (f2 h) a1

theorem c128 : E m 3 5 6 → ¬ W m 244 3 5 → False :=
  fun a0 a1 => G0 244 3 5 6 lt56 lt69 a0 (f3 h) a1

theorem c129 : E m 3 5 6 → ¬ W m 244 3 6 → False :=
  fun a0 a1 => G1 244 3 5 6 lt56 lt69 a0 (f3 h) a1

theorem c130 : E m 0 5 7 → W m 146 1 5 → False :=
  fun a0 a1 => G0 146 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c131 : E m 0 5 8 → W m 146 1 5 → False :=
  fun a0 a1 => G0 146 0 5 8 lt58 lt89 a0 a1 bitZero

theorem c132 : E m 0 5 8 → W m 146 1 8 → False :=
  fun a0 a1 => G5 146 0 5 8 lt58 lt89 a0 a1 bitZero bitZero

theorem c133 : E m 0 6 7 → W m 146 1 6 → False :=
  fun a0 a1 => G0 146 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c134 : E m 0 6 8 → W m 146 1 6 → False :=
  fun a0 a1 => G0 146 0 6 8 lt68 lt89 a0 a1 bitZero

theorem c135 : E m 0 6 8 → W m 146 1 8 → False :=
  fun a0 a1 => G5 146 0 6 8 lt68 lt89 a0 a1 bitZero bitZero

theorem c136 : E m 1 5 6 → W m 146 2 6 → ¬ W m 146 1 5 → ¬ W m 146 1 6 → False :=
  fun a0 a1 a2 a3 => G5 146 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c137 : E m 1 5 8 → W m 146 2 8 → ¬ W m 146 1 5 → ¬ W m 146 1 8 → False :=
  fun a0 a1 a2 a3 => G5 146 1 5 8 lt58 lt89 a0 a1 a2 a3

theorem c138 : E m 1 6 8 → W m 146 2 8 → ¬ W m 146 1 6 → ¬ W m 146 1 8 → False :=
  fun a0 a1 a2 a3 => G5 146 1 6 8 lt68 lt89 a0 a1 a2 a3

theorem c139 : E m 1 7 8 → W m 146 2 7 → ¬ W m 146 1 8 → False :=
  fun a0 a1 a2 => G1 146 1 7 8 lt78 lt89 a0 a1 a2

theorem c140 : E m 2 6 7 → W m 146 3 7 → ¬ W m 146 2 6 → ¬ W m 146 2 7 → False :=
  fun a0 a1 a2 a3 => G5 146 2 6 7 lt67 lt79 a0 a1 a2 a3

theorem c141 : E m 2 7 8 → W m 146 3 7 → ¬ W m 146 2 8 → False :=
  fun a0 a1 a2 => G1 146 2 7 8 lt78 lt89 a0 a1 a2

theorem c142 : E m 3 6 7 → ¬ W m 146 3 7 → False :=
  fun a0 a1 => G1 146 3 6 7 lt67 lt79 a0 (f4 h) a1

theorem c143 : E m 3 7 8 → ¬ W m 146 3 7 → False :=
  fun a0 a1 => G0 146 3 7 8 lt78 lt89 a0 (f5 h) a1

theorem c144 : E m 0 5 8 → W m 214 1 8 → False :=
  fun a0 a1 => G5 214 0 5 8 lt58 lt89 a0 a1 bitZero bitZero

theorem c145 : E m 1 6 8 → W m 214 2 6 → ¬ W m 214 1 8 → False :=
  fun a0 a1 a2 => G1 214 1 6 8 lt68 lt89 a0 a1 a2

theorem c146 : E m 1 7 8 → W m 214 2 7 → ¬ W m 214 1 8 → False :=
  fun a0 a1 a2 => G1 214 1 7 8 lt78 lt89 a0 a1 a2

theorem c147 : E m 2 4 7 → W m 214 3 4 → ¬ W m 214 2 7 → False :=
  fun a0 a1 a2 => G1 214 2 4 7 lt47 lt79 a0 a1 a2

theorem c148 : E m 2 5 7 → W m 214 3 5 → ¬ W m 214 2 7 → False :=
  fun a0 a1 a2 => G1 214 2 5 7 lt57 lt79 a0 a1 a2

theorem c149 : E m 2 6 7 → W m 214 3 6 → ¬ W m 214 2 6 → False :=
  fun a0 a1 a2 => G0 214 2 6 7 lt67 lt79 a0 a1 a2

theorem c150 : E m 2 6 7 → W m 214 3 6 → ¬ W m 214 2 7 → False :=
  fun a0 a1 a2 => G1 214 2 6 7 lt67 lt79 a0 a1 a2

theorem c151 : E m 3 4 5 → ¬ W m 214 3 4 → False :=
  fun a0 a1 => G0 214 3 4 5 lt45 lt59 a0 (f6 h) a1

theorem c152 : E m 3 4 5 → ¬ W m 214 3 5 → False :=
  fun a0 a1 => G1 214 3 4 5 lt45 lt59 a0 (f6 h) a1

theorem c153 : E m 3 4 6 → ¬ W m 214 3 6 → False :=
  fun a0 a1 => G1 214 3 4 6 lt46 lt69 a0 (f6 h) a1

theorem c154 : E m 3 5 6 → ¬ W m 214 3 6 → False :=
  fun a0 a1 => G1 214 3 5 6 lt56 lt69 a0 (f7 h) a1

theorem c155 : E m 0 6 7 → ¬ W m 192 1 6 → False :=
  fun a0 a1 => G2 192 0 6 7 lt67 lt79 a0 a1 rfl rfl

theorem c156 : E m 0 6 7 → ¬ W m 192 1 7 → False :=
  fun a0 a1 => G3 192 0 6 7 lt67 lt79 a0 a1 rfl

theorem c157 : E m 0 6 8 → ¬ W m 192 1 8 → False :=
  fun a0 a1 => G3 192 0 6 8 lt68 lt89 a0 a1 rfl

theorem c158 : E m 0 7 8 → W m 192 1 7 → False :=
  fun a0 a1 => G1 192 0 7 8 lt78 lt89 a0 a1 bitZero

theorem c159 : ¬ W m 192 1 6 → ¬ E m 0 6 7 → ¬ E m 0 6 8 → False :=
  fun a0 a1 a2 => b3 (t := 0) (drops (r := 192) (i := 6) (b := 8) (by decide) (by decide) rfl a0) a1 a2

theorem c160 : ¬ W m 192 1 7 → ¬ E m 0 7 8 → False :=
  fun a0 a1 => b4 (t := 0) (drops (r := 192) (i := 7) (b := 8) (by decide) (by decide) rfl a0) a1

theorem c161 : W m 192 1 8 → ¬ E m 0 6 8 → ¬ E m 0 7 8 → False :=
  fun a0 a1 a2 => b5 (t := 0) (rises (r := 192) (i := 8) (b := 6) (by decide) (by decide) bitZero a0) a1 a2

theorem c162 : E m 1 6 7 → ¬ W m 192 2 6 → W m 192 1 6 → W m 192 1 7 → False :=
  fun a0 a1 a2 a3 => G2 192 1 6 7 lt67 lt79 a0 a1 a2 a3

theorem c163 : E m 1 6 8 → W m 192 2 6 → ¬ W m 192 1 8 → False :=
  fun a0 a1 a2 => G1 192 1 6 8 lt68 lt89 a0 a1 a2

theorem c164 : E m 1 7 8 → W m 192 2 7 → ¬ W m 192 1 8 → False :=
  fun a0 a1 a2 => G1 192 1 7 8 lt78 lt89 a0 a1 a2

theorem c165 : E m 1 7 8 → ¬ W m 192 2 7 → W m 192 1 7 → W m 192 1 8 → False :=
  fun a0 a1 a2 a3 => G2 192 1 7 8 lt78 lt89 a0 a1 a2 a3

theorem c166 : W m 192 1 6 → ¬ W m 192 2 6 → ¬ E m 1 6 7 → ¬ E m 1 6 8 → False :=
  fun a0 a1 a2 a3 => b3 (t := 1) (drops (r := 192) (i := 6) (b := 8) (by decide) (by decide) a0 a1) a2 a3

theorem c167 : W m 192 1 7 → ¬ W m 192 2 7 → ¬ E m 1 7 8 → False :=
  fun a0 a1 a2 => b4 (t := 1) (drops (r := 192) (i := 7) (b := 8) (by decide) (by decide) a0 a1) a2

theorem c168 : ¬ W m 192 1 7 → W m 192 2 7 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 => b6 (t := 1) (rises (r := 192) (i := 7) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c169 : W m 192 1 8 → ¬ W m 192 2 8 → False :=
  fun a0 a1 => b7 (t := 1) (drops (r := 192) (i := 8) (b := 8) (by decide) (by decide) a0 a1)

theorem c170 : ¬ W m 192 1 8 → W m 192 2 8 → ¬ E m 1 6 8 → ¬ E m 1 7 8 → False :=
  fun a0 a1 a2 a3 => b5 (t := 1) (rises (r := 192) (i := 8) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c171 : E m 2 6 7 → ¬ W m 192 3 6 → W m 192 2 6 → W m 192 2 7 → False :=
  fun a0 a1 a2 a3 => G2 192 2 6 7 lt67 lt79 a0 a1 a2 a3

theorem c172 : E m 2 7 8 → W m 192 3 7 → ¬ W m 192 2 8 → False :=
  fun a0 a1 a2 => G1 192 2 7 8 lt78 lt89 a0 a1 a2

theorem c173 : E m 2 7 8 → ¬ W m 192 3 7 → W m 192 2 7 → W m 192 2 8 → False :=
  fun a0 a1 a2 a3 => G2 192 2 7 8 lt78 lt89 a0 a1 a2 a3

theorem c174 : W m 192 2 6 → ¬ W m 192 3 6 → ¬ E m 2 6 7 → ¬ E m 2 6 8 → False :=
  fun a0 a1 a2 a3 => b3 (t := 2) (drops (r := 192) (i := 6) (b := 8) (by decide) (by decide) a0 a1) a2 a3

theorem c175 : ¬ W m 192 2 6 → W m 192 3 6 → False :=
  fun a0 a1 => b8 (t := 2) (rises (r := 192) (i := 6) (b := 6) (by decide) (by decide) a0 a1)

theorem c176 : ¬ W m 192 2 7 → W m 192 3 7 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 => b6 (t := 2) (rises (r := 192) (i := 7) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c177 : ¬ W m 192 2 8 → W m 192 3 8 → ¬ E m 2 6 8 → ¬ E m 2 7 8 → False :=
  fun a0 a1 a2 a3 => b5 (t := 2) (rises (r := 192) (i := 8) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c178 : E m 3 6 7 → ¬ W m 192 3 6 → ¬ W m 192 3 7 → False :=
  fun a0 a1 a2 => G5 192 3 6 7 lt67 lt79 a0 (f8 h) a1 a2

theorem c179 : E m 3 7 8 → ¬ W m 192 3 7 → False :=
  fun a0 a1 => G0 192 3 7 8 lt78 lt89 a0 (f8 h) a1

theorem c180 : E m 3 7 8 → ¬ W m 192 3 8 → False :=
  fun a0 a1 => G1 192 3 7 8 lt78 lt89 a0 (f8 h) a1

theorem c181 : W m 192 3 6 → ¬ E m 3 6 7 → ¬ E m 3 6 8 → False :=
  fun a0 a1 a2 => b3 (t := 3) (drops (r := 192) (i := 6) (b := 8) (by decide) (by decide) a0 (f9 h)) a1 a2

theorem c182 : ¬ W m 192 3 7 → ¬ E m 3 6 7 → False :=
  fun a0 a1 => b6 (t := 3) (rises (r := 192) (i := 7) (b := 6) (by decide) (by decide) a0 (f8 h)) a1

theorem c183 : E m 0 4 5 → ¬ W m 16 1 5 → False :=
  fun a0 a1 => G3 16 0 4 5 lt45 lt59 a0 a1 rfl

theorem c184 : E m 0 4 6 → ¬ W m 16 1 6 → False :=
  fun a0 a1 => G3 16 0 4 6 lt46 lt69 a0 a1 rfl

theorem c185 : ¬ W m 16 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → ¬ E m 0 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b9 (t := 0) (drops (r := 16) (i := 4) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c186 : E m 1 4 5 → ¬ W m 16 2 5 → W m 16 1 4 → False :=
  fun a0 a1 a2 => G3 16 1 4 5 lt45 lt59 a0 a1 a2

theorem c187 : E m 1 4 6 → ¬ W m 16 2 6 → W m 16 1 4 → False :=
  fun a0 a1 a2 => G3 16 1 4 6 lt46 lt69 a0 a1 a2

theorem c188 : E m 1 4 7 → ¬ W m 16 2 7 → W m 16 1 4 → False :=
  fun a0 a1 a2 => G3 16 1 4 7 lt47 lt79 a0 a1 a2

theorem c189 : E m 1 5 6 → ¬ W m 16 2 6 → W m 16 1 5 → False :=
  fun a0 a1 a2 => G3 16 1 5 6 lt56 lt69 a0 a1 a2

theorem c190 : E m 1 5 7 → ¬ W m 16 2 7 → W m 16 1 5 → False :=
  fun a0 a1 a2 => G3 16 1 5 7 lt57 lt79 a0 a1 a2

theorem c191 : W m 16 1 5 → ¬ W m 16 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → ¬ E m 1 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 1) (drops (r := 16) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c192 : W m 16 1 6 → ¬ W m 16 2 6 → ¬ E m 1 6 7 → ¬ E m 1 6 8 → False :=
  fun a0 a1 a2 a3 => b3 (t := 1) (drops (r := 16) (i := 6) (b := 8) (by decide) (by decide) a0 a1) a2 a3

theorem c193 : E m 2 5 6 → ¬ W m 16 3 6 → W m 16 2 5 → False :=
  fun a0 a1 a2 => G3 16 2 5 6 lt56 lt69 a0 a1 a2

theorem c194 : E m 2 6 7 → ¬ W m 16 3 7 → W m 16 2 6 → False :=
  fun a0 a1 a2 => G3 16 2 6 7 lt67 lt79 a0 a1 a2

theorem c195 : W m 16 2 6 → ¬ W m 16 3 6 → ¬ E m 2 6 7 → ¬ E m 2 6 8 → False :=
  fun a0 a1 a2 a3 => b3 (t := 2) (drops (r := 16) (i := 6) (b := 8) (by decide) (by decide) a0 a1) a2 a3

theorem c196 : W m 16 2 7 → ¬ W m 16 3 7 → ¬ E m 2 7 8 → False :=
  fun a0 a1 a2 => b4 (t := 2) (drops (r := 16) (i := 7) (b := 8) (by decide) (by decide) a0 a1) a2

theorem c197 : E m 3 6 7 → W m 16 3 6 → False :=
  fun a0 a1 => G3 16 3 6 7 lt67 lt79 a0 (f10 h) a1

theorem c198 : W m 16 3 7 → ¬ E m 3 7 8 → False :=
  fun a0 a1 => b4 (t := 3) (drops (r := 16) (i := 7) (b := 8) (by decide) (by decide) a0 (f10 h)) a1

theorem c199 : E m 0 3 7 → W m 340 1 7 → False :=
  fun a0 a1 => G5 340 0 3 7 lt37 lt79 a0 a1 bitZero bitZero

theorem c200 : E m 0 5 7 → W m 340 1 7 → False :=
  fun a0 a1 => G5 340 0 5 7 lt57 lt79 a0 a1 bitZero bitZero

theorem c201 : E m 0 6 7 → W m 340 1 6 → False :=
  fun a0 a1 => G1 340 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c202 : E m 1 6 7 → W m 340 2 6 → ¬ W m 340 1 6 → False :=
  fun a0 a1 a2 => G0 340 1 6 7 lt67 lt79 a0 a1 a2

theorem c203 : E m 1 6 7 → W m 340 2 6 → ¬ W m 340 1 7 → False :=
  fun a0 a1 a2 => G1 340 1 6 7 lt67 lt79 a0 a1 a2

theorem c204 : E m 2 5 6 → W m 340 3 5 → ¬ W m 340 2 6 → False :=
  fun a0 a1 a2 => G1 340 2 5 6 lt56 lt69 a0 a1 a2

theorem c205 : E m 2 6 7 → W m 340 3 6 → ¬ W m 340 2 6 → False :=
  fun a0 a1 a2 => G0 340 2 6 7 lt67 lt79 a0 a1 a2

theorem c206 : ¬ W m 340 2 6 → W m 340 3 6 → ¬ E m 2 2 6 → ¬ E m 2 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b11 (t := 2) (rises (r := 340) (i := 6) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c207 : E m 3 5 6 → ¬ W m 340 3 5 → False :=
  fun a0 a1 => G0 340 3 5 6 lt56 lt69 a0 (f11 h) a1

theorem c208 : E m 3 5 6 → ¬ W m 340 3 6 → False :=
  fun a0 a1 => G1 340 3 5 6 lt56 lt69 a0 (f11 h) a1

theorem c209 : E m 0 2 7 → W m 354 1 7 → False :=
  fun a0 a1 => G5 354 0 2 7 lt27 lt79 a0 a1 bitZero bitZero

theorem c210 : E m 0 3 4 → W m 354 1 4 → False :=
  fun a0 a1 => G5 354 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c211 : E m 0 4 7 → W m 354 1 7 → False :=
  fun a0 a1 => G5 354 0 4 7 lt47 lt79 a0 a1 bitZero bitZero

theorem c212 : W m 354 1 7 → ¬ E m 0 1 7 → ¬ E m 0 2 7 → ¬ E m 0 3 7 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b12 (t := 0) (rises (r := 354) (i := 7) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5 a6

theorem c213 : E m 1 4 7 → W m 354 2 7 → ¬ W m 354 1 4 → ¬ W m 354 1 7 → False :=
  fun a0 a1 a2 a3 => G5 354 1 4 7 lt47 lt79 a0 a1 a2 a3

theorem c214 : E m 1 6 7 → W m 354 2 6 → ¬ W m 354 1 7 → False :=
  fun a0 a1 a2 => G1 354 1 6 7 lt67 lt79 a0 a1 a2

theorem c215 : E m 2 5 6 → W m 354 3 5 → ¬ W m 354 2 6 → False :=
  fun a0 a1 a2 => G1 354 2 5 6 lt56 lt69 a0 a1 a2

theorem c216 : E m 2 6 7 → W m 354 3 6 → ¬ W m 354 2 6 → False :=
  fun a0 a1 a2 => G0 354 2 6 7 lt67 lt79 a0 a1 a2

theorem c217 : E m 2 6 7 → W m 354 3 6 → ¬ W m 354 2 7 → False :=
  fun a0 a1 a2 => G1 354 2 6 7 lt67 lt79 a0 a1 a2

theorem c218 : ¬ W m 354 2 6 → W m 354 3 6 → ¬ E m 2 1 6 → ¬ E m 2 2 6 → ¬ E m 2 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b0 (t := 2) (rises (r := 354) (i := 6) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c219 : E m 3 5 6 → ¬ W m 354 3 5 → False :=
  fun a0 a1 => G0 354 3 5 6 lt56 lt69 a0 (f12 h) a1

theorem c220 : E m 3 5 6 → ¬ W m 354 3 6 → False :=
  fun a0 a1 => G1 354 3 5 6 lt56 lt69 a0 (f12 h) a1

theorem c221 : E m 0 2 3 → W m 372 1 2 → False :=
  fun a0 a1 => G1 372 0 2 3 lt23 lt39 a0 a1 bitZero

theorem c222 : E m 0 6 7 → W m 372 1 6 → False :=
  fun a0 a1 => G1 372 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c223 : W m 372 1 3 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b2 (t := 0) (rises (r := 372) (i := 3) (b := 2) (by decide) (by decide) bitZero a0) a1

theorem c224 : W m 372 1 7 → ¬ E m 0 2 7 → ¬ E m 0 3 7 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b13 (t := 0) (rises (r := 372) (i := 7) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c225 : E m 1 2 3 → W m 372 2 2 → ¬ W m 372 1 3 → False :=
  fun a0 a1 a2 => G1 372 1 2 3 lt23 lt39 a0 a1 a2

theorem c226 : E m 1 5 6 → W m 372 2 5 → ¬ W m 372 1 6 → False :=
  fun a0 a1 a2 => G1 372 1 5 6 lt56 lt69 a0 a1 a2

theorem c227 : E m 1 6 7 → W m 372 2 6 → ¬ W m 372 1 7 → False :=
  fun a0 a1 a2 => G1 372 1 6 7 lt67 lt79 a0 a1 a2

theorem c228 : ¬ W m 372 1 2 → W m 372 2 2 → False :=
  fun a0 a1 => b14 (t := 1) (rises (r := 372) (i := 2) (b := 2) (by decide) (by decide) a0 a1)

theorem c229 : ¬ W m 372 1 3 → W m 372 2 3 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b2 (t := 1) (rises (r := 372) (i := 3) (b := 2) (by decide) (by decide) a0 a1) a2

theorem c230 : ¬ W m 372 1 6 → W m 372 2 6 → ¬ E m 1 2 6 → ¬ E m 1 3 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b11 (t := 1) (rises (r := 372) (i := 6) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c231 : E m 2 2 3 → W m 372 3 2 → ¬ W m 372 2 3 → False :=
  fun a0 a1 a2 => G1 372 2 2 3 lt23 lt39 a0 a1 a2

theorem c232 : E m 2 4 6 → W m 372 3 4 → ¬ W m 372 2 6 → False :=
  fun a0 a1 a2 => G1 372 2 4 6 lt46 lt69 a0 a1 a2

theorem c233 : E m 2 5 6 → W m 372 3 5 → ¬ W m 372 2 5 → False :=
  fun a0 a1 a2 => G0 372 2 5 6 lt56 lt69 a0 a1 a2

theorem c234 : E m 2 5 6 → W m 372 3 5 → ¬ W m 372 2 6 → False :=
  fun a0 a1 a2 => G1 372 2 5 6 lt56 lt69 a0 a1 a2

theorem c235 : E m 2 5 7 → W m 372 3 5 → ¬ W m 372 2 5 → False :=
  fun a0 a1 a2 => G0 372 2 5 7 lt57 lt79 a0 a1 a2

theorem c236 : E m 2 6 7 → W m 372 3 6 → ¬ W m 372 2 6 → False :=
  fun a0 a1 a2 => G0 372 2 6 7 lt67 lt79 a0 a1 a2

theorem c237 : ¬ W m 372 2 2 → W m 372 3 2 → False :=
  fun a0 a1 => b14 (t := 2) (rises (r := 372) (i := 2) (b := 2) (by decide) (by decide) a0 a1)

theorem c238 : ¬ W m 372 2 6 → W m 372 3 6 → ¬ E m 2 2 6 → ¬ E m 2 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 => b11 (t := 2) (rises (r := 372) (i := 6) (b := 2) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c239 : E m 3 2 4 → ¬ W m 372 3 2 → ¬ W m 372 3 4 → False :=
  fun a0 a1 a2 => G5 372 3 2 4 lt24 lt49 a0 (f13 h) a1 a2

theorem c240 : E m 3 4 5 → ¬ W m 372 3 5 → False :=
  fun a0 a1 => G1 372 3 4 5 lt45 lt59 a0 (f13 h) a1

theorem c241 : E m 3 5 6 → ¬ W m 372 3 5 → False :=
  fun a0 a1 => G0 372 3 5 6 lt56 lt69 a0 (f14 h) a1

theorem c242 : E m 3 5 6 → ¬ W m 372 3 6 → False :=
  fun a0 a1 => G1 372 3 5 6 lt56 lt69 a0 (f14 h) a1

theorem c243 : ¬ W m 372 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b15 (t := 3) (rises (r := 372) (i := 4) (b := 2) (by decide) (by decide) a0 (f13 h)) a1 a2

theorem c244 : E m 0 6 8 → W m 246 1 6 → False :=
  fun a0 a1 => G1 246 0 6 8 lt68 lt89 a0 a1 bitZero

theorem c245 : E m 0 7 8 → W m 246 1 7 → False :=
  fun a0 a1 => G1 246 0 7 8 lt78 lt89 a0 a1 bitZero

theorem c246 : E m 1 5 6 → W m 246 2 5 → ¬ W m 246 1 6 → False :=
  fun a0 a1 a2 => G1 246 1 5 6 lt56 lt69 a0 a1 a2

theorem c247 : E m 1 5 7 → W m 246 2 5 → ¬ W m 246 1 7 → False :=
  fun a0 a1 a2 => G1 246 1 5 7 lt57 lt79 a0 a1 a2

theorem c248 : E m 2 4 5 → W m 246 3 4 → ¬ W m 246 2 5 → False :=
  fun a0 a1 a2 => G1 246 2 4 5 lt45 lt59 a0 a1 a2

theorem c249 : E m 3 3 4 → ¬ W m 246 3 4 → False :=
  fun a0 a1 => G1 246 3 3 4 lt34 lt49 a0 (f15 h) a1

theorem c250 : E m 0 3 4 → W m 194 1 4 → False :=
  fun a0 a1 => G5 194 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c251 : E m 0 3 5 → W m 194 1 5 → False :=
  fun a0 a1 => G5 194 0 3 5 lt35 lt59 a0 a1 bitZero bitZero

theorem c252 : E m 0 3 8 → W m 194 1 8 → False :=
  fun a0 a1 => G5 194 0 3 8 lt38 lt89 a0 a1 bitZero bitZero

theorem c253 : E m 0 4 5 → W m 194 1 5 → False :=
  fun a0 a1 => G5 194 0 4 5 lt45 lt59 a0 a1 bitZero bitZero

theorem c254 : E m 0 4 8 → W m 194 1 4 → False :=
  fun a0 a1 => G0 194 0 4 8 lt48 lt89 a0 a1 bitZero

theorem c255 : E m 0 4 8 → W m 194 1 8 → False :=
  fun a0 a1 => G5 194 0 4 8 lt48 lt89 a0 a1 bitZero bitZero

theorem c256 : E m 0 5 8 → W m 194 1 8 → False :=
  fun a0 a1 => G5 194 0 5 8 lt58 lt89 a0 a1 bitZero bitZero

theorem c257 : E m 1 4 5 → W m 194 2 5 → ¬ W m 194 1 4 → ¬ W m 194 1 5 → False :=
  fun a0 a1 a2 a3 => G5 194 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c258 : E m 1 4 8 → W m 194 2 8 → ¬ W m 194 1 4 → ¬ W m 194 1 8 → False :=
  fun a0 a1 a2 a3 => G5 194 1 4 8 lt48 lt89 a0 a1 a2 a3

theorem c259 : E m 1 5 8 → W m 194 2 8 → ¬ W m 194 1 5 → ¬ W m 194 1 8 → False :=
  fun a0 a1 a2 a3 => G5 194 1 5 8 lt58 lt89 a0 a1 a2 a3

theorem c260 : E m 1 6 8 → W m 194 2 6 → ¬ W m 194 1 8 → False :=
  fun a0 a1 a2 => G1 194 1 6 8 lt68 lt89 a0 a1 a2

theorem c261 : E m 2 5 6 → W m 194 3 6 → ¬ W m 194 2 5 → ¬ W m 194 2 6 → False :=
  fun a0 a1 a2 a3 => G5 194 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c262 : E m 2 7 8 → W m 194 3 7 → ¬ W m 194 2 8 → False :=
  fun a0 a1 a2 => G1 194 2 7 8 lt78 lt89 a0 a1 a2

theorem c263 : E m 3 6 7 → ¬ W m 194 3 6 → False :=
  fun a0 a1 => G0 194 3 6 7 lt67 lt79 a0 (f16 h) a1

theorem c264 : E m 3 6 7 → ¬ W m 194 3 7 → False :=
  fun a0 a1 => G1 194 3 6 7 lt67 lt79 a0 (f16 h) a1

theorem c265 : E m 0 2 3 → W m 370 1 3 → False :=
  fun a0 a1 => G5 370 0 2 3 lt23 lt39 a0 a1 bitZero bitZero

theorem c266 : W m 370 1 7 → ¬ E m 0 1 7 → ¬ E m 0 2 7 → ¬ E m 0 3 7 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b12 (t := 0) (rises (r := 370) (i := 7) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5 a6

theorem c267 : E m 1 3 7 → W m 370 2 7 → ¬ W m 370 1 3 → ¬ W m 370 1 7 → False :=
  fun a0 a1 a2 a3 => G5 370 1 3 7 lt37 lt79 a0 a1 a2 a3

theorem c268 : E m 2 5 7 → W m 370 3 5 → ¬ W m 370 2 7 → False :=
  fun a0 a1 a2 => G1 370 2 5 7 lt57 lt79 a0 a1 a2

theorem c269 : E m 2 6 7 → W m 370 3 6 → ¬ W m 370 2 7 → False :=
  fun a0 a1 a2 => G1 370 2 6 7 lt67 lt79 a0 a1 a2

theorem c270 : E m 3 4 5 → ¬ W m 370 3 5 → False :=
  fun a0 a1 => G1 370 3 4 5 lt45 lt59 a0 (f17 h) a1

theorem c271 : E m 3 5 6 → ¬ W m 370 3 6 → False :=
  fun a0 a1 => G1 370 3 5 6 lt56 lt69 a0 (f18 h) a1

theorem c272 : E m 0 2 8 → W m 242 1 8 → False :=
  fun a0 a1 => G5 242 0 2 8 lt28 lt89 a0 a1 bitZero bitZero

theorem c273 : E m 1 7 8 → W m 242 2 7 → ¬ W m 242 1 8 → False :=
  fun a0 a1 a2 => G1 242 1 7 8 lt78 lt89 a0 a1 a2

theorem c274 : E m 2 5 7 → W m 242 3 5 → ¬ W m 242 2 7 → False :=
  fun a0 a1 a2 => G1 242 2 5 7 lt57 lt79 a0 a1 a2

theorem c275 : E m 3 4 5 → ¬ W m 242 3 5 → False :=
  fun a0 a1 => G1 242 3 4 5 lt45 lt59 a0 (f19 h) a1

theorem c276 : E m 0 4 5 → W m 234 1 4 → False :=
  fun a0 a1 => G0 234 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c277 : E m 0 4 6 → W m 234 1 4 → False :=
  fun a0 a1 => G0 234 0 4 6 lt46 lt69 a0 a1 bitZero

theorem c278 : E m 0 4 8 → W m 234 1 8 → False :=
  fun a0 a1 => G5 234 0 4 8 lt48 lt89 a0 a1 bitZero bitZero

theorem c279 : E m 0 7 8 → W m 234 1 7 → False :=
  fun a0 a1 => G1 234 0 7 8 lt78 lt89 a0 a1 bitZero

theorem c280 : E m 1 4 7 → W m 234 2 7 → ¬ W m 234 1 4 → ¬ W m 234 1 7 → False :=
  fun a0 a1 a2 a3 => G5 234 1 4 7 lt47 lt79 a0 a1 a2 a3

theorem c281 : E m 1 6 8 → W m 234 2 6 → ¬ W m 234 1 8 → False :=
  fun a0 a1 a2 => G1 234 1 6 8 lt68 lt89 a0 a1 a2

theorem c282 : E m 1 7 8 → W m 234 2 7 → ¬ W m 234 1 8 → False :=
  fun a0 a1 a2 => G1 234 1 7 8 lt78 lt89 a0 a1 a2

theorem c283 : E m 2 5 7 → W m 234 3 5 → ¬ W m 234 2 7 → False :=
  fun a0 a1 a2 => G1 234 2 5 7 lt57 lt79 a0 a1 a2

theorem c284 : E m 2 6 7 → W m 234 3 6 → ¬ W m 234 2 6 → False :=
  fun a0 a1 a2 => G0 234 2 6 7 lt67 lt79 a0 a1 a2

theorem c285 : E m 2 6 7 → W m 234 3 6 → ¬ W m 234 2 7 → False :=
  fun a0 a1 a2 => G1 234 2 6 7 lt67 lt79 a0 a1 a2

theorem c286 : E m 3 4 5 → ¬ W m 234 3 5 → False :=
  fun a0 a1 => G1 234 3 4 5 lt45 lt59 a0 (f20 h) a1

theorem c287 : E m 3 5 6 → ¬ W m 234 3 6 → False :=
  fun a0 a1 => G1 234 3 5 6 lt56 lt69 a0 (f21 h) a1

theorem c288 : E m 0 6 8 → W m 232 1 6 → False :=
  fun a0 a1 => G1 232 0 6 8 lt68 lt89 a0 a1 bitZero

theorem c289 : E m 0 7 8 → W m 232 1 7 → False :=
  fun a0 a1 => G1 232 0 7 8 lt78 lt89 a0 a1 bitZero

theorem c290 : W m 232 1 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b16 (t := 0) (rises (r := 232) (i := 4) (b := 3) (by decide) (by decide) bitZero a0) a1

theorem c291 : W m 232 1 8 → ¬ E m 0 3 8 → ¬ E m 0 4 8 → ¬ E m 0 5 8 → ¬ E m 0 6 8 → ¬ E m 0 7 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b17 (t := 0) (rises (r := 232) (i := 8) (b := 3) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c292 : E m 1 4 6 → W m 232 2 6 → ¬ W m 232 1 4 → ¬ W m 232 1 6 → False :=
  fun a0 a1 a2 a3 => G5 232 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c293 : E m 1 4 7 → W m 232 2 7 → ¬ W m 232 1 4 → ¬ W m 232 1 7 → False :=
  fun a0 a1 a2 a3 => G5 232 1 4 7 lt47 lt79 a0 a1 a2 a3

theorem c294 : E m 1 6 8 → W m 232 2 6 → ¬ W m 232 1 8 → False :=
  fun a0 a1 a2 => G1 232 1 6 8 lt68 lt89 a0 a1 a2

theorem c295 : E m 1 7 8 → W m 232 2 7 → ¬ W m 232 1 8 → False :=
  fun a0 a1 a2 => G1 232 1 7 8 lt78 lt89 a0 a1 a2

theorem c296 : ¬ W m 232 1 7 → W m 232 2 7 → ¬ E m 1 3 7 → ¬ E m 1 4 7 → ¬ E m 1 5 7 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b18 (t := 1) (rises (r := 232) (i := 7) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c297 : E m 2 6 7 → W m 232 3 6 → ¬ W m 232 2 6 → False :=
  fun a0 a1 a2 => G0 232 2 6 7 lt67 lt79 a0 a1 a2

theorem c298 : E m 2 6 7 → W m 232 3 6 → ¬ W m 232 2 7 → False :=
  fun a0 a1 a2 => G1 232 2 6 7 lt67 lt79 a0 a1 a2

theorem c299 : E m 3 5 6 → ¬ W m 232 3 6 → False :=
  fun a0 a1 => G1 232 3 5 6 lt56 lt69 a0 (f22 h) a1

theorem c300 : E m 0 5 8 → W m 208 1 8 → False :=
  fun a0 a1 => G5 208 0 5 8 lt58 lt89 a0 a1 bitZero bitZero

theorem c301 : E m 0 6 8 → W m 208 1 6 → False :=
  fun a0 a1 => G1 208 0 6 8 lt68 lt89 a0 a1 bitZero

theorem c302 : E m 0 7 8 → W m 208 1 7 → False :=
  fun a0 a1 => G1 208 0 7 8 lt78 lt89 a0 a1 bitZero

theorem c303 : W m 208 1 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b19 (t := 0) (rises (r := 208) (i := 5) (b := 4) (by decide) (by decide) bitZero a0) a1

theorem c304 : W m 208 1 8 → ¬ E m 0 4 8 → ¬ E m 0 5 8 → ¬ E m 0 6 8 → ¬ E m 0 7 8 → False :=
  fun a0 a1 a2 a3 a4 => b20 (t := 0) (rises (r := 208) (i := 8) (b := 4) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c305 : E m 1 5 7 → W m 208 2 5 → ¬ W m 208 1 5 → False :=
  fun a0 a1 a2 => G0 208 1 5 7 lt57 lt79 a0 a1 a2

theorem c306 : E m 1 5 7 → W m 208 2 7 → ¬ W m 208 1 5 → ¬ W m 208 1 7 → False :=
  fun a0 a1 a2 a3 => G5 208 1 5 7 lt57 lt79 a0 a1 a2 a3

theorem c307 : E m 1 5 8 → W m 208 2 8 → ¬ W m 208 1 5 → ¬ W m 208 1 8 → False :=
  fun a0 a1 a2 a3 => G5 208 1 5 8 lt58 lt89 a0 a1 a2 a3

theorem c308 : E m 1 6 8 → W m 208 2 6 → ¬ W m 208 1 8 → False :=
  fun a0 a1 a2 => G1 208 1 6 8 lt68 lt89 a0 a1 a2

theorem c309 : E m 1 7 8 → W m 208 2 7 → ¬ W m 208 1 8 → False :=
  fun a0 a1 a2 => G1 208 1 7 8 lt78 lt89 a0 a1 a2

theorem c310 : ¬ W m 208 1 6 → W m 208 2 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 => b21 (t := 1) (rises (r := 208) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c311 : ¬ W m 208 1 8 → W m 208 2 8 → ¬ E m 1 4 8 → ¬ E m 1 5 8 → ¬ E m 1 6 8 → ¬ E m 1 7 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b20 (t := 1) (rises (r := 208) (i := 8) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c312 : E m 2 5 6 → W m 208 3 6 → ¬ W m 208 2 5 → ¬ W m 208 2 6 → False :=
  fun a0 a1 a2 a3 => G5 208 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c313 : E m 2 6 7 → W m 208 3 6 → ¬ W m 208 2 6 → False :=
  fun a0 a1 a2 => G0 208 2 6 7 lt67 lt79 a0 a1 a2

theorem c314 : E m 2 7 8 → W m 208 3 7 → ¬ W m 208 2 8 → False :=
  fun a0 a1 a2 => G1 208 2 7 8 lt78 lt89 a0 a1 a2

theorem c315 : ¬ W m 208 2 7 → W m 208 3 7 → ¬ E m 2 4 7 → ¬ E m 2 5 7 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 a3 a4 => b22 (t := 2) (rises (r := 208) (i := 7) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c316 : E m 3 6 7 → ¬ W m 208 3 6 → False :=
  fun a0 a1 => G0 208 3 6 7 lt67 lt79 a0 (f23 h) a1

theorem c317 : E m 3 6 7 → ¬ W m 208 3 7 → False :=
  fun a0 a1 => G1 208 3 6 7 lt67 lt79 a0 (f23 h) a1

theorem c318 : ¬ W m 208 3 6 → ¬ E m 3 4 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 a2 => b21 (t := 3) (rises (r := 208) (i := 6) (b := 4) (by decide) (by decide) a0 (f23 h)) a1 a2

theorem c319 : E m 0 5 7 → ¬ W m 224 1 5 → False :=
  fun a0 a1 => G2 224 0 5 7 lt57 lt79 a0 a1 rfl rfl

theorem c320 : E m 0 6 7 → ¬ W m 224 1 6 → False :=
  fun a0 a1 => G2 224 0 6 7 lt67 lt79 a0 a1 rfl rfl

theorem c321 : E m 0 6 8 → W m 224 1 6 → False :=
  fun a0 a1 => G1 224 0 6 8 lt68 lt89 a0 a1 bitZero

theorem c322 : E m 0 7 8 → W m 224 1 7 → False :=
  fun a0 a1 => G1 224 0 7 8 lt78 lt89 a0 a1 bitZero

theorem c323 : ¬ W m 224 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → ¬ E m 0 5 8 → False :=
  fun a0 a1 a2 a3 => b10 (t := 0) (drops (r := 224) (i := 5) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c324 : ¬ W m 224 1 6 → ¬ E m 0 6 7 → ¬ E m 0 6 8 → False :=
  fun a0 a1 a2 => b3 (t := 0) (drops (r := 224) (i := 6) (b := 8) (by decide) (by decide) rfl a0) a1 a2

theorem c325 : W m 224 1 8 → ¬ E m 0 5 8 → ¬ E m 0 6 8 → ¬ E m 0 7 8 → False :=
  fun a0 a1 a2 a3 => b23 (t := 0) (rises (r := 224) (i := 8) (b := 5) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c326 : E m 1 5 6 → W m 224 2 5 → ¬ W m 224 1 6 → False :=
  fun a0 a1 a2 => G1 224 1 5 6 lt56 lt69 a0 a1 a2

theorem c327 : E m 1 5 6 → ¬ W m 224 2 5 → W m 224 1 5 → W m 224 1 6 → False :=
  fun a0 a1 a2 a3 => G2 224 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c328 : E m 1 5 7 → W m 224 2 5 → ¬ W m 224 1 7 → False :=
  fun a0 a1 a2 => G1 224 1 5 7 lt57 lt79 a0 a1 a2

theorem c329 : E m 1 6 7 → W m 224 2 6 → ¬ W m 224 1 6 → False :=
  fun a0 a1 a2 => G0 224 1 6 7 lt67 lt79 a0 a1 a2

theorem c330 : E m 1 6 7 → W m 224 2 6 → ¬ W m 224 1 7 → False :=
  fun a0 a1 a2 => G1 224 1 6 7 lt67 lt79 a0 a1 a2

theorem c331 : E m 1 6 8 → W m 224 2 6 → ¬ W m 224 1 8 → False :=
  fun a0 a1 a2 => G1 224 1 6 8 lt68 lt89 a0 a1 a2

theorem c332 : E m 1 7 8 → W m 224 2 7 → ¬ W m 224 1 8 → False :=
  fun a0 a1 a2 => G1 224 1 7 8 lt78 lt89 a0 a1 a2

theorem c333 : W m 224 1 5 → ¬ W m 224 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → ¬ E m 1 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 1) (drops (r := 224) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c334 : W m 224 1 6 → ¬ W m 224 2 6 → ¬ E m 1 6 7 → ¬ E m 1 6 8 → False :=
  fun a0 a1 a2 a3 => b3 (t := 1) (drops (r := 224) (i := 6) (b := 8) (by decide) (by decide) a0 a1) a2 a3

theorem c335 : ¬ W m 224 1 6 → W m 224 2 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b24 (t := 1) (rises (r := 224) (i := 6) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c336 : ¬ W m 224 1 7 → W m 224 2 7 → ¬ E m 1 5 7 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 a3 => b25 (t := 1) (rises (r := 224) (i := 7) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c337 : ¬ W m 224 1 8 → W m 224 2 8 → ¬ E m 1 5 8 → ¬ E m 1 6 8 → ¬ E m 1 7 8 → False :=
  fun a0 a1 a2 a3 a4 => b23 (t := 1) (rises (r := 224) (i := 8) (b := 5) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c338 : E m 2 5 6 → ¬ W m 224 3 5 → W m 224 2 5 → W m 224 2 6 → False :=
  fun a0 a1 a2 a3 => G2 224 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c339 : E m 2 5 6 → W m 224 3 6 → ¬ W m 224 2 5 → ¬ W m 224 2 6 → False :=
  fun a0 a1 a2 a3 => G5 224 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c340 : E m 2 6 7 → W m 224 3 6 → ¬ W m 224 2 6 → False :=
  fun a0 a1 a2 => G0 224 2 6 7 lt67 lt79 a0 a1 a2

theorem c341 : E m 2 6 7 → W m 224 3 6 → ¬ W m 224 2 7 → False :=
  fun a0 a1 a2 => G1 224 2 6 7 lt67 lt79 a0 a1 a2

theorem c342 : E m 2 6 8 → W m 224 3 6 → ¬ W m 224 2 8 → False :=
  fun a0 a1 a2 => G1 224 2 6 8 lt68 lt89 a0 a1 a2

theorem c343 : E m 2 7 8 → W m 224 3 7 → ¬ W m 224 2 7 → False :=
  fun a0 a1 a2 => G0 224 2 7 8 lt78 lt89 a0 a1 a2

theorem c344 : E m 2 7 8 → W m 224 3 7 → ¬ W m 224 2 8 → False :=
  fun a0 a1 a2 => G1 224 2 7 8 lt78 lt89 a0 a1 a2

theorem c345 : W m 224 2 5 → ¬ W m 224 3 5 → ¬ E m 2 5 6 → ¬ E m 2 5 7 → ¬ E m 2 5 8 → False :=
  fun a0 a1 a2 a3 a4 => b10 (t := 2) (drops (r := 224) (i := 5) (b := 8) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c346 : ¬ W m 224 2 5 → W m 224 3 5 → False :=
  fun a0 a1 => b26 (t := 2) (rises (r := 224) (i := 5) (b := 5) (by decide) (by decide) a0 a1)

theorem c347 : ¬ W m 224 2 6 → W m 224 3 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b24 (t := 2) (rises (r := 224) (i := 6) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c348 : ¬ W m 224 2 7 → W m 224 3 7 → ¬ E m 2 5 7 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 a3 => b25 (t := 2) (rises (r := 224) (i := 7) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c349 : E m 3 5 6 → ¬ W m 224 3 5 → ¬ W m 224 3 6 → False :=
  fun a0 a1 a2 => G5 224 3 5 6 lt56 lt69 a0 (f24 h) a1 a2

theorem c350 : E m 3 6 7 → ¬ W m 224 3 7 → False :=
  fun a0 a1 => G1 224 3 6 7 lt67 lt79 a0 (f24 h) a1

theorem c351 : W m 224 3 5 → ¬ E m 3 5 6 → ¬ E m 3 5 7 → ¬ E m 3 5 8 → False :=
  fun a0 a1 a2 a3 => b10 (t := 3) (drops (r := 224) (i := 5) (b := 8) (by decide) (by decide) a0 (f25 h)) a1 a2 a3

theorem c352 : ¬ W m 224 3 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b24 (t := 3) (rises (r := 224) (i := 6) (b := 5) (by decide) (by decide) a0 (f24 h)) a1

theorem c353 : E m 0 6 7 → W m 374 1 6 → False :=
  fun a0 a1 => G1 374 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c354 : W m 374 1 7 → ¬ E m 0 1 7 → ¬ E m 0 2 7 → ¬ E m 0 3 7 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b12 (t := 0) (rises (r := 374) (i := 7) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5 a6

theorem c355 : E m 1 6 7 → W m 374 2 6 → ¬ W m 374 1 7 → False :=
  fun a0 a1 a2 => G1 374 1 6 7 lt67 lt79 a0 a1 a2

theorem c356 : ¬ W m 374 1 6 → W m 374 2 6 → ¬ E m 1 1 6 → ¬ E m 1 2 6 → ¬ E m 1 3 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b0 (t := 1) (rises (r := 374) (i := 6) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6

theorem c357 : E m 2 4 6 → W m 374 3 4 → ¬ W m 374 2 6 → False :=
  fun a0 a1 a2 => G1 374 2 4 6 lt46 lt69 a0 a1 a2

theorem c358 : E m 3 3 4 → ¬ W m 374 3 4 → False :=
  fun a0 a1 => G1 374 3 3 4 lt34 lt49 a0 (f26 h) a1

theorem c359 : E m 0 5 7 → W m 336 1 7 → False :=
  fun a0 a1 => G5 336 0 5 7 lt57 lt79 a0 a1 bitZero bitZero

theorem c360 : ¬ W m 336 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b27 (t := 0) (drops (r := 336) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c361 : W m 336 1 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b19 (t := 0) (rises (r := 336) (i := 5) (b := 4) (by decide) (by decide) bitZero a0) a1

theorem c362 : ¬ W m 336 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b1 (t := 0) (drops (r := 336) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c363 : W m 336 1 7 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 a3 => b22 (t := 0) (rises (r := 336) (i := 7) (b := 4) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c364 : E m 1 5 7 → W m 336 2 7 → ¬ W m 336 1 5 → ¬ W m 336 1 7 → False :=
  fun a0 a1 a2 a3 => G5 336 1 5 7 lt57 lt79 a0 a1 a2 a3

theorem c365 : W m 336 1 4 → ¬ W m 336 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b27 (t := 1) (drops (r := 336) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c366 : W m 336 1 6 → ¬ W m 336 2 6 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 => b1 (t := 1) (drops (r := 336) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c367 : ¬ W m 336 1 7 → W m 336 2 7 → ¬ E m 1 4 7 → ¬ E m 1 5 7 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 a3 a4 => b22 (t := 1) (rises (r := 336) (i := 7) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c368 : E m 2 4 6 → ¬ W m 336 3 4 → W m 336 2 4 → W m 336 2 6 → False :=
  fun a0 a1 a2 a3 => G2 336 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c369 : E m 2 6 7 → W m 336 3 6 → ¬ W m 336 2 7 → False :=
  fun a0 a1 a2 => G1 336 2 6 7 lt67 lt79 a0 a1 a2

theorem c370 : ¬ W m 336 2 7 → W m 336 3 7 → ¬ E m 2 4 7 → ¬ E m 2 5 7 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 a3 a4 => b22 (t := 2) (rises (r := 336) (i := 7) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c371 : E m 3 4 5 → W m 336 3 4 → False :=
  fun a0 a1 => G3 336 3 4 5 lt45 lt59 a0 (f27 h) a1

theorem c372 : E m 3 6 7 → ¬ W m 336 3 7 → False :=
  fun a0 a1 => G1 336 3 6 7 lt67 lt79 a0 (f28 h) a1

theorem c373 : W m 336 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → ¬ E m 3 4 7 → False :=
  fun a0 a1 a2 a3 => b27 (t := 3) (drops (r := 336) (i := 4) (b := 7) (by decide) (by decide) a0 (f29 h)) a1 a2 a3

theorem c374 : ¬ W m 336 3 6 → ¬ E m 3 4 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 a2 => b21 (t := 3) (rises (r := 336) (i := 6) (b := 4) (by decide) (by decide) a0 (f28 h)) a1 a2

theorem c375 : E m 0 3 8 → ¬ W m 200 1 8 → False :=
  fun a0 a1 => G3 200 0 3 8 lt38 lt89 a0 a1 rfl

theorem c376 : E m 0 4 5 → W m 200 1 4 → False :=
  fun a0 a1 => G0 200 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c377 : E m 0 4 5 → W m 200 1 5 → False :=
  fun a0 a1 => G5 200 0 4 5 lt45 lt59 a0 a1 bitZero bitZero

theorem c378 : E m 0 4 7 → W m 200 1 4 → False :=
  fun a0 a1 => G0 200 0 4 7 lt47 lt79 a0 a1 bitZero

theorem c379 : E m 0 4 8 → W m 200 1 4 → False :=
  fun a0 a1 => G0 200 0 4 8 lt48 lt89 a0 a1 bitZero

theorem c380 : E m 0 4 8 → W m 200 1 8 → False :=
  fun a0 a1 => G5 200 0 4 8 lt48 lt89 a0 a1 bitZero bitZero

theorem c381 : E m 0 5 8 → W m 200 1 8 → False :=
  fun a0 a1 => G5 200 0 5 8 lt58 lt89 a0 a1 bitZero bitZero

theorem c382 : E m 0 6 8 → W m 200 1 6 → False :=
  fun a0 a1 => G1 200 0 6 8 lt68 lt89 a0 a1 bitZero

theorem c383 : E m 0 7 8 → W m 200 1 7 → False :=
  fun a0 a1 => G1 200 0 7 8 lt78 lt89 a0 a1 bitZero

theorem c384 : W m 200 1 4 → ¬ E m 0 3 4 → False :=
  fun a0 a1 => b16 (t := 0) (rises (r := 200) (i := 4) (b := 3) (by decide) (by decide) bitZero a0) a1

theorem c385 : W m 200 1 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 => b28 (t := 0) (rises (r := 200) (i := 5) (b := 3) (by decide) (by decide) bitZero a0) a1 a2

theorem c386 : W m 200 1 8 → ¬ E m 0 3 8 → ¬ E m 0 4 8 → ¬ E m 0 5 8 → ¬ E m 0 6 8 → ¬ E m 0 7 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b17 (t := 0) (rises (r := 200) (i := 8) (b := 3) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c387 : E m 1 4 5 → W m 200 2 5 → ¬ W m 200 1 4 → ¬ W m 200 1 5 → False :=
  fun a0 a1 a2 a3 => G5 200 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c388 : E m 1 4 6 → W m 200 2 6 → ¬ W m 200 1 4 → ¬ W m 200 1 6 → False :=
  fun a0 a1 a2 a3 => G5 200 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c389 : E m 1 4 8 → W m 200 2 8 → ¬ W m 200 1 4 → ¬ W m 200 1 8 → False :=
  fun a0 a1 a2 a3 => G5 200 1 4 8 lt48 lt89 a0 a1 a2 a3

theorem c390 : E m 1 5 7 → W m 200 2 5 → ¬ W m 200 1 5 → False :=
  fun a0 a1 a2 => G0 200 1 5 7 lt57 lt79 a0 a1 a2

theorem c391 : E m 1 5 7 → W m 200 2 7 → ¬ W m 200 1 5 → ¬ W m 200 1 7 → False :=
  fun a0 a1 a2 a3 => G5 200 1 5 7 lt57 lt79 a0 a1 a2 a3

theorem c392 : E m 1 5 8 → W m 200 2 8 → ¬ W m 200 1 5 → ¬ W m 200 1 8 → False :=
  fun a0 a1 a2 a3 => G5 200 1 5 8 lt58 lt89 a0 a1 a2 a3

theorem c393 : E m 1 6 8 → W m 200 2 6 → ¬ W m 200 1 8 → False :=
  fun a0 a1 a2 => G1 200 1 6 8 lt68 lt89 a0 a1 a2

theorem c394 : E m 2 5 6 → W m 200 3 6 → ¬ W m 200 2 5 → ¬ W m 200 2 6 → False :=
  fun a0 a1 a2 a3 => G5 200 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c395 : E m 2 7 8 → W m 200 3 7 → ¬ W m 200 2 7 → False :=
  fun a0 a1 a2 => G0 200 2 7 8 lt78 lt89 a0 a1 a2

theorem c396 : E m 2 7 8 → W m 200 3 7 → ¬ W m 200 2 8 → False :=
  fun a0 a1 a2 => G1 200 2 7 8 lt78 lt89 a0 a1 a2

theorem c397 : E m 3 6 7 → ¬ W m 200 3 6 → False :=
  fun a0 a1 => G0 200 3 6 7 lt67 lt79 a0 (f30 h) a1

theorem c398 : E m 3 6 7 → ¬ W m 200 3 7 → False :=
  fun a0 a1 => G1 200 3 6 7 lt67 lt79 a0 (f30 h) a1

theorem c399 : E m 0 6 8 → W m 112 1 6 → False :=
  fun a0 a1 => G1 112 0 6 8 lt68 lt89 a0 a1 bitZero

theorem c400 : E m 0 7 8 → W m 112 1 7 → False :=
  fun a0 a1 => G0 112 0 7 8 lt78 lt89 a0 a1 bitZero

theorem c401 : E m 0 7 8 → W m 112 1 8 → False :=
  fun a0 a1 => G5 112 0 7 8 lt78 lt89 a0 a1 bitZero bitZero

theorem c402 : ¬ W m 112 1 6 → ¬ E m 0 6 7 → ¬ E m 0 6 8 → False :=
  fun a0 a1 a2 => b3 (t := 0) (drops (r := 112) (i := 6) (b := 8) (by decide) (by decide) rfl a0) a1 a2

theorem c403 : W m 112 1 7 → ¬ E m 0 4 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 a3 => b22 (t := 0) (rises (r := 112) (i := 7) (b := 4) (by decide) (by decide) bitZero a0) a1 a2 a3

theorem c404 : E m 1 4 6 → ¬ W m 112 2 6 → W m 112 1 6 → False :=
  fun a0 a1 a2 => G4 112 1 4 6 lt46 lt69 a0 a1 a2

theorem c405 : E m 1 5 6 → ¬ W m 112 2 6 → W m 112 1 6 → False :=
  fun a0 a1 a2 => G4 112 1 5 6 lt56 lt69 a0 a1 a2

theorem c406 : E m 1 5 7 → W m 112 2 5 → ¬ W m 112 1 7 → False :=
  fun a0 a1 a2 => G1 112 1 5 7 lt57 lt79 a0 a1 a2

theorem c407 : E m 1 6 8 → W m 112 2 6 → ¬ W m 112 1 8 → False :=
  fun a0 a1 a2 => G1 112 1 6 8 lt68 lt89 a0 a1 a2

theorem c408 : E m 1 7 8 → W m 112 2 8 → ¬ W m 112 1 7 → ¬ W m 112 1 8 → False :=
  fun a0 a1 a2 a3 => G5 112 1 7 8 lt78 lt89 a0 a1 a2 a3

theorem c409 : W m 112 1 6 → ¬ W m 112 2 6 → ¬ E m 1 6 7 → ¬ E m 1 6 8 → False :=
  fun a0 a1 a2 a3 => b3 (t := 1) (drops (r := 112) (i := 6) (b := 8) (by decide) (by decide) a0 a1) a2 a3

theorem c410 : ¬ W m 112 1 6 → W m 112 2 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 => b21 (t := 1) (rises (r := 112) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c411 : ¬ W m 112 1 8 → W m 112 2 8 → ¬ E m 1 4 8 → ¬ E m 1 5 8 → ¬ E m 1 6 8 → ¬ E m 1 7 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b20 (t := 1) (rises (r := 112) (i := 8) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c412 : E m 2 5 6 → W m 112 3 6 → ¬ W m 112 2 5 → ¬ W m 112 2 6 → False :=
  fun a0 a1 a2 a3 => G5 112 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c413 : E m 2 6 7 → W m 112 3 6 → ¬ W m 112 2 6 → False :=
  fun a0 a1 a2 => G0 112 2 6 7 lt67 lt79 a0 a1 a2

theorem c414 : E m 2 6 8 → W m 112 3 6 → ¬ W m 112 2 8 → False :=
  fun a0 a1 a2 => G1 112 2 6 8 lt68 lt89 a0 a1 a2

theorem c415 : ¬ W m 112 2 6 → W m 112 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 => b21 (t := 2) (rises (r := 112) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c416 : E m 3 6 7 → ¬ W m 112 3 6 → False :=
  fun a0 a1 => G0 112 3 6 7 lt67 lt79 a0 (f31 h) a1

theorem c417 : ¬ W m 112 3 6 → ¬ E m 3 4 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 a2 => b21 (t := 3) (rises (r := 112) (i := 6) (b := 4) (by decide) (by decide) a0 (f31 h)) a1 a2

theorem c418 : ¬ W m 500 1 2 → ¬ E m 0 2 3 → False :=
  fun a0 a1 => b29 (t := 0) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) rfl a0) a1

theorem c419 : W m 500 1 2 → ¬ W m 500 2 2 → ¬ E m 1 2 3 → False :=
  fun a0 a1 a2 => b29 (t := 1) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c420 : W m 500 2 2 → ¬ W m 500 3 2 → ¬ E m 2 2 3 → False :=
  fun a0 a1 a2 => b29 (t := 2) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 a1) a2

theorem c421 : W m 500 3 2 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b29 (t := 3) (drops (r := 500) (i := 2) (b := 3) (by decide) (by decide) a0 (f32 h)) a1

theorem c422 : E m 0 4 7 → ¬ W m 80 1 7 → False :=
  fun a0 a1 => G3 80 0 4 7 lt47 lt79 a0 a1 rfl

theorem c423 : E m 0 5 7 → W m 80 1 5 → False :=
  fun a0 a1 => G0 80 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c424 : E m 0 5 7 → W m 80 1 7 → False :=
  fun a0 a1 => G5 80 0 5 7 lt57 lt79 a0 a1 bitZero bitZero

theorem c425 : E m 0 6 7 → ¬ W m 80 1 7 → False :=
  fun a0 a1 => G3 80 0 6 7 lt67 lt79 a0 a1 rfl

theorem c426 : ¬ W m 80 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → ¬ E m 0 4 8 → False :=
  fun a0 a1 a2 a3 a4 => b9 (t := 0) (drops (r := 80) (i := 4) (b := 8) (by decide) (by decide) rfl a0) a1 a2 a3 a4

theorem c427 : ¬ W m 80 1 6 → ¬ E m 0 6 7 → ¬ E m 0 6 8 → False :=
  fun a0 a1 a2 => b3 (t := 0) (drops (r := 80) (i := 6) (b := 8) (by decide) (by decide) rfl a0) a1 a2

theorem c428 : W m 80 1 8 → ¬ E m 0 4 8 → ¬ E m 0 5 8 → ¬ E m 0 6 8 → ¬ E m 0 7 8 → False :=
  fun a0 a1 a2 a3 a4 => b20 (t := 0) (rises (r := 80) (i := 8) (b := 4) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c429 : E m 1 4 7 → ¬ W m 80 2 4 → W m 80 1 4 → W m 80 1 7 → False :=
  fun a0 a1 a2 a3 => G2 80 1 4 7 lt47 lt79 a0 a1 a2 a3

theorem c430 : E m 1 5 8 → W m 80 2 8 → ¬ W m 80 1 5 → ¬ W m 80 1 8 → False :=
  fun a0 a1 a2 a3 => G5 80 1 5 8 lt58 lt89 a0 a1 a2 a3

theorem c431 : E m 1 6 7 → W m 80 2 6 → ¬ W m 80 1 7 → False :=
  fun a0 a1 a2 => G1 80 1 6 7 lt67 lt79 a0 a1 a2

theorem c432 : E m 1 6 7 → ¬ W m 80 2 6 → W m 80 1 6 → W m 80 1 7 → False :=
  fun a0 a1 a2 a3 => G2 80 1 6 7 lt67 lt79 a0 a1 a2 a3

theorem c433 : E m 2 4 5 → ¬ W m 80 3 5 → W m 80 2 4 → False :=
  fun a0 a1 a2 => G3 80 2 4 5 lt45 lt59 a0 a1 a2

theorem c434 : E m 2 6 8 → W m 80 3 8 → ¬ W m 80 2 6 → ¬ W m 80 2 8 → False :=
  fun a0 a1 a2 a3 => G5 80 2 6 8 lt68 lt89 a0 a1 a2 a3

theorem c435 : W m 80 2 6 → ¬ W m 80 3 6 → ¬ E m 2 6 7 → ¬ E m 2 6 8 → False :=
  fun a0 a1 a2 a3 => b3 (t := 2) (drops (r := 80) (i := 6) (b := 8) (by decide) (by decide) a0 a1) a2 a3

theorem c436 : E m 3 5 6 → W m 80 3 5 → False :=
  fun a0 a1 => G3 80 3 5 6 lt56 lt69 a0 (f33 h) a1

theorem c437 : E m 3 5 6 → W m 80 3 6 → False :=
  fun a0 a1 => G4 80 3 5 6 lt56 lt69 a0 (f33 h) a1

theorem c438 : E m 3 7 8 → ¬ W m 80 3 8 → False :=
  fun a0 a1 => G1 80 3 7 8 lt78 lt89 a0 (f34 h) a1

theorem c439 : E m 0 3 4 → W m 226 1 4 → False :=
  fun a0 a1 => G5 226 0 3 4 lt34 lt49 a0 a1 bitZero bitZero

theorem c440 : E m 0 6 8 → W m 226 1 6 → False :=
  fun a0 a1 => G1 226 0 6 8 lt68 lt89 a0 a1 bitZero

theorem c441 : E m 1 4 6 → W m 226 2 6 → ¬ W m 226 1 4 → ¬ W m 226 1 6 → False :=
  fun a0 a1 a2 a3 => G5 226 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c442 : E m 2 6 7 → W m 226 3 6 → ¬ W m 226 2 6 → False :=
  fun a0 a1 a2 => G0 226 2 6 7 lt67 lt79 a0 a1 a2

theorem c443 : E m 3 5 6 → ¬ W m 226 3 6 → False :=
  fun a0 a1 => G1 226 3 5 6 lt56 lt69 a0 (f35 h) a1

theorem c444 : E m 0 5 8 → W m 240 1 5 → False :=
  fun a0 a1 => G1 240 0 5 8 lt58 lt89 a0 a1 bitZero

theorem c445 : E m 0 6 8 → W m 240 1 6 → False :=
  fun a0 a1 => G1 240 0 6 8 lt68 lt89 a0 a1 bitZero

theorem c446 : E m 0 7 8 → W m 240 1 7 → False :=
  fun a0 a1 => G1 240 0 7 8 lt78 lt89 a0 a1 bitZero

theorem c447 : W m 240 1 8 → ¬ E m 0 4 8 → ¬ E m 0 5 8 → ¬ E m 0 6 8 → ¬ E m 0 7 8 → False :=
  fun a0 a1 a2 a3 a4 => b20 (t := 0) (rises (r := 240) (i := 8) (b := 4) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c448 : E m 1 5 6 → W m 240 2 5 → ¬ W m 240 1 6 → False :=
  fun a0 a1 a2 => G1 240 1 5 6 lt56 lt69 a0 a1 a2

theorem c449 : E m 1 5 7 → W m 240 2 5 → ¬ W m 240 1 7 → False :=
  fun a0 a1 a2 => G1 240 1 5 7 lt57 lt79 a0 a1 a2

theorem c450 : E m 1 6 7 → W m 240 2 6 → ¬ W m 240 1 6 → False :=
  fun a0 a1 a2 => G0 240 1 6 7 lt67 lt79 a0 a1 a2

theorem c451 : E m 1 6 7 → W m 240 2 6 → ¬ W m 240 1 7 → False :=
  fun a0 a1 a2 => G1 240 1 6 7 lt67 lt79 a0 a1 a2

theorem c452 : E m 1 6 8 → W m 240 2 6 → ¬ W m 240 1 8 → False :=
  fun a0 a1 a2 => G1 240 1 6 8 lt68 lt89 a0 a1 a2

theorem c453 : E m 1 7 8 → W m 240 2 7 → ¬ W m 240 1 8 → False :=
  fun a0 a1 a2 => G1 240 1 7 8 lt78 lt89 a0 a1 a2

theorem c454 : ¬ W m 240 1 5 → W m 240 2 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b19 (t := 1) (rises (r := 240) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c455 : ¬ W m 240 1 6 → W m 240 2 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 => b21 (t := 1) (rises (r := 240) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c456 : ¬ W m 240 1 7 → W m 240 2 7 → ¬ E m 1 4 7 → ¬ E m 1 5 7 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 a3 a4 => b22 (t := 1) (rises (r := 240) (i := 7) (b := 4) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c457 : E m 2 5 6 → W m 240 3 5 → ¬ W m 240 2 6 → False :=
  fun a0 a1 a2 => G1 240 2 5 6 lt56 lt69 a0 a1 a2

theorem c458 : E m 2 5 7 → W m 240 3 5 → ¬ W m 240 2 5 → False :=
  fun a0 a1 a2 => G0 240 2 5 7 lt57 lt79 a0 a1 a2

theorem c459 : E m 2 5 7 → W m 240 3 5 → ¬ W m 240 2 7 → False :=
  fun a0 a1 a2 => G1 240 2 5 7 lt57 lt79 a0 a1 a2

theorem c460 : ¬ W m 240 2 5 → W m 240 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b19 (t := 2) (rises (r := 240) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c461 : ¬ W m 240 2 6 → W m 240 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 => b21 (t := 2) (rises (r := 240) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c462 : E m 3 5 6 → ¬ W m 240 3 6 → False :=
  fun a0 a1 => G1 240 3 5 6 lt56 lt69 a0 (f36 h) a1

theorem c463 : ¬ W m 240 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b19 (t := 3) (rises (r := 240) (i := 5) (b := 4) (by decide) (by decide) a0 (f36 h)) a1

theorem c464 : E m 0 3 7 → W m 116 1 7 → False :=
  fun a0 a1 => G5 116 0 3 7 lt37 lt79 a0 a1 bitZero bitZero

theorem c465 : E m 0 3 8 → W m 116 1 8 → False :=
  fun a0 a1 => G5 116 0 3 8 lt38 lt89 a0 a1 bitZero bitZero

theorem c466 : E m 0 4 8 → W m 116 1 4 → False :=
  fun a0 a1 => G1 116 0 4 8 lt48 lt89 a0 a1 bitZero

theorem c467 : E m 0 6 7 → W m 116 1 6 → False :=
  fun a0 a1 => G1 116 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c468 : E m 1 4 7 → W m 116 2 4 → ¬ W m 116 1 4 → False :=
  fun a0 a1 a2 => G0 116 1 4 7 lt47 lt79 a0 a1 a2

theorem c469 : E m 1 5 6 → W m 116 2 5 → ¬ W m 116 1 6 → False :=
  fun a0 a1 a2 => G1 116 1 5 6 lt56 lt69 a0 a1 a2

theorem c470 : E m 1 6 7 → W m 116 2 6 → ¬ W m 116 1 6 → False :=
  fun a0 a1 a2 => G0 116 1 6 7 lt67 lt79 a0 a1 a2

theorem c471 : E m 1 6 7 → W m 116 2 6 → ¬ W m 116 1 7 → False :=
  fun a0 a1 a2 => G1 116 1 6 7 lt67 lt79 a0 a1 a2

theorem c472 : E m 1 6 8 → W m 116 2 6 → ¬ W m 116 1 6 → False :=
  fun a0 a1 a2 => G0 116 1 6 8 lt68 lt89 a0 a1 a2

theorem c473 : E m 1 6 8 → W m 116 2 6 → ¬ W m 116 1 8 → False :=
  fun a0 a1 a2 => G1 116 1 6 8 lt68 lt89 a0 a1 a2

theorem c474 : E m 1 7 8 → W m 116 2 7 → ¬ W m 116 1 8 → False :=
  fun a0 a1 a2 => G1 116 1 7 8 lt78 lt89 a0 a1 a2

theorem c475 : E m 2 4 5 → W m 116 3 5 → ¬ W m 116 2 4 → ¬ W m 116 2 5 → False :=
  fun a0 a1 a2 a3 => G5 116 2 4 5 lt45 lt59 a0 a1 a2 a3

theorem c476 : E m 2 5 6 → W m 116 3 5 → ¬ W m 116 2 6 → False :=
  fun a0 a1 a2 => G1 116 2 5 6 lt56 lt69 a0 a1 a2

theorem c477 : E m 2 6 7 → W m 116 3 6 → ¬ W m 116 2 6 → False :=
  fun a0 a1 a2 => G0 116 2 6 7 lt67 lt79 a0 a1 a2

theorem c478 : E m 2 6 7 → W m 116 3 6 → ¬ W m 116 2 7 → False :=
  fun a0 a1 a2 => G1 116 2 6 7 lt67 lt79 a0 a1 a2

theorem c479 : E m 2 6 8 → W m 116 3 6 → ¬ W m 116 2 6 → False :=
  fun a0 a1 a2 => G0 116 2 6 8 lt68 lt89 a0 a1 a2

theorem c480 : E m 3 5 6 → ¬ W m 116 3 5 → False :=
  fun a0 a1 => G0 116 3 5 6 lt56 lt69 a0 (f37 h) a1

theorem c481 : E m 3 5 6 → ¬ W m 116 3 6 → False :=
  fun a0 a1 => G1 116 3 5 6 lt56 lt69 a0 (f37 h) a1

theorem c482 : E m 0 6 8 → W m 254 1 6 → False :=
  fun a0 a1 => G1 254 0 6 8 lt68 lt89 a0 a1 bitZero

theorem c483 : E m 0 7 8 → W m 254 1 7 → False :=
  fun a0 a1 => G1 254 0 7 8 lt78 lt89 a0 a1 bitZero

theorem c484 : E m 1 5 6 → W m 254 2 5 → ¬ W m 254 1 6 → False :=
  fun a0 a1 a2 => G1 254 1 5 6 lt56 lt69 a0 a1 a2

theorem c485 : E m 1 5 7 → W m 254 2 5 → ¬ W m 254 1 7 → False :=
  fun a0 a1 a2 => G1 254 1 5 7 lt57 lt79 a0 a1 a2

theorem c486 : E m 1 6 7 → W m 254 2 6 → ¬ W m 254 1 6 → False :=
  fun a0 a1 a2 => G0 254 1 6 7 lt67 lt79 a0 a1 a2

theorem c487 : E m 1 6 7 → W m 254 2 6 → ¬ W m 254 1 7 → False :=
  fun a0 a1 a2 => G1 254 1 6 7 lt67 lt79 a0 a1 a2

theorem c488 : E m 2 3 5 → W m 254 3 3 → ¬ W m 254 2 5 → False :=
  fun a0 a1 a2 => G1 254 2 3 5 lt35 lt59 a0 a1 a2

theorem c489 : E m 2 4 5 → W m 254 3 4 → ¬ W m 254 2 5 → False :=
  fun a0 a1 a2 => G1 254 2 4 5 lt45 lt59 a0 a1 a2

theorem c490 : E m 2 4 6 → W m 254 3 4 → ¬ W m 254 2 6 → False :=
  fun a0 a1 a2 => G1 254 2 4 6 lt46 lt69 a0 a1 a2

theorem c491 : E m 2 5 6 → W m 254 3 5 → ¬ W m 254 2 6 → False :=
  fun a0 a1 a2 => G1 254 2 5 6 lt56 lt69 a0 a1 a2

theorem c492 : E m 3 2 3 → ¬ W m 254 3 3 → False :=
  fun a0 a1 => G1 254 3 2 3 lt23 lt39 a0 (f38 h) a1

theorem c493 : E m 3 2 4 → ¬ W m 254 3 4 → False :=
  fun a0 a1 => G1 254 3 2 4 lt24 lt49 a0 (f38 h) a1

theorem c494 : E m 3 3 4 → ¬ W m 254 3 4 → False :=
  fun a0 a1 => G1 254 3 3 4 lt34 lt49 a0 (f39 h) a1

theorem c495 : E m 3 4 5 → ¬ W m 254 3 5 → False :=
  fun a0 a1 => G1 254 3 4 5 lt45 lt59 a0 (f40 h) a1

theorem c496 : E m 0 4 6 → ¬ W m 368 1 4 → False :=
  fun a0 a1 => G2 368 0 4 6 lt46 lt69 a0 a1 rfl rfl

theorem c497 : E m 0 5 7 → W m 368 1 5 → False :=
  fun a0 a1 => G1 368 0 5 7 lt57 lt79 a0 a1 bitZero

theorem c498 : E m 0 6 7 → W m 368 1 6 → False :=
  fun a0 a1 => G1 368 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c499 : ¬ W m 368 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b30 (t := 0) (drops (r := 368) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c500 : E m 1 4 5 → ¬ W m 368 2 4 → W m 368 1 4 → W m 368 1 5 → False :=
  fun a0 a1 a2 a3 => G2 368 1 4 5 lt45 lt59 a0 a1 a2 a3

theorem c501 : E m 1 5 6 → W m 368 2 5 → ¬ W m 368 1 6 → False :=
  fun a0 a1 a2 => G1 368 1 5 6 lt56 lt69 a0 a1 a2

theorem c502 : ¬ W m 368 1 5 → W m 368 2 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b19 (t := 1) (rises (r := 368) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c503 : ¬ W m 368 1 6 → W m 368 2 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 => b21 (t := 1) (rises (r := 368) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c504 : E m 2 5 6 → W m 368 3 5 → ¬ W m 368 2 6 → False :=
  fun a0 a1 a2 => G1 368 2 5 6 lt56 lt69 a0 a1 a2

theorem c505 : W m 368 2 4 → ¬ W m 368 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → ¬ E m 2 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b27 (t := 2) (drops (r := 368) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c506 : ¬ W m 368 2 5 → W m 368 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b19 (t := 2) (rises (r := 368) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c507 : ¬ W m 368 2 6 → W m 368 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 => b21 (t := 2) (rises (r := 368) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c508 : E m 3 5 6 → ¬ W m 368 3 5 → False :=
  fun a0 a1 => G0 368 3 5 6 lt56 lt69 a0 (f41 h) a1

theorem c509 : E m 3 5 6 → ¬ W m 368 3 6 → False :=
  fun a0 a1 => G1 368 3 5 6 lt56 lt69 a0 (f41 h) a1

theorem c510 : W m 368 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → ¬ E m 3 4 7 → False :=
  fun a0 a1 a2 a3 => b27 (t := 3) (drops (r := 368) (i := 4) (b := 7) (by decide) (by decide) a0 (f42 h)) a1 a2 a3

theorem c511 : ¬ W m 368 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b19 (t := 3) (rises (r := 368) (i := 5) (b := 4) (by decide) (by decide) a0 (f41 h)) a1

theorem c512 : ¬ W m 320 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b1 (t := 0) (drops (r := 320) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c513 : W m 320 1 6 → ¬ W m 320 2 6 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 => b1 (t := 1) (drops (r := 320) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c514 : W m 320 2 6 → ¬ W m 320 3 6 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 => b1 (t := 2) (drops (r := 320) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c515 : W m 320 3 6 → ¬ E m 3 6 7 → False :=
  fun a0 a1 => b1 (t := 3) (drops (r := 320) (i := 6) (b := 7) (by decide) (by decide) a0 (f43 h)) a1

theorem c516 : E m 0 6 7 → W m 352 1 6 → False :=
  fun a0 a1 => G1 352 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c517 : ¬ W m 352 1 5 → ¬ E m 0 5 6 → ¬ E m 0 5 7 → False :=
  fun a0 a1 a2 => b30 (t := 0) (drops (r := 352) (i := 5) (b := 7) (by decide) (by decide) rfl a0) a1 a2

theorem c518 : ¬ W m 352 1 6 → ¬ E m 0 6 7 → False :=
  fun a0 a1 => b1 (t := 0) (drops (r := 352) (i := 6) (b := 7) (by decide) (by decide) rfl a0) a1

theorem c519 : W m 352 1 7 → ¬ E m 0 5 7 → ¬ E m 0 6 7 → False :=
  fun a0 a1 a2 => b25 (t := 0) (rises (r := 352) (i := 7) (b := 5) (by decide) (by decide) bitZero a0) a1 a2

theorem c520 : E m 1 6 7 → W m 352 2 6 → ¬ W m 352 1 6 → False :=
  fun a0 a1 a2 => G0 352 1 6 7 lt67 lt79 a0 a1 a2

theorem c521 : E m 1 6 7 → W m 352 2 6 → ¬ W m 352 1 7 → False :=
  fun a0 a1 a2 => G1 352 1 6 7 lt67 lt79 a0 a1 a2

theorem c522 : W m 352 1 5 → ¬ W m 352 2 5 → ¬ E m 1 5 6 → ¬ E m 1 5 7 → False :=
  fun a0 a1 a2 a3 => b30 (t := 1) (drops (r := 352) (i := 5) (b := 7) (by decide) (by decide) a0 a1) a2 a3

theorem c523 : W m 352 1 6 → ¬ W m 352 2 6 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 => b1 (t := 1) (drops (r := 352) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c524 : ¬ W m 352 1 6 → W m 352 2 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b24 (t := 1) (rises (r := 352) (i := 6) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c525 : ¬ W m 352 1 7 → W m 352 2 7 → ¬ E m 1 5 7 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 a3 => b25 (t := 1) (rises (r := 352) (i := 7) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c526 : E m 2 5 6 → ¬ W m 352 3 5 → W m 352 2 5 → W m 352 2 6 → False :=
  fun a0 a1 a2 a3 => G2 352 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c527 : E m 2 6 7 → W m 352 3 6 → ¬ W m 352 2 6 → False :=
  fun a0 a1 a2 => G0 352 2 6 7 lt67 lt79 a0 a1 a2

theorem c528 : E m 2 6 7 → W m 352 3 6 → ¬ W m 352 2 7 → False :=
  fun a0 a1 a2 => G1 352 2 6 7 lt67 lt79 a0 a1 a2

theorem c529 : ¬ W m 352 2 6 → W m 352 3 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b24 (t := 2) (rises (r := 352) (i := 6) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c530 : ¬ W m 352 2 7 → W m 352 3 7 → ¬ E m 2 5 7 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 a3 => b25 (t := 2) (rises (r := 352) (i := 7) (b := 5) (by decide) (by decide) a0 a1) a2 a3

theorem c531 : E m 3 6 7 → ¬ W m 352 3 7 → False :=
  fun a0 a1 => G1 352 3 6 7 lt67 lt79 a0 (f44 h) a1

theorem c532 : W m 352 3 5 → ¬ E m 3 5 6 → ¬ E m 3 5 7 → False :=
  fun a0 a1 a2 => b30 (t := 3) (drops (r := 352) (i := 5) (b := 7) (by decide) (by decide) a0 (f45 h)) a1 a2

theorem c533 : ¬ W m 352 3 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b24 (t := 3) (rises (r := 352) (i := 6) (b := 5) (by decide) (by decide) a0 (f44 h)) a1

theorem c534 : E m 0 4 5 → W m 387 1 4 → False :=
  fun a0 a1 => G0 387 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c535 : W m 387 1 6 → ¬ E m 0 0 6 → ¬ E m 0 1 6 → ¬ E m 0 2 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b31 (t := 0) (rises (r := 387) (i := 6) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5 a6

theorem c536 : E m 1 4 6 → W m 387 2 6 → ¬ W m 387 1 4 → ¬ W m 387 1 6 → False :=
  fun a0 a1 a2 a3 => G5 387 1 4 6 lt46 lt69 a0 a1 a2 a3

theorem c537 : ¬ W m 387 2 6 → W m 387 3 6 → ¬ E m 2 0 6 → ¬ E m 2 1 6 → ¬ E m 2 2 6 → ¬ E m 2 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b31 (t := 2) (rises (r := 387) (i := 6) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c538 : E m 3 5 6 → ¬ W m 387 3 6 → False :=
  fun a0 a1 => G1 387 3 5 6 lt56 lt69 a0 (f46 h) a1

theorem c539 : E m 0 4 5 → ¬ W m 144 1 5 → False :=
  fun a0 a1 => G3 144 0 4 5 lt45 lt59 a0 a1 rfl

theorem c540 : ¬ W m 144 1 7 → ¬ E m 0 7 8 → False :=
  fun a0 a1 => b4 (t := 0) (drops (r := 144) (i := 7) (b := 8) (by decide) (by decide) rfl a0) a1

theorem c541 : E m 1 5 6 → ¬ W m 144 2 6 → W m 144 1 5 → False :=
  fun a0 a1 a2 => G3 144 1 5 6 lt56 lt69 a0 a1 a2

theorem c542 : W m 144 1 7 → ¬ W m 144 2 7 → ¬ E m 1 7 8 → False :=
  fun a0 a1 a2 => b4 (t := 1) (drops (r := 144) (i := 7) (b := 8) (by decide) (by decide) a0 a1) a2

theorem c543 : E m 2 6 7 → ¬ W m 144 3 6 → W m 144 2 6 → W m 144 2 7 → False :=
  fun a0 a1 a2 a3 => G2 144 2 6 7 lt67 lt79 a0 a1 a2 a3

theorem c544 : W m 144 3 6 → ¬ E m 3 6 7 → ¬ E m 3 6 8 → False :=
  fun a0 a1 a2 => b3 (t := 3) (drops (r := 144) (i := 6) (b := 8) (by decide) (by decide) a0 (f47 h)) a1 a2

theorem c545 : ¬ W m 464 1 4 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b32 (t := 0) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) rfl a0) a1

theorem c546 : W m 464 1 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b19 (t := 0) (rises (r := 464) (i := 5) (b := 4) (by decide) (by decide) bitZero a0) a1

theorem c547 : W m 464 1 4 → ¬ W m 464 2 4 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b32 (t := 1) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c548 : ¬ W m 464 1 5 → W m 464 2 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b19 (t := 1) (rises (r := 464) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c549 : W m 464 2 4 → ¬ W m 464 3 4 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b32 (t := 2) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 a1) a2

theorem c550 : ¬ W m 464 2 5 → W m 464 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b19 (t := 2) (rises (r := 464) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c551 : W m 464 3 4 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b32 (t := 3) (drops (r := 464) (i := 4) (b := 5) (by decide) (by decide) a0 (f48 h)) a1

theorem c552 : ¬ W m 464 3 5 → ¬ E m 3 4 5 → False :=
  fun a0 a1 => b19 (t := 3) (rises (r := 464) (i := 5) (b := 4) (by decide) (by decide) a0 (f49 h)) a1

theorem c553 : E m 0 6 8 → W m 252 1 6 → False :=
  fun a0 a1 => G1 252 0 6 8 lt68 lt89 a0 a1 bitZero

theorem c554 : E m 0 7 8 → W m 252 1 7 → False :=
  fun a0 a1 => G1 252 0 7 8 lt78 lt89 a0 a1 bitZero

theorem c555 : W m 252 1 8 → ¬ E m 0 2 8 → ¬ E m 0 3 8 → ¬ E m 0 4 8 → ¬ E m 0 5 8 → ¬ E m 0 6 8 → ¬ E m 0 7 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b33 (t := 0) (rises (r := 252) (i := 8) (b := 2) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5 a6

theorem c556 : E m 1 5 6 → W m 252 2 5 → ¬ W m 252 1 6 → False :=
  fun a0 a1 a2 => G1 252 1 5 6 lt56 lt69 a0 a1 a2

theorem c557 : E m 1 5 7 → W m 252 2 5 → ¬ W m 252 1 7 → False :=
  fun a0 a1 a2 => G1 252 1 5 7 lt57 lt79 a0 a1 a2

theorem c558 : E m 1 6 7 → W m 252 2 6 → ¬ W m 252 1 6 → False :=
  fun a0 a1 a2 => G0 252 1 6 7 lt67 lt79 a0 a1 a2

theorem c559 : E m 1 6 7 → W m 252 2 6 → ¬ W m 252 1 7 → False :=
  fun a0 a1 a2 => G1 252 1 6 7 lt67 lt79 a0 a1 a2

theorem c560 : E m 1 7 8 → W m 252 2 7 → ¬ W m 252 1 8 → False :=
  fun a0 a1 a2 => G1 252 1 7 8 lt78 lt89 a0 a1 a2

theorem c561 : E m 2 3 5 → W m 252 3 3 → ¬ W m 252 2 5 → False :=
  fun a0 a1 a2 => G1 252 2 3 5 lt35 lt59 a0 a1 a2

theorem c562 : E m 2 4 5 → W m 252 3 4 → ¬ W m 252 2 5 → False :=
  fun a0 a1 a2 => G1 252 2 4 5 lt45 lt59 a0 a1 a2

theorem c563 : E m 2 4 6 → W m 252 3 4 → ¬ W m 252 2 6 → False :=
  fun a0 a1 a2 => G1 252 2 4 6 lt46 lt69 a0 a1 a2

theorem c564 : E m 2 5 7 → W m 252 3 5 → ¬ W m 252 2 7 → False :=
  fun a0 a1 a2 => G1 252 2 5 7 lt57 lt79 a0 a1 a2

theorem c565 : E m 3 4 5 → ¬ W m 252 3 5 → False :=
  fun a0 a1 => G1 252 3 4 5 lt45 lt59 a0 (f50 h) a1

theorem c566 : ¬ W m 252 3 3 → ¬ E m 3 2 3 → False :=
  fun a0 a1 => b2 (t := 3) (rises (r := 252) (i := 3) (b := 2) (by decide) (by decide) a0 (f51 h)) a1

theorem c567 : ¬ W m 252 3 4 → ¬ E m 3 2 4 → ¬ E m 3 3 4 → False :=
  fun a0 a1 a2 => b15 (t := 3) (rises (r := 252) (i := 4) (b := 2) (by decide) (by decide) a0 (f50 h)) a1 a2

theorem c568 : E m 0 5 7 → ¬ W m 96 1 7 → False :=
  fun a0 a1 => G3 96 0 5 7 lt57 lt79 a0 a1 rfl

theorem c569 : ¬ W m 96 1 6 → ¬ E m 0 6 7 → ¬ E m 0 6 8 → False :=
  fun a0 a1 a2 => b3 (t := 0) (drops (r := 96) (i := 6) (b := 8) (by decide) (by decide) rfl a0) a1 a2

theorem c570 : E m 1 6 7 → ¬ W m 96 2 6 → W m 96 1 6 → W m 96 1 7 → False :=
  fun a0 a1 a2 a3 => G2 96 1 6 7 lt67 lt79 a0 a1 a2 a3

theorem c571 : W m 96 2 6 → ¬ W m 96 3 6 → ¬ E m 2 6 7 → ¬ E m 2 6 8 → False :=
  fun a0 a1 a2 a3 => b3 (t := 2) (drops (r := 96) (i := 6) (b := 8) (by decide) (by decide) a0 a1) a2 a3

theorem c572 : E m 3 5 6 → W m 96 3 6 → False :=
  fun a0 a1 => G4 96 3 5 6 lt56 lt69 a0 (f52 h) a1

theorem c573 : E m 0 6 8 → W m 248 1 6 → False :=
  fun a0 a1 => G1 248 0 6 8 lt68 lt89 a0 a1 bitZero

theorem c574 : E m 0 7 8 → W m 248 1 7 → False :=
  fun a0 a1 => G1 248 0 7 8 lt78 lt89 a0 a1 bitZero

theorem c575 : W m 248 1 8 → ¬ E m 0 3 8 → ¬ E m 0 4 8 → ¬ E m 0 5 8 → ¬ E m 0 6 8 → ¬ E m 0 7 8 → False :=
  fun a0 a1 a2 a3 a4 a5 => b17 (t := 0) (rises (r := 248) (i := 8) (b := 3) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c576 : E m 1 5 6 → W m 248 2 5 → ¬ W m 248 1 6 → False :=
  fun a0 a1 a2 => G1 248 1 5 6 lt56 lt69 a0 a1 a2

theorem c577 : E m 1 5 7 → W m 248 2 5 → ¬ W m 248 1 7 → False :=
  fun a0 a1 a2 => G1 248 1 5 7 lt57 lt79 a0 a1 a2

theorem c578 : E m 1 6 8 → W m 248 2 6 → ¬ W m 248 1 8 → False :=
  fun a0 a1 a2 => G1 248 1 6 8 lt68 lt89 a0 a1 a2

theorem c579 : ¬ W m 248 1 7 → W m 248 2 7 → ¬ E m 1 3 7 → ¬ E m 1 4 7 → ¬ E m 1 5 7 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 a3 a4 a5 => b18 (t := 1) (rises (r := 248) (i := 7) (b := 3) (by decide) (by decide) a0 a1) a2 a3 a4 a5

theorem c580 : E m 2 5 6 → W m 248 3 5 → ¬ W m 248 2 6 → False :=
  fun a0 a1 a2 => G1 248 2 5 6 lt56 lt69 a0 a1 a2

theorem c581 : E m 2 5 7 → W m 248 3 5 → ¬ W m 248 2 7 → False :=
  fun a0 a1 a2 => G1 248 2 5 7 lt57 lt79 a0 a1 a2

theorem c582 : ¬ W m 248 2 5 → W m 248 3 5 → ¬ E m 2 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 a3 => b28 (t := 2) (rises (r := 248) (i := 5) (b := 3) (by decide) (by decide) a0 a1) a2 a3

theorem c583 : E m 3 4 5 → ¬ W m 248 3 5 → False :=
  fun a0 a1 => G1 248 3 4 5 lt45 lt59 a0 (f53 h) a1

theorem c584 : E m 3 5 6 → ¬ W m 248 3 5 → False :=
  fun a0 a1 => G0 248 3 5 6 lt56 lt69 a0 (f54 h) a1

theorem c585 : E m 0 3 5 → W m 322 1 5 → False :=
  fun a0 a1 => G5 322 0 3 5 lt35 lt59 a0 a1 bitZero bitZero

theorem c586 : E m 0 4 7 → W m 322 1 7 → False :=
  fun a0 a1 => G5 322 0 4 7 lt47 lt79 a0 a1 bitZero bitZero

theorem c587 : W m 322 1 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 => b34 (t := 0) (rises (r := 322) (i := 5) (b := 1) (by decide) (by decide) bitZero a0) a1 a2 a3 a4

theorem c588 : E m 1 5 7 → W m 322 2 7 → ¬ W m 322 1 5 → ¬ W m 322 1 7 → False :=
  fun a0 a1 a2 a3 => G5 322 1 5 7 lt57 lt79 a0 a1 a2 a3

theorem c589 : ¬ W m 322 2 7 → W m 322 3 7 → ¬ E m 2 1 7 → ¬ E m 2 2 7 → ¬ E m 2 3 7 → ¬ E m 2 4 7 → ¬ E m 2 5 7 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b12 (t := 2) (rises (r := 322) (i := 7) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c590 : E m 3 6 7 → ¬ W m 322 3 7 → False :=
  fun a0 a1 => G1 322 3 6 7 lt67 lt79 a0 (f55 h) a1

theorem c591 : E m 0 4 5 → ¬ W m 272 1 5 → False :=
  fun a0 a1 => G3 272 0 4 5 lt45 lt59 a0 a1 rfl

theorem c592 : E m 0 4 6 → ¬ W m 272 1 6 → False :=
  fun a0 a1 => G3 272 0 4 6 lt46 lt69 a0 a1 rfl

theorem c593 : ¬ W m 272 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → ¬ E m 0 4 7 → False :=
  fun a0 a1 a2 a3 => b27 (t := 0) (drops (r := 272) (i := 4) (b := 7) (by decide) (by decide) rfl a0) a1 a2 a3

theorem c594 : E m 1 4 6 → ¬ W m 272 2 6 → W m 272 1 4 → False :=
  fun a0 a1 a2 => G3 272 1 4 6 lt46 lt69 a0 a1 a2

theorem c595 : E m 1 5 6 → ¬ W m 272 2 6 → W m 272 1 5 → False :=
  fun a0 a1 a2 => G3 272 1 5 6 lt56 lt69 a0 a1 a2

theorem c596 : W m 272 1 4 → ¬ W m 272 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → ¬ E m 1 4 7 → False :=
  fun a0 a1 a2 a3 a4 => b27 (t := 1) (drops (r := 272) (i := 4) (b := 7) (by decide) (by decide) a0 a1) a2 a3 a4

theorem c597 : W m 272 1 6 → ¬ W m 272 2 6 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 => b1 (t := 1) (drops (r := 272) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c598 : E m 2 4 5 → ¬ W m 272 3 5 → W m 272 2 4 → False :=
  fun a0 a1 a2 => G3 272 2 4 5 lt45 lt59 a0 a1 a2

theorem c599 : W m 272 2 6 → ¬ W m 272 3 6 → ¬ E m 2 6 7 → False :=
  fun a0 a1 a2 => b1 (t := 2) (drops (r := 272) (i := 6) (b := 7) (by decide) (by decide) a0 a1) a2

theorem c600 : E m 3 5 6 → W m 272 3 5 → False :=
  fun a0 a1 => G3 272 3 5 6 lt56 lt69 a0 (f56 h) a1

theorem c601 : E m 3 5 6 → W m 272 3 6 → False :=
  fun a0 a1 => G4 272 3 5 6 lt56 lt69 a0 (f56 h) a1

theorem c602 : W m 272 3 6 → ¬ E m 3 6 7 → False :=
  fun a0 a1 => b1 (t := 3) (drops (r := 272) (i := 6) (b := 7) (by decide) (by decide) a0 (f56 h)) a1

theorem c603 : E m 0 6 7 → W m 64 1 6 → False :=
  fun a0 a1 => G1 64 0 6 7 lt67 lt79 a0 a1 bitZero

theorem c604 : E m 0 6 8 → W m 64 1 6 → False :=
  fun a0 a1 => G1 64 0 6 8 lt68 lt89 a0 a1 bitZero

theorem c605 : ¬ W m 64 1 6 → ¬ E m 0 6 7 → ¬ E m 0 6 8 → False :=
  fun a0 a1 a2 => b3 (t := 0) (drops (r := 64) (i := 6) (b := 8) (by decide) (by decide) rfl a0) a1 a2

theorem c606 : E m 1 6 7 → ¬ W m 64 2 7 → W m 64 1 6 → False :=
  fun a0 a1 a2 => G3 64 1 6 7 lt67 lt79 a0 a1 a2

theorem c607 : W m 64 1 6 → ¬ W m 64 2 6 → ¬ E m 1 6 7 → ¬ E m 1 6 8 → False :=
  fun a0 a1 a2 a3 => b3 (t := 1) (drops (r := 64) (i := 6) (b := 8) (by decide) (by decide) a0 a1) a2 a3

theorem c608 : E m 2 6 7 → ¬ W m 64 3 7 → W m 64 2 6 → False :=
  fun a0 a1 a2 => G3 64 2 6 7 lt67 lt79 a0 a1 a2

theorem c609 : W m 64 2 6 → ¬ W m 64 3 6 → ¬ E m 2 6 7 → ¬ E m 2 6 8 → False :=
  fun a0 a1 a2 a3 => b3 (t := 2) (drops (r := 64) (i := 6) (b := 8) (by decide) (by decide) a0 a1) a2 a3

theorem c610 : W m 64 2 7 → ¬ W m 64 3 7 → ¬ E m 2 7 8 → False :=
  fun a0 a1 a2 => b4 (t := 2) (drops (r := 64) (i := 7) (b := 8) (by decide) (by decide) a0 a1) a2

theorem c611 : E m 3 6 7 → W m 64 3 6 → False :=
  fun a0 a1 => G3 64 3 6 7 lt67 lt79 a0 (f57 h) a1

theorem c612 : W m 64 3 7 → ¬ E m 3 7 8 → False :=
  fun a0 a1 => b4 (t := 3) (drops (r := 64) (i := 7) (b := 8) (by decide) (by decide) a0 (f57 h)) a1

theorem c613 : E m 0 5 7 → W m 342 1 7 → False :=
  fun a0 a1 => G5 342 0 5 7 lt57 lt79 a0 a1 bitZero bitZero

theorem c614 : E m 1 4 7 → W m 342 2 4 → ¬ W m 342 1 7 → False :=
  fun a0 a1 a2 => G1 342 1 4 7 lt47 lt79 a0 a1 a2

theorem c615 : ¬ W m 342 1 7 → W m 342 2 7 → ¬ E m 1 1 7 → ¬ E m 1 2 7 → ¬ E m 1 3 7 → ¬ E m 1 4 7 → ¬ E m 1 5 7 → ¬ E m 1 6 7 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b12 (t := 1) (rises (r := 342) (i := 7) (b := 1) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c616 : E m 2 4 6 → W m 342 3 4 → ¬ W m 342 2 4 → False :=
  fun a0 a1 a2 => G0 342 2 4 6 lt46 lt69 a0 a1 a2

theorem c617 : E m 2 4 7 → W m 342 3 4 → ¬ W m 342 2 7 → False :=
  fun a0 a1 a2 => G1 342 2 4 7 lt47 lt79 a0 a1 a2

theorem c618 : E m 3 4 5 → ¬ W m 342 3 4 → False :=
  fun a0 a1 => G0 342 3 4 5 lt45 lt59 a0 (f58 h) a1

theorem c619 : W m 403 1 5 → ¬ E m 0 0 5 → ¬ E m 0 1 5 → ¬ E m 0 2 5 → ¬ E m 0 3 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 a2 a3 a4 a5 => b35 (t := 0) (rises (r := 403) (i := 5) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5

theorem c620 : W m 403 1 6 → ¬ E m 0 0 6 → ¬ E m 0 1 6 → ¬ E m 0 2 6 → ¬ E m 0 3 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 => b31 (t := 0) (rises (r := 403) (i := 6) (b := 0) (by decide) (by decide) bitZero a0) a1 a2 a3 a4 a5 a6

theorem c621 : E m 1 5 6 → W m 403 2 6 → ¬ W m 403 1 5 → ¬ W m 403 1 6 → False :=
  fun a0 a1 a2 a3 => G5 403 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c622 : ¬ W m 403 1 6 → W m 403 2 6 → ¬ E m 1 0 6 → ¬ E m 1 1 6 → ¬ E m 1 2 6 → ¬ E m 1 3 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 => b31 (t := 1) (rises (r := 403) (i := 6) (b := 0) (by decide) (by decide) a0 a1) a2 a3 a4 a5 a6 a7

theorem c623 : E m 2 4 6 → W m 403 3 4 → ¬ W m 403 2 6 → False :=
  fun a0 a1 a2 => G1 403 2 4 6 lt46 lt69 a0 a1 a2

theorem c624 : E m 2 5 6 → W m 403 3 5 → ¬ W m 403 2 6 → False :=
  fun a0 a1 a2 => G1 403 2 5 6 lt56 lt69 a0 a1 a2

theorem c625 : E m 3 4 5 → ¬ W m 403 3 4 → False :=
  fun a0 a1 => G0 403 3 4 5 lt45 lt59 a0 (f59 h) a1

theorem c626 : E m 3 4 5 → ¬ W m 403 3 5 → False :=
  fun a0 a1 => G1 403 3 4 5 lt45 lt59 a0 (f59 h) a1

theorem c627 : E m 0 4 5 → W m 400 1 4 → False :=
  fun a0 a1 => G1 400 0 4 5 lt45 lt59 a0 a1 bitZero

theorem c628 : E m 0 4 5 → ¬ W m 400 1 5 → False :=
  fun a0 a1 => G3 400 0 4 5 lt45 lt59 a0 a1 rfl

theorem c629 : E m 0 4 6 → ¬ W m 400 1 6 → False :=
  fun a0 a1 => G3 400 0 4 6 lt46 lt69 a0 a1 rfl

theorem c630 : E m 0 5 6 → W m 400 1 6 → False :=
  fun a0 a1 => G5 400 0 5 6 lt56 lt69 a0 a1 bitZero bitZero

theorem c631 : ¬ W m 400 1 4 → ¬ E m 0 4 5 → ¬ E m 0 4 6 → False :=
  fun a0 a1 a2 => b36 (t := 0) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) rfl a0) a1 a2

theorem c632 : W m 400 1 5 → ¬ E m 0 4 5 → False :=
  fun a0 a1 => b19 (t := 0) (rises (r := 400) (i := 5) (b := 4) (by decide) (by decide) bitZero a0) a1

theorem c633 : W m 400 1 6 → ¬ E m 0 4 6 → ¬ E m 0 5 6 → False :=
  fun a0 a1 a2 => b21 (t := 0) (rises (r := 400) (i := 6) (b := 4) (by decide) (by decide) bitZero a0) a1 a2

theorem c634 : E m 1 4 5 → W m 400 2 4 → ¬ W m 400 1 5 → False :=
  fun a0 a1 a2 => G1 400 1 4 5 lt45 lt59 a0 a1 a2

theorem c635 : E m 1 4 5 → ¬ W m 400 2 5 → W m 400 1 4 → False :=
  fun a0 a1 a2 => G3 400 1 4 5 lt45 lt59 a0 a1 a2

theorem c636 : E m 1 4 6 → W m 400 2 4 → ¬ W m 400 1 6 → False :=
  fun a0 a1 a2 => G1 400 1 4 6 lt46 lt69 a0 a1 a2

theorem c637 : E m 1 4 6 → ¬ W m 400 2 6 → W m 400 1 4 → False :=
  fun a0 a1 a2 => G3 400 1 4 6 lt46 lt69 a0 a1 a2

theorem c638 : E m 1 5 6 → W m 400 2 5 → ¬ W m 400 1 6 → False :=
  fun a0 a1 a2 => G1 400 1 5 6 lt56 lt69 a0 a1 a2

theorem c639 : E m 1 5 6 → W m 400 2 6 → ¬ W m 400 1 5 → ¬ W m 400 1 6 → False :=
  fun a0 a1 a2 a3 => G5 400 1 5 6 lt56 lt69 a0 a1 a2 a3

theorem c640 : W m 400 1 4 → ¬ W m 400 2 4 → ¬ E m 1 4 5 → ¬ E m 1 4 6 → False :=
  fun a0 a1 a2 a3 => b36 (t := 1) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c641 : ¬ W m 400 1 4 → W m 400 2 4 → False :=
  fun a0 a1 => b37 (t := 1) (rises (r := 400) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c642 : W m 400 1 5 → ¬ W m 400 2 5 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 => b38 (t := 1) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c643 : ¬ W m 400 1 5 → W m 400 2 5 → ¬ E m 1 4 5 → False :=
  fun a0 a1 a2 => b19 (t := 1) (rises (r := 400) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c644 : W m 400 1 6 → ¬ W m 400 2 6 → False :=
  fun a0 a1 => b39 (t := 1) (drops (r := 400) (i := 6) (b := 6) (by decide) (by decide) a0 a1)

theorem c645 : ¬ W m 400 1 6 → W m 400 2 6 → ¬ E m 1 4 6 → ¬ E m 1 5 6 → False :=
  fun a0 a1 a2 a3 => b21 (t := 1) (rises (r := 400) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c646 : E m 2 4 5 → ¬ W m 400 3 5 → W m 400 2 4 → False :=
  fun a0 a1 a2 => G3 400 2 4 5 lt45 lt59 a0 a1 a2

theorem c647 : E m 2 4 6 → ¬ W m 400 3 4 → W m 400 2 4 → W m 400 2 6 → False :=
  fun a0 a1 a2 a3 => G2 400 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c648 : E m 2 4 6 → W m 400 3 6 → ¬ W m 400 2 4 → ¬ W m 400 2 6 → False :=
  fun a0 a1 a2 a3 => G5 400 2 4 6 lt46 lt69 a0 a1 a2 a3

theorem c649 : E m 2 5 6 → W m 400 3 5 → ¬ W m 400 2 6 → False :=
  fun a0 a1 a2 => G1 400 2 5 6 lt56 lt69 a0 a1 a2

theorem c650 : E m 2 5 6 → ¬ W m 400 3 5 → W m 400 2 5 → W m 400 2 6 → False :=
  fun a0 a1 a2 a3 => G2 400 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c651 : E m 2 5 6 → W m 400 3 6 → ¬ W m 400 2 5 → ¬ W m 400 2 6 → False :=
  fun a0 a1 a2 a3 => G5 400 2 5 6 lt56 lt69 a0 a1 a2 a3

theorem c652 : W m 400 2 4 → ¬ W m 400 3 4 → ¬ E m 2 4 5 → ¬ E m 2 4 6 → False :=
  fun a0 a1 a2 a3 => b36 (t := 2) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) a0 a1) a2 a3

theorem c653 : ¬ W m 400 2 4 → W m 400 3 4 → False :=
  fun a0 a1 => b37 (t := 2) (rises (r := 400) (i := 4) (b := 4) (by decide) (by decide) a0 a1)

theorem c654 : W m 400 2 5 → ¬ W m 400 3 5 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 => b38 (t := 2) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 a1) a2

theorem c655 : ¬ W m 400 2 5 → W m 400 3 5 → ¬ E m 2 4 5 → False :=
  fun a0 a1 a2 => b19 (t := 2) (rises (r := 400) (i := 5) (b := 4) (by decide) (by decide) a0 a1) a2

theorem c656 : W m 400 2 6 → ¬ W m 400 3 6 → False :=
  fun a0 a1 => b39 (t := 2) (drops (r := 400) (i := 6) (b := 6) (by decide) (by decide) a0 a1)

theorem c657 : ¬ W m 400 2 6 → W m 400 3 6 → ¬ E m 2 4 6 → ¬ E m 2 5 6 → False :=
  fun a0 a1 a2 a3 => b21 (t := 2) (rises (r := 400) (i := 6) (b := 4) (by decide) (by decide) a0 a1) a2 a3

theorem c658 : E m 3 4 5 → W m 400 3 4 → False :=
  fun a0 a1 => G3 400 3 4 5 lt45 lt59 a0 (f60 h) a1

theorem c659 : E m 3 4 6 → W m 400 3 4 → W m 400 3 6 → False :=
  fun a0 a1 a2 => G2 400 3 4 6 lt46 lt69 a0 (f61 h) a1 a2

theorem c660 : E m 3 4 6 → ¬ W m 400 3 4 → ¬ W m 400 3 6 → False :=
  fun a0 a1 a2 => G5 400 3 4 6 lt46 lt69 a0 (f62 h) a1 a2

theorem c661 : E m 3 5 6 → W m 400 3 5 → W m 400 3 6 → False :=
  fun a0 a1 a2 => G2 400 3 5 6 lt56 lt69 a0 (f60 h) a1 a2

theorem c662 : E m 3 5 6 → ¬ W m 400 3 5 → ¬ W m 400 3 6 → False :=
  fun a0 a1 a2 => G5 400 3 5 6 lt56 lt69 a0 (f62 h) a1 a2

theorem c663 : W m 400 3 4 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → False :=
  fun a0 a1 a2 => b36 (t := 3) (drops (r := 400) (i := 4) (b := 6) (by decide) (by decide) a0 (f61 h)) a1 a2

theorem c664 : W m 400 3 5 → ¬ E m 3 5 6 → False :=
  fun a0 a1 => b38 (t := 3) (drops (r := 400) (i := 5) (b := 6) (by decide) (by decide) a0 (f60 h)) a1

theorem c665 : ¬ W m 400 3 6 → ¬ E m 3 4 6 → ¬ E m 3 5 6 → False :=
  fun a0 a1 a2 => b21 (t := 3) (rises (r := 400) (i := 6) (b := 4) (by decide) (by decide) a0 (f62 h)) a1 a2

theorem c666 : E m 0 7 8 → W m 128 1 7 → False :=
  fun a0 a1 => G1 128 0 7 8 lt78 lt89 a0 a1 bitZero

theorem c667 : ¬ W m 128 1 7 → ¬ E m 0 7 8 → False :=
  fun a0 a1 => b4 (t := 0) (drops (r := 128) (i := 7) (b := 8) (by decide) (by decide) rfl a0) a1

theorem c668 : W m 128 1 8 → ¬ E m 0 7 8 → False :=
  fun a0 a1 => b40 (t := 0) (rises (r := 128) (i := 8) (b := 7) (by decide) (by decide) bitZero a0) a1

theorem c669 : E m 1 7 8 → W m 128 2 7 → ¬ W m 128 1 8 → False :=
  fun a0 a1 a2 => G1 128 1 7 8 lt78 lt89 a0 a1 a2

theorem c670 : E m 1 7 8 → ¬ W m 128 2 8 → W m 128 1 7 → False :=
  fun a0 a1 a2 => G3 128 1 7 8 lt78 lt89 a0 a1 a2

theorem c671 : W m 128 1 7 → ¬ W m 128 2 7 → ¬ E m 1 7 8 → False :=
  fun a0 a1 a2 => b4 (t := 1) (drops (r := 128) (i := 7) (b := 8) (by decide) (by decide) a0 a1) a2

theorem c672 : ¬ W m 128 1 7 → W m 128 2 7 → False :=
  fun a0 a1 => b41 (t := 1) (rises (r := 128) (i := 7) (b := 7) (by decide) (by decide) a0 a1)

theorem c673 : E m 2 7 8 → ¬ W m 128 3 7 → W m 128 2 7 → W m 128 2 8 → False :=
  fun a0 a1 a2 a3 => G2 128 2 7 8 lt78 lt89 a0 a1 a2 a3

theorem c674 : E m 2 7 8 → ¬ W m 128 3 8 → W m 128 2 7 → False :=
  fun a0 a1 a2 => G3 128 2 7 8 lt78 lt89 a0 a1 a2

theorem c675 : W m 128 2 7 → ¬ W m 128 3 7 → ¬ E m 2 7 8 → False :=
  fun a0 a1 a2 => b4 (t := 2) (drops (r := 128) (i := 7) (b := 8) (by decide) (by decide) a0 a1) a2

theorem c676 : E m 3 7 8 → W m 128 3 7 → W m 128 3 8 → False :=
  fun a0 a1 a2 => G2 128 3 7 8 lt78 lt89 a0 (f63 h) a1 a2

theorem c677 : W m 128 3 7 → ¬ E m 3 7 8 → False :=
  fun a0 a1 => b4 (t := 3) (drops (r := 128) (i := 7) (b := 8) (by decide) (by decide) a0 (f63 h)) a1

theorem c678 : W m 128 3 7 → W m 128 3 8 → False :=
  by
    intro a0 a1
    have u0 := (c676 h · a0 a1)
    exact c677 h a0 u0

theorem c679 : W m 128 2 7 → W m 128 2 8 → ¬ W m 128 3 7 → False :=
  by
    intro a0 a1 a2
    have u0 := (c673 h · a2 a0 a1)
    exact c675 h a0 a2 u0

theorem c680 : W m 400 3 5 → W m 400 3 6 → False :=
  by
    intro a0 a1
    have u0 := (c661 h · a0 a1)
    exact c664 h a0 u0

theorem c681 : W m 400 3 4 → W m 400 3 6 → False :=
  by
    intro a0 a1
    have u0 := (c658 h · a0)
    have u1 := (c659 h · a0 a1)
    exact c663 h a0 u0 u1

theorem c682 : W m 400 2 5 → W m 400 2 6 → ¬ W m 400 3 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c650 h · a2 a0 a1)
    exact c654 h a0 a2 u0

theorem c683 : W m 400 2 4 → W m 400 2 6 → W m 400 3 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c681 h · a2)
    have u1 := (c680 h · a2)
    have u2 := (c646 h · u1 a0)
    have u3 := (c647 h · u0 a0 a1)
    exact c652 h a0 u0 u2 u3

theorem c684 : ¬ E m 2 4 5 → ¬ E m 1 7 8 → W m 112 2 8 → W m 224 3 7 → ¬ E m 2 6 7 → ¬ E m 1 6 8 → ¬ W m 400 2 5 → ¬ E m 3 4 5 → ¬ E m 1 6 7 → ¬ W m 240 1 7 → ¬ W m 112 1 8 → ¬ W m 224 1 7 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    have u0 := (c551 h · a7)
    have u1 := yes (c463 h · a7)
    have u2 := (c549 h · u0 a0)
    have u3 := yes (c460 h · u1 a0)
    have u4 := (c449 h · u3 a9)
    have u5 := (c336 h a11 · u4 a8)
    have u6 := yes (c348 h u5 a3 · a4)
    have u7 := yes (c459 h u6 u1 ·)
    have u8 := yes (c456 h a9 u7 · u4 a8)
    have u9 := (c33 h · u8)
    have u10 := (c35 h u8 ·)
    have u11 := (c547 h · u2 u9)
    have u12 := yes (c411 h a10 a2 u10 · a5 a1)
    have u13 := yes (c545 h u11 ·)
    have u14 := (c38 h · u12)
    have u15 := yes (c628 h u13 ·)
    exact c642 h u15 a6 u14

theorem c685 : ¬ E m 1 6 8 → ¬ W m 400 2 5 → ¬ E m 3 4 5 → W m 112 3 6 → W m 320 2 6 → ¬ E m 1 6 7 → W m 64 1 6 → ¬ W m 352 1 7 → ¬ W m 240 1 7 → ¬ W m 112 1 8 → ¬ W m 112 1 7 → ¬ W m 224 1 7 → ¬ W m 208 1 7 → ¬ W m 16 2 7 → ¬ W m 64 3 7 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
    have u0 := yes (c607 h a6 · a5 a0)
    have u1 := (c608 h · a14 u0)
    have u2 := yes (c514 h a4 · u1)
    have u3 := yes (c515 h u2 ·)
    have u4 := yes (c317 h u3 ·)
    have u5 := yes (c350 h u3 ·)
    have u6 := yes (c531 h u3 ·)
    have u7 := (c611 h u3 ·)
    have u8 := yes (c609 h u0 u7 u1 ·)
    have u9 := yes (c414 h u8 a3 ·)
    have u10 := (c408 h · u9 a10 a9)
    have u11 := yes (c684 h · u10 u9 u5 u1 a0 a1 a2 a5 a8 a9 a11)
    have u12 := (c58 h u11 ·)
    have u13 := (c60 h u11 ·)
    have u14 := yes (c315 h · u4 u12 u13 u1)
    have u15 := yes (c530 h · u6 u13 u1)
    have u16 := yes (c525 h a7 u15 · a5)
    have u17 := (c190 h u16 a13 ·)
    have u18 := yes (c306 h u16 u14 · a12)
    have u19 := (c183 h · u17)
    exact c303 h u18 u19

theorem c686 : E m 2 4 6 → W m 386 3 6 → ¬ W m 386 2 6 → ¬ W m 386 1 4 → W m 464 1 4 → ¬ W m 464 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c57 h · a0)
    have u1 := (c549 h · a5 u0)
    have u2 := yes (c547 h a4 u1 ·)
    have u3 := (c98 h u2 · a3)
    exact c100 h a0 a1 u3 a2

theorem c687 : W m 400 2 6 → ¬ E m 3 4 5 → ¬ E m 3 4 6 → W m 352 2 6 → W m 320 2 6 → ¬ E m 1 6 7 → W m 64 1 6 → ¬ W m 352 1 7 → ¬ W m 240 1 7 → ¬ W m 112 1 8 → ¬ W m 112 1 7 → ¬ W m 224 1 7 → ¬ W m 208 1 7 → ¬ E m 0 5 7 → ¬ W m 16 2 7 → ¬ W m 64 3 7 → ¬ E m 3 5 6 → ¬ W m 400 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17
    have u0 := (c551 h · a1)
    have u1 := yes (c417 h · a2 a16)
    have u2 := (c682 h · a0 a17)
    have u3 := yes (c685 h · u2 a1 u1 a4 a5 a6 a7 a8 a9 a10 a11 a12 a14 a15)
    have u4 := (c40 h · u3)
    have u5 := (c41 h · u3)
    have u6 := (c42 h · u3)
    have u7 := (c44 h · u3)
    have u8 := (c46 h · u3)
    have u9 := (c407 h u3 · a9)
    have u10 := yes (c645 h · a0 u7 u8)
    have u11 := (c642 h · u2 u8)
    have u12 := (c413 h · u1 u9)
    have u13 := (c630 h · u10)
    have u14 := (c628 h · u11)
    have u15 := yes (c514 h a4 · u12)
    have u16 := yes (c633 h u10 · u13)
    have u17 := yes (c517 h · u13 a13)
    have u18 := yes (c545 h · u14)
    have u19 := yes (c515 h u15 ·)
    have u20 := (c96 h u16 ·)
    have u21 := (c97 h u16 ·)
    have u22 := (c86 h · u19)
    have u23 := (c87 h · u19)
    have u24 := (c88 h · u19)
    have u25 := (c93 h · u19)
    have u26 := (c99 h u21 · u4 u5 u6 u7 u8)
    have u27 := yes (c101 h · u22 u23 u24 a2 a16)
    have u28 := (c532 h · a16 u25)
    have u29 := (c686 h · u27 u26 u20 u18 u0)
    have u30 := yes (c415 h u9 u1 u29 ·)
    have u31 := yes (c412 h u30 u1 · u9)
    have u32 := (c526 h u30 u28 · a3)
    have u33 := (c406 h · u31 a10)
    exact c522 h u17 u32 u8 u33

theorem c688 : E m 2 5 6 → W m 16 1 4 → ¬ W m 400 1 5 → ¬ W m 16 3 6 → ¬ W m 400 2 6 → W m 400 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c193 h a0 a3 ·)
    have u1 := yes (c651 h a0 a5 · a4)
    have u2 := (c186 h · u0 a1)
    exact c643 h a2 u1 u2

theorem c689 : ¬ E m 0 4 5 → ¬ W m 336 3 4 → ¬ W m 16 3 6 → ¬ E m 1 4 6 → ¬ W m 112 2 6 → ¬ W m 400 2 6 → W m 112 3 6 → W m 336 2 6 → ¬ E m 0 4 8 → ¬ E m 0 4 7 → ¬ W m 16 2 7 → W m 400 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    have u0 := (c644 h · a5)
    have u1 := (c629 h · u0)
    have u2 := (c680 h · a11)
    have u3 := (c632 h · a0)
    have u4 := yes (c185 h · a0 u1 a9 a8)
    have u5 := yes (c631 h · a0 u1)
    have u6 := yes (c360 h · a0 u1 a9)
    have u7 := (c188 h · a10 u4)
    have u8 := (c688 h · u4 u3 a2 a5 a11)
    have u9 := (c654 h · u2 u8)
    have u10 := yes (c415 h a4 a6 · u8)
    have u11 := (c635 h · u9 u5)
    have u12 := (c368 h u10 a1 · a7)
    exact c365 h u6 u12 u11 a3 u7

theorem c690 : ¬ W m 112 2 6 → ¬ W m 400 2 6 → ¬ E m 3 4 5 → W m 112 3 6 → ¬ E m 3 4 6 → W m 320 2 6 → W m 336 2 6 → ¬ E m 1 6 7 → W m 112 1 6 → ¬ E m 0 4 8 → ¬ E m 0 4 7 → ¬ W m 16 2 7 → W m 400 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    have u0 := (c680 h · a12)
    have u1 := (c404 h · a0 a8)
    have u2 := (c405 h · a0 a8)
    have u3 := yes (c409 h a8 a0 a7 ·)
    have u4 := (c413 h · a3 a0)
    have u5 := (c54 h · u3)
    have u6 := yes (c514 h a5 · u4)
    have u7 := yes (c515 h u6 ·)
    have u8 := (c92 h · u7)
    have u9 := (c197 h u7 ·)
    have u10 := (c373 h · a2 a4 u8)
    have u11 := yes (c689 h · u10 u9 u1 a0 a1 a3 a6 a9 a10 a11 a12)
    have u12 := yes (c183 h u11 ·)
    have u13 := yes (c628 h u11 ·)
    have u14 := (c190 h · a11 u12)
    have u15 := yes (c191 h u12 · u2 u14 u5)
    have u16 := yes (c642 h u13 · u2)
    have u17 := (c193 h · u9 u15)
    exact c654 h u16 u0 u17

theorem c691 : ¬ E m 3 4 5 → ¬ E m 3 4 6 → W m 352 2 6 → W m 320 2 6 → W m 336 2 6 → ¬ E m 1 6 7 → W m 64 1 6 → W m 112 1 6 → ¬ W m 352 1 7 → ¬ W m 240 1 7 → ¬ W m 112 1 8 → ¬ W m 112 1 7 → ¬ W m 224 1 7 → ¬ W m 208 1 7 → ¬ E m 0 4 8 → ¬ E m 0 5 7 → ¬ E m 0 4 7 → ¬ W m 16 2 7 → ¬ W m 64 3 7 → ¬ E m 3 5 6 → W m 400 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
    have u0 := yes (c417 h · a1 a19)
    have u1 := (c680 h · a20)
    have u2 := (c687 h · a0 a1 a2 a3 a5 a6 a8 a9 a10 a11 a12 a13 a15 a17 a18 a19 u1)
    have u3 := yes (c690 h · u2 a0 u0 a1 a3 a4 a5 a7 a14 a16 a17 a20)
    have u4 := (c407 h · u3 a10)
    have u5 := yes (c607 h a6 · a5 u4)
    have u6 := yes (c685 h u4 · a0 u0 a3 a5 a6 a8 a9 a10 a11 a12 a13 a17 a18)
    have u7 := (c608 h · a18 u5)
    have u8 := yes (c654 h u6 u1 ·)
    have u9 := yes (c514 h a3 · u7)
    have u10 := (c70 h u8 ·)
    have u11 := yes (c515 h u9 ·)
    have u12 := yes (c609 h u5 · u7 u10)
    exact c611 h u11 u12

theorem c692 : E m 2 5 6 → W m 244 3 5 → W m 320 2 6 → ¬ E m 1 6 7 → ¬ W m 224 1 7 → ¬ W m 244 1 7 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c61 h a0 ·)
    have u1 := (c69 h a0 ·)
    have u2 := yes (c120 h a0 a1 ·)
    have u3 := yes (c514 h a2 · u1)
    have u4 := (c114 h · u2 a5)
    have u5 := yes (c515 h u3 ·)
    have u6 := (c336 h a4 · u4 a3)
    have u7 := yes (c350 h u5 ·)
    exact c348 h u6 u7 u0 u1

theorem c693 : ¬ W m 400 2 6 → ¬ E m 2 6 7 → E m 3 6 7 → ¬ E m 2 5 6 → ¬ W m 336 3 4 → W m 112 3 6 → W m 336 2 6 → ¬ E m 1 6 7 → W m 64 1 6 → ¬ W m 112 1 8 → ¬ E m 0 4 8 → ¬ E m 0 4 7 → ¬ W m 16 2 7 → W m 400 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
    have u0 := (c611 h a2 ·)
    have u1 := (c197 h a2 ·)
    have u2 := (c644 h · a0)
    have u3 := yes (c657 h a0 a13 · a3)
    have u4 := (c68 h u3 ·)
    have u5 := yes (c648 h u3 a13 · a0)
    have u6 := (c609 h · u0 a1 u4)
    have u7 := yes (c641 h · u5)
    have u8 := (c636 h · u5 u2)
    have u9 := yes (c607 h a8 u6 a7 ·)
    have u10 := (c627 h · u7)
    have u11 := (c407 h u9 · a9)
    exact c689 h u10 a4 u1 u8 u11 a0 a5 a6 a10 a11 a12 a13

theorem c694 : E m 1 3 7 → W m 370 2 7 → W m 244 2 7 → E m 0 7 8 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c25 h · a3)
    have u1 := (c27 h · a3)
    have u2 := (c21 h · a3)
    have u3 := (c22 h · a3)
    have u4 := (c20 h · a3)
    have u5 := (c28 h · a3)
    have u6 := (c266 h · u4 u2 u3 u0 u1 u5)
    have u7 := (c110 h a3 ·)
    have u8 := yes (c112 h a0 a2 · u7)
    have u9 := yes (c267 h a0 a1 · u6)
    have u10 := yes (c111 h u8 ·)
    exact c265 h u10 u9

theorem c695 : ¬ E m 1 5 7 → ¬ W m 400 2 4 → ¬ E m 2 6 7 → W m 224 3 7 → E m 3 4 5 → ¬ E m 1 6 7 → E m 0 7 8 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c583 h a4 ·)
    have u1 := yes (c286 h a4 ·)
    have u2 := yes (c270 h a4 ·)
    have u3 := yes (c126 h a4 ·)
    have u4 := (c574 h a6 ·)
    have u5 := (c322 h a6 ·)
    have u6 := (c279 h a6 ·)
    have u7 := (c336 h u5 · a0 a5)
    have u8 := yes (c348 h u7 a3 · a2)
    have u9 := yes (c123 h u8 u3 ·)
    have u10 := yes (c268 h u8 u2 ·)
    have u11 := yes (c283 h u8 u1 ·)
    have u12 := yes (c581 h u8 u0 ·)
    have u13 := (c694 h · u10 u9 a6)
    have u14 := yes (c579 h u4 u12 u13 · a0 a5)
    have u15 := (c33 h · u14)
    have u16 := (c34 h · u14)
    have u17 := yes (c280 h u14 u11 · u6)
    have u18 := (c640 h · a1 u15 u16)
    have u19 := (c276 h · u17)
    have u20 := (c277 h · u17)
    exact c631 h u18 u19 u20

theorem c696 : E m 1 5 7 → E m 3 4 5 → E m 0 7 8 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c583 h a1 ·)
    have u1 := yes (c125 h a1 ·)
    have u2 := (c574 h a2 ·)
    have u3 := (c554 h a2 ·)
    have u4 := (c483 h a2 ·)
    have u5 := (c110 h a2 ·)
    have u6 := (c114 h a0 · u5)
    have u7 := (c485 h a0 · u4)
    have u8 := (c557 h a0 · u3)
    have u9 := (c577 h a0 · u2)
    have u10 := (c119 h · u1 u6)
    have u11 := yes (c582 h u9 u0 · u10)
    have u12 := (c488 h u11 · u7)
    have u13 := (c561 h u11 · u8)
    have u14 := (c492 h · u12)
    exact c566 h u13 u14

theorem c697 : E m 3 6 7 → ¬ E m 2 6 7 → E m 3 4 5 → W m 112 3 6 → ¬ E m 1 6 7 → E m 0 7 8 → ¬ W m 16 2 7 → W m 400 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c696 h · a2 a5)
    have u1 := (c110 h a5 ·)
    have u2 := (c322 h a5 ·)
    have u3 := (c28 h · a5)
    have u4 := yes (c512 h · u3)
    have u5 := yes (c513 h u4 · a4)
    have u6 := yes (c126 h a2 ·)
    have u7 := (c692 h · u6 u5 a4 u2 u1)
    have u8 := (c371 h a2 ·)
    have u9 := yes (c362 h · u3)
    have u10 := yes (c366 h u9 · a4)
    have u11 := (c31 h · a5)
    have u12 := yes (c605 h · u3 u11)
    have u13 := (c401 h a5 ·)
    have u14 := (c30 h · a5)
    have u15 := (c25 h · a5)
    have u16 := yes (c350 h a0 ·)
    have u17 := yes (c693 h · a1 a0 u7 u8 a3 u10 a4 u12 u13 u14 u15 a6 a7)
    have u18 := yes (c695 h u0 · a1 u16 a2 a4 a5)
    exact c683 h u18 u17 a7

theorem c698 : ¬ E m 3 4 6 → ¬ E m 1 6 7 → E m 0 7 8 → ¬ W m 16 2 7 → ¬ W m 64 3 7 → ¬ E m 3 5 6 → W m 400 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c28 h · a2)
    have u1 := yes (c518 h · u0)
    have u2 := yes (c523 h u1 · a1)
    have u3 := yes (c512 h · u0)
    have u4 := yes (c513 h u3 · a1)
    have u5 := yes (c362 h · u0)
    have u6 := yes (c366 h u5 · a1)
    have u7 := (c31 h · a2)
    have u8 := yes (c605 h · u0 u7)
    have u9 := yes (c402 h · u0 u7)
    have u10 := (c27 h · a2)
    have u11 := (c519 h · u10 u0)
    have u12 := (c446 h a2 ·)
    have u13 := (c401 h a2 ·)
    have u14 := (c400 h a2 ·)
    have u15 := (c322 h a2 ·)
    have u16 := (c302 h a2 ·)
    have u17 := (c30 h · a2)
    have u18 := (c25 h · a2)
    have u19 := yes (c352 h · a5)
    have u20 := yes (c417 h · a0 a5)
    have u21 := yes (c691 h · a0 u2 u4 u6 a1 u8 u9 u11 u12 u13 u14 u15 u16 u17 u10 u18 a3 a4 a5 a6)
    have u22 := (c696 h · u21 a2)
    have u23 := (c336 h u15 · u22 a1)
    have u24 := (c341 h · u19 u23)
    have u25 := yes (c514 h u4 · u24)
    have u26 := (c697 h · u24 u21 u20 a1 a2 a3 a6)
    exact c515 h u25 u26

theorem c699 : E m 0 7 8 → ¬ W m 64 2 7 → ¬ W m 16 2 7 → ¬ W m 64 3 7 → ¬ E m 3 5 6 → W m 400 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c352 h · a4)
    have u1 := (c28 h · a0)
    have u2 := (c31 h · a0)
    have u3 := (c110 h a0 ·)
    have u4 := (c158 h a0 ·)
    have u5 := (c322 h a0 ·)
    have u6 := (c446 h a0 ·)
    have u7 := yes (c605 h · u1 u2)
    have u8 := (c606 h · a1 u7)
    have u9 := (c168 h u4 · u8)
    have u10 := yes (c698 h · u8 a0 a2 a3 a4 a5)
    have u11 := (c82 h · u10)
    have u12 := (c89 h u10 ·)
    have u13 := yes (c127 h u10 ·)
    have u14 := yes (c463 h · u11)
    have u15 := yes (c182 h · u12)
    have u16 := yes (c176 h u9 u15 ·)
    have u17 := yes (c341 h u16 u0 ·)
    have u18 := yes (c336 h u5 u17 · u8)
    have u19 := (c114 h u18 · u3)
    have u20 := (c449 h u18 · u6)
    have u21 := (c119 h · u13 u19)
    exact c460 h u20 u14 u21

theorem c700 : E m 0 5 8 → ¬ W m 400 2 5 → ¬ E m 2 4 6 → ¬ W m 368 3 4 → ¬ E m 2 6 7 → ¬ E m 0 6 7 → W m 240 3 5 → E m 1 7 8 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c53 h · a7)
    have u1 := yes (c512 h · a5)
    have u2 := yes (c513 h u1 · u0)
    have u3 := yes (c514 h u2 · a4)
    have u4 := yes (c515 h u3 ·)
    have u5 := yes (c531 h u4 ·)
    have u6 := (c52 h · a7)
    have u7 := (c8 h · a0)
    have u8 := (c9 h · a0)
    have u9 := (c10 h · a0)
    have u10 := (c444 h a0 ·)
    have u11 := yes (c499 h · u8 u9)
    have u12 := (c519 h · u9 a5)
    have u13 := (c525 h u12 · u6 u0)
    have u14 := yes (c530 h u13 u5 · a4)
    have u15 := (c60 h · u14)
    have u16 := (c75 h · u14)
    have u17 := yes (c458 h u14 a6 ·)
    have u18 := (c505 h · a3 u15 a2 u16)
    have u19 := yes (c454 h u10 u17 ·)
    have u20 := (c500 h u19 u18 · u11)
    have u21 := (c635 h u19 a1 ·)
    have u22 := (c496 h · u20)
    exact c631 h u21 u7 u22

theorem c701 : W m 64 1 6 → ¬ E m 3 4 5 → E m 1 7 8 → ¬ E m 0 7 8 → ¬ W m 64 3 7 → ¬ W m 400 3 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c551 h · a1)
    have u1 := yes (c463 h · a1)
    have u2 := (c56 h · a2)
    have u3 := (c53 h · a2)
    have u4 := (c603 h · a0)
    have u5 := (c604 h · a0)
    have u6 := yes (c607 h a0 · u3 u2)
    have u7 := yes (c512 h · u4)
    have u8 := (c608 h · a4 u6)
    have u9 := yes (c513 h u7 · u3)
    have u10 := yes (c514 h u9 · u8)
    have u11 := yes (c515 h u10 ·)
    have u12 := (c89 h · u11)
    have u13 := (c92 h · u11)
    have u14 := yes (c350 h u11 ·)
    have u15 := (c611 h u11 ·)
    have u16 := (c510 h · a1 u12 u13)
    have u17 := yes (c609 h u6 u15 u8 ·)
    have u18 := (c68 h · u17)
    have u19 := (c70 h · u17)
    have u20 := (c654 h · a5 u19)
    have u21 := (c700 h · u20 u18 u16 u8 u4 u1 a2)
    have u22 := (c325 h · u21 u5 a3)
    have u23 := (c332 h a2 · u22)
    have u24 := yes (c348 h u23 u14 · u8)
    have u25 := (c60 h · u24)
    have u26 := yes (c459 h u24 u1 ·)
    have u27 := (c549 h · u0 u25)
    have u28 := yes (c453 h a2 u26 ·)
    have u29 := yes (c447 h u28 · u21 u5 a3)
    have u30 := (c1 h · u29)
    have u31 := (c2 h · u29)
    have u32 := yes (c545 h · u30)
    have u33 := yes (c631 h · u30 u31)
    have u34 := yes (c547 h u32 u27 ·)
    exact c635 h u34 u20 u33

theorem c702 : ¬ E m 0 6 8 → W m 464 2 5 → W m 368 2 5 → ¬ E m 2 6 7 → ¬ W m 64 1 6 → W m 368 3 5 → E m 1 7 8 → ¬ E m 0 7 8 → W m 352 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c55 h · a6)
    have u1 := (c52 h · a6)
    have u2 := yes (c605 h a4 · a0)
    have u3 := (c161 h · a0 a7)
    have u4 := (c498 h u2 ·)
    have u5 := (c516 h u2 ·)
    have u6 := (c164 h a6 · u3)
    have u7 := (c501 h · a2 u4)
    have u8 := (c176 h u6 · a3)
    have u9 := (c524 h u5 · u7)
    have u10 := yes (c182 h u8 ·)
    have u11 := yes (c529 h u9 a8 ·)
    have u12 := (c197 h u10 ·)
    have u13 := yes (c504 h u11 a5 ·)
    have u14 := (c193 h u11 u12 ·)
    have u15 := yes (c503 h u4 u13 · u7)
    have u16 := (c191 h · u14 u7 u1 u0)
    have u17 := (c32 h · u15)
    have u18 := (c183 h · u16)
    have u19 := yes (c548 h · a1 u17)
    exact c546 h u19 u18

theorem c703 : ¬ E m 2 4 5 → ¬ E m 2 6 7 → ¬ W m 64 1 6 → W m 464 3 5 → W m 368 3 5 → W m 240 3 5 → E m 1 7 8 → ¬ E m 0 7 8 → ¬ E m 3 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c53 h · a6)
    have u1 := (c52 h · a6)
    have u2 := yes (c533 h · a8)
    have u3 := yes (c352 h · a8)
    have u4 := yes (c460 h · a5 a0)
    have u5 := yes (c506 h · a4 a0)
    have u6 := yes (c550 h · a3 a0)
    have u7 := yes (c702 h · u6 u5 a1 a2 a4 a6 a7 u2)
    have u8 := (c19 h · u7)
    have u9 := (c321 h u7 ·)
    have u10 := (c445 h u7 ·)
    have u11 := yes (c512 h · u8)
    have u12 := (c448 h · u4 u10)
    have u13 := yes (c513 h u11 · u0)
    have u14 := (c335 h u9 · u12)
    have u15 := yes (c514 h u13 · a1)
    have u16 := yes (c347 h u14 u3 ·)
    have u17 := yes (c515 h u15 ·)
    have u18 := (c61 h u16 ·)
    have u19 := yes (c457 h u16 a5 ·)
    have u20 := yes (c531 h u17 ·)
    have u21 := yes (c530 h · u20 u18 a1)
    have u22 := yes (c455 h u10 u19 · u12)
    have u23 := yes (c525 h · u21 u1 u0)
    have u24 := (c32 h · u22)
    have u25 := yes (c519 h u23 · u8)
    have u26 := yes (c502 h · u5 u24)
    exact c497 h u25 u26

theorem c704 : E m 0 6 8 → W m 224 2 6 → E m 2 4 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c244 h a0 ·)
    have u1 := (c321 h a0 ·)
    have u2 := (c482 h a0 ·)
    have u3 := (c553 h a0 ·)
    have u4 := yes (c335 h u1 a1 ·)
    have u5 := (c246 h u4 · u0)
    have u6 := (c484 h u4 · u2)
    have u7 := (c556 h u4 · u3)
    have u8 := (c248 h a2 · u5)
    have u9 := (c489 h a2 · u6)
    have u10 := (c562 h a2 · u7)
    have u11 := (c249 h · u8)
    have u12 := (c493 h · u9)
    exact c567 h u10 u12 u11

theorem c705 : ¬ E m 2 6 7 → ¬ W m 64 1 6 → W m 464 3 5 → W m 368 3 5 → W m 240 3 5 → E m 1 7 8 → ¬ E m 0 7 8 → ¬ E m 3 5 6 → W m 400 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := yes (c533 h · a7)
    have u1 := yes (c352 h · a7)
    have u2 := yes (c703 h · a0 a1 a2 a3 a4 a5 a6 a7)
    have u3 := (c57 h u2 ·)
    have u4 := (c59 h u2 ·)
    have u5 := (c60 h u2 ·)
    have u6 := yes (c657 h · a8 u3 u4)
    have u7 := yes (c529 h · u0 u4)
    have u8 := yes (c347 h · u1 u4)
    have u9 := (c704 h · u8 u2)
    have u10 := yes (c605 h a1 · u9)
    have u11 := (c161 h · u9 a6)
    have u12 := (c15 h · u10)
    have u13 := (c17 h · u10)
    have u14 := (c516 h u10 ·)
    have u15 := (c164 h a5 · u11)
    have u16 := (c633 h · u12 u13)
    have u17 := yes (c524 h u14 u7 ·)
    have u18 := (c176 h u15 · a0)
    have u19 := yes (c639 h u17 u6 · u16)
    have u20 := yes (c182 h u18 ·)
    have u21 := yes (c350 h u20 ·)
    have u22 := yes (c348 h · u21 u5 a0)
    have u23 := yes (c332 h a5 u22 ·)
    have u24 := yes (c632 h u19 ·)
    have u25 := yes (c325 h u23 · u9 a6)
    exact c8 h u24 u25

theorem c706 : ¬ E m 0 6 8 → ¬ E m 0 4 6 → W m 224 1 8 → W m 400 2 6 → W m 352 2 6 → ¬ W m 64 1 6 → ¬ E m 0 7 8 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c605 h a5 · a0)
    have u1 := yes (c325 h a2 · a0 a6)
    have u2 := (c17 h · u0)
    have u3 := (c516 h u0 ·)
    have u4 := (c8 h · u1)
    have u5 := (c633 h · a1 u2)
    have u6 := yes (c524 h u3 a4 ·)
    have u7 := (c632 h · u4)
    exact c639 h u6 a3 u7 u5

theorem c707 : ¬ E m 3 4 5 → E m 1 7 8 → ¬ E m 0 7 8 → ¬ W m 64 3 7 → ¬ W m 16 3 7 → ¬ E m 3 5 6 → W m 400 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c56 h · a1)
    have u1 := (c53 h · a1)
    have u2 := yes (c533 h · a5)
    have u3 := yes (c352 h · a5)
    have u4 := (c680 h · a6)
    have u5 := yes (c463 h · a0)
    have u6 := yes (c511 h · a0)
    have u7 := yes (c552 h · a0)
    have u8 := (c701 h · a0 a1 a2 a3 u4)
    have u9 := yes (c705 h · u8 u7 u6 u5 a1 a2 a5 a6)
    have u10 := (c67 h · u9)
    have u11 := (c69 h · u9)
    have u12 := (c194 h u9 a4 ·)
    have u13 := yes (c340 h u9 u3 ·)
    have u14 := yes (c341 h u9 u3 ·)
    have u15 := yes (c527 h u9 u2 ·)
    have u16 := yes (c657 h · a6 u10 u11)
    have u17 := (c192 h · u12 u1 u0)
    have u18 := yes (c332 h a1 u14 ·)
    have u19 := (c184 h · u17)
    have u20 := yes (c706 h · u19 u18 u16 u15 u8 a2)
    have u21 := (c321 h u20 ·)
    have u22 := (c445 h u20 ·)
    have u23 := (c704 h u20 u13 ·)
    have u24 := yes (c335 h u21 u13 ·)
    have u25 := yes (c460 h · u5 u23)
    exact c448 h u24 u25 u22

theorem c708 : E m 2 6 7 → ¬ W m 64 1 6 → W m 336 3 6 → E m 1 7 8 → ¬ E m 0 7 8 → ¬ W m 16 3 7 → ¬ E m 3 5 6 → W m 400 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c56 h · a3)
    have u1 := (c53 h · a3)
    have u2 := (c52 h · a3)
    have u3 := (c51 h · a3)
    have u4 := yes (c533 h · a6)
    have u5 := yes (c352 h · a6)
    have u6 := (c67 h · a0)
    have u7 := (c69 h · a0)
    have u8 := (c194 h a0 a5 ·)
    have u9 := yes (c341 h a0 u5 ·)
    have u10 := yes (c527 h a0 u4 ·)
    have u11 := yes (c528 h a0 u4 ·)
    have u12 := yes (c369 h a0 a2 ·)
    have u13 := yes (c657 h · a7 u6 u7)
    have u14 := (c192 h · u8 u1 u0)
    have u15 := yes (c332 h a3 u9 ·)
    have u16 := yes (c525 h · u11 u2 u1)
    have u17 := yes (c367 h · u12 u3 u2 u1)
    have u18 := (c184 h · u14)
    have u19 := (c359 h · u17)
    have u20 := yes (c706 h · u18 u15 u13 u10 a1 a4)
    have u21 := yes (c519 h u16 u19 ·)
    exact c19 h u21 u20

theorem c709 : W m 224 2 6 → E m 0 6 8 → W m 248 3 5 → False :=
  by
    intro a0 a1 a2
    have u0 := (c573 h a1 ·)
    have u1 := (c553 h a1 ·)
    have u2 := (c482 h a1 ·)
    have u3 := (c321 h a1 ·)
    have u4 := (c704 h a1 a0 ·)
    have u5 := yes (c335 h u3 a0 ·)
    have u6 := (c484 h u5 · u2)
    have u7 := (c556 h u5 · u1)
    have u8 := (c576 h u5 · u0)
    have u9 := yes (c582 h u8 a2 · u4)
    have u10 := (c488 h u9 · u6)
    have u11 := (c561 h u9 · u7)
    have u12 := (c492 h · u10)
    exact c566 h u11 u12

theorem c710 : E m 0 6 8 → ¬ E m 2 6 7 → ¬ W m 352 3 5 → W m 342 3 4 → W m 248 3 5 → ¬ E m 1 6 7 → ¬ E m 1 5 7 → ¬ E m 1 4 7 → ¬ E m 1 3 7 → ¬ E m 1 2 7 → ¬ E m 1 1 7 → W m 224 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    have u0 := (c18 h · a0)
    have u1 := (c19 h · a0)
    have u2 := (c321 h a0 ·)
    have u3 := yes (c512 h · u1)
    have u4 := yes (c518 h · u1)
    have u5 := yes (c513 h u3 · a5)
    have u6 := yes (c523 h u4 · a5)
    have u7 := yes (c514 h u5 · a1)
    have u8 := yes (c515 h u7 ·)
    have u9 := yes (c372 h u8 ·)
    have u10 := (c709 h · a0 a4)
    have u11 := yes (c347 h u10 a11 ·)
    have u12 := yes (c339 h u11 a11 · u10)
    have u13 := (c61 h u11 ·)
    have u14 := (c526 h u11 a2 · u6)
    have u15 := (c326 h · u12 u2)
    have u16 := (c522 h · u14 u15 a6)
    have u17 := yes (c517 h u16 u0 ·)
    have u18 := (c359 h u17 ·)
    have u19 := (c613 h u17 ·)
    have u20 := (c367 h u18 · a7 a6 a5)
    have u21 := (c615 h u19 · a10 a9 a8 a7 a6 a5)
    have u22 := yes (c370 h u20 u9 · u13 a1)
    exact c617 h u22 a3 u21

theorem c711 : E m 2 5 6 → W m 208 3 7 → W m 224 2 6 → ¬ W m 372 1 6 → ¬ E m 0 5 7 → ¬ E m 0 5 6 → ¬ E m 2 6 7 → ¬ W m 224 3 5 → W m 372 3 5 → W m 214 3 4 → E m 1 7 8 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have u0 := (c55 h · a10)
    have u1 := (c52 h · a10)
    have u2 := (c61 h a0 ·)
    have u3 := yes (c233 h a0 a8 ·)
    have u4 := (c338 h a0 a7 · a2)
    have u5 := (c226 h · u3 a3)
    have u6 := (c333 h · u4 u5 u1 u0)
    have u7 := yes (c323 h u6 a5 a4 ·)
    have u8 := (c144 h u7 ·)
    have u9 := (c300 h u7 ·)
    have u10 := (c146 h a10 · u8)
    have u11 := (c309 h a10 · u9)
    have u12 := (c147 h · a9 u10)
    exact c315 h u11 a1 u12 u2 a6

theorem c712 : ¬ W m 64 1 6 → ¬ W m 224 3 5 → ¬ W m 352 3 5 → W m 336 3 6 → W m 403 3 4 → W m 342 3 4 → W m 248 3 5 → W m 372 3 5 → W m 214 3 4 → E m 1 7 8 → ¬ E m 0 7 8 → ¬ W m 16 3 7 → ¬ E m 3 5 6 → W m 400 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
    have u0 := (c56 h · a9)
    have u1 := (c53 h · a9)
    have u2 := (c52 h · a9)
    have u3 := (c51 h · a9)
    have u4 := (c50 h · a9)
    have u5 := (c49 h · a9)
    have u6 := (c48 h · a9)
    have u7 := yes (c533 h · a12)
    have u8 := yes (c352 h · a12)
    have u9 := (c708 h · a0 a3 a9 a10 a11 a12 a13)
    have u10 := (c710 h · u9 a2 a5 a6 u1 u2 u3 u4 u5 u6 u8)
    have u11 := yes (c605 h a0 · u10)
    have u12 := (c161 h · u10 a10)
    have u13 := (c11 h · u11)
    have u14 := (c12 h · u11)
    have u15 := (c13 h · u11)
    have u16 := (c14 h · u11)
    have u17 := (c15 h · u11)
    have u18 := (c17 h · u11)
    have u19 := (c26 h · u11)
    have u20 := (c222 h u11 ·)
    have u21 := yes (c320 h u11 ·)
    have u22 := (c516 h u11 ·)
    have u23 := (c164 h a9 · u12)
    have u24 := (c620 h · u13 u14 u15 u16 u17 u18)
    have u25 := yes (c334 h u21 · u1 u0)
    have u26 := (c176 h u23 · u9)
    have u27 := yes (c182 h u26 ·)
    have u28 := yes (c317 h u27 ·)
    have u29 := yes (c350 h u27 ·)
    have u30 := (c711 h · u28 u25 u20 u19 u18 u9 a1 a7 a8 a9)
    have u31 := yes (c529 h · u7 u30)
    have u32 := yes (c524 h u22 u31 ·)
    have u33 := (c226 h u32 · u20)
    have u34 := (c235 h · a7 u33)
    have u35 := yes (c348 h · u29 u34 u9)
    have u36 := yes (c332 h a9 u35 ·)
    have u37 := yes (c325 h u36 · u10 a10)
    have u38 := (c706 h u10 u17 u36 · u31 a0 a10)
    have u39 := (c3 h · u37)
    have u40 := (c4 h · u37)
    have u41 := (c5 h · u37)
    have u42 := (c6 h · u37)
    have u43 := (c8 h · u37)
    have u44 := yes (c657 h u38 a13 · u30)
    have u45 := (c619 h · u39 u40 u41 u42 u43)
    have u46 := yes (c623 h u44 a4 ·)
    exact c621 h u32 u46 u45 u24

theorem c713 : E m 2 5 7 → E m 1 5 6 → ¬ E m 0 6 8 → W m 252 3 5 → W m 234 3 5 → W m 242 3 5 → W m 244 3 5 → E m 1 7 8 → ¬ E m 0 7 8 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := yes (c122 h a0 a6 ·)
    have u1 := yes (c123 h a0 a6 ·)
    have u2 := yes (c274 h a0 a5 ·)
    have u3 := yes (c283 h a0 a4 ·)
    have u4 := yes (c564 h a0 a3 ·)
    have u5 := yes (c113 h a1 u0 ·)
    have u6 := yes (c118 h a7 u1 ·)
    have u7 := yes (c273 h a7 u2 ·)
    have u8 := yes (c282 h a7 u3 ·)
    have u9 := yes (c560 h a7 u4 ·)
    have u10 := (c108 h · u5)
    have u11 := (c107 h · u6)
    have u12 := (c272 h · u7)
    have u13 := (c278 h · u8)
    exact c555 h u9 u12 u11 u13 u10 a2 a8

theorem c714 : E m 1 5 6 → ¬ E m 2 5 8 → ¬ E m 2 5 6 → ¬ E m 2 6 7 → ¬ E m 0 6 8 → ¬ E m 0 6 7 → ¬ W m 224 3 5 → W m 252 3 5 → W m 234 3 5 → W m 242 3 5 → W m 244 3 5 → E m 1 7 8 → ¬ E m 0 7 8 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    have u0 := (c53 h · a11)
    have u1 := yes (c512 h · a5)
    have u2 := yes (c513 h u1 · u0)
    have u3 := yes (c514 h u2 · a3)
    have u4 := yes (c515 h u3 ·)
    have u5 := yes (c531 h u4 ·)
    have u6 := yes (c324 h · a5 a4)
    have u7 := (c52 h · a11)
    have u8 := (c713 h · a0 a4 a7 a8 a9 a10 a11 a12)
    have u9 := yes (c530 h · u5 u8 a3)
    have u10 := (c345 h · a6 a2 u8 a1)
    have u11 := yes (c525 h · u9 u7 u0)
    have u12 := (c327 h a0 u10 · u6)
    have u13 := yes (c519 h u11 · a5)
    exact c319 h u13 u12

theorem c715 : ¬ E m 2 5 7 → ¬ E m 1 5 6 → ¬ E m 2 5 8 → ¬ E m 2 5 6 → ¬ E m 2 6 7 → ¬ E m 0 6 7 → ¬ W m 224 3 5 → ¬ E m 1 5 8 → ¬ E m 1 6 7 → ¬ E m 1 5 7 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := yes (c512 h · a5)
    have u1 := yes (c513 h u0 · a8)
    have u2 := yes (c514 h u1 · a4)
    have u3 := yes (c515 h u2 ·)
    have u4 := yes (c531 h u3 ·)
    have u5 := yes (c530 h · u4 a0 a4)
    have u6 := (c345 h · a6 a3 a0 a2)
    have u7 := yes (c525 h · u5 a9 a8)
    have u8 := (c333 h · u6 a1 a9 a7)
    have u9 := yes (c519 h u7 · a5)
    exact c319 h u9 u8

theorem c716 : ¬ E m 3 7 8 → ¬ E m 2 7 8 → ¬ W m 128 2 7 → ¬ E m 3 5 6 → W m 400 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c198 h · a0)
    have u1 := (c612 h · a0)
    have u2 := (c196 h · u0 a1)
    have u3 := (c610 h · u1 a1)
    have u4 := (c699 h · u3 u2 u1 a3 a4)
    have u5 := yes (c667 h · u4)
    have u6 := yes (c671 h u5 a2 ·)
    have u7 := (c52 h · u6)
    have u8 := (c53 h · u6)
    have u9 := (c55 h · u6)
    have u10 := (c56 h · u6)
    have u11 := yes (c707 h · u6 u4 u1 u0 a3 a4)
    have u12 := (c82 h u11 ·)
    have u13 := (c84 h u11 ·)
    have u14 := (c85 h u11 ·)
    have u15 := yes (c126 h u11 ·)
    have u16 := yes (c151 h u11 ·)
    have u17 := yes (c152 h u11 ·)
    have u18 := yes (c240 h u11 ·)
    have u19 := yes (c275 h u11 ·)
    have u20 := yes (c286 h u11 ·)
    have u21 := yes (c565 h u11 ·)
    have u22 := yes (c583 h u11 ·)
    have u23 := yes (c618 h u11 ·)
    have u24 := yes (c625 h u11 ·)
    have u25 := yes (c374 h · u12 a3)
    have u26 := (c532 h · a3 u13)
    have u27 := (c351 h · a3 u13 u14)
    have u28 := yes (c712 h · u27 u26 u25 u24 u23 u22 u18 u16 u6 u4 u0 a3 a4)
    have u29 := (c603 h · u28)
    have u30 := (c604 h · u28)
    have u31 := yes (c607 h u28 · u8 u10)
    have u32 := yes (c512 h · u29)
    have u33 := (c608 h · u1 u31)
    have u34 := yes (c513 h u32 · u8)
    have u35 := yes (c514 h u34 · u33)
    have u36 := yes (c515 h u35 ·)
    have u37 := (c611 h u36 ·)
    have u38 := yes (c609 h u31 u37 u33 ·)
    have u39 := (c70 h · u38)
    have u40 := (c79 h · u38)
    have u41 := (c714 h · u40 u39 u33 u30 u29 u27 u21 u20 u19 u15 u6 u4)
    have u42 := yes (c715 h · u41 u40 u39 u33 u29 u27 u9 u8 u7)
    have u43 := yes (c123 h u42 u15 ·)
    have u44 := yes (c148 h u42 u17 ·)
    have u45 := yes (c274 h u42 u19 ·)
    have u46 := yes (c283 h u42 u20 ·)
    have u47 := yes (c564 h u42 u21 ·)
    have u48 := yes (c118 h u6 u43 ·)
    have u49 := yes (c146 h u6 u44 ·)
    have u50 := yes (c273 h u6 u45 ·)
    have u51 := yes (c282 h u6 u46 ·)
    have u52 := yes (c560 h u6 u47 ·)
    have u53 := (c107 h · u48)
    have u54 := (c144 h · u49)
    have u55 := (c272 h · u50)
    have u56 := (c278 h · u51)
    exact c555 h u52 u55 u53 u56 u54 u30 u4

theorem c717 : W m 64 1 6 → E m 1 7 8 → ¬ E m 0 7 8 → ¬ W m 320 3 6 → ¬ E m 3 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c53 h · a1)
    have u1 := (c52 h · a1)
    have u2 := yes (c533 h · a4)
    have u3 := yes (c352 h · a4)
    have u4 := (c603 h · a0)
    have u5 := (c604 h · a0)
    have u6 := yes (c512 h · u4)
    have u7 := yes (c513 h u6 · u0)
    have u8 := yes (c514 h u7 a3 ·)
    have u9 := yes (c341 h u8 u3 ·)
    have u10 := yes (c528 h u8 u2 ·)
    have u11 := yes (c332 h a1 u9 ·)
    have u12 := yes (c525 h · u10 u1 u0)
    have u13 := yes (c325 h u11 · u5 a2)
    have u14 := yes (c519 h u12 · u4)
    exact c10 h u14 u13

theorem c718 : E m 2 6 7 → ¬ W m 64 1 6 → ¬ E m 1 5 6 → ¬ E m 3 5 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c533 h · a3)
    have u1 := yes (c352 h · a3)
    have u2 := yes (c340 h a0 u1 ·)
    have u3 := yes (c527 h a0 u0 ·)
    have u4 := yes (c335 h · u2 a2)
    have u5 := yes (c524 h · u3 a2)
    have u6 := (c321 h · u4)
    have u7 := (c516 h · u5)
    exact c605 h a1 u7 u6

theorem c719 : ¬ E m 0 7 8 → ¬ E m 1 5 6 → E m 3 7 8 → ¬ W m 128 2 7 → ¬ E m 3 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c94 h · a2)
    have u1 := (c515 h · u0)
    have u2 := yes (c179 h a2 ·)
    have u3 := yes (c667 h · a0)
    have u4 := yes (c671 h u3 a3 ·)
    have u5 := (c53 h · u4)
    have u6 := (c717 h · u4 a0 u1 a4)
    have u7 := (c718 h · u6 a1 a4)
    have u8 := yes (c176 h · u2 u7)
    have u9 := (c514 h · u1 u7)
    have u10 := yes (c164 h u4 u8 ·)
    have u11 := (c513 h · u9 u5)
    have u12 := yes (c161 h u10 · a0)
    have u13 := yes (c512 h u11 ·)
    exact c19 h u13 u12

theorem c720 : E m 1 6 7 → E m 0 7 8 → W m 224 3 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c446 h a1 ·)
    have u1 := (c322 h a1 ·)
    have u2 := (c110 h a1 ·)
    have u3 := (c116 h a0 · u2)
    have u4 := (c330 h a0 · u1)
    have u5 := (c451 h a0 · u0)
    have u6 := yes (c347 h u4 a2 ·)
    have u7 := (c457 h u6 · u5)
    have u8 := (c121 h u6 · u3)
    have u9 := yes (c463 h u7 ·)
    exact c126 h u9 u8

theorem c721 : E m 0 7 8 → W m 192 3 7 → W m 224 3 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c158 h a0 ·)
    have u1 := (c245 h a0 ·)
    have u2 := (c322 h a0 ·)
    have u3 := (c446 h a0 ·)
    have u4 := (c483 h a0 ·)
    have u5 := (c554 h a0 ·)
    have u6 := (c720 h · a0 a2)
    have u7 := (c168 h u0 · u6)
    have u8 := yes (c176 h u7 a1 ·)
    have u9 := yes (c341 h u8 a2 ·)
    have u10 := yes (c336 h u2 u9 · u6)
    have u11 := (c247 h u10 · u1)
    have u12 := (c449 h u10 · u3)
    have u13 := (c485 h u10 · u4)
    have u14 := (c557 h u10 · u5)
    have u15 := (c696 h u10 · a0)
    have u16 := yes (c463 h · u15)
    have u17 := yes (c460 h u12 u16 ·)
    have u18 := (c248 h u17 · u11)
    have u19 := (c489 h u17 · u13)
    have u20 := (c562 h u17 · u14)
    have u21 := (c249 h · u18)
    have u22 := (c493 h · u19)
    exact c567 h u20 u22 u21

theorem c722 : ¬ W m 192 2 7 → ¬ W m 64 1 6 → E m 1 7 8 → W m 192 3 7 → ¬ E m 3 5 6 → W m 400 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c352 h · a4)
    have u1 := (c721 h · a3 u0)
    have u2 := yes (c160 h · u1)
    have u3 := yes (c533 h · a4)
    have u4 := (c165 h a2 a0 u2 ·)
    have u5 := yes (c176 h a0 a3 ·)
    have u6 := (c157 h · u4)
    have u7 := (c67 h · u5)
    have u8 := (c69 h · u5)
    have u9 := yes (c341 h u5 u0 ·)
    have u10 := yes (c527 h u5 u3 ·)
    have u11 := yes (c605 h a1 · u6)
    have u12 := yes (c657 h · a5 u7 u8)
    have u13 := yes (c332 h a2 u9 ·)
    have u14 := yes (c706 h u6 · u13 u12 u10 a1 u1)
    exact c15 h u14 u11

theorem c723 : E m 3 7 8 → ¬ W m 128 2 7 → ¬ E m 3 5 6 → W m 400 3 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c533 h · a2)
    have u1 := yes (c352 h · a2)
    have u2 := (c94 h · a0)
    have u3 := yes (c143 h a0 ·)
    have u4 := yes (c179 h a0 ·)
    have u5 := (c515 h · u2)
    have u6 := (c721 h · u4 u1)
    have u7 := yes (c667 h · u6)
    have u8 := yes (c719 h u6 · a0 a1 a2)
    have u9 := yes (c671 h u7 a1 ·)
    have u10 := (c37 h u8 ·)
    have u11 := (c45 h u8 ·)
    have u12 := (c717 h · u9 u6 u5 a2)
    have u13 := yes (c722 h · u12 u9 u4 a2 a3)
    have u14 := yes (c164 h u9 u13 ·)
    have u15 := yes (c161 h u14 · u6)
    have u16 := (c19 h · u15)
    have u17 := (c134 h u15 ·)
    have u18 := (c135 h u15 ·)
    have u19 := yes (c512 h · u16)
    have u20 := (c139 h u9 · u18)
    have u21 := yes (c513 h u19 · u11)
    have u22 := yes (c514 h u21 u5 ·)
    have u23 := yes (c528 h u22 u0 ·)
    have u24 := yes (c140 h u22 u3 · u20)
    have u25 := yes (c525 h · u23 u10 u11)
    have u26 := yes (c136 h u8 u24 · u17)
    have u27 := yes (c519 h u25 · u16)
    exact c130 h u27 u26

theorem c724 : ¬ E m 0 7 8 → ¬ W m 128 2 7 → ¬ E m 3 5 6 → W m 400 3 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := (c723 h · a1 a2 a3)
    have u1 := yes (c716 h u0 · a1 a2 a3)
    have u2 := (c80 h · u1)
    have u3 := (c78 h · u1)
    have u4 := (c612 h · u0)
    have u5 := (c198 h · u0)
    have u6 := yes (c667 h · a0)
    have u7 := yes (c671 h u6 a1 ·)
    have u8 := (c53 h · u7)
    have u9 := (c56 h · u7)
    have u10 := yes (c707 h · u7 a0 u4 u5 a2 a3)
    have u11 := (c82 h u10 ·)
    have u12 := (c84 h u10 ·)
    have u13 := (c85 h u10 ·)
    have u14 := yes (c151 h u10 ·)
    have u15 := yes (c240 h u10 ·)
    have u16 := yes (c583 h u10 ·)
    have u17 := yes (c618 h u10 ·)
    have u18 := yes (c625 h u10 ·)
    have u19 := yes (c374 h · u11 a2)
    have u20 := (c532 h · a2 u12)
    have u21 := (c351 h · a2 u12 u13)
    have u22 := yes (c712 h · u21 u20 u19 u18 u17 u16 u15 u14 u7 a0 u5 a2 a3)
    have u23 := yes (c717 h u22 u7 a0 · a2)
    have u24 := yes (c607 h u22 · u8 u9)
    have u25 := yes (c515 h u23 ·)
    have u26 := yes (c609 h u24 · u3 u2)
    exact c611 h u25 u26

theorem c725 : ¬ W m 128 2 7 → ¬ E m 3 5 6 → W m 400 3 6 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c352 h · a1)
    have u1 := (c723 h · a0 a1 a2)
    have u2 := yes (c716 h u1 · a0 a1 a2)
    have u3 := (c76 h · u2)
    have u4 := (c77 h · u2)
    have u5 := (c78 h · u2)
    have u6 := yes (c724 h · a0 a1 a2)
    have u7 := (c25 h · u6)
    have u8 := (c27 h · u6)
    have u9 := (c28 h · u6)
    have u10 := (c322 h u6 ·)
    have u11 := (c383 h u6 ·)
    have u12 := (c720 h · u6 u0)
    have u13 := (c721 h u6 · u0)
    have u14 := (c363 h · u7 u8 u9)
    have u15 := yes (c182 h u13 ·)
    have u16 := yes (c350 h u15 ·)
    have u17 := yes (c372 h u15 ·)
    have u18 := yes (c398 h u15 ·)
    have u19 := yes (c343 h u2 u16 ·)
    have u20 := yes (c370 h · u17 u3 u4 u5)
    have u21 := yes (c395 h u2 u18 ·)
    have u22 := yes (c336 h u10 u19 · u12)
    have u23 := yes (c364 h u22 u20 · u14)
    have u24 := yes (c391 h u22 u21 · u11)
    have u25 := yes (c361 h u23 ·)
    exact c377 h u25 u24

theorem c726 : E m 0 5 8 → ¬ E m 1 6 8 → W m 200 2 8 → W m 208 2 8 → W m 194 2 8 → W m 146 2 8 → ¬ E m 1 7 8 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c131 h a0 ·)
    have u1 := (c132 h a0 ·)
    have u2 := (c256 h a0 ·)
    have u3 := (c300 h a0 ·)
    have u4 := (c381 h a0 ·)
    have u5 := (c137 h · a5 u0 u1)
    have u6 := yes (c311 h u3 a3 · u5 a1 a6)
    have u7 := yes (c258 h u6 a4 · u2)
    have u8 := yes (c389 h u6 a2 · u4)
    have u9 := (c250 h · u7)
    exact c384 h u8 u9

theorem c727 : ¬ E m 0 4 5 → E m 1 5 8 → ¬ E m 0 5 8 → ¬ E m 0 6 8 → W m 200 2 8 → W m 208 2 8 → W m 194 2 8 → ¬ E m 0 7 8 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c303 h · a0)
    have u1 := yes (c307 h a1 a5 u0 ·)
    have u2 := yes (c304 h u1 · a2 a3 a7)
    have u3 := (c255 h u2 ·)
    have u4 := (c380 h u2 ·)
    have u5 := yes (c259 h a1 a6 · u3)
    have u6 := yes (c392 h a1 a4 · u4)
    have u7 := (c251 h · u5)
    exact c385 h u6 u7 a0

theorem c728 : E m 1 5 8 → ¬ E m 0 5 8 → ¬ E m 0 7 8 → ¬ E m 0 6 8 → W m 200 2 8 → W m 208 2 8 → W m 194 2 8 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := yes (c727 h · a0 a1 a3 a4 a5 a6 a2)
    have u1 := (c1 h u0 ·)
    have u2 := (c253 h u0 ·)
    have u3 := (c377 h u0 ·)
    have u4 := yes (c259 h a0 a6 u2 ·)
    have u5 := yes (c392 h a0 a4 u3 ·)
    have u6 := (c252 h · u4)
    exact c386 h u5 u6 u1 a1 a3 a2

theorem c729 : ¬ W m 192 3 7 → E m 3 6 7 → ¬ E m 1 7 8 → E m 2 7 8 → ¬ E m 0 7 8 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c398 h a1 ·)
    have u1 := yes (c396 h a3 u0 ·)
    have u2 := yes (c350 h a1 ·)
    have u3 := yes (c344 h a3 u2 ·)
    have u4 := yes (c317 h a1 ·)
    have u5 := yes (c314 h a3 u4 ·)
    have u6 := yes (c264 h a1 ·)
    have u7 := yes (c262 h a3 u6 ·)
    have u8 := yes (c142 h a1 ·)
    have u9 := yes (c141 h a3 u8 ·)
    have u10 := yes (c160 h · a4)
    have u11 := yes (c167 h u10 · a2)
    have u12 := (c173 h a3 a0 u11 ·)
    have u13 := yes (c178 h a1 · a0)
    have u14 := (c169 h · u12)
    have u15 := yes (c175 h · u13)
    have u16 := (c157 h · u14)
    have u17 := (c163 h · u15 u14)
    have u18 := (c726 h · u17 u1 u5 u7 u9 a2)
    have u19 := (c325 h · u18 u16 a4)
    have u20 := yes (c337 h u19 u3 · u17 a2)
    exact c728 h u20 u18 a4 u16 u1 u5 u7

theorem c730 : W m 200 1 8 → E m 2 5 6 → ¬ E m 0 5 8 → E m 1 6 8 → ¬ E m 0 6 8 → ¬ E m 0 7 8 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c380 h · a0)
    have u1 := yes (c386 h a0 · u0 a2 a4 a5)
    have u2 := (c447 h · u0 a2 a4 a5)
    have u3 := (c107 h u1 ·)
    have u4 := (c452 h a3 · u2)
    have u5 := (c117 h a3 · u3)
    have u6 := (c457 h a1 · u4)
    have u7 := (c121 h a1 · u5)
    have u8 := yes (c463 h u6 ·)
    exact c126 h u8 u7

theorem c731 : ¬ E m 0 4 8 → E m 2 5 6 → ¬ E m 0 5 8 → E m 1 6 8 → ¬ E m 0 6 8 → ¬ E m 0 7 8 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c730 h · a1 a2 a3 a4 a5)
    have u1 := (c375 h · u0)
    have u2 := (c447 h · a0 a2 a4 a5)
    have u3 := (c575 h · u1 a0 a2 a4 a5)
    have u4 := (c452 h a3 · u2)
    have u5 := (c578 h a3 · u3)
    have u6 := (c457 h a1 · u4)
    have u7 := (c580 h a1 · u5)
    have u8 := yes (c463 h u6 ·)
    exact c583 h u8 u7

theorem c732 : ¬ E m 0 5 8 → E m 1 6 8 → ¬ E m 0 6 8 → E m 3 6 7 → ¬ E m 0 7 8 → W m 224 3 6 → ¬ W m 400 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c44 h · a1)
    have u1 := yes (c397 h a3 ·)
    have u2 := yes (c263 h a3 ·)
    have u3 := (c325 h · a0 a2 a4)
    have u4 := (c331 h a1 · u3)
    have u5 := yes (c347 h u4 a5 ·)
    have u6 := (c59 h · u5)
    have u7 := (c66 h · u5)
    have u8 := (c652 h · a6 u6 u7)
    have u9 := (c730 h · u5 a0 a1 a2 a4)
    have u10 := (c393 h a1 · u9)
    have u11 := yes (c394 h u5 u1 · u10)
    have u12 := yes (c731 h · u5 a0 a1 a2 a4)
    have u13 := (c1 h · u12)
    have u14 := (c2 h · u12)
    have u15 := (c254 h u12 ·)
    have u16 := (c255 h u12 ·)
    have u17 := (c379 h u12 ·)
    have u18 := yes (c631 h · u13 u14)
    have u19 := (c260 h a1 · u16)
    have u20 := yes (c640 h u18 u8 · u0)
    have u21 := yes (c261 h u5 u2 · u19)
    have u22 := yes (c387 h u20 u11 u17 ·)
    have u23 := yes (c257 h u20 u21 u15 ·)
    have u24 := yes (c385 h u22 · u13)
    exact c251 h u24 u23

theorem c733 : ¬ E m 0 6 8 → W m 192 2 8 → W m 322 2 7 → W m 352 2 7 → W m 336 2 7 → W m 146 2 8 → E m 3 6 7 → ¬ E m 1 6 7 → ¬ E m 1 7 8 → ¬ E m 0 7 8 → W m 224 3 6 → ¬ W m 400 3 4 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    have u0 := (c161 h · a0 a9)
    have u1 := yes (c170 h u0 a1 · a8)
    have u2 := yes (c732 h · u1 a0 a6 a9 a10 a11)
    have u3 := (c4 h · u2)
    have u4 := (c5 h · u2)
    have u5 := (c6 h · u2)
    have u6 := (c8 h · u2)
    have u7 := (c10 h · u2)
    have u8 := (c132 h u2 ·)
    have u9 := (c587 h · u3 u4 u5 u6)
    have u10 := (c361 h · u6)
    have u11 := yes (c138 h u1 a5 · u8)
    have u12 := (c133 h · u11)
    have u13 := (c519 h · u7 u12)
    have u14 := yes (c525 h u13 a3 · a7)
    have u15 := yes (c364 h u14 a4 u10 ·)
    have u16 := yes (c588 h u14 a2 u9 ·)
    have u17 := yes (c363 h u15 · u7 u12)
    exact c586 h u17 u16

theorem c734 : E m 1 5 7 → ¬ W m 200 1 5 → ¬ E m 0 4 5 → ¬ W m 200 1 6 → ¬ W m 224 1 6 → ¬ W m 208 1 6 → ¬ E m 0 6 7 → W m 336 2 7 → W m 200 3 6 → W m 208 3 6 → W m 224 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have u0 := (c361 h · a2)
    have u1 := (c303 h · a2)
    have u2 := (c37 h · a0)
    have u3 := yes (c364 h a0 a7 u0 ·)
    have u4 := (c305 h a0 · u1)
    have u5 := (c390 h a0 · a1)
    have u6 := (c335 h a4 · u2)
    have u7 := (c359 h · u3)
    have u8 := yes (c363 h u3 · u7 a6)
    have u9 := yes (c347 h u6 a10 ·)
    have u10 := (c378 h u8 ·)
    have u11 := yes (c312 h u9 a9 u4 ·)
    have u12 := yes (c394 h u9 a8 u5 ·)
    have u13 := (c388 h · u12 u10 a3)
    exact c310 h a5 u11 u13 u2

theorem c735 : ¬ E m 1 5 7 → ¬ E m 0 4 5 → ¬ E m 0 4 8 → ¬ E m 0 6 7 → ¬ E m 0 4 6 → W m 352 2 7 → W m 336 2 7 → ¬ W m 16 2 6 → ¬ E m 1 6 7 → W m 400 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := yes (c631 h · a1 a4)
    have u1 := (c681 h · a9)
    have u2 := (c680 h · a9)
    have u3 := yes (c525 h · a5 a0 a8)
    have u4 := yes (c519 h u3 · a3)
    have u5 := (c23 h · u4)
    have u6 := (c359 h u4 ·)
    have u7 := (c497 h u4 ·)
    have u8 := (c613 h u4 ·)
    have u9 := yes (c185 h · a1 a4 u5 a2)
    have u10 := yes (c367 h u6 a6 · a0 a8)
    have u11 := (c187 h · a7 u9)
    have u12 := (c33 h · u10)
    have u13 := (c614 h u10 · u8)
    have u14 := yes (c640 h u0 · u12 u11)
    have u15 := (c502 h u7 · u12)
    have u16 := (c646 h · u2 u14)
    have u17 := (c506 h u15 · u16)
    have u18 := yes (c652 h u14 u1 u16 ·)
    have u19 := yes (c511 h u17 ·)
    have u20 := (c616 h u18 · u13)
    exact c618 h u19 u20

theorem c736 : ¬ E m 0 4 5 → ¬ W m 200 1 6 → ¬ W m 224 1 6 → ¬ W m 208 1 6 → ¬ E m 0 4 8 → ¬ E m 0 6 7 → ¬ E m 0 4 6 → W m 322 2 7 → W m 352 2 7 → W m 336 2 7 → ¬ W m 16 2 6 → W m 200 3 6 → W m 208 3 6 → ¬ E m 1 6 7 → W m 224 3 6 → W m 400 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    have u0 := (c361 h · a0)
    have u1 := yes (c735 h · a0 a4 a5 a6 a8 a9 a10 a13 a15)
    have u2 := yes (c364 h u1 a9 u0 ·)
    have u3 := yes (c734 h u1 · a0 a1 a2 a3 a5 a9 a11 a12 a14)
    have u4 := (c359 h · u2)
    have u5 := yes (c363 h u2 · u4 a5)
    have u6 := yes (c385 h u3 · a0)
    have u7 := (c586 h u5 ·)
    have u8 := (c585 h u6 ·)
    exact c588 h u1 a7 u8 u7

theorem c737 : E m 3 6 7 → ¬ E m 1 6 7 → ¬ W m 128 3 7 → ¬ E m 3 5 6 → W m 400 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c725 h · a3 a4)
    have u1 := yes (c675 h u0 a2 ·)
    have u2 := (c80 h · u1)
    have u3 := (c78 h · u1)
    have u4 := (c77 h · u1)
    have u5 := (c76 h · u1)
    have u6 := (c74 h · u1)
    have u7 := (c73 h · u1)
    have u8 := (c72 h · u1)
    have u9 := (c679 h u0 · a2)
    have u10 := yes (c672 h · u0)
    have u11 := (c670 h · u9 u10)
    have u12 := (c666 h · u10)
    have u13 := yes (c352 h · a3)
    have u14 := (c681 h · a4)
    have u15 := (c680 h · a4)
    have u16 := yes (c142 h a0 ·)
    have u17 := (c197 h a0 ·)
    have u18 := yes (c316 h a0 ·)
    have u19 := yes (c372 h a0 ·)
    have u20 := yes (c397 h a0 ·)
    have u21 := yes (c416 h a0 ·)
    have u22 := yes (c531 h a0 ·)
    have u23 := yes (c590 h a0 ·)
    have u24 := yes (c141 h u1 u16 ·)
    have u25 := (c195 h · u17 u3 u2)
    have u26 := yes (c370 h · u19 u5 u4 u3)
    have u27 := yes (c530 h · u22 u4 u3)
    have u28 := yes (c589 h · u23 u8 u7 u6 u5 u4 u3)
    have u29 := yes (c729 h · a0 u11 u1 u12)
    have u30 := yes (c172 h u1 u29 ·)
    have u31 := yes (c733 h · u30 u28 u27 u26 u24 a0 a1 u11 u12 u13 u14)
    have u32 := (c16 h · u31)
    have u33 := (c19 h · u31)
    have u34 := (c29 h · u31)
    have u35 := (c301 h u31 ·)
    have u36 := (c321 h u31 ·)
    have u37 := (c382 h u31 ·)
    have u38 := (c399 h u31 ·)
    have u39 := yes (c736 h · u37 u36 u35 u34 u33 u32 u28 u27 u26 u25 u20 u18 a1 u13 a4)
    have u40 := (c0 h u39 ·)
    have u41 := (c7 h u39 ·)
    have u42 := yes (c183 h u39 ·)
    have u43 := (c376 h u39 ·)
    have u44 := (c377 h u39 ·)
    have u45 := yes (c628 h u39 ·)
    have u46 := (c403 h · u40 u41 u33)
    have u47 := (c519 h · u41 u33)
    have u48 := (c189 h · u25 u42)
    have u49 := yes (c642 h u45 · u48)
    have u50 := yes (c525 h u47 u27 · a1)
    have u51 := yes (c654 h u49 u15 ·)
    have u52 := (c390 h u50 · u44)
    have u53 := (c406 h u50 · u46)
    have u54 := yes (c394 h u51 u20 u52 ·)
    have u55 := yes (c412 h u51 u21 u53 ·)
    have u56 := (c388 h · u54 u43 u37)
    exact c410 h u38 u55 u56 u48

theorem c738 : ¬ E m 1 6 7 → ¬ W m 128 3 7 → ¬ E m 3 5 6 → W m 400 3 6 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c725 h · a2 a3)
    have u1 := yes (c675 h u0 a1 ·)
    have u2 := (c78 h · u1)
    have u3 := (c679 h u0 · a1)
    have u4 := yes (c672 h · u0)
    have u5 := (c670 h · u3 u4)
    have u6 := (c666 h · u4)
    have u7 := yes (c533 h · a2)
    have u8 := (c737 h · a0 a1 a2 a3)
    have u9 := (c106 h · u8)
    have u10 := yes (c182 h · u8)
    have u11 := (c515 h · u8)
    have u12 := (c602 h · u8)
    have u13 := (c104 h · u9 u2)
    have u14 := yes (c172 h u1 u10 ·)
    have u15 := (c514 h · u11 u2)
    have u16 := (c599 h · u12 u2)
    have u17 := (c103 h · u13 a0)
    have u18 := (c513 h · u15 a0)
    have u19 := (c597 h · u16 a0)
    have u20 := (c102 h · u17)
    have u21 := yes (c512 h u18 ·)
    have u22 := (c592 h · u19)
    have u23 := (c11 h · u21)
    have u24 := (c13 h · u21)
    have u25 := (c14 h · u21)
    have u26 := (c17 h · u21)
    have u27 := (c19 h u21 ·)
    have u28 := (c498 h u21 ·)
    have u29 := (c516 h u21 ·)
    have u30 := (c620 h · u23 u20 u24 u25 u22 u26)
    have u31 := (c161 h · u27 u6)
    have u32 := yes (c170 h u31 u14 · u5)
    have u33 := (c39 h · u32)
    have u34 := (c40 h · u32)
    have u35 := (c41 h · u32)
    have u36 := (c42 h · u32)
    have u37 := (c44 h · u32)
    have u38 := (c46 h · u32)
    have u39 := (c622 h u30 · u33 u34 u35 u36 u37 u38)
    have u40 := (c503 h u28 · u37 u38)
    have u41 := (c524 h u29 · u38)
    have u42 := yes (c529 h u41 u7 ·)
    have u43 := (c624 h u42 · u39)
    have u44 := (c504 h u42 · u40)
    have u45 := (c626 h · u43)
    exact c511 h u44 u45

theorem c739 : ¬ W m 192 3 7 → ¬ E m 1 7 8 → E m 2 7 8 → ¬ E m 0 7 8 → False :=
  by
    intro a0 a1 a2 a3
    have u0 := yes (c182 h a0 ·)
    exact c729 h a0 u0 a1 a2 a3

theorem c740 : ¬ W m 128 3 7 → ¬ E m 3 5 6 → W m 400 3 6 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c725 h · a1 a2)
    have u1 := yes (c672 h · u0)
    have u2 := (c666 h · u1)
    have u3 := yes (c352 h · a1)
    have u4 := (c679 h u0 · a0)
    have u5 := yes (c675 h u0 a0 ·)
    have u6 := (c670 h · u4 u1)
    have u7 := yes (c738 h · a0 a1 a2)
    have u8 := (c47 h u7 ·)
    have u9 := yes (c739 h · u6 u5 u2)
    have u10 := yes (c172 h u5 u9 ·)
    have u11 := yes (c170 h · u10 u8 u6)
    have u12 := yes (c161 h u11 · u2)
    have u13 := (c321 h u12 ·)
    have u14 := (c445 h u12 ·)
    have u15 := (c482 h u12 ·)
    have u16 := (c329 h u7 · u13)
    have u17 := (c450 h u7 · u14)
    have u18 := (c486 h u7 · u15)
    have u19 := yes (c347 h u16 u3 ·)
    have u20 := (c457 h u19 · u17)
    have u21 := (c491 h u19 · u18)
    have u22 := yes (c463 h u20 ·)
    exact c495 h u22 u21

theorem c741 : E m 1 6 7 → E m 0 6 8 → W m 224 3 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c482 h a1 ·)
    have u1 := (c445 h a1 ·)
    have u2 := (c321 h a1 ·)
    have u3 := (c329 h a0 · u2)
    have u4 := (c450 h a0 · u1)
    have u5 := (c486 h a0 · u0)
    have u6 := yes (c347 h u3 a2 ·)
    have u7 := (c457 h u6 · u4)
    have u8 := (c491 h u6 · u5)
    have u9 := yes (c463 h u7 ·)
    exact c495 h u9 u8

theorem c742 : E m 0 6 8 → ¬ E m 3 5 6 → W m 400 3 6 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c740 h · a1 a2)
    have u1 := yes (c677 h u0 ·)
    have u2 := (c94 h · u1)
    have u3 := (c95 h · u1)
    have u4 := (c544 h · u2 u3)
    have u5 := (c515 h · u2)
    have u6 := yes (c725 h · a1 a2)
    have u7 := yes (c672 h · u6)
    have u8 := (c666 h · u7)
    have u9 := yes (c540 h · u8)
    have u10 := (c668 h · u8)
    have u11 := (c669 h · u6 u10)
    have u12 := yes (c542 h u9 · u11)
    have u13 := yes (c352 h · a1)
    have u14 := (c16 h · a0)
    have u15 := (c18 h · a0)
    have u16 := (c19 h · a0)
    have u17 := (c604 h a0 ·)
    have u18 := (c633 h · u14 u15)
    have u19 := yes (c512 h · u16)
    have u20 := (c741 h · a0 u13)
    have u21 := yes (c513 h u19 · u20)
    have u22 := yes (c514 h u21 u5 ·)
    have u23 := (c67 h · u22)
    have u24 := (c69 h · u22)
    have u25 := yes (c718 h u22 u17 · a1)
    have u26 := (c543 h u22 u4 · u12)
    have u27 := yes (c657 h · a2 u23 u24)
    have u28 := (c541 h u25 u26 ·)
    have u29 := yes (c639 h u25 u27 · u18)
    have u30 := (c539 h · u28)
    exact c632 h u29 u30

theorem c743 : ¬ E m 2 5 6 → E m 1 6 8 → ¬ E m 0 6 8 → ¬ W m 320 3 6 → ¬ E m 0 7 8 → ¬ E m 3 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c47 h · a1)
    have u1 := (c46 h · a1)
    have u2 := yes (c533 h · a5)
    have u3 := yes (c352 h · a5)
    have u4 := yes (c529 h · u2 a0)
    have u5 := yes (c347 h · u3 a0)
    have u6 := yes (c524 h · u4 u1)
    have u7 := yes (c331 h a1 u5 ·)
    have u8 := (c516 h · u6)
    have u9 := yes (c325 h u7 · a2 a4)
    have u10 := yes (c512 h · u8)
    have u11 := (c144 h u9 ·)
    have u12 := (c300 h u9 ·)
    have u13 := yes (c513 h u10 · u0)
    have u14 := (c145 h a1 · u11)
    have u15 := (c308 h a1 · u12)
    have u16 := yes (c514 h u13 a3 ·)
    have u17 := (c149 h u16 · u14)
    have u18 := (c313 h u16 · u15)
    have u19 := (c153 h · u17)
    exact c318 h u18 u19 a5

theorem c744 : E m 1 6 8 → ¬ E m 0 6 8 → ¬ W m 320 3 6 → ¬ E m 0 7 8 → ¬ E m 3 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c41 h · a0)
    have u1 := (c42 h · a0)
    have u2 := (c44 h · a0)
    have u3 := (c46 h · a0)
    have u4 := (c47 h · a0)
    have u5 := yes (c743 h · a0 a1 a2 a3 a4)
    have u6 := (c69 h u5 ·)
    have u7 := (c514 h · a2 u6)
    have u8 := (c513 h · u7 u4)
    have u9 := yes (c512 h u8 ·)
    have u10 := (c222 h u9 ·)
    have u11 := (c498 h u9 ·)
    have u12 := (c230 h u10 · u0 u1 u2 u3)
    have u13 := (c503 h u11 · u2 u3)
    have u14 := (c234 h u5 · u12)
    have u15 := (c504 h u5 · u13)
    have u16 := (c240 h · u14)
    exact c511 h u15 u16

theorem c745 : ¬ E m 1 6 7 → ¬ W m 272 2 6 → ¬ W m 320 2 6 → W m 352 2 6 → W m 400 2 6 → W m 224 2 8 → ¬ E m 1 6 8 → ¬ E m 0 6 8 → ¬ E m 1 7 8 → ¬ E m 0 7 8 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c513 h · a2 a0)
    have u1 := (c597 h · a1 a0)
    have u2 := yes (c512 h u0 ·)
    have u3 := (c592 h · u1)
    have u4 := (c516 h u2 ·)
    have u5 := (c603 h u2 ·)
    have u6 := yes (c524 h u4 a3 ·)
    have u7 := (c706 h a7 u3 · a4 a3 u5 a9)
    have u8 := (c38 h u6 ·)
    exact c337 h u7 a5 u8 a6 a8

theorem c746 : ¬ E m 3 5 6 → W m 400 3 6 → False :=
  by
    intro a0 a1
    have u0 := yes (c352 h · a0)
    have u1 := yes (c533 h · a0)
    have u2 := yes (c725 h · a0 a1)
    have u3 := yes (c672 h · u2)
    have u4 := (c666 h · u3)
    have u5 := yes (c740 h · a0 a1)
    have u6 := (c668 h · u4)
    have u7 := (c678 h u5 ·)
    have u8 := yes (c677 h u5 ·)
    have u9 := (c669 h · u2 u6)
    have u10 := (c674 h · u7 u2)
    have u11 := (c94 h · u8)
    have u12 := yes (c180 h u8 ·)
    have u13 := yes (c438 h u8 ·)
    have u14 := (c515 h · u11)
    have u15 := (c602 h · u11)
    have u16 := (c742 h · a0 a1)
    have u17 := (c161 h · u16 u4)
    have u18 := (c744 h · u16 u14 u4 a0)
    have u19 := (c170 h u17 · u18 u9)
    have u20 := yes (c177 h u19 u12 · u10)
    have u21 := (c68 h · u20)
    have u22 := (c70 h · u20)
    have u23 := (c71 h · u20)
    have u24 := yes (c342 h u20 u0 ·)
    have u25 := yes (c657 h · a1 u21 u22)
    have u26 := yes (c529 h · u1 u22)
    have u27 := (c514 h · u14 u23)
    have u28 := (c599 h · u15 u23)
    have u29 := yes (c745 h · u28 u27 u26 u25 u24 u18 u16 u9 u4)
    have u30 := (c43 h · u29)
    have u31 := (c45 h · u29)
    have u32 := yes (c520 h u29 u26 ·)
    have u33 := yes (c521 h u29 u26 ·)
    have u34 := yes (c645 h · u25 u30 u31)
    have u35 := (c516 h · u32)
    have u36 := yes (c519 h u33 · u35)
    have u37 := (c630 h · u34)
    have u38 := (c10 h u36 ·)
    have u39 := (c423 h u36 ·)
    have u40 := (c424 h u36 ·)
    have u41 := yes (c633 h u34 · u37)
    have u42 := (c325 h · u38 u16 u4)
    have u43 := (c431 h u29 · u40)
    have u44 := (c2 h u41 ·)
    have u45 := yes (c337 h u42 u24 · u18 u9)
    have u46 := yes (c434 h u20 u13 u43 ·)
    have u47 := (c428 h · u44 u38 u16 u4)
    exact c430 h u45 u46 u39 u47

theorem c747 : E m 2 6 8 → ¬ E m 0 6 7 → ¬ E m 2 5 6 → E m 1 6 7 → E m 3 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := yes (c481 h a4 ·)
    have u1 := yes (c242 h a4 ·)
    have u2 := yes (c220 h a4 ·)
    have u3 := yes (c208 h a4 ·)
    have u4 := (c63 h · a0)
    have u5 := (c64 h · a0)
    have u6 := (c65 h · a0)
    have u7 := (c68 h · a0)
    have u8 := yes (c479 h a0 u0 ·)
    have u9 := yes (c206 h · u3 u5 u6 u7 a2)
    have u10 := yes (c218 h · u2 u4 u5 u6 u7 a2)
    have u11 := yes (c238 h · u1 u5 u6 u7 a2)
    have u12 := yes (c471 h a3 u8 ·)
    have u13 := yes (c203 h a3 u9 ·)
    have u14 := yes (c214 h a3 u10 ·)
    have u15 := yes (c227 h a3 u11 ·)
    have u16 := (c464 h · u12)
    have u17 := (c200 h · u13)
    have u18 := (c209 h · u14)
    have u19 := (c211 h · u14)
    exact c224 h u15 u18 u16 u19 u17 a1

theorem c748 : ¬ E m 0 6 7 → ¬ E m 2 6 7 → ¬ E m 2 5 6 → E m 1 6 7 → ¬ E m 0 6 8 → E m 3 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := (c90 h a5 ·)
    have u1 := (c91 h a5 ·)
    have u2 := (c181 h · u0 u1)
    have u3 := (c572 h a5 ·)
    have u4 := yes (c462 h a5 ·)
    have u5 := (c437 h a5 ·)
    have u6 := yes (c159 h · a0 a4)
    have u7 := yes (c427 h · a0 a4)
    have u8 := yes (c569 h · a0 a4)
    have u9 := (c747 h · a0 a2 a3 a5)
    have u10 := (c174 h · u2 a1 u9)
    have u11 := (c435 h · u5 a1 u9)
    have u12 := (c571 h · u3 a1 u9)
    have u13 := (c162 h a3 u10 u6 ·)
    have u14 := (c432 h a3 u11 u7 ·)
    have u15 := (c570 h a3 u12 u8 ·)
    have u16 := yes (c160 h u13 ·)
    have u17 := (c422 h · u14)
    have u18 := (c568 h · u15)
    have u19 := (c20 h · u16)
    have u20 := (c21 h · u16)
    have u21 := (c22 h · u16)
    have u22 := (c446 h u16 ·)
    have u23 := (c483 h u16 ·)
    have u24 := (c554 h u16 ·)
    have u25 := (c354 h · u19 u20 u21 u17 u18 a0)
    have u26 := (c451 h a3 · u22)
    have u27 := (c487 h a3 · u23)
    have u28 := (c559 h a3 · u24)
    have u29 := (c355 h a3 · u25)
    have u30 := yes (c461 h u26 u4 · a2)
    have u31 := (c357 h u30 · u29)
    have u32 := (c490 h u30 · u27)
    have u33 := (c563 h u30 · u28)
    have u34 := (c358 h · u31)
    have u35 := (c493 h · u32)
    exact c567 h u33 u35 u34

theorem c749 : ¬ E m 2 6 7 → ¬ E m 2 5 6 → E m 1 6 7 → ¬ E m 0 6 8 → E m 3 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c90 h a4 ·)
    have u1 := (c91 h a4 ·)
    have u2 := (c181 h · u0 u1)
    have u3 := yes (c481 h a4 ·)
    have u4 := yes (c748 h · a0 a1 a2 a3 a4)
    have u5 := yes (c155 h u4 ·)
    have u6 := yes (c156 h u4 ·)
    have u7 := (c467 h u4 ·)
    have u8 := yes (c162 h a2 · u5 u6)
    have u9 := (c470 h a2 · u7)
    have u10 := yes (c174 h u8 u2 a0 ·)
    exact c479 h u10 u3 u9

theorem c750 : E m 2 6 7 → E m 1 6 7 → E m 3 5 6 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c242 h a2 ·)
    have u1 := yes (c220 h a2 ·)
    have u2 := yes (c208 h a2 ·)
    have u3 := yes (c205 h a0 u2 ·)
    have u4 := yes (c216 h a0 u1 ·)
    have u5 := yes (c236 h a0 u0 ·)
    have u6 := yes (c202 h a1 u3 ·)
    have u7 := yes (c203 h a1 u3 ·)
    have u8 := yes (c214 h a1 u4 ·)
    have u9 := yes (c227 h a1 u5 ·)
    have u10 := (c201 h · u6)
    have u11 := (c199 h · u7)
    have u12 := (c200 h · u7)
    have u13 := (c209 h · u8)
    have u14 := (c211 h · u8)
    exact c224 h u9 u13 u11 u14 u12 u10

theorem c751 : E m 1 6 7 → ¬ E m 0 6 8 → E m 3 5 6 → False :=
  by
    intro a0 a1 a2
    have u0 := yes (c241 h a2 ·)
    have u1 := yes (c219 h a2 ·)
    have u2 := yes (c207 h a2 ·)
    have u3 := (c750 h · a0 a2)
    have u4 := yes (c749 h u3 · a0 a1 a2)
    have u5 := yes (c204 h u4 u2 ·)
    have u6 := yes (c215 h u4 u1 ·)
    have u7 := yes (c234 h u4 u0 ·)
    have u8 := yes (c202 h a0 u5 ·)
    have u9 := yes (c203 h a0 u5 ·)
    have u10 := yes (c214 h a0 u6 ·)
    have u11 := yes (c227 h a0 u7 ·)
    have u12 := (c201 h · u8)
    have u13 := (c199 h · u9)
    have u14 := (c200 h · u9)
    have u15 := (c209 h · u10)
    have u16 := (c211 h · u10)
    exact c224 h u11 u15 u13 u16 u14 u12

theorem c752 : E m 2 5 6 → ¬ E m 1 6 7 → E m 3 5 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c90 h a2 ·)
    have u1 := (c91 h a2 ·)
    have u2 := (c181 h · u0 u1)
    have u3 := (c515 h · u0)
    have u4 := yes (c480 h a2 ·)
    have u5 := (c69 h a0 ·)
    have u6 := (c70 h a0 ·)
    have u7 := yes (c476 h a0 u4 ·)
    have u8 := (c514 h · u3 u5)
    have u9 := (c174 h · u2 u5 u6)
    have u10 := (c513 h · u8 a1)
    have u11 := yes (c512 h u10 ·)
    have u12 := yes (c155 h u11 ·)
    have u13 := (c467 h u11 ·)
    have u14 := yes (c166 h u12 u9 a1 ·)
    exact c472 h u14 u7 u13

theorem c753 : E m 1 6 8 → ¬ W m 400 1 6 → ¬ W m 368 1 6 → ¬ E m 2 5 6 → W m 400 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4
    have u0 := (c680 h · a4)
    have u1 := (c654 h · u0 a3)
    have u2 := yes (c746 h · a4)
    have u3 := (c83 h · u2)
    have u4 := (c551 h · u3)
    have u5 := yes (c509 h u2 ·)
    have u6 := (c44 h · a0)
    have u7 := (c46 h · a0)
    have u8 := (c503 h a2 · u6 u7)
    have u9 := (c645 h a1 · u6 u7)
    have u10 := (c642 h · u1 u7)
    have u11 := yes (c507 h u8 u5 · a3)
    have u12 := yes (c648 h u11 a4 · u9)
    have u13 := (c628 h · u10)
    have u14 := (c57 h · u11)
    have u15 := (c634 h · u12 u10)
    have u16 := yes (c545 h · u13)
    have u17 := (c549 h · u4 u14)
    exact c547 h u16 u17 u15

theorem c754 : ¬ E m 1 5 6 → W m 400 2 6 → ¬ W m 400 1 6 → ¬ E m 0 4 7 → ¬ E m 0 4 6 → ¬ W m 272 2 6 → ¬ W m 400 2 5 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c642 h · a6 a0)
    have u1 := yes (c645 h a2 a1 · a0)
    have u2 := (c628 h · u0)
    have u3 := (c594 h u1 a5 ·)
    exact c593 h u3 u2 a4 a3

theorem c755 : W m 400 2 6 → ¬ W m 400 1 6 → ¬ W m 400 2 5 → ¬ E m 0 4 7 → ¬ E m 0 4 6 → ¬ W m 272 2 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5
    have u0 := yes (c754 h · a0 a1 a3 a4 a5 a2)
    have u1 := yes (c639 h u0 a0 · a1)
    have u2 := (c595 h u0 a5 ·)
    have u3 := yes (c632 h u1 ·)
    exact c591 h u3 u2

theorem c756 : ¬ E m 2 6 7 → ¬ E m 1 6 7 → W m 400 3 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c680 h · a2)
    have u1 := yes (c746 h · a2)
    have u2 := (c752 h · a1 u1)
    have u3 := (c654 h · u0 u2)
    have u4 := (c90 h u1 ·)
    have u5 := (c91 h u1 ·)
    have u6 := (c181 h · u4 u5)
    have u7 := (c515 h · u4)
    have u8 := (c601 h u1 ·)
    have u9 := (c514 h · u7 a0)
    have u10 := (c599 h · u8 a0)
    have u11 := (c513 h · u9 a1)
    have u12 := (c597 h · u10 a1)
    have u13 := yes (c512 h u11 ·)
    have u14 := (c592 h · u12)
    have u15 := (c17 h · u13)
    have u16 := (c24 h · u13)
    have u17 := yes (c155 h u13 ·)
    have u18 := (c498 h u13 ·)
    have u19 := (c633 h · u14 u15)
    have u20 := (c753 h · u19 u18 u2 a2)
    have u21 := yes (c166 h u17 · a1 u20)
    have u22 := yes (c174 h u21 u6 a0 ·)
    have u23 := (c68 h · u22)
    have u24 := yes (c657 h · a2 u23 u2)
    exact c755 h u24 u19 u3 u16 u14 u10

theorem c757 : E m 0 6 7 → W m 116 2 7 → W m 116 2 6 → W m 232 2 7 → W m 234 2 7 → W m 214 2 7 → E m 2 6 7 → ¬ E m 1 6 7 → ¬ E m 0 6 8 → ¬ W m 192 3 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have u0 := (c28 h a0 ·)
    have u1 := yes (c155 h a0 ·)
    have u2 := yes (c156 h a0 ·)
    have u3 := (c467 h a0 ·)
    have u4 := (c472 h · a2 u3)
    have u5 := yes (c166 h u1 · a7 u4)
    have u6 := (c171 h a6 a9 u5 ·)
    have u7 := yes (c167 h u2 u6 ·)
    have u8 := yes (c474 h u7 a1 ·)
    have u9 := yes (c146 h u7 a5 ·)
    have u10 := yes (c282 h u7 a4 ·)
    have u11 := yes (c295 h u7 a3 ·)
    have u12 := (c465 h · u8)
    have u13 := (c144 h · u9)
    have u14 := (c278 h · u10)
    exact c291 h u11 u12 u14 u13 a8 u0

theorem c758 : W m 192 1 7 → ¬ W m 192 2 7 → W m 116 2 7 → W m 232 2 7 → W m 234 2 7 → W m 214 2 7 → ¬ E m 0 6 8 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6
    have u0 := (c158 h · a0)
    have u1 := yes (c167 h a0 a1 ·)
    have u2 := yes (c474 h u1 a2 ·)
    have u3 := yes (c146 h u1 a5 ·)
    have u4 := yes (c282 h u1 a4 ·)
    have u5 := yes (c295 h u1 a3 ·)
    have u6 := (c465 h · u2)
    have u7 := (c144 h · u3)
    have u8 := (c278 h · u4)
    exact c291 h u5 u6 u8 u7 a6 u0

theorem c759 : E m 0 7 8 → ¬ E m 0 4 7 → ¬ E m 0 6 7 → W m 232 2 7 → W m 370 2 7 → W m 354 2 7 → W m 244 2 7 → ¬ E m 1 6 7 → E m 3 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have u0 := (c90 h a8 ·)
    have u1 := yes (c182 h · u0)
    have u2 := (c20 h · a0)
    have u3 := (c21 h · a0)
    have u4 := (c22 h · a0)
    have u5 := (c27 h · a0)
    have u6 := (c289 h a0 ·)
    have u7 := (c322 h a0 ·)
    have u8 := (c721 h a0 u1 ·)
    have u9 := (c694 h · a4 a6 a0)
    have u10 := (c212 h · u2 u3 u4 a1 u5 a2)
    have u11 := yes (c349 h a8 · u8)
    have u12 := yes (c346 h · u11)
    have u13 := (c328 h · u12 u7)
    have u14 := yes (c296 h u6 a3 u9 · u13 a7)
    have u15 := yes (c213 h u14 a5 · u10)
    have u16 := yes (c293 h u14 a3 · u6)
    have u17 := (c210 h · u15)
    exact c290 h u16 u17

theorem c760 : E m 0 7 8 → ¬ E m 0 6 7 → W m 232 2 7 → W m 370 2 7 → W m 354 2 7 → W m 244 2 7 → ¬ E m 1 6 7 → E m 3 5 6 → False :=
  by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have u0 := (c25 h · a0)
    exact c759 h a0 u0 a1 a2 a3 a4 a5 a6 a7

theorem c761 : ¬ E m 0 6 8 → W m 400 3 6 → False :=
  by
    intro a0 a1
    have u0 := yes (c746 h · a1)
    have u1 := (c90 h u0 ·)
    have u2 := (c91 h u0 ·)
    have u3 := (c181 h · u1 u2)
    have u4 := yes (c481 h u0 ·)
    have u5 := yes (c299 h u0 ·)
    have u6 := yes (c287 h u0 ·)
    have u7 := yes (c271 h u0 ·)
    have u8 := yes (c220 h u0 ·)
    have u9 := yes (c154 h u0 ·)
    have u10 := yes (c129 h u0 ·)
    have u11 := (c751 h · a0 u0)
    have u12 := yes (c756 h · u11 a1)
    have u13 := yes (c124 h u12 u10 ·)
    have u14 := yes (c149 h u12 u9 ·)
    have u15 := yes (c150 h u12 u9 ·)
    have u16 := yes (c217 h u12 u8 ·)
    have u17 := yes (c269 h u12 u7 ·)
    have u18 := yes (c284 h u12 u6 ·)
    have u19 := yes (c285 h u12 u6 ·)
    have u20 := yes (c297 h u12 u5 ·)
    have u21 := yes (c298 h u12 u5 ·)
    have u22 := yes (c477 h u12 u4 ·)
    have u23 := yes (c478 h u12 u4 ·)
    have u24 := (c757 h · u23 u22 u21 u19 u15 u12 u11 a0 u3)
    have u25 := yes (c159 h · u24 a0)
    have u26 := (c760 h · u24 u21 u17 u16 u13 u11 u0)
    have u27 := yes (c160 h · u26)
    have u28 := yes (c758 h u27 · u23 u21 u19 u15 a0)
    have u29 := (c171 h u12 u3 · u28)
    have u30 := yes (c166 h u25 u29 u11 ·)
    have u31 := yes (c473 h u30 u22 ·)
    have u32 := yes (c145 h u30 u14 ·)
    have u33 := yes (c281 h u30 u18 ·)
    have u34 := yes (c294 h u30 u20 ·)
    have u35 := (c465 h · u31)
    have u36 := (c144 h · u32)
    have u37 := (c278 h · u33)
    exact c291 h u34 u35 u37 u36 a0 u26

theorem c762 : ¬ E m 1 6 7 → W m 400 3 6 → False :=
  by
    intro a0 a1
    have u0 := yes (c761 h · a1)
    have u1 := (c16 h · u0)
    have u2 := (c18 h · u0)
    have u3 := (c633 h · u1 u2)
    have u4 := yes (c746 h · a1)
    have u5 := yes (c584 h u4 ·)
    have u6 := (c709 h · u0 u5)
    have u7 := (c440 h u0 ·)
    have u8 := (c321 h u0 ·)
    have u9 := (c288 h u0 ·)
    have u10 := yes (c443 h u4 ·)
    have u11 := yes (c299 h u4 ·)
    have u12 := (c752 h · a0 u4)
    have u13 := yes (c756 h · a0 a1)
    have u14 := (c347 h u6 · u12)
    have u15 := (c67 h · u13)
    have u16 := yes (c297 h u13 u11 ·)
    have u17 := yes (c442 h u13 u10 ·)
    have u18 := yes (c349 h u4 · u14)
    have u19 := yes (c657 h · a1 u15 u12)
    have u20 := yes (c346 h · u18)
    have u21 := (c326 h · u20 u8)
    have u22 := yes (c645 h u3 u19 · u21)
    have u23 := yes (c292 h u22 u16 · u9)
    have u24 := yes (c441 h u22 u17 · u7)
    have u25 := yes (c290 h u23 ·)
    exact c439 h u25 u24

theorem c763 : W m 400 3 6 → False :=
  by
    intro a0
    have u0 := yes (c746 h · a0)
    have u1 := yes (c128 h u0 ·)
    have u2 := yes (c462 h u0 ·)
    have u3 := yes (c761 h · a0)
    have u4 := (c109 h u3 ·)
    have u5 := (c445 h u3 ·)
    have u6 := (c482 h u3 ·)
    have u7 := (c553 h u3 ·)
    have u8 := yes (c762 h · a0)
    have u9 := (c115 h u8 · u4)
    have u10 := (c450 h u8 · u5)
    have u11 := (c486 h u8 · u6)
    have u12 := (c558 h u8 · u7)
    have u13 := (c121 h · u1 u9)
    have u14 := yes (c461 h u10 u2 · u13)
    have u15 := (c490 h u14 · u11)
    have u16 := (c563 h u14 · u12)
    have u17 := (c493 h · u15)
    have u18 := (c494 h · u15)
    exact c567 h u16 u17 u18

theorem c764 : W m 400 2 6 → False :=
  by
    intro a0
    have u0 := (c763 h ·)
    exact c656 h a0 u0

theorem c765 : W m 400 1 6 → False :=
  by
    intro a0
    have u0 := (c764 h ·)
    exact c644 h a0 u0

theorem c766 : E m 0 4 6 → False :=
  by
    intro a0
    have u0 := (c765 h ·)
    exact c629 h a0 u0

theorem c767 : E m 3 5 6 → E m 1 6 7 → False :=
  by
    intro a0 a1
    have u0 := (c763 h ·)
    have u1 := (c764 h ·)
    have u2 := yes (c462 h a0 ·)
    have u3 := yes (c662 h a0 · u0)
    have u4 := yes (c751 h a1 · a0)
    have u5 := (c649 h · u3 u1)
    have u6 := (c445 h u4 ·)
    have u7 := (c482 h u4 ·)
    have u8 := (c553 h u4 ·)
    have u9 := (c450 h a1 · u6)
    have u10 := (c486 h a1 · u7)
    have u11 := (c558 h a1 · u8)
    have u12 := yes (c461 h u9 u2 · u5)
    have u13 := (c490 h u12 · u10)
    have u14 := (c563 h u12 · u11)
    have u15 := (c493 h · u13)
    have u16 := (c494 h · u13)
    exact c567 h u14 u15 u16

theorem c768 : ¬ E m 3 5 6 → False :=
  by
    intro a0
    have u0 := (c763 h ·)
    have u1 := (c664 h · a0)
    have u2 := yes (c665 h u0 · a0)
    have u3 := (c82 h · u2)
    have u4 := yes (c660 h u2 · u0)
    have u5 := (c551 h · u3)
    have u6 := yes (c653 h · u4)
    have u7 := yes (c641 h · u6)
    have u8 := (c646 h · u1 u6)
    have u9 := (c627 h · u7)
    have u10 := (c549 h · u5 u8)
    have u11 := yes (c545 h · u9)
    have u12 := (c632 h · u9)
    have u13 := yes (c547 h u11 u10 ·)
    exact c634 h u13 u6 u12

theorem c769 : E m 3 6 7 → False :=
  by
    intro a0
    have u0 := yes (c768 h ·)
    exact c90 h u0 a0

theorem c770 : E m 3 6 8 → False :=
  by
    intro a0
    have u0 := yes (c768 h ·)
    exact c91 h u0 a0

theorem c771 : W m 258 3 6 → False :=
  by
    intro a0
    have u0 := yes (c768 h ·)
    exact c105 h u0 a0

theorem c772 : ¬ W m 244 3 6 → False :=
  by
    intro a0
    have u0 := yes (c768 h ·)
    exact c129 h u0 a0

theorem c773 : ¬ W m 214 3 6 → False :=
  by
    intro a0
    have u0 := yes (c768 h ·)
    exact c154 h u0 a0

theorem c774 : ¬ W m 354 3 6 → False :=
  by
    intro a0
    have u0 := yes (c768 h ·)
    exact c220 h u0 a0

theorem c775 : ¬ W m 370 3 6 → False :=
  by
    intro a0
    have u0 := yes (c768 h ·)
    exact c271 h u0 a0

theorem c776 : ¬ W m 234 3 6 → False :=
  by
    intro a0
    have u0 := yes (c768 h ·)
    exact c287 h u0 a0

theorem c777 : ¬ W m 232 3 6 → False :=
  by
    intro a0
    have u0 := yes (c768 h ·)
    exact c299 h u0 a0

theorem c778 : W m 80 3 5 → False :=
  by
    intro a0
    have u0 := yes (c768 h ·)
    exact c436 h u0 a0

theorem c779 : ¬ W m 226 3 6 → False :=
  by
    intro a0
    have u0 := yes (c768 h ·)
    exact c443 h u0 a0

theorem c780 : ¬ W m 240 3 6 → False :=
  by
    intro a0
    have u0 := yes (c768 h ·)
    exact c462 h u0 a0

theorem c781 : ¬ W m 116 3 5 → False :=
  by
    intro a0
    have u0 := yes (c768 h ·)
    exact c480 h u0 a0

theorem c782 : ¬ W m 116 3 6 → False :=
  by
    intro a0
    have u0 := yes (c768 h ·)
    exact c481 h u0 a0

theorem c783 : ¬ W m 368 3 5 → False :=
  by
    intro a0
    have u0 := yes (c768 h ·)
    exact c508 h u0 a0

theorem c784 : ¬ W m 368 3 6 → False :=
  by
    intro a0
    have u0 := yes (c768 h ·)
    exact c509 h u0 a0

theorem c785 : ¬ W m 387 3 6 → False :=
  by
    intro a0
    have u0 := yes (c768 h ·)
    exact c538 h u0 a0

theorem c786 : ¬ W m 248 3 5 → False :=
  by
    intro a0
    have u0 := yes (c768 h ·)
    exact c584 h u0 a0

theorem c787 : W m 272 3 5 → False :=
  by
    intro a0
    have u0 := yes (c768 h ·)
    exact c600 h u0 a0

theorem c788 : W m 272 3 6 → False :=
  by
    intro a0
    have u0 := yes (c768 h ·)
    exact c601 h u0 a0

theorem c789 : ¬ W m 400 3 5 → False :=
  by
    intro a0
    have u0 := yes (c768 h ·)
    have u1 := (c763 h ·)
    exact c662 h u0 a0 u1

theorem c790 : E m 1 6 7 → False :=
  by
    intro a0
    have u0 := yes (c768 h ·)
    exact c767 h u0 a0

theorem c791 : W m 320 3 6 → False :=
  by
    intro a0
    have u0 := (c769 h ·)
    exact c515 h a0 u0

theorem c792 : W m 192 3 6 → False :=
  by
    intro a0
    have u0 := (c770 h ·)
    have u1 := (c769 h ·)
    exact c181 h a0 u1 u0

theorem c793 : E m 2 5 6 → False :=
  by
    intro a0
    have u0 := yes (c789 h ·)
    have u1 := (c764 h ·)
    exact c649 h a0 u0 u1

theorem c794 : E m 1 4 6 → ¬ E m 2 6 7 → ¬ E m 2 4 6 → False :=
  by
    intro a0 a1 a2
    have u0 := (c771 h ·)
    have u1 := (c791 h ·)
    have u2 := (c764 h ·)
    have u3 := (c790 h ·)
    have u4 := (c766 h ·)
    have u5 := (c792 h ·)
    have u6 := (c793 h ·)
    have u7 := yes (c785 h ·)
    have u8 := (c514 h · u1 a1)
    have u9 := (c513 h · u8 u3)
    have u10 := yes (c512 h u9 ·)
    have u11 := (c13 h · u10)
    have u12 := (c14 h · u10)
    have u13 := (c104 h · u0 a1)
    have u14 := (c103 h · u13 u3)
    have u15 := (c102 h · u14)
    have u16 := (c17 h · u10)
    have u17 := (c11 h · u10)
    have u18 := (c535 h · u17 u15 u11 u12 u4 u16)
    have u19 := yes (c155 h u10 ·)
    have u20 := (c44 h a0 ·)
    have u21 := (c637 h a0 u2 ·)
    have u22 := yes (c166 h u19 · u3 u20)
    have u23 := yes (c631 h u21 · u4)
    have u24 := yes (c174 h u22 u5 a1 ·)
    have u25 := (c534 h u23 ·)
    have u26 := (c62 h · u24)
    have u27 := (c63 h · u24)
    have u28 := (c64 h · u24)
    have u29 := (c65 h · u24)
    have u30 := (c536 h a0 · u25 u18)
    exact c537 h u30 u7 u26 u27 u28 u29 a2 u6

theorem c795 : ¬ E m 2 6 7 → ¬ E m 2 4 6 → False :=
  by
    intro a0 a1
    have u0 := yes (c784 h ·)
    have u1 := (c793 h ·)
    have u2 := (c788 h ·)
    have u3 := (c791 h ·)
    have u4 := (c790 h ·)
    have u5 := yes (c783 h ·)
    have u6 := (c778 h ·)
    have u7 := (c787 h ·)
    have u8 := yes (c781 h ·)
    have u9 := (c766 h ·)
    have u10 := yes (c507 h · u0 a1 u1)
    have u11 := (c599 h · u2 a0)
    have u12 := (c514 h · u3 a0)
    have u13 := (c513 h · u12 u4)
    have u14 := yes (c512 h u13 ·)
    have u15 := (c24 h · u14)
    have u16 := yes (c425 h u14 ·)
    have u17 := (c467 h u14 ·)
    have u18 := (c498 h u14 ·)
    have u19 := (c794 h · a0 a1)
    have u20 := yes (c503 h u18 u10 u19 ·)
    have u21 := (c36 h · u20)
    have u22 := (c469 h u20 · u17)
    have u23 := (c501 h u20 · u18)
    have u24 := (c595 h u20 u11 ·)
    have u25 := yes (c506 h u23 u5 ·)
    have u26 := (c591 h · u24)
    have u27 := (c433 h u25 u6 ·)
    have u28 := (c598 h u25 u7 ·)
    have u29 := yes (c475 h u25 u8 · u22)
    have u30 := yes (c593 h · u26 u9 u15)
    have u31 := yes (c596 h u30 u28 u21 u19 ·)
    have u32 := (c429 h u31 u27 · u16)
    have u33 := yes (c468 h u31 u29 ·)
    have u34 := yes (c426 h u32 u26 u9 u15 ·)
    exact c466 h u34 u33

theorem c796 : ¬ E m 0 6 8 → E m 2 6 7 → False :=
  by
    intro a0 a1
    have u0 := yes (c772 h ·)
    have u1 := yes (c773 h ·)
    have u2 := yes (c774 h ·)
    have u3 := yes (c775 h ·)
    have u4 := yes (c776 h ·)
    have u5 := yes (c777 h ·)
    have u6 := yes (c782 h ·)
    have u7 := yes (c768 h ·)
    have u8 := (c792 h ·)
    have u9 := (c790 h ·)
    have u10 := yes (c478 h a1 u6 ·)
    have u11 := yes (c477 h a1 u6 ·)
    have u12 := yes (c298 h a1 u5 ·)
    have u13 := yes (c297 h a1 u5 ·)
    have u14 := yes (c285 h a1 u4 ·)
    have u15 := yes (c284 h a1 u4 ·)
    have u16 := yes (c269 h a1 u3 ·)
    have u17 := yes (c217 h a1 u2 ·)
    have u18 := yes (c150 h a1 u1 ·)
    have u19 := yes (c149 h a1 u1 ·)
    have u20 := yes (c124 h a1 u0 ·)
    have u21 := (c757 h · u10 u11 u12 u14 u18 a1 u9 a0 u8)
    have u22 := yes (c159 h · u21 a0)
    have u23 := (c760 h · u21 u12 u16 u17 u20 u9 u7)
    have u24 := yes (c160 h · u23)
    have u25 := yes (c758 h u24 · u10 u12 u14 u18 a0)
    have u26 := (c171 h a1 u8 · u25)
    have u27 := yes (c166 h u22 u26 u9 ·)
    have u28 := yes (c473 h u27 u11 ·)
    have u29 := yes (c145 h u27 u19 ·)
    have u30 := yes (c281 h u27 u15 ·)
    have u31 := yes (c294 h u27 u13 ·)
    have u32 := (c465 h · u28)
    have u33 := (c144 h · u29)
    have u34 := (c278 h · u30)
    exact c291 h u31 u32 u34 u33 a0 u23

theorem c797 : ¬ E m 2 4 6 → False :=
  by
    intro a0
    have u0 := yes (c780 h ·)
    have u1 := yes (c777 h ·)
    have u2 := yes (c779 h ·)
    have u3 := yes (c786 h ·)
    have u4 := (c793 h ·)
    have u5 := yes (c768 h ·)
    have u6 := yes (c461 h · u0 a0 u4)
    have u7 := yes (c795 h · a0)
    have u8 := yes (c297 h u7 u1 ·)
    have u9 := yes (c442 h u7 u2 ·)
    have u10 := yes (c796 h · u7)
    have u11 := (c288 h u10 ·)
    have u12 := (c321 h u10 ·)
    have u13 := (c440 h u10 ·)
    have u14 := (c445 h u10 ·)
    have u15 := (c709 h · u10 u3)
    have u16 := (c347 h u15 · u4)
    have u17 := yes (c349 h u5 · u16)
    have u18 := yes (c346 h · u17)
    have u19 := (c326 h · u18 u12)
    have u20 := yes (c455 h u14 u6 · u19)
    have u21 := yes (c292 h u20 u8 · u11)
    have u22 := yes (c441 h u20 u9 · u13)
    have u23 := yes (c290 h u21 ·)
    exact c439 h u23 u22

theorem c798 : E m 2 4 5 → False :=
  by
    intro a0
    have u0 := yes (c797 h ·)
    exact c57 h a0 u0

theorem c799 : E m 2 6 7 → False :=
  by
    intro a0
    have u0 := yes (c797 h ·)
    exact c67 h u0 a0

theorem c800 : E m 2 6 8 → False :=
  by
    intro a0
    have u0 := yes (c797 h ·)
    exact c68 h u0 a0

theorem c801 : ¬ W m 400 2 5 → False :=
  by
    intro a0
    have u0 := (c798 h ·)
    have u1 := yes (c789 h ·)
    exact c655 h a0 u1 u0

theorem c802 : W m 320 2 6 → False :=
  by
    intro a0
    have u0 := (c799 h ·)
    have u1 := (c791 h ·)
    exact c514 h a0 u1 u0

theorem c803 : W m 192 2 6 → False :=
  by
    intro a0
    have u0 := (c800 h ·)
    have u1 := (c792 h ·)
    have u2 := (c799 h ·)
    exact c174 h a0 u1 u2 u0

theorem c804 : E m 1 5 6 → False :=
  by
    intro a0
    have u0 := yes (c801 h ·)
    have u1 := (c765 h ·)
    exact c638 h a0 u0 u1

theorem c805 : W m 320 1 6 → False :=
  by
    intro a0
    have u0 := (c802 h ·)
    have u1 := (c790 h ·)
    exact c513 h a0 u0 u1

theorem c806 : ¬ E m 0 6 7 → False :=
  by
    intro a0
    have u0 := (c805 h ·)
    exact c512 h u0 a0

theorem c807 : ¬ W m 192 1 6 → False :=
  by
    intro a0
    have u0 := yes (c806 h ·)
    exact c155 h u0 a0

theorem c808 : W m 372 1 6 → False :=
  by
    intro a0
    have u0 := yes (c806 h ·)
    exact c222 h u0 a0

theorem c809 : W m 374 1 6 → False :=
  by
    intro a0
    have u0 := yes (c806 h ·)
    exact c353 h u0 a0

theorem c810 : ¬ E m 1 6 8 → False :=
  by
    intro a0
    have u0 := yes (c807 h ·)
    have u1 := (c803 h ·)
    have u2 := (c790 h ·)
    exact c166 h u0 u1 u2 a0

theorem c811 : E m 1 1 6 → False :=
  by
    intro a0
    have u0 := yes (c810 h ·)
    exact c40 h a0 u0

theorem c812 : E m 1 2 6 → False :=
  by
    intro a0
    have u0 := yes (c810 h ·)
    exact c41 h a0 u0

theorem c813 : E m 1 3 6 → False :=
  by
    intro a0
    have u0 := yes (c810 h ·)
    exact c42 h a0 u0

theorem c814 : E m 1 4 6 → False :=
  by
    intro a0
    have u0 := yes (c810 h ·)
    exact c44 h a0 u0

theorem c815 : W m 374 2 6 → False :=
  by
    intro a0
    have u0 := (c813 h ·)
    have u1 := (c811 h ·)
    have u2 := (c804 h ·)
    have u3 := (c809 h ·)
    have u4 := (c812 h ·)
    have u5 := (c814 h ·)
    exact c356 h u3 a0 u1 u4 u0 u5 u2

theorem c816 : W m 372 2 6 → False :=
  by
    intro a0
    have u0 := (c814 h ·)
    have u1 := (c812 h ·)
    have u2 := (c804 h ·)
    have u3 := (c808 h ·)
    have u4 := (c813 h ·)
    exact c230 h u3 a0 u1 u4 u0 u2

theorem c817 : W m 374 3 4 → False :=
  by
    intro a0
    have u0 := (c815 h ·)
    have u1 := yes (c797 h ·)
    exact c357 h u1 a0 u0

theorem c818 : W m 372 3 4 → False :=
  by
    intro a0
    have u0 := (c816 h ·)
    have u1 := yes (c797 h ·)
    exact c232 h u1 a0 u0

theorem c819 : E m 3 3 4 → False :=
  by
    intro a0
    have u0 := (c817 h ·)
    exact c358 h a0 u0

theorem c820 : ¬ E m 3 2 4 → False :=
  by
    intro a0
    have u0 := (c819 h ·)
    have u1 := (c818 h ·)
    exact c243 h u1 a0 u0

theorem c821 : E m 3 2 3 → False :=
  by
    intro a0
    have u0 := yes (c820 h ·)
    exact c81 h a0 u0

theorem c822 : ¬ W m 372 3 2 → False :=
  by
    intro a0
    have u0 := yes (c820 h ·)
    have u1 := (c818 h ·)
    exact c239 h u0 a0 u1

theorem c823 : W m 500 3 2 → False :=
  by
    intro a0
    have u0 := (c821 h ·)
    exact c421 h a0 u0

theorem c824 : ¬ W m 372 2 2 → False :=
  by
    intro a0
    have u0 := yes (c822 h ·)
    exact c237 h a0 u0

theorem c825 : ¬ W m 372 1 2 → False :=
  by
    intro a0
    have u0 := yes (c824 h ·)
    exact c228 h a0 u0

theorem c826 : E m 0 2 3 → False :=
  by
    intro a0
    have u0 := yes (c825 h ·)
    exact c221 h a0 u0

theorem c827 : W m 372 1 3 → False :=
  by
    intro a0
    have u0 := (c826 h ·)
    exact c223 h a0 u0

theorem c828 : ¬ W m 500 1 2 → False :=
  by
    intro a0
    have u0 := (c826 h ·)
    exact c418 h a0 u0

theorem c829 : E m 1 2 3 → False :=
  by
    intro a0
    have u0 := (c827 h ·)
    have u1 := yes (c824 h ·)
    exact c225 h a0 u1 u0

theorem c830 : W m 372 2 3 → False :=
  by
    intro a0
    have u0 := (c829 h ·)
    have u1 := (c827 h ·)
    exact c229 h u1 a0 u0

theorem c831 : ¬ W m 500 2 2 → False :=
  by
    intro a0
    have u0 := (c829 h ·)
    have u1 := yes (c828 h ·)
    exact c419 h u1 a0 u0

theorem c832 : E m 2 2 3 → False :=
  by
    intro a0
    have u0 := (c830 h ·)
    have u1 := yes (c822 h ·)
    exact c231 h a0 u1 u0

theorem c833 : False :=
  by
    have u0 := yes (c831 h ·)
    have u1 := (c832 h ·)
    have u2 := (c823 h ·)
    exact c420 h u0 u2 u1

end DepthNineCase23

theorem Bounds.d9_prefix_23 : Bounds.d9_prefix_23.Statement := fun _ => DepthNineCase23.c833
