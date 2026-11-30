import Bounds.Statements
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation
import Mathlib.Tactic
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
namespace PlaneMoments
private theorem cardOfKernel {ι : Type} [Fintype ι] [DecidableEq ι] (m : Nat)
    (φ ψ : ι → Fin m → ℝ) (K : ι → ι → ℝ)
    (splitK : ∀ i j, K i j=∑ t, (φ i t * ψ j t + ψ i t * φ j t))
    (pos : ∀ i, 0<K i i) (away : ∀ i j, i≠j → K i j=0) : Fintype.card ι≤m := by
  classical
  have lin : LinearIndependent ℝ φ := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw
    have zero (t : Fin m) : ∑ i, w i * φ i t=0 := by
      have h := congrFun hw t
      simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h
    let b (t : Fin m) := ∑ j, w j * ψ j t
    have row (i : ι) : w i * K i i = ∑ t, φ i t * b t := by
      calc
        w i * K i i = ∑ j, w j * K i j := by
          symm
          apply Finset.sum_eq_single i
          · intro j _ h
            simp [away i j (Ne.symm h)]
          · simp
        _ = ∑ t, ∑ j, (φ i t * (w j * ψ j t) + ψ i t * (w j * φ j t)) := by
          simp_rw [splitK,Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro t _
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = _ := by
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,zero]
          simp [b]
    have z : ∑ i, (w i)^2 * K i i = 0 := by
      calc
        _ = ∑ i, w i * (w i * K i i) := by apply Finset.sum_congr rfl; intro i _; ring
        _ = ∑ t, ∑ i, (w i * φ i t) * b t := by
          simp_rw [row,Finset.mul_sum]
          rw [Finset.sum_comm]
          simp only [mul_assoc]
        _ = 0 := by simp_rw [←Finset.sum_mul,zero,zero_mul,Finset.sum_const_zero]
    intro i
    have each := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (sq_nonneg (w j)) (pos j).le)).mp z i (Finset.mem_univ _)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp each).resolve_right (pos i).ne')
  simpa [Module.finrank_pi] using lin.fintype_card_le_finrank

private def φ (x y : ℝ) : Fin 6 → ℝ := ![1,x,y,x^2,x*y,y^2]
private noncomputable def ψ (a b x y : ℝ) : Fin 6 → ℝ :=
  let r := x^2+y^2
  ![r^2-(a+b)*r+a*b/2, -4*r*x+(a+b)*x, -4*r*y+(a+b)*y, r+2*x^2, 4*x*y, r+2*y^2]
def sqD (x y z t : ℝ) := (x-z)^2+(y-t)^2
private def key (a b x y z t : ℝ) := (sqD x y z t-a)*(sqD x y z t-b)
private theorem poly (a b x y z w : ℝ) : key a b x y z w =
    ∑ t, (φ x y t * ψ a b z w t + ψ a b x y t * φ z w t) := by
  simp [key,sqD,φ,ψ,Fin.sum_univ_succ]
  ring
private theorem diag (a b x y : ℝ) (ha : 0<a) (hb : 0<b) : 0<key a b x y x y := by
  simpa [key,sqD] using mul_pos ha hb
private theorem off (a b x y z t : ℝ) (h : sqD x y z t=a ∨ sqD x y z t=b) : key a b x y z t=0 := by
  rcases h with h|h <;> simp [key,h]
theorem twoDistances {ι : Type} [Fintype ι] [DecidableEq ι] (X Y : ι → ℝ) (a b : ℝ)
    (ha : 0<a) (hb : 0<b) (two : ∀ i j, i≠j → sqD (X i) (Y i) (X j) (Y j)=a ∨ sqD (X i) (Y i) (X j) (Y j)=b) :
    Fintype.card ι ≤ 6 := by
  exact cardOfKernel 6 (fun i => φ (X i) (Y i)) (fun i => ψ a b (X i) (Y i))
    (fun i j => key a b (X i) (Y i) (X j) (Y j)) (fun i j => poly ..)
    (fun i => diag _ _ _ _ ha hb) (fun i j h => off _ _ _ _ _ _ (two i j h))
private def φ5 (x y : ℝ) : Fin 5 → ℝ := ![1,x,y,x^2,x*y]
private noncomputable def ψ5 (a b R x y : ℝ) : Fin 5 → ℝ :=
  let z := ψ a b x y
  ![z 0+R*z 5,z 1,z 2,z 3-z 5,z 4]
private theorem oncircle (a b R x y z w : ℝ) (h:x^2+y^2=R) (j:z^2+w^2=R) : key a b x y z w =
    ∑ t, (φ5 x y t * ψ5 a b R z w t + ψ5 a b R x y t * φ5 z w t) := by
  rw [poly]
  have h1 : y^2=R-x^2 := by linarith
  have h2 : w^2=R-z^2 := by linarith
  simp [φ,φ5,ψ5,Fin.sum_univ_succ]
  rw [h1,h2]
  ring
theorem circleTwoDistances {ι : Type} [Fintype ι] [DecidableEq ι] (X Y : ι → ℝ) (a b R : ℝ)
    (ha : 0<a) (hb : 0<b) (circle : ∀ i, (X i)^2+(Y i)^2=R)
    (two : ∀ i j, i≠j → sqD (X i) (Y i) (X j) (Y j)=a ∨ sqD (X i) (Y i) (X j) (Y j)=b) :
    Fintype.card ι ≤ 5 := by
  exact cardOfKernel 5 (fun i => φ5 (X i) (Y i)) (fun i => ψ5 a b R (X i) (Y i))
    (fun i j => key a b (X i) (Y i) (X j) (Y j)) (fun i j => oncircle _ _ _ _ _ _ _ (circle i) (circle j))
    (fun i => diag _ _ _ _ ha hb) (fun i j h => off _ _ _ _ _ _ (two i j h))
end PlaneMoments
-- Deletion-of-a-vertex argument from Gyárfás and Simonyi, Lemma A.
-- https://www.renyi.hu/~simonyi/galcol.pdf
namespace DistanceColoring
variable {α β : Type} [DecidableEq α] {E : α → α → β}
private def Step (E : α → α → β) (s : Finset α) (c : β) (u v : α) := u∈s ∧ v∈s ∧ E u v=c
private abbrev R (E : α → α → β) (s : Finset α) (c : β) := Relation.ReflTransGen (Step E s c)
private def Spans (E : α → α → β) (s : Finset α) (c : β) := ∀ A : Finset α, A⊆s →
    A.Nonempty → (∃ z ∈ s, z∉A) → ∃ a∈A, ∃ b∈s, b∉A ∧ E a b=c
private theorem flipR (sym : ∀ u v, E u v=E v u) {s : Finset α} {c : β} {u v : α}
    (h : R E s c u v) : R E s c v u := by
  induction h with
  | refl => exact .refl
  | tail path edge ih => exact .head ⟨edge.2.1,edge.1,(sym ..).trans edge.2.2⟩ ih
private theorem notSpan {s : Finset α} {c : β} (h : ¬ Spans E s c) :
    ∃ u∈s, ∃ v∈s, ¬ R E s c u v := by
  classical
  by_contra! all
  apply h
  intro A sub ha hb
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv,away⟩ := hb
  have walked := all u (sub hu) v hv
  by_contra! no
  apply away
  clear away hv
  induction walked with
  | refl => exact hu
  | tail walk edge ih =>
    by_contra bad
    exact no _ ih _ edge.2.1 bad edge.2.2
private theorem noEdge {s : Finset α} {c : β} {u v : α} (hu : u∈s) (hv : v∈s)
    (h : ¬R E s c u v) : E u v≠c := fun eq => h (.single ⟨hu,hv,eq⟩)
private theorem sameFrom (sym : ∀ u v, E u v=E v u)
    {s : Finset α} (tri : ∀ a∈s, ∀ b∈s, ∀ d∈s, E a b=E a d ∨ E a b=E b d ∨ E a d=E b d)
    {c : β} {o u v : α} (ho : o∈s) (hu : u∈s) (diff : ¬R E s c o u)
    (h : R E s c u v) : E o u=E o v := by
  induction h with
  | refl => rfl
  | @tail a b path step ih =>
    have oa : ¬R E s c o a := fun p => diff (p.trans (flipR sym path))
    have ob : ¬R E s c o b := fun p => oa (p.trans (flipR sym (.single step)))
    rcases tri o ho a step.1 b step.2.1 with e|e|e
    · exact ih.trans e
    · exact False.elim (noEdge ho step.1 oa (e.trans step.2.2))
    · exact False.elim (noEdge ho step.2.1 ob (e.trans step.2.2))

private theorem cannotAdd (sym : ∀ u v, E u v=E v u) {s : Finset α} {x : α} (hx : x∉s)
    (tri : ∀ a∈insert x s, ∀ b∈insert x s, ∀ d∈insert x s, E a b=E a d ∨ E a b=E b d ∨ E a d=E b d)
    {c f g : β} (cf : c≠f) (cg : c≠g) (fg : f≠g) (lost : ¬Spans E s c)
    (sc : Spans E (insert x s) c) (sf : Spans E (insert x s) f) (sg : Spans E (insert x s) g) : False := by
  classical
  obtain ⟨a,ha,b,hb,apart⟩ := notSpan lost
  have sub : s⊆insert x s := Finset.subset_insert _ _
  have hm : x∈insert x s := Finset.mem_insert_self .. 
  have old := fun u (hu:u∈s) v (hv:v∈s) z (hz:z∈s) => tri u (sub hu) v (sub hv) z (sub hz)
  have atX (k : β) (span : Spans E (insert x s) k) : ∃ z∈s, E x z=k := by
    obtain ⟨u,hu,v,hv,off,edge⟩ := span {x} (by simp) (by simp) ⟨a,sub ha,by simp; exact fun h => hx (h ▸ ha)⟩
    simp only [Finset.mem_singleton] at hu off
    subst u
    exact ⟨v,(Finset.mem_insert.mp hv).resolve_left off,edge⟩
  have hit (u : α) (hu : u∈s) : ∃ z∈s, R E s c u z ∧ E x z=c := by
    let A := s.filter (R E s c u)
    have subA : A⊆insert x s := (Finset.filter_subset ..).trans sub
    have memA : u∈A := Finset.mem_filter.mpr ⟨hu,.refl⟩
    obtain ⟨z,hz,v,hv,off,edge⟩ := sc A subA ⟨u,memA⟩ ⟨x,hm,fun h => hx (Finset.mem_filter.mp h).1⟩
    obtain ⟨hz,path⟩ := Finset.mem_filter.mp hz
    rcases Finset.mem_insert.mp hv with rfl|hv
    · exact ⟨z,hz,path,(sym ..).trans edge⟩
    · exact False.elim (off (Finset.mem_filter.mpr ⟨hv,path.tail ⟨hz,hv,edge⟩⟩))
  obtain ⟨u,hu,eu⟩ := atX f sf
  obtain ⟨v,hv,ev⟩ := atX g sg
  have forced (y z : α) (hy : y∈s) (hz : z∈s) (k : β) (ne : c≠k)
      (ey : E x y=k) (ez : E x z=c) (un : ¬R E s c y z) : E y z=k := by
    rcases tri x hm y (sub hy) z (sub hz) with h|h|h
    · exact False.elim (ne (ez.symm.trans (h.symm.trans ey)))
    · exact h.symm.trans ey
    · exact False.elim (noEdge hy hz un (h.symm.trans ez))
  by_cases uv : R E s c u v
  · have other : ∃ z∈s, ¬R E s c u z := by
      by_contra! h
      exact apart ((flipR sym (h a ha)).trans (h b hb))
    obtain ⟨z,hz,sep⟩ := other
    obtain ⟨w,hw,zw,ew⟩ := hit z hz
    have uw : ¬R E s c u w := fun p => sep (p.trans (flipR sym zw))
    have vw : ¬R E s c v w := fun p => uw (uv.trans p)
    have h1 := forced u w hu hw f cf eu ew uw
    have h2 := forced v w hv hw g cg ev ew vw
    have eq := sameFrom sym old hw hu (fun p => uw (flipR sym p)) uv
    exact fg (h1.symm.trans ((sym u w).trans (eq.trans ((sym w v).trans h2))))
  · obtain ⟨p,hp,up,ep⟩ := hit u hu
    obtain ⟨q,hq,vq,eq⟩ := hit v hv
    have uq : ¬R E s c u q := fun h => uv (h.trans (flipR sym vq))
    have vp : ¬R E s c v p := fun h => uv (up.trans (flipR sym h))
    have f1 := forced u q hu hq f cf eu eq uq
    have g1 := forced v p hv hp g cg ev ep vp
    have a1 := sameFrom sym old hu hv uv vq
    have b1 := sameFrom sym old hv hu (fun h => uv (flipR sym h)) up
    exact fg (f1.symm.trans (a1.symm.trans ((sym u v).trans (b1.trans g1))))
private theorem noThree (sym : ∀ u v, E u v=E v u) (s : Finset α)
    (tri : ∀ a∈s, ∀ b∈s, ∀ d∈s, E a b=E a d ∨ E a b=E b d ∨ E a d=E b d)
    (size : 2≤s.card) {c f g : β} (cf : c≠f) (cg : c≠g) (fg : f≠g) :
    ¬ (Spans E s c ∧ Spans E s f ∧ Spans E s g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at size
  | @insert x s hx ih =>
    rintro ⟨sc,sf,sg⟩
    by_cases two : 2≤s.card
    · have sub : s⊆insert x s := Finset.subset_insert _ _
      have old := fun u (hu:u∈s) v (hv:v∈s) z (hz:z∈s) => tri u (sub hu) v (sub hv) z (sub hz)
      have h := ih old two
      by_cases a : Spans E s c
      · by_cases b : Spans E s f
        · exact cannotAdd sym hx tri cg.symm fg.symm cf (fun e => h ⟨a,b,e⟩) sg sc sf
        · exact cannotAdd sym hx tri cf.symm fg cg b sf sc sg
      · exact cannotAdd sym hx tri cf cg fg a sc sf sg
    · rw [Finset.card_insert_of_notMem hx] at size
      obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp (show s.card=1 by omega)
      have diff : x≠v := by simpa using hx
      have only (b : β) (span : Spans E (insert x {v}) b) : E x v=b := by
        obtain ⟨i,hi,j,hj,notx,edge⟩ := span {x} (by simp) (by simp)
          ⟨v,by simp,by simpa using Ne.symm diff⟩
        simp only [Finset.mem_singleton] at hi notx
        simp only [Finset.mem_insert,Finset.mem_singleton] at hj
        simpa [hi,hj.resolve_left notx] using edge
      exact cf ((only c sc).symm.trans (only f sf))
def Two (E : α → α → β) (s : Finset α) :=
  ∃ a b : β, ∀ i∈s, ∀ j∈s, i≠j → E i j=a ∨ E i j=b
def Block (E : α → α → β) (s A : Finset α) :=
  A⊆s ∧ 2≤A.card ∧ (∃ z∈s, z∉A) ∧ ∀ z∈s, z∉A → ∀ p∈A, ∀ q∈A, E z p=E z q
theorem twoOrBlock [Nonempty β] (sym : ∀ u v, E u v=E v u) (s : Finset α)
    (tri : ∀ a∈s, ∀ b∈s, ∀ d∈s, E a b=E a d ∨ E a b=E b d ∨ E a d=E b d)
    (size : 2≤s.card) : Two E s ∨ ∃ A, Block E s A := by
  classical
  by_cases few : Two E s
  · exact Or.inl few
  right
  let c0 : β := Classical.choice inferInstance
  have another (a b : β) : ∃ i∈s, ∃ j∈s, i≠j ∧ E i j≠a ∧ E i j≠b := by
    by_contra! no
    exact few ⟨a,b,fun i hi j hj ne => or_iff_not_imp_left.mpr (no i hi j hj ne)⟩
  obtain ⟨a,ha,b,hb,ab,_,_⟩ := another c0 c0
  let c := E a b
  obtain ⟨u,hu,v,hv,uv,fc,_⟩ := another c c
  let f := E u v
  obtain ⟨i,hi,j,hj,ij,gc,gf⟩ := another c f
  let g := E i j
  have lost := noThree sym s tri size (Ne.symm fc) (Ne.symm gc) (Ne.symm gf)
  have build (p q : α) (hp:p∈s) (hq:q∈s) (pq:p≠q) (bad : ¬Spans E s (E p q)) : ∃ A, Block E s A := by
    let A := s.filter (R E s (E p q) p)
    have pa : p∈A := Finset.mem_filter.mpr ⟨hp,.refl⟩
    have qa : q∈A := Finset.mem_filter.mpr ⟨hq,.single ⟨hp,hq,rfl⟩⟩
    have more : 2≤A.card := by
      have h := Finset.card_le_card (show {p,q}⊆A by intro z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at hz; rcases hz with rfl|rfl <;> assumption)
      simpa [pq] using h
    obtain ⟨m,hm,n,hn,un⟩ := notSpan bad
    have someOutside : ∃ z∈s, z∉A := by
      by_contra! all
      exact un ((flipR sym (Finset.mem_filter.mp (all m hm)).2).trans (Finset.mem_filter.mp (all n hn)).2)
    refine ⟨A,Finset.filter_subset ..,more,someOutside,?_⟩
    intro z hz away t ht w hw
    obtain ⟨ht,pt⟩ := Finset.mem_filter.mp ht
    obtain ⟨hw,pw⟩ := Finset.mem_filter.mp hw
    have far : ¬R E s (E p q) z t := fun h => away (Finset.mem_filter.mpr ⟨hz,pt.trans (flipR sym h)⟩)
    exact sameFrom sym tri hz ht far ((flipR sym pt).trans pw)
  by_cases sc : Spans E s c
  · by_cases sf : Spans E s f
    · exact build i j hi hj ij (fun sg => lost ⟨sc,sf,sg⟩)
    · exact build u v hu hv uv sf
  · exact build a b ha hb ab sc
end DistanceColoring
namespace PlaneSets
open LeapsInBounds.IsoscelesSet
open DistanceColoring
private abbrev P := EuclideanSpace ℝ (Fin 2)
private def D (u v : P) := PlaneMoments.sqD (u 0) (u 1) (v 0) (v 1)
private theorem d_sq (u v : P) : D u v = dist u v ^ 2 := by
  rw [EuclideanSpace.dist_eq]
  simp [D,PlaneMoments.sqD,Fin.sum_univ_two,Real.dist_eq,abs_pow]
  exact (Real.sq_sqrt (by positivity)).symm
private theorem symD (u v : P) : D u v = D v u := by simp [D,PlaneMoments.sqD]; ring
private theorem posD {u v : P} (ne:u≠v) : 0<D u v := by rw [d_sq]; exact sq_pos_of_pos (dist_pos.mpr ne)
private theorem triOf (s : Finset P) (h : IsIsosceles s) (a:P) (ha:a∈s) (b:P) (hb:b∈s) (c:P) (hc:c∈s) :
    D a b=D a c ∨ D a b=D b c ∨ D a c=D b c := by
  by_cases ab:a=b
  · subst b; exact Or.inr (Or.inr rfl)
  by_cases ac:a=c
  · subst c; exact Or.inr (Or.inl (symD ..))
  by_cases bc:b=c
  · subst c; exact Or.inl rfl
  have tr := h a ha b hb c hc ab ac bc
  rw [dist_comm b a,dist_comm c a,dist_comm c b] at tr
  simp only [d_sq]
  rcases tr with e|e|e
  · exact Or.inl (congrArg (·^2) e)
  · exact Or.inr (Or.inl (congrArg (·^2) e))
  · exact Or.inr (Or.inr (congrArg (·^2) e))
private def U (a b z : P) := (b 0-a 0)*z 0 + (b 1-a 1)*z 1
private def V (a b z : P) := (a 1-b 1)*z 0 + (b 0-a 0)*z 1
private theorem lagrange (a b z w : P) :
    D a b * D z w = (U a b z-U a b w)^2+(V a b z-V a b w)^2 := by
  simp [D,PlaneMoments.sqD,U,V]
  ring
private theorem parallel (a b z w : P)
    (eq : D z a-D z b = D w a-D w b) : U a b z=U a b w := by
  simp only [D,PlaneMoments.sqD,U] at *
  linarith only [eq]
private theorem onLineInject (a b : P) (diff:a≠b) {z w : P}
    (same : U a b z=U a b w) (coord : V a b z=V a b w) : z=w := by
  by_contra h
  have key := lagrange a b z w
  rw [same,coord] at key
  have positive := mul_pos (posD diff) (posD h)
  nlinarith only [key,positive]
private theorem circleLine (s : Finset P) (a b o : P) (diff:a≠b) (level rad : ℝ)
    (line : ∀ z∈s, U a b z=level) (circle : ∀ z∈s, D z o=rad) : s.card≤2 := by
  classical
  by_cases empty:s=∅
  · simp [empty]
  obtain ⟨w,hw⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  let t := V a b
  have bound (z : P) (hz:z∈s) : t z=t w ∨ t z=2*t o-t w := by
    have p := lagrange a b z o
    have q := lagrange a b w o
    rw [line z hz,circle z hz] at p
    rw [line w hw,circle w hw] at q
    have sq : (t z-t o)^2=(t w-t o)^2 := by dsimp [t]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have inject : Set.InjOn t (s : Set P) := fun z hz w hw eq => onLineInject a b diff ((line z hz).trans (line w hw).symm) eq
  have card := Finset.card_image_of_injOn inject
  have sub : s.image t ⊆ {t w,2*t o-t w} := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    simpa using bound z hz
  have estimate := Finset.card_le_card sub
  have cap : ({t w,2*t o-t w} : Finset ℝ).card≤2 := Finset.card_le_two
  omega
private theorem lineIso (s : Finset P) (iso : IsIsosceles s) (a b : P) (diff:a≠b) (level : ℝ)
    (line : ∀ z∈s, U a b z=level) : s.card≤3 := by
  classical
  let t := V a b
  have inj : Set.InjOn t (s : Set P) := fun z hz w hw eq =>
    onLineInject a b diff ((line z hz).trans (line w hw).symm) eq
  let ordered := s.image t
  have card : ordered.card=s.card := Finset.card_image_of_injOn inj
  have form (u:P) (hu:u∈s) (v:P) (hv:v∈s) : D a b * D u v=(t u-t v)^2 := by
    have eq := lagrange a b u v
    simpa [line u hu,line v hv,t] using eq
  have mid (x y z : ℝ) (hx:x∈ordered) (hy:y∈ordered) (hz:z∈ordered) (xy:x<y) (yz:y<z) : z-y=y-x := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    have eq := triOf s iso p hp q hq u hu
    have w := form p hp q hq
    have v := form p hp u hu
    have k := form q hq u hu
    have absEq {x y : ℝ} (e : x^2=y^2) (nx:x<0) (ny:y<0) : x=y := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h <;> linarith
    rcases eq with h|h|h
    · rw [h] at w
      have e := absEq (w.symm.trans v) (sub_neg.mpr xy) (sub_neg.mpr (xy.trans yz))
      linarith
    · rw [h] at w
      have e := absEq (w.symm.trans k) (sub_neg.mpr xy) (sub_neg.mpr yz)
      linarith
    · rw [h] at v
      have e := absEq (v.symm.trans k) (sub_neg.mpr (xy.trans yz)) (sub_neg.mpr yz)
      linarith
  by_contra! fail
  let f := ordered.orderEmbOfFin (k:=ordered.card) rfl
  let j (i : Fin 4) : Fin ordered.card := ⟨i.val,by have := i.isLt; omega⟩
  have mem (i : Fin 4) : f (j i) ∈ ordered := ordered.orderEmbOfFin_mem rfl _
  have grows {i k : Fin 4} (h : i<k) : f (j i)<f (j k) := f.strictMono h
  have p := grows (show (0:Fin 4)<1 by decide)
  have q := grows (show (1:Fin 4)<2 by decide)
  have r := grows (show (2:Fin 4)<3 by decide)
  have h := mid _ _ _ (mem 0) (mem 1) (mem 2) p q
  have k := mid _ _ _ (mem 0) (mem 1) (mem 3) p (q.trans r)
  linarith
private theorem spherePair (s : Finset P) (a b : P) (ne:a≠b) (r t : ℝ)
    (ha : ∀ z∈s, D z a=r) (hb : ∀ z∈s, D z b=t) : s.card≤2 := by
  classical
  by_cases empty:s=∅
  · simp [empty]
  obtain ⟨w,hw⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  apply circleLine s a b a ne (U a b w) r _ ha
  intro z hz
  exact parallel a b z w (by rw [ha z hz,hb z hz,ha w hw,hb w hw])
private theorem subIso {s t : Finset P} (h:t⊆s) (iso:IsIsosceles s) : IsIsosceles t :=
  fun x hx y hy z hz => iso x (h hx) y (h hy) z (h hz)
-- An unused nonpositive distance can be replaced by any positive number.
private noncomputable def fixDist (v : ℝ) := if 0<v then v else 1
private theorem fixedPositive (v : ℝ) : 0<fixDist v := by unfold fixDist; split <;> positivity
private theorem fixedPair (s : Finset P) (few : Two D s) : ∃ a b : ℝ, 0<a ∧ 0<b ∧
    ∀ i j : s, i≠j → D i j=a ∨ D i j=b := by
  obtain ⟨a,b,k⟩ := few
  refine ⟨fixDist a,fixDist b,fixedPositive _,fixedPositive _,?_⟩
  intro i j diff
  have ne : (i:P)≠j := fun h => diff (Subtype.ext h)
  have pos := posD ne
  rcases k i i.property j j.property ne with h|h
  · exact Or.inl (by rw [←h]; simp [fixDist,pos])
  · exact Or.inr (by rw [←h]; simp [fixDist,pos])
private theorem planeFew (s : Finset P) (few : Two D s) : s.card≤6 := by
  classical
  obtain ⟨a,b,ha,hb,pair⟩ := fixedPair s few
  simpa using PlaneMoments.twoDistances (fun i : s => i.val 0) (fun i : s => i.val 1) a b ha hb pair
private theorem circleFew (s : Finset P) (o : P) (r : ℝ) (onC : ∀ z∈s, D z o=r)
    (few : Two D s) : s.card≤5 := by
  classical
  obtain ⟨a,b,ha,hb,pair⟩ := fixedPair s few
  let X (i : s) := i.val 0-o 0
  let Y (i : s) := i.val 1-o 1
  have onShift (i : s) : (X i)^2+(Y i)^2=r := onC i i.property
  have same (i j : s) : PlaneMoments.sqD (X i) (Y i) (X j) (Y j)=D i j := by
    simp [PlaneMoments.sqD,X,Y,D]
  simpa using PlaneMoments.circleTwoDistances X Y a b r ha hb onShift (fun i j h => by rw [same]; exact pair i j h)
private theorem common {s A : Finset P} (block : Block D s A) {p u : P} (hp:p∈A) (hu:u∈s) (outside:u∉A)
    : ∀ z∈A, D z u=D p u := fun z hz => (symD z u).trans ((block.2.2.2 u hu outside z hz p hp).trans (symD u p))
private theorem exteriorLine {s A : Finset P} (block : Block D s A) {p q w : P}
    (hp:p∈A) (hq:q∈A) (hw:w∈s\A) : ∀ z∈s\A, U p q z=U p q w := by
  intro z hz
  obtain ⟨zs,za⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨ws,wa⟩ := Finset.mem_sdiff.mp hw
  have h := block.2.2.2
  exact parallel p q z w (by rw [h z zs za p hp q hq,h w ws wa p hp q hq]; simp)
private theorem circleIso (s : Finset P) (iso : IsIsosceles s) (o : P) (r : ℝ)
    (onC : ∀ z∈s, D z o=r) : s.card≤5 := by
  classical
  by_contra! fail
  rcases twoOrBlock symD s (triOf s iso) (by omega) with h|⟨A,block⟩
  · exact (Nat.not_le_of_gt fail) (circleFew s o r onC h)
  obtain ⟨p,hp,q,hq,pq⟩ := Finset.one_lt_card.mp block.2.1
  obtain ⟨w,ws,wa⟩ := block.2.2.1
  have wt : w∈s\A := Finset.mem_sdiff.mpr ⟨ws,wa⟩
  have nz : 0<r := by
    by_cases eq:p=o
    · have ne : q≠o := eq ▸ Ne.symm pq
      exact (onC q (block.1 hq)) ▸ posD ne
    · exact (onC p (block.1 hp)) ▸ posD eq
  have wo : w≠o := by
    rintro rfl
    have bad := onC w ws
    simp [d_sq] at bad
    linarith
  have inside := spherePair A w o wo (D p w) r (common block hp ws wa) (fun z hz => onC z (block.1 hz))
  have outside := circleLine (s\A) p q o pq (U p q w) r (exteriorLine block hp hq wt)
    (fun z hz => onC z (Finset.mem_sdiff.mp hz).1)
  have n := Finset.card_sdiff_add_card_eq_card block.1
  omega
theorem bound : LeapsInBounds.IsoscelesSet.UpperBound 2 6 := by
  classical
  intro s iso
  by_contra! fail
  rcases twoOrBlock symD s (triOf s iso) (by omega) with h|⟨A,block⟩
  · exact (Nat.not_le_of_gt fail) (planeFew s h)
  obtain ⟨p,hp,q,hq,pq⟩ := Finset.one_lt_card.mp block.2.1
  obtain ⟨w,ws,wa⟩ := block.2.2.1
  have wt : w∈s\A := Finset.mem_sdiff.mpr ⟨ws,wa⟩
  have n := Finset.card_sdiff_add_card_eq_card block.1
  by_cases two : 1<(s\A).card
  · obtain ⟨u,hu,v,hv,uv⟩ := Finset.one_lt_card.mp two
    obtain ⟨us,ua⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨vs,va⟩ := Finset.mem_sdiff.mp hv
    have inside := spherePair A u v uv (D p u) (D p v) (common block hp us ua) (common block hp vs va)
    have outside := lineIso (s\A) (subIso Finset.sdiff_subset iso) p q pq (U p q w)
      (exteriorLine block hp hq wt)
    omega
  · have inside := circleIso A (subIso block.1 iso) w (D p w) (common block hp ws wa)
    omega
end PlaneSets
theorem Bounds.isosceles_2 : Bounds.isosceles_2.Statement := PlaneSets.bound
