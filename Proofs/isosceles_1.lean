import Bounds.Statements
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

open LeapsInBounds.IsoscelesSet
private abbrev Point := EuclideanSpace ℝ (Fin 1)
private def coord (x : Point) : ℝ := x 0
private theorem injectCoord : Function.Injective coord := by
  intro x y h
  ext k
  simpa only [coord,Subsingleton.elim k 0] using h
private theorem distance (x y : Point) : dist x y = |coord x-coord y| := by
  simp [EuclideanSpace.dist_eq,Real.dist_eq,coord,Real.sqrt_sq_eq_abs]
theorem Bounds.isosceles_1 : Bounds.isosceles_1.Statement := by
  classical
  intro s hs
  let t := s.image coord
  have cardinal : t.card=s.card := Finset.card_image_of_injective _ injectCoord
  have mid (a b c : ℝ) (ha : a∈t) (hb : b∈t) (hc : c∈t) (ab : a<b) (bc : b<c) : b-a=c-b := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hc
    have neq (u v : Point) (h : coord u<coord v) : u≠v := fun e => h.ne (congrArg _ e)
    have v := hs x hx y hy z hz (neq _ _ ab) (neq _ _ (ab.trans bc)) (neq _ _ bc)
    simp only [distance] at v
    rw [abs_of_neg (sub_neg.mpr ab),abs_of_neg (sub_neg.mpr (ab.trans bc)),
      abs_of_pos (sub_pos.mpr ab), abs_of_neg (sub_neg.mpr bc),
      abs_of_pos (sub_pos.mpr (ab.trans bc)),abs_of_pos (sub_pos.mpr bc)] at v
    rcases v with h | h | h <;> linarith
  by_contra fail
  let f := t.orderEmbOfFin (k:=t.card) rfl
  let j (i : Fin 4) : Fin t.card := ⟨i.val,by have := i.isLt; omega⟩
  have mem (i : Fin 4) : f (j i) ∈ t := t.orderEmbOfFin_mem rfl _
  have grows {i k : Fin 4} (h : i<k) : f (j i) < f (j k) := f.strictMono h
  have ab := grows (show (0 : Fin 4) < 1 by decide)
  have bc := grows (show (1 : Fin 4) < 2 by decide)
  have cd := grows (show (2 : Fin 4) < 3 by decide)
  have h := mid _ _ _ (mem 0) (mem 1) (mem 2) ab bc
  have k := mid _ _ _ (mem 0) (mem 1) (mem 3) ab (bc.trans cd)
  linarith
