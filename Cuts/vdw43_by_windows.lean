import Bounds.Statements
import Mathlib.Tactic.Ring
open LeapsInBounds.VanDerWaerden Bounds.Vdw43
namespace DxVdw43

private def pack (f : Nat → Bool) : BitVec 76 :=
  (BitVec.ofBoolListLE ((List.range 76).map f)).cast (by simp)
private theorem packed (f : Nat → Bool) {i : Nat} (h : i<76) :
    (pack f).getLsbD i = f i := by
  unfold pack
  rw [BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa using h)]
  simp

private def low (v : Fin 4) := decide (v=1 ∨ v=3)
private def high (v : Fin 4) := decide (v=2 ∨ v=3)
private theorem encode (f : Nat → Fin 4) {i : Nat} (h : i<76) :
    atPos (pack (fun j => low (f j))) (pack (fun j => high (f j))) i = f i := by
  rw [atPos,packed _ h,packed _ h]
  exact (by decide : ∀ v : Fin 4, (if high v then (if low v then (3:Fin 4) else 2) else
    (if low v then 1 else 0))=v) (f i)

private theorem win {k : Nat} {p : Nat → Nat → Bool}
    (h : ∀ a d, 0<d → a+(k-1)*d<76 → p a d=true) : windows k p=true := by
  apply List.all_eq_true.mpr
  intro z _
  apply List.all_eq_true.mpr
  intro a ha
  exact h a (z+1) (by omega) (by have := List.mem_range.mp ha; omega)

/-- Pull a smaller, already-proved Van der Waerden theorem up an arithmetic
progression. Recoloring only needs to be injective on the colors present
inside that particular window. -/
private theorem pull {r k : Nat} (bound : UpperBound r 3 k) (f : Nat → Fin 4)
    (no : ¬ HasMonoAP 4 3 76 f) {a d : Nat} (hd : 0<d) (endp : a+(k-1)*d<76)
    (shrink : Fin 4 → Fin r)
    (inj : ∀ i<k, ∀ j<k, shrink (f (a+i*d))=shrink (f (a+j*d)) → f (a+i*d)=f (a+j*d)) : False := by
  obtain ⟨s,t,ht,hs,mono⟩ := bound (fun i => shrink (f (a+i*d)))
  change s+2*t<k at hs
  apply no
  refine ⟨a+s*d,t*d,Nat.mul_pos ht hd,?_,?_⟩
  · change a+s*d+2*(t*d)<76
    rw [show a+s*d+2*(t*d)=a+(s+2*t)*d by ring]
    have := Nat.mul_le_mul_right d (show s+2*t≤k-1 by omega)
    omega
  · intro j hj
    rw [show a+s*d+j*(t*d)=a+(s+j*t)*d by ring]
    apply inj _ (by have := Nat.mul_le_mul_right t (show j≤2 by omega); omega) _ (by omega)
    exact mono j hj

private theorem nine (bound : UpperBound 2 3 9) (f : Nat → Fin 4)
    (no : ¬ HasMonoAP 4 3 76 f) {a d : Nat} (hd : 0<d) (endp : a+8*d<76) (u v : Fin 4) :
    ∃ j<9, f (a+j*d) ≠ u ∧ f (a+j*d) ≠ v := by
  by_contra noOther
  have hv (j : Nat) (hj : j<9) : f (a+j*d)=u ∨ f (a+j*d)=v := by
    by_contra! bad
    exact noOther ⟨j,hj,bad⟩
  apply pull bound f no hd endp (fun x => if x=u then 0 else 1)
  intro i hi j hj eq
  by_cases h : f (a+i*d)=u <;> by_cases h' : f (a+j*d)=u
  · exact h.trans h'.symm
  · simp [h,h'] at eq
  · simp [h,h'] at eq
  · exact ((hv i hi).resolve_left h).trans ((hv j hj).resolve_left h').symm

private def skip (u x : Fin 4) : Fin 3 :=
  ⟨if x.val<u.val then min x.val 2 else x.val-1, by split <;> omega⟩
private theorem twentyseven (bound : UpperBound 3 3 27) (f : Nat → Fin 4)
    (no : ¬ HasMonoAP 4 3 76 f) {a d : Nat} (hd : 0<d) (endp : a+26*d<76) (u : Fin 4) :
    ∃ j<27, f (a+j*d)=u := by
  by_contra absent
  apply pull bound f no hd endp (skip u)
  intro i hi j hj eq
  apply (by decide : ∀ u x y : Fin 4, x≠u → y≠u → skip u x=skip u y → x=y) u _ _
  · exact fun h => absent ⟨i,hi,h⟩
  · exact fun h => absent ⟨j,hj,h⟩
  · exact eq

private def mapping (a b c d i : Fin 4) : Fin 4 :=
  if i=0 then a else if i=1 then b else if i=2 then c else d
private def pats (y z : Fin 4) : Prop := (y=0 ∧ z=1) ∨ (y=1 ∧ (z=0 ∨ z=1 ∨ z=2))
private instance (y z : Fin 4) : Decidable (pats y z) := by unfold pats; infer_instance
private theorem rename4 : ∀ x y z : Fin 4, ¬(x=y ∧ y=z) →
    ∃ a b c d : Fin 4, let e := mapping a b c d
      (∀ i j : Fin 4, e i=e j → i=j) ∧ e x=0 ∧ pats (e y) (e z) := by decide +kernel

private theorem found (f : Nat → Fin 4) {a d : Nat} (hd : 0<d) (endp : a+2*d<76)
    (h : f a=f (a+d) ∧ f a=f (a+2*d)) : HasMonoAP 4 3 76 f := by
  refine ⟨a,d,hd,endp,?_⟩
  intro j hj
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
  · simp
  · simpa using h.1.symm
  · exact h.2.symm

theorem reduction (two : Bounds.vdw_2_3.Statement) (three : Bounds.vdw_3_3.Statement)
    (p001 : Bounds.vdw43_001.Statement) (p010 : Bounds.vdw43_010.Statement)
    (p011 : Bounds.vdw43_011.Statement) (p012 : Bounds.vdw43_012.Statement) : Bounds.vdw_4_3.Statement := by
  intro f
  by_contra no
  have bad : ¬(f 0=f 1 ∧ f 1=f 2) := fun h => no (found f (a:=0) (d:=1) (by decide) (by decide) ⟨h.1,h.1.trans h.2⟩)
  obtain ⟨a,b,c,d,inj,zero,pat⟩ := rename4 _ _ _ bad
  let g := fun j => mapping a b c d (f j)
  have ng : ¬ HasMonoAP 4 3 76 g := by
    rintro ⟨s,t,pos,ed,mono⟩
    exact no ⟨s,t,pos,ed,fun j hj => inj _ _ (mono j hj)⟩
  let l := pack (fun j => low (g j))
  let h := pack (fun j => high (g j))
  have e {i : Nat} (hi : i<76) : atPos l h i = g i := encode _ hi
  have ok : candidate l h=true := by
    unfold candidate
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply Bool.and_eq_true_iff.mpr
      constructor
      · apply win
        intro s t pos ed
        simp only [Nat.reduceSub] at ed
        apply decide_eq_true
        rw [e (by omega),e (by omega),e ed]
        by_contra! eq
        exact ng (found g pos ed eq)
      · apply win
        intro s t pos ed
        apply List.all_eq_true.mpr
        intro u _
        apply List.all_eq_true.mpr
        intro v _
        obtain ⟨j,hj,hu,hv⟩ := nine two g ng pos ed u v
        apply List.any_eq_true.mpr
        refine ⟨j,List.mem_range.mpr hj,?_⟩
        have lim := Nat.mul_le_mul_right t (show j≤8 by omega)
        rw [e (by change s+8*t<76 at ed; omega)]
        exact decide_eq_true ⟨hu,hv⟩
    · apply win
      intro s t pos ed
      apply List.all_eq_true.mpr
      intro u _
      obtain ⟨j,hj,hu⟩ := twentyseven three g ng pos ed u
      apply List.any_eq_true.mpr
      refine ⟨j,List.mem_range.mpr hj,?_⟩
      have lim := Nat.mul_le_mul_right t (show j≤26 by omega)
      rw [e (by change s+26*t<76 at ed; omega)]
      exact decide_eq_true hu
  have gz : atPos l h 0=0 := (e (by decide)).trans zero
  change pats (g 1) (g 2) at pat
  rcases pat with ⟨x,y⟩ | ⟨x,y|y|y⟩
  all_goals first
    | exact Bool.noConfusion (ok.symm.trans (p001 l h gz ((e (by decide)).trans x) ((e (by decide)).trans y)))
    | exact Bool.noConfusion (ok.symm.trans (p010 l h gz ((e (by decide)).trans x) ((e (by decide)).trans y)))
    | exact Bool.noConfusion (ok.symm.trans (p011 l h gz ((e (by decide)).trans x) ((e (by decide)).trans y)))
    | exact Bool.noConfusion (ok.symm.trans (p012 l h gz ((e (by decide)).trans x) ((e (by decide)).trans y)))
end DxVdw43

namespace DxBoundary
private def col (i : Nat) : Fin 4 := ([0,0,3,1,1,2,2,0,2,0,0,1,0,2,3,3,0,2,3,2,3,1,2,2,3,1,0,1,1,3,1,3,3,0,0,2,1,0,0,3,1,1,2,2,0,2,0,0,1,0,2,3,3,0,2,3,2,3,1,2,2,3,1,0,1,1,3,1,3,3,0,0,2,1,1] : List (Fin 4)).getD i 0
set_option maxRecDepth 10000 in
private theorem checked : ∀ a : Fin 75, ∀ d : Fin 38, 0<d.val → a.val+2*d.val<75 →
    col a.val ≠ col (a.val+d.val) ∨ col a.val ≠ col (a.val+2*d.val) := by decide +kernel
theorem sharp_control : LowerBound 4 3 76 := by
  refine ⟨col,?_⟩
  rintro ⟨a,d,pos,ed,h⟩
  change a+2*d<75 at ed
  have h1 : col (a+d)=col a := by simpa using h 1 (by decide)
  have h2 : col (a+2*d)=col a := h 2 (by decide)
  rcases checked ⟨a,by omega⟩ ⟨d,by omega⟩ pos ed with n|n
  · exact n h1.symm
  · exact n h2.symm
end DxBoundary

theorem Bounds.vdw43_by_windows : Bounds.vdw_2_3.Statement → Bounds.vdw_3_3.Statement →
    Bounds.vdw43_001.Statement → Bounds.vdw43_010.Statement → Bounds.vdw43_011.Statement →
    Bounds.vdw43_012.Statement → Bounds.vdw_4_3.Statement := DxVdw43.reduction
