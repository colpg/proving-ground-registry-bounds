import Bounds.Statements
namespace Dx178Close
open LeapsInBounds.VanDerWaerden Bounds.Dx178
private def pos (j : Fin 4) (i : Nat) := if j.val≥2 then 7-i else i
private def flipped (j : Fin 4) := decide (j.val%2=1)
private def act (w : BitVec 8) (j : Fin 4) : BitVec 8 :=
  pack8 (fun i => w.getLsbD (pos j i) != flipped j)
private def easy (w : BitVec 8) : Bool :=
  (List.range 4).any fun a => (List.range 5).all fun j => w.getLsbD (a+j) == w.getLsbD a
private def recognized (w : BitVec 8) := easy w || [group0,group1,group2,group3,group4,group5].any (·.contains w.toNat)
set_option maxRecDepth 10000 in
private theorem table : ∀ w : BitVec 8, ∃ j : Fin 4, recognized (act w j)=true := by decide +kernel
private theorem packbit (s : Nat → Bool) {i : Nat} (h : i<8) : (pack8 s).getLsbD i=s i := by
  unfold pack8
  rw [BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa using h)]
  simp
private def invert (c : Nat → Fin 2) (i : Nat) : Fin 2 := if c i=0 then 1 else 0
private def reverse (c : Nat → Fin 2) (i : Nat) := c (177-i)
private def changed (c : Nat → Fin 2) (j : Fin 4) :=
  let f := if j.val≥2 then reverse c else c
  if flipped j then invert f else f
private theorem invertAP (c : Nat → Fin 2) (h : HasMonoAP 2 5 178 (invert c)) : HasMonoAP 2 5 178 c := by
  obtain ⟨a,d,p,e,all⟩:=h
  refine ⟨a,d,p,e,fun j hj => ?_⟩
  exact (by decide : ∀ x y : Fin 2, (if x=0 then (1:Fin 2) else 0)=(if y=0 then 1 else 0) → x=y) _ _ (all j hj)
private theorem reverseAP (c : Nat → Fin 2) (h : HasMonoAP 2 5 178 (reverse c)) : HasMonoAP 2 5 178 c := by
  obtain ⟨a,d,p,e,all⟩:=h
  change a+4*d<178 at e
  refine ⟨177-(a+4*d),d,p,by change 177-(a+4*d)+4*d<178; omega,?_⟩
  intro j hj
  have q:=all (4-j) (by omega)
  have t:=all 4 (by decide)
  change c (177-(a+(4-j)*d))=c (177-a) at q
  change c (177-(a+4*d))=c (177-a) at t
  have m : (4-j)*d+j*d=4*d := by rw [← Nat.add_mul]; congr 1; omega
  rw [show 177-(a+4*d)+j*d = 177-(a+(4-j)*d) by omega]
  exact q.trans t.symm
private theorem pullAP (c : Nat → Fin 2) (j : Fin 4) (h : HasMonoAP 2 5 178 (changed c j)) :
    HasMonoAP 2 5 178 c := by
  unfold changed at h
  dsimp only at h
  by_cases r : j.val≥2 <;> by_cases s : flipped j=true <;> simp [r,s] at h
  · exact reverseAP _ (invertAP _ h)
  · exact reverseAP _ h
  · exact invertAP _ h
  · exact h
private theorem changedbit (c : Nat → Fin 2) (j : Fin 4) : window (changed c j)=act (window c) j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hp : pos j i<8 := by unfold pos; split <;> omega
  unfold window act
  rw [packbit _ hi,packbit _ hi,packbit _ hp]
  have coord : 177-(85+i)=85+(7-i) := by omega
  by_cases r : j.val≥2 <;> by_cases s : flipped j=true <;> simp [changed,pos,r,s,invert,reverse,coord]
  all_goals exact (by decide : ∀ a : Fin 2, decide (a=0) = !decide (a=1)) _
private theorem already (c : Nat → Fin 2) (ok : easy (window c)=true) : HasMonoAP 2 5 178 c := by
  obtain ⟨a,ha,h⟩:=List.any_eq_true.mp ok
  have ha' := List.mem_range.mp ha
  refine ⟨85+a,1,by decide,by change 85+a+4*1<178; omega,?_⟩
  intro j hj
  have eq:=List.all_eq_true.mp h j (List.mem_range.mpr hj)
  change ((window c).getLsbD (a+j) == (window c).getLsbD a)=true at eq
  have e:=beq_iff_eq.mp eq
  unfold window at e
  rw [packbit _ (by omega),packbit _ (by omega)] at e
  have f := (by decide : ∀ x y : Fin 2, decide (x=1)=decide (y=1) → x=y) _ _ e
  simpa [Nat.add_assoc] using f
end Dx178Close
open Dx178Close Bounds.Dx178 LeapsInBounds.VanDerWaerden in
theorem Bounds.vdw25_by_orbits (h0 : Bounds.vdw25_b0.Statement) (h1 : Bounds.vdw25_b1.Statement)
    (h2 : Bounds.vdw25_b2.Statement) (h3 : Bounds.vdw25_b3.Statement)
    (h4 : Bounds.vdw25_b4.Statement) (h5 : Bounds.vdw25_b5.Statement) : Bounds.vdw_2_5.Statement := by
  intro c
  obtain ⟨j,h⟩:=table (window c)
  rw [← changedbit] at h
  let g:=changed c j
  apply pullAP c j
  change recognized (window g)=true at h
  rcases Bool.or_eq_true_iff.mp h with easy|group
  · exact already _ easy
  · obtain ⟨l,hl,hg⟩:=List.any_eq_true.mp group
    have mem : (window g).toNat ∈ l := by simpa using hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact h0 _ mem | exact h1 _ mem | exact h2 _ mem | exact h3 _ mem | exact h4 _ mem | exact h5 _ mem
