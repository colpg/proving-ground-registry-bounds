import Bounds.Statements
import Mathlib
-- Copyright (c) 2026 Uku Raudvere. Apache-2.0.
-- Adapted from urdvr/superperm-coeff2, revision 12acadf0069dd4098a6cacec2dff21b6c8096a18.
-- https://github.com/urdvr/superperm-coeff2
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Coeff2
open List
def IsPermWord (n : ℕ) (w : List ℕ) : Prop :=
  w.Nodup ∧ w.toFinset = Finset.Icc 1 n
noncomputable def wt (n : ℕ) (u v : List ℕ) : ℕ :=
  sInf {d | 1 ≤ d ∧ d ≤ n ∧ u.drop d = v.take (n - d)}
noncomputable def overlapWord (n : ℕ) (u v : List ℕ) : List ℕ :=
  u ++ v.drop (n - wt n u v)
def Improper (n : ℕ) (u v : List ℕ) : Prop :=
  ∃ h, 1 ≤ h ∧ h < wt n u v ∧ IsPermWord n (((overlapWord n u v).drop h).take n)
def ProperStep (n : ℕ) (u v : List ℕ) : Prop :=
  ¬ Improper n u v
def rho (w : List ℕ) : List ℕ := w.rotate 1
def door (w : List ℕ) : List ℕ := w.drop 2 ++ [w.getD 1 0, w.getD 0 0]
abbrev RotClass : Type := Quotient (List.IsRotated.setoid ℕ)
def rotClass (w : List ℕ) : RotClass := Quotient.mk _ w
abbrev MarkedLoop : Type := ℕ × RotClass
def IsMarkedLoop (n : ℕ) (L : MarkedLoop) : Prop :=
  L.1 ∈ Finset.Icc 1 n ∧
    ∀ w, rotClass w = L.2 → w.Nodup ∧ w.toFinset = Finset.Icc 1 n \ {L.1}
def V (n : ℕ) (L : MarkedLoop) : Set (List ℕ) :=
  {σ | IsPermWord n σ ∧ rotClass (σ.erase L.1) = L.2}
def genLoop (σ : List ℕ) : MarkedLoop :=
  (σ.getLastD 0, rotClass σ.dropLast)
end Coeff2
namespace Coeff2
open List
structure Walk (n : ℕ) : Type where
  verts : List (List ℕ)
  ne : verts ≠ []
  isPerm : ∀ w ∈ verts, IsPermWord n w
  chain : verts.IsChain (ProperStep n)
variable {n : ℕ}
namespace Walk
def numVerts (W : Walk n) : ℕ := W.verts.length
def vert (W : Walk n) (t : ℕ) : List ℕ := W.verts.getD t []
noncomputable def wtW (W : Walk n) : ℕ :=
  (List.zipWith (wt n) W.verts W.verts.tail).sum
noncomputable def len (W : Walk n) : ℕ := n + W.wtW
def Covering (W : Walk n) : Prop :=
  ∀ w, IsPermWord n w → w ∈ W.verts
def pre (W : Walk n) (t : ℕ) : Walk n where
  verts := W.verts.take (t + 1)
  ne := by
    obtain ⟨a, l, h⟩ := List.exists_cons_of_ne_nil W.ne
    rw [h, List.take_succ_cons]
    exact List.cons_ne_nil _ _
  isPerm := fun w hw => W.isPerm w (List.take_subset _ _ hw)
  chain := W.chain.take _
end Walk
noncomputable def Lam (n : ℕ) : ℕ :=
  sInf {m | ∃ W : Walk n, W.Covering ∧ W.len = m}
def IsSuperperm (n : ℕ) (w : List ℕ) : Prop :=
  ∀ v, IsPermWord n v → v <:+: w
noncomputable def S (n : ℕ) : ℕ :=
  sInf {m | ∃ w : List ℕ, IsSuperperm n w ∧ w.length = m}
def HPV (n : ℕ) : ℕ :=
  n.factorial + (n - 1).factorial + (n - 2).factorial + n - 3
end Coeff2
namespace Coeff2
open List
variable {n : ℕ}
namespace Walk
noncomputable def activeLoop (W : Walk n) : ℕ → MarkedLoop
  | 0 => genLoop (W.vert 0)
  | t + 1 =>
    if 2 ≤ wt n (W.vert t) (W.vert (t + 1)) then genLoop (W.vert (t + 1))
    else activeLoop W t
def Entered (W : Walk n) (L : MarkedLoop) : Prop :=
  ∃ t < W.numVerts, W.activeLoop t = L
def Completed (W : Walk n) (O : RotClass) : Prop :=
  ∀ w, rotClass w = O → w ∈ W.verts.dropLast
noncomputable def pStat (W : Walk n) : ℕ := {w | w ∈ W.verts}.ncard
noncomputable def cStat (W : Walk n) : ℕ := {O | W.Completed O}.ncard
noncomputable def vStat (W : Walk n) : ℕ := {L | W.Entered L}.ncard
noncomputable def dp (W : Walk n) (i : ℕ) : ℤ :=
  ((W.pre (i + 1)).pStat : ℤ) - (W.pre i).pStat
noncomputable def dc (W : Walk n) (i : ℕ) : ℤ :=
  ((W.pre (i + 1)).cStat : ℤ) - (W.pre i).cStat
noncomputable def dv (W : Walk n) (i : ℕ) : ℤ :=
  ((W.pre (i + 1)).vStat : ℤ) - (W.pre i).vStat
noncomputable def defect (W : Walk n) (i : ℕ) : ℤ :=
  (wt n (W.vert i) (W.vert (i + 1)) : ℤ) - (W.dp i + W.dc i + W.dv i)
end Walk
end Coeff2
namespace Coeff2
open List
variable {n : ℕ}
namespace Walk
noncomputable def IsFirstEntryTime (W : Walk n) (t : ℕ) : Prop :=
  t < W.numVerts ∧ ∀ s < t, W.activeLoop s ≠ W.activeLoop t
end Walk
namespace Walk
end Walk
end Coeff2
namespace Coeff2
open List
variable {n : ℕ}
namespace Walk
end Walk
end Coeff2

namespace Coeff2
open List
theorem IsPermWord.nodup {n : ℕ} {w : List ℕ} (h : IsPermWord n w) : w.Nodup := h.1
theorem IsPermWord.toFinset_eq {n : ℕ} {w : List ℕ} (h : IsPermWord n w) :
    w.toFinset = Finset.Icc 1 n := h.2
theorem IsPermWord.length {n : ℕ} {w : List ℕ} (h : IsPermWord n w) : w.length = n := by
  have h1 := List.toFinset_card_of_nodup h.1
  rw [h.2, Nat.card_Icc] at h1
  omega
theorem IsPermWord.ne_nil {n : ℕ} {w : List ℕ} (h : IsPermWord n w) (hn : 1 ≤ n) :
    w ≠ [] := by
  intro hw
  have hlen := h.length
  rw [hw] at hlen
  simp at hlen
  omega
theorem isPermWord_rotate {n : ℕ} {w : List ℕ} (h : IsPermWord n w) (k : ℕ) :
    IsPermWord n (w.rotate k) := by
  refine ⟨(List.rotate_perm w k).nodup_iff.mpr h.1, ?_⟩
  rw [List.toFinset_eq_of_perm _ _ (List.rotate_perm w k), h.2]
theorem isPermWord_of_isRotated {n : ℕ} {w w' : List ℕ} (h : IsPermWord n w)
    (hr : w ~r w') : IsPermWord n w' := by
  obtain ⟨k, rfl⟩ := hr
  exact isPermWord_rotate h k
theorem erase_getLastD {w : List ℕ} (hw : w.Nodup) :
    w.erase (w.getLastD 0) = w.dropLast := by
  rcases List.eq_nil_or_concat w with rfl | ⟨l, a, rfl⟩
  · rfl
  · rw [List.concat_eq_append] at hw ⊢
    have hal : a ∉ l := by
      rw [List.nodup_append] at hw
      intro ha
      exact hw.2.2 a ha a (List.mem_singleton_self a) rfl
    rw [List.getLastD_concat, List.erase_append_right _ hal, List.erase_cons_head,
      List.append_nil, List.dropLast_concat]
theorem wt_spec {n : ℕ} {u v : List ℕ} (hn : 1 ≤ n) (hu : u.length ≤ n) :
    1 ≤ wt n u v ∧ wt n u v ≤ n ∧
      u.drop (wt n u v) = v.take (n - wt n u v) :=
  Nat.sInf_mem (⟨n, hn, le_refl n, by simp [List.drop_eq_nil_of_le hu]⟩ :
    {d | 1 ≤ d ∧ d ≤ n ∧ u.drop d = v.take (n - d)}.Nonempty)
theorem wt_le {n : ℕ} {u v : List ℕ} {d : ℕ} (h1 : 1 ≤ d) (h2 : d ≤ n)
    (h3 : u.drop d = v.take (n - d)) : wt n u v ≤ d :=
  Nat.sInf_le ⟨h1, h2, h3⟩
theorem eq_rho_of_wt_one {n : ℕ} {u v : List ℕ} (hn : 1 ≤ n) (hu : IsPermWord n u)
    (hv : IsPermWord n v) (h : wt n u v = 1) : v = rho u := by
  have hspec := (wt_spec hn (le_of_eq hu.length) (v := v)).2.2
  rw [h] at hspec
  have hvlen := hv.length
  have hulen := hu.length
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil (hu.ne_nil hn)
  have hdrop : (a :: t).drop 1 = t := rfl
  rw [hdrop] at hspec
  obtain ⟨z, hz⟩ : ∃ z, v.drop (n - 1) = [z] := by
    apply List.length_eq_one_iff.mp
    rw [List.length_drop]
    omega
  have hveq : v = t ++ [z] := by
    conv_lhs => rw [← List.take_append_drop (n - 1) v]
    rw [hz, ← hspec]
  have htlen : t.length = n - 1 := by
    have := hulen
    simp only [List.length_cons] at this
    omega
  have hza : z = a := by
    have hzIcc : z ∈ Finset.Icc 1 n := by
      rw [← hv.toFinset_eq]
      rw [hveq]
      simp
    have huIcc : (a :: t).toFinset = Finset.Icc 1 n := hu.toFinset_eq
    rw [List.toFinset_cons] at huIcc
    rw [← huIcc, Finset.mem_insert] at hzIcc
    rcases hzIcc with h1 | h1
    · exact h1
    · exfalso
      have hvnd := hv.nodup
      rw [hveq] at hvnd
      rw [List.nodup_append] at hvnd
      rw [List.mem_toFinset] at h1
      exact hvnd.2.2 z h1 z (List.mem_singleton_self z) rfl
  rw [hveq, hza]
  show t ++ [a] = (a :: t).rotate 1
  simp
theorem rotClass_eq_iff {w w' : List ℕ} : rotClass w = rotClass w' ↔ w ~r w' := by
  constructor
  · intro h
    exact Quotient.exact h
  · intro h
    exact Quotient.sound h
theorem V_closed_rotate {n : ℕ} (L : MarkedLoop) {σ : List ℕ} (hσ : σ ∈ V n L)
    (k : ℕ) : σ.rotate k ∈ V n L := by
  induction k with
  | zero => simpa using hσ
  | succ k ih =>
    obtain ⟨hperm, hcls⟩ := ih
    refine ⟨isPermWord_rotate (n := n) hσ.1 (k + 1), ?_⟩
    rw [← hcls]
    apply Quotient.sound
    have hrot : σ.rotate (k + 1) = (σ.rotate k).rotate 1 := by
      rw [List.rotate_rotate]
    rw [hrot]
    generalize σ.rotate k = y at hperm
    rcases y with _ | ⟨a, t⟩
    · simp
    · have hy : (a :: t).rotate 1 = t ++ [a] := by simp
      rw [hy]
      by_cases hα : L.1 = a
      · subst hα
        have hat : L.1 ∉ t := (List.nodup_cons.mp hperm.1).1
        rw [List.erase_append_right _ hat, List.erase_cons_head, List.append_nil,
          List.erase_cons_head]
      · by_cases hmem : L.1 ∈ t
        · rw [List.erase_append_left _ hmem,
            List.erase_cons_tail (by simpa using Ne.symm hα)]
          exact List.IsRotated.symm
            (⟨1, by simp⟩ : (a :: t.erase L.1) ~r (t.erase L.1 ++ [a]))
        · have h1 : (t ++ [a]).erase L.1 = t ++ [a] := by
            apply List.erase_of_not_mem
            simp only [List.mem_append, List.mem_singleton]
            rintro (h | h)
            · exact hmem h
            · exact hα h
          have h2 : (a :: t).erase L.1 = a :: t := by
            apply List.erase_of_not_mem
            simp only [List.mem_cons]
            rintro (h | h)
            · exact hα h
            · exact hmem h
          rw [h1, h2]
          exact List.IsRotated.symm (⟨1, by simp⟩ : (a :: t) ~r (t ++ [a]))
def refList (n : ℕ) : List ℕ := (Finset.Icc 1 n).sort (· ≤ ·)
theorem refList_nodup (n : ℕ) : (refList n).Nodup := (Finset.Icc 1 n).sort_nodup _
theorem refList_toFinset (n : ℕ) : (refList n).toFinset = Finset.Icc 1 n :=
  (Finset.Icc 1 n).sort_toFinset _
theorem refList_length (n : ℕ) : (refList n).length = n := by
  rw [refList, Finset.length_sort, Nat.card_Icc]
  omega
theorem isPermWord_iff_perm_refList {n : ℕ} {w : List ℕ} :
    IsPermWord n w ↔ w ~ refList n := by
  constructor
  · intro h
    exact List.perm_of_nodup_nodup_toFinset_eq h.1 (refList_nodup n)
      (by rw [h.2, refList_toFinset])
  · intro h
    exact ⟨h.nodup_iff.mpr (refList_nodup n),
      by rw [List.toFinset_eq_of_perm _ _ h, refList_toFinset]⟩
theorem ncard_permWords (n : ℕ) : {w | IsPermWord n w}.ncard = n.factorial := by
  have hset : {w | IsPermWord n w} = ↑((refList n).permutations.toFinset) := by
    ext w
    simp only [Set.mem_setOf_eq, Finset.mem_coe, List.mem_toFinset,
      List.mem_permutations]
    exact isPermWord_iff_perm_refList
  rw [hset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (List.nodup_permutations _ (refList_nodup n)),
    List.length_permutations, refList_length]
end Coeff2
namespace Coeff2
open List
theorem Walk.vert_eq_getElem {n : ℕ} (W : Walk n) {t : ℕ} (ht : t < W.numVerts) :
    W.vert t = W.verts[t]'ht :=
  List.getD_eq_getElem _ _ ht
theorem Walk.take_succ_vert {n : ℕ} (W : Walk n) {t : ℕ} (ht : t < W.numVerts) :
    W.verts.take (t + 1) = W.verts.take t ++ [W.vert t] := by
  rw [List.take_succ, List.getElem?_eq_getElem ht, W.vert_eq_getElem ht]
  rfl
theorem Walk.mem_take_vert {n : ℕ} (W : Walk n) {w : List ℕ} {t : ℕ} :
    w ∈ W.verts.take t ↔ ∃ s, s < t ∧ s < W.numVerts ∧ W.vert s = w := by
  constructor
  · intro h
    obtain ⟨i, hi, hiw⟩ := List.getElem_of_mem h
    have hilen : i < min t W.verts.length := by
      rw [← List.length_take]; exact hi
    have hi1 : i < t := lt_of_lt_of_le hilen (min_le_left _ _)
    have hi2 : i < W.numVerts := lt_of_lt_of_le hilen (min_le_right _ _)
    refine ⟨i, hi1, hi2, ?_⟩
    rw [W.vert_eq_getElem hi2, ← hiw, List.getElem_take]
    rfl
  · rintro ⟨s, hst, hsm, rfl⟩
    have hs' : s < (W.verts.take t).length := by
      rw [List.length_take]
      have hsl : s < W.verts.length := hsm
      omega
    have hmem := List.getElem_mem hs'
    have heq : (W.verts.take t)[s]'hs' = W.vert s := by
      rw [List.getElem_take]
      exact (W.vert_eq_getElem hsm).symm
    rwa [heq] at hmem
theorem Walk.completed_pre_iff {n : ℕ} (W : Walk n) {t : ℕ} (ht : t < W.numVerts)
    (O : RotClass) :
    (W.pre t).Completed O ↔ ∀ w, rotClass w = O → w ∈ W.verts.take t := by
  have hdl : ((W.pre t).verts).dropLast = W.verts.take t := by
    show (W.verts.take (t + 1)).dropLast = W.verts.take t
    rw [List.dropLast_eq_take, List.length_take, List.take_take]
    congr 1
    have hlen : t < W.verts.length := ht
    omega
  unfold Walk.Completed
  rw [hdl]
theorem Walk.completed_finite {n : ℕ} (W : Walk n) : {O | W.Completed O}.Finite := by
  apply Set.Finite.subset ((W.verts.dropLast.finite_toSet).image rotClass)
  intro O hO
  obtain ⟨w, hw⟩ := Quotient.exists_rep O
  exact ⟨w, hO w hw, hw⟩
theorem Walk.numVerts_pos {n : ℕ} (W : Walk n) : 0 < W.numVerts :=
  List.length_pos_of_ne_nil W.ne
theorem Walk.pre_vert {n : ℕ} (W : Walk n) {T s : ℕ} (h : s ≤ T) :
    (W.pre T).vert s = W.vert s := by
  show (W.verts.take (T + 1)).getD s [] = W.verts.getD s []
  by_cases hs : s < W.verts.length
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_take]; omega),
      List.getD_eq_getElem _ _ hs, List.getElem_take]
  · rw [List.getD_eq_default _ _ (by rw [List.length_take]; omega),
      List.getD_eq_default _ _ (by omega)]
theorem Walk.pre_numVerts {n : ℕ} (W : Walk n) (T : ℕ) :
    (W.pre T).numVerts = min (T + 1) W.numVerts := by
  show (W.verts.take (T + 1)).length = _
  rw [List.length_take]
  rfl
theorem Walk.activeLoop_pre {n : ℕ} (W : Walk n) (T : ℕ) :
    ∀ t, t ≤ T → (W.pre T).activeLoop t = W.activeLoop t := by
  intro t
  induction t with
  | zero =>
    intro _
    show genLoop ((W.pre T).vert 0) = genLoop (W.vert 0)
    rw [W.pre_vert (Nat.zero_le T)]
  | succ t ih =>
    intro ht
    show (if 2 ≤ wt n ((W.pre T).vert t) ((W.pre T).vert (t + 1)) then
        genLoop ((W.pre T).vert (t + 1)) else (W.pre T).activeLoop t) = _
    rw [W.pre_vert (by omega : t ≤ T), W.pre_vert ht, ih (by omega)]
    rfl
theorem wtsum_concat (f : List ℕ → List ℕ → ℕ) :
    ∀ (l : List (List ℕ)) (x : List ℕ), l ≠ [] →
      (List.zipWith f (l ++ [x]) ((l ++ [x]).tail)).sum
        = (List.zipWith f l l.tail).sum + f (l.getLastD []) x := by
  intro l
  induction l with
  | nil => intro x h; exact absurd rfl h
  | cons a l ih =>
    intro x _
    cases l with
    | nil => simp
    | cons b t =>
      have h2 := ih x (List.cons_ne_nil b t)
      have hgl : (a :: b :: t).getLastD [] = (b :: t).getLastD [] := rfl
      simp only [List.cons_append, List.tail_cons, List.zipWith_cons_cons,
        List.sum_cons, hgl] at h2 ⊢
      omega
theorem Walk.getLastD_take {n : ℕ} (W : Walk n) {i : ℕ} (hi : i < W.numVerts) :
    (W.verts.take (i + 1)).getLastD [] = W.vert i := by
  rw [W.take_succ_vert hi, List.getLastD_concat]
theorem Walk.wtW_pre_zero {n : ℕ} (W : Walk n) : (W.pre 0).wtW = 0 := by
  show (List.zipWith (wt n) (W.verts.take 1) (W.verts.take 1).tail).sum = 0
  rw [W.take_succ_vert W.numVerts_pos, List.take_zero]
  simp
theorem Walk.wtW_pre_succ {n : ℕ} (W : Walk n) {i : ℕ} (hi : i + 1 < W.numVerts) :
    (W.pre (i + 1)).wtW = (W.pre i).wtW + wt n (W.vert i) (W.vert (i + 1)) := by
  show (List.zipWith (wt n) (W.verts.take (i + 2)) (W.verts.take (i + 2)).tail).sum = _
  rw [W.take_succ_vert hi]
  rw [wtsum_concat (wt n) _ _ (by
    have hlen : (W.verts.take (i + 1)).length = i + 1 := by
      rw [List.length_take]
      have h2 : i + 1 < W.verts.length := hi
      omega
    intro h0
    rw [h0] at hlen
    simp at hlen)]
  rw [W.getLastD_take (by omega)]
  rfl
theorem Walk.pre_verts_last {n : ℕ} (W : Walk n) :
    (W.pre (W.numVerts - 1)).verts = W.verts := by
  show W.verts.take (W.numVerts - 1 + 1) = W.verts
  have := W.numVerts_pos
  rw [show W.numVerts - 1 + 1 = W.numVerts from by omega]
  exact List.take_of_length_le (le_refl _)
theorem Walk.pre_zero_verts {n : ℕ} (W : Walk n) : (W.pre 0).verts = [W.vert 0] := by
  show W.verts.take 1 = _
  rw [W.take_succ_vert W.numVerts_pos]
  rfl
theorem Walk.pStat_pre_zero {n : ℕ} (W : Walk n) : (W.pre 0).pStat = 1 := by
  show {w | w ∈ (W.pre 0).verts}.ncard = 1
  rw [W.pre_zero_verts]
  have h : {w | w ∈ [W.vert 0]} = {W.vert 0} := by ext w; simp
  rw [h, Set.ncard_singleton]
theorem Walk.cStat_pre_zero {n : ℕ} (W : Walk n) : (W.pre 0).cStat = 0 := by
  show {O | (W.pre 0).Completed O}.ncard = 0
  have h : {O | (W.pre 0).Completed O} = ∅ := by
    ext O
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro hO
    obtain ⟨w, hw⟩ := Quotient.exists_rep O
    have hmem := hO w hw
    rw [W.pre_zero_verts] at hmem
    simp at hmem
  rw [h, Set.ncard_empty]
theorem Walk.pre_zero_numVerts {n : ℕ} (W : Walk n) : (W.pre 0).numVerts = 1 := by
  show (W.pre 0).verts.length = 1
  rw [W.pre_zero_verts]
  rfl
theorem Walk.vStat_pre_zero {n : ℕ} (W : Walk n) : (W.pre 0).vStat = 1 := by
  show {L | (W.pre 0).Entered L}.ncard = 1
  have h : {L | (W.pre 0).Entered L} = {genLoop (W.vert 0)} := by
    ext L
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, ht, hL⟩
      rw [W.pre_zero_numVerts] at ht
      have ht0 : t = 0 := by omega
      subst ht0
      rw [← hL]
      show genLoop ((W.pre 0).vert 0) = genLoop (W.vert 0)
      rw [W.pre_vert (le_refl 0)]
    · rintro rfl
      refine ⟨0, by rw [W.pre_zero_numVerts]; omega, ?_⟩
      show genLoop ((W.pre 0).vert 0) = genLoop (W.vert 0)
      rw [W.pre_vert (le_refl 0)]
  rw [h, Set.ncard_singleton]
theorem Walk.pStat_pre_last {n : ℕ} (W : Walk n) :
    (W.pre (W.numVerts - 1)).pStat = W.pStat := by
  show {w | w ∈ (W.pre (W.numVerts - 1)).verts}.ncard = _
  rw [W.pre_verts_last]
  rfl
theorem Walk.cStat_pre_last {n : ℕ} (W : Walk n) :
    (W.pre (W.numVerts - 1)).cStat = W.cStat := by
  show {O | (W.pre (W.numVerts - 1)).Completed O}.ncard = _
  have h : ∀ O, (W.pre (W.numVerts - 1)).Completed O ↔ W.Completed O := by
    intro O
    unfold Walk.Completed
    rw [W.pre_verts_last]
  simp only [h]
  rfl
theorem Walk.vStat_pre_last {n : ℕ} (W : Walk n) :
    (W.pre (W.numVerts - 1)).vStat = W.vStat := by
  show {L | (W.pre (W.numVerts - 1)).Entered L}.ncard = _
  have h : ∀ L, (W.pre (W.numVerts - 1)).Entered L ↔ W.Entered L := by
    intro L
    unfold Walk.Entered
    have hnum : (W.pre (W.numVerts - 1)).numVerts = W.numVerts := by
      show (W.pre (W.numVerts - 1)).verts.length = _
      rw [W.pre_verts_last]
      rfl
    rw [hnum]
    constructor
    · rintro ⟨t, ht, hL⟩
      exact ⟨t, ht, by rw [← W.activeLoop_pre (W.numVerts - 1) t (by omega)]; exact hL⟩
    · rintro ⟨t, ht, hL⟩
      exact ⟨t, ht, by rw [W.activeLoop_pre (W.numVerts - 1) t (by omega)]; exact hL⟩
  simp only [h]
  rfl
theorem Walk.wtW_pre_last {n : ℕ} (W : Walk n) :
    (W.pre (W.numVerts - 1)).wtW = W.wtW := by
  show (List.zipWith (wt n) (W.pre (W.numVerts - 1)).verts
      ((W.pre (W.numVerts - 1)).verts).tail).sum = _
  rw [W.pre_verts_last]
  rfl
theorem Walk.firstEntrySet_finite {n : ℕ} (W : Walk n) :
    (setOf W.IsFirstEntryTime).Finite :=
  (Set.finite_Iio W.numVerts).subset (fun _ ht => ht.1)
theorem Walk.entered_eq_image {n : ℕ} (W : Walk n) :
    {L | W.Entered L} = W.activeLoop '' (setOf W.IsFirstEntryTime) := by
  ext L
  constructor
  · rintro ⟨t, ht, hL⟩
    have hne : {s | s < W.numVerts ∧ W.activeLoop s = L}.Nonempty := ⟨t, ht, hL⟩
    obtain ⟨hT1, hT2⟩ := Nat.sInf_mem hne
    refine ⟨sInf {s | s < W.numVerts ∧ W.activeLoop s = L}, ⟨hT1, ?_⟩, hT2⟩
    intro s hs hcon
    have hle : sInf {s | s < W.numVerts ∧ W.activeLoop s = L} ≤ s :=
      Nat.sInf_le ⟨by omega, by rw [hcon, hT2]⟩
    omega
  · rintro ⟨t, htFE, rfl⟩
    exact ⟨t, htFE.1, rfl⟩
theorem Walk.entered_finite {n : ℕ} (W : Walk n) : {L | W.Entered L}.Finite := by
  rw [W.entered_eq_image]
  exact W.firstEntrySet_finite.image _
theorem Walk.vert_isPerm {n : ℕ} (W : Walk n) {t : ℕ} (ht : t < W.numVerts) :
    IsPermWord n (W.vert t) :=
  W.isPerm _ (by rw [W.vert_eq_getElem ht]; exact List.getElem_mem _)
end Coeff2
namespace Coeff2
open List
variable {n : ℕ}
theorem Walk.mem_pre_verts {W : Walk n} {w : List ℕ} {t : ℕ} :
    w ∈ (W.pre t).verts ↔ ∃ s ≤ t, s < W.numVerts ∧ W.vert s = w := by
  show w ∈ W.verts.take (t + 1) ↔ _
  rw [W.mem_take_vert]
  constructor
  · rintro ⟨s, hs1, hs2, hs3⟩; exact ⟨s, by omega, hs2, hs3⟩
  · rintro ⟨s, hs1, hs2, hs3⟩; exact ⟨s, by omega, hs2, hs3⟩
theorem Walk.pStat_set_pre {W : Walk n} (t : ℕ) :
    {w | w ∈ (W.pre t).verts} = {w | ∃ s ≤ t, s < W.numVerts ∧ W.vert s = w} := by
  ext w; exact W.mem_pre_verts
theorem Walk.pre_succ_vertSet {W : Walk n} {i : ℕ} (hi : i + 1 < W.numVerts) :
    {w | w ∈ (W.pre (i + 1)).verts} = insert (W.vert (i + 1)) {w | w ∈ (W.pre i).verts} := by
  rw [W.pStat_set_pre, W.pStat_set_pre]
  ext w
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff]
  constructor
  · rintro ⟨s, hs1, hs2, rfl⟩
    rcases Nat.lt_or_eq_of_le hs1 with h | h
    · exact Or.inr ⟨s, by omega, hs2, rfl⟩
    · subst h; exact Or.inl rfl
  · rintro (rfl | ⟨s, hs1, hs2, rfl⟩)
    · exact ⟨i + 1, le_refl _, hi, rfl⟩
    · exact ⟨s, by omega, hs2, rfl⟩
theorem Walk.pre_vertSet_finite (W : Walk n) (t : ℕ) :
    {w | w ∈ (W.pre t).verts}.Finite := (W.pre t).verts.finite_toSet
theorem Walk.dp_cases {W : Walk n} {i : ℕ} (hi : i + 1 < W.numVerts) :
    (W.dp i = 0 ∧ ∃ s ≤ i, W.vert s = W.vert (i + 1)) ∨
      (W.dp i = 1 ∧ ∀ s ≤ i, W.vert s ≠ W.vert (i + 1)) := by
  have hfin := W.pre_vertSet_finite i
  have hins := W.pre_succ_vertSet hi
  have hp1 : (W.pre (i + 1)).pStat = {w | w ∈ (W.pre (i + 1)).verts}.ncard := rfl
  have hp0 : (W.pre i).pStat = {w | w ∈ (W.pre i).verts}.ncard := rfl
  by_cases hmem : W.vert (i + 1) ∈ {w | w ∈ (W.pre i).verts}
  · left
    have hcard : (W.pre (i + 1)).pStat = (W.pre i).pStat := by
      rw [hp1, hp0, hins, Set.ncard_insert_of_mem hmem]
    obtain ⟨s, hs1, _, hs3⟩ := W.mem_pre_verts.mp hmem
    refine ⟨by unfold Walk.dp; omega, s, hs1, hs3⟩
  · right
    have hcard : (W.pre (i + 1)).pStat = (W.pre i).pStat + 1 := by
      rw [hp1, hp0, hins, Set.ncard_insert_of_notMem hmem hfin]
    refine ⟨by unfold Walk.dp; omega, fun s hs hcon => hmem ?_⟩
    exact W.mem_pre_verts.mpr ⟨s, hs, by omega, hcon⟩
theorem Walk.dp_nonneg {W : Walk n} {i : ℕ} (hi : i + 1 < W.numVerts) : 0 ≤ W.dp i := by
  rcases W.dp_cases hi with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
theorem Walk.dp_le_one {W : Walk n} {i : ℕ} (hi : i + 1 < W.numVerts) : W.dp i ≤ 1 := by
  rcases W.dp_cases hi with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
theorem Walk.dp_eq_zero {W : Walk n} {i : ℕ} (hi : i + 1 < W.numVerts)
    {s : ℕ} (hs : s ≤ i) (hv : W.vert s = W.vert (i + 1)) : W.dp i = 0 := by
  rcases W.dp_cases hi with ⟨h, -⟩ | ⟨-, hnone⟩
  · exact h
  · exact absurd hv (hnone s hs)
theorem Walk.entered_pre {W : Walk n} {t : ℕ} (ht : t < W.numVerts) (L : MarkedLoop) :
    (W.pre t).Entered L ↔ ∃ s ≤ t, W.activeLoop s = L := by
  unfold Walk.Entered
  rw [W.pre_numVerts]
  constructor
  · rintro ⟨s, hs1, hs2⟩
    have hst : s ≤ t := by omega
    exact ⟨s, hst, by rw [← W.activeLoop_pre t s hst]; exact hs2⟩
  · rintro ⟨s, hs1, hs2⟩
    exact ⟨s, by omega, by rw [W.activeLoop_pre t s hs1]; exact hs2⟩
theorem Walk.pre_succ_enteredSet {W : Walk n} {i : ℕ} (hi : i + 1 < W.numVerts) :
    {L | (W.pre (i + 1)).Entered L} =
      insert (W.activeLoop (i + 1)) {L | (W.pre i).Entered L} := by
  ext L
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff,
    W.entered_pre hi, W.entered_pre (by omega : i < W.numVerts)]
  constructor
  · rintro ⟨s, hs1, rfl⟩
    rcases Nat.lt_or_eq_of_le hs1 with h | h
    · exact Or.inr ⟨s, by omega, rfl⟩
    · subst h; exact Or.inl rfl
  · rintro (rfl | ⟨s, hs1, rfl⟩)
    · exact ⟨i + 1, le_refl _, rfl⟩
    · exact ⟨s, by omega, rfl⟩
theorem Walk.entered_pre_finite (W : Walk n) (t : ℕ) :
    {L | (W.pre t).Entered L}.Finite := (W.pre t).entered_finite
theorem Walk.dv_cases {W : Walk n} {i : ℕ} (hi : i + 1 < W.numVerts) :
    (W.dv i = 0 ∧ ∃ s ≤ i, W.activeLoop s = W.activeLoop (i + 1)) ∨
      (W.dv i = 1 ∧ ∀ s ≤ i, W.activeLoop s ≠ W.activeLoop (i + 1)) := by
  have hfin := W.entered_pre_finite i
  have hins := W.pre_succ_enteredSet hi
  have hv1 : (W.pre (i + 1)).vStat = {L | (W.pre (i + 1)).Entered L}.ncard := rfl
  have hv0 : (W.pre i).vStat = {L | (W.pre i).Entered L}.ncard := rfl
  by_cases hmem : W.activeLoop (i + 1) ∈ {L | (W.pre i).Entered L}
  · left
    have hcard : (W.pre (i + 1)).vStat = (W.pre i).vStat := by
      rw [hv1, hv0, hins, Set.ncard_insert_of_mem hmem]
    obtain ⟨s, hs1, hs2⟩ := (W.entered_pre (by omega : i < W.numVerts) _).mp hmem
    refine ⟨by unfold Walk.dv; omega, s, hs1, hs2⟩
  · right
    have hcard : (W.pre (i + 1)).vStat = (W.pre i).vStat + 1 := by
      rw [hv1, hv0, hins, Set.ncard_insert_of_notMem hmem hfin]
    refine ⟨by unfold Walk.dv; omega, fun s hs hcon => hmem ?_⟩
    exact (W.entered_pre (by omega : i < W.numVerts) _).mpr ⟨s, hs, hcon⟩
theorem Walk.dv_nonneg {W : Walk n} {i : ℕ} (hi : i + 1 < W.numVerts) : 0 ≤ W.dv i := by
  rcases W.dv_cases hi with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
theorem Walk.dv_le_one {W : Walk n} {i : ℕ} (hi : i + 1 < W.numVerts) : W.dv i ≤ 1 := by
  rcases W.dv_cases hi with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
theorem Walk.dv_eq_zero_of_wt_one {W : Walk n} {i : ℕ} (hi : i + 1 < W.numVerts)
    (hw : wt n (W.vert i) (W.vert (i + 1)) < 2) : W.dv i = 0 := by
  have hact : W.activeLoop (i + 1) = W.activeLoop i := by
    show (if 2 ≤ wt n (W.vert i) (W.vert (i + 1)) then genLoop (W.vert (i + 1))
      else W.activeLoop i) = W.activeLoop i
    rw [if_neg (by omega)]
  rcases W.dv_cases hi with ⟨h, -⟩ | ⟨-, hnone⟩
  · exact h
  · exact absurd hact.symm (hnone i (le_refl i))
theorem Walk.activeLoop_of_two_le_wt {W : Walk n} {i : ℕ}
    (hw : 2 ≤ wt n (W.vert i) (W.vert (i + 1))) :
    W.activeLoop (i + 1) = genLoop (W.vert (i + 1)) := by
  show (if 2 ≤ wt n (W.vert i) (W.vert (i + 1)) then genLoop (W.vert (i + 1))
    else W.activeLoop i) = _
  rw [if_pos hw]
theorem Walk.completed_pre_mono {W : Walk n} {i : ℕ} (hi : i + 1 < W.numVerts) :
    {O | (W.pre i).Completed O} ⊆ {O | (W.pre (i + 1)).Completed O} := by
  intro O hO
  rw [Set.mem_setOf_eq, W.completed_pre_iff hi]
  rw [Set.mem_setOf_eq, W.completed_pre_iff (by omega : i < W.numVerts)] at hO
  intro w hw
  have := hO w hw
  rw [W.take_succ_vert (by omega : i < W.numVerts), List.mem_append]
  exact Or.inl this
theorem Walk.completed_pre_succ_subset {W : Walk n} {i : ℕ} (hi : i + 1 < W.numVerts) :
    {O | (W.pre (i + 1)).Completed O} ⊆
      insert (rotClass (W.vert i)) {O | (W.pre i).Completed O} := by
  intro O hO
  rw [Set.mem_insert_iff]
  by_cases hO' : O = rotClass (W.vert i)
  · exact Or.inl hO'
  · right
    rw [Set.mem_setOf_eq, W.completed_pre_iff hi] at hO
    rw [Set.mem_setOf_eq, W.completed_pre_iff (by omega : i < W.numVerts)]
    intro w hw
    have h2 := hO w hw
    rw [W.take_succ_vert (by omega : i < W.numVerts), List.mem_append] at h2
    rcases h2 with h2 | h2
    · exact h2
    · rw [List.mem_singleton] at h2
      subst h2
      exact absurd hw.symm hO'
theorem Walk.dc_nonneg {W : Walk n} {i : ℕ} (hi : i + 1 < W.numVerts) : 0 ≤ W.dc i := by
  have hmono := W.completed_pre_mono hi
  have hle : (W.pre i).cStat ≤ (W.pre (i + 1)).cStat :=
    Set.ncard_le_ncard hmono (W.pre (i + 1)).completed_finite
  unfold Walk.dc
  omega
theorem Walk.dc_le_one {W : Walk n} {i : ℕ} (hi : i + 1 < W.numVerts) : W.dc i ≤ 1 := by
  have hsub := W.completed_pre_succ_subset hi
  have hle : (W.pre (i + 1)).cStat ≤ (W.pre i).cStat + 1 := by
    calc (W.pre (i + 1)).cStat
        ≤ (insert (rotClass (W.vert i)) {O | (W.pre i).Completed O}).ncard :=
          Set.ncard_le_ncard hsub (((W.pre i).completed_finite).insert _)
      _ ≤ (W.pre i).cStat + 1 := Set.ncard_insert_le _ _
  unfold Walk.dc
  omega
theorem Walk.dc_eq_one_data {W : Walk n} {i : ℕ} (hi : i + 1 < W.numVerts)
    (hdc : W.dc i = 1) :
    (∀ s < i, W.vert s ≠ W.vert i) ∧
      ∀ w, rotClass w = rotClass (W.vert i) → w ≠ W.vert i → ∃ s < i, W.vert s = w := by
  have hi0 : i < W.numVerts := by omega
  have hnew : (W.pre (i + 1)).Completed (rotClass (W.vert i)) ∧
      ¬ (W.pre i).Completed (rotClass (W.vert i)) := by
    by_contra hcon
    have heq : {O | (W.pre (i + 1)).Completed O} = {O | (W.pre i).Completed O} := by
      apply Set.Subset.antisymm _ (W.completed_pre_mono hi)
      intro O hO
      by_cases hO' : O = rotClass (W.vert i)
      · subst hO'
        by_cases h0 : (W.pre i).Completed (rotClass (W.vert i))
        · exact h0
        · exact absurd ⟨hO, h0⟩ hcon
      · rcases W.completed_pre_succ_subset hi hO with h | h
        · exact absurd h hO'
        · exact h
    have : (W.pre (i + 1)).cStat = (W.pre i).cStat := by
      show {O | (W.pre (i + 1)).Completed O}.ncard = {O | (W.pre i).Completed O}.ncard
      rw [heq]
    unfold Walk.dc at hdc
    omega
  obtain ⟨h1, h0⟩ := hnew
  rw [W.completed_pre_iff hi] at h1
  rw [W.completed_pre_iff hi0] at h0
  constructor
  · intro s hs hcon
    apply h0
    intro w hw
    have h2 := h1 w hw
    rw [W.take_succ_vert hi0, List.mem_append] at h2
    rcases h2 with h2 | h2
    · exact h2
    · rw [List.mem_singleton] at h2
      subst h2
      exact W.mem_take_vert.mpr ⟨s, hs, by omega, hcon⟩
  · intro w hw hne
    have h2 := h1 w hw
    rw [W.take_succ_vert hi0, List.mem_append] at h2
    rcases h2 with h2 | h2
    · obtain ⟨s, hs1, _, hs3⟩ := W.mem_take_vert.mp h2
      exact ⟨s, hs1, hs3⟩
    · rw [List.mem_singleton] at h2
      exact absurd h2 hne
theorem rho_ne_self {w : List ℕ} (hn : 2 ≤ n) (hw : IsPermWord n w) : rho w ≠ w := by
  intro hcon
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil (hw.ne_nil (by omega))
  have ht : t ≠ [] := by
    intro h0
    have := hw.length
    rw [h0] at this
    simp at this
    omega
  obtain ⟨b, t', rfl⟩ := List.exists_cons_of_ne_nil ht
  have h1 : rho (a :: b :: t') = b :: t' ++ [a] := by
    show (a :: b :: t').rotate 1 = _
    simp
  rw [h1] at hcon
  have hab : b = a := by
    have := congrArg (fun l => l.getD 0 0) hcon
    simpa using this
  have hnd := hw.nodup
  rw [hab] at hnd
  simp at hnd
theorem wt_two_word_cases {u v : List ℕ} (hn : 2 ≤ n) (hu : IsPermWord n u)
    (hv : IsPermWord n v) (hover : u.drop 2 = v.take (n - 2)) :
    v = u.rotate 2 ∨ v = door u := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil (hu.ne_nil (by omega))
  obtain ⟨b, s, rfl⟩ : ∃ b s, t = b :: s := by
    rcases t with _ | ⟨b, s⟩
    · have := hu.length; simp at this; omega
    · exact ⟨b, s, rfl⟩
  have hulen : (a :: b :: s).length = n := hu.length
  have hslen : s.length = n - 2 := by simp at hulen; omega
  have hdrop : (a :: b :: s).drop 2 = s := rfl
  set r := v.drop (n - 2) with hr
  have hvsplit : v = s ++ r := by
    conv_lhs => rw [← List.take_append_drop (n - 2) v]
    rw [← hover, hdrop]
  have hrlen : r.length = 2 := by
    rw [hr, List.length_drop, hv.length]
    omega
  have hnd : (a :: b :: s).Nodup := hu.nodup
  have has : a ∉ s := by
    have := (List.nodup_cons.mp hnd).1
    simp at this
    exact this.2
  have hbs : b ∉ s := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
  have hab : a ≠ b := by
    have := (List.nodup_cons.mp hnd).1
    simp at this
    exact this.1
  have hsymbols : v.toFinset = (a :: b :: s).toFinset := by
    rw [hv.toFinset_eq, hu.toFinset_eq]
  have hav : a ∈ v := by
    rw [← List.mem_toFinset, hsymbols]
    simp
  have hbv : b ∈ v := by
    rw [← List.mem_toFinset, hsymbols]
    simp
  have har : a ∈ r := by
    rw [hvsplit, List.mem_append] at hav
    rcases hav with h | h
    · exact absurd h has
    · exact h
  have hbr : b ∈ r := by
    rw [hvsplit, List.mem_append] at hbv
    rcases hbv with h | h
    · exact absurd h hbs
    · exact h
  obtain ⟨x, y, hxy⟩ : ∃ x y, r = [x, y] := by
    rcases r with _ | ⟨x, r'⟩
    · simp at hrlen
    · rcases r' with _ | ⟨y, r''⟩
      · simp at hrlen
      · rcases r'' with _ | _
        · exact ⟨x, y, rfl⟩
        · simp at hrlen
  rw [hxy] at har hbr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at har hbr
  have hrot : (a :: b :: s).rotate 2 = s ++ [a, b] := by
    rw [List.rotate_eq_drop_append_take
      (by simp only [List.length_cons]; omega : 2 ≤ (a :: b :: s).length)]
    rfl
  have hdoor : door (a :: b :: s) = s ++ [b, a] := by
    show (a :: b :: s).drop 2 ++ [(a :: b :: s).getD 1 0, (a :: b :: s).getD 0 0] = _
    rfl
  rcases har with rfl | rfl
  · rcases hbr with rfl | rfl
    · exact absurd rfl hab
    · left
      rw [hvsplit, hxy, hrot]
  · rcases hbr with rfl | rfl
    · right
      rw [hvsplit, hxy, hdoor]
    · exact absurd rfl hab.symm
theorem genLoop_door_eq_genLoop_rho {σ : List ℕ} (hn : 2 ≤ n) (hσ : IsPermWord n σ) :
    genLoop (door σ) = genLoop (rho σ) := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil (hσ.ne_nil (by omega))
  obtain ⟨b, s, rfl⟩ : ∃ b s, t = b :: s := by
    rcases t with _ | ⟨b, s⟩
    · have := hσ.length; simp at this; omega
    · exact ⟨b, s, rfl⟩
  have hrho : rho (a :: b :: s) = b :: s ++ [a] := by
    show (a :: b :: s).rotate 1 = _
    simp
  have hdoor : door (a :: b :: s) = s ++ [b, a] := rfl
  rw [hrho, hdoor]
  unfold genLoop
  have h1 : (s ++ [b, a]).getLastD 0 = a := by
    have : s ++ [b, a] = (s ++ [b]) ++ [a] := by simp
    rw [this, List.getLastD_concat]
  have h2 : (b :: s ++ [a]).getLastD 0 = a := by
    have : b :: s ++ [a] = (b :: s) ++ [a] := by simp
    rw [this, List.getLastD_concat]
  have h3 : (s ++ [b, a]).dropLast = s ++ [b] := by
    have : s ++ [b, a] = (s ++ [b]) ++ [a] := by simp
    rw [this, List.dropLast_concat]
  have h4 : (b :: s ++ [a]).dropLast = b :: s := by
    have : b :: s ++ [a] = (b :: s) ++ [a] := by simp
    rw [this, List.dropLast_concat]
  rw [h1, h2, h3, h4]
  refine Prod.ext rfl ?_
  show rotClass (s ++ [b]) = rotClass (b :: s)
  apply Quotient.sound
  exact List.IsRotated.symm ⟨1, by simp⟩
noncomputable def permsOf (S : Finset ℕ) : Finset (List ℕ) :=
  (S.sort (· ≤ ·)).permutations.toFinset
theorem mem_permsOf {S : Finset ℕ} {w : List ℕ} :
    w ∈ permsOf S ↔ w.Nodup ∧ w.toFinset = S := by
  rw [permsOf, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.mpr (S.sort_nodup _),
      by rw [List.toFinset_eq_of_perm _ _ h, S.sort_toFinset]⟩
  · rintro ⟨hnd, hS⟩
    exact List.perm_of_nodup_nodup_toFinset_eq hnd (S.sort_nodup _)
      (by rw [hS, S.sort_toFinset])
theorem length_of_mem_permsOf {S : Finset ℕ} {w : List ℕ} (h : w ∈ permsOf S) :
    w.length = S.card := by
  obtain ⟨hnd, hS⟩ := mem_permsOf.mp h
  rw [← List.toFinset_card_of_nodup hnd, hS]
theorem card_permsOf (S : Finset ℕ) : (permsOf S).card = S.card.factorial := by
  rw [permsOf,
    List.toFinset_card_of_nodup (List.nodup_permutations _ (S.sort_nodup _)),
    List.length_permutations, Finset.length_sort]
theorem mem_permsOf_of_isRotated {S : Finset ℕ} {w w' : List ℕ} (h : w ∈ permsOf S)
    (hr : w ~r w') : w' ∈ permsOf S := by
  obtain ⟨k, rfl⟩ := hr
  obtain ⟨hnd, hS⟩ := mem_permsOf.mp h
  exact mem_permsOf.mpr ⟨(List.rotate_perm w k).nodup_iff.mpr hnd,
    by rw [List.toFinset_eq_of_perm _ _ (List.rotate_perm w k), hS]⟩
noncomputable def classesOf (S : Finset ℕ) : Finset RotClass :=
  (permsOf S).image rotClass
theorem mem_classesOf {S : Finset ℕ} {O : RotClass} :
    O ∈ classesOf S ↔ ∃ w, (w.Nodup ∧ w.toFinset = S) ∧ rotClass w = O := by
  rw [classesOf, Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, mem_permsOf.mp hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, mem_permsOf.mpr hw, rfl⟩
theorem rotate_injOn_lt {w : List ℕ} (hnd : w.Nodup) {k k' : ℕ} (hk : k < w.length)
    (hk' : k' < w.length) (heq : w.rotate k = w.rotate k') : k = k' := by
  have h0 : 0 < w.length := by omega
  have e := congrArg (fun l => l[0]?) heq
  simp only [List.getElem?_rotate h0, Nat.zero_add, Nat.mod_eq_of_lt hk,
    Nat.mod_eq_of_lt hk'] at e
  rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk'] at e
  exact (hnd.getElem_inj_iff).mp (Option.some_inj.mp e)
theorem classMembers_eq {w : List ℕ} :
    {w' | rotClass w' = rotClass w} = ↑((Finset.range w.length).image (w.rotate ·)) ∪
      (if w = [] then {[]} else ∅) := by
  rcases eq_or_ne w [] with rfl | hne
  · ext w'
    simp only [Set.mem_setOf_eq, if_pos rfl]
    constructor
    · intro h
      have hr := rotClass_eq_iff.mp h
      obtain ⟨k, hk⟩ := hr.symm
      simp at hk
      simp [hk]
    · intro h
      simp only [Set.union_def, Set.mem_setOf_eq, Finset.coe_image, Finset.coe_range,
        Set.mem_union, Set.mem_image, Set.mem_Iio, Set.mem_singleton_iff] at h
      rcases h with ⟨k, -, rfl⟩ | rfl
      · simp
      · rfl
  · have hpos : 0 < w.length := List.length_pos_of_ne_nil hne
    ext w'
    simp only [Set.mem_setOf_eq, if_neg hne, Set.union_empty, Finset.coe_image,
      Finset.coe_range, Set.mem_image, Set.mem_Iio]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := (rotClass_eq_iff.mp h).symm
      exact ⟨k % w.length, Nat.mod_lt _ hpos, by rw [List.rotate_mod]; exact hk⟩
    · rintro ⟨k, -, rfl⟩
      exact (rotClass_eq_iff.mpr ⟨k, rfl⟩).symm
theorem ncard_classMembers {w : List ℕ} (hnd : w.Nodup) (hne : w ≠ []) :
    {w' | rotClass w' = rotClass w}.ncard = w.length := by
  rw [classMembers_eq, if_neg hne, Set.union_empty, Set.ncard_coe_finset,
    Finset.card_image_of_injOn, Finset.card_range]
  intro k hk k' hk' h
  exact rotate_injOn_lt hnd (Finset.mem_range.mp (Finset.mem_coe.mp hk))
    (Finset.mem_range.mp (Finset.mem_coe.mp hk')) h
theorem card_classesOf (S : Finset ℕ) : (classesOf S).card = (S.card - 1).factorial := by
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  ·
    have hS : S = ∅ := Finset.card_eq_zero.mp h0
    subst hS
    have hperm : permsOf ∅ = {[]} := by
      ext w
      rw [mem_permsOf]
      simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨-, hw⟩
        rcases w with _ | ⟨a, t⟩
        · rfl
        · exfalso
          have : a ∈ (a :: t).toFinset := by simp
          rw [hw] at this
          simp at this
      · rintro rfl
        simp
    rw [classesOf, hperm]
    simp
  ·
    have hfiber : ∀ O ∈ classesOf S,
        ((permsOf S).filter (fun w => rotClass w = O)).card = S.card := by
      intro O hO
      obtain ⟨w₀, hw₀mem, hw₀O⟩ := Finset.mem_image.mp hO
      have hw₀ := mem_permsOf.mp hw₀mem
      have hlen := length_of_mem_permsOf hw₀mem
      have hne : w₀ ≠ [] := by
        intro h
        rw [h] at hlen
        simp at hlen
        omega
      have hset : (((permsOf S).filter (fun w => rotClass w = O)) : Set (List ℕ)) =
          {w' | rotClass w' = rotClass w₀} := by
        ext w'
        simp only [Finset.coe_filter, Set.mem_setOf_eq, ← hw₀O]
        constructor
        · rintro ⟨-, h⟩
          exact h
        · intro h
          refine ⟨mem_permsOf_of_isRotated hw₀mem ?_, h⟩
          exact (rotClass_eq_iff.mp h).symm
      have := ncard_classMembers hw₀.1 hne
      rw [← hset, Set.ncard_coe_finset] at this
      rw [this, hlen]
    have hcount := Finset.card_eq_sum_card_fiberwise
      (f := rotClass) (s := permsOf S) (t := classesOf S)
      (fun w hw => Finset.mem_image_of_mem _ hw)
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, card_permsOf] at hcount
    obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 := ⟨S.card - 1, by omega⟩
    rw [hm] at hcount ⊢
    rw [Nat.factorial_succ] at hcount
    simp only [Nat.add_sub_cancel]
    have h2 : (classesOf S).card * (m + 1) = m.factorial * (m + 1) := by
      rw [← hcount]
      ring
    exact Nat.eq_of_mul_eq_mul_right (by omega) h2
theorem permClasses_eq_coe (n : ℕ) :
    {O : RotClass | ∃ w, IsPermWord n w ∧ rotClass w = O} =
      ↑(classesOf (Finset.Icc 1 n)) := by
  ext O
  simp only [Set.mem_setOf_eq, Finset.mem_coe, mem_classesOf]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, ⟨hw.nodup, hw.toFinset_eq⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, ⟨hw.1, hw.2⟩, rfl⟩
theorem permWords_finite (n : ℕ) : {w | IsPermWord n w}.Finite := by
  have hset : {w | IsPermWord n w} = ↑(permsOf (Finset.Icc 1 n)) := by
    ext w
    simp only [Set.mem_setOf_eq, Finset.mem_coe, mem_permsOf]
    exact ⟨fun h => ⟨h.nodup, h.toFinset_eq⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [hset]
  exact (permsOf _).finite_toSet
theorem isMarkedLoop_genLoop {σ : List ℕ} (hn : 1 ≤ n) (hσ : IsPermWord n σ) :
    IsMarkedLoop n (genLoop σ) := by
  have hne := hσ.ne_nil hn
  obtain ⟨l, a, rfl⟩ : ∃ l a, σ = l ++ [a] := by
    rcases List.eq_nil_or_concat σ with rfl | ⟨l, a, h⟩
    · exact absurd rfl hne
    · exact ⟨l, a, by rw [h, List.concat_eq_append]⟩
  have hgl : (l ++ [a]).getLastD 0 = a := List.getLastD_concat
  have hdl : (l ++ [a]).dropLast = l := List.dropLast_concat
  have hnd := hσ.nodup
  rw [List.nodup_append] at hnd
  have hal : a ∉ l := by
    intro ha
    exact hnd.2.2 a ha a (List.mem_singleton_self a) rfl
  have hbase : l.Nodup ∧ l.toFinset = Finset.Icc 1 n \ {a} := by
    refine ⟨hnd.1, ?_⟩
    have hσfin := hσ.toFinset_eq
    rw [List.toFinset_append] at hσfin
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_singleton, ← hσfin,
      Finset.mem_union, List.mem_toFinset, List.toFinset_cons,
      List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
      Finset.notMem_empty, or_false]
    constructor
    · intro hx
      refine ⟨Or.inl hx, ?_⟩
      intro hxa
      rw [hxa] at hx
      exact hal hx
    · rintro ⟨hx | hx, hxa⟩
      · exact hx
      · exact absurd hx hxa
  constructor
  · show (l ++ [a]).getLastD 0 ∈ Finset.Icc 1 n
    rw [hgl, ← hσ.toFinset_eq, List.mem_toFinset]
    simp
  · intro w hw
    have hw' : rotClass w = rotClass l := by
      rw [hw]
      show (genLoop (l ++ [a])).2 = _
      unfold genLoop
      rw [hdl]
    have hr : l ~r w := rotClass_eq_iff.mp hw'.symm
    obtain ⟨k, rfl⟩ := hr
    have hfst : (genLoop (l ++ [a])).1 = a := by
      show (l ++ [a]).getLastD 0 = a
      exact hgl
    rw [hfst]
    exact ⟨(List.rotate_perm _ k).nodup_iff.mpr hbase.1,
      by rw [List.toFinset_eq_of_perm _ _ (List.rotate_perm _ k), hbase.2]⟩
theorem Walk.activeLoop_eq_genLoop {W : Walk n} :
    ∀ t, t < W.numVerts → ∃ s, s ≤ t ∧ s < W.numVerts ∧
      W.activeLoop t = genLoop (W.vert s) := by
  intro t
  induction t with
  | zero => intro ht; exact ⟨0, le_refl 0, ht, rfl⟩
  | succ t ih =>
    intro ht
    by_cases hw : 2 ≤ wt n (W.vert t) (W.vert (t + 1))
    · exact ⟨t + 1, le_refl _, ht, W.activeLoop_of_two_le_wt hw⟩
    · obtain ⟨s, hs1, hs2, hs3⟩ := ih (by omega)
      refine ⟨s, by omega, hs2, ?_⟩
      show (if 2 ≤ wt n (W.vert t) (W.vert (t + 1)) then genLoop (W.vert (t + 1))
        else W.activeLoop t) = _
      rw [if_neg hw]
      exact hs3
theorem Walk.isMarkedLoop_of_entered {W : Walk n} (hn : 1 ≤ n) {L : MarkedLoop}
    (hL : W.Entered L) : IsMarkedLoop n L := by
  obtain ⟨t, ht, rfl⟩ := hL
  obtain ⟨s, -, hs2, hs3⟩ := W.activeLoop_eq_genLoop t ht
  rw [hs3]
  exact isMarkedLoop_genLoop hn (W.vert_isPerm hs2)
theorem insert_pos_inj {w : List ℕ} {α : ℕ} (hα : α ∉ w) {j j' : ℕ}
    (hj : j ≤ w.length) (hj' : j' ≤ w.length)
    (heq : w.take j ++ α :: w.drop j = w.take j' ++ α :: w.drop j') : j = j' := by
  have key : ∀ {a b : ℕ}, a < b → b ≤ w.length →
      w.take a ++ α :: w.drop a = w.take b ++ α :: w.drop b → False := by
    intro a b hab hb heq'
    have hlta : (w.take a).length = a := by rw [List.length_take]; omega
    have hltb : (w.take b).length = b := by rw [List.length_take]; omega
    have e := congrArg (fun l => l[a]?) heq'
    rw [List.getElem?_append_right (by omega : (w.take a).length ≤ a), hlta,
      Nat.sub_self, List.getElem?_append_left (by omega : a < (w.take b).length),
      List.getElem?_take_of_lt hab, List.getElem?_eq_getElem (by omega : a < w.length)]
      at e
    have hαa : α = w[a]'(by omega) := by
      have e0 : (α :: w.drop a)[0]? = some α := rfl
      rw [e0] at e
      exact Option.some_inj.mp e
    apply hα
    rw [hαa]
    exact List.getElem_mem (by omega)
  rcases Nat.lt_trichotomy j j' with h | h | h
  · exact absurd heq (fun he => key h hj' he)
  · exact h
  · exact absurd heq.symm (fun he => key h hj he)
theorem ncard_biUnion_le {α β : Type*} (t : Finset β) (f : β → Set α) :
    (⋃ b ∈ t, f b).ncard ≤ ∑ b ∈ t, (f b).ncard := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
    calc (f a ∪ ⋃ b ∈ s, f b).ncard
        ≤ (f a).ncard + (⋃ b ∈ s, f b).ncard := Set.ncard_union_le _ _
      _ ≤ (f a).ncard + ∑ b ∈ s, (f b).ncard := by omega
theorem ncard_le_sum_of_cover {α β : Type*} {T : Set α} (t : Finset β) (f : β → Set α)
    (hcov : T ⊆ ⋃ b ∈ t, f b) (hfin : ∀ b ∈ t, (f b).Finite) :
    T.ncard ≤ ∑ b ∈ t, (f b).ncard :=
  le_trans (Set.ncard_le_ncard hcov (Set.Finite.biUnion t.finite_toSet hfin))
    (ncard_biUnion_le t f)
theorem Walk.vert_mem {W : Walk n} {t : ℕ} (ht : t < W.numVerts) :
    W.vert t ∈ W.verts := by
  rw [W.vert_eq_getElem ht]
  exact List.getElem_mem _
def Walk.glue (W₁ W₂ : Walk n) (h : W₁.verts.getLastD [] = W₂.vert 0) : Walk n where
  verts := W₁.verts.dropLast ++ W₂.verts
  ne := by
    intro h0
    exact W₂.ne (List.append_eq_nil_iff.mp h0).2
  isPerm := by
    intro w hw
    rw [List.mem_append] at hw
    rcases hw with hw | hw
    · exact W₁.isPerm w (List.dropLast_sublist _ |>.subset hw)
    · exact W₂.isPerm w hw
  chain := by
    rw [List.isChain_append]
    refine ⟨W₁.chain.prefix (List.dropLast_prefix _), W₂.chain, ?_⟩
    intro x hx y hy
    have hW₁ : W₁.verts = W₁.verts.dropLast ++ [W₁.verts.getLastD []] := by
      obtain ⟨l, a, hla⟩ : ∃ l a, W₁.verts = l ++ [a] := by
        rcases List.eq_nil_or_concat W₁.verts with h0 | ⟨l, a, h0⟩
        · exact absurd h0 W₁.ne
        · exact ⟨l, a, by rw [h0, List.concat_eq_append]⟩
      rw [hla, List.dropLast_concat, List.getLastD_concat]
    have hchain := W₁.chain
    rw [hW₁, List.isChain_append] at hchain
    have hseam := hchain.2.2 x hx (W₁.verts.getLastD []) rfl
    have hy' : y = W₂.vert 0 := by
      obtain ⟨b, l₂, hb⟩ := List.exists_cons_of_ne_nil W₂.ne
      rw [hb, List.head?_cons, Option.mem_some_iff] at hy
      rw [← hy]
      show b = (W₂.verts).getD 0 []
      rw [hb]
      rfl
    rw [hy', ← h]
    exact hseam
theorem Walk.glue_vert_zero (W₁ W₂ : Walk n) (h : W₁.verts.getLastD [] = W₂.vert 0) :
    (W₁.glue W₂ h).vert 0 = W₁.vert 0 := by
  show (W₁.verts.dropLast ++ W₂.verts).getD 0 [] = W₁.verts.getD 0 []
  rcases hd : W₁.verts.dropLast with _ | ⟨x, l⟩
  ·
    obtain ⟨a, l₁, ha⟩ := List.exists_cons_of_ne_nil W₁.ne
    have hl₁ : l₁ = [] := by
      rw [ha] at hd
      rcases l₁ with _ | ⟨b, l₂⟩
      · rfl
      · simp at hd
    rw [ha, hl₁] at h ⊢
    simp only [List.nil_append]
    show W₂.vert 0 = [a].getD 0 []
    rw [← h]
    rfl
  ·
    have hhead : W₁.verts.getD 0 [] = x := by
      obtain ⟨a, l₁, ha⟩ := List.exists_cons_of_ne_nil W₁.ne
      rw [ha] at hd ⊢
      rcases l₁ with _ | ⟨b, l₂⟩
      · simp at hd
      · simp only [List.dropLast_cons_cons] at hd
        rw [List.cons.injEq] at hd
        rw [hd.1]
        rfl
    rw [hhead]
    rfl
theorem Walk.glue_getLastD (W₁ W₂ : Walk n) (h : W₁.verts.getLastD [] = W₂.vert 0) :
    (W₁.glue W₂ h).verts.getLastD [] = W₂.verts.getLastD [] := by
  show (W₁.verts.dropLast ++ W₂.verts).getLastD [] = _
  obtain ⟨l, a, hla⟩ : ∃ l a, W₂.verts = l ++ [a] := by
    rcases List.eq_nil_or_concat W₂.verts with h0 | ⟨l, a, h0⟩
    · exact absurd h0 W₂.ne
    · exact ⟨l, a, by rw [h0, List.concat_eq_append]⟩
  rw [hla, ← List.append_assoc, List.getLastD_concat, List.getLastD_concat]
theorem Walk.glue_mem_left (W₁ W₂ : Walk n) (h : W₁.verts.getLastD [] = W₂.vert 0)
    {x : List ℕ} (hx : x ∈ W₁.verts) : x ∈ (W₁.glue W₂ h).verts := by
  show x ∈ W₁.verts.dropLast ++ W₂.verts
  obtain ⟨l, a, hla⟩ : ∃ l a, W₁.verts = l ++ [a] := by
    rcases List.eq_nil_or_concat W₁.verts with h0 | ⟨l, a, h0⟩
    · exact absurd h0 W₁.ne
    · exact ⟨l, a, by rw [h0, List.concat_eq_append]⟩
  rw [hla, List.dropLast_concat]
  rw [hla, List.mem_append, List.mem_singleton] at hx
  rw [List.mem_append]
  rcases hx with hx | hx
  · exact Or.inl hx
  · right
    subst hx
    have : W₂.vert 0 ∈ W₂.verts := W₂.vert_mem W₂.numVerts_pos
    rw [← h] at this
    rw [hla, List.getLastD_concat] at this
    exact this
theorem Walk.glue_mem_right (W₁ W₂ : Walk n) (h : W₁.verts.getLastD [] = W₂.vert 0)
    {x : List ℕ} (hx : x ∈ W₂.verts) : x ∈ (W₁.glue W₂ h).verts := by
  show x ∈ W₁.verts.dropLast ++ W₂.verts
  rw [List.mem_append]
  exact Or.inr hx
theorem wtsum_glue (l₁ : List (List ℕ)) (a : List ℕ) (l₂ : List (List ℕ)) :
    (List.zipWith (wt n) (l₁ ++ a :: l₂) (l₁ ++ a :: l₂).tail).sum
      = (List.zipWith (wt n) (l₁ ++ [a]) (l₁ ++ [a]).tail).sum
        + (List.zipWith (wt n) (a :: l₂) (a :: l₂).tail).sum := by
  induction l₁ with
  | nil => simp
  | cons x l₁ ih =>
    rcases l₁ with _ | ⟨y, l₁'⟩
    · simp only [List.nil_append, List.cons_append, List.tail_cons,
        List.zipWith_cons_cons, List.sum_cons] at ih ⊢
      omega
    · simp only [List.cons_append, List.tail_cons, List.zipWith_cons_cons,
        List.sum_cons] at ih ⊢
      omega
theorem Walk.glue_wtW (W₁ W₂ : Walk n) (h : W₁.verts.getLastD [] = W₂.vert 0) :
    (W₁.glue W₂ h).wtW = W₁.wtW + W₂.wtW := by
  show (List.zipWith (wt n) (W₁.verts.dropLast ++ W₂.verts)
      (W₁.verts.dropLast ++ W₂.verts).tail).sum = _
  obtain ⟨b, l₂, hb⟩ := List.exists_cons_of_ne_nil W₂.ne
  have hbv : b = W₂.vert 0 := by
    show b = W₂.verts.getD 0 []
    rw [hb]
    rfl
  obtain ⟨l, a, hla⟩ : ∃ l a, W₁.verts = l ++ [a] := by
    rcases List.eq_nil_or_concat W₁.verts with h0 | ⟨l, a, h0⟩
    · exact absurd h0 W₁.ne
    · exact ⟨l, a, by rw [h0, List.concat_eq_append]⟩
  have hab : a = b := by
    rw [hla, List.getLastD_concat] at h
    rw [h, hbv]
  subst hab
  rw [hb, hla, List.dropLast_concat, wtsum_glue]
  congr 1
  · show _ = (List.zipWith (wt n) W₁.verts W₁.verts.tail).sum
    rw [hla]
  · show _ = (List.zipWith (wt n) W₂.verts W₂.verts.tail).sum
    rw [hb]
theorem improper_split {u v : List ℕ} (hn : 1 ≤ n) (hu : IsPermWord n u)
    (hv : IsPermWord n v) {h : ℕ} (hh1 : 1 ≤ h) (hh2 : h < wt n u v) :
    wt n u (((overlapWord n u v).drop h).take n) ≤ h ∧
      wt n (((overlapWord n u v).drop h).take n) v ≤ wt n u v - h := by
  obtain ⟨hd1, hdn, hover⟩ := wt_spec (u := u) (v := v) hn (le_of_eq hu.length)
  have hulen := hu.length
  have hvlen := hv.length
  have hwin : ((overlapWord n u v).drop h).take n =
      u.drop h ++ (v.drop (n - wt n u v)).take h := by
    show ((u ++ v.drop (n - wt n u v)).drop h).take n = _
    rw [List.drop_append_of_le_length (by omega : h ≤ u.length), List.take_append]
    congr 1
    · exact List.take_of_length_le (by rw [List.length_drop]; omega)
    · congr 1
      rw [List.length_drop, hulen]
      omega
  constructor
  ·
    refine wt_le hh1 (by omega) ?_
    rw [hwin, List.take_left' (by rw [List.length_drop]; omega)]
  ·
    refine wt_le (by omega) (by omega) ?_
    show (((overlapWord n u v).drop h).take n).drop (wt n u v - h) = _
    rw [List.drop_take, List.drop_drop]
    have hd : h + (wt n u v - h) = wt n u v := by omega
    rw [hd]
    have hover2 : (overlapWord n u v).drop (wt n u v) = v := by
      show (u ++ v.drop (n - wt n u v)).drop (wt n u v) = v
      rw [List.drop_append_of_le_length (by omega : wt n u v ≤ u.length), hover,
        List.take_append_drop]
    rw [hover2]
theorem exists_proper_path (hn : 1 ≤ n) :
    ∀ (d : ℕ) (u v : List ℕ), IsPermWord n u → IsPermWord n v → wt n u v ≤ d →
      ∃ W : Walk n, W.vert 0 = u ∧ W.verts.getLastD [] = v ∧ W.wtW ≤ wt n u v := by
  intro d
  induction d with
  | zero =>
    intro u v hu hv hwt
    have := (wt_spec (u := u) (v := v) hn (le_of_eq hu.length)).1
    omega
  | succ d ih =>
    intro u v hu hv hwt
    by_cases hp : ProperStep n u v
    ·
      refine ⟨⟨[u, v], by simp, ?_, ?_⟩, rfl, rfl, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hu
        · rw [List.mem_singleton] at hw
          subst hw
          exact hv
      · exact List.isChain_pair.mpr hp
      · show (List.zipWith (wt n) [u, v] [v]).sum ≤ wt n u v
        simp
    ·
      have himp : Improper n u v := not_not.mp hp
      obtain ⟨h, hh1, hh2, hm⟩ := himp
      obtain ⟨h1, h2⟩ := improper_split hn hu hv hh1 hh2
      obtain ⟨W₁, hW₁0, hW₁l, hW₁w⟩ := ih u _ hu hm (by omega)
      obtain ⟨W₂, hW₂0, hW₂l, hW₂w⟩ := ih _ v hm hv (by omega)
      refine ⟨W₁.glue W₂ (by rw [hW₁l, hW₂0]), ?_, ?_, ?_⟩
      · rw [Walk.glue_vert_zero]
        exact hW₁0
      · rw [Walk.glue_getLastD]
        exact hW₂l
      · rw [Walk.glue_wtW]
        omega
theorem wt_le_pos_gap {w : List ℕ} {p q : ℕ} (hn : 1 ≤ n) (hpq : p < q)
    (hq : q + n ≤ w.length) (hup : IsPermWord n ((w.drop p).take n)) :
    wt n ((w.drop p).take n) ((w.drop q).take n) ≤ q - p := by
  rcases Nat.lt_or_ge (q - p) n with hlt | hge
  · refine wt_le (by omega) (by omega) ?_
    rw [List.drop_take, List.drop_drop]
    have h1 : p + (q - p) = q := by omega
    rw [h1, List.take_take]
    congr 1
    omega
  · have := (wt_spec (u := (w.drop p).take n) (v := (w.drop q).take n) hn
      (le_of_eq hup.length)).2.1
    omega
theorem covering_walk_exists (n : ℕ) : ∃ W : Walk n, W.Covering := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨⟨[[]], by simp, ?_, List.isChain_singleton _⟩, ?_⟩
    · intro x hx
      rw [List.mem_singleton] at hx
      subst hx
      exact ⟨List.nodup_nil, by simp⟩
    · intro x hx
      rw [List.length_eq_zero_iff.mp hx.length]
      exact List.mem_singleton_self _
  · have hthrough : ∀ (l : List (List ℕ)) (u : List ℕ), IsPermWord n u →
        (∀ x ∈ l, IsPermWord n x) →
        ∃ W : Walk n, W.vert 0 = u ∧ u ∈ W.verts ∧ ∀ x ∈ l, x ∈ W.verts := by
      intro l
      induction l with
      | nil =>
        intro u hu _
        refine ⟨⟨[u], by simp, ?_, List.isChain_singleton _⟩, rfl,
          List.mem_singleton_self _, by simp⟩
        intro x hx
        rw [List.mem_singleton] at hx
        subst hx
        exact hu
      | cons x l' ih =>
        intro u hu hl
        obtain ⟨W₂, hW₂0, hW₂u, hW₂mem⟩ := ih x (hl x List.mem_cons_self)
          (fun y hy => hl y (List.mem_cons_of_mem x hy))
        obtain ⟨W₁, hW₁0, hW₁l, -⟩ := exists_proper_path hn (wt n u x) u x hu
          (hl x List.mem_cons_self) (le_refl _)
        have hseam : W₁.verts.getLastD [] = W₂.vert 0 := by rw [hW₁l, hW₂0]
        refine ⟨W₁.glue W₂ hseam, ?_, ?_, ?_⟩
        · rw [Walk.glue_vert_zero]
          exact hW₁0
        · refine Walk.glue_mem_left _ _ _ ?_
          rw [← hW₁0]
          exact W₁.vert_mem W₁.numVerts_pos
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact Walk.glue_mem_right _ _ _ hW₂u
          · exact Walk.glue_mem_right _ _ _ (hW₂mem y hy)
    obtain ⟨W, -, -, hmem⟩ := hthrough (refList n).permutations (refList n)
      ⟨refList_nodup n, refList_toFinset n⟩
      (fun x hx => isPermWord_iff_perm_refList.mpr (List.mem_permutations.mp hx))
    exact ⟨W, fun v hv => hmem v
      (List.mem_permutations.mpr (isPermWord_iff_perm_refList.mp hv))⟩
noncomputable def trivialSuperperm (n : ℕ) : List ℕ :=
  (refList n).permutations.flatMap id
theorem isSuperperm_trivialSuperperm (n : ℕ) : IsSuperperm n (trivialSuperperm n) := by
  intro v hv
  have hmem : v ∈ (refList n).permutations :=
    List.mem_permutations.mpr (isPermWord_iff_perm_refList.mp hv)
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem
  show v <:+: (refList n).permutations.flatMap id
  rw [hl, List.flatMap_append, List.flatMap_cons]
  exact List.infix_append' _ _ _
theorem Walk.defect_nonneg_of_pos {W : Walk n} (hn : 1 ≤ n) {i : ℕ}
    (hi : i + 1 < W.numVerts) : 0 ≤ W.defect i := by
  have hi0 : i < W.numVerts := by omega
  have hu : IsPermWord n (W.vert i) := W.vert_isPerm hi0
  have hv : IsPermWord n (W.vert (i + 1)) := W.vert_isPerm hi
  have hwt := wt_spec (u := W.vert i) (v := W.vert (i + 1)) hn (le_of_eq hu.length)
  have hdp0 := W.dp_nonneg hi
  have hdp1 := W.dp_le_one hi
  have hdc0 := W.dc_nonneg hi
  have hdc1 := W.dc_le_one hi
  have hdv0 := W.dv_nonneg hi
  have hdv1 := W.dv_le_one hi
  unfold Walk.defect
  rcases Nat.lt_or_ge (wt n (W.vert i) (W.vert (i + 1))) 3 with hw3 | hw3
  ·
    have hsplit : wt n (W.vert i) (W.vert (i + 1)) = 1 ∨
        wt n (W.vert i) (W.vert (i + 1)) = 2 := by omega
    by_cases hdc : W.dc i = 1
    · obtain ⟨hfirst, hothers⟩ := W.dc_eq_one_data hi hdc
      rcases hsplit with hw | hw
      ·
        have hdv : W.dv i = 0 := W.dv_eq_zero_of_wt_one hi (by omega)
        have hrho : W.vert (i + 1) = rho (W.vert i) := eq_rho_of_wt_one hn hu hv hw
        have hdp : W.dp i = 0 := by
          by_cases hself : rho (W.vert i) = W.vert i
          · exact W.dp_eq_zero hi (le_refl i) (by rw [hrho, hself])
          · obtain ⟨s, hs, hsv⟩ := hothers (rho (W.vert i))
              (rotClass_eq_iff.mpr ⟨1, rfl⟩).symm hself
            exact W.dp_eq_zero (s := s) hi (by omega) (by rw [hsv, hrho])
        omega
      ·
        have hn2 : 2 ≤ n := by omega
        rcases wt_two_word_cases hn2 hu hv (by rw [← hw]; exact hwt.2.2) with hrot | hdoor
        ·
          have hdp : W.dp i = 0 := by
            by_cases hself : W.vert (i + 1) = W.vert i
            · exact W.dp_eq_zero hi (le_refl i) hself.symm
            · obtain ⟨s, hs, hsv⟩ := hothers (W.vert (i + 1))
                (by rw [hrot]; exact (rotClass_eq_iff.mpr ⟨2, rfl⟩).symm) hself
              exact W.dp_eq_zero (s := s) hi (by omega) hsv
          omega
        ·
          have hrhone : rho (W.vert i) ≠ W.vert i := rho_ne_self hn2 hu
          obtain ⟨s0, hs0i, hs0v⟩ := hothers (rho (W.vert i))
            (rotClass_eq_iff.mpr ⟨1, rfl⟩).symm hrhone
          have hact : W.activeLoop s0 = genLoop (rho (W.vert i)) := by
            rcases s0 with _ | t0
            · show genLoop (W.vert 0) = _
              rw [hs0v]
            · by_cases hwt0 : 2 ≤ wt n (W.vert t0) (W.vert (t0 + 1))
              · rw [W.activeLoop_of_two_le_wt hwt0, hs0v]
              ·
                exfalso
                have ht0 : t0 < W.numVerts := by omega
                have hut0 : IsPermWord n (W.vert t0) := W.vert_isPerm ht0
                have hvt0 : IsPermWord n (W.vert (t0 + 1)) := W.vert_isPerm (by omega)
                have hw1 : wt n (W.vert t0) (W.vert (t0 + 1)) = 1 := by
                  have := (wt_spec (u := W.vert t0) (v := W.vert (t0 + 1)) hn
                    (le_of_eq hut0.length)).1
                  omega
                have hstep := eq_rho_of_wt_one hn hut0 hvt0 hw1
                rw [hs0v] at hstep
                have hsrc : W.vert t0 = W.vert i := by
                  have := List.rotate_injective 1
                    (show (W.vert t0).rotate 1 = (W.vert i).rotate 1 from hstep.symm)
                  exact this
                exact hfirst t0 (by omega) hsrc
          have hloopeq : W.activeLoop (i + 1) = W.activeLoop s0 := by
            rw [W.activeLoop_of_two_le_wt (by omega), hact, hdoor,
              genLoop_door_eq_genLoop_rho hn2 hu]
          have hdv : W.dv i = 0 := by
            rcases W.dv_cases hi with ⟨h, -⟩ | ⟨-, hnone⟩
            · exact h
            · exact absurd hloopeq.symm (hnone s0 (by omega))
          omega
    ·
      have hdc' : W.dc i = 0 := by omega
      rcases hsplit with hw | hw
      · have hdv : W.dv i = 0 := W.dv_eq_zero_of_wt_one hi (by omega)
        omega
      · omega
  ·
    omega
theorem Walk.defect_sum_nonneg_of_pos {W : Walk n} (hn : 1 ≤ n) (t : ℕ)
    (ht : t ≤ W.numVerts - 1) : 0 ≤ ∑ i ∈ Finset.range t, W.defect i := by
  apply Finset.sum_nonneg
  intro i hi
  rw [Finset.mem_range] at hi
  have := W.numVerts_pos
  exact W.defect_nonneg_of_pos hn (by omega)
theorem Walk.defect_sum_pre (W : Walk n) (t : ℕ) (ht : t < W.numVerts) :
    ∑ i ∈ Finset.range t, W.defect i
      = ((W.pre t).wtW : ℤ) + 2 -
          (((W.pre t).pStat : ℤ) + ((W.pre t).cStat : ℤ) + ((W.pre t).vStat : ℤ)) := by
  induction t with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, W.wtW_pre_zero, W.pStat_pre_zero,
      W.cStat_pre_zero, W.vStat_pre_zero]
    norm_num
  | succ t ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    unfold Walk.defect Walk.dp Walk.dc Walk.dv
    rw [W.wtW_pre_succ ht]
    push_cast
    ring
theorem Walk.monovariant_of_pos (hn : 1 ≤ n) (W : Walk n) :
    W.pStat + W.cStat + W.vStat ≤ W.wtW + 2 := by
  have hpos := W.numVerts_pos
  have hsum := W.defect_sum_pre (W.numVerts - 1) (by omega)
  have hnonneg := W.defect_sum_nonneg_of_pos hn (W.numVerts - 1) (le_refl _)
  rw [hsum, W.wtW_pre_last, W.pStat_pre_last, W.cStat_pre_last, W.vStat_pre_last]
    at hnonneg
  omega
end Coeff2
namespace Coeff2
open List Walk
theorem superperm_gives_walk (n : ℕ) (w : List ℕ) (hw : IsSuperperm n w) :
    ∃ W : Walk n, W.Covering ∧ W.len ≤ w.length := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  ·
    refine ⟨⟨[[]], by simp, ?_, List.isChain_singleton _⟩, ?_, ?_⟩
    · intro x hx
      rw [List.mem_singleton] at hx
      subst hx
      exact ⟨List.nodup_nil, by simp⟩
    · intro x hx
      have hlen : x = [] := List.length_eq_zero_iff.mp hx.length
      rw [hlen]
      exact List.mem_singleton_self _
    · show 0 + (List.zipWith (wt 0) [[]] [] ).sum ≤ w.length
      simp
  ·
    set Q := (List.range (w.length + 1 - n)).filter
      (fun p => decide (((w.drop p).take n).Nodup ∧
        ((w.drop p).take n).toFinset = Finset.Icc 1 n)) with hQ
    have hQmem : ∀ p, p ∈ Q ↔
        p < w.length + 1 - n ∧ IsPermWord n ((w.drop p).take n) := by
      intro p
      rw [hQ, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact Iff.rfl
    have hwinQ : ∀ v, IsPermWord n v → ∃ p ∈ Q, (w.drop p).take n = v := by
      intro v hv
      obtain ⟨s, t, hst⟩ := hw v hv
      have hdrop : w.drop s.length = v ++ t := by
        rw [← hst, List.append_assoc, List.drop_left]
      have hwin : (w.drop s.length).take n = v := by
        rw [hdrop, List.take_left' hv.length]
      have hlen_w : w.length = s.length + n + t.length := by
        have h := congrArg List.length hst
        simp only [List.length_append, hv.length] at h
        omega
      refine ⟨s.length, (hQmem _).mpr ⟨by omega, by rw [hwin]; exact hv⟩, hwin⟩
    have hQpair : Q.Pairwise (· < ·) := by
      rw [hQ]
      exact List.Pairwise.sublist List.filter_sublist List.pairwise_lt_range
    have hQbound : ∀ p ∈ Q, p + n ≤ w.length ∧ IsPermWord n ((w.drop p).take n) := by
      intro p hp
      obtain ⟨h1, h2⟩ := (hQmem p).mp hp
      exact ⟨by omega, h2⟩
    have hbuild : ∀ (tl : List ℕ) (a : ℕ), (a :: tl).Pairwise (· < ·) →
        (∀ p ∈ a :: tl, p + n ≤ w.length ∧ IsPermWord n ((w.drop p).take n)) →
        ∃ W : Walk n, (∀ p ∈ a :: tl, (w.drop p).take n ∈ W.verts) ∧
          W.vert 0 = (w.drop a).take n ∧
          W.wtW + a ≤ (a :: tl).getLast (List.cons_ne_nil a tl) := by
      intro tl
      induction tl with
      | nil =>
        intro a _ hprops
        obtain ⟨-, hperm⟩ := hprops a List.mem_cons_self
        refine ⟨⟨[(w.drop a).take n], by simp, ?_, List.isChain_singleton _⟩,
          ?_, rfl, ?_⟩
        · intro x hx
          rw [List.mem_singleton] at hx
          subst hx
          exact hperm
        · intro p hp
          rw [List.mem_singleton] at hp
          subst hp
          exact List.mem_singleton_self _
        · show (List.zipWith (wt n) [(w.drop a).take n] []).sum + a ≤ a
          simp
      | cons b tl' ih =>
        intro a hpair hprops
        have hab : a < b := (List.pairwise_cons.mp hpair).1 b List.mem_cons_self
        have hpair' : (b :: tl').Pairwise (· < ·) := (List.pairwise_cons.mp hpair).2
        have hprops' : ∀ p ∈ b :: tl',
            p + n ≤ w.length ∧ IsPermWord n ((w.drop p).take n) :=
          fun p hp => hprops p (List.mem_cons_of_mem a hp)
        obtain ⟨W₂, hW₂mem, hW₂0, hW₂w⟩ := ih b hpair' hprops'
        obtain ⟨hbounda, hperma⟩ := hprops a List.mem_cons_self
        obtain ⟨hboundb, hpermb⟩ := hprops' b List.mem_cons_self
        have hwt := wt_le_pos_gap (w := w) hn hab hboundb hperma
        obtain ⟨W₁, hW₁0, hW₁l, hW₁w⟩ := exists_proper_path hn
          (wt n ((w.drop a).take n) ((w.drop b).take n)) _ _ hperma hpermb (le_refl _)
        have hseam : W₁.verts.getLastD [] = W₂.vert 0 := by
          rw [hW₁l, hW₂0]
        refine ⟨W₁.glue W₂ hseam, ?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · refine Walk.glue_mem_left W₁ W₂ hseam ?_
            rw [← hW₁0]
            exact W₁.vert_mem W₁.numVerts_pos
          · exact Walk.glue_mem_right W₁ W₂ hseam (hW₂mem p hp)
        · rw [Walk.glue_vert_zero]
          exact hW₁0
        · rw [Walk.glue_wtW]
          have hlast : (a :: b :: tl').getLast (List.cons_ne_nil _ _) =
              (b :: tl').getLast (List.cons_ne_nil _ _) := List.getLast_cons _
          rw [hlast]
          omega
    have hQne : Q ≠ [] := by
      obtain ⟨p, hp, -⟩ := hwinQ (refList n)
        ⟨refList_nodup n, refList_toFinset n⟩
      exact List.ne_nil_of_mem hp
    obtain ⟨q0, Q', hQeq⟩ := List.exists_cons_of_ne_nil hQne
    have hpair0 : (q0 :: Q').Pairwise (· < ·) := by rw [← hQeq]; exact hQpair
    have hbound0 : ∀ p ∈ q0 :: Q',
        p + n ≤ w.length ∧ IsPermWord n ((w.drop p).take n) := by
      intro p hp
      exact hQbound p (by rw [hQeq]; exact hp)
    obtain ⟨W, hWmem, -, hWw⟩ := hbuild Q' q0 hpair0 hbound0
    refine ⟨W, ?_, ?_⟩
    · intro v hv
      obtain ⟨p, hpQ, hpv⟩ := hwinQ v hv
      rw [← hpv]
      exact hWmem p (by rw [← hQeq]; exact hpQ)
    · have hlastQ : (q0 :: Q').getLast (List.cons_ne_nil _ _) + n ≤ w.length := by
        have hmem := List.getLast_mem (List.cons_ne_nil q0 Q')
        exact (hbound0 _ hmem).1
      show n + W.wtW ≤ w.length
      omega
theorem lam_le_S (n : ℕ) : Lam n ≤ S n := by
  have hne : {m | ∃ w : List ℕ, IsSuperperm n w ∧ w.length = m}.Nonempty :=
    ⟨(trivialSuperperm n).length, trivialSuperperm n,
      isSuperperm_trivialSuperperm n, rfl⟩
  refine le_csInf hne ?_
  rintro m ⟨w, hw, rfl⟩
  obtain ⟨W, hcov, hlen⟩ := superperm_gives_walk n w hw
  exact le_trans (Nat.sInf_le ⟨W, hcov, rfl⟩) hlen
theorem card_perm_rotClasses (n : ℕ) :
    {O : RotClass | ∃ w, IsPermWord n w ∧ rotClass w = O}.ncard =
      (n - 1).factorial := by
  have h1 : n + 1 - 1 - 1 = n - 1 := by omega
  rw [permClasses_eq_coe, Set.ncard_coe_finset, card_classesOf, Nat.card_Icc, h1]
theorem V_closed_rotation {n : ℕ} (L : MarkedLoop) (σ : List ℕ) (hσ : σ ∈ V n L) :
    rho σ ∈ V n L :=
  V_closed_rotate L hσ 1
theorem mem_V_genLoop (n : ℕ) (σ : List ℕ) (hσ : IsPermWord n σ) :
    σ ∈ V n (genLoop σ) := by
  refine ⟨hσ, ?_⟩
  show rotClass (σ.erase (σ.getLastD 0)) = rotClass σ.dropLast
  rw [erase_getLastD hσ.nodup]
theorem card_V (n : ℕ) (hn : 2 ≤ n) (L : MarkedLoop) (hL : IsMarkedLoop n L) :
    (V n L).ncard = n * (n - 1) := by
  classical
  obtain ⟨u₀, hu₀K⟩ := Quotient.exists_rep L.2
  have hu₀K' : rotClass u₀ = L.2 := hu₀K
  have hu₀ : u₀.Nodup ∧ u₀.toFinset = Finset.Icc 1 n \ {L.1} := hL.2 u₀ hu₀K'
  have hαIcc : L.1 ∈ Finset.Icc 1 n := hL.1
  have hlen : u₀.length = n - 1 := by
    rw [← List.toFinset_card_of_nodup hu₀.1, hu₀.2, Finset.sdiff_singleton_eq_erase,
      Finset.card_erase_of_mem hαIcc, Nat.card_Icc]
    omega
  have hαu₀ : L.1 ∉ u₀ := by
    intro h
    rw [← List.mem_toFinset, hu₀.2] at h
    simp at h
  set f : ℕ × ℕ → List ℕ :=
    fun p => (u₀.rotate p.1).take p.2 ++ L.1 :: (u₀.rotate p.1).drop p.2 with hf
  have huk : ∀ k : ℕ, (u₀.rotate k).Nodup ∧ (u₀.rotate k).length = n - 1 ∧
      L.1 ∉ u₀.rotate k ∧ (u₀.rotate k).toFinset = Finset.Icc 1 n \ {L.1} := by
    intro k
    refine ⟨(List.rotate_perm u₀ k).nodup_iff.mpr hu₀.1,
      by rw [List.length_rotate]; exact hlen, ?_, ?_⟩
    · intro h
      exact hαu₀ ((List.rotate_perm u₀ k).mem_iff.mp h)
    · rw [List.toFinset_eq_of_perm _ _ (List.rotate_perm u₀ k), hu₀.2]
  have hfperm : ∀ p : ℕ × ℕ, f p ~ L.1 :: u₀.rotate p.1 := by
    intro p
    show (u₀.rotate p.1).take p.2 ++ L.1 :: (u₀.rotate p.1).drop p.2 ~ _
    calc (u₀.rotate p.1).take p.2 ++ L.1 :: (u₀.rotate p.1).drop p.2
        ~ L.1 :: ((u₀.rotate p.1).take p.2 ++ (u₀.rotate p.1).drop p.2) :=
          List.perm_middle
      _ = L.1 :: u₀.rotate p.1 := by rw [List.take_append_drop]
  have hfisPerm : ∀ p : ℕ × ℕ, IsPermWord n (f p) := by
    intro p
    obtain ⟨hnd, hlen', hnotmem, hfin⟩ := huk p.1
    constructor
    · exact (hfperm p).nodup_iff.mpr (List.nodup_cons.mpr ⟨hnotmem, hnd⟩)
    · rw [List.toFinset_eq_of_perm _ _ (hfperm p), List.toFinset_cons, hfin,
        Finset.sdiff_singleton_eq_erase, Finset.insert_erase hαIcc]
  have hferase : ∀ p : ℕ × ℕ, (f p).erase L.1 = u₀.rotate p.1 := by
    intro p
    obtain ⟨hnd, hlen', hnotmem, hfin⟩ := huk p.1
    show ((u₀.rotate p.1).take p.2 ++ L.1 :: (u₀.rotate p.1).drop p.2).erase L.1 = _
    rw [List.erase_append_right _ (fun h => hnotmem (List.mem_of_mem_take h)),
      List.erase_cons_head, List.take_append_drop]
  have hfmem : ∀ p ∈ (Finset.range (n - 1)) ×ˢ (Finset.range n), f p ∈ V n L := by
    intro p _
    refine ⟨hfisPerm p, ?_⟩
    rw [hferase p, ← hu₀K']
    exact (rotClass_eq_iff.mpr ⟨p.1, rfl⟩).symm
  have himage : V n L = ↑(((Finset.range (n - 1)) ×ˢ (Finset.range n)).image f) := by
    ext σ
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
      Finset.mem_range]
    constructor
    · rintro ⟨hσ, hσK⟩
      have hασ : L.1 ∈ σ := by
        rw [← List.mem_toFinset, hσ.toFinset_eq]
        exact hαIcc
      obtain ⟨t, r, hsplit⟩ := List.append_of_mem hασ
      have hnd : σ.Nodup := hσ.nodup
      rw [hsplit, List.nodup_append] at hnd
      have hαt : L.1 ∉ t := by
        intro h
        exact hnd.2.2 L.1 h L.1 (List.mem_cons_self) rfl
      have herase2 : σ.erase L.1 = t ++ r := by
        rw [hsplit, List.erase_append_right _ hαt, List.erase_cons_head]
      have hclass : rotClass (t ++ r) = rotClass u₀ := by
        rw [← herase2, hσK, hu₀K']
      obtain ⟨m, hm⟩ := rotClass_eq_iff.mp hclass.symm
      have hlenpos : 0 < u₀.length := by omega
      have hrot : u₀.rotate (m % u₀.length) = t ++ r := by
        rw [List.rotate_mod]
        exact hm
      have hjlen : t.length + 1 + r.length = n := by
        have := hσ.length
        rw [hsplit] at this
        simp at this
        omega
      refine ⟨(m % u₀.length, t.length), ⟨by rw [← hlen]; exact Nat.mod_lt _ hlenpos,
        by omega⟩, ?_⟩
      show (u₀.rotate (m % u₀.length)).take t.length ++
        L.1 :: (u₀.rotate (m % u₀.length)).drop t.length = σ
      rw [hrot, List.take_left, List.drop_left, hsplit]
    · rintro ⟨p, hp, rfl⟩
      exact hfmem p (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp.1,
        Finset.mem_range.mpr hp.2⟩)
  have hinj : Set.InjOn f ↑((Finset.range (n - 1)) ×ˢ (Finset.range n)) := by
    rintro ⟨k, j⟩ hp ⟨k', j'⟩ hp' heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hp hp'
    have hkk' : k = k' := by
      have he := congrArg (fun l => l.erase L.1) heq
      simp only [hferase ⟨k, j⟩, hferase ⟨k', j'⟩] at he
      exact rotate_injOn_lt hu₀.1 (by omega) (by omega) he
    subst hkk'
    have hjj' : j = j' := by
      obtain ⟨hnd, hlen', hnotmem, -⟩ := huk k
      exact insert_pos_inj hnotmem (by omega) (by omega) heq
    rw [hjj']
  rw [himage, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj,
    Finset.card_product, Finset.card_range, Finset.card_range]
  rw [Nat.mul_comm]
theorem vert_mem_activeLoop {n : ℕ} (W : Walk n) (t : ℕ) (ht : t < W.numVerts) :
    W.vert t ∈ V n (W.activeLoop t) := by
  suffices h : ∀ s, s < W.numVerts → W.vert s ∈ V n (W.activeLoop s) from h t ht
  intro s
  induction s with
  | zero =>
    intro hs
    exact mem_V_genLoop n _ (W.isPerm _ (by
      rw [W.vert_eq_getElem hs]; exact List.getElem_mem _))
  | succ s ih =>
    intro hs
    have hs' : s < W.numVerts := by omega
    have hperm1 : IsPermWord n (W.vert (s + 1)) := W.isPerm _ (by
      rw [W.vert_eq_getElem hs]; exact List.getElem_mem _)
    have hperm0 : IsPermWord n (W.vert s) := W.isPerm _ (by
      rw [W.vert_eq_getElem hs']; exact List.getElem_mem _)
    show W.vert (s + 1) ∈ V n (if 2 ≤ wt n (W.vert s) (W.vert (s + 1)) then
      genLoop (W.vert (s + 1)) else W.activeLoop s)
    split_ifs with hw
    · exact mem_V_genLoop n _ hperm1
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · have h1 : W.vert (s + 1) = [] := List.length_eq_zero_iff.mp hperm1.length
        have h2 : W.vert s = [] := List.length_eq_zero_iff.mp hperm0.length
        rw [h1, ← h2]
        exact ih hs'
      · have hw1 : wt n (W.vert s) (W.vert (s + 1)) = 1 := by
          have := (wt_spec hn (le_of_eq hperm0.length) (v := W.vert (s + 1))).1
          omega
        rw [eq_rho_of_wt_one hn hperm0 hperm1 hw1]
        exact V_closed_rotation _ _ (ih hs')
theorem covering_loops_lower {n : ℕ} (W : Walk n) (hW : W.Covering) :
    (n - 2).factorial ≤ W.vStat := by
  classical
  rcases Nat.lt_or_ge n 2 with hn | hn
  ·
    have h1 : (n - 2).factorial = 1 := by
      have h2 : n - 2 = 0 := by omega
      rw [h2]
      rfl
    rw [h1]
    have hpos : 0 < W.vStat := by
      rw [Walk.vStat, Set.ncard_pos W.entered_finite]
      exact ⟨W.activeLoop 0, 0, W.numVerts_pos, rfl⟩
    omega
  ·
    have hcov : {w | IsPermWord n w} ⊆ ⋃ L ∈ W.entered_finite.toFinset, V n L := by
      intro w hw
      obtain ⟨t, ht, hvt⟩ : ∃ t, t < W.numVerts ∧ W.vert t = w := by
        obtain ⟨i, hi, hiw⟩ := List.getElem_of_mem (hW w hw)
        exact ⟨i, hi, by rw [W.vert_eq_getElem hi, hiw]⟩
      simp only [Set.mem_iUnion, exists_prop, Set.Finite.mem_toFinset]
      exact ⟨W.activeLoop t, ⟨t, ht, rfl⟩, by rw [← hvt]; exact vert_mem_activeLoop W t ht⟩
    have hbound := ncard_le_sum_of_cover W.entered_finite.toFinset (V n) hcov
      (fun L _ => (permWords_finite n).subset (fun σ hσ => hσ.1))
    have hsum : ∑ L ∈ W.entered_finite.toFinset, (V n L).ncard =
        W.vStat * (n * (n - 1)) := by
      rw [Finset.sum_congr rfl (fun L hL => card_V n hn L
        (W.isMarkedLoop_of_entered (by omega) (W.entered_finite.mem_toFinset.mp hL)))]
      rw [Finset.sum_const, smul_eq_mul]
      congr 1
      rw [Walk.vStat, Set.ncard_eq_toFinset_card _ W.entered_finite]
    rw [ncard_permWords, hsum] at hbound
    have hfact : n.factorial = (n - 2).factorial * (n * (n - 1)) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      simp only [Nat.add_sub_cancel]
      have e1 : m + 2 - 1 = m + 1 := by omega
      rw [e1, Nat.factorial_succ (m + 1), Nat.factorial_succ m]
      ring
    rw [hfact] at hbound
    exact Nat.le_of_mul_le_mul_right hbound (Nat.mul_pos (by omega) (by omega))
theorem hpv_monovariant {n : ℕ} (hn : 1 ≤ n) (W : Walk n) :
    W.pStat + W.cStat + W.vStat ≤ W.wtW + 2 :=
  W.monovariant_of_pos hn
theorem covering_pStat {n : ℕ} (W : Walk n) (hW : W.Covering) :
    W.pStat = n.factorial := by
  have hset : {w | w ∈ W.verts} = {w | IsPermWord n w} := by
    ext w
    exact ⟨fun h => W.isPerm w h, fun h => hW w h⟩
  rw [Walk.pStat, hset, ncard_permWords]
theorem covering_cStat {n : ℕ} (W : Walk n) (hW : W.Covering) :
    (n - 1).factorial - 1 ≤ W.cStat := by
  classical
  have hsub : {O : RotClass | ∃ w, IsPermWord n w ∧ rotClass w = O} \
      {rotClass (W.verts.getLast W.ne)} ⊆ {O | W.Completed O} := by
    rintro O ⟨⟨w₀, hw₀, rfl⟩, hOne⟩
    intro w hw
    have hwperm : IsPermWord n w :=
      isPermWord_of_isRotated hw₀ (rotClass_eq_iff.mp hw).symm
    have hwverts : w ∈ W.verts := hW w hwperm
    conv at hwverts => rw [← List.dropLast_append_getLast W.ne]
    rw [List.mem_append] at hwverts
    rcases hwverts with h | h
    · exact h
    · rw [List.mem_singleton] at h
      refine absurd ?_ hOne
      rw [← hw, h]
      exact Set.mem_singleton _
  have hle : ({O : RotClass | ∃ w, IsPermWord n w ∧ rotClass w = O} \
      {rotClass (W.verts.getLast W.ne)}).ncard ≤ W.cStat :=
    Set.ncard_le_ncard hsub W.completed_finite
  have hcard := card_perm_rotClasses n
  by_cases hmem : rotClass (W.verts.getLast W.ne) ∈
      {O : RotClass | ∃ w, IsPermWord n w ∧ rotClass w = O}
  · rw [Set.ncard_sdiff_singleton_of_mem hmem, hcard] at hle
    exact hle
  · rw [Set.sdiff_singleton_eq_self hmem, hcard] at hle
    omega
theorem hpv_lower_bound (n : ℕ) : HPV n ≤ Lam n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : HPV 0 = 0 := by decide
    omega
  · have hne : {m | ∃ W : Walk n, W.Covering ∧ W.len = m}.Nonempty := by
      obtain ⟨W, hW⟩ := covering_walk_exists n
      exact ⟨W.len, W, hW, rfl⟩
    obtain ⟨W, hWcov, hWlen⟩ := Nat.sInf_mem hne
    change W.len = Lam n at hWlen
    have h1 := hpv_monovariant hn W
    have hp := covering_pStat W hWcov
    have hc := covering_cStat W hWcov
    have hv := covering_loops_lower W hWcov
    have hfp := n.factorial_pos
    have hfc := (n - 1).factorial_pos
    have hfv := (n - 2).factorial_pos
    have hlen : W.len = n + W.wtW := rfl
    unfold HPV
    omega
end Coeff2
namespace RegistrySuper
private def label {n : Nat} (i : Fin n) : Nat := i.val+1
private theorem toOneBased {n : Nat} (s : List (Fin n))
    (cover : LeapsInBounds.Superpermutation.IsSuperpermutation n s) : Coeff2.IsSuperperm n (s.map label) := by
  intro w hw
  have card := List.toFinset_card_of_nodup hw.1
  rw [hw.2,Nat.card_Icc] at card
  have len : w.length=n := by omega
  have mem (i : Fin n) : w[i.val]'(by omega) ∈ Finset.Icc 1 n := by
    rw [←hw.2]
    exact List.mem_toFinset.mpr (List.getElem_mem ..)
  let g (i : Fin n) : Fin n := ⟨w[i.val]'(by omega)-1,by
    have bounds := Finset.mem_Icc.mp (mem i)
    omega⟩
  have restore (i : Fin n) : label (g i)=w[i.val]'(by omega) := by
    have bounds := Finset.mem_Icc.mp (mem i)
    change w[i.val]-1+1=w[i.val]
    omega
  have inject : Function.Injective g := by
    intro x y eq
    have same := congrArg label eq
    rw [restore,restore] at same
    have ord := (List.Nodup.getElem_inj_iff hw.1).mp same
    exact Fin.ext ord
  let p := Equiv.ofBijective g ⟨inject,Finite.surjective_of_injective inject⟩
  have order : (List.ofFn p).map label = w := by
    apply List.ext_getElem
    · simp [len]
    · intro i h₁ h₂
      simp only [List.getElem_map,List.getElem_ofFn]
      exact restore ⟨i,by omega⟩
  rw [←order]
  exact (cover p).map label
private theorem minLe {n : Nat} (s : List (Fin n))
    (hs : LeapsInBounds.Superpermutation.IsSuperpermutation n s) : Coeff2.S n ≤ s.length := by
  exact Nat.sInf_le (show ∃ w, Coeff2.IsSuperperm n w ∧ w.length=s.length from
    ⟨s.map label,toOneBased s hs,by simp⟩)
end RegistrySuper
theorem Bounds.superperm_general : Bounds.superperm_general.Statement := by
  intro n s cover
  have generic := (Coeff2.hpv_lower_bound (n+2)).trans ((Coeff2.lam_le_S (n+2)).trans (RegistrySuper.minLe s cover))
  convert generic using 1 <;> simp [Coeff2.HPV] <;> omega
