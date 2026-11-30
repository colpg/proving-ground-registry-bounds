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
noncomputable def eStat (W : Walk n) : ℤ :=
  (W.wtW : ℤ) + 2 - (W.pStat + W.cStat + W.vStat)
noncomputable def rStat (W : Walk n) : ℤ :=
  (W.cStat : ℤ) - (((n - 1).factorial : ℤ) - 1)
noncomputable def ellStat (W : Walk n) : ℤ :=
  (W.vStat : ℤ) - ((n - 2).factorial : ℤ)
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
noncomputable def numFE (W : Walk n) : ℕ := {t | W.IsFirstEntryTime t}.ncard
noncomputable def tauIdx (W : Walk n) : ℕ → ℕ
  | 0 => 0
  | i + 1 => sInf {t | W.IsFirstEntryTime t ∧ tauIdx W i < t}
noncomputable def Efe (W : Walk n) (i : ℕ) : MarkedLoop :=
  W.activeLoop (W.tauIdx i)
noncomputable def xEntry (W : Walk n) (i : ℕ) : List ℕ :=
  W.vert (W.tauIdx i)
noncomputable def tauLoop (W : Walk n) (L : MarkedLoop) : ℕ :=
  sInf {t | t < W.numVerts ∧ W.activeLoop t = L}
noncomputable def EnteredBefore (W : Walk n) (t : ℕ) (L : MarkedLoop) : Prop :=
  ∃ s < t, W.activeLoop s = L
end Walk
def Msucc (n : ℕ) (x : List ℕ) : List ℕ :=
  let α := x.getLastD 0
  let w := (x.erase α).rotate (n - 2)
  w.drop 2 ++ [w.getD 1 0, w.getD 0 0, α]
def rideAnchor (n : ℕ) (x : List ℕ) : ℕ → List ℕ
  | 0 => x
  | h + 1 => door ((rideAnchor n x h).rotate (n - 1))
def ride (n : ℕ) (x : List ℕ) (h r : ℕ) : List ℕ :=
  (rideAnchor n x h).rotate r
namespace Walk
noncomputable def IsBreak (W : Walk n) (j : ℕ) : Prop :=
  j + 1 < W.numFE ∧ W.xEntry (j + 1) ≠ Msucc n (W.xEntry j)
noncomputable def breakSet (W : Walk n) : Set ℕ := {j | W.IsBreak j}
noncomputable def Pset (W : Walk n) : Set ℕ :=
  {i | i + 1 < W.numVerts ∧ 0 < W.defect i}
noncomputable def MeetsP (W : Walk n) (j : ℕ) : Prop :=
  ∃ i ∈ W.Pset, W.tauIdx j ≤ i ∧ i < W.tauIdx (j + 1)
noncomputable def AmeetSet (W : Walk n) : Set ℕ :=
  {j ∈ W.breakSet | W.MeetsP j}
noncomputable def A0Set (W : Walk n) : Set ℕ :=
  W.breakSet \ W.AmeetSet
end Walk
end Coeff2
namespace Coeff2
open List
variable {n : ℕ}
def Incident (n : ℕ) (O : RotClass) (L : MarkedLoop) : Prop :=
  ∀ w, rotClass w = O → w ∈ V n L
namespace Walk
def OmegaSet (W : Walk n) (O : RotClass) : Set MarkedLoop :=
  {L | W.Entered L ∧ Incident n O L}
noncomputable def mu (W : Walk n) (O : RotClass) : ℕ := (W.OmegaSet O).ncard
noncomputable def Dset (W : Walk n) : Set RotClass := {O | 2 ≤ W.mu O}
noncomputable def qStat (W : Walk n) : ℕ := ∑ᶠ O ∈ W.Dset, (W.mu O - 1)
noncomputable def sVisit (W : Walk n) (O : RotClass) : ℕ :=
  sInf {t | t < W.numVerts ∧ rotClass (W.vert t) = O}
noncomputable def Fowner (W : Walk n) (O : RotClass) : MarkedLoop :=
  genLoop (W.vert (W.sVisit O))
noncomputable def PreEntryOwner (W : Walk n) (O : RotClass) (L : MarkedLoop) : Prop :=
  L ∈ W.OmegaSet O ∧ ∃ t < W.tauLoop L, rotClass (W.vert t) = O
noncomputable def chargeSet (W : Walk n) (j : ℕ) : Set (RotClass × MarkedLoop) :=
  {s | s.1 ∈ W.Dset ∧ Incident n s.1 s.2 ∧
    (s.2 = W.Efe j ∨ s.2 = W.Efe (j + 1)) ∧
    (s.2 = W.Efe (j + 1) → s.2 ≠ W.Fowner s.1)}
noncomputable def Charged (W : Walk n) (j : ℕ) : Prop :=
  (W.chargeSet j).Nonempty
noncomputable def charge (W : Walk n) (j : ℕ) : RotClass × MarkedLoop :=
  letI := Classical.dec (W.chargeSet j).Nonempty
  if h : (W.chargeSet j).Nonempty then
    (WellOrderingRel.isWellOrder (α := RotClass × MarkedLoop)).wf.min
      (W.chargeSet j) h
  else (rotClass [], (0, rotClass []))
noncomputable def LeftCharge (W : Walk n) (j : ℕ) : Prop :=
  (W.charge j).2 = W.Efe j
noncomputable def RightCharge (W : Walk n) (j : ℕ) : Prop :=
  (W.charge j).2 = W.Efe (j + 1)
noncomputable def Gset (W : Walk n) : Set ℕ :=
  {j ∈ W.A0Set | W.Charged j}
noncomputable def Bset (W : Walk n) : Set ℕ :=
  W.A0Set \ W.Gset
noncomputable def FreshWindow (W : Walk n) (j : ℕ) : Prop :=
  ∀ t < W.tauIdx j, W.vert t ∉ V n (W.Efe j)
noncomputable def IsSwitchAt (W : Walk n) (j i : ℕ) : Prop :=
  W.tauIdx j ≤ i ∧ i + 1 < W.tauIdx (j + 1) ∧ W.vert i ∈ V n (W.Efe j) ∧
    wt n (W.vert i) (W.vert (i + 1)) = 2 ∧ W.vert (i + 1) ≠ rho (W.vert i) ∧
    (W.vert (i + 1)).getLastD 0 ≠ (W.Efe j).1
noncomputable def SwitchFree (W : Walk n) (j : ℕ) : Prop :=
  ∀ i, ¬ W.IsSwitchAt j i
noncomputable def FullWindow (W : Walk n) (j : ℕ) : Prop :=
  W.tauIdx (j + 1) - W.tauIdx j = n * (n - 1)
noncomputable def ShortWindow (W : Walk n) (j : ℕ) : Prop :=
  W.tauIdx (j + 1) - W.tauIdx j < n * (n - 1)
noncomputable def IncidentSlot (W : Walk n) (s : RotClass × MarkedLoop) : Prop :=
  s.1 ∈ W.Dset ∧ W.Entered s.2 ∧ Incident n s.1 s.2
noncomputable def Gfiber (W : Walk n) (s : RotClass × MarkedLoop) : Set ℕ :=
  {j ∈ W.Gset | W.charge j = s}
noncomputable def Cstat (W : Walk n) : ℕ :=
  {s | W.IncidentSlot s ∧ s.2 ≠ W.Fowner s.1 ∧ (W.Gfiber s).ncard = 2}.ncard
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
theorem wt_rho {n : ℕ} {u : List ℕ} (hn : 1 ≤ n) (hu : IsPermWord n u) :
    wt n u (rho u) = 1 := by
  have hlen : u.length = n := hu.length
  have h1 : u.drop 1 = (rho u).take (n - 1) := by
    rw [rho, List.rotate_eq_drop_append_take (by omega),
      List.take_left' (by rw [List.length_drop]; omega)]
  have h2 := wt_le (le_refl 1) (by omega) h1
  have h3 := (wt_spec (u := u) (v := rho u) hn (by omega)).1
  omega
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
theorem rotate_last {n : ℕ} (u : List ℕ) (α : ℕ) (hu : u.length = n - 1) :
    (u ++ [α]).rotate (n - 1) = α :: u := by
  rw [List.rotate_eq_drop_append_take
      (by simp only [List.length_append, hu, List.length_cons, List.length_nil]; omega),
    List.drop_left' hu, List.take_left' hu]
  rfl
theorem msucc_step {n : ℕ} (c b α : ℕ) (T' : List ℕ)
    (hlen : (c :: T').length = n - 2) (hnd : ((c :: T') ++ [b, α]).Nodup) :
    Msucc n ((c :: T') ++ [b, α]) = (T' ++ [c]) ++ [b, α] := by
  have hsplit : (c :: T') ++ [b, α] = ((c :: T') ++ [b]) ++ [α] := by simp
  have hgl : ((c :: T') ++ [b, α]).getLastD 0 = α := by
    rw [hsplit]; exact List.getLastD_concat
  have herase : ((c :: T') ++ [b, α]).erase α = (c :: T') ++ [b] := by
    have h1 := erase_getLastD hnd
    rw [hgl] at h1
    rw [h1, hsplit, List.dropLast_concat]
  have hblen : ((c :: T') ++ [b]).length = (n - 2) + 1 := by
    simp only [List.length_append, hlen, List.length_cons, List.length_nil]
  have hrot : ((c :: T') ++ [b]).rotate (n - 2) = b :: c :: T' := by
    rw [List.rotate_eq_drop_append_take (by omega),
      List.drop_left' hlen, List.take_left' hlen]
    rfl
  simp only [Msucc, hgl, herase, hrot]
  simp [List.getD]
theorem door_anchor {n : ℕ} (u : List ℕ) (α : ℕ) (hu : u.length = n - 1)
    (hune : u ≠ []) :
    door ((u ++ [α]).rotate (n - 1)) = u.rotate 1 ++ [α] := by
  rw [rotate_last u α hu]
  obtain ⟨c, T', rfl⟩ := List.exists_cons_of_ne_nil hune
  rw [door]
  simp [List.getD]
theorem rideAnchor_eq_all {n : ℕ} (hn : 2 ≤ n) {x : List ℕ} (hx : IsPermWord n x)
    (h : ℕ) :
    rideAnchor n x h = ((x.erase (x.getLastD 0)).rotate h) ++ [x.getLastD 0] := by
  have hxne : x ≠ [] := hx.ne_nil (by omega)
  have hu : (x.erase (x.getLastD 0)).length = n - 1 := by
    rw [erase_getLastD hx.nodup, List.length_dropLast, hx.length]
  have hxeq : x = x.erase (x.getLastD 0) ++ [x.getLastD 0] := by
    rw [erase_getLastD hx.nodup]
    rcases List.eq_nil_or_concat x with h0 | ⟨l, a, h0⟩
    · exact absurd h0 hxne
    · rw [h0, List.concat_eq_append, List.dropLast_concat, List.getLastD_concat]
  induction h with
  | zero => rw [List.rotate_zero, rideAnchor, ← hxeq]
  | succ h ih =>
    rw [rideAnchor, ih, door_anchor _ _ (by rw [List.length_rotate]; exact hu)
        (by intro h0; rw [← List.length_eq_zero_iff, List.length_rotate] at h0; omega),
      List.rotate_rotate]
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
theorem Walk.firstEntry_zero {n : ℕ} (W : Walk n) : W.IsFirstEntryTime 0 :=
  ⟨W.numVerts_pos, fun s hs => absurd hs (Nat.not_lt_zero s)⟩
theorem Walk.firstEntrySet_finite {n : ℕ} (W : Walk n) :
    (Set.ofPred W.IsFirstEntryTime).Finite :=
  (Set.finite_Iio W.numVerts).subset (fun _ ht => ht.1)
theorem Walk.numFE_eq_card {n : ℕ} (W : Walk n) :
    W.numFE = W.firstEntrySet_finite.toFinset.card := by
  show (Set.ofPred W.IsFirstEntryTime).ncard = _
  rw [Set.ncard_eq_toFinset_card _ W.firstEntrySet_finite]
theorem Walk.tauIdx_eq_nth {n : ℕ} (W : Walk n) :
    ∀ i, i < W.numFE → W.tauIdx i = Nat.nth W.IsFirstEntryTime i := by
  intro i
  induction i with
  | zero =>
    intro _
    show (0 : ℕ) = _
    rw [Nat.nth_zero_of_zero W.firstEntry_zero]
  | succ i ih =>
    intro hi
    have hii : i < W.numFE := by omega
    have hcard : i + 1 < W.firstEntrySet_finite.toFinset.card := by
      rw [← W.numFE_eq_card]; exact hi
    show sInf {t | W.IsFirstEntryTime t ∧ W.tauIdx i < t} = _
    rw [ih hii]
    conv_rhs => rw [Nat.nth_eq_sInf]
    apply congrArg sInf
    ext x
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨hpx, hlt⟩
      refine ⟨hpx, fun k hk => ?_⟩
      rcases Nat.lt_or_eq_of_le (by omega : k ≤ i) with h | h
      · exact lt_trans (Nat.nth_lt_nth_of_lt_card W.firstEntrySet_finite h
          (by omega)) hlt
      · subst h; exact hlt
    · rintro ⟨hpx, hall⟩
      exact ⟨hpx, hall i (Nat.lt_succ_self i)⟩
theorem Walk.isFirstEntry_tauIdx {n : ℕ} (W : Walk n) {i : ℕ} (hi : i < W.numFE) :
    W.IsFirstEntryTime (W.tauIdx i) := by
  rw [W.tauIdx_eq_nth i hi]
  exact Nat.nth_mem_of_lt_card W.firstEntrySet_finite
    (by rw [← W.numFE_eq_card]; exact hi)
theorem Walk.tauIdx_lt_tauIdx {n : ℕ} (W : Walk n) {i k : ℕ} (hik : i < k)
    (hk : k < W.numFE) : W.tauIdx i < W.tauIdx k := by
  rw [W.tauIdx_eq_nth i (by omega), W.tauIdx_eq_nth k hk]
  exact Nat.nth_lt_nth_of_lt_card W.firstEntrySet_finite hik
    (by rw [← W.numFE_eq_card]; exact hk)
theorem Walk.tauIdx_le_tauIdx {n : ℕ} (W : Walk n) {i k : ℕ} (hik : i ≤ k)
    (hk : k < W.numFE) : W.tauIdx i ≤ W.tauIdx k := by
  rcases Nat.lt_or_eq_of_le hik with h | h
  · exact le_of_lt (W.tauIdx_lt_tauIdx h hk)
  · subst h; exact le_refl _
theorem Walk.entered_eq_image {n : ℕ} (W : Walk n) :
    {L | W.Entered L} = W.activeLoop '' (Set.ofPred W.IsFirstEntryTime) := by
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
theorem Walk.activeLoop_injOn_firstEntries {n : ℕ} (W : Walk n) :
    Set.InjOn W.activeLoop (Set.ofPred W.IsFirstEntryTime) := by
  rintro t ht t' ht' heq
  by_contra hne
  rcases Nat.lt_or_ge t t' with h | h
  · exact ht'.2 t h heq
  · exact ht.2 t' (by omega) heq.symm
theorem Walk.activeLoop_firstEntry {n : ℕ} (W : Walk n) (t : ℕ)
    (ht : W.IsFirstEntryTime t) : W.activeLoop t = genLoop (W.vert t) := by
  cases t with
  | zero => rfl
  | succ t =>
    rw [Walk.activeLoop]
    split_ifs with h
    · rfl
    · exfalso
      apply ht.2 t (Nat.lt_succ_self t)
      rw [Walk.activeLoop]
      simp [if_neg h]
theorem Walk.entered_finite {n : ℕ} (W : Walk n) : {L | W.Entered L}.Finite := by
  rw [W.entered_eq_image]
  exact W.firstEntrySet_finite.image _
theorem Walk.omega_finite {n : ℕ} (W : Walk n) (O : RotClass) :
    (W.OmegaSet O).Finite :=
  W.entered_finite.subset (fun _ hL => hL.1)
theorem Walk.vert_isPerm {n : ℕ} (W : Walk n) {t : ℕ} (ht : t < W.numVerts) :
    IsPermWord n (W.vert t) :=
  W.isPerm _ (by rw [W.vert_eq_getElem ht]; exact List.getElem_mem _)
theorem Walk.sVisit_spec {n : ℕ} (W : Walk n) {O : RotClass}
    (hne : {t | t < W.numVerts ∧ rotClass (W.vert t) = O}.Nonempty) :
    W.sVisit O < W.numVerts ∧ rotClass (W.vert (W.sVisit O)) = O :=
  Nat.sInf_mem hne
theorem Walk.sVisit_le {n : ℕ} (W : Walk n) {O : RotClass} {t : ℕ}
    (ht : t < W.numVerts) (hO : rotClass (W.vert t) = O) : W.sVisit O ≤ t :=
  Nat.sInf_le ⟨ht, hO⟩
theorem Walk.activeLoop_sVisit {n : ℕ} (W : Walk n) {O : RotClass}
    (hne : {t | t < W.numVerts ∧ rotClass (W.vert t) = O}.Nonempty) :
    W.activeLoop (W.sVisit O) = genLoop (W.vert (W.sVisit O)) := by
  obtain ⟨hlt, hcls⟩ := W.sVisit_spec hne
  rcases hval : W.sVisit O with _ | s
  · rfl
  · rw [hval] at hlt hcls
    show (if 2 ≤ wt n (W.vert s) (W.vert (s + 1)) then genLoop (W.vert (s + 1))
      else W.activeLoop s) = genLoop (W.vert (s + 1))
    split_ifs with hw
    · rfl
    · exfalso
      have hperm1 : IsPermWord n (W.vert (s + 1)) := W.vert_isPerm hlt
      have hperm0 : IsPermWord n (W.vert s) := W.vert_isPerm (by omega)
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have h1 : W.vert (s + 1) = [] := List.length_eq_zero_iff.mp hperm1.length
        have h2 : W.vert 0 = [] :=
          List.length_eq_zero_iff.mp (W.vert_isPerm W.numVerts_pos).length
        have h0mem : (0 : ℕ) ∈ {t | t < W.numVerts ∧ rotClass (W.vert t) = O} :=
          ⟨W.numVerts_pos, by rw [h2, ← h1]; exact hcls⟩
        have hle : W.sVisit O ≤ 0 := Nat.sInf_le h0mem
        omega
      · have hw1 : wt n (W.vert s) (W.vert (s + 1)) = 1 := by
          have := (wt_spec hn (le_of_eq hperm0.length) (v := W.vert (s + 1))).1
          omega
        have hrho := eq_rho_of_wt_one hn hperm0 hperm1 hw1
        have hcls' : rotClass (W.vert s) = O := by
          rw [← hcls, hrho]
          exact rotClass_eq_iff.mpr ⟨1, rfl⟩
        have hle : W.sVisit O ≤ s := Nat.sInf_le ⟨by omega, hcls'⟩
        omega
theorem Walk.tauLoop_spec {n : ℕ} (W : Walk n) {L : MarkedLoop} (hL : W.Entered L) :
    W.tauLoop L < W.numVerts ∧ W.activeLoop (W.tauLoop L) = L :=
  Nat.sInf_mem (s := {t | t < W.numVerts ∧ W.activeLoop t = L}) hL
theorem Walk.tauLoop_le {n : ℕ} (W : Walk n) {L : MarkedLoop} {t : ℕ}
    (ht : t < W.numVerts) (hact : W.activeLoop t = L) : W.tauLoop L ≤ t :=
  Nat.sInf_le ⟨ht, hact⟩
theorem Walk.tauLoop_Efe {n : ℕ} (W : Walk n) {i : ℕ} (hi : i < W.numFE) :
    W.tauLoop (W.Efe i) = W.tauIdx i := by
  have hFE := W.isFirstEntry_tauIdx hi
  apply le_antisymm
  · exact W.tauLoop_le hFE.1 rfl
  · by_contra hcon
    push_neg at hcon
    obtain ⟨h1, h2⟩ := W.tauLoop_spec ⟨W.tauIdx i, hFE.1, rfl⟩
    exact hFE.2 _ hcon h2
theorem Walk.charge_mem {n : ℕ} (W : Walk n) {j : ℕ} (h : (W.chargeSet j).Nonempty) :
    W.charge j ∈ W.chargeSet j := by
  unfold Walk.charge
  split
  next hpos => exact WellFounded.min_mem _ _ hpos
  next hneg => exact absurd h hneg
theorem Walk.gfiber_lt_numFE {n : ℕ} (W : Walk n) {s : RotClass × MarkedLoop} {j : ℕ}
    (hj : j ∈ W.Gfiber s) : j + 1 < W.numFE :=
  hj.1.1.1.1
theorem Walk.gfiber_finite {n : ℕ} (W : Walk n) (s : RotClass × MarkedLoop) :
    (W.Gfiber s).Finite :=
  (Set.finite_Iio W.numFE).subset (fun j hj => by
    have := W.gfiber_lt_numFE hj
    simp only [Set.mem_Iio]
    omega)
end Coeff2
namespace Coeff2
open List
variable {n : ℕ}
theorem Walk.properStep {W : Walk n} {i : ℕ} (hi : i + 1 < W.numVerts) :
    ProperStep n (W.vert i) (W.vert (i + 1)) := by
  have h := W.chain.getElem i hi
  rwa [W.vert_eq_getElem (by omega), W.vert_eq_getElem hi]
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
theorem improper_rotate_two {u : List ℕ} (hn : 2 ≤ n) (hu : IsPermWord n u)
    (hw : wt n u (u.rotate 2) = 2) : Improper n u (u.rotate 2) := by
  refine ⟨1, le_refl 1, by omega, ?_⟩
  have hulen : u.length = n := hu.length
  have hover : overlapWord n u (u.rotate 2) = u ++ u.take 2 := by
    unfold overlapWord
    rw [hw]
    congr 1
    rw [List.rotate_eq_drop_append_take (by omega : 2 ≤ u.length),
      List.drop_append_of_le_length (by rw [List.length_drop]; omega),
      List.drop_eq_nil_of_le (by rw [List.length_drop]; omega),
      List.nil_append]
  rw [hover]
  have hwin : ((u ++ u.take 2).drop 1).take n = u.rotate 1 := by
    rw [List.drop_append_of_le_length (by omega),
      List.rotate_eq_drop_append_take (by omega : 1 ≤ u.length)]
    rw [List.take_append]
    congr 1
    · rw [List.take_of_length_le (by rw [List.length_drop]; omega)]
    · rw [List.length_drop, hulen]
      have h2 : n - (n - 1) = 1 := by omega
      rw [h2, List.take_take]
      norm_num
  rw [hwin]
  exact isPermWord_rotate hu 1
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
theorem wt_eq_zero_of_n_zero (u v : List ℕ) : wt 0 u v = 0 := by
  have hempty : {d | 1 ≤ d ∧ d ≤ 0 ∧ u.drop d = v.take (0 - d)} = ∅ := by
    ext d
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    omega
  rw [wt, hempty, Nat.sInf_empty]
theorem le_n_of_wt_eq {u v : List ℕ} {w : ℕ} (hu : IsPermWord n u)
    (hw : wt n u v = w) (hwpos : 1 ≤ w) : w ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [wt_eq_zero_of_n_zero] at hw
    omega
  · have := (wt_spec (u := u) (v := v) hn (le_of_eq hu.length)).2.1
    omega
theorem isRotated_concat_inj {u u' : List ℕ} {α : ℕ} (hnd : (u ++ [α]).Nodup)
    (hr : (u ++ [α]) ~r (u' ++ [α])) : u = u' := by
  obtain ⟨k, hk⟩ := hr
  have hlen : u'.length = u.length := by
    have h := congrArg List.length hk
    simp at h
    omega
  have hm : (u ++ [α]).length = u.length + 1 := by simp
  have hmpos : 0 < (u ++ [α]).length := by simp
  have hk' : (u ++ [α]).rotate (k % (u.length + 1)) = u' ++ [α] := by
    rw [← hm, List.rotate_mod]
    exact hk
  have hKlt : k % (u.length + 1) < u.length + 1 := Nat.mod_lt _ (by omega)
  have hα : α ∉ u := by
    rw [List.nodup_append] at hnd
    intro hmem
    exact hnd.2.2 α hmem α (List.mem_singleton_self α) rfl
  have e1 := congrArg (fun l => l[u.length]?) hk'
  rw [List.getElem?_rotate (by simp : u.length < (u ++ [α]).length), hm] at e1
  have hr1 : (u' ++ [α])[u.length]? = some α := by
    rw [← hlen, List.getElem?_append_right (le_refl _)]
    simp
  rw [hr1] at e1
  set j := (u.length + k % (u.length + 1)) % (u.length + 1) with hj
  have hjlt : j < u.length + 1 := Nat.mod_lt _ (by omega)
  have hju : j = u.length := by
    by_contra hne
    have hjlt' : j < u.length := by omega
    rw [List.getElem?_append_left hjlt', List.getElem?_eq_getElem hjlt'] at e1
    have : u[j]'hjlt' = α := Option.some_inj.mp e1
    exact hα (this ▸ List.getElem_mem hjlt')
  have hK0 : k % (u.length + 1) = 0 := by
    rw [hj] at hju
    rcases Nat.lt_or_ge (u.length + k % (u.length + 1)) (u.length + 1) with hc | hc
    · rw [Nat.mod_eq_of_lt hc] at hju
      omega
    · rw [Nat.mod_eq_sub_mod hc,
        Nat.mod_eq_of_lt (by omega : u.length + k % (u.length + 1) - (u.length + 1)
          < u.length + 1)] at hju
      omega
  rw [hK0, List.rotate_zero] at hk'
  exact List.append_cancel_right hk'
theorem Walk.door_of_wt_two {W : Walk n} {i : ℕ} (hi : i + 1 < W.numVerts)
    (hw : wt n (W.vert i) (W.vert (i + 1)) = 2) : W.vert (i + 1) = door (W.vert i) := by
  have hu : IsPermWord n (W.vert i) := W.vert_isPerm (by omega)
  have hv : IsPermWord n (W.vert (i + 1)) := W.vert_isPerm hi
  have hn2 : 2 ≤ n := le_n_of_wt_eq hu hw (by omega)
  have hover : (W.vert i).drop 2 = (W.vert (i + 1)).take (n - 2) := by
    have := (wt_spec (u := W.vert i) (v := W.vert (i + 1)) (by omega)
      (le_of_eq hu.length)).2.2
    rwa [hw] at this
  rcases wt_two_word_cases hn2 hu hv hover with hrot | hdoor
  · exfalso
    apply W.properStep hi
    rw [hrot] at hw ⊢
    exact improper_rotate_two hn2 hu hw
  · exact hdoor
theorem mem_V_genLoop_rho {σ : List ℕ} (hn : 2 ≤ n) (hσ : IsPermWord n σ) :
    σ ∈ V n (genLoop (rho σ)) := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil (hσ.ne_nil (by omega))
  obtain ⟨b, s, rfl⟩ : ∃ b s, t = b :: s := by
    rcases t with _ | ⟨b, s⟩
    · have := hσ.length; simp at this; omega
    · exact ⟨b, s, rfl⟩
  have hrho : rho (a :: b :: s) = (b :: s) ++ [a] := by
    show (a :: b :: s).rotate 1 = _
    simp
  refine ⟨hσ, ?_⟩
  rw [hrho]
  show rotClass ((a :: b :: s).erase (((b :: s) ++ [a]).getLastD 0)) =
    rotClass (((b :: s) ++ [a]).dropLast)
  rw [List.getLastD_concat, List.dropLast_concat, List.erase_cons_head]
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
theorem permClasses_finite (n : ℕ) :
    {O : RotClass | ∃ w, IsPermWord n w ∧ rotClass w = O}.Finite := by
  rw [permClasses_eq_coe]
  exact (classesOf (Finset.Icc 1 n)).finite_toSet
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
theorem incident_of_mem {O : RotClass} {L : MarkedLoop} (w : List ℕ)
    (hw : rotClass w = O) (hmem : w ∈ V n L) : Incident n O L := by
  intro w' hw'
  obtain ⟨k, rfl⟩ := rotClass_eq_iff.mp (hw.trans hw'.symm)
  exact V_closed_rotate L hmem k
theorem card_incident_orbits (hn : 2 ≤ n) {L : MarkedLoop} (hL : IsMarkedLoop n L) :
    {O | Incident n O L}.ncard = n - 1 := by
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
  set g : ℕ → RotClass := fun k => rotClass (u₀.rotate k ++ [L.1]) with hg
  have hα_k : ∀ k : ℕ, L.1 ∉ u₀.rotate k :=
    fun k h => hαu₀ ((List.rotate_perm u₀ k).mem_iff.mp h)
  have hndk : ∀ k : ℕ, (u₀.rotate k ++ [L.1]).Nodup := by
    intro k
    rw [List.nodup_append]
    refine ⟨(List.rotate_perm u₀ k).nodup_iff.mpr hu₀.1, List.nodup_singleton _, ?_⟩
    intro y hy z hz
    rw [List.mem_singleton] at hz
    subst hz
    intro hyz
    exact hα_k k (hyz ▸ hy)
  have hmemV : ∀ k : ℕ, u₀.rotate k ++ [L.1] ∈ V n L := by
    intro k
    have hfin : (u₀.rotate k ++ [L.1]).toFinset = Finset.Icc 1 n := by
      rw [List.toFinset_append, List.toFinset_eq_of_perm _ _ (List.rotate_perm u₀ k),
        hu₀.2]
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
      rw [Finset.sdiff_singleton_eq_erase]
      ext x
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro (⟨-, hx⟩ | rfl)
        · exact hx
        · exact hαIcc
      · intro hx
        by_cases hxα : x = L.1
        · exact Or.inr hxα
        · exact Or.inl ⟨hxα, hx⟩
    refine ⟨⟨hndk k, hfin⟩, ?_⟩
    rw [List.erase_append_right _ (hα_k k), List.erase_cons_head, List.append_nil]
    rw [← hu₀K']
    exact (rotClass_eq_iff.mpr ⟨k, rfl⟩).symm
  have hset : {O | Incident n O L} = ↑((Finset.range (n - 1)).image g) := by
    ext O
    simp only [Set.mem_setOf_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_range]
    constructor
    · intro hO
      obtain ⟨w₀, hw₀⟩ := Quotient.exists_rep O
      have hw₀' : rotClass w₀ = O := hw₀
      have hw₀V : w₀ ∈ V n L := hO w₀ hw₀'
      have hw₀perm := hw₀V.1
      have hαw : L.1 ∈ w₀ := by
        rw [← List.mem_toFinset, hw₀perm.toFinset_eq]
        exact hαIcc
      obtain ⟨t, r, rfl⟩ := List.append_of_mem hαw
      have hsplit : t ++ L.1 :: r = (t ++ [L.1]) ++ r := by simp
      have htlen : (t ++ [L.1]).length = t.length + 1 := by simp
      have hrot : (t ++ L.1 :: r).rotate (t.length + 1) = (r ++ t) ++ [L.1] := by
        rw [hsplit, List.rotate_eq_drop_append_take (by
          rw [List.length_append, htlen]; omega),
          List.drop_left' htlen, List.take_left' htlen, List.append_assoc]
      have hVrot : (r ++ t) ++ [L.1] ∈ V n L := by
        have := V_closed_rotate L hw₀V (t.length + 1)
        rwa [hrot] at this
      have hαrt : L.1 ∉ r ++ t := by
        have hnd := hVrot.1.nodup
        rw [List.nodup_append] at hnd
        intro h
        exact hnd.2.2 L.1 h L.1 (List.mem_singleton_self _) rfl
      have hclass : rotClass (r ++ t) = rotClass u₀ := by
        have h2 := hVrot.2
        rw [List.erase_append_right _ hαrt, List.erase_cons_head, List.append_nil] at h2
        rw [h2, hu₀K']
      obtain ⟨m, hm⟩ := rotClass_eq_iff.mp hclass.symm
      have hpos : 0 < u₀.length := by omega
      refine ⟨m % u₀.length, by rw [← hlen]; exact Nat.mod_lt _ hpos, ?_⟩
      show rotClass (u₀.rotate (m % u₀.length) ++ [L.1]) = O
      rw [List.rotate_mod, hm, ← hrot, ← hw₀']
      exact (rotClass_eq_iff.mpr ⟨t.length + 1, rfl⟩).symm
    · rintro ⟨k, hk, rfl⟩
      exact incident_of_mem _ rfl (hmemV k)
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn, Finset.card_range]
  intro k hk k' hk' heq
  rw [Finset.mem_coe, Finset.mem_range] at hk hk'
  have heq' : u₀.rotate k = u₀.rotate k' :=
    isRotated_concat_inj (hndk k) (rotClass_eq_iff.mp heq)
  exact rotate_injOn_lt hu₀.1 (by omega) (by omega) heq'
theorem Walk.dset_subset_permClasses {W : Walk n} :
    W.Dset ⊆ {O : RotClass | ∃ w, IsPermWord n w ∧ rotClass w = O} := by
  intro O hO
  have h2 : 2 ≤ W.mu O := hO
  have hne : (W.OmegaSet O).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [Walk.mu, h, Set.ncard_empty] at h2
    omega
  obtain ⟨L, -, hinc⟩ := hne
  obtain ⟨w, hw⟩ := Quotient.exists_rep O
  have hw' : rotClass w = O := hw
  exact ⟨w, (hinc w hw').1, hw'⟩
theorem Walk.dset_finite (W : Walk n) : W.Dset.Finite :=
  (permClasses_finite n).subset W.dset_subset_permClasses
theorem Walk.qStat_eq_sum (W : Walk n) :
    W.qStat = ∑ O ∈ W.dset_finite.toFinset, (W.mu O - 1) := by
  rw [Walk.qStat, finsum_mem_eq_finite_toFinset_sum _ W.dset_finite]
theorem Walk.one_le_mu_of_mem {W : Walk n} {O : RotClass} {L : MarkedLoop}
    (hL : L ∈ W.OmegaSet O) : 1 ≤ W.mu O := by
  rw [Walk.mu, Nat.one_le_iff_ne_zero]
  intro h0
  rw [Set.ncard_eq_zero (W.omega_finite O)] at h0
  rw [h0] at hL
  exact hL
noncomputable def Walk.blockStart (W : Walk n) (i : ℕ) : ℕ :=
  sSup {s | s ≤ i ∧ (s = 0 ∨ W.IsBreak (s - 1))}
theorem Walk.blockStart_spec (W : Walk n) (i : ℕ) :
    W.blockStart i ≤ i ∧ (W.blockStart i = 0 ∨ W.IsBreak (W.blockStart i - 1)) := by
  have hne : {s | s ≤ i ∧ (s = 0 ∨ W.IsBreak (s - 1))}.Nonempty :=
    ⟨0, Nat.zero_le i, Or.inl rfl⟩
  have hfin : {s | s ≤ i ∧ (s = 0 ∨ W.IsBreak (s - 1))}.Finite :=
    (Set.finite_Iic i).subset (fun s hs => hs.1)
  exact hne.csSup_mem hfin
theorem Walk.le_blockStart (W : Walk n) {i s : ℕ} (hs : s ≤ i)
    (hbr : s = 0 ∨ W.IsBreak (s - 1)) : s ≤ W.blockStart i := by
  have hfin : {s | s ≤ i ∧ (s = 0 ∨ W.IsBreak (s - 1))}.Finite :=
    (Set.finite_Iic i).subset (fun s hs => hs.1)
  exact le_csSup hfin.bddAbove ⟨hs, hbr⟩
theorem Walk.blockStart_no_break (W : Walk n) {i j : ℕ}
    (hj1 : W.blockStart i ≤ j) (hj2 : j < i) : ¬ W.IsBreak j := by
  intro hbr
  have h := W.le_blockStart (i := i) (s := j + 1) (by omega)
    (Or.inr (by simpa using hbr))
  omega
theorem Walk.breakSet_finite (W : Walk n) : W.breakSet.Finite :=
  (Set.finite_Iio W.numFE).subset (fun j hj => by
    have := hj.1
    simp only [Set.mem_Iio]
    omega)
theorem Walk.numFE_add_le (W : Walk n) (m : ℕ)
    (hrun : ∀ i, i < W.numFE → i - W.blockStart i ≤ m)
    (SB : Finset ℕ) (hSBbr : ∀ b ∈ SB, W.IsBreak b ∧ (b = 0 ∨ W.IsBreak (b - 1))) :
    W.numFE + SB.card * m ≤ (W.breakSet.ncard + 1) * (m + 1) := by
  classical
  set A1 : Finset ℕ := insert 0 ((W.breakSet_finite.toFinset).image (· + 1)) with hA1
  have hmaps : ∀ i ∈ Finset.range W.numFE, W.blockStart i ∈ A1 := by
    intro i _
    obtain ⟨-, h0 | hbr⟩ := W.blockStart_spec i
    · rw [h0]
      exact Finset.mem_insert_self _ _
    · rcases Nat.eq_zero_or_pos (W.blockStart i) with h0 | hpos
      · rw [h0]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨W.blockStart i - 1, W.breakSet_finite.mem_toFinset.mpr hbr, by omega⟩)
  have hcount := Finset.card_eq_sum_card_fiberwise (f := W.blockStart)
    (s := Finset.range W.numFE) (t := A1) hmaps
  rw [Finset.card_range] at hcount
  have hfib : ∀ b ∈ A1,
      ((Finset.range W.numFE).filter (fun i => W.blockStart i = b)).card ≤ m + 1 := by
    intro b _
    have hsub : (Finset.range W.numFE).filter (fun i => W.blockStart i = b) ⊆
        Finset.Icc b (b + m) := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      rw [Finset.mem_Icc]
      have h1 := (W.blockStart_spec i).1
      have h2 := hrun i hi.1
      have h3 := hi.2
      omega
    calc ((Finset.range W.numFE).filter (fun i => W.blockStart i = b)).card
        ≤ (Finset.Icc b (b + m)).card := Finset.card_le_card hsub
      _ = m + 1 := by rw [Nat.card_Icc]; omega
  have hfibSB : ∀ b ∈ SB,
      ((Finset.range W.numFE).filter (fun i => W.blockStart i = b)).card ≤ 1 := by
    intro b hb
    rw [Finset.card_le_one]
    have hkey : ∀ x ∈ (Finset.range W.numFE).filter (fun i => W.blockStart i = b),
        x = b := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_range] at hx
      by_contra hxb
      have hlt : b < x := by
        have := (W.blockStart_spec x).1
        omega
      exact W.blockStart_no_break (le_of_eq hx.2) hlt (hSBbr b hb).1
    intro i hi j hj
    rw [hkey i hi, hkey j hj]
  have hSBsub : SB ⊆ A1 := by
    intro b hb
    rcases Nat.eq_zero_or_pos b with h0 | hpos
    · rw [h0]
      exact Finset.mem_insert_self _ _
    · rcases (hSBbr b hb).2 with h0 | hbr
      · omega
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨b - 1, W.breakSet_finite.mem_toFinset.mpr hbr, by omega⟩)
  have hA1card : A1.card ≤ W.breakSet.ncard + 1 := by
    calc A1.card ≤ ((W.breakSet_finite.toFinset).image (· + 1)).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ W.breakSet_finite.toFinset.card + 1 := by
          have := Finset.card_image_le (f := (· + 1)) (s := W.breakSet_finite.toFinset)
          omega
      _ = W.breakSet.ncard + 1 := by
          rw [Set.ncard_eq_toFinset_card _ W.breakSet_finite]
  have hsdcard : (A1 \ SB).card = A1.card - SB.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSBsub]
  have hSBle : SB.card ≤ A1.card := Finset.card_le_card hSBsub
  calc W.numFE + SB.card * m
      = (∑ b ∈ A1 \ SB, ((Finset.range W.numFE).filter
            (fun i => W.blockStart i = b)).card +
         ∑ b ∈ SB, ((Finset.range W.numFE).filter
            (fun i => W.blockStart i = b)).card) + SB.card * m := by
        rw [Finset.sum_sdiff hSBsub, ← hcount]
    _ ≤ ((A1 \ SB).card * (m + 1) + SB.card * 1) + SB.card * m := by
        have h1 := Finset.sum_le_card_nsmul (A1 \ SB)
          (fun b => ((Finset.range W.numFE).filter (fun i => W.blockStart i = b)).card)
          (m + 1) (fun b hb => hfib b (Finset.mem_sdiff.mp hb).1)
        have h2 := Finset.sum_le_card_nsmul SB
          (fun b => ((Finset.range W.numFE).filter (fun i => W.blockStart i = b)).card)
          1 (fun b hb => hfibSB b hb)
        simp only [smul_eq_mul] at h1 h2
        omega
    _ = A1.card * (m + 1) := by
        rw [hsdcard, Nat.mul_one]
        have : (A1.card - SB.card) * (m + 1) + SB.card * (m + 1) = A1.card * (m + 1) := by
          rw [← Nat.add_mul]
          congr 1
          omega
        rw [← this]
        ring
    _ ≤ (W.breakSet.ncard + 1) * (m + 1) := Nat.mul_le_mul_right _ hA1card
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
theorem Walk.A0_lt_numFE {W : Walk n} {j : ℕ} (hj : j ∈ W.A0Set) : j + 1 < W.numFE :=
  hj.1.1
theorem Walk.A0_not_meetsP {W : Walk n} {j : ℕ} (hj : j ∈ W.A0Set) : ¬ W.MeetsP j :=
  fun h => hj.2 ⟨hj.1, h⟩
theorem Walk.tauIdx_lt_numVerts {W : Walk n} {i : ℕ} (hi : i < W.numFE) :
    W.tauIdx i < W.numVerts := (W.isFirstEntry_tauIdx hi).1
theorem eq_of_isPermWord_le_one (hn : n ≤ 1) {u v : List ℕ}
    (hu : IsPermWord n u) (hv : IsPermWord n v) : u = v := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [List.length_eq_zero_iff.mp hu.length, List.length_eq_zero_iff.mp hv.length]
  · have hn1 : n = 1 := by omega
    subst hn1
    have key : ∀ w : List ℕ, IsPermWord 1 w → w = [1] := by
      intro w hw
      obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil (hw.ne_nil (le_refl 1))
      have ht : t = [] := by
        have := hw.length
        simp only [List.length_cons] at this
        exact List.length_eq_zero_iff.mp (by omega)
      subst ht
      have ha : a = 1 := by
        have := hw.toFinset_eq
        simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] at this
        have hmem : a ∈ Finset.Icc 1 1 := by rw [← this]; simp
        simp at hmem
        exact hmem
      rw [ha]
    rw [key u hu, key v hv]
theorem Walk.two_le_n_of_lt_numFE {W : Walk n} {j : ℕ} (hj : j + 1 < W.numFE) :
    2 ≤ n := by
  by_contra hlt
  push_neg at hlt
  have hj0 : j < W.numFE := by omega
  have hFE1 := W.isFirstEntry_tauIdx hj
  have hFE0 := W.isFirstEntry_tauIdx hj0
  have hltτ : W.tauIdx j < W.tauIdx (j + 1) := W.tauIdx_lt_tauIdx (Nat.lt_succ_self j) hj
  apply hFE1.2 (W.tauIdx j) hltτ
  obtain ⟨s, -, hs2, hs3⟩ := W.activeLoop_eq_genLoop (W.tauIdx j) hFE0.1
  obtain ⟨s', -, hs2', hs3'⟩ := W.activeLoop_eq_genLoop (W.tauIdx (j + 1)) hFE1.1
  rw [hs3, hs3',
    eq_of_isPermWord_le_one (by omega) (W.vert_isPerm hs2) (W.vert_isPerm hs2')]
theorem Walk.defect_eq_zero_of_A0 {W : Walk n} (hn : 1 ≤ n) {j i : ℕ}
    (hj : j ∈ W.A0Set) (hia : W.tauIdx j ≤ i) (hib : i < W.tauIdx (j + 1))
    (hi : i + 1 < W.numVerts) : W.defect i = 0 := by
  have hnm := W.A0_not_meetsP hj
  have hle : W.defect i ≤ 0 := by
    by_contra hpos
    push_neg at hpos
    exact hnm ⟨i, ⟨hi, hpos⟩, hia, hib⟩
  have := W.defect_nonneg_of_pos hn hi
  omega
theorem Walk.no_firstEntry_between {W : Walk n} {j t : ℕ}
    (h1 : W.tauIdx j < t) (h2 : t < W.tauIdx (j + 1)) : ¬ W.IsFirstEntryTime t := by
  intro hFE
  have hle : W.tauIdx (j + 1) ≤ t := Nat.sInf_le ⟨hFE, h1⟩
  omega
theorem Walk.dv_zero_of_internal {W : Walk n} {j i : ℕ}
    (hia : W.tauIdx j ≤ i) (hib : i + 1 < W.tauIdx (j + 1)) (hi : i + 1 < W.numVerts) :
    W.dv i = 0 := by
  rcases W.dv_cases hi with ⟨h, -⟩ | ⟨-, hnone⟩
  · exact h
  · exfalso
    exact W.no_firstEntry_between (by omega) hib
      ⟨hi, fun s hs => hnone s (by omega)⟩
theorem Walk.two_le_wt_into_firstEntry {W : Walk n} {t : ℕ}
    (ht : W.IsFirstEntryTime (t + 1)) : 2 ≤ wt n (W.vert t) (W.vert (t + 1)) := by
  by_contra hlt
  apply ht.2 t (Nat.lt_succ_self t)
  show W.activeLoop t = W.activeLoop (t + 1)
  rw [show W.activeLoop (t + 1) =
    (if 2 ≤ wt n (W.vert t) (W.vert (t + 1)) then genLoop (W.vert (t + 1))
      else W.activeLoop t) from rfl, if_neg hlt]
theorem Walk.defect_ne_zero_of_internal_completed {W : Walk n} (hn : 1 ≤ n) {j i : ℕ}
    (hia : W.tauIdx j ≤ i) (hib : i + 1 < W.tauIdx (j + 1)) (hi : i + 1 < W.numVerts)
    (hcomp : (W.pre i).Completed (rotClass (W.vert i))) : W.defect i ≠ 0 := by
  intro h0
  have hi0 : i < W.numVerts := by omega
  have hu : IsPermWord n (W.vert i) := W.vert_isPerm hi0
  have hv : IsPermWord n (W.vert (i + 1)) := W.vert_isPerm hi
  have hdc : W.dc i = 0 := by
    by_contra hne
    have hdc1 : W.dc i = 1 := by
      have h1 := W.dc_le_one hi
      have h2 := W.dc_nonneg hi
      omega
    have hfirst := (W.dc_eq_one_data hi hdc1).1
    have hmem := (W.completed_pre_iff hi0 _).mp hcomp (W.vert i) rfl
    obtain ⟨s, hs1, -, hs3⟩ := W.mem_take_vert.mp hmem
    exact hfirst s hs1 hs3
  have hdv : W.dv i = 0 := W.dv_zero_of_internal hia hib hi
  have hdp0 := W.dp_nonneg hi
  have hdp1 := W.dp_le_one hi
  have hw1 : 1 ≤ wt n (W.vert i) (W.vert (i + 1)) :=
    (wt_spec hn (le_of_eq hu.length) (v := W.vert (i + 1))).1
  have hweq : wt n (W.vert i) (W.vert (i + 1)) = 1 := by
    unfold Walk.defect at h0
    omega
  have hrho := eq_rho_of_wt_one hn hu hv hweq
  have hmem := (W.completed_pre_iff hi0 _).mp hcomp (rho (W.vert i))
    (rotClass_eq_iff.mpr ⟨1, rfl⟩).symm
  obtain ⟨s, hs1, -, hs3⟩ := W.mem_take_vert.mp hmem
  have hdp : W.dp i = 0 := W.dp_eq_zero (s := s) hi (by omega) (by rw [hs3, hrho])
  unfold Walk.defect at h0
  omega
theorem genLoop_door_of_getLastD (hn : 2 ≤ n) {σ : List ℕ} {L : MarkedLoop}
    (hσ : IsPermWord n σ) (hσL : σ ∈ V n L) (hlast : (door σ).getLastD 0 = L.1) :
    genLoop (door σ) = L := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil (hσ.ne_nil (by omega))
  obtain ⟨b, s, rfl⟩ : ∃ b s, t = b :: s := by
    rcases t with _ | ⟨b, s⟩
    · have := hσ.length; simp at this; omega
    · exact ⟨b, s, rfl⟩
  have hdoor : door (a :: b :: s) = (s ++ [b]) ++ [a] := by
    show (a :: b :: s).drop 2 ++ [(a :: b :: s).getD 1 0, (a :: b :: s).getD 0 0] = _
    simp
  rw [hdoor, List.getLastD_concat] at hlast
  have hclass : rotClass (b :: s) = L.2 := by
    have h2 := hσL.2
    rw [← hlast] at h2
    rwa [List.erase_cons_head] at h2
  rw [hdoor]
  refine Prod.ext ?_ ?_
  · show ((s ++ [b]) ++ [a]).getLastD 0 = L.1
    rw [List.getLastD_concat]
    exact hlast
  · show rotClass ((s ++ [b]) ++ [a]).dropLast = L.2
    rw [List.dropLast_concat, ← hclass]
    exact Quotient.sound (List.IsRotated.symm ⟨1, by simp⟩)
theorem isPermWord_rideAnchor (hn : 2 ≤ n) {x : List ℕ} (hx : IsPermWord n x) (h : ℕ) :
    IsPermWord n (rideAnchor n x h) := by
  rw [rideAnchor_eq_all hn hx h]
  have hxeq : x = x.erase (x.getLastD 0) ++ [x.getLastD 0] := by
    rw [erase_getLastD hx.nodup]
    rcases List.eq_nil_or_concat x with h0 | ⟨l, b, h0⟩
    · exact absurd h0 (hx.ne_nil (by omega))
    · rw [h0, List.concat_eq_append, List.dropLast_concat, List.getLastD_concat]
  have hperm : (x.erase (x.getLastD 0)).rotate h ++ [x.getLastD 0] ~ x := by
    conv_rhs => rw [hxeq]
    exact (List.rotate_perm _ h).append_right _
  exact isPermWord_iff_perm_refList.mpr
    (hperm.trans (isPermWord_iff_perm_refList.mp hx))
theorem ride_mem_V (hn : 2 ≤ n) {x : List ℕ} (hx : IsPermWord n x) (h r : ℕ) :
    ride n x h r ∈ V n (genLoop x) := by
  have hanchor : rideAnchor n x h ∈ V n (genLoop x) := by
    refine ⟨isPermWord_rideAnchor hn hx h, ?_⟩
    show rotClass ((rideAnchor n x h).erase (x.getLastD 0)) = rotClass x.dropLast
    have hα : x.getLastD 0 ∉ (x.erase (x.getLastD 0)).rotate h := by
      intro hmem
      have h2 := (List.rotate_perm _ h).mem_iff.mp hmem
      exact ((hx.nodup.mem_erase_iff).mp h2).1 rfl
    rw [rideAnchor_eq_all hn hx h, List.erase_append_right _ hα,
      List.erase_cons_head, List.append_nil, erase_getLastD hx.nodup]
    exact (rotClass_eq_iff.mpr ⟨h, rfl⟩).symm
  exact V_closed_rotate _ hanchor r
theorem rotClass_ride (n : ℕ) (x : List ℕ) (h r : ℕ) :
    rotClass (ride n x h r) = rotClass (rideAnchor n x h) :=
  (rotClass_eq_iff.mpr ⟨r, rfl⟩).symm
theorem rotClass_rideAnchor_ne (hn : 2 ≤ n) {x : List ℕ} (hx : IsPermWord n x)
    {h h' : ℕ} (hh : h < n - 1) (hh' : h' < n - 1) (hne : h ≠ h') :
    rotClass (rideAnchor n x h) ≠ rotClass (rideAnchor n x h') := by
  intro hcon
  obtain ⟨l, b, rfl⟩ : ∃ l b, x = l ++ [b] := by
    rcases List.eq_nil_or_concat x with h0 | ⟨l, b, h0⟩
    · exact absurd h0 (hx.ne_nil (by omega))
    · exact ⟨l, b, by rw [h0, List.concat_eq_append]⟩
  have herase : (l ++ [b]).erase ((l ++ [b]).getLastD 0) = l := by
    rw [erase_getLastD hx.nodup, List.dropLast_concat]
  rw [rideAnchor_eq_all hn hx h, rideAnchor_eq_all hn hx h', herase,
    List.getLastD_concat] at hcon
  have hllen : l.length = n - 1 := by
    have := hx.length
    simp at this
    omega
  have hnd := hx.nodup
  rw [List.nodup_append] at hnd
  have hbl : b ∉ l := fun hb => hnd.2.2 b hb b (List.mem_singleton_self b) rfl
  have hndrot : (l.rotate h ++ [b]).Nodup := by
    rw [List.nodup_append]
    refine ⟨(List.rotate_perm l h).nodup_iff.mpr hnd.1, List.nodup_singleton b, ?_⟩
    intro y hy z hz
    rw [List.mem_singleton] at hz
    subst hz
    intro hyb
    exact hbl ((List.rotate_perm l h).mem_iff.mp (hyb ▸ hy))
  have heq : l.rotate h = l.rotate h' :=
    isRotated_concat_inj hndrot (rotClass_eq_iff.mp hcon)
  exact hne (rotate_injOn_lt hnd.1 (by omega) (by omega) heq)
theorem ride_word_inj (hn : 2 ≤ n) {x : List ℕ} (hx : IsPermWord n x)
    {h r h' r' : ℕ} (hh : h < n - 1) (hh' : h' < n - 1) (hr : r < n) (hr' : r' < n)
    (heq : ride n x h r = ride n x h' r') : h = h' ∧ r = r' := by
  have hhe : h = h' := by
    by_contra hne
    exact rotClass_rideAnchor_ne hn hx hh hh' hne
      (by rw [← rotClass_ride n x h r, ← rotClass_ride n x h' r', heq])
  subst hhe
  refine ⟨rfl, ?_⟩
  have hnd : (rideAnchor n x h).Nodup := (isPermWord_rideAnchor hn hx h).nodup
  have hlen : (rideAnchor n x h).length = n := (isPermWord_rideAnchor hn hx h).length
  exact rotate_injOn_lt hnd (by rw [hlen]; exact hr) (by rw [hlen]; exact hr') heq
theorem rho_ride (n : ℕ) (x : List ℕ) (h r : ℕ) :
    rho (ride n x h r) = ride n x h (r + 1) := by
  show (ride n x h r).rotate 1 = _
  rw [ride, ride, List.rotate_rotate]
theorem rho_ride_top (hn : 2 ≤ n) {x : List ℕ} (hx : IsPermWord n x) (h : ℕ) :
    rho (ride n x h (n - 1)) = rideAnchor n x h := by
  rw [rho_ride]
  show (rideAnchor n x h).rotate (n - 1 + 1) = rideAnchor n x h
  have hlen : (rideAnchor n x h).length = n := (isPermWord_rideAnchor hn hx h).length
  have h2 : (rideAnchor n x h).rotate n = rideAnchor n x h := by
    have h3 := List.rotate_length (rideAnchor n x h)
    rwa [hlen] at h3
  rw [show n - 1 + 1 = n from by omega]
  exact h2
theorem door_ride_top (n : ℕ) (x : List ℕ) (h : ℕ) :
    door (ride n x h (n - 1)) = rideAnchor n x (h + 1) := rfl
theorem rideAnchor_wrap (hn : 2 ≤ n) {x : List ℕ} (hx : IsPermWord n x) :
    rideAnchor n x (n - 1) = x := by
  rw [rideAnchor_eq_all hn hx]
  have hlen : (x.erase (x.getLastD 0)).length = n - 1 := by
    rw [erase_getLastD hx.nodup, List.length_dropLast, hx.length]
  have h2 : (x.erase (x.getLastD 0)).rotate (n - 1) = x.erase (x.getLastD 0) := by
    have h3 := List.rotate_length (x.erase (x.getLastD 0))
    rwa [hlen] at h3
  rw [h2, erase_getLastD hx.nodup]
  rcases List.eq_nil_or_concat x with h0 | ⟨l, b, h0⟩
  · exact absurd h0 (hx.ne_nil (by omega))
  · rw [h0, List.concat_eq_append, List.dropLast_concat, List.getLastD_concat]
theorem exists_ride_of_rotClass (hn : 2 ≤ n) {x : List ℕ} (hx : IsPermWord n x)
    {w : List ℕ} {h : ℕ} (hw : rotClass w = rotClass (rideAnchor n x h)) :
    ∃ r < n, w = ride n x h r := by
  obtain ⟨k, hk⟩ := rotClass_eq_iff.mp hw.symm
  have hlen : (rideAnchor n x h).length = n := (isPermWord_rideAnchor hn hx h).length
  refine ⟨k % n, Nat.mod_lt _ (by omega), ?_⟩
  have hmod := List.rotate_mod (rideAnchor n x h) k
  rw [hlen] at hmod
  show w = (rideAnchor n x h).rotate (k % n)
  rw [← hk, ← hmod]
theorem mul_add_div_eq (hn : 0 < n) (h : ℕ) {k : ℕ} (hk : k < n) :
    (h * n + k) / n = h := by
  rw [show h * n + k = k + h * n from by omega,
    Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hk]
  omega
theorem mul_add_mod_eq (hn : 0 < n) (h : ℕ) {k : ℕ} (hk : k < n) :
    (h * n + k) % n = k := by
  rw [show h * n + k = k + h * n from by omega,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
theorem Walk.midorbit_next {W : Walk n} {j : ℕ} (hj : j ∈ W.A0Set)
    (hfresh : W.FreshWindow j) {o h r : ℕ} (ho : o = h * n + r) (hr : r < n - 1)
    (hh : h < n - 1) (hib : W.tauIdx j + o + 1 < W.tauIdx (j + 1))
    (hpin : ∀ m ≤ o, W.vert (W.tauIdx j + m) = ride n (W.xEntry j) (m / n) (m % n)) :
    W.vert (W.tauIdx j + o + 1) = ride n (W.xEntry j) h (r + 1) := by
  have hj1 : j + 1 < W.numFE := W.A0_lt_numFE hj
  have hn2 : 2 ≤ n := W.two_le_n_of_lt_numFE hj1
  have hb : W.tauIdx (j + 1) < W.numVerts := W.tauIdx_lt_numVerts hj1
  have hτ : W.tauIdx j < W.numVerts := W.tauIdx_lt_numVerts (by omega)
  have hx : IsPermWord n (W.xEntry j) := W.vert_isPerm hτ
  have hor : o = r + h * n := by omega
  have hdiv : o / n = h := by
    rw [hor, Nat.add_mul_div_right _ _ (by omega : 0 < n),
      Nat.div_eq_of_lt (by omega)]
    omega
  have hmod : o % n = r := by
    rw [hor, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hσ : W.vert (W.tauIdx j + o) = ride n (W.xEntry j) h r := by
    have h2 := hpin o (le_refl o)
    rwa [hdiv, hmod] at h2
  have hi1 : W.tauIdx j + o + 1 < W.numVerts := by omega
  have hd : W.defect (W.tauIdx j + o) = 0 :=
    W.defect_eq_zero_of_A0 (by omega) hj (by omega) (by omega) hi1
  have hdv : W.dv (W.tauIdx j + o) = 0 :=
    W.dv_zero_of_internal (by omega) hib hi1
  have hdc : W.dc (W.tauIdx j + o) = 0 := by
    by_contra hne
    have hdc1 : W.dc (W.tauIdx j + o) = 1 := by
      have h1 := W.dc_le_one hi1
      have h2 := W.dc_nonneg hi1
      omega
    obtain ⟨-, hothers⟩ := W.dc_eq_one_data hi1 hdc1
    have hlast_ne : ride n (W.xEntry j) h (n - 1) ≠ W.vert (W.tauIdx j + o) := by
      rw [hσ]
      intro hcon
      have := ride_word_inj hn2 hx hh hh (by omega) (by omega) hcon
      omega
    have hcls : rotClass (ride n (W.xEntry j) h (n - 1)) =
        rotClass (W.vert (W.tauIdx j + o)) := by
      rw [hσ, rotClass_ride, rotClass_ride]
    obtain ⟨s, hs, hsv⟩ := hothers _ hcls hlast_ne
    rcases Nat.lt_or_ge s (W.tauIdx j) with hsa | hsa
    ·
      have hEfe : W.Efe j = genLoop (W.xEntry j) :=
        W.activeLoop_firstEntry _ (W.isFirstEntry_tauIdx (by omega))
      apply hfresh s hsa
      rw [hEfe, hsv]
      exact ride_mem_V hn2 hx h (n - 1)
    ·
      have hm : s - W.tauIdx j ≤ o := by omega
      have hpins := hpin (s - W.tauIdx j) hm
      rw [show W.tauIdx j + (s - W.tauIdx j) = s from by omega] at hpins
      rw [hpins] at hsv
      have hbridge : (h + 1) * n = h * n + n := by ring
      have hle : (h + 1) * n ≤ n * (n - 1) := by
        have h4 := Nat.mul_le_mul_right n (show h + 1 ≤ n - 1 by omega)
        rwa [Nat.mul_comm (n - 1) n] at h4
      have hslt : s - W.tauIdx j < n * (n - 1) := by omega
      have hh2 : (s - W.tauIdx j) / n < n - 1 := Nat.div_lt_of_lt_mul hslt
      obtain ⟨heqh, heqr⟩ := ride_word_inj hn2 hx hh2 hh
        (Nat.mod_lt _ (by omega)) (by omega) hsv
      have hdm := Nat.div_add_mod (s - W.tauIdx j) n
      rw [heqh, heqr, Nat.mul_comm n h] at hdm
      omega
  have hu : IsPermWord n (W.vert (W.tauIdx j + o)) := W.vert_isPerm (by omega)
  have hv : IsPermWord n (W.vert (W.tauIdx j + o + 1)) := W.vert_isPerm hi1
  have hw1 : 1 ≤ wt n (W.vert (W.tauIdx j + o)) (W.vert (W.tauIdx j + o + 1)) :=
    (wt_spec (u := W.vert (W.tauIdx j + o)) (v := W.vert (W.tauIdx j + o + 1))
      (by omega) (le_of_eq hu.length)).1
  have hdp0 := W.dp_nonneg hi1
  have hdp1 := W.dp_le_one hi1
  have hweq : wt n (W.vert (W.tauIdx j + o)) (W.vert (W.tauIdx j + o + 1)) = 1 := by
    unfold Walk.defect at hd
    omega
  rw [eq_rho_of_wt_one (by omega) hu hv hweq, hσ, rho_ride]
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
theorem Walk.eStat_eq_defect_sum (W : Walk n) :
    W.eStat = ∑ i ∈ Finset.range (W.numVerts - 1), W.defect i := by
  have hpos := W.numVerts_pos
  have h := W.defect_sum_pre (W.numVerts - 1) (by omega)
  rw [h, W.wtW_pre_last, W.pStat_pre_last, W.cStat_pre_last, W.vStat_pre_last]
  unfold Walk.eStat
  push_cast
  ring
theorem Walk.pset_ncard_le_eStat (hn : 1 ≤ n) (W : Walk n) :
    (W.Pset.ncard : ℤ) ≤ W.eStat := by
  classical
  have hPeq : W.Pset =
      ↑((Finset.range (W.numVerts - 1)).filter (fun i => 0 < W.defect i)) := by
    ext i
    simp only [Walk.Pset, Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩
  rw [hPeq, Set.ncard_coe_finset, W.eStat_eq_defect_sum]
  calc (((Finset.range (W.numVerts - 1)).filter (fun i => 0 < W.defect i)).card : ℤ)
      = ∑ _i ∈ (Finset.range (W.numVerts - 1)).filter (fun i => 0 < W.defect i),
          (1 : ℤ) := by simp
    _ ≤ ∑ i ∈ (Finset.range (W.numVerts - 1)).filter (fun i => 0 < W.defect i),
          W.defect i :=
        Finset.sum_le_sum (fun i hi => by
          rw [Finset.mem_filter] at hi
          omega)
    _ ≤ ∑ i ∈ Finset.range (W.numVerts - 1), W.defect i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i hi _ => by
            rw [Finset.mem_range] at hi
            exact W.defect_nonneg_of_pos hn (by omega))
end Coeff2
namespace Coeff2
open List Walk
theorem properStep_iff_prop (n : ℕ) (u v : List ℕ) (hu : IsPermWord n u)
    (hv : IsPermWord n v) :
    ProperStep n u v ↔
      ∀ h, 1 ≤ h → h < wt n u v →
        ((v.drop (n - wt n u v)).take h).toFinset ≠ (u.take h).toFinset := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · constructor
    · intro _ h h1 h2
      rw [wt_eq_zero_of_n_zero] at h2
      omega
    · rintro _ ⟨h, hh1, hh2, -⟩
      rw [wt_eq_zero_of_n_zero] at hh2
      omega
  · obtain ⟨hd1, hdn, hover⟩ := wt_spec (u := u) (v := v) hn (le_of_eq hu.length)
    have hulen := hu.length
    have hvlen := hv.length
    have hwin : ∀ h, h ≤ n → ((overlapWord n u v).drop h).take n =
        u.drop h ++ (v.drop (n - wt n u v)).take h := by
      intro h hh
      show ((u ++ v.drop (n - wt n u v)).drop h).take n = _
      rw [List.drop_append_of_le_length (by omega : h ≤ u.length), List.take_append]
      congr 1
      · exact List.take_of_length_le (by rw [List.length_drop]; omega)
      · congr 1
        rw [List.length_drop, hulen]
        omega
    have hkey : ∀ h, 1 ≤ h → h < wt n u v →
        (IsPermWord n (((overlapWord n u v).drop h).take n) ↔
          ((v.drop (n - wt n u v)).take h).toFinset = (u.take h).toFinset) := by
      intro h hh1 hh2
      rw [hwin h (by omega)]
      have hdisj_ud : ∀ a, a ∈ u.take h → a ∈ u.drop h → False := by
        intro a ha1 ha2
        exact List.disjoint_take_drop hu.nodup (le_refl h) ha1 ha2
      have hndt : ((v.drop (n - wt n u v)).take h).Nodup :=
        (hv.nodup.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
      have hndu : (u.drop h).Nodup := hu.nodup.sublist (List.drop_sublist _ _)
      have hcup : (u.take h).toFinset ∪ (u.drop h).toFinset = Finset.Icc 1 n := by
        rw [← List.toFinset_append, List.take_append_drop]
        exact hu.toFinset_eq
      constructor
      · rintro ⟨hndw, hfinw⟩
        rw [List.toFinset_append] at hfinw
        have hdisj1 : Disjoint (u.drop h).toFinset
            ((v.drop (n - wt n u v)).take h).toFinset := by
          rw [Finset.disjoint_left]
          intro a ha1 ha2
          rw [List.mem_toFinset] at ha1 ha2
          rw [List.nodup_append] at hndw
          exact hndw.2.2 a ha1 a ha2 rfl
        have hdisj2 : Disjoint (u.drop h).toFinset (u.take h).toFinset := by
          rw [Finset.disjoint_left]
          intro a ha1 ha2
          rw [List.mem_toFinset] at ha1 ha2
          exact hdisj_ud a ha2 ha1
        have h1 : ((v.drop (n - wt n u v)).take h).toFinset =
            ((u.drop h).toFinset ∪ ((v.drop (n - wt n u v)).take h).toFinset) \
              (u.drop h).toFinset := (Finset.union_sdiff_cancel_left hdisj1).symm
        rw [h1, hfinw, ← hcup, Finset.union_comm]
        exact Finset.union_sdiff_cancel_left hdisj2
      · intro hfeq
        constructor
        · rw [List.nodup_append]
          refine ⟨hndu, hndt, ?_⟩
          intro a ha b hb hab
          subst hab
          have hmem : a ∈ (u.take h).toFinset := by
            rw [← hfeq, List.mem_toFinset]
            exact hb
          rw [List.mem_toFinset] at hmem
          exact hdisj_ud a hmem ha
        · rw [List.toFinset_append, hfeq, Finset.union_comm]
          exact hcup
    constructor
    · intro hproper h hh1 hh2 hcon
      exact hproper ⟨h, hh1, hh2, (hkey h hh1 hh2).mpr hcon⟩
    · rintro hne ⟨h, hh1, hh2, hperm⟩
      exact hne h hh1 hh2 ((hkey h hh1 hh2).mp hperm)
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
theorem eStat_nonneg {n : ℕ} (hn : 1 ≤ n) (W : Walk n) (hW : W.Covering) :
    0 ≤ W.eStat := by
  have h := hpv_monovariant hn W
  unfold Walk.eStat
  push_cast
  omega
theorem rStat_nonneg {n : ℕ} (W : Walk n) (hW : W.Covering) : 0 ≤ W.rStat := by
  have h := covering_cStat W hW
  have h1 := (n - 1).factorial_pos
  unfold Walk.rStat
  omega
theorem ellStat_nonneg {n : ℕ} (W : Walk n) (hW : W.Covering) : 0 ≤ W.ellStat := by
  have h := covering_loops_lower W hW
  unfold Walk.ellStat
  omega
theorem excess_identity {n : ℕ} (W : Walk n) (hW : W.Covering) :
    (W.len : ℤ) = HPV n + W.eStat + W.rStat + W.ellStat := by
  have hp := covering_pStat W hW
  have h3 : 3 ≤ n.factorial + (n - 1).factorial + (n - 2).factorial + n := by
    have h1 := n.factorial_pos
    have h2 := (n - 1).factorial_pos
    have h4 := (n - 2).factorial_pos
    omega
  have hHPV : (HPV n : ℤ) = (n.factorial : ℤ) + ((n - 1).factorial : ℤ) +
      ((n - 2).factorial : ℤ) + (n : ℤ) - 3 := by
    rw [HPV, Nat.cast_sub h3]
    push_cast
    ring
  rw [Walk.len]
  push_cast
  rw [hHPV, Walk.eStat, Walk.rStat, Walk.ellStat, hp]
  push_cast
  ring
theorem numFE_eq_vStat {n : ℕ} (W : Walk n) : W.numFE = W.vStat := by
  show (Set.ofPred W.IsFirstEntryTime).ncard = {L | W.Entered L}.ncard
  rw [W.entered_eq_image, Set.InjOn.ncard_image W.activeLoop_injOn_firstEntries]
theorem Efe_injective {n : ℕ} (W : Walk n) (i k : ℕ) (hi : i < W.numFE)
    (hk : k < W.numFE) (hik : i ≠ k) : W.Efe i ≠ W.Efe k := by
  intro heq
  have htne : W.tauIdx i ≠ W.tauIdx k := by
    rcases Nat.lt_or_ge i k with h | h
    · exact Nat.ne_of_lt (W.tauIdx_lt_tauIdx h hk)
    · exact Nat.ne_of_gt (W.tauIdx_lt_tauIdx (by omega) hi)
  exact htne (W.activeLoop_injOn_firstEntries (W.isFirstEntry_tauIdx hi)
    (W.isFirstEntry_tauIdx hk) heq)
theorem Efe_entered {n : ℕ} (W : Walk n) (i : ℕ) (hi : i < W.numFE) :
    W.Entered (W.Efe i) :=
  ⟨W.tauIdx i, (W.isFirstEntry_tauIdx hi).1, rfl⟩
theorem Efe_eq_genLoop_xEntry {n : ℕ} (W : Walk n) (i : ℕ) (hi : i < W.numFE) :
    W.Efe i = genLoop (W.xEntry i) :=
  W.activeLoop_firstEntry _ (W.isFirstEntry_tauIdx hi)
theorem msucc_period (n : ℕ) (hn : 3 ≤ n) (x : List ℕ) (hx : IsPermWord n x) :
    (Msucc n)^[n - 2] x = x := by
  obtain ⟨T, b, α, rfl⟩ : ∃ T b α, x = T ++ [b, α] := by
    rcases List.eq_nil_or_concat x with rfl | ⟨y, α, hy⟩
    · exact absurd hx.length (by simp; omega)
    · rcases List.eq_nil_or_concat y with rfl | ⟨T, b, hT⟩
      · rw [hy] at hx
        exact absurd hx.length (by simp; omega)
      · exact ⟨T, b, α, by rw [hy, hT]; simp⟩
  have hTlen : T.length = n - 2 := by
    have := hx.length
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  have key : ∀ j, (Msucc n)^[j] (T ++ [b, α]) = T.rotate j ++ [b, α] := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      have hrotlen : (T.rotate j).length = n - 2 := by
        rw [List.length_rotate]; exact hTlen
      obtain ⟨c, T', hcT⟩ := List.exists_cons_of_ne_nil (l := T.rotate j) (by
        intro h0
        rw [h0] at hrotlen
        simp at hrotlen
        omega)
      have hnd : ((c :: T') ++ [b, α]).Nodup := by
        rw [← hcT]
        exact ((List.rotate_perm T j).append_right [b, α]).nodup_iff.mpr hx.nodup
      rw [hcT, msucc_step c b α T' (by rw [← hcT]; exact hrotlen) hnd]
      have hnext : T' ++ [c] = T.rotate (j + 1) := by
        have h1 : (c :: T').rotate 1 = T' ++ [c] := by simp
        rw [← h1, ← hcT, List.rotate_rotate]
      rw [hnext]
  rw [key (n - 2), ← hTlen, List.rotate_length]
theorem canonical_run_le {n : ℕ} (W : Walk n) (hW : W.Covering) (hn : 3 ≤ n)
    (s t : ℕ) (hst : s ≤ t) (ht : t < W.numFE)
    (hrun : ∀ j, s ≤ j → j < t → W.xEntry (j + 1) = Msucc n (W.xEntry j)) :
    t - s + 1 ≤ n - 2 := by
  by_contra hcon
  push_neg at hcon
  have hiter : ∀ k, k ≤ n - 2 → W.xEntry (s + k) = (Msucc n)^[k] (W.xEntry s) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', ← ih (by omega)]
      exact hrun (s + k) (by omega) (by omega)
  have hxs : IsPermWord n (W.xEntry s) :=
    W.vert_isPerm (W.isFirstEntry_tauIdx (by omega : s < W.numFE)).1
  have hper : W.xEntry (s + (n - 2)) = W.xEntry s := by
    rw [hiter (n - 2) (le_refl _), msucc_period n hn _ hxs]
  have hEfe : W.Efe (s + (n - 2)) = W.Efe s := by
    rw [Efe_eq_genLoop_xEntry W _ (by omega), Efe_eq_genLoop_xEntry W _ (by omega),
      hper]
  exact Efe_injective W _ _ (by omega) (by omega) (by omega) hEfe
theorem break_card_le {n : ℕ} (W : Walk n) (hW : W.Covering) :
    W.breakSet.ncard ≤ W.A0Set.ncard + W.Pset.ncard := by
  classical
  have hPfin : W.Pset.Finite :=
    (Set.finite_Iio W.numVerts).subset (fun i hi => by
      have h1 := hi.1
      simp only [Set.mem_Iio]
      omega)
  have hsub : W.AmeetSet ⊆ W.breakSet := fun j hj => hj.1
  have hunion : W.breakSet = W.A0Set ∪ W.AmeetSet := by
    show W.breakSet = (W.breakSet \ W.AmeetSet) ∪ W.AmeetSet
    rw [Set.diff_union_self, Set.union_eq_self_of_subset_right hsub]
  have hAm : W.AmeetSet.ncard ≤ W.Pset.ncard := by
    have hmaps : ∀ j ∈ W.AmeetSet,
        (sInf {i | i ∈ W.Pset ∧ W.tauIdx j ≤ i ∧ i < W.tauIdx (j + 1)}) ∈ W.Pset := by
      rintro j ⟨hjA, ij, hijP, hij1, hij2⟩
      exact (Nat.sInf_mem (⟨ij, hijP, hij1, hij2⟩ :
        {i | i ∈ W.Pset ∧ W.tauIdx j ≤ i ∧ i < W.tauIdx (j + 1)}.Nonempty)).1
    have hinj : Set.InjOn
        (fun j => sInf {i | i ∈ W.Pset ∧ W.tauIdx j ≤ i ∧ i < W.tauIdx (j + 1)})
        W.AmeetSet := by
      rintro j hj j' hj' hff
      obtain ⟨hjA, ij, hijP, hij1, hij2⟩ := hj
      obtain ⟨hj'A, ij', hij'P, hij'1, hij'2⟩ := hj'
      have hff' : sInf {i | i ∈ W.Pset ∧ W.tauIdx j ≤ i ∧ i < W.tauIdx (j + 1)}
          = sInf {i | i ∈ W.Pset ∧ W.tauIdx j' ≤ i ∧ i < W.tauIdx (j' + 1)} := hff
      obtain ⟨_, hja, hjb⟩ := Nat.sInf_mem (⟨ij, hijP, hij1, hij2⟩ :
        {i | i ∈ W.Pset ∧ W.tauIdx j ≤ i ∧ i < W.tauIdx (j + 1)}.Nonempty)
      obtain ⟨_, hj'a, hj'b⟩ := Nat.sInf_mem (⟨ij', hij'P, hij'1, hij'2⟩ :
        {i | i ∈ W.Pset ∧ W.tauIdx j' ≤ i ∧ i < W.tauIdx (j' + 1)}.Nonempty)
      by_contra hne
      rcases Nat.lt_or_ge j j' with h | h
      · have hmono : W.tauIdx (j + 1) ≤ W.tauIdx j' :=
          W.tauIdx_le_tauIdx (by omega) (by have := hj'A.1; omega)
        omega
      · have hmono : W.tauIdx (j' + 1) ≤ W.tauIdx j :=
          W.tauIdx_le_tauIdx (by omega : j' + 1 ≤ j) (by have := hjA.1; omega)
        omega
    exact Set.ncard_le_ncard_of_injOn _ hmaps hinj hPfin
  calc W.breakSet.ncard = (W.A0Set ∪ W.AmeetSet).ncard := by rw [← hunion]
    _ ≤ W.A0Set.ncard + W.AmeetSet.ncard := Set.ncard_union_le _ _
    _ ≤ W.A0Set.ncard + W.Pset.ncard := by omega
theorem incident_iff_exists_mem (n : ℕ) (O : RotClass) (L : MarkedLoop) :
    Incident n O L ↔ ∃ w, rotClass w = O ∧ w ∈ V n L := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := Quotient.exists_rep O
    exact ⟨w, hw, h w hw⟩
  · rintro ⟨w, rfl, hw⟩ w' hw'
    have hr : w ~r w' := (rotClass_eq_iff.mp hw').symm
    obtain ⟨k, rfl⟩ := hr
    exact V_closed_rotate L hw k
theorem fowner_mem_Omega {n : ℕ} (W : Walk n) (hW : W.Covering) (O : RotClass)
    (hO : ∃ w, IsPermWord n w ∧ rotClass w = O) :
    W.Fowner O ∈ W.OmegaSet O := by
  obtain ⟨w, hwperm, hwO⟩ := hO
  obtain ⟨i, hi, hiw⟩ := List.getElem_of_mem (hW w hwperm)
  have hne : {t | t < W.numVerts ∧ rotClass (W.vert t) = O}.Nonempty :=
    ⟨i, hi, by rw [W.vert_eq_getElem hi, hiw]; exact hwO⟩
  obtain ⟨hs1, hs2⟩ := W.sVisit_spec hne
  constructor
  · exact ⟨W.sVisit O, hs1, W.activeLoop_sVisit hne⟩
  · exact (incident_iff_exists_mem n O (W.Fowner O)).mpr
      ⟨W.vert (W.sVisit O), hs2, mem_V_genLoop n _ (W.vert_isPerm hs1)⟩
theorem owner_bookkeeping {n : ℕ} (W : Walk n) (hW : W.Covering) (O : RotClass)
    (L : MarkedLoop) (h : W.PreEntryOwner O L) :
    O ∈ W.Dset ∧ L ∈ W.OmegaSet O ∧ L ≠ W.Fowner O := by
  obtain ⟨hΩ, t, htτ, htO⟩ := h
  have hL : W.Entered L := hΩ.1
  obtain ⟨hτ1, hτ2⟩ := W.tauLoop_spec hL
  have ht : t < W.numVerts := by omega
  have hne : {s | s < W.numVerts ∧ rotClass (W.vert s) = O}.Nonempty := ⟨t, ht, htO⟩
  obtain ⟨hs1, hs2⟩ := W.sVisit_spec hne
  have hsle : W.sVisit O ≤ t := W.sVisit_le ht htO
  have hFent : W.Entered (W.Fowner O) :=
    ⟨W.sVisit O, hs1, W.activeLoop_sVisit hne⟩
  have hFinc : Incident n O (W.Fowner O) :=
    (incident_iff_exists_mem n O (W.Fowner O)).mpr
      ⟨W.vert (W.sVisit O), hs2, mem_V_genLoop n _ (W.vert_isPerm hs1)⟩
  have hFne : L ≠ W.Fowner O := by
    intro heq
    have hτle : W.tauLoop L ≤ W.sVisit O :=
      W.tauLoop_le hs1 (by rw [W.activeLoop_sVisit hne]; exact heq.symm)
    omega
  refine ⟨?_, hΩ, hFne⟩
  show 2 ≤ W.mu O
  exact (Set.one_lt_ncard (W.omega_finite O)).mpr
    ⟨L, hΩ, W.Fowner O, ⟨hFent, hFinc⟩, hFne⟩
theorem incidence_count_6a {n : ℕ} (W : Walk n) (hW : W.Covering) (hn : 1 ≤ n)
    (ℓ : ℕ) (hv : W.vStat = (n - 2).factorial + ℓ) :
    W.qStat = ℓ * (n - 1) := by
  classical
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  ·
    have hone : n = 1 := by omega
    subst hone
    have hvert : ∀ t, t < W.numVerts → W.vert t = [1] := by
      intro t ht
      have hperm := W.vert_isPerm ht
      have hlen := hperm.length
      obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil (hperm.ne_nil (le_refl 1))
      have hl : l = [] := by
        rw [hal] at hlen
        simp at hlen
        exact hlen
      subst hl
      have ha : a = 1 := by
        have := hperm.toFinset_eq
        rw [hal] at this
        simp at this
        exact this
      rw [hal, ha]
    have hDempty : W.Dset = ∅ := by
      ext O
      simp only [Walk.Dset, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
        not_le]
      have hsub : W.OmegaSet O ⊆ {genLoop [1]} := by
        rintro L ⟨⟨t, ht, rfl⟩, -⟩
        obtain ⟨s, -, hs2, hs3⟩ := W.activeLoop_eq_genLoop t ht
        rw [Set.mem_singleton_iff, hs3, hvert s hs2]
      calc W.mu O ≤ ({genLoop [1]} : Set MarkedLoop).ncard :=
            Set.ncard_le_ncard hsub (Set.finite_singleton _)
        _ = 1 := Set.ncard_singleton _
        _ < 2 := by omega
    rw [Walk.qStat, hDempty]
    simp
  ·
    set EF := W.entered_finite.toFinset with hEF
    set ΘF := classesOf (Finset.Icc 1 n) with hΘF
    set P : Finset (RotClass × MarkedLoop) :=
      (ΘF ×ˢ EF).filter (fun p => Incident n p.1 p.2) with hP
    have hEFmem : ∀ {L}, L ∈ EF ↔ W.Entered L := fun {L} => W.entered_finite.mem_toFinset
    have hΘFmem : ∀ {O}, O ∈ ΘF ↔ ∃ w, IsPermWord n w ∧ rotClass w = O := by
      intro O
      have := Set.ext_iff.mp (permClasses_eq_coe n) O
      simpa using this.symm
    have hincΘ : ∀ {O L}, Incident n O L → O ∈ ΘF := by
      intro O L h
      obtain ⟨w₀, hw₀⟩ := Quotient.exists_rep O
      have hw₀' : rotClass w₀ = O := hw₀
      exact hΘFmem.mpr ⟨w₀, (h w₀ hw₀').1, hw₀'⟩
    have hcount1 : P.card = W.vStat * (n - 1) := by
      have hmaps : ∀ p ∈ P, Prod.snd p ∈ EF := by
        intro p hp
        rw [hP, Finset.mem_filter, Finset.mem_product] at hp
        exact hp.1.2
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      have hfib : ∀ L ∈ EF, (P.filter (fun p => p.2 = L)).card = n - 1 := by
        intro L hL
        have hLval : IsMarkedLoop n L :=
          W.isMarkedLoop_of_entered (by omega) (hEFmem.mp hL)
        have himg : P.filter (fun p => p.2 = L) =
            (ΘF.filter (fun O => Incident n O L)).image (fun O => (O, L)) := by
          ext q
          simp only [hP, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
          constructor
          · rintro ⟨⟨⟨hO', -⟩, hinc⟩, hsnd⟩
            exact ⟨q.1, ⟨hO', by rw [← hsnd]; exact hinc⟩, by
              rw [← hsnd]⟩
          · rintro ⟨O, ⟨hO, hinc⟩, heq⟩
            rw [← heq]
            exact ⟨⟨⟨hO, hL⟩, hinc⟩, rfl⟩
        have hinj : Set.InjOn (fun O => ((O, L) : RotClass × MarkedLoop))
            ↑(ΘF.filter (fun O => Incident n O L)) := by
          intro O _ O' _ h
          exact congrArg Prod.fst h
        have hseteq : (↑(ΘF.filter (fun O => Incident n O L)) : Set RotClass) =
            {O | Incident n O L} := by
          ext O
          simp only [Finset.coe_filter, Set.mem_setOf_eq]
          exact ⟨fun h => h.2, fun h => ⟨hincΘ h, h⟩⟩
        rw [himg, Finset.card_image_of_injOn hinj]
        have hcio := card_incident_orbits hn2 hLval
        rw [← hseteq, Set.ncard_coe_finset] at hcio
        exact hcio
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
      congr 1
      rw [Walk.vStat, Set.ncard_eq_toFinset_card _ W.entered_finite]
    have hcount2 : P.card = ∑ O ∈ ΘF, W.mu O := by
      have hmaps : ∀ p ∈ P, Prod.fst p ∈ ΘF := by
        intro p hp
        rw [hP, Finset.mem_filter, Finset.mem_product] at hp
        exact hp.1.1
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl (fun O hO => ?_)
      have himg : P.filter (fun p => p.1 = O) =
          (EF.filter (fun L => Incident n O L)).image (fun L => (O, L)) := by
        ext q
        simp only [hP, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
        constructor
        · rintro ⟨⟨⟨-, hL'⟩, hinc⟩, hfst⟩
          exact ⟨q.2, ⟨hL', by rw [← hfst]; exact hinc⟩, by rw [← hfst]⟩
        · rintro ⟨L, ⟨hL, hinc⟩, heq⟩
          rw [← heq]
          exact ⟨⟨⟨hO, hL⟩, hinc⟩, rfl⟩
      have hinj : Set.InjOn (fun L => ((O, L) : RotClass × MarkedLoop))
          ↑(EF.filter (fun L => Incident n O L)) := by
        intro L _ L' _ h
        exact congrArg Prod.snd h
      have hseteq : (↑(EF.filter (fun L => Incident n O L)) : Set MarkedLoop) =
          W.OmegaSet O := by
        ext L
        simp only [Finset.coe_filter, Set.mem_setOf_eq, Walk.OmegaSet]
        constructor
        · rintro ⟨hL, hinc⟩
          exact ⟨hEFmem.mp hL, hinc⟩
        · rintro ⟨hL, hinc⟩
          exact ⟨hEFmem.mpr hL, hinc⟩
      rw [himg, Finset.card_image_of_injOn hinj, Walk.mu, ← hseteq,
        Set.ncard_coe_finset]
    have hmu1 : ∀ O ∈ ΘF, 1 ≤ W.mu O := by
      intro O hO
      obtain ⟨w, hwperm, hwO⟩ := hΘFmem.mp hO
      obtain ⟨i, hi, hiw⟩ := List.getElem_of_mem (hW w hwperm)
      have hvert : W.vert i = w := by rw [W.vert_eq_getElem hi, hiw]
      exact W.one_le_mu_of_mem (L := W.activeLoop i)
        ⟨⟨i, hi, rfl⟩, incident_of_mem w hwO
          (by rw [← hvert]; exact vert_mem_activeLoop W i hi)⟩
    have hDsub : W.dset_finite.toFinset ⊆ ΘF := by
      intro O hO
      have := W.dset_subset_permClasses (W.dset_finite.mem_toFinset.mp hO)
      exact hΘFmem.mpr this
    have hqsum : W.qStat = ∑ O ∈ ΘF, (W.mu O - 1) := by
      rw [W.qStat_eq_sum]
      refine Finset.sum_subset hDsub (fun O hO hOD => ?_)
      have : ¬ 2 ≤ W.mu O := by
        intro h2
        exact hOD (W.dset_finite.mem_toFinset.mpr h2)
      omega
    have hsub : ∑ O ∈ ΘF, (W.mu O - 1) = ∑ O ∈ ΘF, W.mu O - ΘF.card := by
      rw [Finset.sum_tsub_distrib ΘF (fun O hO => hmu1 O hO)]
      congr 1
      rw [Finset.card_eq_sum_ones]
    have hΘcard : ΘF.card = (n - 1).factorial := by
      have h1 : n + 1 - 1 - 1 = n - 1 := by omega
      rw [hΘF, card_classesOf, Nat.card_Icc, h1]
    have hfe : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have e1 : m + 2 - 1 = m + 1 := by omega
      have e2 : m + 2 - 2 = m := by omega
      rw [e1, e2, Nat.factorial_succ]
    have hkey : ((n - 2).factorial + ℓ) * (n - 1) =
        ℓ * (n - 1) + (n - 1) * (n - 2).factorial := by ring
    rw [hqsum, hsub, ← hcount2, hcount1, hΘcard, hv, hfe, hkey]
    omega
theorem incidence_count_6b {n : ℕ} (W : Walk n) (hW : W.Covering) (hn : 1 ≤ n)
    (ℓ : ℕ) (hv : W.vStat = (n - 2).factorial + ℓ) :
    W.Dset.ncard ≤ ℓ * (n - 1) := by
  rw [← incidence_count_6a W hW hn ℓ hv, W.qStat_eq_sum,
    Set.ncard_eq_toFinset_card _ W.dset_finite]
  calc W.dset_finite.toFinset.card
      = ∑ _O ∈ W.dset_finite.toFinset, 1 := by rw [Finset.card_eq_sum_ones]
    _ ≤ ∑ O ∈ W.dset_finite.toFinset, (W.mu O - 1) := by
        refine Finset.sum_le_sum (fun O hO => ?_)
        have h2 : 2 ≤ W.mu O := W.dset_finite.mem_toFinset.mp hO
        omega
theorem localtight_wt_le_three {n : ℕ} (W : Walk n) (hW : W.Covering) (i : ℕ)
    (hi : i + 1 < W.numVerts) (hd : W.defect i = 0) :
    wt n (W.vert i) (W.vert (i + 1)) ≤ 3 := by
  have hdp := W.dp_le_one hi
  have hdc := W.dc_le_one hi
  have hdv := W.dv_le_one hi
  unfold Walk.defect at hd
  have : (wt n (W.vert i) (W.vert (i + 1)) : ℤ) ≤ 3 := by omega
  exact_mod_cast this
theorem localtight_w2 {n : ℕ} (W : Walk n) (hW : W.Covering) (i : ℕ)
    (hi : i + 1 < W.numVerts) (hd : W.defect i = 0)
    (hw : wt n (W.vert i) (W.vert (i + 1)) = 2) :
    W.vert (i + 1) = door (W.vert i) ∧
      Incident n (rotClass (W.vert i)) (genLoop (W.vert (i + 1))) := by
  have hu : IsPermWord n (W.vert i) := W.vert_isPerm (by omega)
  have hn2 : 2 ≤ n := le_n_of_wt_eq hu hw (by omega)
  have hdoor := W.door_of_wt_two hi hw
  refine ⟨hdoor, ?_⟩
  rw [hdoor, genLoop_door_eq_genLoop_rho hn2 hu]
  exact (incident_iff_exists_mem n _ _).mpr ⟨W.vert i, rfl, mem_V_genLoop_rho hn2 hu⟩
theorem localtight_w2_tight {n : ℕ} (W : Walk n) (hW : W.Covering) (i : ℕ)
    (hi : i + 1 < W.numVerts) (hd : W.defect i = 0)
    (hw : wt n (W.vert i) (W.vert (i + 1)) = 2)
    (hnf : ¬ W.IsFirstEntryTime (i + 1)) :
    W.dp i = 1 ∧ W.dc i = 1 ∧ W.dv i = 0 := by
  have hdv : W.dv i = 0 := by
    rcases W.dv_cases hi with ⟨h, -⟩ | ⟨-, hnone⟩
    · exact h
    · exfalso
      apply hnf
      refine ⟨hi, fun s hs => ?_⟩
      exact hnone s (by omega)
  have hdp := W.dp_le_one hi
  have hdc := W.dc_le_one hi
  have hdp0 := W.dp_nonneg hi
  have hdc0 := W.dc_nonneg hi
  unfold Walk.defect at hd
  rw [hw] at hd
  refine ⟨by omega, by omega, hdv⟩
theorem localtight_w3 {n : ℕ} (W : Walk n) (hW : W.Covering) (i : ℕ)
    (hi : i + 1 < W.numVerts) (hd : W.defect i = 0)
    (hw : wt n (W.vert i) (W.vert (i + 1)) = 3) :
    W.dp i = 1 ∧ W.dc i = 1 ∧ W.dv i = 1 := by
  have hdp := W.dp_le_one hi
  have hdc := W.dc_le_one hi
  have hdv := W.dv_le_one hi
  have hdp0 := W.dp_nonneg hi
  have hdc0 := W.dc_nonneg hi
  have hdv0 := W.dv_nonneg hi
  unfold Walk.defect at hd
  rw [hw] at hd
  refine ⟨by omega, by omega, by omega⟩
theorem immediate_charge {n : ℕ} (W : Walk n) (hW : W.Covering) (j : ℕ)
    (hj : j ∈ W.A0Set)
    (h : wt n (W.vert (W.tauIdx (j + 1) - 1)) (W.vert (W.tauIdx (j + 1))) = 2 ∨
      ¬ W.FreshWindow j ∨ ∃ i, W.IsSwitchAt j i) :
    (W.chargeSet j).Nonempty := by
  have hj1 : j + 1 < W.numFE := W.A0_lt_numFE hj
  have hj0 : j < W.numFE := by omega
  have hn2 : 2 ≤ n := W.two_le_n_of_lt_numFE hj1
  have hb : W.tauIdx (j + 1) < W.numVerts := W.tauIdx_lt_numVerts hj1
  have hab : W.tauIdx j < W.tauIdx (j + 1) := W.tauIdx_lt_tauIdx (Nat.lt_succ_self j) hj1
  have hEfeNe : W.Efe j ≠ W.Efe (j + 1) :=
    Efe_injective W j (j + 1) hj0 hj1 (by omega)
  rcases h with hw | hnf | ⟨i, hsw⟩
  ·
    have hb1 : W.tauIdx (j + 1) - 1 + 1 = W.tauIdx (j + 1) := by omega
    have hd : W.defect (W.tauIdx (j + 1) - 1) = 0 :=
      W.defect_eq_zero_of_A0 (by omega) hj (by omega) (by omega) (by omega)
    obtain ⟨hdoor, hinc⟩ := localtight_w2 W hW (W.tauIdx (j + 1) - 1)
      (by omega) hd (by rwa [hb1])
    rw [hb1] at hdoor hinc
    have hloop : genLoop (W.vert (W.tauIdx (j + 1))) = W.Efe (j + 1) :=
      (Efe_eq_genLoop_xEntry W (j + 1) hj1).symm
    rw [hloop] at hinc
    set O := rotClass (W.vert (W.tauIdx (j + 1) - 1)) with hO
    have hpre : W.PreEntryOwner O (W.Efe (j + 1)) := by
      refine ⟨⟨Efe_entered W (j + 1) hj1, hinc⟩, W.tauIdx (j + 1) - 1, ?_, rfl⟩
      rw [W.tauLoop_Efe hj1]
      omega
    obtain ⟨hD, hΩ, hFne⟩ := owner_bookkeeping W hW _ _ hpre
    exact ⟨(O, W.Efe (j + 1)), hD, hΩ.2, Or.inr rfl, fun _ => hFne⟩
  ·
    unfold Walk.FreshWindow at hnf
    push_neg at hnf
    obtain ⟨t, ht, htV⟩ := hnf
    set O := rotClass (W.vert t) with hO
    have hpre : W.PreEntryOwner O (W.Efe j) := by
      refine ⟨⟨Efe_entered W j hj0, incident_of_mem _ rfl htV⟩, t, ?_, rfl⟩
      rw [W.tauLoop_Efe hj0]
      exact ht
    obtain ⟨hD, hΩ, hFne⟩ := owner_bookkeeping W hW _ _ hpre
    exact ⟨(O, W.Efe j), hD, hΩ.2, Or.inl rfl, fun hcon => absurd hcon hEfeNe⟩
  ·
    obtain ⟨hia, hib, hiV, hiw, -, hlast⟩ := hsw
    have hi1 : i + 1 < W.numVerts := by omega
    set O := rotClass (W.vert i) with hO
    have hd : W.defect i = 0 :=
      W.defect_eq_zero_of_A0 (by omega) hj hia (by omega) hi1
    obtain ⟨-, hinc⟩ := localtight_w2 W hW i hi1 hd hiw
    have hentered : W.Entered (genLoop (W.vert (i + 1))) :=
      ⟨i + 1, hi1, W.activeLoop_of_two_le_wt (by omega)⟩
    have hne : genLoop (W.vert (i + 1)) ≠ W.Efe j := fun hcon =>
      hlast (by rw [← hcon]; rfl)
    have hD : O ∈ W.Dset := by
      show 2 ≤ W.mu O
      exact (Set.one_lt_ncard (W.omega_finite O)).mpr
        ⟨W.Efe j, ⟨Efe_entered W j hj0, incident_of_mem _ rfl hiV⟩,
          genLoop (W.vert (i + 1)), ⟨hentered, hinc⟩, fun hcon => hne hcon.symm⟩
    exact ⟨(O, W.Efe j), hD, incident_of_mem _ rfl hiV, Or.inl rfl,
      fun hcon => absurd hcon hEfeNe⟩
theorem orbitend_alternatives {n : ℕ} (W : Walk n) (hW : W.Covering) (j : ℕ)
    (hj : j ∈ W.A0Set) (hfresh : W.FreshWindow j) (hsf : W.SwitchFree j) (i : ℕ)
    (hia : W.tauIdx j ≤ i) (hib : i + 1 < W.tauIdx (j + 1))
    (hσ : W.vert i ∈ V n (W.Efe j))
    (horb : ∀ w, rotClass w = rotClass (W.vert i) → ∃ s ≤ i, W.vert s = w)
    (hd : W.defect i = 0) :
    ¬ (W.pre i).Completed (rotClass (W.vert i)) ∧
      (W.vert (i + 1) = rho (W.vert i) ∨
        (wt n (W.vert i) (W.vert (i + 1)) = 2 ∧
          W.vert (i + 1) = door (W.vert i) ∧
          genLoop (W.vert (i + 1)) = W.Efe j ∧
          ∀ s ≤ i, W.vert s ≠ W.vert (i + 1))) := by
  have hj1 : j + 1 < W.numFE := W.A0_lt_numFE hj
  have hn2 : 2 ≤ n := W.two_le_n_of_lt_numFE hj1
  have hb : W.tauIdx (j + 1) < W.numVerts := W.tauIdx_lt_numVerts hj1
  have hi1 : i + 1 < W.numVerts := by omega
  have hi0 : i < W.numVerts := by omega
  have hu : IsPermWord n (W.vert i) := W.vert_isPerm hi0
  have hv : IsPermWord n (W.vert (i + 1)) := W.vert_isPerm hi1
  have hncomp : ¬ (W.pre i).Completed (rotClass (W.vert i)) := fun hcomp =>
    W.defect_ne_zero_of_internal_completed (by omega) hia hib hi1 hcomp hd
  refine ⟨hncomp, ?_⟩
  have hdv : W.dv i = 0 := W.dv_zero_of_internal hia hib hi1
  have hw1 : 1 ≤ wt n (W.vert i) (W.vert (i + 1)) :=
    (wt_spec (u := W.vert i) (v := W.vert (i + 1)) (by omega)
      (le_of_eq hu.length)).1
  have hw3 : wt n (W.vert i) (W.vert (i + 1)) ≤ 3 :=
    localtight_wt_le_three W hW i hi1 hd
  rcases (by omega : wt n (W.vert i) (W.vert (i + 1)) = 1 ∨
      wt n (W.vert i) (W.vert (i + 1)) = 2 ∨
      wt n (W.vert i) (W.vert (i + 1)) = 3) with hw | hw | hw
  ·
    exact Or.inl (eq_rho_of_wt_one (by omega) hu hv hw)
  ·
    right
    obtain ⟨hp2, hc2, hv2⟩ := localtight_w2_tight W hW i hi1 hd hw
      (W.no_firstEntry_between (j := j) (by omega) hib)
    have hdoor := W.door_of_wt_two hi1 hw
    have hlast : (W.vert (i + 1)).getLastD 0 = (W.Efe j).1 := by
      by_contra hne
      refine hsf i ⟨hia, hib, hσ, hw, ?_, hne⟩
      intro hcon
      rw [hcon, wt_rho (by omega) hu] at hw
      omega
    have hloop : genLoop (W.vert (i + 1)) = W.Efe j := by
      rw [hdoor] at hlast ⊢
      exact genLoop_door_of_getLastD hn2 hu hσ hlast
    have hnew : ∀ s ≤ i, W.vert s ≠ W.vert (i + 1) := by
      rcases W.dp_cases hi1 with ⟨hdp, -⟩ | ⟨-, hnone⟩
      · exfalso
        omega
      · exact hnone
    exact ⟨hw, hdoor, hloop, hnew⟩
  ·
    exfalso
    obtain ⟨-, -, hv3⟩ := localtight_w3 W hW i hi1 hd hw
    omega
theorem orbitend_after_close {n : ℕ} (W : Walk n) (hW : W.Covering) (j : ℕ)
    (hj : j ∈ W.A0Set) (hfresh : W.FreshWindow j) (hsf : W.SwitchFree j) (i : ℕ)
    (hia : W.tauIdx j ≤ i) (hib : i + 1 < W.tauIdx (j + 1))
    (hσ : W.vert i ∈ V n (W.Efe j))
    (horb : ∀ w, rotClass w = rotClass (W.vert i) → ∃ s ≤ i, W.vert s = w)
    (hd : W.defect i = 0) (hclose : W.vert (i + 1) = rho (W.vert i))
    (i' : ℕ) (hi'a : W.tauIdx j ≤ i') (hi'b : i' + 1 < W.tauIdx (j + 1))
    (hii' : i < i') (hsrc : rotClass (W.vert i') = rotClass (W.vert i)) :
    W.defect i' ≠ 0 := by
  have hj1 : j + 1 < W.numFE := W.A0_lt_numFE hj
  have hb : W.tauIdx (j + 1) < W.numVerts := W.tauIdx_lt_numVerts hj1
  have hi'1 : i' + 1 < W.numVerts := by omega
  have hi'0 : i' < W.numVerts := by omega
  have hcomp : (W.pre i').Completed (rotClass (W.vert i')) := by
    rw [W.completed_pre_iff hi'0]
    intro w hw
    obtain ⟨s, hs1, hs3⟩ := horb w (by rw [hw, hsrc])
    exact W.mem_take_vert.mpr ⟨s, by omega, by omega, hs3⟩
  exact W.defect_ne_zero_of_internal_completed
    (by have := W.two_le_n_of_lt_numFE hj1; omega) hi'a hi'b hi'1 hcomp
theorem anchored_boundary {n : ℕ} (W : Walk n) (hW : W.Covering) (L : MarkedLoop)
    (i : ℕ) (hi : i + 1 < W.numVerts) (hL : W.EnteredBefore i L)
    (hz : W.vert (i + 1) ∈ V n L) (hd : W.defect i = 0)
    (hH : W.activeLoop i ≠ L) :
    ∃ O', O' ∈ W.Dset ∧ L ∈ W.OmegaSet O' := by
  have hi0 : i < W.numVerts := by omega
  have hσH : W.vert i ∈ V n (W.activeLoop i) := vert_mem_activeLoop W i hi0
  have hLent : W.Entered L := by
    obtain ⟨s, hs, hact⟩ := hL
    exact ⟨s, by omega, hact⟩
  by_cases hσL : W.vert i ∈ V n L
  ·
    refine ⟨rotClass (W.vert i), ?_, hLent, incident_of_mem _ rfl hσL⟩
    show 2 ≤ W.mu _
    exact (Set.one_lt_ncard (W.omega_finite _)).mpr
      ⟨L, ⟨hLent, incident_of_mem _ rfl hσL⟩,
        W.activeLoop i, ⟨⟨i, hi0, rfl⟩, incident_of_mem _ rfl hσH⟩,
        fun hcon => hH hcon.symm⟩
  ·
    have hn1 : 1 ≤ n := by
      by_contra h0
      push_neg at h0
      have heq : W.vert i = W.vert (i + 1) :=
        eq_of_isPermWord_le_one (by omega) (W.vert_isPerm hi0) (W.vert_isPerm hi)
      rw [heq] at hσL
      exact hσL hz
    have hu : IsPermWord n (W.vert i) := W.vert_isPerm hi0
    have hv : IsPermWord n (W.vert (i + 1)) := W.vert_isPerm hi
    have hw1 : 1 ≤ wt n (W.vert i) (W.vert (i + 1)) :=
      (wt_spec (u := W.vert i) (v := W.vert (i + 1)) hn1 (le_of_eq hu.length)).1
    have hw3 : wt n (W.vert i) (W.vert (i + 1)) ≤ 3 :=
      localtight_wt_le_three W hW i hi hd
    have hwne1 : wt n (W.vert i) (W.vert (i + 1)) ≠ 1 := by
      intro hw
      apply hσL
      have hrho := eq_rho_of_wt_one hn1 hu hv hw
      have hback : W.vert i = (W.vert (i + 1)).rotate (n - 1) := by
        rw [hrho]
        show W.vert i = ((W.vert i).rotate 1).rotate (n - 1)
        rw [List.rotate_rotate]
        have h1 : 1 + (n - 1) = (W.vert i).length := by
          rw [hu.length]
          omega
        rw [h1, List.rotate_length]
      rw [hback]
      exact V_closed_rotate L hz (n - 1)
    have hgz : genLoop (W.vert (i + 1)) ≠ L := by
      rcases (by omega : wt n (W.vert i) (W.vert (i + 1)) = 2 ∨
          wt n (W.vert i) (W.vert (i + 1)) = 3) with hw | hw
      · intro hcon
        obtain ⟨-, hinc⟩ := localtight_w2 W hW i hi hd hw
        rw [hcon] at hinc
        exact hσL (hinc _ rfl)
      · intro hcon
        obtain ⟨-, -, hv3⟩ := localtight_w3 W hW i hi hd hw
        rcases W.dv_cases hi with ⟨h0, -⟩ | ⟨-, hnone⟩
        · omega
        · obtain ⟨s, hs, hact⟩ := hL
          apply hnone s (by omega)
          rw [W.activeLoop_of_two_le_wt (by omega), hcon]
          exact hact
    have hzact : W.activeLoop (i + 1) = genLoop (W.vert (i + 1)) :=
      W.activeLoop_of_two_le_wt (by omega)
    refine ⟨rotClass (W.vert (i + 1)), ?_, hLent, incident_of_mem _ rfl hz⟩
    show 2 ≤ W.mu _
    exact (Set.one_lt_ncard (W.omega_finite _)).mpr
      ⟨L, ⟨hLent, incident_of_mem _ rfl hz⟩,
        genLoop (W.vert (i + 1)), ⟨⟨i + 1, hi, hzact⟩,
          incident_of_mem _ rfl (mem_V_genLoop n _ hv)⟩,
        fun hcon => hgz hcon.symm⟩
theorem pinned_dagger {n : ℕ} (W : Walk n) (hW : W.Covering) (j : ℕ)
    (hj : j ∈ W.A0Set) (hfresh : W.FreshWindow j) (hsf : W.SwitchFree j) (o : ℕ)
    (ho : o + 1 < W.tauIdx (j + 1) - W.tauIdx j) (ho' : o < n * (n - 1)) :
    W.vert (W.tauIdx j + o) = ride n (W.xEntry j) (o / n) (o % n) := by
  have hj1 : j + 1 < W.numFE := W.A0_lt_numFE hj
  have hn2 : 2 ≤ n := W.two_le_n_of_lt_numFE hj1
  have hb : W.tauIdx (j + 1) < W.numVerts := W.tauIdx_lt_numVerts hj1
  have hab : W.tauIdx j < W.tauIdx (j + 1) :=
    W.tauIdx_lt_tauIdx (Nat.lt_succ_self j) hj1
  have hτ : W.tauIdx j < W.numVerts := by omega
  have hx : IsPermWord n (W.xEntry j) := W.vert_isPerm hτ
  have hEfe : W.Efe j = genLoop (W.xEntry j) :=
    W.activeLoop_firstEntry _ (W.isFirstEntry_tauIdx (by omega))
  revert ho ho'
  induction o using Nat.strong_induction_on with
  | _ o IH =>
    intro ho ho'
    rcases Nat.eq_zero_or_pos o with rfl | hopos
    ·
      simp only [Nat.zero_div, Nat.zero_mod, Nat.add_zero]
      exact (List.rotate_zero _).symm
    obtain ⟨o', rfl⟩ : ∃ o', o = o' + 1 := ⟨o - 1, by omega⟩
    have hpin : ∀ m ≤ o', W.vert (W.tauIdx j + m) =
        ride n (W.xEntry j) (m / n) (m % n) := by
      intro m hm
      exact IH m (by omega) (by omega) (by omega)
    obtain ⟨h, r, hor, hrn⟩ : ∃ h r, o' = h * n + r ∧ r < n :=
      ⟨o' / n, o' % n, by rw [Nat.mul_comm]; exact (Nat.div_add_mod o' n).symm,
        Nat.mod_lt _ (by omega)⟩
    have hdiv : o' / n = h := by
      rw [hor, show h * n + r = r + h * n from by omega,
        Nat.add_mul_div_right _ _ (by omega : 0 < n), Nat.div_eq_of_lt hrn]
      omega
    have hmod : o' % n = r := by
      rw [hor, show h * n + r = r + h * n from by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrn]
    have hhlt : h < n - 1 := by
      rw [← hdiv]
      exact Nat.div_lt_of_lt_mul (by omega)
    have hσ : W.vert (W.tauIdx j + o') = ride n (W.xEntry j) h r := by
      have h2 := hpin o' (le_refl o')
      rwa [hdiv, hmod] at h2
    rcases Nat.lt_or_ge r (n - 1) with hrmid | hrtop
    ·
      have hdiv1 : (o' + 1) / n = h := by
        rw [show o' + 1 = (r + 1) + h * n from by omega,
          Nat.add_mul_div_right _ _ (by omega : 0 < n), Nat.div_eq_of_lt (by omega)]
        omega
      have hmod1 : (o' + 1) % n = r + 1 := by
        rw [show o' + 1 = (r + 1) + h * n from by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hdiv1, hmod1]
      show W.vert (W.tauIdx j + o' + 1) = ride n (W.xEntry j) h (r + 1)
      exact W.midorbit_next hj hfresh hor hrmid hhlt (by omega) hpin
    ·
      have hreq : r = n - 1 := by omega
      have hσtop : W.vert (W.tauIdx j + o') = ride n (W.xEntry j) h (n - 1) := by
        rw [hσ, hreq]
      have hbridge : (h + 1) * n = h * n + n := by ring
      have ho1 : o' + 1 = (h + 1) * n := by omega
      have hdiv1 : (o' + 1) / n = h + 1 := by
        rw [show o' + 1 = 0 + (h + 1) * n from by omega,
          Nat.add_mul_div_right _ _ (by omega : 0 < n), Nat.zero_div]
        omega
      have hmod1 : (o' + 1) % n = 0 := by
        rw [show o' + 1 = 0 + (h + 1) * n from by omega,
          Nat.add_mul_mod_self_right]
        exact Nat.zero_mod n
      have horb : ∀ w, rotClass w = rotClass (W.vert (W.tauIdx j + o')) →
          ∃ s ≤ W.tauIdx j + o', W.vert s = w := by
        intro w hw
        rw [hσtop, rotClass_ride] at hw
        obtain ⟨k, hk, rfl⟩ := exists_ride_of_rotClass hn2 hx hw
        have hdivk : (h * n + k) / n = h := by
          rw [show h * n + k = k + h * n from by omega,
            Nat.add_mul_div_right _ _ (by omega : 0 < n), Nat.div_eq_of_lt hk]
          omega
        have hmodk : (h * n + k) % n = k := by
          rw [show h * n + k = k + h * n from by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
        refine ⟨W.tauIdx j + (h * n + k), by omega, ?_⟩
        have h2 := hpin (h * n + k) (by omega)
        rwa [hdivk, hmodk] at h2
      have hd : W.defect (W.tauIdx j + o') = 0 :=
        W.defect_eq_zero_of_A0 (by omega) hj (by omega) (by omega) (by omega)
      have hσV : W.vert (W.tauIdx j + o') ∈ V n (W.Efe j) := by
        rw [hσtop, hEfe]
        exact ride_mem_V hn2 hx h (n - 1)
      obtain ⟨-, halt⟩ := orbitend_alternatives W hW j hj hfresh hsf
        (W.tauIdx j + o') (by omega) (by omega) hσV horb hd
      rcases halt with hclose | ⟨-, hdoor, -, -⟩
      ·
        exfalso
        have hsrc : rotClass (W.vert (W.tauIdx j + o' + 1)) =
            rotClass (W.vert (W.tauIdx j + o')) := by
          rw [hclose]
          exact (rotClass_eq_iff.mpr ⟨1, rfl⟩).symm
        have hafter := orbitend_after_close W hW j hj hfresh hsf
          (W.tauIdx j + o') (by omega) (by omega) hσV horb hd hclose
          (W.tauIdx j + o' + 1) (by omega) (by omega) (by omega) hsrc
        exact hafter
          (W.defect_eq_zero_of_A0 (by omega) hj (by omega) (by omega) (by omega))
      ·
        rw [hdiv1, hmod1]
        show W.vert (W.tauIdx j + o' + 1) = ride n (W.xEntry j) (h + 1) 0
        rw [hdoor, hσtop]
        show door (ride n (W.xEntry j) h (n - 1)) =
          (rideAnchor n (W.xEntry j) (h + 1)).rotate 0
        rw [door_ride_top, List.rotate_zero]
theorem pinned_top {n : ℕ} (W : Walk n) (hW : W.Covering) (j : ℕ)
    (hj : j ∈ W.A0Set) (hfresh : W.FreshWindow j) (hsf : W.SwitchFree j)
    (hmod : ¬ n ∣ (W.tauIdx (j + 1) - W.tauIdx j - 1))
    (hN : W.tauIdx (j + 1) - W.tauIdx j ≤ n * (n - 1)) :
    W.vert (W.tauIdx j + (W.tauIdx (j + 1) - W.tauIdx j - 1)) =
      ride n (W.xEntry j) ((W.tauIdx (j + 1) - W.tauIdx j - 1) / n)
        ((W.tauIdx (j + 1) - W.tauIdx j - 1) % n) := by
  have hj1 : j + 1 < W.numFE := W.A0_lt_numFE hj
  have hn2 : 2 ≤ n := W.two_le_n_of_lt_numFE hj1
  have hab : W.tauIdx j < W.tauIdx (j + 1) :=
    W.tauIdx_lt_tauIdx (Nat.lt_succ_self j) hj1
  set N := W.tauIdx (j + 1) - W.tauIdx j with hNdef
  have hr0 : (N - 1) % n ≠ 0 := fun h => hmod (Nat.dvd_of_mod_eq_zero h)
  have hrn : (N - 1) % n < n := Nat.mod_lt _ (by omega)
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push_neg at hlt
    apply hr0
    rw [show N - 1 = 0 from by omega]
    exact Nat.zero_mod n
  have hdm := Nat.div_add_mod (N - 1) n
  rw [Nat.mul_comm n ((N - 1) / n)] at hdm
  have hhlt : (N - 1) / n < n - 1 := Nat.div_lt_of_lt_mul (by omega)
  have hstep := W.midorbit_next hj hfresh
    (show N - 2 = ((N - 1) / n) * n + ((N - 1) % n - 1) from by omega)
    (show (N - 1) % n - 1 < n - 1 from by omega) hhlt
    (show W.tauIdx j + (N - 2) + 1 < W.tauIdx (j + 1) from by omega)
    (fun m hm => pinned_dagger W hW j hj hfresh hsf m (by omega) (by omega))
  rw [show (N - 1) % n - 1 + 1 = (N - 1) % n from by omega] at hstep
  rw [show W.tauIdx j + (N - 1) = W.tauIdx j + (N - 2) + 1 from by omega]
  exact hstep
theorem pinned_full {n : ℕ} (W : Walk n) (hW : W.Covering) (j : ℕ)
    (hj : j ∈ W.A0Set) (hfresh : W.FreshWindow j) (hsf : W.SwitchFree j)
    (hfull : W.FullWindow j) :
    {w | ∃ t, W.tauIdx j ≤ t ∧ t < W.tauIdx (j + 1) ∧ W.vert t = w} = V n (W.Efe j) ∧
      W.vert (W.tauIdx (j + 1) - 1) = ride n (W.xEntry j) (n - 2) (n - 1) := by
  have hj1 : j + 1 < W.numFE := W.A0_lt_numFE hj
  have hn2 : 2 ≤ n := W.two_le_n_of_lt_numFE hj1
  have hb : W.tauIdx (j + 1) < W.numVerts := W.tauIdx_lt_numVerts hj1
  have hab : W.tauIdx j < W.tauIdx (j + 1) :=
    W.tauIdx_lt_tauIdx (Nat.lt_succ_self j) hj1
  have hτ : W.tauIdx j < W.numVerts := by omega
  have hx : IsPermWord n (W.xEntry j) := W.vert_isPerm hτ
  have hEfe : W.Efe j = genLoop (W.xEntry j) :=
    W.activeLoop_firstEntry _ (W.isFirstEntry_tauIdx (by omega))
  have hfull' : W.tauIdx (j + 1) - W.tauIdx j = n * (n - 1) := hfull
  have hnd1 : ¬ n ∣ (W.tauIdx (j + 1) - W.tauIdx j - 1) := by
    rw [hfull']
    intro hdvd
    have h2 : n ∣ n * (n - 1) := Dvd.intro _ rfl
    have h3 := Nat.dvd_sub h2 hdvd
    rw [show n * (n - 1) - (n * (n - 1) - 1) = 1 from by omega] at h3
    have h4 := Nat.dvd_one.mp h3
    omega
  have hpinall : ∀ o, o < n * (n - 1) → W.vert (W.tauIdx j + o) =
      ride n (W.xEntry j) (o / n) (o % n) := by
    intro o hoo
    rcases Nat.lt_or_ge (o + 1) (n * (n - 1)) with hlt | hge
    · exact pinned_dagger W hW j hj hfresh hsf o (by omega) hoo
    · have hoeq : o = W.tauIdx (j + 1) - W.tauIdx j - 1 := by omega
      rw [hoeq]
      exact pinned_top W hW j hj hfresh hsf hnd1 (by omega)
  have hcorner : W.vert (W.tauIdx (j + 1) - 1) =
      ride n (W.xEntry j) (n - 2) (n - 1) := by
    have ho := hpinall (n * (n - 1) - 1) (by omega)
    have h5 : (n - 1) * n = n * (n - 1) := Nat.mul_comm _ _
    have h6 : (n - 1) * n = (n - 2) * n + n := by
      rw [show n - 1 = (n - 2) + 1 from by omega]
      ring
    have he1 : n * (n - 1) - 1 = (n - 1) + (n - 2) * n := by omega
    have hdiv : (n * (n - 1) - 1) / n = n - 2 := by
      rw [he1, Nat.add_mul_div_right _ _ (by omega : 0 < n),
        Nat.div_eq_of_lt (by omega)]
      omega
    have hmodq : (n * (n - 1) - 1) % n = n - 1 := by
      rw [he1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hdiv, hmodq] at ho
    rw [show W.tauIdx (j + 1) - 1 = W.tauIdx j + (n * (n - 1) - 1) from by omega]
    exact ho
  refine ⟨?_, hcorner⟩
  have hVcard : (V n (W.Efe j)).ncard = n * (n - 1) :=
    card_V n hn2 _ (W.isMarkedLoop_of_entered (by omega) (Efe_entered W j (by omega)))
  have hsub : {w | ∃ t, W.tauIdx j ≤ t ∧ t < W.tauIdx (j + 1) ∧ W.vert t = w} ⊆
      V n (W.Efe j) := by
    rintro w ⟨t, ht1, ht2, rfl⟩
    have hpin := hpinall (t - W.tauIdx j) (by omega)
    rw [show W.tauIdx j + (t - W.tauIdx j) = t from by omega] at hpin
    rw [hpin, hEfe]
    exact ride_mem_V hn2 hx _ _
  have himg : {w | ∃ t, W.tauIdx j ≤ t ∧ t < W.tauIdx (j + 1) ∧ W.vert t = w} =
      (fun o => ride n (W.xEntry j) (o / n) (o % n)) '' Set.Iio (n * (n - 1)) := by
    ext w
    constructor
    · rintro ⟨t, ht1, ht2, rfl⟩
      refine ⟨t - W.tauIdx j, by simp only [Set.mem_Iio]; omega, ?_⟩
      have hpin := hpinall (t - W.tauIdx j) (by omega)
      rw [show W.tauIdx j + (t - W.tauIdx j) = t from by omega] at hpin
      exact hpin.symm
    · rintro ⟨o, ho, rfl⟩
      simp only [Set.mem_Iio] at ho
      exact ⟨W.tauIdx j + o, by omega, by omega, hpinall o ho⟩
  have hinj : Set.InjOn (fun o => ride n (W.xEntry j) (o / n) (o % n))
      (Set.Iio (n * (n - 1))) := by
    intro o1 h1 o2 h2 heq
    simp only [Set.mem_Iio] at h1 h2
    have hd1 : o1 / n < n - 1 := Nat.div_lt_of_lt_mul h1
    have hd2 : o2 / n < n - 1 := Nat.div_lt_of_lt_mul h2
    obtain ⟨hh, hr⟩ := ride_word_inj hn2 hx hd1 hd2
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) heq
    have e1 := Nat.div_add_mod o1 n
    have e2 := Nat.div_add_mod o2 n
    rw [hh, hr] at e1
    omega
  have hIio : (Set.Iio (n * (n - 1))).ncard = n * (n - 1) := by
    rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  have hcard : {w | ∃ t, W.tauIdx j ≤ t ∧ t < W.tauIdx (j + 1) ∧
      W.vert t = w}.ncard = n * (n - 1) := by
    rw [himg, Set.InjOn.ncard_image hinj, hIio]
  exact Set.eq_of_subset_of_ncard_le hsub (by omega)
    ((permWords_finite n).subset (fun σ hσ => hσ.1))
theorem pinned_missed {n : ℕ} (W : Walk n) (hW : W.Covering) (j : ℕ)
    (hj : j ∈ W.A0Set) (hfresh : W.FreshWindow j) (hsf : W.SwitchFree j)
    (hmod : (W.tauIdx (j + 1) - W.tauIdx j - 1) ≡ (n - 1) [MOD n])
    (hN : W.tauIdx (j + 1) - W.tauIdx j ≤ (n - 2) * n) :
    (∀ r < n, ride n (W.xEntry j) (n - 2) r ∈ V n (W.Efe j)) ∧
      ∀ t, W.tauIdx j ≤ t → t < W.tauIdx (j + 1) →
        ∀ r < n, W.vert t ≠ ride n (W.xEntry j) (n - 2) r := by
  have hj1 : j + 1 < W.numFE := W.A0_lt_numFE hj
  have hn2 : 2 ≤ n := W.two_le_n_of_lt_numFE hj1
  have hb : W.tauIdx (j + 1) < W.numVerts := W.tauIdx_lt_numVerts hj1
  have hab : W.tauIdx j < W.tauIdx (j + 1) :=
    W.tauIdx_lt_tauIdx (Nat.lt_succ_self j) hj1
  have hτ : W.tauIdx j < W.numVerts := by omega
  have hx : IsPermWord n (W.xEntry j) := W.vert_isPerm hτ
  have hEfe : W.Efe j = genLoop (W.xEntry j) :=
    W.activeLoop_firstEntry _ (W.isFirstEntry_tauIdx (by omega))
  refine ⟨fun r _ => by rw [hEfe]; exact ride_mem_V hn2 hx _ _, ?_⟩
  intro t ht1 ht2 r hr hcon
  have hmodv : (W.tauIdx (j + 1) - W.tauIdx j - 1) % n = n - 1 := by
    have h2 : (W.tauIdx (j + 1) - W.tauIdx j - 1) % n = (n - 1) % n := hmod
    rwa [Nat.mod_eq_of_lt (by omega : n - 1 < n)] at h2
  have hdm := Nat.div_add_mod (W.tauIdx (j + 1) - W.tauIdx j - 1) n
  rw [Nat.mul_comm n ((W.tauIdx (j + 1) - W.tauIdx j - 1) / n), hmodv] at hdm
  have hb1 : ((W.tauIdx (j + 1) - W.tauIdx j - 1) / n + 1) * n =
      ((W.tauIdx (j + 1) - W.tauIdx j - 1) / n) * n + n := by ring
  have hh0 : (W.tauIdx (j + 1) - W.tauIdx j - 1) / n + 1 ≤ n - 2 := by
    have hmul : ((W.tauIdx (j + 1) - W.tauIdx j - 1) / n + 1) * n ≤ (n - 2) * n := by
      omega
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  have hNle : (n - 2) * n ≤ n * (n - 1) := by
    have h4 := Nat.mul_le_mul_right n (show n - 2 ≤ n - 1 by omega)
    rwa [Nat.mul_comm (n - 1) n] at h4
  have hpin : W.vert t = ride n (W.xEntry j)
      ((t - W.tauIdx j) / n) ((t - W.tauIdx j) % n) := by
    rcases Nat.lt_or_ge (t - W.tauIdx j + 1) (W.tauIdx (j + 1) - W.tauIdx j)
      with hlt | hge
    · have h5 := pinned_dagger W hW j hj hfresh hsf (t - W.tauIdx j) hlt (by omega)
      rwa [show W.tauIdx j + (t - W.tauIdx j) = t from by omega] at h5
    · have hoeq : t - W.tauIdx j = W.tauIdx (j + 1) - W.tauIdx j - 1 := by omega
      have hnd1 : ¬ n ∣ (W.tauIdx (j + 1) - W.tauIdx j - 1) := by
        intro hdvd
        obtain ⟨c, hc⟩ := hdvd
        rw [hc, Nat.mul_mod_right] at hmodv
        omega
      have h5 := pinned_top W hW j hj hfresh hsf hnd1 (by omega)
      rw [hoeq]
      rwa [show W.tauIdx j + (W.tauIdx (j + 1) - W.tauIdx j - 1) = t from by omega]
        at h5
  have hdivle : (t - W.tauIdx j) / n ≤ (W.tauIdx (j + 1) - W.tauIdx j - 1) / n :=
    Nat.div_le_div_right (by omega)
  rw [hpin] at hcon
  obtain ⟨heqh, -⟩ := ride_word_inj hn2 hx
    (show (t - W.tauIdx j) / n < n - 1 from by omega)
    (show n - 2 < n - 1 from by omega) (Nat.mod_lt _ (by omega)) hr hcon
  omega
theorem no_long_nondoor {n : ℕ} (W : Walk n) (hW : W.Covering) (j : ℕ)
    (hj : j ∈ W.A0Set) (hfresh : W.FreshWindow j) (hsf : W.SwitchFree j)
    (hnd : wt n (W.vert (W.tauIdx (j + 1) - 1)) (W.vert (W.tauIdx (j + 1))) ≠ 2) :
    W.tauIdx (j + 1) - W.tauIdx j ≤ n * (n - 1) := by
  by_contra hlong
  push_neg at hlong
  have hj1 : j + 1 < W.numFE := W.A0_lt_numFE hj
  have hn2 : 2 ≤ n := W.two_le_n_of_lt_numFE hj1
  have hb : W.tauIdx (j + 1) < W.numVerts := W.tauIdx_lt_numVerts hj1
  have hab : W.tauIdx j < W.tauIdx (j + 1) :=
    W.tauIdx_lt_tauIdx (Nat.lt_succ_self j) hj1
  have hτ : W.tauIdx j < W.numVerts := by omega
  have hx : IsPermWord n (W.xEntry j) := W.vert_isPerm hτ
  have hEfe : W.Efe j = genLoop (W.xEntry j) :=
    W.activeLoop_firstEntry _ (W.isFirstEntry_tauIdx (by omega))
  set N := W.tauIdx (j + 1) - W.tauIdx j with hNdef
  have h5 : (n - 1) * n = n * (n - 1) := Nat.mul_comm _ _
  have h6 : (n - 1) * n = (n - 2) * n + n := by
    rw [show n - 1 = (n - 2) + 1 from by omega]
    ring
  have hpin : ∀ m ≤ n * (n - 1) - 1, W.vert (W.tauIdx j + m) =
      ride n (W.xEntry j) (m / n) (m % n) := fun m hm =>
    pinned_dagger W hW j hj hfresh hsf m (by omega) (by omega)
  have he1 : n * (n - 1) - 1 = (n - 2) * n + (n - 1) := by omega
  have hdivT : (n * (n - 1) - 1) / n = n - 2 := by
    rw [he1]
    exact mul_add_div_eq (by omega) _ (by omega)
  have hmodT : (n * (n - 1) - 1) % n = n - 1 := by
    rw [he1]
    exact mul_add_mod_eq (by omega) _ (by omega)
  have hσtop : W.vert (W.tauIdx j + (n * (n - 1) - 1)) =
      ride n (W.xEntry j) (n - 2) (n - 1) := by
    have h7 := hpin (n * (n - 1) - 1) (le_refl _)
    rwa [hdivT, hmodT] at h7
  have horb : ∀ w, rotClass w = rotClass (W.vert (W.tauIdx j + (n * (n - 1) - 1))) →
      ∃ s ≤ W.tauIdx j + (n * (n - 1) - 1), W.vert s = w := by
    intro w hw
    rw [hσtop, rotClass_ride] at hw
    obtain ⟨k, hk, rfl⟩ := exists_ride_of_rotClass hn2 hx hw
    have hd1 := mul_add_div_eq (show 0 < n from by omega) (n - 2) hk
    have hm1 := mul_add_mod_eq (show 0 < n from by omega) (n - 2) hk
    refine ⟨W.tauIdx j + ((n - 2) * n + k), by omega, ?_⟩
    have h7 := hpin ((n - 2) * n + k) (by omega)
    rwa [hd1, hm1] at h7
  have hd : W.defect (W.tauIdx j + (n * (n - 1) - 1)) = 0 :=
    W.defect_eq_zero_of_A0 (by omega) hj (by omega) (by omega) (by omega)
  have hσV : W.vert (W.tauIdx j + (n * (n - 1) - 1)) ∈ V n (W.Efe j) := by
    rw [hσtop, hEfe]
    exact ride_mem_V hn2 hx _ _
  obtain ⟨-, halt⟩ := orbitend_alternatives W hW j hj hfresh hsf
    (W.tauIdx j + (n * (n - 1) - 1)) (by omega) (by omega) hσV horb hd
  rcases halt with hclose | ⟨-, hdoor, -, hnew⟩
  ·
    have hNT1 : N = n * (n - 1) + 1 := by
      by_contra hne
      have hsrc : rotClass (W.vert (W.tauIdx j + (n * (n - 1) - 1) + 1)) =
          rotClass (W.vert (W.tauIdx j + (n * (n - 1) - 1))) := by
        rw [hclose]
        exact (rotClass_eq_iff.mpr ⟨1, rfl⟩).symm
      have hafter := orbitend_after_close W hW j hj hfresh hsf
        (W.tauIdx j + (n * (n - 1) - 1)) (by omega) (by omega) hσV horb hd hclose
        (W.tauIdx j + (n * (n - 1) - 1) + 1) (by omega) (by omega) (by omega) hsrc
      exact hafter
        (W.defect_eq_zero_of_A0 (by omega) hj (by omega) (by omega) (by omega))
    have hvb1 : W.vert (W.tauIdx (j + 1) - 1) = rideAnchor n (W.xEntry j) (n - 2) := by
      rw [show W.tauIdx (j + 1) - 1 = W.tauIdx j + (n * (n - 1) - 1) + 1 from by omega,
        hclose, hσtop, rho_ride_top hn2 hx]
    have hb1eq : W.tauIdx (j + 1) - 1 + 1 = W.tauIdx (j + 1) := by omega
    have hd' : W.defect (W.tauIdx (j + 1) - 1) = 0 :=
      W.defect_eq_zero_of_A0 (by omega) hj (by omega) (by omega) (by omega)
    have hFEb : W.IsFirstEntryTime (W.tauIdx (j + 1) - 1 + 1) := by
      rw [hb1eq]
      exact W.isFirstEntry_tauIdx hj1
    have hwt2 := W.two_le_wt_into_firstEntry hFEb
    rw [hb1eq] at hwt2
    have hwle := localtight_wt_le_three W hW (W.tauIdx (j + 1) - 1) (by omega) hd'
    rw [hb1eq] at hwle
    have hwt3 : wt n (W.vert (W.tauIdx (j + 1) - 1)) (W.vert (W.tauIdx (j + 1))) = 3 := by
      omega
    obtain ⟨-, hc3, -⟩ := localtight_w3 W hW (W.tauIdx (j + 1) - 1) (by omega) hd'
      (by rwa [hb1eq])
    obtain ⟨hfirst, -⟩ := W.dc_eq_one_data (by omega) hc3
    have hd2 := mul_add_div_eq (show 0 < n from by omega) (n - 2) (show 0 < n from by omega)
    have hm2 := mul_add_mod_eq (show 0 < n from by omega) (n - 2) (show 0 < n from by omega)
    have hearly := hpin ((n - 2) * n + 0) (by omega)
    rw [hd2, hm2] at hearly
    refine hfirst (W.tauIdx j + ((n - 2) * n + 0)) (by omega) ?_
    rw [hearly, hvb1]
    exact List.rotate_zero _
  ·
    refine hnew (W.tauIdx j) (by omega) ?_
    rw [hdoor, hσtop, door_ride_top, show n - 2 + 1 = n - 1 from by omega,
      rideAnchor_wrap hn2 hx]
    rfl
theorem nondoor_short_ending {n : ℕ} (W : Walk n) (hW : W.Covering) (j : ℕ)
    (hj : j ∈ W.A0Set) (hfresh : W.FreshWindow j) (hsf : W.SwitchFree j)
    (hshort : W.ShortWindow j)
    (hnd : wt n (W.vert (W.tauIdx (j + 1) - 1)) (W.vert (W.tauIdx (j + 1))) ≠ 2) :
    (W.tauIdx (j + 1) - W.tauIdx j - 1) ≡ (n - 1) [MOD n] ∧
      W.tauIdx (j + 1) - W.tauIdx j ≤ (n - 2) * n := by
  have hj1 : j + 1 < W.numFE := W.A0_lt_numFE hj
  have hn2 : 2 ≤ n := W.two_le_n_of_lt_numFE hj1
  have hb : W.tauIdx (j + 1) < W.numVerts := W.tauIdx_lt_numVerts hj1
  have hab : W.tauIdx j < W.tauIdx (j + 1) :=
    W.tauIdx_lt_tauIdx (Nat.lt_succ_self j) hj1
  have hτ : W.tauIdx j < W.numVerts := by omega
  have hx : IsPermWord n (W.xEntry j) := W.vert_isPerm hτ
  have hEfe : W.Efe j = genLoop (W.xEntry j) :=
    W.activeLoop_firstEntry _ (W.isFirstEntry_tauIdx (by omega))
  set N := W.tauIdx (j + 1) - W.tauIdx j with hNdef
  have hshort' : N < n * (n - 1) := hshort
  have hb1eq : W.tauIdx (j + 1) - 1 + 1 = W.tauIdx (j + 1) := by omega
  have hd' : W.defect (W.tauIdx (j + 1) - 1) = 0 :=
    W.defect_eq_zero_of_A0 (by omega) hj (by omega) (by omega) (by omega)
  have hFEb : W.IsFirstEntryTime (W.tauIdx (j + 1) - 1 + 1) := by
    rw [hb1eq]
    exact W.isFirstEntry_tauIdx hj1
  have hwt2 := W.two_le_wt_into_firstEntry hFEb
  rw [hb1eq] at hwt2
  have hwle := localtight_wt_le_three W hW (W.tauIdx (j + 1) - 1) (by omega) hd'
  rw [hb1eq] at hwle
  obtain ⟨-, hc3, -⟩ := localtight_w3 W hW (W.tauIdx (j + 1) - 1) (by omega) hd'
    (by rw [hb1eq]; omega)
  obtain ⟨hfirst, hothers⟩ := W.dc_eq_one_data (by omega) hc3
  have hkill : ∀ h₀ r', h₀ < n - 1 → r' ≠ n - 1 → r' < n →
      W.vert (W.tauIdx (j + 1) - 1) = ride n (W.xEntry j) h₀ r' →
      N - 2 < h₀ * n + (n - 1) → False := by
    intro h₀ r' hh0 hr'ne hr'lt hvb1 harith
    have hwne : ride n (W.xEntry j) h₀ (n - 1) ≠ W.vert (W.tauIdx (j + 1) - 1) := by
      rw [hvb1]
      intro hcon
      obtain ⟨-, hre⟩ := ride_word_inj hn2 hx hh0 hh0 (by omega) hr'lt hcon
      exact hr'ne hre.symm
    have hcls : rotClass (ride n (W.xEntry j) h₀ (n - 1)) =
        rotClass (W.vert (W.tauIdx (j + 1) - 1)) := by
      rw [hvb1, rotClass_ride, rotClass_ride]
    obtain ⟨s, hs, hsv⟩ := hothers _ hcls hwne
    rcases Nat.lt_or_ge s (W.tauIdx j) with hsa | hsa
    · apply hfresh s hsa
      rw [hsv, hEfe]
      exact ride_mem_V hn2 hx _ _
    · have hslt : s - W.tauIdx j + 1 < N := by omega
      have hpins := pinned_dagger W hW j hj hfresh hsf (s - W.tauIdx j) hslt (by omega)
      rw [show W.tauIdx j + (s - W.tauIdx j) = s from by omega] at hpins
      rw [hpins] at hsv
      have hdlt : (s - W.tauIdx j) / n < n - 1 := Nat.div_lt_of_lt_mul (by omega)
      obtain ⟨hdh, hdr⟩ := ride_word_inj hn2 hx hdlt hh0
        (Nat.mod_lt _ (by omega)) (by omega) hsv
      have hda := Nat.div_add_mod (s - W.tauIdx j) n
      rw [hdh, hdr, Nat.mul_comm n h₀] at hda
      omega
  have hmodv : (N - 1) % n = n - 1 := by
    by_contra hne
    have hrn : (N - 1) % n < n := Nat.mod_lt _ (by omega)
    have hdm := Nat.div_add_mod (N - 1) n
    rw [Nat.mul_comm n ((N - 1) / n)] at hdm
    have hh0lt : (N - 1) / n < n - 1 := Nat.div_lt_of_lt_mul (by omega)
    rcases Nat.eq_zero_or_pos ((N - 1) % n) with hr0 | hrpos
    ·
      rcases Nat.eq_zero_or_pos (N - 1) with hN1 | hNpos
      ·
        have hvb1 : W.vert (W.tauIdx (j + 1) - 1) = ride n (W.xEntry j) 0 0 := by
          rw [show W.tauIdx (j + 1) - 1 = W.tauIdx j from by omega]
          exact (List.rotate_zero _).symm
        exact hkill 0 0 (by omega) (by omega) (by omega) hvb1 (by omega)
      ·
        have hh0pos : 1 ≤ (N - 1) / n := by
          rcases Nat.eq_zero_or_pos ((N - 1) / n) with h0 | h0
          · rw [h0, Nat.zero_mul] at hdm
            omega
          · exact h0
        have hbr2 : ((N - 1) / n - 1 + 1) * n = ((N - 1) / n - 1) * n + n := by ring
        have hbr3 : (N - 1) / n - 1 + 1 = (N - 1) / n := by omega
        have hbr4 : ((N - 1) / n - 1) * n + n = ((N - 1) / n) * n := by
          rw [← hbr2, hbr3]
        have he0 : N - 2 = ((N - 1) / n - 1) * n + (n - 1) := by omega
        have hpin2 : ∀ m ≤ N - 2, W.vert (W.tauIdx j + m) =
            ride n (W.xEntry j) (m / n) (m % n) := fun m hm =>
          pinned_dagger W hW j hj hfresh hsf m (by omega) (by omega)
        have hdive : (N - 2) / n = (N - 1) / n - 1 := by
          rw [he0]
          exact mul_add_div_eq (by omega) _ (by omega)
        have hmode : (N - 2) % n = n - 1 := by
          rw [he0]
          exact mul_add_mod_eq (by omega) _ (by omega)
        have hσprev : W.vert (W.tauIdx j + (N - 2)) =
            ride n (W.xEntry j) ((N - 1) / n - 1) (n - 1) := by
          have h7 := hpin2 (N - 2) (le_refl _)
          rwa [hdive, hmode] at h7
        have horb2 : ∀ w,
            rotClass w = rotClass (W.vert (W.tauIdx j + (N - 2))) →
            ∃ s ≤ W.tauIdx j + (N - 2), W.vert s = w := by
          intro w hw
          rw [hσprev, rotClass_ride] at hw
          obtain ⟨k, hk, rfl⟩ := exists_ride_of_rotClass hn2 hx hw
          have hd1 := mul_add_div_eq (show 0 < n from by omega) ((N - 1) / n - 1) hk
          have hm1 := mul_add_mod_eq (show 0 < n from by omega) ((N - 1) / n - 1) hk
          refine ⟨W.tauIdx j + (((N - 1) / n - 1) * n + k), by omega, ?_⟩
          have h7 := hpin2 (((N - 1) / n - 1) * n + k) (by omega)
          rwa [hd1, hm1] at h7
        have hdprev : W.defect (W.tauIdx j + (N - 2)) = 0 :=
          W.defect_eq_zero_of_A0 (by omega) hj (by omega) (by omega) (by omega)
        have hσV : W.vert (W.tauIdx j + (N - 2)) ∈ V n (W.Efe j) := by
          rw [hσprev, hEfe]
          exact ride_mem_V hn2 hx _ _
        obtain ⟨-, halt⟩ := orbitend_alternatives W hW j hj hfresh hsf
          (W.tauIdx j + (N - 2)) (by omega) (by omega) hσV horb2 hdprev
        rcases halt with hclose | ⟨-, hdoor, -, -⟩
        ·
          have hvb1 : W.vert (W.tauIdx (j + 1) - 1) =
              ride n (W.xEntry j) ((N - 1) / n - 1) 0 := by
            rw [show W.tauIdx (j + 1) - 1 = W.tauIdx j + (N - 2) + 1 from by omega,
              hclose, hσprev, rho_ride_top hn2 hx]
            exact (List.rotate_zero _).symm
          have hd2 := mul_add_div_eq (show 0 < n from by omega)
            ((N - 1) / n - 1) (show 0 < n from by omega)
          have hm2 := mul_add_mod_eq (show 0 < n from by omega)
            ((N - 1) / n - 1) (show 0 < n from by omega)
          have hearly := hpin2 (((N - 1) / n - 1) * n + 0) (by omega)
          rw [hd2, hm2] at hearly
          refine hfirst (W.tauIdx j + (((N - 1) / n - 1) * n + 0)) (by omega) ?_
          rw [hearly, hvb1]
        ·
          have hvb1 : W.vert (W.tauIdx (j + 1) - 1) =
              ride n (W.xEntry j) ((N - 1) / n) 0 := by
            rw [show W.tauIdx (j + 1) - 1 = W.tauIdx j + (N - 2) + 1 from by omega,
              hdoor, hσprev, door_ride_top, hbr3]
            exact (List.rotate_zero _).symm
          exact hkill ((N - 1) / n) 0 hh0lt (by omega) (by omega) hvb1 (by omega)
    ·
      have hnd1 : ¬ n ∣ (N - 1) := by
        intro hdvd
        obtain ⟨c, hc⟩ := hdvd
        rw [hc, Nat.mul_mod_right] at hrpos
        omega
      have htop := pinned_top W hW j hj hfresh hsf hnd1 (by omega)
      have hvb1 : W.vert (W.tauIdx (j + 1) - 1) =
          ride n (W.xEntry j) ((N - 1) / n) ((N - 1) % n) := by
        rw [show W.tauIdx (j + 1) - 1 = W.tauIdx j + (N - 1) from by omega]
        exact htop
      exact hkill ((N - 1) / n) ((N - 1) % n) hh0lt hne (by omega) hvb1 (by omega)
  refine ⟨?_, ?_⟩
  · show (N - 1) % n = (n - 1) % n
    rw [hmodv, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
  · have hdm2 := Nat.div_add_mod (N - 1) n
    rw [Nat.mul_comm n ((N - 1) / n), hmodv] at hdm2
    have hb2 : ((N - 1) / n + 1) * n = ((N - 1) / n) * n + n := by ring
    have hb3 : (n - 1) * n = (n - 2) * n + n := by
      rw [show n - 1 = (n - 2) + 1 from by omega]
      ring
    have hb4 : (n - 1) * n = n * (n - 1) := Nat.mul_comm _ _
    have hlt : ((N - 1) / n + 1) * n < ((n - 2) + 1) * n := by
      have hb5 : ((n - 2) + 1) * n = (n - 2) * n + n := by ring
      omega
    have hle2 := lt_of_mul_lt_mul_right hlt (Nat.zero_le n)
    have hle3 := Nat.mul_le_mul_right n (show (N - 1) / n + 1 ≤ n - 2 from by omega)
    omega
theorem full_corner_exit {n : ℕ} (W : Walk n) (hW : W.Covering) (j : ℕ)
    (hj : j ∈ W.A0Set) (hfresh : W.FreshWindow j) (hsf : W.SwitchFree j)
    (hfull : W.FullWindow j)
    (hbr : W.xEntry (j + 1) ≠ Msucc n (W.xEntry j))
    (hnd : wt n (W.vert (W.tauIdx (j + 1) - 1)) (W.vert (W.tauIdx (j + 1))) ≠ 2) :
    ∃ y, y ∈ V n (W.Efe j) ∧ y ∈ V n (W.Efe (j + 1)) ∧
      ∃ t < W.tauIdx (j + 1), W.vert t = y := by
  have hj1 : j + 1 < W.numFE := W.A0_lt_numFE hj
  have hn2 : 2 ≤ n := W.two_le_n_of_lt_numFE hj1
  have hb : W.tauIdx (j + 1) < W.numVerts := W.tauIdx_lt_numVerts hj1
  have hab : W.tauIdx j < W.tauIdx (j + 1) :=
    W.tauIdx_lt_tauIdx (Nat.lt_succ_self j) hj1
  have hτ : W.tauIdx j < W.numVerts := by omega
  have hx : IsPermWord n (W.xEntry j) := W.vert_isPerm hτ
  have hEfe : W.Efe j = genLoop (W.xEntry j) :=
    W.activeLoop_firstEntry _ (W.isFirstEntry_tauIdx (by omega))
  obtain ⟨hvis, hcorner⟩ := pinned_full W hW j hj hfresh hsf hfull
  set z := W.vert (W.tauIdx (j + 1)) with hzdef
  have hxz : W.xEntry (j + 1) = z := rfl
  have hzperm : IsPermWord n z := W.vert_isPerm hb
  have hσperm : IsPermWord n (W.vert (W.tauIdx (j + 1) - 1)) := W.vert_isPerm (by omega)
  have hb1eq : W.tauIdx (j + 1) - 1 + 1 = W.tauIdx (j + 1) := by omega
  have hd' : W.defect (W.tauIdx (j + 1) - 1) = 0 :=
    W.defect_eq_zero_of_A0 (by omega) hj (by omega) (by omega) (by omega)
  have hFEb : W.IsFirstEntryTime (W.tauIdx (j + 1) - 1 + 1) := by
    rw [hb1eq]
    exact W.isFirstEntry_tauIdx hj1
  have hwt2 := W.two_le_wt_into_firstEntry hFEb
  rw [hb1eq, ← hzdef] at hwt2
  have hwle := localtight_wt_le_three W hW (W.tauIdx (j + 1) - 1) (by omega) hd'
  rw [hb1eq, ← hzdef] at hwle
  have hwt3 : wt n (W.vert (W.tauIdx (j + 1) - 1)) z = 3 := by omega
  have hn3 : 3 ≤ n := le_n_of_wt_eq hσperm hwt3 (by omega)
  obtain ⟨A, hA⟩ : ∃ A, (W.xEntry j).getLastD 0 = A := ⟨_, rfl⟩
  have hcw : ride n (W.xEntry j) (n - 2) (n - 1) =
      (W.xEntry j).getLastD 0 ::
        ((W.xEntry j).erase ((W.xEntry j).getLastD 0)).rotate (n - 2) := by
    rw [ride, rideAnchor_eq_all (by omega) hx (n - 2),
      rotate_last _ _ (by rw [List.length_rotate, erase_getLastD hx.nodup,
        List.length_dropLast, hx.length])]
  obtain ⟨β, γ, r, hur⟩ : ∃ β γ r,
      ((W.xEntry j).erase ((W.xEntry j).getLastD 0)).rotate (n - 2) = β :: γ :: r := by
    have hlen : (((W.xEntry j).erase ((W.xEntry j).getLastD 0)).rotate
        (n - 2)).length = n - 1 := by
      rw [List.length_rotate, erase_getLastD hx.nodup, List.length_dropLast, hx.length]
    rcases hu : ((W.xEntry j).erase ((W.xEntry j).getLastD 0)).rotate (n - 2)
      with _ | ⟨β, t⟩
    · rw [hu] at hlen
      simp at hlen
      omega
    · rcases t with _ | ⟨γ, r⟩
      · rw [hu] at hlen
        simp at hlen
        omega
      · exact ⟨β, γ, r, rfl⟩
  have hσc : W.vert (W.tauIdx (j + 1) - 1) = A :: β :: γ :: r := by
    rw [hcorner, hcw, hur, hA]
  have hσcperm : IsPermWord n (A :: β :: γ :: r) := by
    rw [← hσc]
    exact hσperm
  have hσcnd := hσcperm.nodup
  have hnd1 := List.nodup_cons.mp hσcnd
  have hnd2 := List.nodup_cons.mp hnd1.2
  have hnd3 := List.nodup_cons.mp hnd2.2
  have hAmem := hnd1.1
  simp only [List.mem_cons, not_or] at hAmem
  obtain ⟨hAβ, hAγ, hAr⟩ := hAmem
  have hβmem := hnd2.1
  simp only [List.mem_cons, not_or] at hβmem
  obtain ⟨hβγ, hβr⟩ := hβmem
  have hγr := hnd3.1
  have hmsucc : Msucc n (W.xEntry j) = r ++ [γ, β, A] := by
    show (((W.xEntry j).erase ((W.xEntry j).getLastD 0)).rotate (n - 2)).drop 2 ++
      [(((W.xEntry j).erase ((W.xEntry j).getLastD 0)).rotate (n - 2)).getD 1 0,
        (((W.xEntry j).erase ((W.xEntry j).getLastD 0)).rotate (n - 2)).getD 0 0,
        (W.xEntry j).getLastD 0] = r ++ [γ, β, A]
    rw [hur, hA]
    rfl
  have hover := (wt_spec (u := W.vert (W.tauIdx (j + 1) - 1)) (v := z) (by omega)
    (le_of_eq hσperm.length)).2.2
  rw [hwt3] at hover
  have hzr : z = r ++ z.drop (n - 3) := by
    conv_lhs => rw [← List.take_append_drop (n - 3) z]
    congr 1
    rw [← hover, hσc]
    rfl
  obtain ⟨t1, t2, t3, hz3⟩ : ∃ t1 t2 t3, z.drop (n - 3) = [t1, t2, t3] := by
    apply List.length_eq_three.mp
    rw [List.length_drop, hzperm.length]
    omega
  rw [hz3] at hzr
  have hznd := hzperm.nodup
  rw [hzr] at hznd
  have hzndparts := List.nodup_append.mp hznd
  have hznd3 := hzndparts.2.1
  have hzσ : z ~ A :: β :: γ :: r :=
    (isPermWord_iff_perm_refList.mp hzperm).trans
      (isPermWord_iff_perm_refList.mp hσcperm).symm
  have hch : r ++ [t1, t2, t3] ~ r ++ [A, β, γ] := by
    rw [← hzr]
    exact hzσ.trans (List.perm_append_comm (l₁ := [A, β, γ]) (l₂ := r))
  have hperm3 : [t1, t2, t3] ~ [A, β, γ] := (List.perm_append_left_iff r).mp hch
  have hps : ProperStep n (W.vert (W.tauIdx (j + 1) - 1)) z := by
    have h7 := W.properStep (show W.tauIdx (j + 1) - 1 + 1 < W.numVerts from by omega)
    rwa [hb1eq] at h7
  have hprop := (properStep_iff_prop n (W.vert (W.tauIdx (j + 1) - 1)) z
    hσperm hzperm).mp hps
  have hne1 : t1 ≠ A := by
    intro he
    apply hprop 1 (by omega) (by rw [hwt3]; omega)
    rw [hwt3, hz3, hσc, he]
    rfl
  have hne2 : ([t1, t2] : List ℕ).toFinset ≠ ([A, β] : List ℕ).toFinset := by
    intro he
    apply hprop 2 (by omega) (by rw [hwt3]; omega)
    rw [hwt3, hz3, hσc]
    exact he
  have ht1mem : t1 ∈ [A, β, γ] := hperm3.subset List.mem_cons_self
  have ht2mem : t2 ∈ [A, β, γ] :=
    hperm3.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  have ht3mem : t3 ∈ [A, β, γ] :=
    hperm3.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht1mem ht2mem ht3mem
  have ht12 : t1 ≠ t2 := (List.nodup_cons.mp hznd3).1 ∘ (by
    intro he
    rw [he]
    exact List.mem_cons_self)
  have ht13 : t1 ≠ t3 := (List.nodup_cons.mp hznd3).1 ∘ (by
    intro he
    rw [he]
    exact List.mem_cons_of_mem _ List.mem_cons_self)
  have ht23 : t2 ≠ t3 :=
    (List.nodup_cons.mp (List.nodup_cons.mp hznd3).2).1 ∘ (by
      intro he
      rw [he]
      exact List.mem_cons_self)
  have hcase : (t1 = β ∧ t2 = γ ∧ t3 = A) ∨ (t1 = γ ∧ t2 = A ∧ t3 = β) ∨
      (t1 = γ ∧ t2 = β ∧ t3 = A) := by
    rcases ht1mem with h1 | h1 | h1
    · exact absurd h1 hne1
    ·
      rcases ht2mem with h2 | h2 | h2
      · exfalso
        apply hne2
        rw [h1, h2]
        ext y
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
        tauto
      · exact absurd (h1.trans h2.symm) ht12
      · rcases ht3mem with h3 | h3 | h3
        · exact Or.inl ⟨h1, h2, h3⟩
        · exact absurd (h1.trans h3.symm) ht13
        · exact absurd (h2.trans h3.symm) ht23
    ·
      rcases ht2mem with h2 | h2 | h2
      · rcases ht3mem with h3 | h3 | h3
        · exact absurd (h2.trans h3.symm) ht23
        · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
        · exact absurd (h1.trans h3.symm) ht13
      · rcases ht3mem with h3 | h3 | h3
        · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
        · exact absurd (h2.trans h3.symm) ht23
        · exact absurd (h1.trans h3.symm) ht13
      · exact absurd (h1.trans h2.symm) ht12
  have hclassx : rotClass ((W.xEntry j).dropLast) = rotClass (β :: γ :: r) := by
    rw [← erase_getLastD hx.nodup]
    rw [← hur]
    exact (rotClass_eq_iff.mpr ⟨n - 2, rfl⟩)
  rcases hcase with ⟨he1, he2, he3⟩ | ⟨he1, he2, he3⟩ | ⟨he1, he2, he3⟩
  ·
    exfalso
    rw [he1, he2, he3] at hzr
    have hzform : z = (r ++ [β, γ]) ++ [A] := by
      rw [hzr]
      simp
    have hgz : genLoop z = (A, rotClass (r ++ [β, γ])) := by
      rw [hzform]
      show (((r ++ [β, γ]) ++ [A]).getLastD 0,
        rotClass ((r ++ [β, γ]) ++ [A]).dropLast) = _
      rw [List.getLastD_concat, List.dropLast_concat]
    have hrot2 : rotClass (r ++ [β, γ]) = rotClass (β :: γ :: r) := by
      refine (rotClass_eq_iff.mpr ⟨2, ?_⟩).symm
      rw [List.rotate_eq_drop_append_take (by simp only [List.length_cons]; omega)]
      rfl
    have hEfeEq : W.Efe j = W.Efe (j + 1) := by
      rw [Efe_eq_genLoop_xEntry W (j + 1) hj1, hxz, hgz, hEfe]
      show (_, rotClass ((W.xEntry j).dropLast)) = _
      rw [hA, hclassx, ← hrot2]
    exact Efe_injective W j (j + 1) (by omega) hj1 (by omega) hEfeEq
  ·
    rw [he1, he2, he3] at hzr
    have hyperm : IsPermWord n (r ++ [β, γ, A]) := by
      have s1 : (γ :: A :: r) ~ (A :: γ :: r) := List.Perm.swap A γ r
      have s2 : (β :: γ :: A :: r) ~ (β :: A :: γ :: r) := s1.cons β
      have s3 : (β :: A :: γ :: r) ~ (A :: β :: γ :: r) := List.Perm.swap A β (γ :: r)
      have hyp : (r ++ [β, γ, A]) ~ (A :: β :: γ :: r) :=
        (List.perm_append_comm (l₁ := r) (l₂ := [β, γ, A])).trans (s2.trans s3)
      exact isPermWord_iff_perm_refList.mpr
        (hyp.trans (isPermWord_iff_perm_refList.mp hσcperm))
    have hymemL : r ++ [β, γ, A] ∈ V n (W.Efe j) := by
      rw [hEfe]
      refine ⟨hyperm, ?_⟩
      show rotClass ((r ++ [β, γ, A]).erase ((W.xEntry j).getLastD 0)) =
        rotClass ((W.xEntry j).dropLast)
      rw [hA]
      have herase : (r ++ [β, γ, A]).erase A = r ++ [β, γ] := by
        rw [show r ++ [β, γ, A] = (r ++ [β, γ]) ++ [A] from by simp,
          List.erase_append_right _ (by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
            rintro (h | h | h)
            · exact hAr h
            · exact hAβ h
            · exact hAγ h),
          List.erase_cons_head, List.append_nil]
      rw [herase, hclassx]
      refine (rotClass_eq_iff.mpr ⟨2, ?_⟩).symm
      rw [List.rotate_eq_drop_append_take (by simp only [List.length_cons]; omega)]
      rfl
    have hzform : z = (r ++ [γ, A]) ++ [β] := by
      rw [hzr]
      simp
    have hgz : genLoop z = (β, rotClass (r ++ [γ, A])) := by
      rw [hzform]
      show (((r ++ [γ, A]) ++ [β]).getLastD 0,
        rotClass ((r ++ [γ, A]) ++ [β]).dropLast) = _
      rw [List.getLastD_concat, List.dropLast_concat]
    have hymemR : r ++ [β, γ, A] ∈ V n (W.Efe (j + 1)) := by
      rw [Efe_eq_genLoop_xEntry W (j + 1) hj1, hxz, hgz]
      refine ⟨hyperm, ?_⟩
      show rotClass ((r ++ [β, γ, A]).erase β) = rotClass (r ++ [γ, A])
      rw [List.erase_append_right _ hβr, List.erase_cons_head]
    refine ⟨r ++ [β, γ, A], hymemL, hymemR, ?_⟩
    have hy' : r ++ [β, γ, A] ∈
        {w | ∃ t, W.tauIdx j ≤ t ∧ t < W.tauIdx (j + 1) ∧ W.vert t = w} := by
      rw [hvis]
      exact hymemL
    obtain ⟨t, -, ht2, hty⟩ := hy'
    exact ⟨t, ht2, hty⟩
  ·
    exfalso
    rw [he1, he2, he3] at hzr
    apply hbr
    rw [hxz, hzr, ← hmsucc]
theorem full_residual_charge {n : ℕ} (W : Walk n) (hW : W.Covering) (j : ℕ)
    (hj : j ∈ W.A0Set) (hfresh : W.FreshWindow j) (hsf : W.SwitchFree j)
    (hfull : W.FullWindow j)
    (hbr : W.xEntry (j + 1) ≠ Msucc n (W.xEntry j))
    (hnd : wt n (W.vert (W.tauIdx (j + 1) - 1)) (W.vert (W.tauIdx (j + 1))) ≠ 2) :
    (W.chargeSet j).Nonempty := by
  obtain ⟨y, hyL, hyL', t, ht, hty⟩ :=
    full_corner_exit W hW j hj hfresh hsf hfull hbr hnd
  have hj1 : j + 1 < W.numFE := hj.1.1
  have hL'ent : W.Entered (W.Efe (j + 1)) := Efe_entered W (j + 1) hj1
  have hO : Incident n (rotClass y) (W.Efe (j + 1)) :=
    (incident_iff_exists_mem n _ _).mpr ⟨y, rfl, hyL'⟩
  have hpre : W.PreEntryOwner (rotClass y) (W.Efe (j + 1)) := by
    refine ⟨⟨hL'ent, hO⟩, t, ?_, by rw [hty]⟩
    rw [W.tauLoop_Efe hj1]
    exact ht
  obtain ⟨hD, _, hFne⟩ := owner_bookkeeping W hW _ _ hpre
  exact ⟨(rotClass y, W.Efe (j + 1)), hD, hO, Or.inr rfl, fun _ => hFne⟩
theorem anchored_missed_orbit {n : ℕ} (W : Walk n) (hW : W.Covering)
    (L : MarkedLoop) (O : RotClass) (hOL : Incident n O L) (hL : W.Entered L)
    (t : ℕ) (ht : t < W.numVerts) (htO : rotClass (W.vert t) = O)
    (hfirst : ∀ s < t, rotClass (W.vert s) ≠ O)
    (t0 : ℕ) (ht0 : W.IsFirstEntryTime t0) (ht0t : t0 ≤ t)
    (hbef : W.EnteredBefore t0 L) :
    (∃ O', O' ∈ W.Dset ∧ L ∈ W.OmegaSet O') ∨
      ∃ i ∈ W.Pset, W.vert (i + 1) ∈ V n L := by
  obtain ⟨sb, hsb, hsbL⟩ := hbef
  have ht0pos : 0 < t0 := by omega
  have hn2 : 2 ≤ n := by
    by_contra hlt
    push_neg at hlt
    refine hfirst 0 (by omega) ?_
    rw [eq_of_isPermWord_le_one (by omega) (W.vert_isPerm (by omega))
      (W.vert_isPerm ht)]
    exact htO
  by_cases hcross : ∃ i, t0 ≤ i ∧ i < t ∧ 0 < W.defect i ∧ W.vert (i + 1) ∈ V n L
  · obtain ⟨i, hi1, hi2, hi3, hi4⟩ := hcross
    exact Or.inr ⟨i, ⟨by omega, hi3⟩, hi4⟩
  push_neg at hcross
  have ht1e : t - 1 + 1 = t := by omega
  have hwt : 2 ≤ wt n (W.vert (t - 1)) (W.vert t) := by
    by_contra hlt2
    push_neg at hlt2
    have hu := W.vert_isPerm (show t - 1 < W.numVerts from by omega)
    have hv := W.vert_isPerm ht
    have hw1 : wt n (W.vert (t - 1)) (W.vert t) = 1 := by
      have h7 := (wt_spec (u := W.vert (t - 1)) (v := W.vert t) (by omega)
        (le_of_eq hu.length)).1
      omega
    have hrho : W.vert t = rho (W.vert (t - 1)) :=
      eq_rho_of_wt_one (by omega) hu hv hw1
    refine hfirst (t - 1) (by omega) ?_
    rw [← htO, hrho]
    exact rotClass_eq_iff.mpr ⟨1, rfl⟩
  have hactt : W.activeLoop t = genLoop (W.vert t) := by
    rw [← ht1e]
    exact W.activeLoop_of_two_le_wt (by rw [ht1e]; exact hwt)
  by_cases hHt : genLoop (W.vert t) = L
  case neg =>
    left
    refine ⟨O, ?_, hL, hOL⟩
    show 2 ≤ W.mu O
    exact (Set.one_lt_ncard (W.omega_finite O)).mpr
      ⟨L, ⟨hL, hOL⟩, genLoop (W.vert t), ⟨⟨t, ht, hactt⟩,
        incident_of_mem _ htO (mem_V_genLoop n _ (W.vert_isPerm ht))⟩,
        fun hcon => hHt hcon.symm⟩
  case pos =>
    have htnFE : ¬ W.IsFirstEntryTime t := by
      intro hFE
      exact hFE.2 sb (by omega) (by rw [hsbL, hactt, hHt])
    have ht0lt : t0 < t := by
      rcases Nat.lt_or_eq_of_le ht0t with h | h
      · exact h
      · exact absurd (h ▸ ht0) htnFE
    set S := {s | t0 ≤ s ∧ s < t ∧ (W.IsFirstEntryTime s ∨ W.vert s ∉ V n L)}
      with hSdef
    have hSne : S.Nonempty := ⟨t0, le_refl _, ht0lt, Or.inl ht0⟩
    have hSfin : S.Finite := (Set.finite_Iio t).subset (fun s hs => hs.2.1)
    have hs0mem : sSup S ∈ S := hSne.csSup_mem hSfin
    obtain ⟨hs0a, hs0b, hs0anch⟩ := hs0mem
    have hs0max : ∀ s', sSup S < s' → s' < t →
        W.vert s' ∈ V n L ∧ ¬ W.IsFirstEntryTime s' := by
      intro s' h1 h2
      by_contra hcon
      have hs'S : s' ∈ S := by
        refine ⟨by omega, h2, ?_⟩
        rcases Classical.em (W.IsFirstEntryTime s') with h | h
        · exact Or.inl h
        · rcases Classical.em (W.vert s' ∈ V n L) with h' | h'
          · exact absurd ⟨h', h⟩ hcon
          · exact Or.inr h'
      have := le_csSup hSfin.bddAbove hs'S
      omega
    have htarget : W.vert (sSup S + 1) ∈ V n L := by
      rcases Nat.lt_or_eq_of_le (show sSup S + 1 ≤ t from by omega) with h | h
      · exact (hs0max (sSup S + 1) (by omega) h).1
      · rw [h]
        exact hOL _ htO
    have hH : W.activeLoop (sSup S) ≠ L := by
      rcases hs0anch with hFE | hnV
      · intro hcon
        exact hFE.2 sb (by omega) (by rw [hsbL, hcon])
      · intro hcon
        exact hnV (by rw [← hcon]; exact vert_mem_activeLoop W _ (by omega))
    have hd0 : W.defect (sSup S) = 0 := by
      have hle : W.defect (sSup S) ≤ 0 := by
        by_contra hpos
        push_neg at hpos
        exact hcross (sSup S) hs0a (by omega) hpos htarget
      have h8 := W.defect_nonneg_of_pos (by omega)
        (show sSup S + 1 < W.numVerts from by omega)
      omega
    left
    exact anchored_boundary W hW L (sSup S) (by omega) ⟨sb, by omega, hsbL⟩
      htarget hd0 hH
theorem short_residual_dispatch {n : ℕ} (W : Walk n) (hW : W.Covering) (j : ℕ)
    (hj : j ∈ W.A0Set) (hfresh : W.FreshWindow j) (hsf : W.SwitchFree j)
    (hshort : W.ShortWindow j)
    (hnd : wt n (W.vert (W.tauIdx (j + 1) - 1)) (W.vert (W.tauIdx (j + 1))) ≠ 2) :
    (W.chargeSet j).Nonempty ∨ ∃ i ∈ W.Pset, W.vert (i + 1) ∈ V n (W.Efe j) := by
  have hj1 : j + 1 < W.numFE := W.A0_lt_numFE hj
  have hn2 : 2 ≤ n := W.two_le_n_of_lt_numFE hj1
  have hb : W.tauIdx (j + 1) < W.numVerts := W.tauIdx_lt_numVerts hj1
  have hab : W.tauIdx j < W.tauIdx (j + 1) :=
    W.tauIdx_lt_tauIdx (Nat.lt_succ_self j) hj1
  have hτ : W.tauIdx j < W.numVerts := by omega
  have hx : IsPermWord n (W.xEntry j) := W.vert_isPerm hτ
  obtain ⟨hcong, hsize⟩ := nondoor_short_ending W hW j hj hfresh hsf hshort hnd
  obtain ⟨hmemall, hmiss⟩ := pinned_missed W hW j hj hfresh hsf hcong hsize
  set O := rotClass (rideAnchor n (W.xEntry j) (n - 2)) with hOdef
  have hOL : Incident n O (W.Efe j) := by
    apply incident_of_mem (rideAnchor n (W.xEntry j) (n - 2)) rfl
    have h7 := hmemall 0 (by omega)
    rwa [show ride n (W.xEntry j) (n - 2) 0 = rideAnchor n (W.xEntry j) (n - 2)
      from List.rotate_zero _] at h7
  obtain ⟨i0, hi0, hi0w⟩ :=
    List.getElem_of_mem (hW _ (isPermWord_rideAnchor hn2 hx (n - 2)))
  have hne : {s | s < W.numVerts ∧ rotClass (W.vert s) = O}.Nonempty :=
    ⟨i0, hi0, by rw [W.vert_eq_getElem hi0, hi0w]⟩
  obtain ⟨ht1, ht2⟩ := W.sVisit_spec hne
  have htmin : ∀ s < W.sVisit O, rotClass (W.vert s) ≠ O := by
    intro s hs hcon
    have h8 := W.sVisit_le (show s < W.numVerts from by omega) hcon
    omega
  have htb : W.tauIdx (j + 1) ≤ W.sVisit O := by
    by_contra hlt
    push_neg at hlt
    rcases Nat.lt_or_ge (W.sVisit O) (W.tauIdx j) with hlt2 | hge2
    · exact hfresh _ hlt2 (hOL _ ht2)
    · have hO2 : rotClass (W.vert (W.sVisit O)) =
          rotClass (rideAnchor n (W.xEntry j) (n - 2)) := by
        rw [← hOdef]
        exact ht2
      obtain ⟨k, hk, hkw⟩ := exists_ride_of_rotClass hn2 hx hO2
      exact hmiss (W.sVisit O) hge2 hlt k hk hkw
  rcases anchored_missed_orbit W hW (W.Efe j) O hOL (Efe_entered W j (by omega))
      (W.sVisit O) ht1 ht2 htmin (W.tauIdx (j + 1)) (W.isFirstEntry_tauIdx hj1) htb
      ⟨W.tauIdx j, hab, rfl⟩ with ⟨O', hO'D, hO'Ω⟩ | hcr
  · left
    exact ⟨(O', W.Efe j), hO'D, hO'Ω.2, Or.inl rfl,
      fun hcon => absurd hcon (Efe_injective W j (j + 1) (by omega) hj1 (by omega))⟩
  · right
    exact hcr
theorem endpoint_or_cross {n : ℕ} (W : Walk n) (hW : W.Covering) (j : ℕ)
    (hj : j ∈ W.A0Set) :
    (W.chargeSet j).Nonempty ∨ ∃ i ∈ W.Pset, W.vert (i + 1) ∈ V n (W.Efe j) := by
  by_cases hw : wt n (W.vert (W.tauIdx (j + 1) - 1)) (W.vert (W.tauIdx (j + 1))) = 2
  · exact Or.inl (immediate_charge W hW j hj (Or.inl hw))
  by_cases hfresh : W.FreshWindow j
  case neg => exact Or.inl (immediate_charge W hW j hj (Or.inr (Or.inl hfresh)))
  by_cases hsf : W.SwitchFree j
  case neg =>
    exact Or.inl (immediate_charge W hW j hj (Or.inr (Or.inr (not_forall_not.mp hsf))))
  have hnl := no_long_nondoor W hW j hj hfresh hsf hw
  rcases Nat.lt_or_ge (W.tauIdx (j + 1) - W.tauIdx j) (n * (n - 1)) with hshort | hge
  · exact short_residual_dispatch W hW j hj hfresh hsf hshort hw
  · have hfull : W.FullWindow j := le_antisymm hnl hge
    exact Or.inl (full_residual_charge W hW j hj hfresh hsf hfull hj.1.2 hw)
theorem uncharged_le {n : ℕ} (W : Walk n) (hW : W.Covering) :
    W.Bset.ncard ≤ n * W.Pset.ncard := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  ·
    have hBempty : W.Bset = ∅ := by
      ext j
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hj
      have hbr : W.IsBreak j := hj.1.1
      have hall : ∀ s, s < W.numVerts → W.activeLoop s = W.activeLoop 0 := by
        intro s
        induction s with
        | zero => intro _; rfl
        | succ s ih =>
          intro hs
          show (if 2 ≤ wt 0 (W.vert s) (W.vert (s + 1)) then genLoop (W.vert (s + 1))
            else W.activeLoop s) = _
          rw [wt_eq_zero_of_n_zero, if_neg (by omega)]
          exact ih (by omega)
      have hFE : ∀ t, W.IsFirstEntryTime t → t = 0 := by
        intro t htFE
        by_contra ht0
        exact htFE.2 0 (by omega) (hall t htFE.1).symm
      have hone : W.numFE ≤ 1 := by
        have hsub : Set.ofPred W.IsFirstEntryTime ⊆ {0} := fun t ht => hFE t ht
        calc W.numFE ≤ ({0} : Set ℕ).ncard :=
              Set.ncard_le_ncard hsub (Set.finite_singleton 0)
          _ = 1 := Set.ncard_singleton 0
      have := hbr.1
      omega
    rw [hBempty]
    simp
  ·
    have hchoice : ∀ j ∈ W.Bset, ∃ i, i ∈ W.Pset ∧ W.vert (i + 1) ∈ V n (W.Efe j) := by
      intro j hj
      have hjA0 : j ∈ W.A0Set := hj.1
      have hnc : ¬ W.Charged j := fun hc => hj.2 ⟨hjA0, hc⟩
      rcases endpoint_or_cross W hW j hjA0 with hch | hcr
      · exact absurd hch hnc
      · obtain ⟨i, hi, hmem⟩ := hcr
        exact ⟨i, hi, hmem⟩
    set iOf : ℕ → ℕ :=
      fun j => sInf {i | i ∈ W.Pset ∧ W.vert (i + 1) ∈ V n (W.Efe j)} with hiOf
    have hiOfspec : ∀ j ∈ W.Bset,
        iOf j ∈ W.Pset ∧ W.vert (iOf j + 1) ∈ V n (W.Efe j) := by
      intro j hj
      obtain ⟨i, hi⟩ := hchoice j hj
      exact Nat.sInf_mem
        (⟨i, hi⟩ : {i | i ∈ W.Pset ∧ W.vert (i + 1) ∈ V n (W.Efe j)}.Nonempty)
    have hPfin : W.Pset.Finite := (Set.finite_Iio W.numVerts).subset (fun i hi => by
      have := hi.1
      simp only [Set.mem_Iio]
      omega)
    have hBfin : W.Bset.Finite := W.breakSet_finite.subset (fun j hj => hj.1.1)
    have hmaps : ∀ j ∈ hBfin.toFinset, iOf j ∈ hPfin.toFinset := by
      intro j hj
      exact hPfin.mem_toFinset.mpr (hiOfspec j (hBfin.mem_toFinset.mp hj)).1
    have hcount := Finset.card_eq_sum_card_fiberwise (f := iOf) (s := hBfin.toFinset)
      (t := hPfin.toFinset) hmaps
    have hfib : ∀ i ∈ hPfin.toFinset,
        (hBfin.toFinset.filter (fun j => iOf j = i)).card ≤ n := by
      intro i _
      have hmapsE : ∀ j ∈ hBfin.toFinset.filter (fun j => iOf j = i),
          (W.Efe j).1 ∈ Finset.Icc 1 n := by
        intro j hj
        rw [Finset.mem_filter] at hj
        have hjB := hBfin.mem_toFinset.mp hj.1
        have hjFE : j < W.numFE := by
          have := hjB.1.1.1
          omega
        exact (W.isMarkedLoop_of_entered hn (Efe_entered W j hjFE)).1
      have hinjE : Set.InjOn (fun j => (W.Efe j).1)
          ↑(hBfin.toFinset.filter (fun j => iOf j = i)) := by
        intro j hj j' hj' heq
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hj hj'
        have hjB := hBfin.mem_toFinset.mp hj.1
        have hj'B := hBfin.mem_toFinset.mp hj'.1
        have hjFE : j < W.numFE := by
          have := hjB.1.1.1
          omega
        have hj'FE : j' < W.numFE := by
          have := hj'B.1.1.1
          omega
        have heq' : (W.Efe j).1 = (W.Efe j').1 := heq
        have hV := (hiOfspec j hjB).2
        have hV' := (hiOfspec j' hj'B).2
        rw [hj.2] at hV
        rw [hj'.2] at hV'
        have hloopeq : W.Efe j = W.Efe j' := by
          refine Prod.ext heq' ?_
          rw [← hV.2, ← hV'.2, heq']
        by_contra hne
        exact Efe_injective W j j' hjFE hj'FE hne hloopeq
      have hle := Finset.card_le_card_of_injOn (f := fun j => (W.Efe j).1)
        hmapsE hinjE
      rw [Nat.card_Icc] at hle
      omega
    have hfinal : hBfin.toFinset.card ≤ hPfin.toFinset.card * n := by
      rw [hcount]
      calc ∑ i ∈ hPfin.toFinset, (hBfin.toFinset.filter (fun j => iOf j = i)).card
          ≤ ∑ _i ∈ hPfin.toFinset, n := Finset.sum_le_sum hfib
        _ = hPfin.toFinset.card * n := by rw [Finset.sum_const, smul_eq_mul]
    rw [Set.ncard_eq_toFinset_card _ hBfin, Set.ncard_eq_toFinset_card _ hPfin,
      Nat.mul_comm]
    exact hfinal
theorem slot_fiber_le_two {n : ℕ} (W : Walk n) (hW : W.Covering)
    (s : RotClass × MarkedLoop) (hs : W.IncidentSlot s) :
    (W.Gfiber s).ncard ≤ 2 := by
  classical
  have hfin := W.gfiber_finite s
  have hsplit : W.Gfiber s ⊆
      {j ∈ W.Gfiber s | W.LeftCharge j} ∪ {j ∈ W.Gfiber s | W.RightCharge j} := by
    intro j hj
    rcases (W.charge_mem hj.1.2).2.2.1 with h | h
    · exact Or.inl ⟨hj, h⟩
    · exact Or.inr ⟨hj, h⟩
  have hL1 : {j ∈ W.Gfiber s | W.LeftCharge j}.ncard ≤ 1 := by
    rw [Set.ncard_le_one (hfin.subset (Set.sep_subset _ _))]
    rintro a ⟨⟨haG, has⟩, haL⟩ b ⟨⟨hbG, hbs⟩, hbL⟩
    by_contra hne
    have h1 : W.Efe a = W.Efe b := by
      rw [← haL, ← hbL, has, hbs]
    exact Efe_injective W a b (by have := haG.1.1.1; omega)
      (by have := hbG.1.1.1; omega) hne h1
  have hR1 : {j ∈ W.Gfiber s | W.RightCharge j}.ncard ≤ 1 := by
    rw [Set.ncard_le_one (hfin.subset (Set.sep_subset _ _))]
    rintro a ⟨⟨haG, has⟩, haR⟩ b ⟨⟨hbG, hbs⟩, hbR⟩
    by_contra hne
    have h1 : W.Efe (a + 1) = W.Efe (b + 1) := by
      rw [← haR, ← hbR, has, hbs]
    have := Efe_injective W (a + 1) (b + 1) haG.1.1.1 hbG.1.1.1 (by omega) h1
    exact this
  calc (W.Gfiber s).ncard
      ≤ ({j ∈ W.Gfiber s | W.LeftCharge j} ∪
          {j ∈ W.Gfiber s | W.RightCharge j}).ncard :=
        Set.ncard_le_ncard hsplit
          ((hfin.subset (Set.sep_subset _ _)).union (hfin.subset (Set.sep_subset _ _)))
    _ ≤ {j ∈ W.Gfiber s | W.LeftCharge j}.ncard +
          {j ∈ W.Gfiber s | W.RightCharge j}.ncard := Set.ncard_union_le _ _
    _ ≤ 2 := by omega
theorem slot_fiber_initial {n : ℕ} (W : Walk n) (hW : W.Covering)
    (s : RotClass × MarkedLoop) (hs : W.IncidentSlot s)
    (hinit : s.2 = W.Fowner s.1) :
    (W.Gfiber s).ncard ≤ 1 := by
  classical
  have hfin := W.gfiber_finite s
  have hleft : ∀ a ∈ W.Gfiber s, W.LeftCharge a := by
    rintro a ⟨haG, has⟩
    rcases (W.charge_mem haG.2).2.2.1 with h | h
    · exact h
    · exfalso
      exact (W.charge_mem haG.2).2.2.2 h (by rw [has]; exact hinit)
  rw [Set.ncard_le_one hfin]
  intro a ha b hb
  by_contra hne
  have h1 : W.Efe a = W.Efe b := by
    rw [← hleft a ha, ← hleft b hb, ha.2, hb.2]
  exact Efe_injective W a b (by have := ha.1.1.1.1; omega)
    (by have := hb.1.1.1.1; omega) hne h1
theorem slot_fiber_two_leftright {n : ℕ} (W : Walk n) (hW : W.Covering)
    (s : RotClass × MarkedLoop) (hs : W.IncidentSlot s)
    (h2 : (W.Gfiber s).ncard = 2) :
    ∃ j k, j ≠ k ∧ W.Gfiber s = {j, k} ∧ W.LeftCharge j ∧ W.RightCharge k := by
  obtain ⟨j, k, hjk, hset⟩ := Set.ncard_eq_two.mp h2
  have hjmem : j ∈ W.Gfiber s := by rw [hset]; exact Set.mem_insert _ _
  have hkmem : k ∈ W.Gfiber s := by
    rw [hset]; exact Set.mem_insert_iff.mpr (Or.inr rfl)
  have hjbound := W.gfiber_lt_numFE hjmem
  have hkbound := W.gfiber_lt_numFE hkmem
  rcases (W.charge_mem hjmem.1.2).2.2.1 with hjL | hjR <;>
    rcases (W.charge_mem hkmem.1.2).2.2.1 with hkL | hkR
  · exfalso
    have h1 : W.Efe j = W.Efe k := by
      rw [← hjL, ← hkL, hjmem.2, hkmem.2]
    exact Efe_injective W j k (by omega) (by omega) hjk h1
  · exact ⟨j, k, hjk, hset, hjL, hkR⟩
  · exact ⟨k, j, hjk.symm, by rw [hset, Set.pair_comm], hkL, hjR⟩
  · exfalso
    have h1 : W.Efe (j + 1) = W.Efe (k + 1) := by
      rw [← hjR, ← hkR, hjmem.2, hkmem.2]
    have := Efe_injective W (j + 1) (k + 1) hjbound hkbound (by omega) h1
    exact this
theorem Cstat_le_q {n : ℕ} (W : Walk n) (hW : W.Covering) :
    W.Cstat ≤ W.qStat := by
  classical
  set DF := W.dset_finite.toFinset with hDF
  set f : RotClass → Set (RotClass × MarkedLoop) :=
    fun O => (fun L => (O, L)) '' (W.OmegaSet O \ {W.Fowner O}) with hf
  have hfin : ∀ O ∈ DF, (f O).Finite :=
    fun O _ => (((W.omega_finite O).diff)).image _
  have hcov : {s | W.IncidentSlot s ∧ s.2 ≠ W.Fowner s.1 ∧ (W.Gfiber s).ncard = 2} ⊆
      ⋃ O ∈ DF, f O := by
    rintro ⟨O, L⟩ ⟨⟨hD, hent, hinc⟩, hne, -⟩
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨O, W.dset_finite.mem_toFinset.mpr hD,
      ⟨L, ⟨⟨hent, hinc⟩, fun h => hne h⟩, rfl⟩⟩
  have hbound := ncard_le_sum_of_cover DF f hcov hfin
  have hterm : ∀ O ∈ DF, (f O).ncard = W.mu O - 1 := by
    intro O hO
    have hD : O ∈ W.Dset := W.dset_finite.mem_toFinset.mp hO
    have hOperm := W.dset_subset_permClasses hD
    have hF : W.Fowner O ∈ W.OmegaSet O := fowner_mem_Omega W hW O hOperm
    rw [hf]
    rw [Set.InjOn.ncard_image (fun L _ L' _ h => congrArg Prod.snd h),
      Set.ncard_sdiff_singleton_of_mem hF]
    rfl
  calc W.Cstat ≤ ∑ O ∈ DF, (f O).ncard := hbound
    _ = ∑ O ∈ DF, (W.mu O - 1) := Finset.sum_congr rfl hterm
    _ = W.qStat := W.qStat_eq_sum.symm
theorem refined_break_count {n : ℕ} (W : Walk n) (hW : W.Covering) :
    W.A0Set.ncard ≤ W.qStat + W.Dset.ncard + W.Cstat + n * W.Pset.ncard := by
  classical
  have hGsub : W.Gset ⊆ W.A0Set := fun j hj => hj.1
  have hA0fin : W.A0Set.Finite := W.breakSet_finite.subset (fun j hj => hj.1)
  have hGfin : W.Gset.Finite := hA0fin.subset hGsub
  have hsplit : W.A0Set.ncard ≤ W.Gset.ncard + W.Bset.ncard := by
    have hunion : W.A0Set = W.Gset ∪ W.Bset := by
      rw [Walk.Bset, Set.union_diff_cancel hGsub]
    rw [hunion]
    exact Set.ncard_union_le _ _
  have hB := uncharged_le W hW
  suffices hG : W.Gset.ncard ≤ W.qStat + W.Dset.ncard + W.Cstat by omega
  have husedfin : (W.charge '' W.Gset).Finite := hGfin.image _
  have hchspec : ∀ j ∈ W.Gset, W.charge j ∈ W.chargeSet j := fun j hj => W.charge_mem hj.2
  have hIncSlot : ∀ j ∈ W.Gset, W.IncidentSlot (W.charge j) := by
    intro j hj
    obtain ⟨hD, hinc, hor, -⟩ := hchspec j hj
    have hjb : j + 1 < W.numFE := hj.1.1.1
    refine ⟨hD, ?_, hinc⟩
    rcases hor with h | h
    · rw [h]
      exact Efe_entered W j (by omega)
    · rw [h]
      exact Efe_entered W (j + 1) hjb
  have hmaps : ∀ j ∈ hGfin.toFinset, W.charge j ∈ husedfin.toFinset := by
    intro j hj
    exact husedfin.mem_toFinset.mpr ⟨j, hGfin.mem_toFinset.mp hj, rfl⟩
  have hcount := Finset.card_eq_sum_card_fiberwise (f := W.charge)
    (s := hGfin.toFinset) (t := husedfin.toFinset) hmaps
  have hfibeq : ∀ s, (hGfin.toFinset.filter (fun j => W.charge j = s)).card =
      (W.Gfiber s).ncard := by
    intro s
    have hseteq : (↑(hGfin.toFinset.filter (fun j => W.charge j = s)) : Set ℕ) =
        W.Gfiber s := by
      ext j
      simp only [Finset.coe_filter, Set.mem_setOf_eq, hGfin.mem_toFinset]
      exact Iff.rfl
    rw [← hseteq, Set.ncard_coe_finset]
  have hperslot : ∀ s ∈ husedfin.toFinset, (W.Gfiber s).ncard ≤
      1 + (if s.2 ≠ W.Fowner s.1 ∧ (W.Gfiber s).ncard = 2 then 1 else 0) := by
    intro s hs
    obtain ⟨j, hjG, rfl⟩ := husedfin.mem_toFinset.mp hs
    have hslot := hIncSlot j hjG
    by_cases hinit : (W.charge j).2 = W.Fowner (W.charge j).1
    · have h1 := slot_fiber_initial W hW _ hslot hinit
      have : ¬ ((W.charge j).2 ≠ W.Fowner (W.charge j).1 ∧
          (W.Gfiber (W.charge j)).ncard = 2) := fun h => h.1 hinit
      rw [if_neg this]
      omega
    · have h2 := slot_fiber_le_two W hW _ hslot
      by_cases h2eq : (W.Gfiber (W.charge j)).ncard = 2
      · rw [if_pos ⟨hinit, h2eq⟩]
        omega
      · rw [if_neg (fun h => h2eq h.2)]
        omega
  have hsum1 : ∑ s ∈ husedfin.toFinset,
      (1 + (if s.2 ≠ W.Fowner s.1 ∧ (W.Gfiber s).ncard = 2 then 1 else 0)) =
      husedfin.toFinset.card +
        (husedfin.toFinset.filter
          (fun s => s.2 ≠ W.Fowner s.1 ∧ (W.Gfiber s).ncard = 2)).card := by
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.card_eq_sum_ones]
    · rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
  have hU2C : (husedfin.toFinset.filter
      (fun s => s.2 ≠ W.Fowner s.1 ∧ (W.Gfiber s).ncard = 2)).card ≤ W.Cstat := by
    have hsub : (↑(husedfin.toFinset.filter
        (fun s => s.2 ≠ W.Fowner s.1 ∧ (W.Gfiber s).ncard = 2)) :
          Set (RotClass × MarkedLoop)) ⊆
        {s | W.IncidentSlot s ∧ s.2 ≠ W.Fowner s.1 ∧ (W.Gfiber s).ncard = 2} := by
      intro s hs
      simp only [Finset.coe_filter, Set.mem_setOf_eq, husedfin.mem_toFinset] at hs
      obtain ⟨⟨j, hjG, rfl⟩, hrest⟩ := hs
      exact ⟨hIncSlot j hjG, hrest⟩
    have hCfin : {s | W.IncidentSlot s ∧ s.2 ≠ W.Fowner s.1 ∧
        (W.Gfiber s).ncard = 2}.Finite := by
      refine husedfin.subset ?_
      rintro s ⟨-, -, h2⟩
      have hne : (W.Gfiber s).Nonempty :=
        (Set.ncard_pos (W.gfiber_finite s)).mp (by omega)
      obtain ⟨j, hjfib⟩ := hne
      exact ⟨j, hjfib.1, hjfib.2⟩
    calc (husedfin.toFinset.filter
        (fun s => s.2 ≠ W.Fowner s.1 ∧ (W.Gfiber s).ncard = 2)).card
        = (↑(husedfin.toFinset.filter
            (fun s => s.2 ≠ W.Fowner s.1 ∧ (W.Gfiber s).ncard = 2)) :
              Set (RotClass × MarkedLoop)).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ W.Cstat := Set.ncard_le_ncard hsub hCfin
  have hused_le : husedfin.toFinset.card ≤ W.qStat + W.Dset.ncard := by
    have hmaps2 : ∀ s ∈ husedfin.toFinset, Prod.fst s ∈ W.dset_finite.toFinset := by
      intro s hs
      obtain ⟨j, hjG, rfl⟩ := husedfin.mem_toFinset.mp hs
      exact W.dset_finite.mem_toFinset.mpr (hchspec j hjG).1
    rw [Finset.card_eq_sum_card_fiberwise hmaps2]
    have hfibO : ∀ O ∈ W.dset_finite.toFinset,
        (husedfin.toFinset.filter (fun s => s.1 = O)).card ≤ W.mu O := by
      intro O hO
      have hmapsE : ∀ s ∈ husedfin.toFinset.filter (fun s => s.1 = O),
          Prod.snd s ∈ (W.omega_finite O).toFinset := by
        intro s hs
        rw [Finset.mem_filter] at hs
        obtain ⟨j, hjG, hcj⟩ := husedfin.mem_toFinset.mp hs.1
        have hslot := hIncSlot j hjG
        rw [hcj] at hslot
        refine (W.omega_finite O).mem_toFinset.mpr ?_
        rw [← hs.2]
        exact ⟨hslot.2.1, hslot.2.2⟩
      have hinjE : Set.InjOn (Prod.snd : RotClass × MarkedLoop → MarkedLoop)
          ↑(husedfin.toFinset.filter (fun s => s.1 = O)) := by
        intro s hs s' hs' heq
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hs hs'
        exact Prod.ext (hs.2.trans hs'.2.symm) heq
      have hle := Finset.card_le_card_of_injOn
        (f := (Prod.snd : RotClass × MarkedLoop → MarkedLoop)) hmapsE hinjE
      rwa [← Set.ncard_eq_toFinset_card _ (W.omega_finite O)] at hle
    calc ∑ O ∈ W.dset_finite.toFinset,
          (husedfin.toFinset.filter (fun s => s.1 = O)).card
        ≤ ∑ O ∈ W.dset_finite.toFinset, W.mu O := Finset.sum_le_sum hfibO
      _ = ∑ O ∈ W.dset_finite.toFinset, ((W.mu O - 1) + 1) := by
          refine Finset.sum_congr rfl (fun O hO => ?_)
          have h2 : 2 ≤ W.mu O := W.dset_finite.mem_toFinset.mp hO
          omega
      _ = W.qStat + W.Dset.ncard := by
          rw [Finset.sum_add_distrib, ← W.qStat_eq_sum, Finset.sum_const, smul_eq_mul,
            Nat.mul_one, Set.ncard_eq_toFinset_card _ W.dset_finite]
  calc W.Gset.ncard = hGfin.toFinset.card := Set.ncard_eq_toFinset_card _ hGfin
    _ = ∑ s ∈ husedfin.toFinset,
        (hGfin.toFinset.filter (fun j => W.charge j = s)).card := hcount
    _ = ∑ s ∈ husedfin.toFinset, (W.Gfiber s).ncard :=
        Finset.sum_congr rfl (fun s _ => hfibeq s)
    _ ≤ ∑ s ∈ husedfin.toFinset,
        (1 + (if s.2 ≠ W.Fowner s.1 ∧ (W.Gfiber s).ncard = 2 then 1 else 0)) :=
        Finset.sum_le_sum hperslot
    _ ≤ W.qStat + W.Dset.ncard + W.Cstat := by
        rw [hsum1]
        omega
theorem short_block_credit {n : ℕ} (W : Walk n) (hW : W.Covering) (hn : 3 ≤ n) :
    W.vStat + W.Cstat * (n - 3) ≤ (W.breakSet.ncard + 1) * (n - 2) := by
  classical
  have hslotdata : ∀ s : RotClass × MarkedLoop, ∃ j,
      (W.IncidentSlot s ∧ s.2 ≠ W.Fowner s.1 ∧ (W.Gfiber s).ncard = 2) →
        j ∈ W.Gfiber s ∧ W.IsBreak j ∧ W.IsBreak (j - 1) ∧ 1 ≤ j := by
    intro s
    by_cases hs : W.IncidentSlot s ∧ s.2 ≠ W.Fowner s.1 ∧ (W.Gfiber s).ncard = 2
    · obtain ⟨hslot, hnoninit, h2⟩ := hs
      obtain ⟨j, k, hjk, hset, hL, hR⟩ := slot_fiber_two_leftright W hW s hslot h2
      have hjmem : j ∈ W.Gfiber s := by
        rw [hset]
        exact Set.mem_insert _ _
      have hkmem : k ∈ W.Gfiber s := by
        rw [hset]
        exact Set.mem_insert_iff.mpr (Or.inr rfl)
      have hjb : j + 1 < W.numFE := W.gfiber_lt_numFE hjmem
      have hkb : k + 1 < W.numFE := W.gfiber_lt_numFE hkmem
      have hEfe : W.Efe j = W.Efe (k + 1) := by
        have h1 : s.2 = W.Efe j := by
          rw [← hjmem.2]
          exact hL
        have h2' : s.2 = W.Efe (k + 1) := by
          rw [← hkmem.2]
          exact hR
        rw [← h1, h2']
      have hjk1 : j = k + 1 := by
        by_contra hne
        exact Efe_injective W j (k + 1) (by omega) hkb hne hEfe
      refine ⟨j, fun _ => ⟨hjmem, hjmem.1.1.1, ?_, by omega⟩⟩
      have hkbr : W.IsBreak k := hkmem.1.1.1
      rw [hjk1]
      exact hkbr
    · exact ⟨0, fun h => absurd h hs⟩
  choose φ hφ using hslotdata
  set CS : Set (RotClass × MarkedLoop) :=
    {s | W.IncidentSlot s ∧ s.2 ≠ W.Fowner s.1 ∧ (W.Gfiber s).ncard = 2} with hCS
  have hA0fin : W.A0Set.Finite := W.breakSet_finite.subset (fun j hj => hj.1)
  have hGfin : W.Gset.Finite := hA0fin.subset (fun j hj => hj.1)
  have hCSfin : CS.Finite := by
    refine (hGfin.image W.charge).subset ?_
    rintro s ⟨-, -, h2⟩
    have hne : (W.Gfiber s).Nonempty :=
      (Set.ncard_pos (W.gfiber_finite s)).mp (by omega)
    obtain ⟨j, hjfib⟩ := hne
    exact ⟨j, hjfib.1, hjfib.2⟩
  set SBF : Finset ℕ := hCSfin.toFinset.image φ with hSBF
  have hSBbr : ∀ b ∈ SBF, W.IsBreak b ∧ (b = 0 ∨ W.IsBreak (b - 1)) := by
    intro b hb
    rw [hSBF, Finset.mem_image] at hb
    obtain ⟨s, hs, rfl⟩ := hb
    have hsCS := hCSfin.mem_toFinset.mp hs
    obtain ⟨-, hbr, hbr', -⟩ := hφ s hsCS
    exact ⟨hbr, Or.inr hbr'⟩
  have hCle : W.Cstat ≤ SBF.card := by
    have hinj : Set.InjOn φ ↑hCSfin.toFinset := by
      intro s hs s' hs' heq
      have hsCS := hCSfin.mem_toFinset.mp (Finset.mem_coe.mp hs)
      have hs'CS := hCSfin.mem_toFinset.mp (Finset.mem_coe.mp hs')
      have h1 := (hφ s hsCS).1
      have h2 := (hφ s' hs'CS).1
      rw [heq] at h1
      exact h1.2.symm.trans h2.2
    have h1 : W.Cstat = hCSfin.toFinset.card := by
      show CS.ncard = _
      exact Set.ncard_eq_toFinset_card _ hCSfin
    rw [h1, hSBF, Finset.card_image_of_injOn hinj]
  have hrun : ∀ i, i < W.numFE → i - W.blockStart i ≤ n - 3 := by
    intro i hi
    have hb := (W.blockStart_spec i).1
    have hcanon := canonical_run_le W hW hn (W.blockStart i) i hb hi ?_
    · omega
    · intro j hj1 hj2
      have hnb := W.blockStart_no_break hj1 hj2
      by_contra hne
      exact hnb ⟨by omega, hne⟩
  have h := W.numFE_add_le (n - 3) hrun SBF hSBbr
  have he : n - 3 + 1 = n - 2 := by omega
  rw [he] at h
  have hmul : W.Cstat * (n - 3) ≤ SBF.card * (n - 3) :=
    Nat.mul_le_mul_right _ hCle
  rw [← numFE_eq_vStat]
  omega
theorem twoparam (n : ℕ) (hn : 5 ≤ n) (e ℓ : ℕ)
    (h12 : (2 * ℓ * (n - 1) + (n + 1) * e + 1) * (n - 2) + ℓ * (n - 1) <
      (n - 2).factorial + ℓ) :
    ¬ ∃ W : Walk n, W.Covering ∧ W.eStat = e ∧
      W.vStat = (n - 2).factorial + ℓ := by
  rintro ⟨W, hcov, he, hv⟩
  have h6a := incidence_count_6a W hcov (by omega) ℓ hv
  have h6b := incidence_count_6b W hcov (by omega) ℓ hv
  have h4 : W.Pset.ncard ≤ e := by
    have h := W.pset_ncard_le_eStat (by omega)
    rw [he] at h
    exact_mod_cast h
  have h5 := break_card_le W hcov
  have h9 := Cstat_le_q W hcov
  have h10 := refined_break_count W hcov
  have h11 := short_block_credit W hcov (by omega)
  have hnp : n * W.Pset.ncard ≤ n * e := Nat.mul_le_mul_left n h4
  have ha : W.breakSet.ncard ≤ 2 * (ℓ * (n - 1)) + W.Cstat + (n * e + e) := by
    have hq : W.qStat = ℓ * (n - 1) := h6a
    generalize hNP : n * W.Pset.ncard = NP at h10 hnp
    generalize hNE : n * e = NE at hnp ⊢
    generalize hL1 : ℓ * (n - 1) = L1 at h6b hq ⊢
    omega
  have ha1 : (W.breakSet.ncard + 1) * (n - 2) ≤
      (2 * (ℓ * (n - 1)) + W.Cstat + (n * e + e) + 1) * (n - 2) :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right ha 1)
  have hexp : (2 * (ℓ * (n - 1)) + W.Cstat + (n * e + e) + 1) * (n - 2)
      = (2 * ℓ * (n - 1) + (n + 1) * e + 1) * (n - 2) + W.Cstat * (n - 2) := by ring
  have hsplit : W.Cstat * (n - 2) = W.Cstat * (n - 3) + W.Cstat := by
    have h2 : n - 2 = (n - 3) + 1 := by omega
    rw [h2]; ring
  have hCq : W.Cstat ≤ ℓ * (n - 1) := h9.trans (le_of_eq h6a)
  rw [hv] at h11
  rw [hexp, hsplit] at ha1
  generalize hY : (2 * ℓ * (n - 1) + (n + 1) * e + 1) * (n - 2) = Y at ha1 h12
  generalize hL1 : ℓ * (n - 1) = L1 at hCq h12
  generalize hCn : W.Cstat * (n - 3) = Cn at h11 ha1
  generalize hAn : (W.breakSet.ncard + 1) * (n - 2) = An at h11 ha1
  omega
theorem corner_reduction (n : ℕ) (hn : 5 ≤ n) (k e ℓ : ℕ)
    (h13 : (2 * k * (n - 1) + 1) * (n - 2) + k * (n - 1) < (n - 2).factorial + k)
    (hel : e + ℓ ≤ k) :
    (2 * ℓ * (n - 1) + (n + 1) * e + 1) * (n - 2) + ℓ * (n - 1) <
      (n - 2).factorial + ℓ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 5 + m := ⟨n - 5, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, k = e + ℓ + d := ⟨k - (e + ℓ), by omega⟩
  have e1 : 5 + m - 1 = m + 4 := by omega
  have e2 : 5 + m - 2 = m + 3 := by omega
  rw [e1, e2] at h13 ⊢
  have e3 : 5 + m + 1 = m + 6 := by omega
  rw [e3]
  have key : (2 * ℓ * (m + 4) + (m + 6) * e + 1) * (m + 3) + ℓ * (m + 4) + (e + ℓ + d)
      + (m + 3) * (e * (m + 3) + d * (2 * (m + 3) + 3))
      = ((2 * (e + ℓ + d) * (m + 4) + 1) * (m + 3) + (e + ℓ + d) * (m + 4)) + ℓ := by
    ring
  generalize hQ : (2 * ℓ * (m + 4) + (m + 6) * e + 1) * (m + 3) + ℓ * (m + 4) = Q
    at key ⊢
  generalize hP : (2 * (e + ℓ + d) * (m + 4) + 1) * (m + 3) + (e + ℓ + d) * (m + 4) = P
    at key h13
  generalize hZ : (m + 3) * (e * (m + 3) + d * (2 * (m + 3) + 3)) = Z at key
  generalize hF : (m + 3).factorial = F at h13 ⊢
  omega
theorem criterion (n : ℕ) (hn : 5 ≤ n) (k : ℕ)
    (hk : (2 * k * (n - 1) + 1) * (n - 2) + k * (n - 1) < (n - 2).factorial + k) :
    HPV n + k + 1 ≤ Lam n := by
  by_contra hcon
  push_neg at hcon
  have hne : {m | ∃ W : Walk n, W.Covering ∧ W.len = m}.Nonempty := by
    obtain ⟨W, hW⟩ := covering_walk_exists n
    exact ⟨W.len, W, hW, rfl⟩
  obtain ⟨W, hWcov, hWlen⟩ := Nat.sInf_mem hne
  have hlen : W.len ≤ HPV n + k := by
    change W.len = Lam n at hWlen
    omega
  have hid := excess_identity W hWcov
  have hre := eStat_nonneg (by omega) W hWcov
  have hrr := rStat_nonneg W hWcov
  have hrl := ellStat_nonneg W hWcov
  have he0 : W.eStat = (W.eStat.toNat : ℤ) := (Int.toNat_of_nonneg hre).symm
  have hl0 : W.ellStat = (W.ellStat.toNat : ℤ) := (Int.toNat_of_nonneg hrl).symm
  have hsum : W.eStat.toNat + W.ellStat.toNat ≤ k := by
    have hcast : (W.len : ℤ) ≤ (HPV n : ℤ) + (k : ℤ) := by exact_mod_cast hlen
    rw [hid] at hcast
    omega
  have hv : W.vStat = (n - 2).factorial + W.ellStat.toNat := by
    have hdef : W.ellStat = (W.vStat : ℤ) - ((n - 2).factorial : ℤ) := rfl
    have hvge := covering_loops_lower W hWcov
    omega
  have h12 := corner_reduction n hn k W.eStat.toNat W.ellStat.toNat hk hsum
  exact twoparam n hn W.eStat.toNat W.ellStat.toNat h12 ⟨W, hWcov, he0, hv⟩
theorem pointvalues :
    HPV 5 + 1 ≤ Lam 5 ∧ HPV 6 + 1 ≤ Lam 6 ∧ HPV 7 + 2 ≤ Lam 7 ∧
    HPV 8 + 8 ≤ Lam 8 ∧ HPV 9 + 43 ≤ Lam 9 ∧ HPV 10 + 266 ≤ Lam 10 ∧
    HPV 11 + 1920 ≤ Lam 11 :=
  ⟨criterion 5 (by norm_num) 0 (by decide), criterion 6 (by norm_num) 0 (by decide),
    criterion 7 (by norm_num) 1 (by decide), criterion 8 (by norm_num) 7 (by decide),
    criterion 9 (by norm_num) 42 (by decide), criterion 10 (by norm_num) 265 (by decide),
    criterion 11 (by norm_num) 1919 (by decide)⟩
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
theorem Bounds.superperm_5 : Bounds.superperm_5.Statement := by
  intro s cover
  have b := Coeff2.pointvalues.1.trans ((Coeff2.lam_le_S 5).trans (RegistrySuper.minLe s cover))
  exact (show 153 = Coeff2.HPV 5 + 1 from by decide) ▸ b
