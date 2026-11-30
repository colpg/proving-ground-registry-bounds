import Bounds.Statements
import Mathlib.Data.Finset.Sort
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open LeapsInBounds.Golomb
namespace RulerCertificate
private def marks (p : Nat → Nat) : Nat → List Nat
  | 0 => []
  | i+1 => p i :: marks p i
private def used (p : Nat → Nat) : Nat → List Nat
  | 0 => []
  | i+1 => (marks p i).map (p i - ·) ++ used p i
private theorem earlier (p : Nat → Nat) (i z : Nat) (h : z ∈ marks p i) :
    ∃ j < i, z=p j := by
  induction i with
  | zero => simp [marks] at h
  | succ i ih =>
    simp only [marks,List.mem_cons] at h
    rcases h with e | h
    · exact ⟨i,by omega,e⟩
    · obtain ⟨j,hj,eq⟩ := ih h
      exact ⟨j,by omega,eq⟩
private theorem earlierDiff (p : Nat → Nat) (i z : Nat) (h : z ∈ used p i) :
    ∃ a b, a < b ∧ b < i ∧ z=p b-p a := by
  induction i with
  | zero => simp [used] at h
  | succ i ih =>
    simp only [used,List.mem_append,List.mem_map] at h
    rcases h with ⟨v,hv,rfl⟩ | h
    · obtain ⟨a,ha,rfl⟩ := earlier p i v hv
      exact ⟨a,i,ha,by omega,rfl⟩
    · obtain ⟨a,b,ha,hb,eq⟩ := ih h
      exact ⟨a,b,ha,by omega,eq⟩

private def existsRuler (limit : Nat) : Nat → Nat → List Nat → List Nat → Bool
  | 0, _, _, _ => true
  | k+1, last, ms, ds => (List.range (limit-last-k-1)).any fun j =>
    let x := last+1+j
    let dif := ms.map (x-·)
    dif.all (fun v => !(ds.contains v)) && existsRuler limit k x (x::ms) (dif++ds)

private theorem witness (N limit : Nat) (p : Nat → Nat)
    (lt : ∀ j < N, ∀ i < j, p i < p j)
    (lastFits : ∀ i < N, p i+(N-1-i) < limit)
    (unique : ∀ a b c d, a < b → b < N → c < d → d < N →
      p b - p a = p d - p c → b=d)
    (k i : Nat) (length : i+k=N) (hi : 0 < i) :
    existsRuler limit k (p (i-1)) (marks p i) (used p i) = true := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have gt := lt i (by omega) (i-1) (by omega)
    have room := lastFits i (by omega)
    have eq : p (i-1)+1+(p i-p (i-1)-1)=p i := by omega
    simp only [existsRuler,List.any_eq_true,List.mem_range]
    refine ⟨p i-p (i-1)-1,by omega,?_⟩
    rw [eq]
    simp only [Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true']
    constructor
    · intro z hz
      apply Bool.eq_false_iff.mpr
      intro hused
      replace hused := List.contains_iff_mem.mp hused
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
      obtain ⟨a,ha,rfl⟩ := earlier p i v hv
      obtain ⟨b,c,hb,hc,e⟩ := earlierDiff p i _ hused
      have := unique a i b c ha (by omega) hb (by omega) e
      omega
    · exact ih (i+1) (by omega) (by omega)

private theorem lower (N L : Nat) (npos : 0 < N)
    (no : existsRuler L (N-1) 0 [0] [] = false) : LowerBound N L := by
  classical
  intro s hs rule
  by_contra none
  let f := s.orderEmbOfFin hs
  let start := f ⟨0,npos⟩
  let p (i : Nat) := f ⟨i % N,Nat.mod_lt _ npos⟩ - start
  have val (i : Nat) (hi : i < N) : p i = f ⟨i,hi⟩ -start := by
    unfold p
    congr 2
    apply Fin.ext
    exact Nat.mod_eq_of_lt hi
  have minv (j : Fin N) : start ≤ f j := f.monotone (show (⟨0,npos⟩ : Fin N) ≤ j from Nat.zero_le _)
  have increasing (j : Nat) (hj : j < N) (i : Nat) (hi : i < j) : p i < p j := by
    rw [val j hj,val i (by omega)]
    have a := minv ⟨i,by omega⟩
    have b := f.strictMono (show (⟨i,by omega⟩ : Fin N) < ⟨j,hj⟩ from hi)
    omega
  have point (i : Nat) (hi : i < N) : p i < L := by
    rw [val i hi]
    by_contra! h
    exact none ⟨_,s.orderEmbOfFin_mem hs _,_,s.orderEmbOfFin_mem hs _,h⟩
  have grow (i k : Nat) (hk : i+k < N) : p i+k ≤ p (i+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have lo := ih (by omega)
      have h := increasing (i+(k+1)) hk (i+k) (by omega)
      omega
  have fits (i : Nat) (hi : i < N) : p i+(N-1-i) < L := by
    have h := grow i (N-1-i) (by omega)
    have endpt := point (i+(N-1-i)) (by omega)
    omega
  have uniq (a b c d : Nat) (hab : a < b) (hb : b < N) (hcd : c < d) (hd : d < N)
      (e : p b-p a=p d-p c) : b=d := by
    have ha : a < N := by omega
    have hc : c < N := by omega
    rw [val a ha,val b hb,val c hc,val d hd] at e
    have m₁ := minv ⟨a,ha⟩
    have m₂ := minv ⟨c,hc⟩
    have l₁ := f.strictMono (show (⟨a,ha⟩ : Fin N) < ⟨b,hb⟩ from hab)
    have l₂ := f.strictMono (show (⟨c,hc⟩ : Fin N) < ⟨d,hd⟩ from hcd)
    have res := rule _ (s.orderEmbOfFin_mem hs ⟨a,ha⟩) _ (s.orderEmbOfFin_mem hs ⟨b,hb⟩)
      _ (s.orderEmbOfFin_mem hs ⟨c,hc⟩) _ (s.orderEmbOfFin_mem hs ⟨d,hd⟩) l₁ l₂ (by change f _ - f _ = f _ - f _; omega)
    exact congrArg Fin.val (f.injective res.2)
  have z : p 0=0 := by simp [val 0 npos,start]
  have ok := witness N L p increasing fits uniq (N-1) 1 (by omega) (by decide)
  simpa [marks,used,z,no] using ok
end RulerCertificate

private theorem doneSearch : RulerCertificate.existsRuler 25 6 0 [0] [] = false := by decide +kernel
theorem Bounds.golomb_7 : Bounds.golomb_7.Statement := RulerCertificate.lower 7 25 (by decide) doneSearch
