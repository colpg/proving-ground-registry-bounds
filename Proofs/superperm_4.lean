import Bounds.Statements
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open LeapsInBounds.Superpermutation
namespace FourWindows
private abbrev A := Fin 4
private abbrev Block := A × A × A × A
private def vals : List A := [0,1,2,3]
private def letters (q : Block) : List A := [q.1,q.2.1,q.2.2.1,q.2.2.2]
private def valid (q : Block) : Bool :=
  let (a,b,c,d) := q
  a != b && a != c && a != d && b != c && b != d && c != d
private def code (a b c d : A) : Nat := 64*a.val+16*b.val+4*c.val+d.val
private def family (q : Block) : Nat :=
  let (a,b,c,d) := q
  min (min (code a b c d) (code b c d a)) (min (code c d a b) (code d a b c))
private def blocks : Finset Block := Finset.univ.filter (fun q => valid q=true)
private theorem blockCount : blocks.card=24 := by decide +kernel
private theorem famCount : (blocks.image family).card=6 := by decide +kernel
private theorem adjacent : ∀ a b c d e : A, valid (a,b,c,d)=true → valid (b,c,d,e)=true →
    family (a,b,c,d)=family (b,c,d,e) := by decide +kernel
private theorem permutation : ∀ q ∈ blocks, ∃ p : Equiv.Perm A, List.ofFn p=letters q := by decide +kernel
private structure State where
  a : A
  b : A
  c : A
  live : Bool
  seen : Finset Block
  classes : Finset Nat
private def initial (a b c : A) : State := ⟨a,b,c,false,∅,∅⟩
private def block (s : State) (x : A) : Block := (s.a,s.b,s.c,x)
private def step (s : State) (x : A) : State :=
  let q := block s x
  if valid q then ⟨s.b,s.c,x,true,insert q s.seen,insert (family q) s.classes⟩
  else ⟨s.b,s.c,x,false,s.seen,s.classes⟩
private def tight (s : State) (x : A) : Bool :=
  let q := block s x
  if valid q then decide (q ∉ s.seen) && (s.live || decide (family q ∉ s.classes))
  else s.live
private def weight (s : State) := s.seen.card + s.classes.card + (if s.live then 0 else 1)
private def ok (s : State) : Prop := s.live=true → ∃ p : A,
    valid (p,s.a,s.b,s.c)=true ∧ family (p,s.a,s.b,s.c) ∈ s.classes
private theorem advanceOK (s : State) (x : A) : ok (step s x) := by
  by_cases v : valid (block s x)=true
  · intro _
    refine ⟨s.a,?_,?_⟩ <;> simp [step,v,block] at *
    <;> assumption
  · simp [ok,step,v]
private theorem shares (s : State) (x : A) (h : ok s) (l : s.live=true) (v : valid (block s x)=true) :
    family (block s x) ∈ s.classes := by
  obtain ⟨p,hp,mem⟩ := h l
  change family (s.a,s.b,s.c,x) ∈ s.classes
  rw [← adjacent p s.a s.b s.c x hp v]
  exact mem
private theorem growth (s : State) (x : A) (h : ok s) :
    weight (step s x) ≤ weight s + 1 := by
  by_cases v : valid (block s x)=true
  · have b := Finset.card_insert_le (block s x) s.seen
    cases l : s.live with
    | false =>
      have c := Finset.card_insert_le (family (block s x)) s.classes
      simp only [weight,step,v,l,ite_true,Bool.false_eq_true,ite_false] at *
      omega
    | true =>
      have c := shares s x h l v
      simp only [weight,step,v,l,ite_true,Finset.insert_eq_of_mem c,Nat.add_zero]
      omega
  · cases l : s.live <;> simp [weight,step,v,l]
private theorem must (s : State) (x : A) (h : ok s) (inc : weight s < weight (step s x)) :
    tight s x=true := by
  by_cases v : valid (block s x)=true
  · have b := Finset.card_insert_le (block s x) s.seen
    have c := Finset.card_insert_le (family (block s x)) s.classes
    simp only [tight,v,ite_true,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    cases l : s.live with
    | false =>
      simp only [weight,step,v,l,ite_true,Bool.false_eq_true,ite_false,Nat.add_zero] at inc
      constructor
      · intro mem; rw [Finset.insert_eq_of_mem mem] at inc; omega
      · right; intro mem; rw [Finset.insert_eq_of_mem mem] at inc; omega
    | true =>
      have old := shares s x h l v
      refine ⟨?_,Or.inl rfl⟩
      intro mem
      simp [weight,step,v,l,Finset.insert_eq_of_mem mem,Finset.insert_eq_of_mem old] at inc
  · cases l : s.live <;> simp [tight,step,v,weight,l] at *
private def finish : List A → State → State
  | [], s => s
  | x::xs, s => finish xs (step s x)
private def search : Nat → State → Bool
  | 0,_ => true
  | k+1,s => vals.any fun x => tight s x && search k (step s x)
private theorem weightEnd (xs : List A) (s : State) (h : ok s) :
    weight (finish xs s) ≤ weight s + xs.length := by
  induction xs generalizing s with
  | nil => simp [finish]
  | cons x xs ih =>
    have h₁ := growth s x h
    have h₂ := ih (step s x) (advanceOK s x)
    simp only [finish,List.length_cons]
    omega
private theorem enough (xs : List A) (s : State) (h : ok s)
    (bound : weight s + xs.length ≤ weight (finish xs s)) : search xs.length s=true := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have h₁ := growth s x h
    have h₂ := weightEnd xs (step s x) (advanceOK s x)
    simp only [finish,List.length_cons] at bound
    apply List.any_eq_true.mpr
    have allVals : ∀ a : A, a ∈ vals := by decide
    refine ⟨x,allVals x,?_⟩
    rw [Bool.and_eq_true]
    exact ⟨must s x h (by omega),ih (step s x) (advanceOK s x) (by omega)⟩
private theorem keep (q : Block) (xs : List A) (s : State)
    (b : q ∈ s.seen) (c : family q ∈ s.classes) :
    q ∈ (finish xs s).seen ∧ family q ∈ (finish xs s).classes := by
  induction xs generalizing s with
  | nil => exact ⟨b,c⟩
  | cons x xs ih =>
    apply ih (step s x)
    all_goals by_cases v : valid (block s x)=true <;> simp [step, v, b, c]
private theorem found (q : Block) (v : valid q=true) (xs : List A) (s : State)
    (w : letters q <:+: s.a::s.b::s.c::xs) :
    q ∈ (finish xs s).seen ∧ family q ∈ (finish xs s).classes := by
  induction xs generalizing s with
  | nil =>
    have := w.length_le
    simp [letters] at this
  | cons x xs ih =>
    rcases List.infix_cons_iff.mp w with startAt | later
    · have eq := List.prefix_iff_eq_take.mp startAt
      obtain ⟨u,vv,z,t⟩ := q
      simp [letters] at eq
      obtain ⟨e₁,e₂,e₃,e₄⟩ := eq
      have same : (u,vv,z,t)=block s x := by simp [block,e₁,e₂,e₃,e₄]
      rw [same] at v ⊢
      apply keep _ xs (step s x) <;> simp [step,v]
    · apply ih (step s x)
      by_cases e : valid (block s x)=true <;> simpa [step,e] using later

private theorem exhausted000 : search 29 (initial 0 0 0)=false := by decide +kernel
private theorem exhausted001 : search 29 (initial 0 0 1)=false := by decide +kernel
private theorem exhausted002 : search 29 (initial 0 0 2)=false := by decide +kernel
private theorem exhausted003 : search 29 (initial 0 0 3)=false := by decide +kernel
private theorem exhausted010 : search 29 (initial 0 1 0)=false := by decide +kernel
private theorem exhausted011 : search 29 (initial 0 1 1)=false := by decide +kernel
private theorem exhausted012 : search 29 (initial 0 1 2)=false := by decide +kernel
private theorem exhausted013 : search 29 (initial 0 1 3)=false := by decide +kernel
private theorem exhausted020 : search 29 (initial 0 2 0)=false := by decide +kernel
private theorem exhausted021 : search 29 (initial 0 2 1)=false := by decide +kernel
private theorem exhausted022 : search 29 (initial 0 2 2)=false := by decide +kernel
private theorem exhausted023 : search 29 (initial 0 2 3)=false := by decide +kernel
private theorem exhausted030 : search 29 (initial 0 3 0)=false := by decide +kernel
private theorem exhausted031 : search 29 (initial 0 3 1)=false := by decide +kernel
private theorem exhausted032 : search 29 (initial 0 3 2)=false := by decide +kernel
private theorem exhausted033 : search 29 (initial 0 3 3)=false := by decide +kernel
private theorem exhausted100 : search 29 (initial 1 0 0)=false := by decide +kernel
private theorem exhausted101 : search 29 (initial 1 0 1)=false := by decide +kernel
private theorem exhausted102 : search 29 (initial 1 0 2)=false := by decide +kernel
private theorem exhausted103 : search 29 (initial 1 0 3)=false := by decide +kernel
private theorem exhausted110 : search 29 (initial 1 1 0)=false := by decide +kernel
private theorem exhausted111 : search 29 (initial 1 1 1)=false := by decide +kernel
private theorem exhausted112 : search 29 (initial 1 1 2)=false := by decide +kernel
private theorem exhausted113 : search 29 (initial 1 1 3)=false := by decide +kernel
private theorem exhausted120 : search 29 (initial 1 2 0)=false := by decide +kernel
private theorem exhausted121 : search 29 (initial 1 2 1)=false := by decide +kernel
private theorem exhausted122 : search 29 (initial 1 2 2)=false := by decide +kernel
private theorem exhausted123 : search 29 (initial 1 2 3)=false := by decide +kernel
private theorem exhausted130 : search 29 (initial 1 3 0)=false := by decide +kernel
private theorem exhausted131 : search 29 (initial 1 3 1)=false := by decide +kernel
private theorem exhausted132 : search 29 (initial 1 3 2)=false := by decide +kernel
private theorem exhausted133 : search 29 (initial 1 3 3)=false := by decide +kernel
private theorem exhausted200 : search 29 (initial 2 0 0)=false := by decide +kernel
private theorem exhausted201 : search 29 (initial 2 0 1)=false := by decide +kernel
private theorem exhausted202 : search 29 (initial 2 0 2)=false := by decide +kernel
private theorem exhausted203 : search 29 (initial 2 0 3)=false := by decide +kernel
private theorem exhausted210 : search 29 (initial 2 1 0)=false := by decide +kernel
private theorem exhausted211 : search 29 (initial 2 1 1)=false := by decide +kernel
private theorem exhausted212 : search 29 (initial 2 1 2)=false := by decide +kernel
private theorem exhausted213 : search 29 (initial 2 1 3)=false := by decide +kernel
private theorem exhausted220 : search 29 (initial 2 2 0)=false := by decide +kernel
private theorem exhausted221 : search 29 (initial 2 2 1)=false := by decide +kernel
private theorem exhausted222 : search 29 (initial 2 2 2)=false := by decide +kernel
private theorem exhausted223 : search 29 (initial 2 2 3)=false := by decide +kernel
private theorem exhausted230 : search 29 (initial 2 3 0)=false := by decide +kernel
private theorem exhausted231 : search 29 (initial 2 3 1)=false := by decide +kernel
private theorem exhausted232 : search 29 (initial 2 3 2)=false := by decide +kernel
private theorem exhausted233 : search 29 (initial 2 3 3)=false := by decide +kernel
private theorem exhausted300 : search 29 (initial 3 0 0)=false := by decide +kernel
private theorem exhausted301 : search 29 (initial 3 0 1)=false := by decide +kernel
private theorem exhausted302 : search 29 (initial 3 0 2)=false := by decide +kernel
private theorem exhausted303 : search 29 (initial 3 0 3)=false := by decide +kernel
private theorem exhausted310 : search 29 (initial 3 1 0)=false := by decide +kernel
private theorem exhausted311 : search 29 (initial 3 1 1)=false := by decide +kernel
private theorem exhausted312 : search 29 (initial 3 1 2)=false := by decide +kernel
private theorem exhausted313 : search 29 (initial 3 1 3)=false := by decide +kernel
private theorem exhausted320 : search 29 (initial 3 2 0)=false := by decide +kernel
private theorem exhausted321 : search 29 (initial 3 2 1)=false := by decide +kernel
private theorem exhausted322 : search 29 (initial 3 2 2)=false := by decide +kernel
private theorem exhausted323 : search 29 (initial 3 2 3)=false := by decide +kernel
private theorem exhausted330 : search 29 (initial 3 3 0)=false := by decide +kernel
private theorem exhausted331 : search 29 (initial 3 3 1)=false := by decide +kernel
private theorem exhausted332 : search 29 (initial 3 3 2)=false := by decide +kernel
private theorem exhausted333 : search 29 (initial 3 3 3)=false := by decide +kernel
private theorem exhausted : ∀ a b c : A, search 29 (initial a b c)=false := by
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c
  · exact exhausted000
  · exact exhausted001
  · exact exhausted002
  · exact exhausted003
  · exact exhausted010
  · exact exhausted011
  · exact exhausted012
  · exact exhausted013
  · exact exhausted020
  · exact exhausted021
  · exact exhausted022
  · exact exhausted023
  · exact exhausted030
  · exact exhausted031
  · exact exhausted032
  · exact exhausted033
  · exact exhausted100
  · exact exhausted101
  · exact exhausted102
  · exact exhausted103
  · exact exhausted110
  · exact exhausted111
  · exact exhausted112
  · exact exhausted113
  · exact exhausted120
  · exact exhausted121
  · exact exhausted122
  · exact exhausted123
  · exact exhausted130
  · exact exhausted131
  · exact exhausted132
  · exact exhausted133
  · exact exhausted200
  · exact exhausted201
  · exact exhausted202
  · exact exhausted203
  · exact exhausted210
  · exact exhausted211
  · exact exhausted212
  · exact exhausted213
  · exact exhausted220
  · exact exhausted221
  · exact exhausted222
  · exact exhausted223
  · exact exhausted230
  · exact exhausted231
  · exact exhausted232
  · exact exhausted233
  · exact exhausted300
  · exact exhausted301
  · exact exhausted302
  · exact exhausted303
  · exact exhausted310
  · exact exhausted311
  · exact exhausted312
  · exact exhausted313
  · exact exhausted320
  · exact exhausted321
  · exact exhausted322
  · exact exhausted323
  · exact exhausted330
  · exact exhausted331
  · exact exhausted332
  · exact exhausted333
end FourWindows
open FourWindows
theorem Bounds.superperm_4 : Bounds.superperm_4.Statement := by
  intro s hs
  by_contra h
  have small : s.length ≤ 32 := by omega
  let t := s ++ List.replicate (32-s.length) (0:A)
  have len : t.length=32 := by simp [t,Nat.add_sub_of_le small]
  have covers (q : Block) (hq : q ∈ blocks) : letters q <:+: t := by
    obtain ⟨p,hp⟩ := permutation q hq
    rw [←hp]
    exact (hs p).trans (List.infix_append_left ..)
  generalize ht : t=w at len covers
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, xs⟩⟩⟩ <;> try simp at len
  let st := initial a b c
  have seen (q : Block) (hq : q ∈ blocks) := found q (Finset.mem_filter.mp hq).2 xs st (covers q hq)
  have h₁ : blocks ⊆ (finish xs st).seen := fun q hq => (seen q hq).1
  have h₂ : blocks.image family ⊆ (finish xs st).classes := by
    intro f hf
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hf
    exact (seen q hq).2
  have b₁ := Finset.card_le_card h₁
  have b₂ := Finset.card_le_card h₂
  rw [blockCount] at b₁
  rw [famCount] at b₂
  have long := enough xs st (by simp [st,initial,ok]) (by
    change 1+xs.length ≤ (finish xs st).seen.card + (finish xs st).classes.card + _
    omega)
  have k : xs.length=29 := by omega
  rw [k,exhausted] at long
  contradiction
